import Catalogue.MatrixAlgebras
import Catalogue.RankHelpers.ExplicitMaps
import OpenTanuki.Catalogue.StructuredMatMul
import OpenTanuki.Catalogue.MatMulCycle
import OpenTanuki.Standard.Strassen
import OpenTanuki.Standard.TwoByTwo

/-! The tensor rank of `⟨3, 4, 7⟩` is at most `63`. -/

namespace MatrixAlgebras.R002200
open OpenTanuki Catalogue SparseDecomposition

theorem coefficient_append_int {ι : Type} [DecidableEq ι] (xs ys : List (ι × ℤ)) (i : ι) :
    coefficient (xs ++ ys) i = coefficient xs i + coefficient ys i := by
  simp only [coefficient, List.map_append, List.sum_append]

theorem coefficient_map_mul_int {ι : Type} [DecidableEq ι] (q : ℤ) (xs : List (ι × ℤ)) (i : ι) :
    coefficient (xs.map fun e => (e.1, q * e.2)) i = q * coefficient xs i := by
  induction xs with
  | nil => simp [coefficient]
  | cons x xs ih =>
    simp only [coefficient, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, mul_add]
    split_ifs <;> simp

/-- `D` times the slices of `⟨m, n, p⟩`, plus `q` times the slices of an integer tensor. -/
def mmTarget (m n p : ℕ) (D q : ℤ) (err : Fin (m * n) → Slice (n * p) (m * p) ℤ)
    (i : Fin (m * n)) : Slice (n * p) (m * p) ℤ :=
  (Tensor.matMulSparse (R := ℤ) m n p i).map (fun e => (e.1, D * e.2)) ++
    (err i).map fun e => (e.1, q * e.2)

/-- An integer decomposition of `D ⟨m, n, p⟩ + q E` bounds the tensor rank of `⟨m, n, p⟩` over
every commutative ring in which `q` vanishes and `D` is a unit. -/
theorem rank_le_of_check {m n p : ℕ} (D q : ℤ) (err : Fin (m * n) → Slice (n * p) (m * p) ℤ)
    (terms : List (Term (m * n) (n * p) (m * p) ℤ)) (h : check terms (mmTarget m n p D q err) = true)
    (S : Type) [CommRing S] (hq : (q : S) = 0) (hD : IsUnit (D : S)) :
    tensorRank (Tensor.matMul m n p : Tensor _ _ _ S) ≤ terms.length := by
  have d := ((ofCheck terms _ h).map (Int.castRingHom S)).smul (hD.unit⁻¹ : Sˣ).val
  have hT : ((hD.unit⁻¹ : Sˣ).val • fun i j o =>
      (Int.castRingHom S) (toTensor (mmTarget m n p D q err) i j o)) = Tensor.matMul m n p := by
    funext i j o
    have hm := congrFun (congrFun (congrFun (Tensor.toTensor_matMulSparse (R := ℤ) m n p) i) j) o
    have hc := congrFun (congrFun (congrFun (Tensor.matMul_map (Int.castRingHom S) m n p) i) j) o
    simp only [toTensor] at hm
    simp only [toTensor, mmTarget, coefficient_append_int, coefficient_map_mul_int, hm,
      Pi.smul_apply, smul_eq_mul, map_add, map_mul, hq, eq_intCast, zero_mul,
      add_zero, ← mul_assoc]
    rw [show ((hD.unit⁻¹ : Sˣ) : S) * (D : S) = 1 from hD.val_inv_mul, one_mul]
    simpa using hc
  exact tensorRank_le (hT ▸ d)


/-- The value at `B` of a sparse vector read as a polynomial whose `j`-th coefficient sits at
the exponent `s j`. -/
def packV {n : ℕ} (B s : ℕ) (v : List (Fin n × ℤ)) : ℤ :=
  (v.map fun e => e.2 * ((B ^ (s * e.1.val) : ℕ) : ℤ)).sum

/-- The value at `B` of a slice, the entry `(j, o)` sitting at the exponent `o + K j`. -/
def packS {N K : ℕ} (B : ℕ) (v : Slice N K ℤ) : ℤ :=
  (v.map fun e => e.2 * ((B ^ (e.1.2.val + K * e.1.1.val) : ℕ) : ℤ)).sum

/-- The value at `B` of the slice `i` of the sum of the terms. -/
def packT {M N K : ℕ} (B : ℕ) (terms : List (Term M N K ℤ)) (i : Fin M) : ℤ :=
  (terms.map fun t => coefficient t.a i * (packV B K t.b * packV B 1 t.c)).sum

/-- The sum of the absolute values of the entries of a sparse vector. -/
def norm1 {ι : Type} (v : List (ι × ℤ)) : ℕ := (v.map fun e => e.2.natAbs).sum

/-- A bound for the absolute values of the coefficients of the slice `i` of the sum of the
terms. -/
def sizeT {M N K : ℕ} (terms : List (Term M N K ℤ)) (i : Fin M) : ℕ :=
  (terms.map fun t => (coefficient t.a i).natAbs * (norm1 t.b * norm1 t.c)).sum

theorem natAbs_coefficient_le {ι : Type} [DecidableEq ι] (v : List (ι × ℤ)) (j : ι) :
    (coefficient v j).natAbs ≤ norm1 v := by
  induction v with
  | nil => simp [coefficient, norm1]
  | cons e v ih =>
    simp only [coefficient, norm1, List.map_cons, List.sum_cons] at ih ⊢
    refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_ ih)
    split_ifs <;> simp

theorem coefficient_cons' {ι : Type} [DecidableEq ι] (e : ι × ℤ) (v : List (ι × ℤ)) (j : ι) :
    coefficient (e :: v) j = (if e.1 = j then e.2 else 0) + coefficient v j := rfl

theorem packV_eq {n : ℕ} (B s : ℕ) (v : List (Fin n × ℤ)) :
    packV B s v = ∑ j : Fin n, coefficient v j * ((B : ℤ) ^ (s * j.val)) := by
  induction v with
  | nil => simp [packV, coefficient]
  | cons e v ih =>
    have h0 : packV B s (e :: v) = e.2 * ((B : ℤ) ^ (s * e.1.val)) + packV B s v := by
      simp [packV]
    rw [h0, ih]
    simp only [coefficient_cons', add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem packS_eq {N K : ℕ} (B : ℕ) (v : Slice N K ℤ) :
    packS B v = ∑ j : Fin N, ∑ o : Fin K, coefficient v (j, o) * ((B : ℤ) ^ (o.val + K * j.val)) := by
  induction v with
  | nil => simp [packS, coefficient]
  | cons e v ih =>
    have h0 : packS B (e :: v) = e.2 * ((B : ℤ) ^ (e.1.2.val + K * e.1.1.val)) + packS B v := by
      simp [packS]
    rw [h0, ih]
    simp only [coefficient_cons', add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
    congr 1
    rw [Finset.sum_eq_single e.1.1, Finset.sum_eq_single e.1.2]
    · simp
    · intro o _ ho
      simp [Prod.ext_iff, Ne.symm ho]
    · simp
    · intro j _ hj
      apply Finset.sum_eq_zero
      intro o _
      simp [Prod.ext_iff, Ne.symm hj]
    · simp

theorem packT_eq {M N K : ℕ} (B : ℕ) (terms : List (Term M N K ℤ)) (i : Fin M) :
    packT B terms i = ∑ j : Fin N, ∑ o : Fin K,
      (∑ t : Fin terms.length, coefficient terms[t].a i * coefficient terms[t].b j *
        coefficient terms[t].c o) * ((B : ℤ) ^ (o.val + K * j.val)) := by
  have h : ∀ t : Term M N K ℤ, coefficient t.a i * (packV B K t.b * packV B 1 t.c) =
      ∑ j : Fin N, ∑ o : Fin K, coefficient t.a i * coefficient t.b j * coefficient t.c o *
        ((B : ℤ) ^ (o.val + K * j.val)) := by
    intro t
    rw [packV_eq, packV_eq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [pow_add, one_mul]
    ring
  rw [packT, List.map_congr_left (fun t _ => h t)]
  have e : ∀ g : Term M N K ℤ → ℤ, (terms.map g).sum = ∑ t : Fin terms.length, g terms[t] := by
    intro g
    rw [← List.sum_ofFn]
    exact congrArg List.sum (List.ofFn_getElem_eq_map terms g).symm
  rw [e]
  simp only [Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]

theorem natAbs_sum_le_sizeT {M N K : ℕ} (terms : List (Term M N K ℤ)) (i : Fin M) (j : Fin N)
    (o : Fin K) :
    (∑ t : Fin terms.length, coefficient terms[t].a i * coefficient terms[t].b j *
      coefficient terms[t].c o).natAbs ≤ sizeT terms i := by
  have e : sizeT terms i = ∑ t : Fin terms.length,
      (coefficient terms[t].a i).natAbs * (norm1 terms[t].b * norm1 terms[t].c) := by
    rw [sizeT, ← List.sum_ofFn]
    exact congrArg List.sum (List.ofFn_getElem_eq_map terms
      (fun t => (coefficient t.a i).natAbs * (norm1 t.b * norm1 t.c))).symm
  rw [e]
  refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  rw [Int.natAbs_mul, Int.natAbs_mul, mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (natAbs_coefficient_le _ _) (natAbs_coefficient_le _ _))

theorem eq_zero_of_pack (B : ℕ) : ∀ (n : ℕ) (x : Fin n → ℤ), (∀ e, 2 * (x e).natAbs < B) →
    ∑ e : Fin n, x e * (B : ℤ) ^ e.val = 0 → ∀ e, x e = 0 := by
  intro n
  induction n with
  | zero => intro x _ _ e; exact e.elim0
  | succ n ih =>
    intro x hx h
    rw [Fin.sum_univ_succ] at h
    have hrest : ∑ e : Fin n, x e.succ * (B : ℤ) ^ (e.succ : Fin (n + 1)).val =
        (B : ℤ) * ∑ e : Fin n, x e.succ * (B : ℤ) ^ e.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Fin.val_succ, pow_succ]
      ring
    rw [hrest] at h
    simp only [Fin.val_zero, pow_zero, mul_one] at h
    have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (hx 0)
    have h0 : x 0 = 0 := by
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d := (B : ℤ))
      · exact ⟨-∑ e : Fin n, x e.succ * (B : ℤ) ^ e.val, by linarith⟩
      · have := hx 0
        simp only [Int.natAbs_natCast]
        omega
    have hs : ∑ e : Fin n, x e.succ * (B : ℤ) ^ e.val = 0 := by
      rw [h0, zero_add] at h
      rcases mul_eq_zero.mp h with hb | hb
      · exact absurd hb (by exact_mod_cast hB.ne')
      · exact hb
    have hsucc := ih (fun e => x e.succ) (fun e => hx e.succ) hs
    intro e
    refine Fin.cases h0 (fun e => hsucc e) e

theorem eq_zero_of_pack2 {N K : ℕ} (B : ℕ) (x : Fin N → Fin K → ℤ)
    (hx : ∀ j o, 2 * (x j o).natAbs < B)
    (h : ∑ j : Fin N, ∑ o : Fin K, x j o * (B : ℤ) ^ (o.val + K * j.val) = 0) :
    ∀ j o, x j o = 0 := by
  let y : Fin (N * K) → ℤ := fun e => x (finProdFinEquiv.symm e).1 (finProdFinEquiv.symm e).2
  have hy : ∑ e : Fin (N * K), y e * (B : ℤ) ^ e.val = 0 := by
    rw [← h, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv finProdFinEquiv.symm _ _ fun e => ?_
    obtain ⟨⟨j, o⟩, rfl⟩ := finProdFinEquiv.surjective e
    simp only [y, Equiv.symm_apply_apply, finProdFinEquiv_apply_val]
  have hz := eq_zero_of_pack B (N * K) y (fun e => hx _ _) hy
  intro j o
  have := hz (finProdFinEquiv (j, o))
  simpa only [y, Equiv.symm_apply_apply] using this

/-- A slice passes the check when the values at `B` of both sides agree and `B` exceeds twice a
bound for their coefficients. -/
theorem checkSlice_of_pack {M N K : ℕ} (B : ℕ) (terms : List (Term M N K ℤ)) (i : Fin M)
    (target : Slice N K ℤ) (h1 : packT B terms i = packS B target)
    (h2 : 2 * (sizeT terms i + norm1 target) < B) :
    checkSlice terms i target = true := by
  rw [checkSlice_eq_true_iff]
  have key := eq_zero_of_pack2 B (fun j o => coefficient target (j, o) -
      ∑ t : Fin terms.length, coefficient terms[t].a i * coefficient terms[t].b j *
        coefficient terms[t].c o) ?_ ?_
  · intro j o
    exact sub_eq_zero.mp (key j o)
  · intro j o
    have h3 := natAbs_sum_le_sizeT terms i j o
    have h4 := natAbs_coefficient_le target (j, o)
    have h5 := Int.natAbs_sub_le (coefficient target (j, o)) (∑ t : Fin terms.length,
      coefficient terms[t].a i * coefficient terms[t].b j * coefficient terms[t].c o)
    omega
  · simp only [sub_mul, Finset.sum_sub_distrib]
    rw [← packS_eq, ← packT_eq, h1, sub_self]


/-! A decomposition of `⟨3, 4, 7⟩` into 63 products with integer coefficients, up to `3` times an integer tensor. -/

def L1_part0 : List (Term 12 28 21 ℤ) := [
  ⟨[(4, 1), (7, 1)], [(6, 1), (20, -1), (27, 1)], [(7, -1), (8, 1), (10, -1), (12, -1), (13, -1)]⟩,
  ⟨[(0, -1), (1, 1), (4, 1), (5, -1)], [(1, -1), (3, 1), (4, -1), (6, -1), (8, 1), (15, 1), (22, 1)], [(1, -1), (5, 1), (6, 1)]⟩,
  ⟨[(5, -1), (7, -1), (9, 1), (11, 1)], [(0, 1), (7, -1), (14, 1), (21, -1), (23, -1), (26, -1), (27, 1)], [(14, 1), (17, 1), (20, 1)]⟩,
  ⟨[(0, -1), (2, -1)], [(4, 1), (6, -1), (15, 1), (20, -1), (27, 1)], [(1, -1), (4, -1), (6, 1)]⟩,
  ⟨[(1, -1), (3, -1), (9, -1), (11, -1)], [(0, 1), (3, 1), (7, -1), (10, 1), (14, 1), (17, 1), (21, -1), (23, -1), (24, 1), (26, -1), (27, 1)], [(17, 1)]⟩,
  ⟨[(8, 1), (11, 1)], [(0, 1), (6, 1), (20, -1), (26, 1), (27, 1)], [(14, 1), (19, 1), (20, 1)]⟩,
  ⟨[(8, 1), (9, -1)], [(5, 1), (19, -1), (26, -1)], [(5, -1), (12, 1), (19, 1)]⟩,
  ⟨[(4, -1), (5, 1), (8, 1), (9, -1)], [(5, 1), (6, 1), (12, -1), (19, 1), (26, 1)], [(12, 1)]⟩,
  ⟨[(5, -1), (7, -1), (9, -1), (11, 1)], [(0, -1), (7, 1), (14, -1), (21, 1)], [(7, 1), (14, 1), (17, 1), (20, 1)]⟩,
  ⟨[(1, 1), (2, 1), (9, 1), (11, -1)], [(6, -1), (14, 1), (20, 1), (25, -1), (27, 1)], [(0, 1), (18, 1)]⟩,
  ⟨[(9, -1), (10, 1)], [(2, 1), (16, -1), (23, 1)], [(2, 1), (9, -1), (16, -1)]⟩,
  ⟨[(5, -1), (6, -1), (9, 1), (10, 1)], [(2, 1), (9, -1), (14, -1), (16, -1), (19, -1), (20, 1), (23, 1)], [(16, 1), (18, -1), (20, 1)]⟩,
  ⟨[(9, -1), (11, 1)], [(0, 1), (14, 1), (21, -1)], [(0, 1), (7, -1), (14, -1)]⟩,
  ⟨[(1, -1), (2, -1), (4, -1), (5, 1)], [(4, -1), (6, 1), (20, 1), (27, -1)], [(1, -1), (5, 1), (6, 1), (11, 1)]⟩,
  ⟨[(0, -1), (3, -1)], [(3, 1), (6, 1), (20, -1), (22, -1), (27, 1)], [(1, 1), (3, -1), (6, -1)]⟩,
  ⟨[(4, 1), (5, 1), (8, -1), (9, 1)], [(5, -1), (12, -1), (19, 1), (26, 1)], [(12, 1), (15, -1), (19, 1), (20, 1)]⟩,
  ⟨[(0, -1), (1, -1), (8, -1), (9, 1)], [(1, 1), (5, -1), (8, -1), (12, -1), (15, -1), (19, 1), (22, -1), (26, 1)], [(5, -1), (15, 1)]⟩,
  ⟨[(1, 1), (2, 1), (9, 1), (10, 1)], [(2, 1), (4, -1), (9, -1), (11, -1), (14, -1), (16, -1), (18, -1), (19, -1), (20, 1), (23, 1), (25, -1)], [(18, 1)]⟩,
  ⟨[(0, -1), (1, -1), (5, 1), (6, -1)], [(6, 1), (15, -1), (20, 1), (27, -1)], [(2, 1), (4, -1), (6, 1), (8, 1)]⟩,
  ⟨[(4, -1), (5, -1), (8, 1), (9, 1)], [(0, -1), (2, -1), (5, -1), (6, 1), (12, -1), (19, 1), (26, 1)], [(15, -1), (19, 1), (20, 1)]⟩,
  ⟨[(2, -1), (3, -1)], [(6, 1), (17, -1), (20, -1), (25, 1), (27, -1)], [(3, 1), (4, -1), (6, 1)]⟩,
  ⟨[(1, 1), (3, 1), (9, 1), (10, -1)], [(6, 1), (17, -1), (20, -1), (23, -1), (27, -1)], [(2, -1), (17, 1)]⟩,
  ⟨[(0, 1), (1, 1), (4, -1), (5, -1)], [(1, 1), (6, -1), (8, 1), (15, 1), (22, 1)], [(8, 1)]⟩,
  ⟨[(0, 1), (1, 1), (9, 1), (11, -1)], [(0, 1), (6, 1), (20, -1), (22, -1), (27, 1)], [(0, 1), (15, 1)]⟩,
  ⟨[(4, 1), (5, 1), (9, -1), (10, 1)], [(2, 1), (6, 1), (20, 1), (27, -1)], [(9, 1), (15, 1), (19, -1), (20, -1)]⟩,
  ⟨[(1, -1), (2, -1), (5, 1), (7, -1)], [(6, 1), (20, -1), (25, 1), (27, -1)], [(0, -1), (3, -1), (6, -1), (11, -1)]⟩,
  ⟨[(9, -1)], [(0, -1), (2, -1), (5, 1), (7, 1), (9, 1), (12, 1), (13, -1), (14, -1), (16, 1), (19, -1), (21, 1), (23, -1), (26, -1)], [(20, 1)]⟩,
  ⟨[(5, -1), (6, -1), (8, -1), (9, 1)], [(6, -1), (19, -1), (20, -1), (27, 1)], [(12, 1), (16, -1), (18, 1), (20, -1)]⟩,
  ⟨[(10, -1), (11, -1)], [(6, 1), (14, -1), (20, -1), (23, -1), (27, -1)], [(14, 1), (16, 1), (20, 1)]⟩,
  ⟨[(1, 1), (3, 1), (4, 1), (5, -1)], [(3, -1), (6, -1), (20, 1), (27, -1)], [(1, -1), (5, 1), (6, 1), (10, -1)]⟩,
  ⟨[(1, 1), (2, -1), (9, 1), (10, -1)], [(2, 1), (4, -1), (9, -1), (11, -1), (15, 1), (16, 1), (17, -1), (18, 1), (20, 1), (23, 1), (25, -1)], [(2, 1)]⟩,
  ⟨[(0, 1), (1, 1), (4, -1), (5, 1)], [(1, 1), (8, -1), (15, -1), (22, -1)], [(1, 1), (5, -1), (6, -1), (8, 1)]⟩,
  ⟨[(5, 1), (6, -1), (9, -1), (10, 1)], [(2, 1), (9, -1), (16, 1), (20, 1), (23, 1)], [(9, 1)]⟩,
  ⟨[(4, -1), (6, -1)], [(6, 1), (20, 1), (27, -1)], [(8, -1), (9, 1), (11, -1), (12, 1), (13, 1)]⟩,
  ⟨[(0, 1), (1, 1), (9, 1), (10, -1)], [(2, 1), (6, 1), (15, -1), (20, 1), (27, -1)], [(2, 1), (15, 1)]⟩,
  ⟨[(1, 1), (2, 1), (5, 1), (6, -1)], [(4, -1), (11, -1), (18, 1), (25, -1)], [(2, -1), (4, 1), (6, -1), (11, 1)]⟩,
  ⟨[(1, 1), (2, -1), (5, -1), (6, 1)], [(4, 1), (11, 1), (15, -1), (17, 1), (18, -1), (20, -1), (25, 1)], [(2, 1), (4, -1), (6, 1)]⟩,
  ⟨[(1, 1), (3, 1), (5, 1), (7, -1)], [(3, -1), (10, -1), (17, -1), (24, 1)], [(0, 1), (3, 1), (6, 1), (10, 1)]⟩,
  ⟨[(5, -1), (7, -1), (9, 1), (10, -1)], [(6, -1), (20, 1), (23, 1), (27, 1)], [(9, -1), (14, 1), (17, 1), (20, 1)]⟩,
  ⟨[(1, -1)], [(1, 1), (3, 1), (4, -1), (8, -1), (10, 1), (11, -1), (13, -1), (15, -1), (17, 1), (18, 1), (22, -1), (24, -1), (25, -1)], [(6, 1)]⟩
]

def L1_part1 : List (Term 12 28 21 ℤ) := [
  ⟨[(0, 1), (1, 1)], [(1, 1), (15, -1), (22, -1)], [(1, 1), (8, 1), (15, -1)]⟩,
  ⟨[(1, 1), (3, -1), (9, 1), (11, -1)], [(0, 1), (3, 1), (7, -1), (10, 1), (14, 1), (17, 1), (21, 1), (22, 1), (24, -1), (25, 1), (27, 1)], [(0, 1)]⟩,
  ⟨[(1, -1), (2, -1)], [(4, 1), (18, -1), (25, 1)], [(4, 1), (11, 1), (18, -1)]⟩,
  ⟨[(1, -1), (3, -1)], [(3, 1), (17, 1), (24, -1)], [(3, 1), (10, 1), (17, -1)]⟩,
  ⟨[(1, 1), (2, 1), (9, -1), (10, 1)], [(2, 1), (4, -1), (9, -1), (11, -1), (16, -1), (18, 1), (23, 1), (25, -1)], [(2, 1), (18, -1)]⟩,
  ⟨[(5, 1), (7, 1), (8, 1), (9, -1)], [(6, 1), (20, -1), (26, 1), (27, 1)], [(12, 1), (14, -1), (17, -1), (20, -1)]⟩,
  ⟨[(5, -1), (6, -1), (9, -1), (10, 1)], [(2, -1), (9, 1), (16, 1), (23, -1)], [(9, 1), (16, 1), (18, -1), (20, 1)]⟩,
  ⟨[(0, -1), (1, -1), (8, -1), (9, -1)], [(0, 1), (1, 1), (2, 1), (5, 1), (6, -1), (8, 1), (12, 1), (15, 1), (19, -1), (22, 1), (26, -1)], [(15, 1)]⟩,
  ⟨[(1, 1), (3, 1), (5, -1), (6, 1)], [(6, 1), (17, -1), (20, -1), (27, -1)], [(2, 1), (4, -1), (6, 1), (10, -1)]⟩,
  ⟨[(1, 1), (3, 1), (8, -1), (9, 1)], [(3, -1), (6, -1), (20, 1), (26, -1), (27, -1)], [(5, -1), (17, 1)]⟩,
  ⟨[(5, -1), (6, -1), (9, 1), (11, -1)], [(6, 1), (14, -1), (20, -1), (27, -1)], [(7, 1), (16, -1), (18, 1), (20, -1)]⟩,
  ⟨[(5, 1), (7, -1), (9, -1), (11, 1)], [(0, 1), (7, -1), (14, 1), (21, 1), (27, 1)], [(7, 1)]⟩,
  ⟨[(1, 1), (2, 1), (5, -1), (6, -1)], [(4, 1), (11, 1), (18, 1), (20, -1), (25, 1)], [(11, 1)]⟩,
  ⟨[(1, -1), (3, -1), (9, 1), (11, -1)], [(0, -1), (3, -1), (7, 1), (10, -1), (14, -1), (17, -1), (21, 1), (24, 1)], [(0, 1), (17, 1)]⟩,
  ⟨[(0, -1), (1, -1), (5, 1), (7, -1)], [(6, 1), (20, -1), (22, -1), (27, 1)], [(0, 1), (3, 1), (6, 1), (8, 1)]⟩,
  ⟨[(1, 1), (3, 1), (5, -1), (7, -1)], [(3, 1), (10, 1), (17, 1), (24, 1), (27, 1)], [(10, 1)]⟩,
  ⟨[(6, -1), (7, -1)], [(6, -1), (20, 1), (27, 1)], [(7, 1), (9, 1), (10, 1), (11, -1), (13, 1)]⟩,
  ⟨[(4, -1), (5, -1), (9, 1), (11, -1)], [(0, -1), (6, -1), (20, 1), (27, -1)], [(7, 1), (15, 1), (19, -1), (20, -1)]⟩,
  ⟨[(0, -1), (1, 1), (8, -1), (9, 1)], [(1, 1), (3, -1), (4, 1), (5, 1), (6, 1), (8, -1), (12, -1), (15, -1), (19, 1), (22, -1), (26, 1)], [(5, 1)]⟩,
  ⟨[(1, 1), (2, 1), (8, -1), (9, 1)], [(4, -1), (6, 1), (19, 1), (20, 1), (27, -1)], [(5, 1), (18, 1)]⟩,
  ⟨[(8, -1), (10, -1)], [(2, -1), (6, -1), (19, -1), (20, -1), (27, 1)], [(16, 1), (19, 1), (20, 1)]⟩,
  ⟨[(1, 1), (3, -1), (5, -1), (7, 1)], [(3, -1), (10, -1), (17, -1), (22, -1), (24, 1), (25, -1), (27, -1)], [(0, 1), (3, 1), (6, 1)]⟩,
  ⟨[(5, 1)], [(13, 1)], [(13, 1)]⟩
]

def L1_terms : List (Term 12 28 21 ℤ) :=
  L1_part0 ++ L1_part1

def L1_err : Fin 12 → Slice 28 21 ℤ := ![
  [((1, 8), 1), ((1, 15), -1), ((5, 5), -1), ((6, 1), -1), ((6, 8), -1), ((6, 15), 1)],
  [((0, 0), 1), ((1, 1), 1), ((1, 6), -1), ((1, 8), 1), ((1, 15), -1), ((2, 2), 1), ((3, 3), -1), ((3, 6), -1), ((4, 4), -1), ((4, 6), 1), ((6, 1), 1), ((6, 6), -1), ((6, 8), -1), ((6, 15), 1), ((7, 0), -1), ((8, 1), -1), ((8, 6), 1), ((9, 2), -1), ((10, 3), -1), ((10, 6), -1), ((11, 4), -1), ((11, 6), 1), ((12, 5), -1), ((14, 0), 1), ((15, 1), -1), ((15, 6), 1), ((17, 3), -1), ((17, 6), -1), ((18, 4), 1), ((18, 6), -1), ((18, 11), 1), ((18, 18), -1), ((19, 5), 1), ((20, 4), 1), ((20, 6), -1), ((20, 11), -1), ((20, 18), 1), ((22, 1), -1), ((22, 6), 1), ((23, 2), 1), ((24, 3), 1), ((24, 6), 1), ((24, 10), 1), ((24, 17), -1), ((25, 4), -1), ((25, 6), 1), ((26, 5), 1), ((27, 3), -1), ((27, 6), -1), ((27, 10), 1), ((27, 17), -1)],
  [((16, 2), -1), ((18, 11), 1), ((18, 18), -1), ((20, 4), -1), ((20, 11), -1), ((20, 18), 1)],
  [((21, 0), -1), ((24, 10), 1), ((24, 17), -1), ((27, 3), 1), ((27, 10), 1), ((27, 17), -1)],
  [((1, 8), -1), ((5, 12), -1), ((6, 1), 1), ((6, 5), -1), ((6, 6), -1), ((6, 8), 1), ((6, 12), -1), ((6, 13), -1), ((6, 15), 1), ((6, 19), -1), ((6, 20), -1)],
  [((0, 7), 1), ((2, 9), 1), ((3, 10), -1), ((4, 11), -1), ((6, 1), -1), ((6, 5), 1), ((6, 6), 1), ((6, 8), 1), ((6, 12), 1), ((6, 15), 1), ((6, 19), -1), ((6, 20), -1), ((7, 7), -1), ((8, 8), -1), ((9, 9), -1), ((10, 10), -1), ((11, 11), -1), ((12, 12), -1), ((14, 7), 1), ((15, 8), -1), ((17, 10), -1), ((19, 12), 1), ((20, 2), 1), ((20, 4), -1), ((20, 6), 1), ((20, 9), 1), ((20, 11), 1), ((20, 16), -1), ((20, 18), 1), ((20, 20), -1), ((22, 8), -1), ((23, 9), 1), ((25, 11), -1), ((26, 12), 1), ((27, 0), 1), ((27, 3), 1), ((27, 6), 1), ((27, 7), 1), ((27, 10), -1), ((27, 14), -1), ((27, 17), -1), ((27, 20), -1)],
  [((16, 9), -1), ((18, 11), -1), ((20, 2), -1), ((20, 4), 1), ((20, 6), -1), ((20, 9), -1), ((20, 11), 1), ((20, 13), -1), ((20, 16), -1), ((20, 18), 1), ((20, 20), -1)],
  [((21, 7), -1), ((24, 10), -1), ((27, 0), -1), ((27, 3), -1), ((27, 6), -1), ((27, 7), -1), ((27, 10), -1), ((27, 13), -1), ((27, 14), -1), ((27, 17), -1), ((27, 20), -1)],
  [((1, 15), -1), ((5, 5), -1), ((5, 12), 1), ((6, 5), -1), ((6, 12), 1), ((6, 19), 1)],
  [((0, 14), 1), ((0, 20), 1), ((2, 16), 1), ((2, 20), 1), ((3, 17), -1), ((4, 18), -1), ((5, 5), 1), ((5, 12), -1), ((5, 19), -1), ((5, 20), -1), ((6, 5), 1), ((6, 12), -1), ((6, 19), 1), ((6, 20), 1), ((7, 14), -1), ((7, 20), -1), ((8, 15), -1), ((9, 16), -1), ((9, 20), -1), ((10, 17), -1), ((11, 18), -1), ((12, 19), -1), ((12, 20), -1), ((14, 14), 1), ((14, 20), 1), ((15, 15), -1), ((16, 2), 1), ((16, 9), -1), ((16, 16), -1), ((16, 20), -1), ((17, 17), -1), ((19, 19), 1), ((19, 20), 1), ((20, 2), 1), ((20, 9), -1), ((20, 16), 1), ((20, 20), 1), ((21, 0), 1), ((21, 7), -1), ((21, 14), -1), ((21, 20), -1), ((22, 15), -1), ((23, 16), 1), ((23, 20), 1), ((25, 18), -1), ((26, 19), 1), ((26, 20), 1), ((27, 0), 1), ((27, 7), -1), ((27, 14), 1), ((27, 20), 1)],
  [((16, 2), -1), ((16, 9), 1), ((18, 18), -1), ((20, 2), -1), ((20, 9), 1), ((20, 16), 1)],
  [((21, 0), -1), ((21, 7), 1), ((24, 17), -1), ((27, 0), -1), ((27, 7), 1), ((27, 14), 1)]
]

theorem L1_slice0 : checkSlice L1_terms 0 ((mmTarget 3 4 7 1 3 L1_err) 0) = true :=
  checkSlice_of_pack 2048 L1_terms 0 ((mmTarget 3 4 7 1 3 L1_err) 0) (by decide +kernel) (by decide +kernel)

theorem L1_slice1 : checkSlice L1_terms 1 ((mmTarget 3 4 7 1 3 L1_err) 1) = true :=
  checkSlice_of_pack 2048 L1_terms 1 ((mmTarget 3 4 7 1 3 L1_err) 1) (by decide +kernel) (by decide +kernel)

theorem L1_slice2 : checkSlice L1_terms 2 ((mmTarget 3 4 7 1 3 L1_err) 2) = true :=
  checkSlice_of_pack 2048 L1_terms 2 ((mmTarget 3 4 7 1 3 L1_err) 2) (by decide +kernel) (by decide +kernel)

theorem L1_slice3 : checkSlice L1_terms 3 ((mmTarget 3 4 7 1 3 L1_err) 3) = true :=
  checkSlice_of_pack 2048 L1_terms 3 ((mmTarget 3 4 7 1 3 L1_err) 3) (by decide +kernel) (by decide +kernel)

theorem L1_slice4 : checkSlice L1_terms 4 ((mmTarget 3 4 7 1 3 L1_err) 4) = true :=
  checkSlice_of_pack 2048 L1_terms 4 ((mmTarget 3 4 7 1 3 L1_err) 4) (by decide +kernel) (by decide +kernel)

theorem L1_slice5 : checkSlice L1_terms 5 ((mmTarget 3 4 7 1 3 L1_err) 5) = true :=
  checkSlice_of_pack 2048 L1_terms 5 ((mmTarget 3 4 7 1 3 L1_err) 5) (by decide +kernel) (by decide +kernel)

theorem L1_slice6 : checkSlice L1_terms 6 ((mmTarget 3 4 7 1 3 L1_err) 6) = true :=
  checkSlice_of_pack 2048 L1_terms 6 ((mmTarget 3 4 7 1 3 L1_err) 6) (by decide +kernel) (by decide +kernel)

theorem L1_slice7 : checkSlice L1_terms 7 ((mmTarget 3 4 7 1 3 L1_err) 7) = true :=
  checkSlice_of_pack 2048 L1_terms 7 ((mmTarget 3 4 7 1 3 L1_err) 7) (by decide +kernel) (by decide +kernel)

theorem L1_slice8 : checkSlice L1_terms 8 ((mmTarget 3 4 7 1 3 L1_err) 8) = true :=
  checkSlice_of_pack 2048 L1_terms 8 ((mmTarget 3 4 7 1 3 L1_err) 8) (by decide +kernel) (by decide +kernel)

theorem L1_slice9 : checkSlice L1_terms 9 ((mmTarget 3 4 7 1 3 L1_err) 9) = true :=
  checkSlice_of_pack 2048 L1_terms 9 ((mmTarget 3 4 7 1 3 L1_err) 9) (by decide +kernel) (by decide +kernel)

theorem L1_slice10 : checkSlice L1_terms 10 ((mmTarget 3 4 7 1 3 L1_err) 10) = true :=
  checkSlice_of_pack 2048 L1_terms 10 ((mmTarget 3 4 7 1 3 L1_err) 10) (by decide +kernel) (by decide +kernel)

theorem L1_slice11 : checkSlice L1_terms 11 ((mmTarget 3 4 7 1 3 L1_err) 11) = true :=
  checkSlice_of_pack 2048 L1_terms 11 ((mmTarget 3 4 7 1 3 L1_err) 11) (by decide +kernel) (by decide +kernel)

theorem L1_checked : check L1_terms (mmTarget 3 4 7 1 3 L1_err) = true := by
  rw [check_eq_true_iff]
  intro i
  fin_cases i
  · exact L1_slice0
  · exact L1_slice1
  · exact L1_slice2
  · exact L1_slice3
  · exact L1_slice4
  · exact L1_slice5
  · exact L1_slice6
  · exact L1_slice7
  · exact L1_slice8
  · exact L1_slice9
  · exact L1_slice10
  · exact L1_slice11

theorem L1_length : L1_terms.length = 63 := by
  decide +kernel

theorem L1_rank_le (S : Type) [CommRing S] (hq : ((3 : ℤ) : S) = 0) :
    tensorRank (Tensor.matMul 3 4 7 : Tensor _ _ _ S) ≤ 63 :=
  (rank_le_of_check (m := 3) (n := 4) (p := 7) 1 3 L1_err L1_terms L1_checked S
    hq (by simp)).trans_eq
    L1_length

theorem bound (S : Type) [CommRing S] (hq : ((3 : ℤ) : S) = 0) :
    tensorRank (Tensor.matMul 3 4 7 : Tensor _ _ _ S) ≤ 63 := by
  have h1 : tensorRank (Tensor.matMul 3 4 7 : Tensor _ _ _ S) ≤ 63 :=
    L1_rank_le S hq
  exact h1

theorem main (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 3) :
    OpenTanuki.bilinearRank (Catalogue.matrixMultiplication R 3 4 7) ≤ 63 := by
  rw [matrixMultiplication, Phase1.bilinearRank_tensorBilin]
  have hq : ((3 : ℤ) : R) = 0 := by
    have h := hcard ▸ Nat.cast_card_eq_zero R
    exact_mod_cast h
  exact bound R hq

end MatrixAlgebras.R002200