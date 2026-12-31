import Catalogue.MatrixAlgebras
import Catalogue.RankHelpers.ExplicitMaps
import OpenTanuki.Catalogue.StructuredMatMul
import OpenTanuki.Catalogue.MatMulCycle
import OpenTanuki.Standard.Strassen
import OpenTanuki.Standard.TwoByTwo
import OpenTanuki.Bilinear.Quantities

/-! Border rank is at most tensor rank, so the following bound on the tensor rank bounds the border rank. The tensor rank of `⟨5, 5, 6⟩` is at most `110`. -/

namespace MatrixAlgebras.R002419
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


/-! A decomposition of `⟨5, 5, 6⟩` into 110 products with integer coefficients. -/

def L1_part0 : List (Term 25 30 30 ℤ) := [
  ⟨[(6, 1)], [(9, 1), (21, 1)], [(6, 2), (9, 1), (18, 2), (21, 1)]⟩,
  ⟨[(5, -1), (6, 1), (8, 1), (9, 1), (16, -1), (21, 1)], [(0, -1), (3, 2), (10, 1), (22, 1)], [(6, 1), (18, 1), (24, -1), (28, 1)]⟩,
  ⟨[(3, 1), (8, -2), (14, -1), (18, 2)], [(7, -1), (8, -1), (9, -1), (10, -1), (19, -1), (20, -1), (21, -1), (22, -1), (25, 1), (27, 1)], [(2, -1), (5, -1), (12, -1), (14, 1), (15, -1), (17, 1)]⟩,
  ⟨[(6, -2), (16, 1), (21, -1)], [(0, -2), (2, 2), (3, 4), (6, -1), (8, 1), (9, 2), (12, -2), (14, 2), (15, 4), (18, -2), (20, 1), (21, 3), (22, -1), (26, 1), (27, 1), (28, 1)], [(6, 1), (18, 1)]⟩,
  ⟨[(1, -1), (3, 1), (6, 2), (8, -2), (16, -2), (18, 2)], [(19, -1), (25, 1)], [(0, 1), (1, -1), (2, -1), (3, 1), (5, -1), (12, -1), (13, 1), (14, 1), (15, -1), (17, 1)]⟩,
  ⟨[(2, 1), (6, -1), (7, -2), (16, 1), (17, 2)], [(7, 1), (9, 1)], [(0, -1), (2, 1), (3, -1), (18, 1), (20, -1), (21, 1), (24, 1), (26, -1), (27, 1)]⟩,
  ⟨[(3, -1), (4, -1), (8, 2), (9, 2), (18, -2), (19, -2), (24, 1)], [(6, -1), (7, -1), (9, 1), (10, -1), (18, -1), (19, -1), (21, 1), (22, -1), (25, 1), (27, 1)], [(0, 1), (24, 2), (27, 1)]⟩,
  ⟨[(4, 1), (9, -2), (14, 1), (19, 2)], [(5, 1), (17, 1), (29, 1)], [(2, 1), (5, 1)]⟩,
  ⟨[(2, 1), (7, -2), (12, 1), (17, 2), (22, -1)], [(0, 1), (3, -1), (4, 1), (12, 1), (15, -1), (16, 1), (18, 1), (21, -1), (22, 1)], [(12, 1)]⟩,
  ⟨[(24, 1)], [(0, 1), (2, -1), (3, -2), (5, 1), (12, 1), (14, -1), (15, -2), (17, 1), (24, 1), (26, -1), (27, -2), (29, 1)], [(0, 1), (24, 1), (26, 1), (29, 1)]⟩,
  ⟨[(6, -4), (8, 2), (9, 2), (16, 2), (18, -1), (19, -1), (21, -2), (23, 1), (24, 1)], [(0, -1), (2, 1), (3, 2), (12, -1), (14, 1), (15, 2), (24, -1), (26, 1), (27, 2)], [(26, 1), (29, 1)]⟩,
  ⟨[(13, 1), (14, 1)], [(1, 1), (3, 1), (7, 1), (8, 1), (9, 1), (10, 1), (13, 1), (15, 1), (19, 1), (20, 1), (21, 1), (22, 1)], [(12, 1), (15, 1)]⟩,
  ⟨[(0, -1), (3, 1), (4, 1), (5, 2), (7, -2), (10, -1), (13, 1), (14, 1), (15, -2), (17, 1), (18, 1), (19, 1), (20, 1), (22, -1)], [(2, 1), (7, 1), (19, 1)], [(7, 1), (19, 1), (26, 1)]⟩,
  ⟨[(6, -1), (8, 1), (9, 1)], [(2, 1), (3, 1), (4, 1), (5, 1), (11, 1), (14, 1), (15, 1), (16, 1), (17, 1), (23, 1), (26, 1), (27, 1), (28, 1)], [(6, 1), (8, 1), (11, 1), (18, 1), (20, 1), (23, 1)]⟩,
  ⟨[(0, 1), (2, -1), (10, 1), (12, -1), (15, 1), (17, -1)], [(3, 1)], [(6, 2), (9, 1), (10, -1), (17, 1), (18, 2), (21, 1), (22, -1), (24, -2), (27, -1)]⟩,
  ⟨[(6, -1), (7, 1), (8, 1), (9, -1), (17, -1), (19, 1)], [(2, -1), (5, 1), (14, -1), (15, -1), (16, -1), (17, 1), (20, -1), (23, 1)], [(0, -4), (1, 2), (3, -2), (6, 1), (7, -1), (8, -1), (9, 1), (18, 3), (19, -2), (20, -1), (21, 2)]⟩,
  ⟨[(2, -1), (7, 2), (17, -2), (22, 1)], [(12, 1), (15, -2)], [(12, 1), (24, 1), (26, 1)]⟩,
  ⟨[(5, -2), (7, 2), (15, 1), (17, -1), (20, -1), (22, 1)], [(1, -1), (2, 1)], [(7, 1), (19, 1)]⟩,
  ⟨[(1, -1), (2, -1), (3, 1), (4, 1), (6, 2), (7, 2), (8, -2), (9, -2), (11, -1), (12, -1), (13, 1), (14, 1), (16, -2), (17, -2), (18, 2), (19, 2), (21, 1), (22, 1), (23, -1), (24, -1)], [(6, 1), (9, -1), (10, 1)], [(24, 2), (25, -1), (27, 1)]⟩,
  ⟨[(2, 1), (3, -1), (4, -1), (7, -2), (8, 2), (9, 2), (12, 1), (13, -1), (14, -1), (17, 2), (18, -2), (19, -2), (22, -1), (23, 1), (24, 1)], [(3, 1), (6, 1), (9, -1), (10, 1), (17, 1), (18, 1), (21, -1), (22, 1)], [(24, 2), (27, 1)]⟩,
  ⟨[(0, -1), (4, 1), (5, 2), (9, -2), (15, -2), (19, 2)], [(2, -1), (5, 1), (28, 1)], [(0, -1), (2, -1), (4, 1), (5, -1), (12, 1), (14, 1), (16, -1), (17, 1)]⟩,
  ⟨[(6, 1), (8, -1), (9, 1), (19, -1)], [(2, 1), (3, 1), (4, 1), (5, -1), (14, 1), (15, 1), (16, 1), (17, -1), (23, -1), (26, 1), (27, 1), (28, 1)], [(0, 4), (1, -2), (3, 2), (6, -1), (7, 1), (8, 1), (9, -1), (11, 1), (18, -3), (19, 2), (20, 1), (21, -2), (23, 1)]⟩,
  ⟨[(0, -1), (5, 2), (9, -1), (15, -2), (19, 1)], [(1, -1), (3, -1), (4, 1), (28, 1)], [(0, 4), (1, -3), (3, 2), (4, -2), (6, -2), (7, 1), (9, -1), (10, 1), (18, -4), (19, 3), (21, -2), (22, 2), (25, 1)]⟩,
  ⟨[(1, 1), (3, -1), (6, -2), (8, 2), (14, 1), (16, 2), (18, -2)], [(7, -1), (8, -1), (9, -1), (10, -1), (19, -1), (25, 1)], [(2, -1), (5, -1), (12, -1), (13, 1), (14, 1), (15, -1), (17, 1)]⟩,
  ⟨[(1, 1), (3, -1), (6, -1), (8, 1), (9, -1), (11, 1), (13, -1), (16, 1), (18, -1), (19, 1)], [(5, 1), (17, 1), (23, 1)], [(2, -2), (5, -2), (20, 1), (23, 1), (26, 1), (29, 1)]⟩,
  ⟨[(0, -1), (2, 1), (5, 1), (7, -1), (10, -1), (12, 1), (15, -1), (17, 1)], [(1, 1), (3, 1)], [(0, 4), (1, -4), (3, 2), (4, -2), (6, -2), (7, 2), (9, -1), (10, 1), (18, -4), (19, 4), (21, -2), (22, 2)]⟩,
  ⟨[(1, 1), (3, -1), (5, 1), (6, -1), (8, 1), (9, -1), (11, 1), (13, -1), (15, -1), (16, 1), (18, -1), (19, 1)], [(2, -1), (22, 1)], [(2, -2), (5, -2), (12, 1), (14, 1), (16, -1), (17, 1), (20, 1), (23, 1), (26, 1), (29, 1)]⟩,
  ⟨[(0, 1), (5, -2), (15, 2)], [(4, 1), (28, 1)], [(0, 2), (1, -2), (3, 1), (4, -1), (18, -2), (19, 2), (21, -1), (22, 1), (24, -2), (25, 2), (27, -1), (28, 1)]⟩,
  ⟨[(2, -1), (17, -1)], [(15, 1), (16, 1)], [(6, -1), (7, 1), (8, 1), (9, -1), (12, 2), (13, -1), (15, 1), (18, -1), (19, 1), (20, 1), (21, -1), (24, 2), (25, -1), (27, 1)]⟩,
  ⟨[(0, -1), (2, 1), (5, 2), (7, -2), (10, -1), (12, 1), (15, -2), (17, 2), (20, 1), (22, -1)], [(0, 1), (1, 1), (3, -2), (4, 1), (7, 1), (19, 1)], [(28, 1)]⟩,
  ⟨[(9, 1), (19, -1)], [(1, -1), (2, -1), (3, -1), (4, 1), (5, 1), (13, -1), (14, -1), (15, -1), (16, 1), (17, 1), (23, 1), (25, -1), (26, -1), (27, -1), (28, 1)], [(1, -1), (19, 1), (25, 1)]⟩,
  ⟨[(6, -1), (7, -1), (8, 1), (9, 1)], [(2, -1), (5, 1), (8, -1), (11, 1), (14, -1), (15, -1), (16, -1), (17, 1), (20, -1), (23, 1)], [(6, 1), (8, 1), (18, 1), (20, 1)]⟩,
  ⟨[(1, 1), (3, -1), (6, -1), (7, 1), (8, 1), (9, -1), (16, 1), (17, -1), (18, -1), (19, 1)], [(2, -1), (5, 1), (20, -1), (23, 1)], [(5, -2), (17, 1), (23, 1), (29, 1)]⟩,
  ⟨[(0, 1), (3, -1), (4, -1), (5, -2), (8, 2), (9, 2), (10, 1), (13, -1), (14, -1), (15, 2), (18, -2), (19, -2), (20, -1), (23, 1), (24, 1)], [(7, 1), (19, 1)], [(25, 1), (26, 1)]⟩,
  ⟨[(1, -1), (3, 1), (6, 1), (8, -2), (11, -1), (13, 1), (16, -1), (18, 2)], [(7, 1), (8, 1), (9, 1), (10, 1), (20, 1), (22, 1)], [(2, -2), (5, -2), (12, -1), (14, 1), (15, -1), (17, 1), (20, 1), (23, 1), (26, 1), (29, 1)]⟩,
  ⟨[(2, -1), (7, 2), (10, 1), (12, -1), (17, -2), (22, 1)], [(0, 1), (3, -2), (4, 1), (16, 1)], [(12, 1), (28, 1)]⟩,
  ⟨[(2, 1), (10, -1), (12, 1), (17, 1)], [(3, -1), (16, 1)], [(6, -2), (7, 1), (9, -1), (10, 1), (12, 2), (13, -1), (15, 1), (18, -2), (19, 1), (21, -1), (22, 1), (24, 2), (25, -1), (27, 1)]⟩,
  ⟨[(2, -1), (7, 2), (17, -2)], [(2, -1), (5, 1), (7, -1), (9, -1), (14, -1), (16, 1), (17, 1), (26, -1), (29, 1)], [(0, 2), (1, -2), (3, 1), (4, -1), (12, -2), (13, 2), (15, -1), (16, 1)]⟩,
  ⟨[(2, -1), (7, 1), (10, 1), (12, -1), (17, -1)], [(1, 1), (3, 1), (16, 1)], [(0, 4), (1, -4), (3, 2), (4, -2), (6, -2), (7, 1), (9, -1), (10, 1), (13, 1), (18, -4), (19, 3), (21, -2), (22, 2), (25, 1)]⟩,
  ⟨[(4, -1), (6, 6), (8, -2), (9, 2), (14, 1), (16, -2), (19, -2), (21, 2), (24, 1)], [(18, -1), (21, 1), (22, -1), (24, 1), (27, -1), (28, 1)], [(0, 1), (6, 1), (18, 1)]⟩
]

def L1_part1 : List (Term 25 30 30 ℤ) := [
  ⟨[(5, -2), (7, 2), (15, 1), (17, -1), (20, -1), (22, 1)], [(17, 1)], [(24, 2), (27, 1), (29, 1)]⟩,
  ⟨[(1, 1), (3, -1), (4, -1), (6, -2), (8, 2), (16, 2), (18, -2), (19, -1)], [(7, -1), (19, -1), (25, 1)], [(0, 2), (1, -1), (3, 1), (24, 2), (25, -1), (27, 1)]⟩,
  ⟨[(10, 1)], [(2, 1), (4, 1), (16, 1)], [(12, -1), (16, 1)]⟩,
  ⟨[(5, -2), (8, 2), (9, 2), (15, 1), (18, -1), (19, -1), (20, -1), (23, 1), (24, 1)], [(0, 1), (3, -2), (5, 1), (17, 1)], [(24, -1), (28, 1)]⟩,
  ⟨[(6, 1), (8, -1), (9, -1), (16, -1), (18, 1), (19, 1), (21, 1), (23, -1)], [(0, -1), (2, 1), (3, 2), (5, -1), (12, -1), (14, 1), (15, 2), (17, -1), (23, -1), (24, -1), (26, 1), (27, 2)], [(0, 2), (18, -1), (26, 1), (29, 1)]⟩,
  ⟨[(0, 1), (5, -2), (9, 2), (15, 2), (19, -1)], [(3, 1), (4, 1), (28, 1)], [(0, 2), (1, -1), (3, 1), (6, -2), (7, 1), (9, -1), (10, 1), (18, -2), (19, 1), (21, -1), (22, 1), (24, 2), (25, -1), (27, 1)]⟩,
  ⟨[(12, 1)], [(14, 1)], [(14, 1)]⟩,
  ⟨[(21, -1), (23, 1)], [(6, 1), (7, 1), (9, -1), (10, 1)], [(0, 2), (18, -1), (24, 1), (25, -1), (27, 1)]⟩,
  ⟨[(6, 1), (16, -1), (21, 1), (23, -1)], [(6, 1), (7, 1), (9, -1), (10, 1), (18, 1), (21, -2), (22, 1)], [(0, 2), (18, -1), (24, 1), (27, 1)]⟩,
  ⟨[(5, 2), (8, -2), (9, -2), (15, -1), (18, 1), (19, 1), (20, 1), (23, -1), (24, -1)], [(5, 1), (17, 1)], [(17, 1), (24, -1), (28, 1), (29, 1)]⟩,
  ⟨[(2, 1), (3, -1), (4, -1), (5, -2), (8, 2), (9, 2), (12, 1), (13, -1), (14, -1), (15, 1), (17, 1), (18, -2), (19, -2), (20, -1), (23, 1), (24, 1)], [(3, 1), (17, 1)], [(17, 1), (24, -2), (27, -1)]⟩,
  ⟨[(0, 1), (3, -1), (4, -1), (5, -2), (8, 2), (9, 2), (10, 1), (13, -1), (14, -1), (15, 2), (18, -2), (19, -2), (20, -1), (23, 1), (24, 1)], [(3, -1), (5, 1)], [(17, 1)]⟩,
  ⟨[(2, 1), (4, -1), (7, -2), (9, 2), (17, 2), (19, -2)], [(2, -1), (5, 1), (26, -1), (29, 1)], [(5, -1), (17, 1)]⟩,
  ⟨[(2, 1), (12, 1), (13, -1), (14, -1), (17, 1)], [(1, 1), (3, 1), (7, 1), (13, 1), (15, 1), (19, 1)], [(7, 1), (12, 2), (13, -1), (15, 1), (19, 1), (24, 2), (25, -1), (27, 1)]⟩,
  ⟨[(5, 2), (8, -2), (9, -2), (15, -1), (18, 1), (19, 1)], [(10, 1), (22, 1)], [(0, 1), (2, 1), (4, -1), (6, -1), (8, -1), (10, 1), (12, 2), (14, 2), (16, -2), (18, -3), (20, -3), (22, 3), (24, -1), (26, -1), (28, 1)]⟩,
  ⟨[(1, -1), (6, 1), (16, -1)], [(8, -1), (10, -1), (11, 1), (20, -1), (22, -1), (23, 1)], [(0, -1), (2, 1), (3, -1), (11, -1), (12, 1), (14, -1), (15, 1), (17, 1), (23, -1), (29, 1)]⟩,
  ⟨[(1, -1), (6, -1), (8, 1), (9, 1), (11, -1), (16, -1)], [(5, 1), (11, 1), (17, 1), (23, 1)], [(8, -1), (11, -1), (20, -1), (23, -1), (26, 1), (29, 1)]⟩,
  ⟨[(1, -1), (5, -1), (6, 1), (8, 1), (9, 1), (16, -1)], [(2, -1), (5, 1), (10, 1), (22, 1)], [(0, 1), (2, 1), (4, -1), (11, -1), (12, -1), (14, -1), (16, 1), (17, 1), (23, -1), (29, 1)]⟩,
  ⟨[(1, -1), (3, 1), (4, 1), (6, 2), (8, -2), (9, -2), (16, -2), (18, 2), (19, 2), (24, -1)], [(6, -1), (7, -1), (9, 1), (10, -1), (19, -1), (25, 1)], [(0, 1), (24, 2), (25, -1), (27, 1)]⟩,
  ⟨[(1, 1), (3, -1), (6, -2), (8, 2), (11, 1), (13, -1), (16, 2), (18, -2)], [(7, 1), (8, 1), (9, 1), (10, 1)], [(2, -2), (5, -2), (12, -1), (13, 1), (14, 1), (15, -1), (17, 1), (20, 1), (23, 1), (26, 1), (29, 1)]⟩,
  ⟨[(2, 1), (7, -2), (17, 2), (24, -1)], [(2, -1), (5, 1), (12, 1), (14, -1), (15, -2), (17, 1), (26, -1), (29, 1)], [(0, 1), (24, 1), (26, 1)]⟩,
  ⟨[(0, 1), (4, -1), (5, -2), (9, 2), (14, -1), (15, 2), (19, -2)], [(2, -1), (28, 1)], [(2, -1), (5, -1), (12, 1), (14, 1), (16, -1), (17, 1)]⟩,
  ⟨[(0, 1), (2, -1), (5, -2), (7, 2), (10, 1), (12, -1), (15, 2), (17, -2), (20, -1), (22, 1)], [(1, 1), (7, 1), (19, 1)], [(7, 1), (19, 1), (25, -1), (28, 1)]⟩,
  ⟨[(1, -1), (3, 1), (6, 1), (7, -1), (8, -1), (9, 1), (11, -1), (13, 1), (16, -1), (17, 1), (18, 1), (19, -1)], [(2, -1), (5, 1), (17, 1), (20, -1), (23, 1)], [(2, -2), (5, -2), (17, 1), (20, 1), (23, 1), (26, 1), (29, 1)]⟩,
  ⟨[(11, 1), (13, -1), (14, -1)], [(1, 1), (7, 1), (8, 1), (9, 1), (10, 1), (13, 1), (19, 1)], [(12, 1), (13, -1), (15, 1)]⟩,
  ⟨[(0, -1), (3, 1), (4, 1), (10, -1), (13, 1), (14, 1), (15, -1), (18, 1), (19, 1)], [(2, 1)], [(7, -1), (12, -1), (14, -1), (16, 1), (19, -1), (26, -1)]⟩,
  ⟨[(0, -1), (5, 2), (15, -2), (24, 1)], [(0, -1), (3, 2), (28, 1)], [(0, 1), (28, 1)]⟩,
  ⟨[(6, -1), (16, 1), (21, -1)], [(6, 1), (9, -2), (10, 1), (18, 1), (21, -2), (22, 1)], [(6, 1), (18, 1), (24, 1), (27, 1)]⟩,
  ⟨[(2, -1), (7, 2), (12, -1), (13, 1), (14, 1), (17, -2), (22, 1)], [(1, 1), (3, 1), (6, 1), (7, 1), (9, -1), (10, 1), (13, 1), (15, 1), (18, 1), (19, 1), (21, -1), (22, 1)], [(12, 1), (24, 2), (27, 1)]⟩,
  ⟨[(2, 1), (7, -1), (12, 1), (13, -1), (14, -1), (17, 1)], [(1, 1), (3, 1), (13, 1), (15, 1)], [(7, -1), (13, 1), (19, -1), (25, 1)]⟩,
  ⟨[(5, -1), (6, -1), (8, 1), (9, 1), (15, 1), (16, 1), (18, -1), (19, -1), (21, -1), (23, 1)], [(0, -1), (3, 2), (22, 1)], [(0, 2), (18, -1), (24, -1), (28, 1)]⟩,
  ⟨[(3, 1), (4, 1), (8, -2), (18, 2), (19, 1)], [(7, -1), (19, -1), (25, 1), (27, 1)], [(0, 2), (1, -1), (3, 1), (7, 1), (19, 1), (24, 2), (25, -1), (27, 1)]⟩,
  ⟨[(1, 1), (6, -1), (7, 1), (8, -1), (9, -1), (16, 1)], [(2, -1), (5, 1), (8, -1), (11, 1), (20, -1), (23, 1)], [(11, -1), (17, 1), (23, -1), (29, 1)]⟩,
  ⟨[(6, -1), (8, 1), (14, 1)], [(20, -1), (21, -1), (22, -1), (26, 1), (27, 1), (28, 1)], [(0, -3), (2, -1), (5, -1), (6, -2), (12, 1), (14, 1), (17, 1), (18, -2)]⟩,
  ⟨[(3, 1), (4, 1), (8, -2), (9, -1), (18, 2), (19, 1)], [(25, 1), (27, 1)], [(1, 1), (7, -1), (19, -1), (25, 1)]⟩,
  ⟨[(2, -1), (7, 2), (9, -2), (17, -2), (19, 1)], [(2, -1), (5, 1), (14, -1), (15, -1), (16, -1), (17, 1), (26, -1), (29, 1)], [(0, 2), (1, -1), (3, 1), (6, -1), (7, 1), (8, 1), (9, -1), (18, -1), (19, 1), (20, 1), (21, -1), (24, 2), (25, -1), (27, 1)]⟩,
  ⟨[(1, -1), (3, 1), (6, 1), (8, -2), (16, -1), (18, 2)], [(7, -1), (8, -1), (9, -1), (10, -1), (11, 1), (20, -1), (22, -1), (23, 1)], [(0, 1), (2, -1), (3, 1), (5, -2), (12, -1), (14, 1), (15, -1), (17, 1), (23, 1), (29, 1)]⟩,
  ⟨[(6, 3), (8, -1), (9, -1), (16, -1), (21, 1)], [(0, -1), (2, 1), (3, 2), (5, 1), (11, 1), (12, -1), (14, 1), (15, 2), (17, 1), (23, 1), (24, -1), (26, 1), (27, 2)], [(6, 1), (18, 1), (26, 1), (29, 1)]⟩,
  ⟨[(9, 2), (19, -1)], [(2, -1), (3, -1), (4, -1), (5, 1), (14, -1), (15, -1), (16, -1), (17, 1), (26, -1), (27, -1), (28, -1), (29, 1)], [(0, 2), (1, -1), (3, 1), (6, -1), (7, 1), (8, 1), (9, -1), (11, 1), (18, -1), (19, 1), (20, 1), (21, -1), (23, 1), (24, 2), (25, -1), (27, 1)]⟩,
  ⟨[(6, 1), (8, -1), (14, 2), (16, -1), (18, 1), (21, 1), (23, -1)], [(18, 1), (20, -1), (21, -2), (24, -1), (26, 1), (27, 2)], [(0, -9), (6, -2), (12, 1), (18, 1)]⟩
]

def L1_part2 : List (Term 25 30 30 ℤ) := [
  ⟨[(1, 1), (6, -1), (11, 1), (16, 1)], [(8, 1), (10, 1), (20, 1), (22, 1)], [(8, -1), (11, -1), (12, -1), (14, 1), (15, -1), (17, 1), (20, -1), (23, -1), (26, 1), (29, 1)]⟩,
  ⟨[(1, 1), (6, -1), (7, -1), (8, 1), (9, 1), (11, 1), (16, 1)], [(2, -1), (5, 1), (8, -1), (11, 1), (17, 1), (20, -1), (23, 1)], [(8, -1), (11, -1), (17, 1), (20, -1), (23, -1), (26, 1), (29, 1)]⟩,
  ⟨[(2, -1), (7, 2), (9, -1), (17, -2), (19, 1)], [(2, -1), (5, 1), (13, -1), (14, -1), (15, -1), (16, 1), (17, 1), (26, -1), (29, 1)], [(0, -2), (1, 1), (2, 2), (3, -2), (6, 1), (7, -1), (8, -1), (9, 1), (18, 2), (19, -1), (20, -2), (21, 2), (25, 1)]⟩,
  ⟨[(5, -1), (9, 1), (15, 1), (19, -1)], [(1, -1), (3, -1), (4, 1), (22, 1)], [(0, 4), (1, -2), (3, 2), (4, -2), (6, -2), (7, 1), (9, -1), (10, 1), (18, -4), (19, 2), (21, -2), (22, 2)]⟩,
  ⟨[(2, -1), (4, 1), (7, 2), (9, -2), (14, 1), (17, -2), (19, 2)], [(2, -1), (5, 1), (17, 1), (26, -1), (29, 1)], [(2, -1), (5, -1), (17, 1)]⟩,
  ⟨[(2, 1), (7, -2), (17, 2)], [(2, -1), (5, 1), (7, -1), (9, -1), (14, -1), (17, 1), (26, -1), (29, 1)], [(0, 1), (1, -2), (2, 1), (4, -1), (12, -2), (13, 2), (15, -1), (16, 1), (18, 1), (20, -1), (21, 1), (24, 1), (26, -1), (27, 1)]⟩,
  ⟨[(6, -1), (8, 1), (14, -3), (16, 1), (18, -1), (21, -1), (23, 1)], [(18, 1), (20, -1), (21, -2), (24, -1), (26, 1), (27, 2)], [(0, -7), (6, -2), (12, 1)]⟩,
  ⟨[(5, 1), (6, 1), (8, -1), (9, -1)], [(3, 1), (4, 1), (10, 1), (22, 1)], [(10, 1), (22, 1)]⟩,
  ⟨[(2, -1), (11, -1), (12, -1), (13, 1), (14, 1), (17, -1)], [(1, 1), (7, 1), (13, 1), (19, 1)], [(12, 2), (13, -1), (15, 1), (24, 2), (25, -1), (27, 1)]⟩,
  ⟨[(5, -3), (8, 3), (9, 3), (15, 1), (18, -1), (19, -1)], [(10, 1), (22, 1)], [(6, -1), (8, -1), (10, 1), (12, 2), (14, 2), (16, -2), (18, -2), (20, -2), (22, 2)]⟩,
  ⟨[(2, 1), (7, -1), (17, 1)], [(13, -1), (15, -1), (16, 1)], [(0, -2), (2, 2), (3, -2), (6, 1), (7, -1), (8, -1), (9, 1), (13, 1), (18, 2), (19, -1), (20, -2), (21, 2), (25, 1)]⟩,
  ⟨[(0, -1), (3, 1), (4, 1), (5, 2), (8, -2), (9, -2), (15, -1), (18, 1), (19, 1)], [(2, -1), (5, 1)], [(0, 1), (2, 1), (4, -1), (12, -1), (14, -1), (16, 1)]⟩,
  ⟨[(7, 2), (8, -2), (9, -2), (17, -1), (18, 1), (19, 1), (22, 1), (23, -1), (24, -1)], [(2, 1), (7, 1), (12, -1), (14, 1), (15, 2), (19, 1)], [(26, 1)]⟩,
  ⟨[(6, 1), (8, -2), (18, 1)], [(7, -1), (21, 1)], [(0, -4), (1, 2), (3, -2), (7, -1), (18, 2), (19, -2), (21, 1)]⟩,
  ⟨[(4, 1), (6, -3), (8, 1), (9, -2), (14, 1), (16, 1), (19, 2), (21, -1), (24, -1)], [(18, -1), (21, 1), (22, -1), (24, 1), (27, -1), (28, 1)], [(0, 2), (6, 1), (18, 1)]⟩,
  ⟨[(3, -1), (8, 2), (18, -2)], [(7, -1), (8, -1), (9, -1), (10, -1), (11, 1), (19, -1), (20, -1), (21, -1), (22, -1), (23, 1), (25, 1), (27, 1)], [(0, 1), (2, -1), (3, 1), (5, -1), (12, -1), (14, 1), (15, -1), (17, 1)]⟩,
  ⟨[(6, 1), (8, -1)], [(20, -1), (21, -1), (22, -1), (26, 1), (27, 1), (28, 1)], [(0, -7), (1, 2), (2, -1), (3, -2), (5, -1), (6, -1), (7, -1), (9, 1), (12, 1), (14, 1), (17, 1), (18, 1), (19, -2), (21, 2)]⟩,
  ⟨[(1, 1), (3, -1), (6, -2), (8, 2), (16, 2), (18, -2)], [(7, -1), (8, -1), (9, -1), (10, -1), (11, 1)], [(5, -1), (23, 1), (29, 1)]⟩,
  ⟨[(6, 1), (7, 1), (8, -1), (9, -1), (16, -1), (17, -1), (18, 1), (19, 1), (21, 1), (23, -1)], [(2, -1), (5, 1), (12, 1), (14, -1), (15, -2), (17, 1), (20, -1), (23, 1)], [(0, 2), (18, -1), (26, 1)]⟩,
  ⟨[(2, 1), (7, -2), (10, -1), (12, 1), (17, 2)], [(16, 1)], [(0, 4), (1, -4), (3, 2), (4, -2), (12, -2), (13, 2), (15, -1), (16, 1), (18, -2), (19, 2), (21, -1), (22, 1), (24, -2), (25, 2), (27, -1), (28, 1)]⟩,
  ⟨[(1, -1), (3, 1), (5, -1), (6, 1), (8, -1), (9, 1), (15, 1), (16, -1), (18, 1), (19, -1)], [(2, -1), (5, 1), (22, 1)], [(0, -1), (2, -1), (4, 1), (5, -2), (12, 1), (14, 1), (16, -1), (17, 1), (23, 1), (29, 1)]⟩,
  ⟨[(6, -1), (7, 1), (8, -1), (9, -1), (16, 1), (21, -1)], [(2, -1), (5, 1), (8, -1), (11, 1), (12, 1), (14, -1), (15, -2), (17, 1), (20, -1), (23, 1)], [(6, 1), (18, 1), (26, 1)]⟩,
  ⟨[(8, -1), (18, 1)], [(19, 1), (21, 1)], [(1, -2), (7, 1), (19, 2)]⟩,
  ⟨[(7, -1), (9, 1), (17, 1), (19, -1)], [(2, -1), (5, 1), (13, -1), (14, -1), (15, -1), (16, 1), (17, 1), (20, -1), (23, 1)], [(0, -2), (1, 2), (2, 2), (3, -2), (6, 1), (7, -1), (8, -1), (9, 1), (18, 2), (19, -2), (20, -2), (21, 2)]⟩,
  ⟨[(2, 1), (7, -2), (11, 1), (12, 1), (13, -1), (14, -1), (17, 2), (22, -1)], [(1, 1), (6, 1), (7, 1), (9, -1), (10, 1), (13, 1), (19, 1)], [(12, 1), (24, 2), (25, -1), (27, 1)]⟩,
  ⟨[(9, -1), (19, 1)], [(23, -1), (29, 1)], [(0, 2), (1, -1), (2, -2), (3, 2), (5, -2), (6, -1), (7, 1), (8, 1), (9, -1), (11, 1), (18, -2), (19, 1), (20, 2), (21, -2), (23, 2), (25, -1)]⟩,
  ⟨[(5, 1), (6, -1), (8, 1), (9, -1), (15, -1), (19, 1)], [(3, 1), (4, 1), (22, 1)], [(0, 4), (1, -2), (3, 2), (6, -2), (7, 1), (9, -1), (10, 1), (18, -4), (19, 2), (21, -2), (22, 1)]⟩,
  ⟨[(5, -1), (6, -1), (8, 1), (9, 1), (15, 1), (16, 1), (18, -1), (19, -1)], [(10, 1)], [(0, 1), (2, 1), (4, -1), (18, -1), (20, -1), (22, 1), (24, -1), (26, -1), (28, 1)]⟩,
  ⟨[(1, -1), (5, 1), (6, 1), (8, -1), (9, -1), (11, -1), (16, -1)], [(2, -1), (10, 1), (22, 1)], [(8, -1), (11, -1), (12, 1), (14, 1), (16, -1), (17, 1), (20, -1), (23, -1), (26, 1), (29, 1)]⟩,
  ⟨[(6, 2), (8, -2), (16, -1), (18, 1)], [(7, 1)], [(0, -4), (1, 2), (3, -2), (18, 2), (19, -1), (21, 1)]⟩
]

def L1_terms : List (Term 25 30 30 ℤ) :=
  L1_part0 ++ L1_part1 ++ L1_part2

theorem L1_slice0 : checkSlice L1_terms 0 ((mmTarget 5 5 6 1 0 (fun _ => [])) 0) = true :=
  checkSlice_of_pack 8192 L1_terms 0 ((mmTarget 5 5 6 1 0 (fun _ => [])) 0) (by decide +kernel) (by decide +kernel)

theorem L1_slice1 : checkSlice L1_terms 1 ((mmTarget 5 5 6 1 0 (fun _ => [])) 1) = true :=
  checkSlice_of_pack 8192 L1_terms 1 ((mmTarget 5 5 6 1 0 (fun _ => [])) 1) (by decide +kernel) (by decide +kernel)

theorem L1_slice2 : checkSlice L1_terms 2 ((mmTarget 5 5 6 1 0 (fun _ => [])) 2) = true :=
  checkSlice_of_pack 8192 L1_terms 2 ((mmTarget 5 5 6 1 0 (fun _ => [])) 2) (by decide +kernel) (by decide +kernel)

theorem L1_slice3 : checkSlice L1_terms 3 ((mmTarget 5 5 6 1 0 (fun _ => [])) 3) = true :=
  checkSlice_of_pack 8192 L1_terms 3 ((mmTarget 5 5 6 1 0 (fun _ => [])) 3) (by decide +kernel) (by decide +kernel)

theorem L1_slice4 : checkSlice L1_terms 4 ((mmTarget 5 5 6 1 0 (fun _ => [])) 4) = true :=
  checkSlice_of_pack 8192 L1_terms 4 ((mmTarget 5 5 6 1 0 (fun _ => [])) 4) (by decide +kernel) (by decide +kernel)

theorem L1_slice5 : checkSlice L1_terms 5 ((mmTarget 5 5 6 1 0 (fun _ => [])) 5) = true :=
  checkSlice_of_pack 8192 L1_terms 5 ((mmTarget 5 5 6 1 0 (fun _ => [])) 5) (by decide +kernel) (by decide +kernel)

theorem L1_slice6 : checkSlice L1_terms 6 ((mmTarget 5 5 6 1 0 (fun _ => [])) 6) = true :=
  checkSlice_of_pack 8192 L1_terms 6 ((mmTarget 5 5 6 1 0 (fun _ => [])) 6) (by decide +kernel) (by decide +kernel)

theorem L1_slice7 : checkSlice L1_terms 7 ((mmTarget 5 5 6 1 0 (fun _ => [])) 7) = true :=
  checkSlice_of_pack 8192 L1_terms 7 ((mmTarget 5 5 6 1 0 (fun _ => [])) 7) (by decide +kernel) (by decide +kernel)

theorem L1_slice8 : checkSlice L1_terms 8 ((mmTarget 5 5 6 1 0 (fun _ => [])) 8) = true :=
  checkSlice_of_pack 8192 L1_terms 8 ((mmTarget 5 5 6 1 0 (fun _ => [])) 8) (by decide +kernel) (by decide +kernel)

theorem L1_slice9 : checkSlice L1_terms 9 ((mmTarget 5 5 6 1 0 (fun _ => [])) 9) = true :=
  checkSlice_of_pack 8192 L1_terms 9 ((mmTarget 5 5 6 1 0 (fun _ => [])) 9) (by decide +kernel) (by decide +kernel)

theorem L1_slice10 : checkSlice L1_terms 10 ((mmTarget 5 5 6 1 0 (fun _ => [])) 10) = true :=
  checkSlice_of_pack 8192 L1_terms 10 ((mmTarget 5 5 6 1 0 (fun _ => [])) 10) (by decide +kernel) (by decide +kernel)

theorem L1_slice11 : checkSlice L1_terms 11 ((mmTarget 5 5 6 1 0 (fun _ => [])) 11) = true :=
  checkSlice_of_pack 8192 L1_terms 11 ((mmTarget 5 5 6 1 0 (fun _ => [])) 11) (by decide +kernel) (by decide +kernel)

theorem L1_slice12 : checkSlice L1_terms 12 ((mmTarget 5 5 6 1 0 (fun _ => [])) 12) = true :=
  checkSlice_of_pack 8192 L1_terms 12 ((mmTarget 5 5 6 1 0 (fun _ => [])) 12) (by decide +kernel) (by decide +kernel)

theorem L1_slice13 : checkSlice L1_terms 13 ((mmTarget 5 5 6 1 0 (fun _ => [])) 13) = true :=
  checkSlice_of_pack 8192 L1_terms 13 ((mmTarget 5 5 6 1 0 (fun _ => [])) 13) (by decide +kernel) (by decide +kernel)

theorem L1_slice14 : checkSlice L1_terms 14 ((mmTarget 5 5 6 1 0 (fun _ => [])) 14) = true :=
  checkSlice_of_pack 8192 L1_terms 14 ((mmTarget 5 5 6 1 0 (fun _ => [])) 14) (by decide +kernel) (by decide +kernel)

theorem L1_slice15 : checkSlice L1_terms 15 ((mmTarget 5 5 6 1 0 (fun _ => [])) 15) = true :=
  checkSlice_of_pack 8192 L1_terms 15 ((mmTarget 5 5 6 1 0 (fun _ => [])) 15) (by decide +kernel) (by decide +kernel)

theorem L1_slice16 : checkSlice L1_terms 16 ((mmTarget 5 5 6 1 0 (fun _ => [])) 16) = true :=
  checkSlice_of_pack 8192 L1_terms 16 ((mmTarget 5 5 6 1 0 (fun _ => [])) 16) (by decide +kernel) (by decide +kernel)

theorem L1_slice17 : checkSlice L1_terms 17 ((mmTarget 5 5 6 1 0 (fun _ => [])) 17) = true :=
  checkSlice_of_pack 8192 L1_terms 17 ((mmTarget 5 5 6 1 0 (fun _ => [])) 17) (by decide +kernel) (by decide +kernel)

theorem L1_slice18 : checkSlice L1_terms 18 ((mmTarget 5 5 6 1 0 (fun _ => [])) 18) = true :=
  checkSlice_of_pack 8192 L1_terms 18 ((mmTarget 5 5 6 1 0 (fun _ => [])) 18) (by decide +kernel) (by decide +kernel)

theorem L1_slice19 : checkSlice L1_terms 19 ((mmTarget 5 5 6 1 0 (fun _ => [])) 19) = true :=
  checkSlice_of_pack 8192 L1_terms 19 ((mmTarget 5 5 6 1 0 (fun _ => [])) 19) (by decide +kernel) (by decide +kernel)

theorem L1_slice20 : checkSlice L1_terms 20 ((mmTarget 5 5 6 1 0 (fun _ => [])) 20) = true :=
  checkSlice_of_pack 8192 L1_terms 20 ((mmTarget 5 5 6 1 0 (fun _ => [])) 20) (by decide +kernel) (by decide +kernel)

theorem L1_slice21 : checkSlice L1_terms 21 ((mmTarget 5 5 6 1 0 (fun _ => [])) 21) = true :=
  checkSlice_of_pack 8192 L1_terms 21 ((mmTarget 5 5 6 1 0 (fun _ => [])) 21) (by decide +kernel) (by decide +kernel)

theorem L1_slice22 : checkSlice L1_terms 22 ((mmTarget 5 5 6 1 0 (fun _ => [])) 22) = true :=
  checkSlice_of_pack 8192 L1_terms 22 ((mmTarget 5 5 6 1 0 (fun _ => [])) 22) (by decide +kernel) (by decide +kernel)

theorem L1_slice23 : checkSlice L1_terms 23 ((mmTarget 5 5 6 1 0 (fun _ => [])) 23) = true :=
  checkSlice_of_pack 8192 L1_terms 23 ((mmTarget 5 5 6 1 0 (fun _ => [])) 23) (by decide +kernel) (by decide +kernel)

theorem L1_slice24 : checkSlice L1_terms 24 ((mmTarget 5 5 6 1 0 (fun _ => [])) 24) = true :=
  checkSlice_of_pack 8192 L1_terms 24 ((mmTarget 5 5 6 1 0 (fun _ => [])) 24) (by decide +kernel) (by decide +kernel)

theorem L1_checked : check L1_terms (mmTarget 5 5 6 1 0 (fun _ => [])) = true := by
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
  · exact L1_slice12
  · exact L1_slice13
  · exact L1_slice14
  · exact L1_slice15
  · exact L1_slice16
  · exact L1_slice17
  · exact L1_slice18
  · exact L1_slice19
  · exact L1_slice20
  · exact L1_slice21
  · exact L1_slice22
  · exact L1_slice23
  · exact L1_slice24

theorem L1_length : L1_terms.length = 110 := by
  decide +kernel

theorem L1_rank_le (S : Type) [CommRing S] :
    tensorRank (Tensor.matMul 5 5 6 : Tensor _ _ _ S) ≤ 110 :=
  (rank_le_of_check (m := 5) (n := 5) (p := 6) 1 0 (fun _ => []) L1_terms L1_checked S
    (by simp) (by simp)).trans_eq
    L1_length

theorem bound (S : Type) [CommRing S] :
    tensorRank (Tensor.matMul 5 5 6 : Tensor _ _ _ S) ≤ 110 := by
  have h1 : tensorRank (Tensor.matMul 5 5 6 : Tensor _ _ _ S) ≤ 110 :=
    L1_rank_le S
  exact h1

theorem rank_main (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 2) :
    OpenTanuki.bilinearRank (Catalogue.matrixMultiplication R 5 5 6) ≤ 113 := by
  rw [matrixMultiplication, Phase1.bilinearRank_tensorBilin]
  have _hcard := hcard
  exact (bound R).trans (by norm_num)

theorem main (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 2) :
    OpenTanuki.bilinearBorderRank (Catalogue.matrixMultiplication R 5 5 6) ≤ 113 := by
  exact (OpenTanuki.bilinearBorderRank_le_bilinearRank _).trans ((rank_main R hcard))

end MatrixAlgebras.R002419