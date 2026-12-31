import Catalogue.MatrixAlgebras
import Catalogue.RankHelpers.ExplicitMaps
import OpenTanuki.Catalogue.StructuredMatMul
import OpenTanuki.Catalogue.MatMulCycle
import OpenTanuki.Standard.Strassen
import OpenTanuki.Standard.TwoByTwo

/-! The tensor rank of `⟨3, 19, 19⟩` is at most `807`. -/

namespace MatrixAlgebras.R001986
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



/-- The rank of `⟨m, a + b, p⟩` is at most the sum of the ranks of `⟨m, a, p⟩` and `⟨m, b, p⟩`. -/
theorem rank_add_n {S : Type} [CommRing S] (m a b p : ℕ) :
    tensorRank (Tensor.matMul m (a + b) p : Tensor _ _ _ S) ≤
      tensorRank (Tensor.matMul m a p : Tensor _ _ _ S) +
        tensorRank (Tensor.matMul m b p : Tensor _ _ _ S) := by
  rw [Tensor.tensorRank_matMul_cycle p m (a + b), Tensor.tensorRank_matMul_cycle p m a,
    Tensor.tensorRank_matMul_cycle p m b]
  exact tensorRank_matMul_add_right_le p m a b


/-- The rank of `⟨m, n, a + b⟩` is at most the sum of the ranks of `⟨m, n, a⟩` and `⟨m, n, b⟩`. -/
theorem rank_add_p {S : Type} [CommRing S] (m n a b : ℕ) :
    tensorRank (Tensor.matMul m n (a + b) : Tensor _ _ _ S) ≤
      tensorRank (Tensor.matMul m n a : Tensor _ _ _ S) +
        tensorRank (Tensor.matMul m n b : Tensor _ _ _ S) :=
  tensorRank_matMul_add_right_le m n a b

/-! A decomposition of `2` times `⟨3, 4, 6⟩` into 54 products with integer coefficients. -/

def L1_part0 : List (Term 12 24 18 ℤ) := [
  ⟨[(0, 1), (1, 1), (2, -1), (4, -1), (5, -1), (6, 1)], [(3, -1), (6, -1), (9, -1), (12, 1), (18, -1)], [(9, 1), (11, -1)]⟩,
  ⟨[(2, 1), (3, 1), (10, 1), (11, 1)], [(7, -1), (13, 1), (17, 2), (19, 1)], [(1, 1)]⟩,
  ⟨[(4, -1), (8, 1)], [(1, -1), (2, 1), (3, -1), (5, -1), (7, 1), (8, -1), (15, -1), (17, -1), (21, -1), (23, -1)], [(14, 2)]⟩,
  ⟨[(4, -1), (5, -1), (7, -1), (8, 1), (9, 1), (11, 1)], [(0, -1), (4, 1), (7, 1), (8, -1), (12, -1), (13, 1), (14, -1), (16, 1), (18, -1), (19, 1), (20, -1), (22, 1)], [(12, -1)]⟩,
  ⟨[(0, -1), (1, 1), (3, -1), (8, -1), (9, 1), (11, -1)], [(10, -1), (11, -1), (16, 1), (17, -1), (22, 1), (23, 1)], [(5, -1)]⟩,
  ⟨[(0, 1), (1, 1), (3, 1), (8, 1), (9, -1), (11, 1)], [(3, -1), (11, -1), (15, -1), (17, -1), (21, -1), (23, -1)], [(5, -1), (15, -1), (17, 1)]⟩,
  ⟨[(4, -1), (5, 1), (7, 1)], [(3, 1), (15, 1), (21, -1)], [(7, 1), (8, 1), (9, -1), (15, -1)]⟩,
  ⟨[(0, 1), (1, 1), (3, -1), (6, 1), (7, 1)], [(6, 1), (10, -1), (12, 1), (16, 1), (18, -1), (22, 1)], [(0, 1), (6, 1), (10, 1)]⟩,
  ⟨[(0, -1), (1, 1), (3, 1), (8, -1), (9, 1), (11, 1)], [(1, -1), (10, -1), (13, -1), (16, 1), (19, 1), (22, -1)], [(13, 1), (14, 1)]⟩,
  ⟨[(4, -1), (5, 1), (7, 1), (10, 1), (11, -1)], [(0, 1), (4, -1), (6, -1), (10, 1), (15, -2), (17, -2)], [(10, 1), (15, -1)]⟩,
  ⟨[(4, -1), (5, -1), (7, -1), (10, -1), (11, 1)], [(0, -1), (4, 1), (10, 1), (12, -1), (18, 1)], [(10, -1), (12, 1)]⟩,
  ⟨[(4, -2), (8, 1), (9, 1), (10, -1)], [(1, -1), (8, -1), (13, -1), (14, 1), (19, 1), (20, -1)], [(7, 1), (14, -1)]⟩,
  ⟨[(0, 1), (1, 1), (3, 1), (8, 1), (9, 1), (11, 1)], [(1, 1), (7, 1), (11, 1), (17, -1), (23, 1)], [(15, -1), (17, 1)]⟩,
  ⟨[(0, 1), (1, -1), (3, -1), (10, -1), (11, -1)], [(1, -1), (7, 1), (8, -1), (14, -1), (20, -1)], [(1, -1), (13, 1), (14, 1)]⟩,
  ⟨[(0, -1), (1, 1), (3, -1), (4, 1), (5, -1), (7, 1)], [(0, -1), (2, 1), (6, 1), (14, 1), (20, 1)], [(2, -1)]⟩,
  ⟨[(4, -1), (5, 1), (6, 1)], [(15, -2), (17, -2)], [(3, -1), (9, -1), (10, -1)]⟩,
  ⟨[(0, 1), (1, 1), (2, -1), (4, -1), (5, 1), (6, 1)], [(9, -1), (15, 1), (17, 2), (21, 1)], [(3, -1), (9, -1), (11, 1)]⟩,
  ⟨[(8, -1), (9, -1), (10, 1)], [(1, 1), (7, 1)], [(7, -1), (13, -1), (15, -1), (17, 1)]⟩,
  ⟨[(8, -1), (9, -1), (11, 1)], [(5, -1), (17, -1), (23, 1)], [(11, 1), (12, -1), (16, -1), (17, 1)]⟩,
  ⟨[(4, -1), (5, -1), (7, -1), (8, 1), (9, 1), (10, -1)], [(6, 1), (7, 1), (8, -1), (10, -1), (12, -1), (13, 1), (14, -1), (16, 1), (18, -1), (19, 1), (20, -1), (22, 1)], [(7, -1), (12, 1)]⟩,
  ⟨[(0, 1), (1, 1), (3, -1), (4, 1), (5, -1), (7, 1)], [(0, -1), (2, 1), (6, 1), (8, 1)], [(2, 1), (6, -1), (10, -1)]⟩,
  ⟨[(8, 1), (9, -1), (10, -1)], [(0, 1), (4, -1), (6, -1), (10, 1)], [(4, 1), (15, -1), (16, -1)]⟩,
  ⟨[(10, 1), (11, -1)], [(10, 1), (16, -1), (22, 1)], [(10, -1), (13, -1), (14, -1), (16, -1)]⟩,
  ⟨[(2, -1), (3, 1), (4, -1), (5, 1), (6, 1)], [(3, 1), (8, -1), (14, -1), (15, 1), (20, -1), (21, -1)], [(3, -1), (7, -1), (8, -1)]⟩,
  ⟨[(4, 2), (8, -1), (9, -1), (11, 1)], [(3, -1), (5, -1), (7, 1), (8, -1), (13, 1), (14, -1), (15, -1), (17, -1), (19, -1), (20, 1), (21, -1), (23, -1)], [(11, -1), (14, 1)]⟩,
  ⟨[(0, 1), (1, 1), (2, -1)], [(17, -2)], [(1, -1), (3, -1), (5, 1), (9, -1), (11, 1)]⟩,
  ⟨[(0, -1), (1, 1), (3, 1), (8, -1), (9, 1), (10, 1)], [(7, 1), (10, 1), (13, 1), (16, -1), (19, -1), (22, 1)], [(4, 1), (13, 1), (14, 1)]⟩,
  ⟨[(0, 1), (1, -1), (2, -1), (4, -1), (5, 1), (6, 1)], [(3, 1), (8, -1), (9, -1), (14, -1), (20, -1)], [(3, 1)]⟩,
  ⟨[(0, 1), (1, 1), (3, -1)], [(10, -1), (16, 1), (22, 1)], [(0, -1), (4, -1), (5, 1), (6, -1), (10, -1)]⟩,
  ⟨[(0, -1), (1, -1), (3, -1)], [(3, -1), (15, -1), (21, -1)], [(0, -1), (3, 1), (5, -1), (15, -1), (17, 1)]⟩,
  ⟨[(2, 1), (3, -1)], [(7, 1), (13, 1), (19, -1)], [(1, 1), (2, 1), (4, 1), (7, 1), (8, 1)]⟩,
  ⟨[(6, 1), (7, -1), (10, -1), (11, 1)], [(6, 1), (10, -1), (12, 1), (15, 2), (16, -1), (17, 2), (18, -1), (22, 1)], [(10, -1)]⟩,
  ⟨[(0, 1), (1, -1), (3, -1)], [(8, -1), (14, -1), (20, -1)], [(1, 1), (2, 1), (3, -1), (13, -1), (14, -1)]⟩,
  ⟨[(4, -1), (5, 1), (7, 1), (8, 1), (9, -1), (11, -1)], [(0, 1), (4, -1), (6, -1), (9, -1), (10, 1), (11, -1), (15, -1), (17, -1), (21, -1), (23, -1)], [(15, 1)]⟩,
  ⟨[(0, -2)], [(0, -1), (6, 1)], [(0, 1), (2, 1), (4, 1), (12, -1), (16, -1)]⟩,
  ⟨[(4, 1), (5, 1), (6, -1), (8, -1), (9, -1), (10, 1)], [(6, -1), (10, 1), (12, 1), (13, -2), (14, 2), (16, -1), (18, 1), (22, -1)], [(7, 1)]⟩,
  ⟨[(2, -1), (3, 1), (6, 1), (7, -1)], [(3, -1), (8, 1), (14, -1), (15, -1), (20, 1), (21, 1)], [(7, -1), (8, -1)]⟩,
  ⟨[(4, -1), (5, -1), (7, 1), (8, 1), (9, 1), (11, -1)], [(7, 1), (8, -1), (9, 1), (11, 1), (13, 1), (14, -1), (15, -1), (17, -1), (19, -1), (20, 1), (21, -1), (23, -1)], [(11, -1)]⟩,
  ⟨[(2, 1), (3, -1), (4, 1), (5, -1), (7, 1)], [(7, -1), (13, -1), (14, 2), (19, 1)], [(2, 1), (7, 1), (8, 1)]⟩,
  ⟨[(6, 1), (7, 1)], [(6, -1), (10, 1), (12, 1), (16, -1), (18, 1), (22, -1)], [(0, 1), (6, 1), (7, 1)]⟩
]

def L1_part1 : List (Term 12 24 18 ℤ) := [
  ⟨[(4, -1), (5, 1), (7, -1)], [(7, -1), (8, 1), (13, -1), (14, 1), (19, 1), (20, -1)], [(2, 1), (8, 1), (11, 1)]⟩,
  ⟨[(4, -1), (5, 1), (7, 1), (8, 1), (9, 1), (11, -1)], [(3, -1), (9, -1), (11, -1), (17, 1), (23, -1)], [(11, -1), (15, -1)]⟩,
  ⟨[(8, 1), (9, -1), (11, 1)], [(3, 1), (5, 1), (15, 1), (17, 1), (21, 1), (23, 1)], [(5, -1), (14, 1), (17, 1)]⟩,
  ⟨[(2, 1), (3, 1), (6, -1), (7, -1)], [(3, -1), (6, -1), (12, -1), (15, -1), (18, -1), (21, -1)], [(0, -1)]⟩,
  ⟨[(0, 1), (1, -1), (2, -1), (8, 1), (9, -1), (10, -1)], [(7, -1), (13, -1), (16, 2), (19, 1)], [(4, -1)]⟩,
  ⟨[(10, 1), (11, 1)], [(7, 1), (8, -1), (13, 1), (14, -1), (19, 1), (20, -1)], [(1, -1), (12, 1), (13, 1)]⟩,
  ⟨[(0, 1), (1, 1), (2, -1), (6, 1), (7, 1)], [(3, 1), (6, 1), (12, -1), (15, 1), (18, 1), (21, 1)], [(0, 1), (9, 1), (11, -1)]⟩,
  ⟨[(0, -2), (8, -2)], [(4, 1), (5, 1), (10, 1), (17, 1), (23, -1)], [(12, -1), (16, -1)]⟩,
  ⟨[(0, 2), (8, 1), (9, -1), (11, 1)], [(5, -1), (10, -1), (16, 1), (17, -1), (22, 1), (23, 1)], [(5, -1), (12, 1), (16, 1)]⟩,
  ⟨[(0, -1), (1, -1), (3, 1), (4, 1), (5, 1), (7, -1)], [(0, 1), (2, -1), (8, -1), (12, 1), (18, -1)], [(6, 1), (10, 1)]⟩,
  ⟨[(4, 1), (5, 1), (7, 1)], [(6, -1), (12, 1), (18, -1)], [(6, -1), (9, 1), (11, -1), (12, -1)]⟩,
  ⟨[(0, 1), (1, 1), (3, 1), (10, 1), (11, 1)], [(1, 1), (7, 1), (17, -2)], [(1, 1), (15, 1), (17, -1)]⟩,
  ⟨[(4, -2)], [(2, -1), (8, -1)], [(6, 1), (8, 1), (10, 1), (14, 1)]⟩,
  ⟨[(0, -2), (8, -1), (9, 1), (10, 1)], [(0, -1), (4, 1), (6, 1), (16, 1), (22, 1)], [(4, -1), (12, 1), (16, 1)]⟩
]

def L1_terms : List (Term 12 24 18 ℤ) :=
  L1_part0 ++ L1_part1

theorem L1_slice0 : checkSlice L1_terms 0 ((mmTarget 3 4 6 2 0 (fun _ => [])) 0) = true :=
  checkSlice_of_pack 1024 L1_terms 0 ((mmTarget 3 4 6 2 0 (fun _ => [])) 0) (by decide +kernel) (by decide +kernel)

theorem L1_slice1 : checkSlice L1_terms 1 ((mmTarget 3 4 6 2 0 (fun _ => [])) 1) = true :=
  checkSlice_of_pack 1024 L1_terms 1 ((mmTarget 3 4 6 2 0 (fun _ => [])) 1) (by decide +kernel) (by decide +kernel)

theorem L1_slice2 : checkSlice L1_terms 2 ((mmTarget 3 4 6 2 0 (fun _ => [])) 2) = true :=
  checkSlice_of_pack 1024 L1_terms 2 ((mmTarget 3 4 6 2 0 (fun _ => [])) 2) (by decide +kernel) (by decide +kernel)

theorem L1_slice3 : checkSlice L1_terms 3 ((mmTarget 3 4 6 2 0 (fun _ => [])) 3) = true :=
  checkSlice_of_pack 1024 L1_terms 3 ((mmTarget 3 4 6 2 0 (fun _ => [])) 3) (by decide +kernel) (by decide +kernel)

theorem L1_slice4 : checkSlice L1_terms 4 ((mmTarget 3 4 6 2 0 (fun _ => [])) 4) = true :=
  checkSlice_of_pack 1024 L1_terms 4 ((mmTarget 3 4 6 2 0 (fun _ => [])) 4) (by decide +kernel) (by decide +kernel)

theorem L1_slice5 : checkSlice L1_terms 5 ((mmTarget 3 4 6 2 0 (fun _ => [])) 5) = true :=
  checkSlice_of_pack 1024 L1_terms 5 ((mmTarget 3 4 6 2 0 (fun _ => [])) 5) (by decide +kernel) (by decide +kernel)

theorem L1_slice6 : checkSlice L1_terms 6 ((mmTarget 3 4 6 2 0 (fun _ => [])) 6) = true :=
  checkSlice_of_pack 1024 L1_terms 6 ((mmTarget 3 4 6 2 0 (fun _ => [])) 6) (by decide +kernel) (by decide +kernel)

theorem L1_slice7 : checkSlice L1_terms 7 ((mmTarget 3 4 6 2 0 (fun _ => [])) 7) = true :=
  checkSlice_of_pack 1024 L1_terms 7 ((mmTarget 3 4 6 2 0 (fun _ => [])) 7) (by decide +kernel) (by decide +kernel)

theorem L1_slice8 : checkSlice L1_terms 8 ((mmTarget 3 4 6 2 0 (fun _ => [])) 8) = true :=
  checkSlice_of_pack 1024 L1_terms 8 ((mmTarget 3 4 6 2 0 (fun _ => [])) 8) (by decide +kernel) (by decide +kernel)

theorem L1_slice9 : checkSlice L1_terms 9 ((mmTarget 3 4 6 2 0 (fun _ => [])) 9) = true :=
  checkSlice_of_pack 1024 L1_terms 9 ((mmTarget 3 4 6 2 0 (fun _ => [])) 9) (by decide +kernel) (by decide +kernel)

theorem L1_slice10 : checkSlice L1_terms 10 ((mmTarget 3 4 6 2 0 (fun _ => [])) 10) = true :=
  checkSlice_of_pack 1024 L1_terms 10 ((mmTarget 3 4 6 2 0 (fun _ => [])) 10) (by decide +kernel) (by decide +kernel)

theorem L1_slice11 : checkSlice L1_terms 11 ((mmTarget 3 4 6 2 0 (fun _ => [])) 11) = true :=
  checkSlice_of_pack 1024 L1_terms 11 ((mmTarget 3 4 6 2 0 (fun _ => [])) 11) (by decide +kernel) (by decide +kernel)

theorem L1_checked : check L1_terms (mmTarget 3 4 6 2 0 (fun _ => [])) = true := by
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

theorem L1_length : L1_terms.length = 54 := by
  decide +kernel

theorem L1_rank_le (S : Type) [CommRing S] (hD : IsUnit ((2 : ℤ) : S)) :
    tensorRank (Tensor.matMul 3 4 6 : Tensor _ _ _ S) ≤ 54 :=
  (rank_le_of_check (m := 3) (n := 4) (p := 6) 2 0 (fun _ => []) L1_terms L1_checked S
    (by simp) hD).trans_eq
    L1_length

/-! A decomposition of `4` times `⟨3, 4, 7⟩` into 63 products with integer coefficients. -/

def L2_part0 : List (Term 12 28 21 ℤ) := [
  ⟨[(4, -2), (7, -2)], [(6, 1), (20, -1), (27, 1)], [(7, -1), (8, 1), (10, -1), (12, -1), (13, -1)]⟩,
  ⟨[(0, 2), (1, 1), (4, -2), (5, -1)], [(1, -1), (3, -2), (4, 2), (6, 2), (8, -2), (15, 1), (22, 1)], [(1, -1), (5, 1), (6, 1)]⟩,
  ⟨[(5, -1), (7, 2), (9, 1), (11, -2)], [(0, 1), (7, 2), (14, 1), (21, -1), (23, 2), (26, 2), (27, -2)], [(14, 1), (17, 1), (20, 1)]⟩,
  ⟨[(0, 2), (2, 2)], [(4, -2), (6, -1), (15, -2), (20, -1), (27, 1)], [(1, -1), (4, -1), (6, 1)]⟩,
  ⟨[(1, -1), (3, 2), (9, -1), (11, 2)], [(0, 1), (3, 1), (7, 2), (10, -2), (14, 1), (17, 1), (21, -1), (23, 2), (24, 1), (26, 2), (27, -2)], [(17, 1)]⟩,
  ⟨[(8, -2), (11, -2)], [(0, -2), (6, 1), (20, -1), (26, -2), (27, 1)], [(14, 1), (19, 1), (20, 1)]⟩,
  ⟨[(8, 4), (9, 2)], [(5, 1), (19, -1), (26, -1)], [(5, -1), (12, 1), (19, 1)]⟩,
  ⟨[(4, 2), (5, 1), (8, -2), (9, -1)], [(5, 1), (6, -2), (12, 2), (19, 1), (26, 1)], [(12, 1)]⟩,
  ⟨[(5, -1), (7, 2), (9, -1), (11, -2)], [(0, -1), (7, -2), (14, -1), (21, 1)], [(7, 1), (14, 1), (17, 1), (20, 1)]⟩,
  ⟨[(1, 1), (2, -2), (9, 1), (11, 2)], [(6, -1), (14, -2), (20, 1), (25, 2), (27, 1)], [(0, 1), (18, 1)]⟩,
  ⟨[(9, 2), (10, 4)], [(2, 1), (16, -1), (23, 1)], [(2, 1), (9, -1), (16, -1)]⟩,
  ⟨[(5, -1), (6, 2), (9, 1), (10, -2)], [(2, 1), (9, 2), (14, 2), (16, -1), (19, 2), (20, -2), (23, 1)], [(16, 1), (18, -1), (20, 1)]⟩,
  ⟨[(9, 2), (11, 4)], [(0, 1), (14, 1), (21, -1)], [(0, 1), (7, -1), (14, -1)]⟩,
  ⟨[(1, -1), (2, 2), (4, 2), (5, 1)], [(4, 2), (6, 1), (20, 1), (27, -1)], [(1, -1), (5, 1), (6, 1), (11, 1)]⟩,
  ⟨[(0, 2), (3, 2)], [(3, -2), (6, 1), (20, -1), (22, 2), (27, 1)], [(1, 1), (3, -1), (6, -1)]⟩,
  ⟨[(4, -2), (5, 1), (8, 2), (9, 1)], [(5, -1), (12, 2), (19, 1), (26, 1)], [(12, 1), (15, -1), (19, 1), (20, 1)]⟩,
  ⟨[(0, 2), (1, -1), (8, 2), (9, 1)], [(1, 1), (5, -1), (8, 2), (12, 2), (15, -1), (19, 1), (22, -1), (26, 1)], [(5, -1), (15, 1)]⟩,
  ⟨[(1, 1), (2, -2), (9, 1), (10, -2)], [(2, 1), (4, -1), (9, 2), (11, 2), (14, 2), (16, -1), (18, -1), (19, 2), (20, -2), (23, 1), (25, -1)], [(18, 1)]⟩,
  ⟨[(0, 2), (1, -1), (5, 1), (6, 2)], [(6, 1), (15, 2), (20, 1), (27, -1)], [(2, 1), (4, -1), (6, 1), (8, 1)]⟩,
  ⟨[(4, 2), (5, -1), (8, -2), (9, 1)], [(0, 2), (2, 2), (5, -1), (6, -2), (12, 2), (19, 1), (26, 1)], [(15, -1), (19, 1), (20, 1)]⟩,
  ⟨[(2, 2), (3, 2)], [(6, 1), (17, 2), (20, -1), (25, -2), (27, -1)], [(3, 1), (4, -1), (6, 1)]⟩,
  ⟨[(1, 1), (3, -2), (9, 1), (10, 2)], [(6, 1), (17, 2), (20, -1), (23, 2), (27, -1)], [(2, -1), (17, 1)]⟩,
  ⟨[(0, -2), (1, 1), (4, 2), (5, -1)], [(1, 1), (6, 2), (8, -2), (15, 1), (22, 1)], [(8, 1)]⟩,
  ⟨[(0, -2), (1, 1), (9, 1), (11, 2)], [(0, -2), (6, 1), (20, -1), (22, 2), (27, 1)], [(0, 1), (15, 1)]⟩,
  ⟨[(4, -2), (5, 1), (9, -1), (10, -2)], [(2, -2), (6, 1), (20, 1), (27, -1)], [(9, 1), (15, 1), (19, -1), (20, -1)]⟩,
  ⟨[(1, -1), (2, 2), (5, 1), (7, 2)], [(6, 1), (20, -1), (25, -2), (27, -1)], [(0, -1), (3, -1), (6, -1), (11, -1)]⟩,
  ⟨[(9, 2)], [(0, -1), (2, -1), (5, 1), (7, -2), (9, -2), (12, -2), (13, 2), (14, -1), (16, 1), (19, -1), (21, 1), (23, -1), (26, -1)], [(20, 1)]⟩,
  ⟨[(5, -1), (6, 2), (8, 2), (9, 1)], [(6, -1), (19, 2), (20, -1), (27, 1)], [(12, 1), (16, -1), (18, 1), (20, -1)]⟩,
  ⟨[(10, 2), (11, 2)], [(6, 1), (14, 2), (20, -1), (23, 2), (27, -1)], [(14, 1), (16, 1), (20, 1)]⟩,
  ⟨[(1, 1), (3, -2), (4, -2), (5, -1)], [(3, 2), (6, -1), (20, 1), (27, -1)], [(1, -1), (5, 1), (6, 1), (10, -1)]⟩,
  ⟨[(1, 1), (2, 2), (9, 1), (10, 2)], [(2, 1), (4, -1), (9, 2), (11, 2), (15, -2), (16, 1), (17, 2), (18, 1), (20, -2), (23, 1), (25, -1)], [(2, 1)]⟩,
  ⟨[(0, -2), (1, 1), (4, 2), (5, 1)], [(1, 1), (8, 2), (15, -1), (22, -1)], [(1, 1), (5, -1), (6, -1), (8, 1)]⟩,
  ⟨[(5, 1), (6, 2), (9, -1), (10, -2)], [(2, 1), (9, 2), (16, 1), (20, -2), (23, 1)], [(9, 1)]⟩,
  ⟨[(4, 2), (6, 2)], [(6, 1), (20, 1), (27, -1)], [(8, -1), (9, 1), (11, -1), (12, 1), (13, 1)]⟩,
  ⟨[(0, -2), (1, 1), (9, 1), (10, 2)], [(2, -2), (6, 1), (15, 2), (20, 1), (27, -1)], [(2, 1), (15, 1)]⟩,
  ⟨[(1, 1), (2, -2), (5, 1), (6, 2)], [(4, -1), (11, 2), (18, 1), (25, -1)], [(2, -1), (4, 1), (6, -1), (11, 1)]⟩,
  ⟨[(1, 1), (2, 2), (5, -1), (6, -2)], [(4, 1), (11, -2), (15, 2), (17, -2), (18, -1), (20, 2), (25, 1)], [(2, 1), (4, -1), (6, 1)]⟩,
  ⟨[(1, 1), (3, -2), (5, 1), (7, 2)], [(3, -1), (10, 2), (17, -1), (24, 1)], [(0, 1), (3, 1), (6, 1), (10, 1)]⟩,
  ⟨[(5, -1), (7, 2), (9, 1), (10, 2)], [(6, -1), (20, 1), (23, -2), (27, 1)], [(9, -1), (14, 1), (17, 1), (20, 1)]⟩,
  ⟨[(1, 2)], [(1, 1), (3, 1), (4, -1), (8, 2), (10, -2), (11, 2), (13, 2), (15, -1), (17, 1), (18, 1), (22, -1), (24, -1), (25, -1)], [(6, 1)]⟩
]

def L2_part1 : List (Term 12 28 21 ℤ) := [
  ⟨[(0, 4), (1, -2)], [(1, 1), (15, -1), (22, -1)], [(1, 1), (8, 1), (15, -1)]⟩,
  ⟨[(1, 1), (3, 2), (9, 1), (11, 2)], [(0, 1), (3, 1), (7, 2), (10, -2), (14, 1), (17, 1), (21, 1), (22, -2), (24, -1), (25, -2), (27, -2)], [(0, 1)]⟩,
  ⟨[(1, 2), (2, -4)], [(4, 1), (18, -1), (25, 1)], [(4, 1), (11, 1), (18, -1)]⟩,
  ⟨[(1, 2), (3, -4)], [(3, 1), (17, 1), (24, -1)], [(3, 1), (10, 1), (17, -1)]⟩,
  ⟨[(1, 1), (2, -2), (9, -1), (10, -2)], [(2, 1), (4, -1), (9, 2), (11, 2), (16, -1), (18, 1), (23, 1), (25, -1)], [(2, 1), (18, -1)]⟩,
  ⟨[(5, 1), (7, -2), (8, -2), (9, -1)], [(6, 1), (20, -1), (26, -2), (27, 1)], [(12, 1), (14, -1), (17, -1), (20, -1)]⟩,
  ⟨[(5, -1), (6, 2), (9, -1), (10, -2)], [(2, -1), (9, -2), (16, 1), (23, -1)], [(9, 1), (16, 1), (18, -1), (20, 1)]⟩,
  ⟨[(0, 2), (1, -1), (8, 2), (9, -1)], [(0, -2), (1, 1), (2, -2), (5, 1), (6, 2), (8, -2), (12, -2), (15, 1), (19, -1), (22, 1), (26, -1)], [(15, 1)]⟩,
  ⟨[(1, 1), (3, -2), (5, -1), (6, -2)], [(6, 1), (17, 2), (20, -1), (27, -1)], [(2, 1), (4, -1), (6, 1), (10, -1)]⟩,
  ⟨[(1, 1), (3, -2), (8, 2), (9, 1)], [(3, 2), (6, -1), (20, 1), (26, 2), (27, -1)], [(5, -1), (17, 1)]⟩,
  ⟨[(5, -1), (6, 2), (9, 1), (11, 2)], [(6, 1), (14, 2), (20, -1), (27, -1)], [(7, 1), (16, -1), (18, 1), (20, -1)]⟩,
  ⟨[(5, 1), (7, 2), (9, -1), (11, -2)], [(0, 1), (7, 2), (14, 1), (21, 1), (27, -2)], [(7, 1)]⟩,
  ⟨[(1, 1), (2, -2), (5, -1), (6, 2)], [(4, 1), (11, -2), (18, 1), (20, 2), (25, 1)], [(11, 1)]⟩,
  ⟨[(1, -1), (3, 2), (9, 1), (11, 2)], [(0, -1), (3, -1), (7, -2), (10, 2), (14, -1), (17, -1), (21, 1), (24, 1)], [(0, 1), (17, 1)]⟩,
  ⟨[(0, 2), (1, -1), (5, 1), (7, 2)], [(6, 1), (20, -1), (22, 2), (27, 1)], [(0, 1), (3, 1), (6, 1), (8, 1)]⟩,
  ⟨[(1, 1), (3, -2), (5, -1), (7, 2)], [(3, 1), (10, -2), (17, 1), (24, 1), (27, -2)], [(10, 1)]⟩,
  ⟨[(6, 2), (7, 2)], [(6, -1), (20, 1), (27, 1)], [(7, 1), (9, 1), (10, 1), (11, -1), (13, 1)]⟩,
  ⟨[(4, 2), (5, -1), (9, 1), (11, 2)], [(0, 2), (6, -1), (20, 1), (27, -1)], [(7, 1), (15, 1), (19, -1), (20, -1)]⟩,
  ⟨[(0, 2), (1, 1), (8, 2), (9, 1)], [(1, 1), (3, 2), (4, -2), (5, 1), (6, -2), (8, 2), (12, 2), (15, -1), (19, 1), (22, -1), (26, 1)], [(5, 1)]⟩,
  ⟨[(1, 1), (2, -2), (8, 2), (9, 1)], [(4, 2), (6, 1), (19, -2), (20, 1), (27, -1)], [(5, 1), (18, 1)]⟩,
  ⟨[(8, 2), (10, 2)], [(2, 2), (6, -1), (19, 2), (20, -1), (27, 1)], [(16, 1), (19, 1), (20, 1)]⟩,
  ⟨[(1, 1), (3, 2), (5, -1), (7, -2)], [(3, -1), (10, 2), (17, -1), (22, 2), (24, 1), (25, 2), (27, 2)], [(0, 1), (3, 1), (6, 1)]⟩,
  ⟨[(5, 4)], [(13, 1)], [(13, 1)]⟩
]

def L2_terms : List (Term 12 28 21 ℤ) :=
  L2_part0 ++ L2_part1

theorem L2_slice0 : checkSlice L2_terms 0 ((mmTarget 3 4 7 4 0 (fun _ => [])) 0) = true :=
  checkSlice_of_pack 2048 L2_terms 0 ((mmTarget 3 4 7 4 0 (fun _ => [])) 0) (by decide +kernel) (by decide +kernel)

theorem L2_slice1 : checkSlice L2_terms 1 ((mmTarget 3 4 7 4 0 (fun _ => [])) 1) = true :=
  checkSlice_of_pack 2048 L2_terms 1 ((mmTarget 3 4 7 4 0 (fun _ => [])) 1) (by decide +kernel) (by decide +kernel)

theorem L2_slice2 : checkSlice L2_terms 2 ((mmTarget 3 4 7 4 0 (fun _ => [])) 2) = true :=
  checkSlice_of_pack 2048 L2_terms 2 ((mmTarget 3 4 7 4 0 (fun _ => [])) 2) (by decide +kernel) (by decide +kernel)

theorem L2_slice3 : checkSlice L2_terms 3 ((mmTarget 3 4 7 4 0 (fun _ => [])) 3) = true :=
  checkSlice_of_pack 2048 L2_terms 3 ((mmTarget 3 4 7 4 0 (fun _ => [])) 3) (by decide +kernel) (by decide +kernel)

theorem L2_slice4 : checkSlice L2_terms 4 ((mmTarget 3 4 7 4 0 (fun _ => [])) 4) = true :=
  checkSlice_of_pack 2048 L2_terms 4 ((mmTarget 3 4 7 4 0 (fun _ => [])) 4) (by decide +kernel) (by decide +kernel)

theorem L2_slice5 : checkSlice L2_terms 5 ((mmTarget 3 4 7 4 0 (fun _ => [])) 5) = true :=
  checkSlice_of_pack 2048 L2_terms 5 ((mmTarget 3 4 7 4 0 (fun _ => [])) 5) (by decide +kernel) (by decide +kernel)

theorem L2_slice6 : checkSlice L2_terms 6 ((mmTarget 3 4 7 4 0 (fun _ => [])) 6) = true :=
  checkSlice_of_pack 2048 L2_terms 6 ((mmTarget 3 4 7 4 0 (fun _ => [])) 6) (by decide +kernel) (by decide +kernel)

theorem L2_slice7 : checkSlice L2_terms 7 ((mmTarget 3 4 7 4 0 (fun _ => [])) 7) = true :=
  checkSlice_of_pack 2048 L2_terms 7 ((mmTarget 3 4 7 4 0 (fun _ => [])) 7) (by decide +kernel) (by decide +kernel)

theorem L2_slice8 : checkSlice L2_terms 8 ((mmTarget 3 4 7 4 0 (fun _ => [])) 8) = true :=
  checkSlice_of_pack 2048 L2_terms 8 ((mmTarget 3 4 7 4 0 (fun _ => [])) 8) (by decide +kernel) (by decide +kernel)

theorem L2_slice9 : checkSlice L2_terms 9 ((mmTarget 3 4 7 4 0 (fun _ => [])) 9) = true :=
  checkSlice_of_pack 2048 L2_terms 9 ((mmTarget 3 4 7 4 0 (fun _ => [])) 9) (by decide +kernel) (by decide +kernel)

theorem L2_slice10 : checkSlice L2_terms 10 ((mmTarget 3 4 7 4 0 (fun _ => [])) 10) = true :=
  checkSlice_of_pack 2048 L2_terms 10 ((mmTarget 3 4 7 4 0 (fun _ => [])) 10) (by decide +kernel) (by decide +kernel)

theorem L2_slice11 : checkSlice L2_terms 11 ((mmTarget 3 4 7 4 0 (fun _ => [])) 11) = true :=
  checkSlice_of_pack 2048 L2_terms 11 ((mmTarget 3 4 7 4 0 (fun _ => [])) 11) (by decide +kernel) (by decide +kernel)

theorem L2_checked : check L2_terms (mmTarget 3 4 7 4 0 (fun _ => [])) = true := by
  rw [check_eq_true_iff]
  intro i
  fin_cases i
  · exact L2_slice0
  · exact L2_slice1
  · exact L2_slice2
  · exact L2_slice3
  · exact L2_slice4
  · exact L2_slice5
  · exact L2_slice6
  · exact L2_slice7
  · exact L2_slice8
  · exact L2_slice9
  · exact L2_slice10
  · exact L2_slice11

theorem L2_length : L2_terms.length = 63 := by
  decide +kernel

theorem L2_rank_le (S : Type) [CommRing S] (hD : IsUnit ((4 : ℤ) : S)) :
    tensorRank (Tensor.matMul 3 4 7 : Tensor _ _ _ S) ≤ 63 :=
  (rank_le_of_check (m := 3) (n := 4) (p := 7) 4 0 (fun _ => []) L2_terms L2_checked S
    (by simp) hD).trans_eq
    L2_length

/-! A decomposition of `64` times `⟨3, 6, 3⟩` into 40 products with integer coefficients. -/

def L3_part0 : List (Term 18 18 9 ℤ) := [
  ⟨[(2, -1), (3, -1), (4, -8), (7, 1), (10, 8), (11, -1), (12, -8), (13, -1), (15, 1)], [(0, 1), (1, 1), (4, 8), (6, -8), (8, 8), (9, -8), (14, 1), (16, -8), (17, -8)], [(0, 1), (2, -1), (4, 1), (5, 1), (6, -1), (7, -1)]⟩,
  ⟨[(2, -1), (3, 1), (4, 8), (7, -1), (10, 8), (11, -1), (12, -8), (13, 1), (15, 1)], [(0, -1), (1, 1), (4, -8), (6, -8), (8, 8), (9, 8), (14, -1), (16, -8), (17, 8)], [(0, 1), (2, -1), (4, 1), (5, -1), (6, 1), (7, -1)]⟩,
  ⟨[(2, -1), (3, -1), (4, 8), (7, 1), (10, -8), (11, -1), (12, -8), (13, 1), (15, -1)], [(0, -1), (1, -1), (4, 8), (6, -8), (8, -8), (9, -8), (14, 1), (16, -8), (17, 8)], [(0, 1), (2, 1), (4, 1), (5, -1), (6, 1), (7, 1)]⟩,
  ⟨[(2, 1), (3, -1), (4, 8), (7, 1), (10, 8), (11, 1), (12, 8), (13, 1), (15, 1)], [(0, -1), (1, 1), (4, 8), (6, 8), (8, 8), (9, -8), (14, 1), (16, 8), (17, 8)], [(0, 1), (2, 1), (4, 1), (5, 1), (6, -1), (7, 1)]⟩,
  ⟨[(0, -8), (2, 1), (5, -1), (6, -8), (7, 1), (9, 1), (13, -1), (16, 8), (17, -1)], [(2, -1), (4, 8), (6, -8), (8, 8), (10, 8), (11, 8), (12, -1), (13, -1), (15, 8)], [(0, -1), (2, 1), (4, 1), (5, 1), (6, -1), (7, -1)]⟩,
  ⟨[(0, -8), (2, 1), (5, 1), (6, 8), (7, -1), (9, 1), (13, -1), (16, 8), (17, 1)], [(2, 1), (4, -8), (6, -8), (8, -8), (10, 8), (11, 8), (12, -1), (13, 1), (15, -8)], [(0, -1), (2, -1), (4, 1), (5, 1), (6, -1), (7, 1)]⟩,
  ⟨[(0, -8), (2, -1), (5, -1), (6, 8), (7, 1), (9, -1), (13, -1), (16, -8), (17, 1)], [(2, -1), (4, 8), (6, 8), (8, -8), (10, -8), (11, 8), (12, -1), (13, 1), (15, 8)], [(0, -1), (2, 1), (4, 1), (5, -1), (6, 1), (7, -1)]⟩,
  ⟨[(0, 8), (2, 1), (5, -1), (6, 8), (7, 1), (9, 1), (13, 1), (16, 8), (17, 1)], [(2, -1), (4, 8), (6, -8), (8, -8), (10, 8), (11, -8), (12, 1), (13, 1), (15, 8)], [(0, -1), (2, -1), (4, 1), (5, -1), (6, 1), (7, 1)]⟩,
  ⟨[(0, -8), (1, -1), (3, 1), (6, 8), (8, 1), (11, 1), (14, -1), (15, -1), (16, -8)], [(2, 1), (3, 8), (5, 8), (7, 8), (9, -8), (12, -1), (13, 1), (16, 8), (17, 8)], [(0, -1), (2, -1), (4, 1), (5, 1), (6, 1), (7, -1)]⟩,
  ⟨[(0, -8), (1, 1), (3, -1), (6, 8), (8, -1), (11, -1), (14, -1), (15, -1), (16, 8)], [(2, -1), (3, -8), (5, 8), (7, -8), (9, 8), (12, -1), (13, 1), (16, -8), (17, 8)], [(0, -1), (2, 1), (4, 1), (5, -1), (6, -1), (7, 1)]⟩,
  ⟨[(0, -8), (1, 1), (3, 1), (6, -8), (8, 1), (11, -1), (14, -1), (15, 1), (16, 8)], [(2, -1), (3, 8), (5, 8), (7, -8), (9, 8), (12, 1), (13, 1), (16, 8), (17, -8)], [(0, 1), (2, 1), (4, -1), (5, 1), (6, 1), (7, 1)]⟩,
  ⟨[(0, 8), (1, 1), (3, 1), (6, 8), (8, 1), (11, -1), (14, 1), (15, -1), (16, 8)], [(2, 1), (3, -8), (5, 8), (7, 8), (9, -8), (12, 1), (13, 1), (16, -8), (17, -8)], [(0, -1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 1)]⟩,
  ⟨[(1, -1), (4, 8), (5, 1), (8, 1), (9, 1), (10, -8), (12, -8), (14, 1), (17, 1)], [(0, -1), (1, -1), (3, -8), (5, 8), (7, 8), (10, 8), (11, 8), (14, -1), (15, 8)], [(0, 1), (2, -1), (4, 1), (5, 1), (6, 1), (7, 1)]⟩,
  ⟨[(1, 1), (4, -8), (5, 1), (8, 1), (9, -1), (10, -8), (12, 8), (14, -1), (17, 1)], [(0, 1), (1, -1), (3, 8), (5, 8), (7, 8), (10, -8), (11, -8), (14, -1), (15, 8)], [(0, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, -1)]⟩,
  ⟨[(1, -1), (4, -8), (5, -1), (8, -1), (9, 1), (10, -8), (12, -8), (14, -1), (17, 1)], [(0, -1), (1, 1), (3, 8), (5, -8), (7, 8), (10, -8), (11, 8), (14, -1), (15, 8)], [(0, -1), (2, 1), (4, -1), (5, 1), (6, 1), (7, -1)]⟩,
  ⟨[(1, -1), (4, -8), (5, 1), (8, 1), (9, 1), (10, 8), (12, -8), (14, -1), (17, -1)], [(0, -1), (1, -1), (3, 8), (5, 8), (7, -8), (10, -8), (11, 8), (14, 1), (15, -8)], [(0, -1), (2, -1), (4, -1), (5, 1), (6, 1), (7, 1)]⟩,
  ⟨[(3, 1), (5, 1), (7, -1), (8, 1), (12, -8), (13, 1), (14, 1), (15, 1), (16, -8), (17, 1)], [(2, 1), (3, 8), (5, -8), (6, 8), (8, -8), (10, -8), (11, -8), (14, 1), (16, 8), (17, -8)], [(0, 1), (2, -1), (6, 1), (8, -1)]⟩,
  ⟨[(3, 1), (5, 1), (7, -1), (8, 1), (12, 8), (13, -1), (14, -1), (15, 1), (16, 8), (17, 1)], [(2, -1), (3, 8), (5, 8), (6, 8), (8, 8), (10, -8), (11, -8), (14, -1), (16, 8), (17, -8)], [(0, -1), (2, -1), (6, -1), (8, -1)]⟩,
  ⟨[(3, 1), (5, 1), (7, -1), (8, 1), (12, -8), (13, -1), (14, -1), (15, -1), (16, -8), (17, -1)], [(2, 1), (3, 8), (5, 8), (6, 8), (8, 8), (10, -8), (11, 8), (14, 1), (16, 8), (17, 8)], [(0, 1), (2, 1), (6, -1), (8, -1)]⟩,
  ⟨[(3, 1), (5, 1), (7, -1), (8, 1), (12, 8), (13, 1), (14, 1), (15, -1), (16, 8), (17, -1)], [(2, 1), (3, -8), (5, 8), (6, -8), (8, 8), (10, 8), (11, -8), (14, 1), (16, -8), (17, -8)], [(0, 1), (2, -1), (6, -1), (8, 1)]⟩,
  ⟨[(0, -8), (4, -8), (6, -8), (7, 1), (8, -1), (9, 1), (10, -8), (11, 1), (13, -1), (14, -1)], [(0, -1), (1, 1), (3, 8), (5, -8), (6, -8), (8, 8), (9, 8), (12, -1), (13, -1), (15, 8)], [(0, 1), (2, -1), (3, 1), (5, -1)]⟩,
  ⟨[(0, -8), (4, -8), (6, 8), (7, -1), (8, 1), (9, 1), (10, 8), (11, 1), (13, -1), (14, -1)], [(0, -1), (1, -1), (3, 8), (5, 8), (6, -8), (8, -8), (9, -8), (12, -1), (13, 1), (15, -8)], [(0, 1), (2, 1), (3, -1), (5, -1)]⟩,
  ⟨[(0, -8), (4, -8), (6, -8), (7, -1), (8, 1), (9, -1), (10, -8), (11, -1), (13, -1), (14, -1)], [(0, -1), (1, 1), (3, -8), (5, -8), (6, 8), (8, 8), (9, -8), (12, -1), (13, -1), (15, -8)], [(0, 1), (2, 1), (3, 1), (5, 1)]⟩,
  ⟨[(0, 8), (4, 8), (6, -8), (7, -1), (8, 1), (9, 1), (10, -8), (11, 1), (13, 1), (14, 1)], [(0, -1), (1, -1), (3, -8), (5, 8), (6, 8), (8, -8), (9, 8), (12, -1), (13, 1), (15, 8)], [(0, -1), (2, 1), (3, 1), (5, -1)]⟩,
  ⟨[(0, -8), (1, -1), (2, 1), (3, -1), (4, 8), (5, -1), (6, -8), (10, 8), (15, 1), (17, -1)], [(0, -1), (1, 1), (4, 8), (7, -8), (10, 8), (11, 8), (12, -1), (13, -1), (16, 8), (17, 8)], [(1, -1), (2, -1), (4, -1), (5, -1)]⟩,
  ⟨[(0, -8), (1, -1), (2, 1), (3, 1), (4, 8), (5, 1), (6, 8), (10, -8), (15, -1), (17, 1)], [(0, 1), (1, 1), (4, 8), (7, -8), (10, -8), (11, -8), (12, 1), (13, -1), (16, -8), (17, -8)], [(1, -1), (2, -1), (4, 1), (5, 1)]⟩,
  ⟨[(0, -8), (1, 1), (2, -1), (3, -1), (4, 8), (5, -1), (6, 8), (10, -8), (15, -1), (17, 1)], [(0, 1), (1, 1), (4, -8), (7, 8), (10, 8), (11, -8), (12, 1), (13, -1), (16, 8), (17, -8)], [(1, -1), (2, 1), (4, 1), (5, -1)]⟩,
  ⟨[(0, 8), (1, -1), (2, 1), (3, -1), (4, -8), (5, -1), (6, 8), (10, -8), (15, -1), (17, 1)], [(0, 1), (1, -1), (4, 8), (7, -8), (10, 8), (11, -8), (12, 1), (13, 1), (16, 8), (17, -8)], [(1, -1), (2, 1), (4, -1), (5, 1)]⟩,
  ⟨[(3, 1), (5, 1), (7, -1), (8, 1), (12, 8), (13, 1), (14, -1), (15, -1), (16, -8), (17, 1)], [(2, 1), (3, 8), (5, 8), (6, 8), (8, -8), (10, -8), (11, -8), (14, -1), (16, 8), (17, 8)], [(4, -1), (5, -1), (7, 1), (8, 1)]⟩,
  ⟨[(3, 1), (5, 1), (7, -1), (8, 1), (12, -8), (13, -1), (14, 1), (15, -1), (16, 8), (17, 1)], [(2, 1), (3, -8), (5, 8), (6, -8), (8, -8), (10, 8), (11, 8), (14, -1), (16, -8), (17, -8)], [(4, -1), (5, -1), (7, -1), (8, -1)]⟩,
  ⟨[(3, 1), (5, 1), (7, -1), (8, 1), (12, 8), (13, -1), (14, 1), (15, 1), (16, -8), (17, -1)], [(2, 1), (3, 8), (5, -8), (6, 8), (8, 8), (10, -8), (11, 8), (14, -1), (16, 8), (17, -8)], [(4, -1), (5, 1), (7, -1), (8, 1)]⟩,
  ⟨[(3, 1), (5, 1), (7, -1), (8, 1), (12, -8), (13, 1), (14, -1), (15, 1), (16, 8), (17, -1)], [(2, -1), (3, 8), (5, 8), (6, 8), (8, -8), (10, -8), (11, 8), (14, 1), (16, 8), (17, -8)], [(4, 1), (5, -1), (7, -1), (8, 1)]⟩,
  ⟨[(0, 8), (4, 8), (6, 8), (7, 1), (8, 1), (9, 1), (10, -8), (11, -1), (13, 1), (14, 1)], [(0, 1), (1, 1), (3, 8), (5, -8), (6, 8), (8, 8), (9, 8), (12, -1), (13, -1), (15, -8)], [(3, 1), (4, 1), (6, 1), (7, 1)]⟩,
  ⟨[(0, -8), (4, -8), (6, 8), (7, 1), (8, 1), (9, -1), (10, -8), (11, 1), (13, -1), (14, -1)], [(0, -1), (1, 1), (3, -8), (5, -8), (6, -8), (8, 8), (9, 8), (12, 1), (13, -1), (15, -8)], [(3, -1), (4, 1), (6, 1), (7, -1)]⟩,
  ⟨[(0, -8), (4, -8), (6, -8), (7, 1), (8, 1), (9, 1), (10, 8), (11, -1), (13, -1), (14, -1)], [(0, -1), (1, -1), (3, 8), (5, 8), (6, 8), (8, -8), (9, 8), (12, 1), (13, 1), (15, -8)], [(3, 1), (4, 1), (6, -1), (7, -1)]⟩,
  ⟨[(0, 8), (4, 8), (6, -8), (7, 1), (8, 1), (9, -1), (10, 8), (11, 1), (13, 1), (14, 1)], [(0, 1), (1, -1), (3, -8), (5, 8), (6, -8), (8, -8), (9, 8), (12, -1), (13, 1), (15, -8)], [(3, -1), (4, 1), (6, -1), (7, 1)]⟩,
  ⟨[(0, 8), (1, 1), (2, 1), (3, -1), (4, 8), (5, 1), (6, -8), (10, 8), (15, 1), (17, -1)], [(0, -1), (1, 1), (4, 8), (7, 8), (10, -8), (11, 8), (12, -1), (13, 1), (16, 8), (17, 8)], [(0, -1), (1, 1), (6, 1), (7, -1)]⟩,
  ⟨[(0, 8), (1, -1), (2, -1), (3, -1), (4, 8), (5, 1), (6, 8), (10, -8), (15, -1), (17, 1)], [(0, -1), (1, -1), (4, 8), (7, 8), (10, 8), (11, 8), (12, -1), (13, -1), (16, -8), (17, 8)], [(0, -1), (1, -1), (6, -1), (7, -1)]⟩,
  ⟨[(0, 8), (1, 1), (2, 1), (3, 1), (4, 8), (5, -1), (6, 8), (10, -8), (15, -1), (17, 1)], [(0, 1), (1, 1), (4, 8), (7, 8), (10, 8), (11, -8), (12, 1), (13, 1), (16, -8), (17, -8)], [(0, 1), (1, 1), (6, -1), (7, -1)]⟩,
  ⟨[(0, -8), (1, 1), (2, 1), (3, -1), (4, -8), (5, 1), (6, 8), (10, -8), (15, -1), (17, 1)], [(0, 1), (1, -1), (4, 8), (7, 8), (10, -8), (11, -8), (12, 1), (13, -1), (16, 8), (17, -8)], [(0, -1), (1, 1), (6, -1), (7, 1)]⟩
]

def L3_terms : List (Term 18 18 9 ℤ) :=
  L3_part0

theorem L3_slice0 : checkSlice L3_terms 0 ((mmTarget 3 6 3 64 0 (fun _ => [])) 0) = true :=
  checkSlice_of_pack 131072 L3_terms 0 ((mmTarget 3 6 3 64 0 (fun _ => [])) 0) (by decide +kernel) (by decide +kernel)

theorem L3_slice1 : checkSlice L3_terms 1 ((mmTarget 3 6 3 64 0 (fun _ => [])) 1) = true :=
  checkSlice_of_pack 131072 L3_terms 1 ((mmTarget 3 6 3 64 0 (fun _ => [])) 1) (by decide +kernel) (by decide +kernel)

theorem L3_slice2 : checkSlice L3_terms 2 ((mmTarget 3 6 3 64 0 (fun _ => [])) 2) = true :=
  checkSlice_of_pack 131072 L3_terms 2 ((mmTarget 3 6 3 64 0 (fun _ => [])) 2) (by decide +kernel) (by decide +kernel)

theorem L3_slice3 : checkSlice L3_terms 3 ((mmTarget 3 6 3 64 0 (fun _ => [])) 3) = true :=
  checkSlice_of_pack 131072 L3_terms 3 ((mmTarget 3 6 3 64 0 (fun _ => [])) 3) (by decide +kernel) (by decide +kernel)

theorem L3_slice4 : checkSlice L3_terms 4 ((mmTarget 3 6 3 64 0 (fun _ => [])) 4) = true :=
  checkSlice_of_pack 131072 L3_terms 4 ((mmTarget 3 6 3 64 0 (fun _ => [])) 4) (by decide +kernel) (by decide +kernel)

theorem L3_slice5 : checkSlice L3_terms 5 ((mmTarget 3 6 3 64 0 (fun _ => [])) 5) = true :=
  checkSlice_of_pack 131072 L3_terms 5 ((mmTarget 3 6 3 64 0 (fun _ => [])) 5) (by decide +kernel) (by decide +kernel)

theorem L3_slice6 : checkSlice L3_terms 6 ((mmTarget 3 6 3 64 0 (fun _ => [])) 6) = true :=
  checkSlice_of_pack 131072 L3_terms 6 ((mmTarget 3 6 3 64 0 (fun _ => [])) 6) (by decide +kernel) (by decide +kernel)

theorem L3_slice7 : checkSlice L3_terms 7 ((mmTarget 3 6 3 64 0 (fun _ => [])) 7) = true :=
  checkSlice_of_pack 131072 L3_terms 7 ((mmTarget 3 6 3 64 0 (fun _ => [])) 7) (by decide +kernel) (by decide +kernel)

theorem L3_slice8 : checkSlice L3_terms 8 ((mmTarget 3 6 3 64 0 (fun _ => [])) 8) = true :=
  checkSlice_of_pack 131072 L3_terms 8 ((mmTarget 3 6 3 64 0 (fun _ => [])) 8) (by decide +kernel) (by decide +kernel)

theorem L3_slice9 : checkSlice L3_terms 9 ((mmTarget 3 6 3 64 0 (fun _ => [])) 9) = true :=
  checkSlice_of_pack 131072 L3_terms 9 ((mmTarget 3 6 3 64 0 (fun _ => [])) 9) (by decide +kernel) (by decide +kernel)

theorem L3_slice10 : checkSlice L3_terms 10 ((mmTarget 3 6 3 64 0 (fun _ => [])) 10) = true :=
  checkSlice_of_pack 131072 L3_terms 10 ((mmTarget 3 6 3 64 0 (fun _ => [])) 10) (by decide +kernel) (by decide +kernel)

theorem L3_slice11 : checkSlice L3_terms 11 ((mmTarget 3 6 3 64 0 (fun _ => [])) 11) = true :=
  checkSlice_of_pack 131072 L3_terms 11 ((mmTarget 3 6 3 64 0 (fun _ => [])) 11) (by decide +kernel) (by decide +kernel)

theorem L3_slice12 : checkSlice L3_terms 12 ((mmTarget 3 6 3 64 0 (fun _ => [])) 12) = true :=
  checkSlice_of_pack 131072 L3_terms 12 ((mmTarget 3 6 3 64 0 (fun _ => [])) 12) (by decide +kernel) (by decide +kernel)

theorem L3_slice13 : checkSlice L3_terms 13 ((mmTarget 3 6 3 64 0 (fun _ => [])) 13) = true :=
  checkSlice_of_pack 131072 L3_terms 13 ((mmTarget 3 6 3 64 0 (fun _ => [])) 13) (by decide +kernel) (by decide +kernel)

theorem L3_slice14 : checkSlice L3_terms 14 ((mmTarget 3 6 3 64 0 (fun _ => [])) 14) = true :=
  checkSlice_of_pack 131072 L3_terms 14 ((mmTarget 3 6 3 64 0 (fun _ => [])) 14) (by decide +kernel) (by decide +kernel)

theorem L3_slice15 : checkSlice L3_terms 15 ((mmTarget 3 6 3 64 0 (fun _ => [])) 15) = true :=
  checkSlice_of_pack 131072 L3_terms 15 ((mmTarget 3 6 3 64 0 (fun _ => [])) 15) (by decide +kernel) (by decide +kernel)

theorem L3_slice16 : checkSlice L3_terms 16 ((mmTarget 3 6 3 64 0 (fun _ => [])) 16) = true :=
  checkSlice_of_pack 131072 L3_terms 16 ((mmTarget 3 6 3 64 0 (fun _ => [])) 16) (by decide +kernel) (by decide +kernel)

theorem L3_slice17 : checkSlice L3_terms 17 ((mmTarget 3 6 3 64 0 (fun _ => [])) 17) = true :=
  checkSlice_of_pack 131072 L3_terms 17 ((mmTarget 3 6 3 64 0 (fun _ => [])) 17) (by decide +kernel) (by decide +kernel)

theorem L3_checked : check L3_terms (mmTarget 3 6 3 64 0 (fun _ => [])) = true := by
  rw [check_eq_true_iff]
  intro i
  fin_cases i
  · exact L3_slice0
  · exact L3_slice1
  · exact L3_slice2
  · exact L3_slice3
  · exact L3_slice4
  · exact L3_slice5
  · exact L3_slice6
  · exact L3_slice7
  · exact L3_slice8
  · exact L3_slice9
  · exact L3_slice10
  · exact L3_slice11
  · exact L3_slice12
  · exact L3_slice13
  · exact L3_slice14
  · exact L3_slice15
  · exact L3_slice16
  · exact L3_slice17

theorem L3_length : L3_terms.length = 40 := by
  decide +kernel

theorem L3_rank_le (S : Type) [CommRing S] (hD : IsUnit ((64 : ℤ) : S)) :
    tensorRank (Tensor.matMul 3 6 3 : Tensor _ _ _ S) ≤ 40 :=
  (rank_le_of_check (m := 3) (n := 6) (p := 3) 64 0 (fun _ => []) L3_terms L3_checked S
    (by simp) hD).trans_eq
    L3_length

/-! A decomposition of `2` times `⟨3, 6, 4⟩` into 54 products with integer coefficients. -/

def L4_part0 : List (Term 18 24 12 ℤ) := [
  ⟨[(9, 1), (11, -1)], [(1, -1), (2, 1), (3, -1), (12, -1), (13, -1)], [(0, 1), (1, 1), (2, -1), (4, -1), (5, -1), (6, 1)]⟩,
  ⟨[(1, 1)], [(5, -1), (6, 1), (7, 1), (22, 2)], [(2, 1), (3, 1), (10, 1), (11, 1)]⟩,
  ⟨[(14, 2)], [(4, -1), (5, 1), (8, 1), (9, -1), (12, -1), (14, -1), (15, -1), (20, -1), (22, -1), (23, -1)], [(4, -1), (8, 1)]⟩,
  ⟨[(12, -1)], [(0, -1), (2, -1), (3, -1), (5, 1), (6, 1), (7, 1), (9, -1), (10, -1), (11, -1), (16, 1), (18, 1), (19, 1)], [(4, -1), (5, -1), (7, -1), (8, 1), (9, 1), (11, 1)]⟩,
  ⟨[(5, -1)], [(17, -1), (18, 1), (19, 1), (21, -1), (22, -1), (23, 1)], [(0, -1), (1, 1), (3, -1), (8, -1), (9, 1), (11, -1)]⟩,
  ⟨[(5, -1), (15, -1), (17, 1)], [(12, -1), (14, -1), (15, -1), (21, -1), (22, -1), (23, -1)], [(0, 1), (1, 1), (3, 1), (8, 1), (9, -1), (11, 1)]⟩,
  ⟨[(7, 1), (8, 1), (9, -1), (15, -1)], [(12, 1), (14, 1), (15, -1)], [(4, -1), (5, 1), (7, 1)]⟩,
  ⟨[(0, 1), (6, 1), (10, 1)], [(1, 1), (2, 1), (3, -1), (17, -1), (18, 1), (19, 1)], [(0, 1), (1, 1), (3, -1), (6, 1), (7, 1)]⟩,
  ⟨[(13, 1), (14, 1)], [(4, -1), (6, -1), (7, 1), (17, -1), (18, 1), (19, -1)], [(0, -1), (1, 1), (3, 1), (8, -1), (9, 1), (11, 1)]⟩,
  ⟨[(10, 1), (15, -1)], [(0, 1), (1, -1), (14, -2), (16, -1), (17, 1), (22, -2)], [(4, -1), (5, 1), (7, 1), (10, 1), (11, -1)]⟩,
  ⟨[(10, -1), (12, 1)], [(0, -1), (2, -1), (3, 1), (16, 1), (17, 1)], [(4, -1), (5, -1), (7, -1), (10, -1), (11, 1)]⟩,
  ⟨[(7, 1), (14, -1)], [(4, -1), (6, -1), (7, 1), (9, -1), (10, 1), (11, -1)], [(4, -2), (8, 1), (9, 1), (10, -1)]⟩,
  ⟨[(15, -1), (17, 1)], [(4, 1), (5, 1), (21, 1), (22, -1), (23, 1)], [(0, 1), (1, 1), (3, 1), (8, 1), (9, 1), (11, 1)]⟩,
  ⟨[(1, -1), (13, 1), (14, 1)], [(4, -1), (5, 1), (9, -1), (10, -1), (11, -1)], [(0, 1), (1, -1), (3, -1), (10, -1), (11, -1)]⟩,
  ⟨[(2, -1)], [(0, -1), (1, 1), (8, 1), (10, 1), (11, 1)], [(0, -1), (1, 1), (3, -1), (4, 1), (5, -1), (7, 1)]⟩,
  ⟨[(3, -1), (9, -1), (10, -1)], [(14, -2), (22, -2)], [(4, -1), (5, 1), (6, 1)]⟩,
  ⟨[(3, -1), (9, -1), (11, 1)], [(13, -1), (14, 1), (15, 1), (22, 2)], [(0, 1), (1, 1), (2, -1), (4, -1), (5, 1), (6, 1)]⟩,
  ⟨[(7, -1), (13, -1), (15, -1), (17, 1)], [(4, 1), (5, 1)], [(8, -1), (9, -1), (10, 1)]⟩,
  ⟨[(11, 1), (12, -1), (16, -1), (17, 1)], [(20, -1), (22, -1), (23, 1)], [(8, -1), (9, -1), (11, 1)]⟩,
  ⟨[(7, -1), (12, 1)], [(1, 1), (2, -1), (3, -1), (5, 1), (6, 1), (7, 1), (9, -1), (10, -1), (11, -1), (17, -1), (18, 1), (19, 1)], [(4, -1), (5, -1), (7, -1), (8, 1), (9, 1), (10, -1)]⟩,
  ⟨[(2, 1), (6, -1), (10, -1)], [(0, -1), (1, 1), (8, 1), (9, 1)], [(0, 1), (1, 1), (3, -1), (4, 1), (5, -1), (7, 1)]⟩,
  ⟨[(4, 1), (15, -1), (16, -1)], [(0, 1), (1, -1), (16, -1), (17, 1)], [(8, 1), (9, -1), (10, -1)]⟩,
  ⟨[(10, -1), (13, -1), (14, -1), (16, -1)], [(17, 1), (18, -1), (19, 1)], [(10, 1), (11, -1)]⟩,
  ⟨[(3, -1), (7, -1), (8, -1)], [(9, -1), (10, -1), (11, -1), (12, 1), (14, 1), (15, -1)], [(2, -1), (3, 1), (4, -1), (5, 1), (6, 1)]⟩,
  ⟨[(11, -1), (14, 1)], [(5, 1), (6, 1), (7, -1), (9, -1), (10, -1), (11, 1), (12, -1), (14, -1), (15, -1), (20, -1), (22, -1), (23, -1)], [(4, 2), (8, -1), (9, -1), (11, 1)]⟩,
  ⟨[(1, -1), (3, -1), (5, 1), (9, -1), (11, 1)], [(22, -2)], [(0, 1), (1, 1), (2, -1)]⟩,
  ⟨[(4, 1), (13, 1), (14, 1)], [(5, 1), (6, 1), (7, -1), (17, 1), (18, -1), (19, 1)], [(0, -1), (1, 1), (3, 1), (8, -1), (9, 1), (10, 1)]⟩,
  ⟨[(3, 1)], [(9, -1), (10, -1), (11, -1), (12, 1), (13, -1)], [(0, 1), (1, -1), (2, -1), (4, -1), (5, 1), (6, 1)]⟩,
  ⟨[(0, -1), (4, -1), (5, 1), (6, -1), (10, -1)], [(17, -1), (18, 1), (19, 1)], [(0, 1), (1, 1), (3, -1)]⟩,
  ⟨[(0, -1), (3, 1), (5, -1), (15, -1), (17, 1)], [(12, -1), (14, -1), (15, -1)], [(0, -1), (1, -1), (3, -1)]⟩,
  ⟨[(1, 1), (2, 1), (4, 1), (7, 1), (8, 1)], [(5, 1), (6, 1), (7, -1)], [(2, 1), (3, -1)]⟩,
  ⟨[(10, -1)], [(1, 1), (2, 1), (3, -1), (14, 2), (17, -1), (18, -1), (19, 1), (22, 2)], [(6, 1), (7, -1), (10, -1), (11, 1)]⟩,
  ⟨[(1, 1), (2, 1), (3, -1), (13, -1), (14, -1)], [(9, -1), (10, -1), (11, -1)], [(0, 1), (1, -1), (3, -1)]⟩,
  ⟨[(15, 1)], [(0, 1), (1, -1), (13, -1), (14, -1), (15, -1), (16, -1), (17, 1), (21, -1), (22, -1), (23, -1)], [(4, -1), (5, 1), (7, 1), (8, 1), (9, -1), (11, -1)]⟩,
  ⟨[(0, 1), (2, 1), (4, 1), (12, -1), (16, -1)], [(0, -1), (1, 1)], [(0, -2)]⟩,
  ⟨[(7, 1)], [(1, -1), (2, 1), (3, 1), (6, -2), (10, 2), (17, 1), (18, -1), (19, -1)], [(4, 1), (5, 1), (6, -1), (8, -1), (9, -1), (10, 1)]⟩,
  ⟨[(7, -1), (8, -1)], [(9, 1), (10, -1), (11, 1), (12, -1), (14, -1), (15, 1)], [(2, -1), (3, 1), (6, 1), (7, -1)]⟩,
  ⟨[(11, -1)], [(5, 1), (6, 1), (7, -1), (9, -1), (10, -1), (11, 1), (13, 1), (14, -1), (15, -1), (21, 1), (22, -1), (23, -1)], [(4, -1), (5, -1), (7, 1), (8, 1), (9, 1), (11, -1)]⟩,
  ⟨[(2, 1), (7, 1), (8, 1)], [(5, -1), (6, -1), (7, 1), (10, 2)], [(2, 1), (3, -1), (4, 1), (5, -1), (7, 1)]⟩,
  ⟨[(0, 1), (6, 1), (7, 1)], [(1, -1), (2, 1), (3, 1), (17, 1), (18, -1), (19, -1)], [(6, 1), (7, 1)]⟩
]

def L4_part1 : List (Term 18 24 12 ℤ) := [
  ⟨[(2, 1), (8, 1), (11, 1)], [(5, -1), (6, -1), (7, 1), (9, 1), (10, 1), (11, -1)], [(4, -1), (5, 1), (7, -1)]⟩,
  ⟨[(11, -1), (15, -1)], [(12, -1), (13, -1), (21, -1), (22, 1), (23, -1)], [(4, -1), (5, 1), (7, 1), (8, 1), (9, 1), (11, -1)]⟩,
  ⟨[(5, -1), (14, 1), (17, 1)], [(12, 1), (14, 1), (15, 1), (20, 1), (22, 1), (23, 1)], [(8, 1), (9, -1), (11, 1)]⟩,
  ⟨[(0, -1)], [(1, -1), (2, -1), (3, -1), (12, -1), (14, -1), (15, -1)], [(2, 1), (3, 1), (6, -1), (7, -1)]⟩,
  ⟨[(4, -1)], [(5, -1), (6, -1), (7, 1), (18, 2)], [(0, 1), (1, -1), (2, -1), (8, 1), (9, -1), (10, -1)]⟩,
  ⟨[(1, -1), (12, 1), (13, 1)], [(5, 1), (6, 1), (7, 1), (9, -1), (10, -1), (11, -1)], [(10, 1), (11, 1)]⟩,
  ⟨[(0, 1), (9, 1), (11, -1)], [(1, 1), (2, -1), (3, 1), (12, 1), (14, 1), (15, 1)], [(0, 1), (1, 1), (2, -1), (6, 1), (7, 1)]⟩,
  ⟨[(12, -2), (16, -2)], [(16, 1), (17, 1), (20, 1), (22, 1), (23, -1)], [(0, -1), (8, -1)]⟩,
  ⟨[(5, -1), (12, 1), (16, 1)], [(17, -1), (18, 1), (19, 1), (20, -1), (22, -1), (23, 1)], [(0, 2), (8, 1), (9, -1), (11, 1)]⟩,
  ⟨[(6, 1), (10, 1)], [(0, 1), (2, 1), (3, -1), (8, -1), (9, -1)], [(0, -1), (1, -1), (3, 1), (4, 1), (5, 1), (7, -1)]⟩,
  ⟨[(6, -1), (9, 1), (11, -1), (12, -1)], [(1, -1), (2, 1), (3, -1)], [(4, 1), (5, 1), (7, 1)]⟩,
  ⟨[(1, 1), (15, 1), (17, -1)], [(4, 1), (5, 1), (22, -2)], [(0, 1), (1, 1), (3, 1), (10, 1), (11, 1)]⟩,
  ⟨[(6, 1), (8, 1), (10, 1), (14, 1)], [(8, -1), (9, -1)], [(4, -2)]⟩,
  ⟨[(4, -1), (12, 1), (16, 1)], [(0, -1), (1, 1), (16, 1), (18, 1), (19, 1)], [(0, -2), (8, -1), (9, 1), (10, 1)]⟩
]

def L4_terms : List (Term 18 24 12 ℤ) :=
  L4_part0 ++ L4_part1

theorem L4_slice0 : checkSlice L4_terms 0 ((mmTarget 3 6 4 2 0 (fun _ => [])) 0) = true :=
  checkSlice_of_pack 1024 L4_terms 0 ((mmTarget 3 6 4 2 0 (fun _ => [])) 0) (by decide +kernel) (by decide +kernel)

theorem L4_slice1 : checkSlice L4_terms 1 ((mmTarget 3 6 4 2 0 (fun _ => [])) 1) = true :=
  checkSlice_of_pack 1024 L4_terms 1 ((mmTarget 3 6 4 2 0 (fun _ => [])) 1) (by decide +kernel) (by decide +kernel)

theorem L4_slice2 : checkSlice L4_terms 2 ((mmTarget 3 6 4 2 0 (fun _ => [])) 2) = true :=
  checkSlice_of_pack 1024 L4_terms 2 ((mmTarget 3 6 4 2 0 (fun _ => [])) 2) (by decide +kernel) (by decide +kernel)

theorem L4_slice3 : checkSlice L4_terms 3 ((mmTarget 3 6 4 2 0 (fun _ => [])) 3) = true :=
  checkSlice_of_pack 1024 L4_terms 3 ((mmTarget 3 6 4 2 0 (fun _ => [])) 3) (by decide +kernel) (by decide +kernel)

theorem L4_slice4 : checkSlice L4_terms 4 ((mmTarget 3 6 4 2 0 (fun _ => [])) 4) = true :=
  checkSlice_of_pack 1024 L4_terms 4 ((mmTarget 3 6 4 2 0 (fun _ => [])) 4) (by decide +kernel) (by decide +kernel)

theorem L4_slice5 : checkSlice L4_terms 5 ((mmTarget 3 6 4 2 0 (fun _ => [])) 5) = true :=
  checkSlice_of_pack 1024 L4_terms 5 ((mmTarget 3 6 4 2 0 (fun _ => [])) 5) (by decide +kernel) (by decide +kernel)

theorem L4_slice6 : checkSlice L4_terms 6 ((mmTarget 3 6 4 2 0 (fun _ => [])) 6) = true :=
  checkSlice_of_pack 1024 L4_terms 6 ((mmTarget 3 6 4 2 0 (fun _ => [])) 6) (by decide +kernel) (by decide +kernel)

theorem L4_slice7 : checkSlice L4_terms 7 ((mmTarget 3 6 4 2 0 (fun _ => [])) 7) = true :=
  checkSlice_of_pack 1024 L4_terms 7 ((mmTarget 3 6 4 2 0 (fun _ => [])) 7) (by decide +kernel) (by decide +kernel)

theorem L4_slice8 : checkSlice L4_terms 8 ((mmTarget 3 6 4 2 0 (fun _ => [])) 8) = true :=
  checkSlice_of_pack 1024 L4_terms 8 ((mmTarget 3 6 4 2 0 (fun _ => [])) 8) (by decide +kernel) (by decide +kernel)

theorem L4_slice9 : checkSlice L4_terms 9 ((mmTarget 3 6 4 2 0 (fun _ => [])) 9) = true :=
  checkSlice_of_pack 1024 L4_terms 9 ((mmTarget 3 6 4 2 0 (fun _ => [])) 9) (by decide +kernel) (by decide +kernel)

theorem L4_slice10 : checkSlice L4_terms 10 ((mmTarget 3 6 4 2 0 (fun _ => [])) 10) = true :=
  checkSlice_of_pack 1024 L4_terms 10 ((mmTarget 3 6 4 2 0 (fun _ => [])) 10) (by decide +kernel) (by decide +kernel)

theorem L4_slice11 : checkSlice L4_terms 11 ((mmTarget 3 6 4 2 0 (fun _ => [])) 11) = true :=
  checkSlice_of_pack 1024 L4_terms 11 ((mmTarget 3 6 4 2 0 (fun _ => [])) 11) (by decide +kernel) (by decide +kernel)

theorem L4_slice12 : checkSlice L4_terms 12 ((mmTarget 3 6 4 2 0 (fun _ => [])) 12) = true :=
  checkSlice_of_pack 1024 L4_terms 12 ((mmTarget 3 6 4 2 0 (fun _ => [])) 12) (by decide +kernel) (by decide +kernel)

theorem L4_slice13 : checkSlice L4_terms 13 ((mmTarget 3 6 4 2 0 (fun _ => [])) 13) = true :=
  checkSlice_of_pack 1024 L4_terms 13 ((mmTarget 3 6 4 2 0 (fun _ => [])) 13) (by decide +kernel) (by decide +kernel)

theorem L4_slice14 : checkSlice L4_terms 14 ((mmTarget 3 6 4 2 0 (fun _ => [])) 14) = true :=
  checkSlice_of_pack 1024 L4_terms 14 ((mmTarget 3 6 4 2 0 (fun _ => [])) 14) (by decide +kernel) (by decide +kernel)

theorem L4_slice15 : checkSlice L4_terms 15 ((mmTarget 3 6 4 2 0 (fun _ => [])) 15) = true :=
  checkSlice_of_pack 1024 L4_terms 15 ((mmTarget 3 6 4 2 0 (fun _ => [])) 15) (by decide +kernel) (by decide +kernel)

theorem L4_slice16 : checkSlice L4_terms 16 ((mmTarget 3 6 4 2 0 (fun _ => [])) 16) = true :=
  checkSlice_of_pack 1024 L4_terms 16 ((mmTarget 3 6 4 2 0 (fun _ => [])) 16) (by decide +kernel) (by decide +kernel)

theorem L4_slice17 : checkSlice L4_terms 17 ((mmTarget 3 6 4 2 0 (fun _ => [])) 17) = true :=
  checkSlice_of_pack 1024 L4_terms 17 ((mmTarget 3 6 4 2 0 (fun _ => [])) 17) (by decide +kernel) (by decide +kernel)

theorem L4_checked : check L4_terms (mmTarget 3 6 4 2 0 (fun _ => [])) = true := by
  rw [check_eq_true_iff]
  intro i
  fin_cases i
  · exact L4_slice0
  · exact L4_slice1
  · exact L4_slice2
  · exact L4_slice3
  · exact L4_slice4
  · exact L4_slice5
  · exact L4_slice6
  · exact L4_slice7
  · exact L4_slice8
  · exact L4_slice9
  · exact L4_slice10
  · exact L4_slice11
  · exact L4_slice12
  · exact L4_slice13
  · exact L4_slice14
  · exact L4_slice15
  · exact L4_slice16
  · exact L4_slice17

theorem L4_length : L4_terms.length = 54 := by
  decide +kernel

theorem L4_rank_le (S : Type) [CommRing S] (hD : IsUnit ((2 : ℤ) : S)) :
    tensorRank (Tensor.matMul 3 6 4 : Tensor _ _ _ S) ≤ 54 :=
  (rank_le_of_check (m := 3) (n := 6) (p := 4) 2 0 (fun _ => []) L4_terms L4_checked S
    (by simp) hD).trans_eq
    L4_length

/-! A decomposition of `64` times `⟨3, 3, 6⟩` into 40 products with integer coefficients. -/

def L5_part0 : List (Term 9 18 18 ℤ) := [
  ⟨[(0, 1), (2, -1), (4, 1), (5, -1), (6, -1), (7, 1)], [(2, -1), (3, -1), (4, -8), (7, 1), (10, 8), (11, -1), (12, -8), (13, -1), (15, 1)], [(0, 1), (2, -8), (3, -8), (6, 1), (7, 8), (11, -8), (14, 8), (16, 1), (17, -8)]⟩,
  ⟨[(0, 1), (2, 1), (4, 1), (5, -1), (6, -1), (7, -1)], [(2, -1), (3, 1), (4, 8), (7, -1), (10, 8), (11, -1), (12, -8), (13, 1), (15, 1)], [(0, -1), (2, -8), (3, 8), (6, 1), (7, -8), (11, -8), (14, 8), (16, -1), (17, 8)]⟩,
  ⟨[(0, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, -1)], [(2, -1), (3, -1), (4, 8), (7, 1), (10, -8), (11, -1), (12, -8), (13, 1), (15, -1)], [(0, -1), (2, -8), (3, -8), (6, -1), (7, 8), (11, -8), (14, -8), (16, 1), (17, 8)]⟩,
  ⟨[(0, 1), (2, -1), (4, 1), (5, 1), (6, 1), (7, 1)], [(2, 1), (3, -1), (4, 8), (7, 1), (10, 8), (11, 1), (12, 8), (13, 1), (15, 1)], [(0, -1), (2, 8), (3, -8), (6, 1), (7, 8), (11, 8), (14, 8), (16, 1), (17, 8)]⟩,
  ⟨[(0, -1), (2, -1), (4, 1), (5, -1), (6, 1), (7, 1)], [(0, -8), (2, 1), (5, -1), (6, -8), (7, 1), (9, 1), (13, -1), (16, 8), (17, -1)], [(2, -8), (4, -1), (5, 8), (7, 8), (9, 8), (10, -1), (12, -1), (14, 8), (15, 8)]⟩,
  ⟨[(0, -1), (2, -1), (4, 1), (5, 1), (6, -1), (7, 1)], [(0, -8), (2, 1), (5, 1), (6, 8), (7, -1), (9, 1), (13, -1), (16, 8), (17, 1)], [(2, -8), (4, -1), (5, -8), (7, -8), (9, 8), (10, 1), (12, 1), (14, -8), (15, 8)]⟩,
  ⟨[(0, -1), (2, 1), (4, 1), (5, -1), (6, 1), (7, -1)], [(0, -8), (2, -1), (5, -1), (6, 8), (7, 1), (9, -1), (13, -1), (16, -8), (17, 1)], [(2, 8), (4, -1), (5, 8), (7, 8), (9, -8), (10, 1), (12, -1), (14, -8), (15, 8)]⟩,
  ⟨[(0, -1), (2, 1), (4, 1), (5, 1), (6, -1), (7, -1)], [(0, 8), (2, 1), (5, -1), (6, 8), (7, 1), (9, 1), (13, 1), (16, 8), (17, 1)], [(2, -8), (4, 1), (5, 8), (7, 8), (9, 8), (10, 1), (12, -1), (14, -8), (15, -8)]⟩,
  ⟨[(0, -1), (2, 1), (4, 1), (5, -1), (6, -1), (7, 1)], [(0, -8), (1, -1), (3, 1), (6, 8), (8, 1), (11, 1), (14, -1), (15, -1), (16, -8)], [(1, 8), (3, -8), (4, -1), (8, 8), (10, 1), (11, 8), (12, 1), (13, 8), (17, 8)]⟩,
  ⟨[(0, -1), (2, -1), (4, 1), (5, 1), (6, 1), (7, -1)], [(0, -8), (1, 1), (3, -1), (6, 8), (8, -1), (11, -1), (14, -1), (15, -1), (16, 8)], [(1, -8), (3, 8), (4, -1), (8, -8), (10, 1), (11, -8), (12, -1), (13, 8), (17, 8)]⟩,
  ⟨[(0, 1), (2, 1), (4, -1), (5, 1), (6, 1), (7, 1)], [(0, -8), (1, 1), (3, 1), (6, -8), (8, 1), (11, -1), (14, -1), (15, 1), (16, 8)], [(1, 8), (3, 8), (4, 1), (8, -8), (10, 1), (11, 8), (12, -1), (13, 8), (17, -8)]⟩,
  ⟨[(0, -1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 1)], [(0, 8), (1, 1), (3, 1), (6, 8), (8, 1), (11, -1), (14, 1), (15, -1), (16, 8)], [(1, -8), (3, -8), (4, 1), (8, 8), (10, 1), (11, -8), (12, 1), (13, 8), (17, -8)]⟩,
  ⟨[(0, 1), (2, 1), (4, 1), (5, 1), (6, -1), (7, 1)], [(1, -1), (4, 8), (5, 1), (8, 1), (9, 1), (10, -8), (12, -8), (14, 1), (17, 1)], [(0, -1), (1, -8), (5, 8), (6, -1), (8, 8), (9, 8), (13, 8), (15, 8), (16, -1)]⟩,
  ⟨[(0, 1), (2, 1), (4, 1), (5, -1), (6, 1), (7, 1)], [(1, 1), (4, -8), (5, 1), (8, 1), (9, -1), (10, -8), (12, 8), (14, -1), (17, 1)], [(0, 1), (1, 8), (5, 8), (6, -1), (8, 8), (9, -8), (13, 8), (15, -8), (16, -1)]⟩,
  ⟨[(0, -1), (2, 1), (4, -1), (5, -1), (6, 1), (7, 1)], [(1, -1), (4, -8), (5, -1), (8, -1), (9, 1), (10, -8), (12, -8), (14, -1), (17, 1)], [(0, -1), (1, 8), (5, 8), (6, 1), (8, 8), (9, -8), (13, -8), (15, 8), (16, -1)]⟩,
  ⟨[(0, -1), (2, 1), (4, -1), (5, 1), (6, -1), (7, 1)], [(1, -1), (4, -8), (5, 1), (8, 1), (9, 1), (10, 8), (12, -8), (14, -1), (17, -1)], [(0, -1), (1, 8), (5, -8), (6, -1), (8, -8), (9, -8), (13, 8), (15, 8), (16, 1)]⟩,
  ⟨[(0, 1), (2, 1), (6, -1), (8, -1)], [(3, 1), (5, 1), (7, -1), (8, 1), (12, -8), (13, 1), (14, 1), (15, 1), (16, -8), (17, 1)], [(1, 8), (2, 8), (9, -8), (11, 8), (12, 1), (13, -8), (14, -8), (15, -8), (16, 1), (17, -8)]⟩,
  ⟨[(0, -1), (2, -1), (6, -1), (8, -1)], [(3, 1), (5, 1), (7, -1), (8, 1), (12, 8), (13, -1), (14, -1), (15, 1), (16, 8), (17, 1)], [(1, 8), (2, 8), (9, -8), (11, 8), (12, -1), (13, 8), (14, 8), (15, -8), (16, -1), (17, -8)]⟩,
  ⟨[(0, 1), (2, -1), (6, 1), (8, -1)], [(3, 1), (5, 1), (7, -1), (8, 1), (12, -8), (13, -1), (14, -1), (15, -1), (16, -8), (17, -1)], [(1, 8), (2, 8), (9, -8), (11, 8), (12, 1), (13, 8), (14, 8), (15, 8), (16, 1), (17, 8)]⟩,
  ⟨[(0, 1), (2, -1), (6, -1), (8, 1)], [(3, 1), (5, 1), (7, -1), (8, 1), (12, 8), (13, 1), (14, 1), (15, -1), (16, 8), (17, -1)], [(1, -8), (2, -8), (9, 8), (11, -8), (12, 1), (13, 8), (14, 8), (15, -8), (16, 1), (17, -8)]⟩,
  ⟨[(0, 1), (1, 1), (6, -1), (7, -1)], [(0, -8), (4, -8), (6, -8), (7, 1), (8, -1), (9, 1), (10, -8), (11, 1), (13, -1), (14, -1)], [(0, -1), (1, 8), (2, -8), (3, 8), (4, -1), (5, 8), (6, 1), (10, -1), (13, -8), (14, 8)]⟩,
  ⟨[(0, 1), (1, -1), (6, 1), (7, -1)], [(0, -8), (4, -8), (6, 8), (7, -1), (8, 1), (9, 1), (10, 8), (11, 1), (13, -1), (14, -1)], [(0, -1), (1, 8), (2, -8), (3, -8), (4, -1), (5, -8), (6, -1), (10, 1), (13, 8), (14, -8)]⟩,
  ⟨[(0, 1), (1, 1), (6, 1), (7, 1)], [(0, -8), (4, -8), (6, -8), (7, -1), (8, 1), (9, -1), (10, -8), (11, -1), (13, -1), (14, -1)], [(0, -1), (1, -8), (2, 8), (3, -8), (4, -1), (5, -8), (6, 1), (10, -1), (13, -8), (14, 8)]⟩,
  ⟨[(0, -1), (1, 1), (6, 1), (7, -1)], [(0, 8), (4, 8), (6, -8), (7, -1), (8, 1), (9, 1), (10, -8), (11, 1), (13, 1), (14, 1)], [(0, -1), (1, -8), (2, 8), (3, 8), (4, -1), (5, 8), (6, -1), (10, 1), (13, 8), (14, -8)]⟩,
  ⟨[(3, -1), (4, -1), (6, -1), (7, -1)], [(0, -8), (1, -1), (2, 1), (3, -1), (4, 8), (5, -1), (6, -8), (10, 8), (15, 1), (17, -1)], [(0, -1), (4, -1), (6, 1), (7, 8), (8, -8), (9, 8), (10, -1), (11, 8), (15, 8), (17, 8)]⟩,
  ⟨[(3, -1), (4, 1), (6, -1), (7, 1)], [(0, -8), (1, -1), (2, 1), (3, 1), (4, 8), (5, 1), (6, 8), (10, -8), (15, -1), (17, 1)], [(0, 1), (4, 1), (6, 1), (7, 8), (8, -8), (9, -8), (10, -1), (11, -8), (15, -8), (17, -8)]⟩,
  ⟨[(3, -1), (4, 1), (6, 1), (7, -1)], [(0, -8), (1, 1), (2, -1), (3, -1), (4, 8), (5, -1), (6, 8), (10, -8), (15, -1), (17, 1)], [(0, 1), (4, 1), (6, 1), (7, -8), (8, 8), (9, 8), (10, -1), (11, 8), (15, -8), (17, -8)]⟩,
  ⟨[(3, -1), (4, -1), (6, 1), (7, 1)], [(0, 8), (1, -1), (2, 1), (3, -1), (4, -8), (5, -1), (6, 8), (10, -8), (15, -1), (17, 1)], [(0, 1), (4, 1), (6, -1), (7, 8), (8, -8), (9, 8), (10, 1), (11, 8), (15, -8), (17, -8)]⟩,
  ⟨[(4, -1), (5, 1), (7, -1), (8, 1)], [(3, 1), (5, 1), (7, -1), (8, 1), (12, 8), (13, 1), (14, -1), (15, -1), (16, -8), (17, 1)], [(1, 8), (2, 8), (9, -8), (11, 8), (12, 1), (13, 8), (14, -8), (15, -8), (16, -1), (17, 8)]⟩,
  ⟨[(4, -1), (5, -1), (7, -1), (8, -1)], [(3, 1), (5, 1), (7, -1), (8, 1), (12, -8), (13, -1), (14, 1), (15, -1), (16, 8), (17, 1)], [(1, -8), (2, -8), (9, 8), (11, -8), (12, 1), (13, 8), (14, -8), (15, 8), (16, -1), (17, -8)]⟩,
  ⟨[(4, -1), (5, -1), (7, 1), (8, 1)], [(3, 1), (5, 1), (7, -1), (8, 1), (12, 8), (13, -1), (14, 1), (15, 1), (16, -8), (17, -1)], [(1, 8), (2, 8), (9, -8), (11, 8), (12, 1), (13, -8), (14, 8), (15, 8), (16, -1), (17, -8)]⟩,
  ⟨[(4, 1), (5, -1), (7, -1), (8, 1)], [(3, 1), (5, 1), (7, -1), (8, 1), (12, -8), (13, 1), (14, -1), (15, 1), (16, 8), (17, -1)], [(1, 8), (2, 8), (9, -8), (11, 8), (12, -1), (13, 8), (14, -8), (15, 8), (16, 1), (17, -8)]⟩,
  ⟨[(1, 1), (2, 1), (4, 1), (5, 1)], [(0, 8), (4, 8), (6, 8), (7, 1), (8, 1), (9, 1), (10, -8), (11, -1), (13, 1), (14, 1)], [(0, 1), (1, 8), (2, 8), (3, 8), (4, -1), (5, -8), (6, 1), (10, -1), (13, -8), (14, 8)]⟩,
  ⟨[(1, -1), (2, 1), (4, 1), (5, -1)], [(0, -8), (4, -8), (6, 8), (7, 1), (8, 1), (9, -1), (10, -8), (11, 1), (13, -1), (14, -1)], [(0, -1), (1, -8), (2, -8), (3, 8), (4, 1), (5, -8), (6, 1), (10, -1), (13, -8), (14, 8)]⟩,
  ⟨[(1, 1), (2, -1), (4, 1), (5, -1)], [(0, -8), (4, -8), (6, -8), (7, 1), (8, 1), (9, 1), (10, 8), (11, -1), (13, -1), (14, -1)], [(0, -1), (1, 8), (2, 8), (3, 8), (4, 1), (5, -8), (6, -1), (10, 1), (13, 8), (14, -8)]⟩,
  ⟨[(1, -1), (2, -1), (4, 1), (5, 1)], [(0, 8), (4, 8), (6, -8), (7, 1), (8, 1), (9, -1), (10, 8), (11, 1), (13, 1), (14, 1)], [(0, 1), (1, -8), (2, -8), (3, 8), (4, -1), (5, -8), (6, -1), (10, 1), (13, 8), (14, -8)]⟩,
  ⟨[(0, -1), (2, 1), (3, 1), (5, -1)], [(0, 8), (1, 1), (2, 1), (3, -1), (4, 8), (5, 1), (6, -8), (10, 8), (15, 1), (17, -1)], [(0, -1), (4, -1), (6, 1), (7, 8), (8, 8), (9, -8), (10, 1), (11, 8), (15, 8), (17, 8)]⟩,
  ⟨[(0, -1), (2, -1), (3, -1), (5, -1)], [(0, 8), (1, -1), (2, -1), (3, -1), (4, 8), (5, 1), (6, 8), (10, -8), (15, -1), (17, 1)], [(0, -1), (4, -1), (6, -1), (7, 8), (8, 8), (9, 8), (10, -1), (11, -8), (15, 8), (17, 8)]⟩,
  ⟨[(0, 1), (2, -1), (3, 1), (5, -1)], [(0, 8), (1, 1), (2, 1), (3, 1), (4, 8), (5, -1), (6, 8), (10, -8), (15, -1), (17, 1)], [(0, 1), (4, 1), (6, 1), (7, 8), (8, 8), (9, 8), (10, 1), (11, -8), (15, -8), (17, -8)]⟩,
  ⟨[(0, -1), (2, -1), (3, 1), (5, 1)], [(0, -8), (1, 1), (2, 1), (3, -1), (4, -8), (5, 1), (6, 8), (10, -8), (15, -1), (17, 1)], [(0, 1), (4, 1), (6, -1), (7, 8), (8, 8), (9, -8), (10, -1), (11, 8), (15, -8), (17, -8)]⟩
]

def L5_terms : List (Term 9 18 18 ℤ) :=
  L5_part0

theorem L5_slice0 : checkSlice L5_terms 0 ((mmTarget 3 3 6 64 0 (fun _ => [])) 0) = true :=
  checkSlice_of_pack 131072 L5_terms 0 ((mmTarget 3 3 6 64 0 (fun _ => [])) 0) (by decide +kernel) (by decide +kernel)

theorem L5_slice1 : checkSlice L5_terms 1 ((mmTarget 3 3 6 64 0 (fun _ => [])) 1) = true :=
  checkSlice_of_pack 131072 L5_terms 1 ((mmTarget 3 3 6 64 0 (fun _ => [])) 1) (by decide +kernel) (by decide +kernel)

theorem L5_slice2 : checkSlice L5_terms 2 ((mmTarget 3 3 6 64 0 (fun _ => [])) 2) = true :=
  checkSlice_of_pack 131072 L5_terms 2 ((mmTarget 3 3 6 64 0 (fun _ => [])) 2) (by decide +kernel) (by decide +kernel)

theorem L5_slice3 : checkSlice L5_terms 3 ((mmTarget 3 3 6 64 0 (fun _ => [])) 3) = true :=
  checkSlice_of_pack 131072 L5_terms 3 ((mmTarget 3 3 6 64 0 (fun _ => [])) 3) (by decide +kernel) (by decide +kernel)

theorem L5_slice4 : checkSlice L5_terms 4 ((mmTarget 3 3 6 64 0 (fun _ => [])) 4) = true :=
  checkSlice_of_pack 131072 L5_terms 4 ((mmTarget 3 3 6 64 0 (fun _ => [])) 4) (by decide +kernel) (by decide +kernel)

theorem L5_slice5 : checkSlice L5_terms 5 ((mmTarget 3 3 6 64 0 (fun _ => [])) 5) = true :=
  checkSlice_of_pack 131072 L5_terms 5 ((mmTarget 3 3 6 64 0 (fun _ => [])) 5) (by decide +kernel) (by decide +kernel)

theorem L5_slice6 : checkSlice L5_terms 6 ((mmTarget 3 3 6 64 0 (fun _ => [])) 6) = true :=
  checkSlice_of_pack 131072 L5_terms 6 ((mmTarget 3 3 6 64 0 (fun _ => [])) 6) (by decide +kernel) (by decide +kernel)

theorem L5_slice7 : checkSlice L5_terms 7 ((mmTarget 3 3 6 64 0 (fun _ => [])) 7) = true :=
  checkSlice_of_pack 131072 L5_terms 7 ((mmTarget 3 3 6 64 0 (fun _ => [])) 7) (by decide +kernel) (by decide +kernel)

theorem L5_slice8 : checkSlice L5_terms 8 ((mmTarget 3 3 6 64 0 (fun _ => [])) 8) = true :=
  checkSlice_of_pack 131072 L5_terms 8 ((mmTarget 3 3 6 64 0 (fun _ => [])) 8) (by decide +kernel) (by decide +kernel)

theorem L5_checked : check L5_terms (mmTarget 3 3 6 64 0 (fun _ => [])) = true := by
  rw [check_eq_true_iff]
  intro i
  fin_cases i
  · exact L5_slice0
  · exact L5_slice1
  · exact L5_slice2
  · exact L5_slice3
  · exact L5_slice4
  · exact L5_slice5
  · exact L5_slice6
  · exact L5_slice7
  · exact L5_slice8

theorem L5_length : L5_terms.length = 40 := by
  decide +kernel

theorem L5_rank_le (S : Type) [CommRing S] (hD : IsUnit ((64 : ℤ) : S)) :
    tensorRank (Tensor.matMul 3 3 6 : Tensor _ _ _ S) ≤ 40 :=
  (rank_le_of_check (m := 3) (n := 3) (p := 6) 64 0 (fun _ => []) L5_terms L5_checked S
    (by simp) hD).trans_eq
    L5_length

/-! A decomposition of `64` times `⟨3, 6, 6⟩` into 80 products with integer coefficients. -/

def L6_part0 : List (Term 18 36 18 ℤ) := [
  ⟨[(0, 1), (4, -1), (8, 1), (10, -1), (12, -1), (14, 1)], [(2, -1), (3, -1), (4, -8), (13, 1), (16, 8), (17, -1), (24, -8), (25, -1), (27, 1)], [(0, 1), (2, -8), (3, -8), (6, 1), (7, 8), (11, -8), (14, 8), (16, 1), (17, -8)]⟩,
  ⟨[(1, 1), (5, -1), (9, 1), (11, -1), (13, -1), (15, 1)], [(8, -1), (9, -1), (10, -8), (19, 1), (22, 8), (23, -1), (30, -8), (31, -1), (33, 1)], [(0, 1), (2, -8), (3, -8), (6, 1), (7, 8), (11, -8), (14, 8), (16, 1), (17, -8)]⟩,
  ⟨[(0, 1), (4, 1), (8, 1), (10, -1), (12, -1), (14, -1)], [(2, -1), (3, 1), (4, 8), (13, -1), (16, 8), (17, -1), (24, -8), (25, 1), (27, 1)], [(0, -1), (2, -8), (3, 8), (6, 1), (7, -8), (11, -8), (14, 8), (16, -1), (17, 8)]⟩,
  ⟨[(1, 1), (5, 1), (9, 1), (11, -1), (13, -1), (15, -1)], [(8, -1), (9, 1), (10, 8), (19, -1), (22, 8), (23, -1), (30, -8), (31, 1), (33, 1)], [(0, -1), (2, -8), (3, 8), (6, 1), (7, -8), (11, -8), (14, 8), (16, -1), (17, 8)]⟩,
  ⟨[(0, 1), (4, 1), (8, 1), (10, 1), (12, 1), (14, -1)], [(2, -1), (3, -1), (4, 8), (13, 1), (16, -8), (17, -1), (24, -8), (25, 1), (27, -1)], [(0, -1), (2, -8), (3, -8), (6, -1), (7, 8), (11, -8), (14, -8), (16, 1), (17, 8)]⟩,
  ⟨[(1, 1), (5, 1), (9, 1), (11, 1), (13, 1), (15, -1)], [(8, -1), (9, -1), (10, 8), (19, 1), (22, -8), (23, -1), (30, -8), (31, 1), (33, -1)], [(0, -1), (2, -8), (3, -8), (6, -1), (7, 8), (11, -8), (14, -8), (16, 1), (17, 8)]⟩,
  ⟨[(0, 1), (4, -1), (8, 1), (10, 1), (12, 1), (14, 1)], [(2, 1), (3, -1), (4, 8), (13, 1), (16, 8), (17, 1), (24, 8), (25, 1), (27, 1)], [(0, -1), (2, 8), (3, -8), (6, 1), (7, 8), (11, 8), (14, 8), (16, 1), (17, 8)]⟩,
  ⟨[(1, 1), (5, -1), (9, 1), (11, 1), (13, 1), (15, 1)], [(8, 1), (9, -1), (10, 8), (19, 1), (22, 8), (23, 1), (30, 8), (31, 1), (33, 1)], [(0, -1), (2, 8), (3, -8), (6, 1), (7, 8), (11, 8), (14, 8), (16, 1), (17, 8)]⟩,
  ⟨[(0, -1), (4, -1), (8, 1), (10, -1), (12, 1), (14, 1)], [(0, -8), (2, 1), (5, -1), (12, -8), (13, 1), (15, 1), (25, -1), (28, 8), (29, -1)], [(2, -8), (4, -1), (5, 8), (7, 8), (9, 8), (10, -1), (12, -1), (14, 8), (15, 8)]⟩,
  ⟨[(1, -1), (5, -1), (9, 1), (11, -1), (13, 1), (15, 1)], [(6, -8), (8, 1), (11, -1), (18, -8), (19, 1), (21, 1), (31, -1), (34, 8), (35, -1)], [(2, -8), (4, -1), (5, 8), (7, 8), (9, 8), (10, -1), (12, -1), (14, 8), (15, 8)]⟩,
  ⟨[(0, -1), (4, -1), (8, 1), (10, 1), (12, -1), (14, 1)], [(0, -8), (2, 1), (5, 1), (12, 8), (13, -1), (15, 1), (25, -1), (28, 8), (29, 1)], [(2, -8), (4, -1), (5, -8), (7, -8), (9, 8), (10, 1), (12, 1), (14, -8), (15, 8)]⟩,
  ⟨[(1, -1), (5, -1), (9, 1), (11, 1), (13, -1), (15, 1)], [(6, -8), (8, 1), (11, 1), (18, 8), (19, -1), (21, 1), (31, -1), (34, 8), (35, 1)], [(2, -8), (4, -1), (5, -8), (7, -8), (9, 8), (10, 1), (12, 1), (14, -8), (15, 8)]⟩,
  ⟨[(0, -1), (4, 1), (8, 1), (10, -1), (12, 1), (14, -1)], [(0, -8), (2, -1), (5, -1), (12, 8), (13, 1), (15, -1), (25, -1), (28, -8), (29, 1)], [(2, 8), (4, -1), (5, 8), (7, 8), (9, -8), (10, 1), (12, -1), (14, -8), (15, 8)]⟩,
  ⟨[(1, -1), (5, 1), (9, 1), (11, -1), (13, 1), (15, -1)], [(6, -8), (8, -1), (11, -1), (18, 8), (19, 1), (21, -1), (31, -1), (34, -8), (35, 1)], [(2, 8), (4, -1), (5, 8), (7, 8), (9, -8), (10, 1), (12, -1), (14, -8), (15, 8)]⟩,
  ⟨[(0, -1), (4, 1), (8, 1), (10, 1), (12, -1), (14, -1)], [(0, 8), (2, 1), (5, -1), (12, 8), (13, 1), (15, 1), (25, 1), (28, 8), (29, 1)], [(2, -8), (4, 1), (5, 8), (7, 8), (9, 8), (10, 1), (12, -1), (14, -8), (15, -8)]⟩,
  ⟨[(1, -1), (5, 1), (9, 1), (11, 1), (13, -1), (15, -1)], [(6, 8), (8, 1), (11, -1), (18, 8), (19, 1), (21, 1), (31, 1), (34, 8), (35, 1)], [(2, -8), (4, 1), (5, 8), (7, 8), (9, 8), (10, 1), (12, -1), (14, -8), (15, -8)]⟩,
  ⟨[(0, -1), (4, 1), (8, 1), (10, -1), (12, -1), (14, 1)], [(0, -8), (1, -1), (3, 1), (12, 8), (14, 1), (17, 1), (26, -1), (27, -1), (28, -8)], [(1, 8), (3, -8), (4, -1), (8, 8), (10, 1), (11, 8), (12, 1), (13, 8), (17, 8)]⟩,
  ⟨[(1, -1), (5, 1), (9, 1), (11, -1), (13, -1), (15, 1)], [(6, -8), (7, -1), (9, 1), (18, 8), (20, 1), (23, 1), (32, -1), (33, -1), (34, -8)], [(1, 8), (3, -8), (4, -1), (8, 8), (10, 1), (11, 8), (12, 1), (13, 8), (17, 8)]⟩,
  ⟨[(0, -1), (4, -1), (8, 1), (10, 1), (12, 1), (14, -1)], [(0, -8), (1, 1), (3, -1), (12, 8), (14, -1), (17, -1), (26, -1), (27, -1), (28, 8)], [(1, -8), (3, 8), (4, -1), (8, -8), (10, 1), (11, -8), (12, -1), (13, 8), (17, 8)]⟩,
  ⟨[(1, -1), (5, -1), (9, 1), (11, 1), (13, 1), (15, -1)], [(6, -8), (7, 1), (9, -1), (18, 8), (20, -1), (23, -1), (32, -1), (33, -1), (34, 8)], [(1, -8), (3, 8), (4, -1), (8, -8), (10, 1), (11, -8), (12, -1), (13, 8), (17, 8)]⟩,
  ⟨[(0, 1), (4, 1), (8, -1), (10, 1), (12, 1), (14, 1)], [(0, -8), (1, 1), (3, 1), (12, -8), (14, 1), (17, -1), (26, -1), (27, 1), (28, 8)], [(1, 8), (3, 8), (4, 1), (8, -8), (10, 1), (11, 8), (12, -1), (13, 8), (17, -8)]⟩,
  ⟨[(1, 1), (5, 1), (9, -1), (11, 1), (13, 1), (15, 1)], [(6, -8), (7, 1), (9, 1), (18, -8), (20, 1), (23, -1), (32, -1), (33, 1), (34, 8)], [(1, 8), (3, 8), (4, 1), (8, -8), (10, 1), (11, 8), (12, -1), (13, 8), (17, -8)]⟩,
  ⟨[(0, -1), (4, 1), (8, 1), (10, 1), (12, 1), (14, 1)], [(0, 8), (1, 1), (3, 1), (12, 8), (14, 1), (17, -1), (26, 1), (27, -1), (28, 8)], [(1, -8), (3, -8), (4, 1), (8, 8), (10, 1), (11, -8), (12, 1), (13, 8), (17, -8)]⟩,
  ⟨[(1, -1), (5, 1), (9, 1), (11, 1), (13, 1), (15, 1)], [(6, 8), (7, 1), (9, 1), (18, 8), (20, 1), (23, -1), (32, 1), (33, -1), (34, 8)], [(1, -8), (3, -8), (4, 1), (8, 8), (10, 1), (11, -8), (12, 1), (13, 8), (17, -8)]⟩,
  ⟨[(0, 1), (4, 1), (8, 1), (10, 1), (12, -1), (14, 1)], [(1, -1), (4, 8), (5, 1), (14, 1), (15, 1), (16, -8), (24, -8), (26, 1), (29, 1)], [(0, -1), (1, -8), (5, 8), (6, -1), (8, 8), (9, 8), (13, 8), (15, 8), (16, -1)]⟩,
  ⟨[(1, 1), (5, 1), (9, 1), (11, 1), (13, -1), (15, 1)], [(7, -1), (10, 8), (11, 1), (20, 1), (21, 1), (22, -8), (30, -8), (32, 1), (35, 1)], [(0, -1), (1, -8), (5, 8), (6, -1), (8, 8), (9, 8), (13, 8), (15, 8), (16, -1)]⟩,
  ⟨[(0, 1), (4, 1), (8, 1), (10, -1), (12, 1), (14, 1)], [(1, 1), (4, -8), (5, 1), (14, 1), (15, -1), (16, -8), (24, 8), (26, -1), (29, 1)], [(0, 1), (1, 8), (5, 8), (6, -1), (8, 8), (9, -8), (13, 8), (15, -8), (16, -1)]⟩,
  ⟨[(1, 1), (5, 1), (9, 1), (11, -1), (13, 1), (15, 1)], [(7, 1), (10, -8), (11, 1), (20, 1), (21, -1), (22, -8), (30, 8), (32, -1), (35, 1)], [(0, 1), (1, 8), (5, 8), (6, -1), (8, 8), (9, -8), (13, 8), (15, -8), (16, -1)]⟩,
  ⟨[(0, -1), (4, 1), (8, -1), (10, -1), (12, 1), (14, 1)], [(1, -1), (4, -8), (5, -1), (14, -1), (15, 1), (16, -8), (24, -8), (26, -1), (29, 1)], [(0, -1), (1, 8), (5, 8), (6, 1), (8, 8), (9, -8), (13, -8), (15, 8), (16, -1)]⟩,
  ⟨[(1, -1), (5, 1), (9, -1), (11, -1), (13, 1), (15, 1)], [(7, -1), (10, -8), (11, -1), (20, -1), (21, 1), (22, -8), (30, -8), (32, -1), (35, 1)], [(0, -1), (1, 8), (5, 8), (6, 1), (8, 8), (9, -8), (13, -8), (15, 8), (16, -1)]⟩,
  ⟨[(0, -1), (4, 1), (8, -1), (10, 1), (12, -1), (14, 1)], [(1, -1), (4, -8), (5, 1), (14, 1), (15, 1), (16, 8), (24, -8), (26, -1), (29, -1)], [(0, -1), (1, 8), (5, -8), (6, -1), (8, -8), (9, -8), (13, 8), (15, 8), (16, 1)]⟩,
  ⟨[(1, -1), (5, 1), (9, -1), (11, 1), (13, -1), (15, 1)], [(7, -1), (10, -8), (11, 1), (20, 1), (21, 1), (22, 8), (30, -8), (32, -1), (35, -1)], [(0, -1), (1, 8), (5, -8), (6, -1), (8, -8), (9, -8), (13, 8), (15, 8), (16, 1)]⟩,
  ⟨[(0, 1), (4, 1), (12, -1), (16, -1)], [(3, 1), (5, 1), (13, -1), (14, 1), (24, -8), (25, 1), (26, 1), (27, 1), (28, -8), (29, 1)], [(1, 8), (2, 8), (9, -8), (11, 8), (12, 1), (13, -8), (14, -8), (15, -8), (16, 1), (17, -8)]⟩,
  ⟨[(1, 1), (5, 1), (13, -1), (17, -1)], [(9, 1), (11, 1), (19, -1), (20, 1), (30, -8), (31, 1), (32, 1), (33, 1), (34, -8), (35, 1)], [(1, 8), (2, 8), (9, -8), (11, 8), (12, 1), (13, -8), (14, -8), (15, -8), (16, 1), (17, -8)]⟩,
  ⟨[(0, -1), (4, -1), (12, -1), (16, -1)], [(3, 1), (5, 1), (13, -1), (14, 1), (24, 8), (25, -1), (26, -1), (27, 1), (28, 8), (29, 1)], [(1, 8), (2, 8), (9, -8), (11, 8), (12, -1), (13, 8), (14, 8), (15, -8), (16, -1), (17, -8)]⟩,
  ⟨[(1, -1), (5, -1), (13, -1), (17, -1)], [(9, 1), (11, 1), (19, -1), (20, 1), (30, 8), (31, -1), (32, -1), (33, 1), (34, 8), (35, 1)], [(1, 8), (2, 8), (9, -8), (11, 8), (12, -1), (13, 8), (14, 8), (15, -8), (16, -1), (17, -8)]⟩,
  ⟨[(0, 1), (4, -1), (12, 1), (16, -1)], [(3, 1), (5, 1), (13, -1), (14, 1), (24, -8), (25, -1), (26, -1), (27, -1), (28, -8), (29, -1)], [(1, 8), (2, 8), (9, -8), (11, 8), (12, 1), (13, 8), (14, 8), (15, 8), (16, 1), (17, 8)]⟩,
  ⟨[(1, 1), (5, -1), (13, 1), (17, -1)], [(9, 1), (11, 1), (19, -1), (20, 1), (30, -8), (31, -1), (32, -1), (33, -1), (34, -8), (35, -1)], [(1, 8), (2, 8), (9, -8), (11, 8), (12, 1), (13, 8), (14, 8), (15, 8), (16, 1), (17, 8)]⟩,
  ⟨[(0, 1), (4, -1), (12, -1), (16, 1)], [(3, 1), (5, 1), (13, -1), (14, 1), (24, 8), (25, 1), (26, 1), (27, -1), (28, 8), (29, -1)], [(1, -8), (2, -8), (9, 8), (11, -8), (12, 1), (13, 8), (14, 8), (15, -8), (16, 1), (17, -8)]⟩,
  ⟨[(1, 1), (5, -1), (13, -1), (17, 1)], [(9, 1), (11, 1), (19, -1), (20, 1), (30, 8), (31, 1), (32, 1), (33, -1), (34, 8), (35, -1)], [(1, -8), (2, -8), (9, 8), (11, -8), (12, 1), (13, 8), (14, 8), (15, -8), (16, 1), (17, -8)]⟩
]

def L6_part1 : List (Term 18 36 18 ℤ) := [
  ⟨[(0, 1), (2, 1), (12, -1), (14, -1)], [(0, -8), (4, -8), (12, -8), (13, 1), (14, -1), (15, 1), (16, -8), (17, 1), (25, -1), (26, -1)], [(0, -1), (1, 8), (2, -8), (3, 8), (4, -1), (5, 8), (6, 1), (10, -1), (13, -8), (14, 8)]⟩,
  ⟨[(1, 1), (3, 1), (13, -1), (15, -1)], [(6, -8), (10, -8), (18, -8), (19, 1), (20, -1), (21, 1), (22, -8), (23, 1), (31, -1), (32, -1)], [(0, -1), (1, 8), (2, -8), (3, 8), (4, -1), (5, 8), (6, 1), (10, -1), (13, -8), (14, 8)]⟩,
  ⟨[(0, 1), (2, -1), (12, 1), (14, -1)], [(0, -8), (4, -8), (12, 8), (13, -1), (14, 1), (15, 1), (16, 8), (17, 1), (25, -1), (26, -1)], [(0, -1), (1, 8), (2, -8), (3, -8), (4, -1), (5, -8), (6, -1), (10, 1), (13, 8), (14, -8)]⟩,
  ⟨[(1, 1), (3, -1), (13, 1), (15, -1)], [(6, -8), (10, -8), (18, 8), (19, -1), (20, 1), (21, 1), (22, 8), (23, 1), (31, -1), (32, -1)], [(0, -1), (1, 8), (2, -8), (3, -8), (4, -1), (5, -8), (6, -1), (10, 1), (13, 8), (14, -8)]⟩,
  ⟨[(0, 1), (2, 1), (12, 1), (14, 1)], [(0, -8), (4, -8), (12, -8), (13, -1), (14, 1), (15, -1), (16, -8), (17, -1), (25, -1), (26, -1)], [(0, -1), (1, -8), (2, 8), (3, -8), (4, -1), (5, -8), (6, 1), (10, -1), (13, -8), (14, 8)]⟩,
  ⟨[(1, 1), (3, 1), (13, 1), (15, 1)], [(6, -8), (10, -8), (18, -8), (19, -1), (20, 1), (21, -1), (22, -8), (23, -1), (31, -1), (32, -1)], [(0, -1), (1, -8), (2, 8), (3, -8), (4, -1), (5, -8), (6, 1), (10, -1), (13, -8), (14, 8)]⟩,
  ⟨[(0, -1), (2, 1), (12, 1), (14, -1)], [(0, 8), (4, 8), (12, -8), (13, -1), (14, 1), (15, 1), (16, -8), (17, 1), (25, 1), (26, 1)], [(0, -1), (1, -8), (2, 8), (3, 8), (4, -1), (5, 8), (6, -1), (10, 1), (13, 8), (14, -8)]⟩,
  ⟨[(1, -1), (3, 1), (13, 1), (15, -1)], [(6, 8), (10, 8), (18, -8), (19, -1), (20, 1), (21, 1), (22, -8), (23, 1), (31, 1), (32, 1)], [(0, -1), (1, -8), (2, 8), (3, 8), (4, -1), (5, 8), (6, -1), (10, 1), (13, 8), (14, -8)]⟩,
  ⟨[(6, -1), (8, -1), (12, -1), (14, -1)], [(0, -8), (1, -1), (2, 1), (3, -1), (4, 8), (5, -1), (12, -8), (16, 8), (27, 1), (29, -1)], [(0, -1), (4, -1), (6, 1), (7, 8), (8, -8), (9, 8), (10, -1), (11, 8), (15, 8), (17, 8)]⟩,
  ⟨[(7, -1), (9, -1), (13, -1), (15, -1)], [(6, -8), (7, -1), (8, 1), (9, -1), (10, 8), (11, -1), (18, -8), (22, 8), (33, 1), (35, -1)], [(0, -1), (4, -1), (6, 1), (7, 8), (8, -8), (9, 8), (10, -1), (11, 8), (15, 8), (17, 8)]⟩,
  ⟨[(6, -1), (8, 1), (12, -1), (14, 1)], [(0, -8), (1, -1), (2, 1), (3, 1), (4, 8), (5, 1), (12, 8), (16, -8), (27, -1), (29, 1)], [(0, 1), (4, 1), (6, 1), (7, 8), (8, -8), (9, -8), (10, -1), (11, -8), (15, -8), (17, -8)]⟩,
  ⟨[(7, -1), (9, 1), (13, -1), (15, 1)], [(6, -8), (7, -1), (8, 1), (9, 1), (10, 8), (11, 1), (18, 8), (22, -8), (33, -1), (35, 1)], [(0, 1), (4, 1), (6, 1), (7, 8), (8, -8), (9, -8), (10, -1), (11, -8), (15, -8), (17, -8)]⟩,
  ⟨[(6, -1), (8, 1), (12, 1), (14, -1)], [(0, -8), (1, 1), (2, -1), (3, -1), (4, 8), (5, -1), (12, 8), (16, -8), (27, -1), (29, 1)], [(0, 1), (4, 1), (6, 1), (7, -8), (8, 8), (9, 8), (10, -1), (11, 8), (15, -8), (17, -8)]⟩,
  ⟨[(7, -1), (9, 1), (13, 1), (15, -1)], [(6, -8), (7, 1), (8, -1), (9, -1), (10, 8), (11, -1), (18, 8), (22, -8), (33, -1), (35, 1)], [(0, 1), (4, 1), (6, 1), (7, -8), (8, 8), (9, 8), (10, -1), (11, 8), (15, -8), (17, -8)]⟩,
  ⟨[(6, -1), (8, -1), (12, 1), (14, 1)], [(0, 8), (1, -1), (2, 1), (3, -1), (4, -8), (5, -1), (12, 8), (16, -8), (27, -1), (29, 1)], [(0, 1), (4, 1), (6, -1), (7, 8), (8, -8), (9, 8), (10, 1), (11, 8), (15, -8), (17, -8)]⟩,
  ⟨[(7, -1), (9, -1), (13, 1), (15, 1)], [(6, 8), (7, -1), (8, 1), (9, -1), (10, -8), (11, -1), (18, 8), (22, -8), (33, -1), (35, 1)], [(0, 1), (4, 1), (6, -1), (7, 8), (8, -8), (9, 8), (10, 1), (11, 8), (15, -8), (17, -8)]⟩,
  ⟨[(8, -1), (10, 1), (14, -1), (16, 1)], [(3, 1), (5, 1), (13, -1), (14, 1), (24, 8), (25, 1), (26, -1), (27, -1), (28, -8), (29, 1)], [(1, 8), (2, 8), (9, -8), (11, 8), (12, 1), (13, 8), (14, -8), (15, -8), (16, -1), (17, 8)]⟩,
  ⟨[(9, -1), (11, 1), (15, -1), (17, 1)], [(9, 1), (11, 1), (19, -1), (20, 1), (30, 8), (31, 1), (32, -1), (33, -1), (34, -8), (35, 1)], [(1, 8), (2, 8), (9, -8), (11, 8), (12, 1), (13, 8), (14, -8), (15, -8), (16, -1), (17, 8)]⟩,
  ⟨[(8, -1), (10, -1), (14, -1), (16, -1)], [(3, 1), (5, 1), (13, -1), (14, 1), (24, -8), (25, -1), (26, 1), (27, -1), (28, 8), (29, 1)], [(1, -8), (2, -8), (9, 8), (11, -8), (12, 1), (13, 8), (14, -8), (15, 8), (16, -1), (17, -8)]⟩,
  ⟨[(9, -1), (11, -1), (15, -1), (17, -1)], [(9, 1), (11, 1), (19, -1), (20, 1), (30, -8), (31, -1), (32, 1), (33, -1), (34, 8), (35, 1)], [(1, -8), (2, -8), (9, 8), (11, -8), (12, 1), (13, 8), (14, -8), (15, 8), (16, -1), (17, -8)]⟩,
  ⟨[(8, -1), (10, -1), (14, 1), (16, 1)], [(3, 1), (5, 1), (13, -1), (14, 1), (24, 8), (25, -1), (26, 1), (27, 1), (28, -8), (29, -1)], [(1, 8), (2, 8), (9, -8), (11, 8), (12, 1), (13, -8), (14, 8), (15, 8), (16, -1), (17, -8)]⟩,
  ⟨[(9, -1), (11, -1), (15, 1), (17, 1)], [(9, 1), (11, 1), (19, -1), (20, 1), (30, 8), (31, -1), (32, 1), (33, 1), (34, -8), (35, -1)], [(1, 8), (2, 8), (9, -8), (11, 8), (12, 1), (13, -8), (14, 8), (15, 8), (16, -1), (17, -8)]⟩,
  ⟨[(8, 1), (10, -1), (14, -1), (16, 1)], [(3, 1), (5, 1), (13, -1), (14, 1), (24, -8), (25, 1), (26, -1), (27, 1), (28, 8), (29, -1)], [(1, 8), (2, 8), (9, -8), (11, 8), (12, -1), (13, 8), (14, -8), (15, 8), (16, 1), (17, -8)]⟩,
  ⟨[(9, 1), (11, -1), (15, -1), (17, 1)], [(9, 1), (11, 1), (19, -1), (20, 1), (30, -8), (31, 1), (32, -1), (33, 1), (34, 8), (35, -1)], [(1, 8), (2, 8), (9, -8), (11, 8), (12, -1), (13, 8), (14, -8), (15, 8), (16, 1), (17, -8)]⟩,
  ⟨[(2, 1), (4, 1), (8, 1), (10, 1)], [(0, 8), (4, 8), (12, 8), (13, 1), (14, 1), (15, 1), (16, -8), (17, -1), (25, 1), (26, 1)], [(0, 1), (1, 8), (2, 8), (3, 8), (4, -1), (5, -8), (6, 1), (10, -1), (13, -8), (14, 8)]⟩,
  ⟨[(3, 1), (5, 1), (9, 1), (11, 1)], [(6, 8), (10, 8), (18, 8), (19, 1), (20, 1), (21, 1), (22, -8), (23, -1), (31, 1), (32, 1)], [(0, 1), (1, 8), (2, 8), (3, 8), (4, -1), (5, -8), (6, 1), (10, -1), (13, -8), (14, 8)]⟩,
  ⟨[(2, -1), (4, 1), (8, 1), (10, -1)], [(0, -8), (4, -8), (12, 8), (13, 1), (14, 1), (15, -1), (16, -8), (17, 1), (25, -1), (26, -1)], [(0, -1), (1, -8), (2, -8), (3, 8), (4, 1), (5, -8), (6, 1), (10, -1), (13, -8), (14, 8)]⟩,
  ⟨[(3, -1), (5, 1), (9, 1), (11, -1)], [(6, -8), (10, -8), (18, 8), (19, 1), (20, 1), (21, -1), (22, -8), (23, 1), (31, -1), (32, -1)], [(0, -1), (1, -8), (2, -8), (3, 8), (4, 1), (5, -8), (6, 1), (10, -1), (13, -8), (14, 8)]⟩,
  ⟨[(2, 1), (4, -1), (8, 1), (10, -1)], [(0, -8), (4, -8), (12, -8), (13, 1), (14, 1), (15, 1), (16, 8), (17, -1), (25, -1), (26, -1)], [(0, -1), (1, 8), (2, 8), (3, 8), (4, 1), (5, -8), (6, -1), (10, 1), (13, 8), (14, -8)]⟩,
  ⟨[(3, 1), (5, -1), (9, 1), (11, -1)], [(6, -8), (10, -8), (18, -8), (19, 1), (20, 1), (21, 1), (22, 8), (23, -1), (31, -1), (32, -1)], [(0, -1), (1, 8), (2, 8), (3, 8), (4, 1), (5, -8), (6, -1), (10, 1), (13, 8), (14, -8)]⟩,
  ⟨[(2, -1), (4, -1), (8, 1), (10, 1)], [(0, 8), (4, 8), (12, -8), (13, 1), (14, 1), (15, -1), (16, 8), (17, 1), (25, 1), (26, 1)], [(0, 1), (1, -8), (2, -8), (3, 8), (4, -1), (5, -8), (6, -1), (10, 1), (13, 8), (14, -8)]⟩,
  ⟨[(3, -1), (5, -1), (9, 1), (11, 1)], [(6, 8), (10, 8), (18, -8), (19, 1), (20, 1), (21, -1), (22, 8), (23, 1), (31, 1), (32, 1)], [(0, 1), (1, -8), (2, -8), (3, 8), (4, -1), (5, -8), (6, -1), (10, 1), (13, 8), (14, -8)]⟩,
  ⟨[(0, -1), (4, 1), (6, 1), (10, -1)], [(0, 8), (1, 1), (2, 1), (3, -1), (4, 8), (5, 1), (12, -8), (16, 8), (27, 1), (29, -1)], [(0, -1), (4, -1), (6, 1), (7, 8), (8, 8), (9, -8), (10, 1), (11, 8), (15, 8), (17, 8)]⟩,
  ⟨[(1, -1), (5, 1), (7, 1), (11, -1)], [(6, 8), (7, 1), (8, 1), (9, -1), (10, 8), (11, 1), (18, -8), (22, 8), (33, 1), (35, -1)], [(0, -1), (4, -1), (6, 1), (7, 8), (8, 8), (9, -8), (10, 1), (11, 8), (15, 8), (17, 8)]⟩,
  ⟨[(0, -1), (4, -1), (6, -1), (10, -1)], [(0, 8), (1, -1), (2, -1), (3, -1), (4, 8), (5, 1), (12, 8), (16, -8), (27, -1), (29, 1)], [(0, -1), (4, -1), (6, -1), (7, 8), (8, 8), (9, 8), (10, -1), (11, -8), (15, 8), (17, 8)]⟩,
  ⟨[(1, -1), (5, -1), (7, -1), (11, -1)], [(6, 8), (7, -1), (8, -1), (9, -1), (10, 8), (11, 1), (18, 8), (22, -8), (33, -1), (35, 1)], [(0, -1), (4, -1), (6, -1), (7, 8), (8, 8), (9, 8), (10, -1), (11, -8), (15, 8), (17, 8)]⟩,
  ⟨[(0, 1), (4, -1), (6, 1), (10, -1)], [(0, 8), (1, 1), (2, 1), (3, 1), (4, 8), (5, -1), (12, 8), (16, -8), (27, -1), (29, 1)], [(0, 1), (4, 1), (6, 1), (7, 8), (8, 8), (9, 8), (10, 1), (11, -8), (15, -8), (17, -8)]⟩,
  ⟨[(1, 1), (5, -1), (7, 1), (11, -1)], [(6, 8), (7, 1), (8, 1), (9, 1), (10, 8), (11, -1), (18, 8), (22, -8), (33, -1), (35, 1)], [(0, 1), (4, 1), (6, 1), (7, 8), (8, 8), (9, 8), (10, 1), (11, -8), (15, -8), (17, -8)]⟩,
  ⟨[(0, -1), (4, -1), (6, 1), (10, 1)], [(0, -8), (1, 1), (2, 1), (3, -1), (4, -8), (5, 1), (12, 8), (16, -8), (27, -1), (29, 1)], [(0, 1), (4, 1), (6, -1), (7, 8), (8, 8), (9, -8), (10, -1), (11, 8), (15, -8), (17, -8)]⟩,
  ⟨[(1, -1), (5, -1), (7, 1), (11, 1)], [(6, -8), (7, 1), (8, 1), (9, -1), (10, -8), (11, 1), (18, 8), (22, -8), (33, -1), (35, 1)], [(0, 1), (4, 1), (6, -1), (7, 8), (8, 8), (9, -8), (10, -1), (11, 8), (15, -8), (17, -8)]⟩
]

def L6_terms : List (Term 18 36 18 ℤ) :=
  L6_part0 ++ L6_part1

theorem L6_slice0 : checkSlice L6_terms 0 ((mmTarget 3 6 6 64 0 (fun _ => [])) 0) = true :=
  checkSlice_of_pack 131072 L6_terms 0 ((mmTarget 3 6 6 64 0 (fun _ => [])) 0) (by decide +kernel) (by decide +kernel)

theorem L6_slice1 : checkSlice L6_terms 1 ((mmTarget 3 6 6 64 0 (fun _ => [])) 1) = true :=
  checkSlice_of_pack 131072 L6_terms 1 ((mmTarget 3 6 6 64 0 (fun _ => [])) 1) (by decide +kernel) (by decide +kernel)

theorem L6_slice2 : checkSlice L6_terms 2 ((mmTarget 3 6 6 64 0 (fun _ => [])) 2) = true :=
  checkSlice_of_pack 131072 L6_terms 2 ((mmTarget 3 6 6 64 0 (fun _ => [])) 2) (by decide +kernel) (by decide +kernel)

theorem L6_slice3 : checkSlice L6_terms 3 ((mmTarget 3 6 6 64 0 (fun _ => [])) 3) = true :=
  checkSlice_of_pack 131072 L6_terms 3 ((mmTarget 3 6 6 64 0 (fun _ => [])) 3) (by decide +kernel) (by decide +kernel)

theorem L6_slice4 : checkSlice L6_terms 4 ((mmTarget 3 6 6 64 0 (fun _ => [])) 4) = true :=
  checkSlice_of_pack 131072 L6_terms 4 ((mmTarget 3 6 6 64 0 (fun _ => [])) 4) (by decide +kernel) (by decide +kernel)

theorem L6_slice5 : checkSlice L6_terms 5 ((mmTarget 3 6 6 64 0 (fun _ => [])) 5) = true :=
  checkSlice_of_pack 131072 L6_terms 5 ((mmTarget 3 6 6 64 0 (fun _ => [])) 5) (by decide +kernel) (by decide +kernel)

theorem L6_slice6 : checkSlice L6_terms 6 ((mmTarget 3 6 6 64 0 (fun _ => [])) 6) = true :=
  checkSlice_of_pack 131072 L6_terms 6 ((mmTarget 3 6 6 64 0 (fun _ => [])) 6) (by decide +kernel) (by decide +kernel)

theorem L6_slice7 : checkSlice L6_terms 7 ((mmTarget 3 6 6 64 0 (fun _ => [])) 7) = true :=
  checkSlice_of_pack 131072 L6_terms 7 ((mmTarget 3 6 6 64 0 (fun _ => [])) 7) (by decide +kernel) (by decide +kernel)

theorem L6_slice8 : checkSlice L6_terms 8 ((mmTarget 3 6 6 64 0 (fun _ => [])) 8) = true :=
  checkSlice_of_pack 131072 L6_terms 8 ((mmTarget 3 6 6 64 0 (fun _ => [])) 8) (by decide +kernel) (by decide +kernel)

theorem L6_slice9 : checkSlice L6_terms 9 ((mmTarget 3 6 6 64 0 (fun _ => [])) 9) = true :=
  checkSlice_of_pack 131072 L6_terms 9 ((mmTarget 3 6 6 64 0 (fun _ => [])) 9) (by decide +kernel) (by decide +kernel)

theorem L6_slice10 : checkSlice L6_terms 10 ((mmTarget 3 6 6 64 0 (fun _ => [])) 10) = true :=
  checkSlice_of_pack 131072 L6_terms 10 ((mmTarget 3 6 6 64 0 (fun _ => [])) 10) (by decide +kernel) (by decide +kernel)

theorem L6_slice11 : checkSlice L6_terms 11 ((mmTarget 3 6 6 64 0 (fun _ => [])) 11) = true :=
  checkSlice_of_pack 131072 L6_terms 11 ((mmTarget 3 6 6 64 0 (fun _ => [])) 11) (by decide +kernel) (by decide +kernel)

theorem L6_slice12 : checkSlice L6_terms 12 ((mmTarget 3 6 6 64 0 (fun _ => [])) 12) = true :=
  checkSlice_of_pack 131072 L6_terms 12 ((mmTarget 3 6 6 64 0 (fun _ => [])) 12) (by decide +kernel) (by decide +kernel)

theorem L6_slice13 : checkSlice L6_terms 13 ((mmTarget 3 6 6 64 0 (fun _ => [])) 13) = true :=
  checkSlice_of_pack 131072 L6_terms 13 ((mmTarget 3 6 6 64 0 (fun _ => [])) 13) (by decide +kernel) (by decide +kernel)

theorem L6_slice14 : checkSlice L6_terms 14 ((mmTarget 3 6 6 64 0 (fun _ => [])) 14) = true :=
  checkSlice_of_pack 131072 L6_terms 14 ((mmTarget 3 6 6 64 0 (fun _ => [])) 14) (by decide +kernel) (by decide +kernel)

theorem L6_slice15 : checkSlice L6_terms 15 ((mmTarget 3 6 6 64 0 (fun _ => [])) 15) = true :=
  checkSlice_of_pack 131072 L6_terms 15 ((mmTarget 3 6 6 64 0 (fun _ => [])) 15) (by decide +kernel) (by decide +kernel)

theorem L6_slice16 : checkSlice L6_terms 16 ((mmTarget 3 6 6 64 0 (fun _ => [])) 16) = true :=
  checkSlice_of_pack 131072 L6_terms 16 ((mmTarget 3 6 6 64 0 (fun _ => [])) 16) (by decide +kernel) (by decide +kernel)

theorem L6_slice17 : checkSlice L6_terms 17 ((mmTarget 3 6 6 64 0 (fun _ => [])) 17) = true :=
  checkSlice_of_pack 131072 L6_terms 17 ((mmTarget 3 6 6 64 0 (fun _ => [])) 17) (by decide +kernel) (by decide +kernel)

theorem L6_checked : check L6_terms (mmTarget 3 6 6 64 0 (fun _ => [])) = true := by
  rw [check_eq_true_iff]
  intro i
  fin_cases i
  · exact L6_slice0
  · exact L6_slice1
  · exact L6_slice2
  · exact L6_slice3
  · exact L6_slice4
  · exact L6_slice5
  · exact L6_slice6
  · exact L6_slice7
  · exact L6_slice8
  · exact L6_slice9
  · exact L6_slice10
  · exact L6_slice11
  · exact L6_slice12
  · exact L6_slice13
  · exact L6_slice14
  · exact L6_slice15
  · exact L6_slice16
  · exact L6_slice17

theorem L6_length : L6_terms.length = 80 := by
  decide +kernel

theorem L6_rank_le (S : Type) [CommRing S] (hD : IsUnit ((64 : ℤ) : S)) :
    tensorRank (Tensor.matMul 3 6 6 : Tensor _ _ _ S) ≤ 80 :=
  (rank_le_of_check (m := 3) (n := 6) (p := 6) 64 0 (fun _ => []) L6_terms L6_checked S
    (by simp) hD).trans_eq
    L6_length

/-! A decomposition of `3` times `⟨3, 5, 7⟩` into 79 products with integer coefficients. -/

def L7_part0 : List (Term 15 35 21 ℤ) := [
  ⟨[(2, 3), (4, 3)], [(13, -1), (20, 1), (30, -1), (33, 1)], [(0, 4), (1, -2), (2, -4), (3, -1), (4, -2), (5, -3), (7, -4), (8, 2), (9, 4), (10, 1), (11, 2), (12, 3), (14, -3), (15, 2), (16, 3), (17, 1), (18, 1), (19, 2)]⟩,
  ⟨[(1, 1), (2, 1), (6, 1), (7, 1)], [(7, 3), (8, 3), (11, 3)], [(0, -4), (1, 3), (2, 4), (3, 1), (4, 2), (5, 3), (7, -3), (8, 3), (9, 3), (12, 3)]⟩,
  ⟨[(2, 3), (7, 3), (13, -3)], [(7, 1), (8, 1), (9, -1), (11, 1), (12, 1), (14, -1), (15, -1), (16, 1), (18, -1), (19, -1), (23, -1), (26, 1), (30, -1), (33, 1)], [(7, 1), (8, -1), (9, -1), (11, -1), (12, -1), (14, -4), (15, 3), (16, 4), (17, 1), (18, 2), (19, 3)]⟩,
  ⟨[(2, -3), (7, -3)], [(9, -1), (12, 1), (16, 1), (19, -1), (23, -1), (26, 1), (30, -1), (33, 1)], [(7, 1), (9, 2), (10, 2), (11, -2), (12, 3), (14, -4), (15, 3), (16, 4), (17, 1), (18, 2), (19, 3)]⟩,
  ⟨[(11, -3)], [(7, 1), (9, 1), (10, 1), (11, 1), (12, -1), (14, -1), (16, -1), (17, -1), (18, -1), (19, 1)], [(7, 1), (8, -1), (9, -1), (12, -1), (14, -2), (15, 2), (16, 3), (17, 1), (19, 3)]⟩,
  ⟨[(2, -1), (7, -1), (12, -1)], [(14, -3), (15, -2), (17, -1), (18, -4), (29, -1), (31, 1), (32, 1)], [(14, -4), (15, 3), (16, 4), (17, 1), (18, 2), (19, 3)]⟩,
  ⟨[(6, -3)], [(7, -1), (9, -4), (12, 3), (14, 1), (16, 4), (19, -3), (23, -3), (26, 3), (30, -3), (33, 3)], [(7, -1), (8, 1), (9, 2), (10, 1), (12, 2)]⟩,
  ⟨[(0, 1), (5, 1)], [(1, -2), (2, -2), (3, 3), (4, 4), (6, 2)], [(0, 3), (1, -2), (2, -3), (3, -1), (4, -1), (5, -2), (6, -1), (7, -3), (8, 5), (9, 3), (10, 4), (11, 1), (12, 1), (13, 1), (14, 2), (15, -2), (16, -2), (17, -2), (19, -2), (20, -2)]⟩,
  ⟨[(0, 1), (5, 1)], [(1, -1), (2, 2), (4, 2), (5, -3), (6, 1)], [(0, 3), (1, -2), (2, -3), (3, -1), (4, -1), (5, -2), (6, -1), (7, -3), (8, 2), (9, 3), (10, 1), (11, 1), (12, 1), (13, 1), (14, -1), (15, 1), (16, 1), (17, 1), (19, 1), (20, 1)]⟩,
  ⟨[(11, 1), (12, 1)], [(15, 1), (17, -1), (18, -1), (29, -1), (31, 1), (32, 1)], [(0, 3), (1, -3), (2, -3), (5, -3), (7, -3), (8, 3), (9, 3), (12, 3), (14, -7), (15, 6), (16, 7), (17, 1), (18, 2), (19, 6)]⟩,
  ⟨[(2, -3), (4, -3), (6, -3), (7, -3), (8, 3), (9, -3)], [(7, 1), (8, 1), (9, 1), (12, -1), (13, -1), (14, -1), (15, -1), (16, -1), (19, 1), (20, 1), (30, -1), (33, 1)], [(0, 1), (2, -1), (4, -1), (5, -1), (7, -4), (8, 2), (9, 4), (10, 1), (11, 2), (12, 3)]⟩,
  ⟨[(10, -3)], [(0, -1), (1, -1), (2, -1), (3, 1), (4, -1), (5, 1), (6, -1), (27, 1), (34, 1)], [(20, 1)]⟩,
  ⟨[(6, 1), (7, 1)], [(14, 1), (16, 4), (19, -3), (30, -3), (33, 3)], [(0, 4), (1, -3), (2, -4), (3, -1), (4, -2), (5, -3), (7, -4), (8, 3), (9, 4), (10, 1), (11, 2), (12, 3)]⟩,
  ⟨[(13, -3)], [(7, 1), (8, 1), (9, -1), (11, 1), (12, 1), (14, -1), (15, -1), (16, 1), (18, -1), (19, -1), (21, 1), (22, 1), (23, -1), (25, 1), (26, 1), (28, 1), (29, 1), (30, -1), (32, 1), (33, 1)], [(7, -1), (8, 1), (9, 1), (11, 1), (12, 1), (14, -1), (16, 1), (19, 1)]⟩,
  ⟨[(2, 1), (6, 1), (7, 1)], [(9, -3), (12, 3), (14, 1), (16, 4), (19, -3), (23, -3), (26, 3), (30, -3), (33, 3)], [(0, -4), (1, 3), (2, 4), (3, 1), (4, 2), (5, 3), (7, 1), (9, 2), (10, 2), (11, -2), (12, 3)]⟩,
  ⟨[(1, -3)], [(9, -1), (10, 1), (12, 1), (23, -1), (24, 1), (26, 1)], [(0, 2), (1, -2), (2, -3), (3, -1), (5, -3), (7, -1), (8, 1), (9, 1), (12, 1)]⟩,
  ⟨[(8, -3)], [(7, 1), (8, 1), (9, 1), (12, -1), (13, 1), (14, -1), (15, -1), (16, -1), (19, 1), (20, -1), (22, 1), (26, -1), (27, 1), (29, 1), (33, -1), (34, 1)], [(7, -2), (8, 1), (9, 2), (11, 1), (12, 2)]⟩,
  ⟨[(2, 1), (7, 1), (11, -1)], [(7, -3), (8, -3), (11, -3), (15, 1), (17, -1), (18, -1), (29, -1), (31, 1), (32, 1)], [(7, -3), (8, 3), (9, 3), (12, 3), (14, -4), (15, 3), (16, 4), (17, 1), (18, 2), (19, 3)]⟩,
  ⟨[(2, -1)], [(14, 1), (16, 1)], [(0, -1), (2, -2), (3, -2), (4, 2), (5, -3), (7, 1), (9, 2), (10, 2), (11, -2), (12, 3), (14, -3), (15, 3), (16, 6), (17, 3), (19, 6)]⟩,
  ⟨[(1, 3), (2, 3), (4, 3), (6, 3), (7, 3), (8, -3), (9, 3)], [(7, -1), (8, -1), (9, -1), (12, 1), (22, -1), (24, 1), (25, 1)], [(0, -1), (2, 1), (4, 1), (5, 1), (7, -1), (8, 1), (9, 1), (12, 1)]⟩,
  ⟨[(3, -3), (4, 3), (8, -3), (9, 3)], [(7, -1), (9, -2), (10, 1), (12, 1), (13, 1), (21, -1), (23, -2), (24, 1), (26, 1), (27, 1)], [(2, 1), (5, 1), (7, -1), (8, 1), (9, 1), (11, 1), (12, 1)]⟩,
  ⟨[(4, 1), (5, 1), (8, 1), (10, 1), (14, 1)], [(0, 3), (2, 3)], [(9, 1), (12, 1), (13, 1)]⟩,
  ⟨[(0, -1), (3, -1), (4, 1), (10, -1), (13, -1), (14, 1)], [(0, 3), (1, 3), (4, 3)], [(14, 1), (15, -1), (16, -1), (18, -1), (19, -1), (20, 1)]⟩,
  ⟨[(0, 2), (2, 1), (4, 1), (5, 1), (10, 1), (12, 1), (14, 1)], [(2, -3), (5, 3)], [(0, 3), (1, -2), (2, -3), (3, -1), (4, -1), (5, -2), (6, -1), (7, -3), (8, 2), (9, 3), (10, 1), (11, 1), (12, 2), (13, 1)]⟩,
  ⟨[(3, 3), (4, -3), (13, 3), (14, -3)], [(0, 1), (1, 1), (4, 1), (7, -1), (8, -1), (9, 1), (11, -1), (12, -1), (22, -1), (23, 2), (24, 1), (26, -2)], [(0, 1), (1, -1), (2, -1), (4, -1), (5, -1), (7, -1), (8, 1), (9, 1), (11, 1), (12, 1)]⟩,
  ⟨[(4, -3), (10, -3), (14, -3)], [(0, 1), (2, 1), (3, 1), (4, 1), (5, -1), (13, 1), (20, -1), (27, 1), (34, 1)], [(0, 2), (1, -1), (2, -2), (4, -1), (5, -2), (6, -1), (7, -2), (8, 1), (9, 2), (11, 1), (12, 2), (13, 1), (14, -2), (15, 1), (16, 2), (18, 1), (19, 2)]⟩,
  ⟨[(0, 1), (6, 1), (7, 1), (8, -1), (9, 1)], [(1, 3), (3, -3), (4, -3), (13, 3)], [(0, 1), (2, -1), (4, -1), (5, -1), (13, 1)]⟩,
  ⟨[(1, -3), (6, -3), (11, -3)], [(7, 3), (8, 2), (10, 1), (11, 4), (22, -1), (24, 1), (25, 1)], [(7, -1), (8, 1), (9, 1), (12, 1)]⟩,
  ⟨[(11, 3), (13, -3)], [(23, -1), (24, 1), (26, 1), (30, -1), (31, 1), (33, 1)], [(7, -1), (8, 1), (9, 1), (10, 1), (12, 1), (14, -2), (15, 1), (16, 2), (18, 1), (19, 1)]⟩,
  ⟨[(2, -3), (12, -3)], [(7, 1), (10, 2), (11, 1), (14, -1), (17, -2), (18, -1), (23, -1), (24, 1), (26, 1), (30, -1), (31, 1), (33, 1)], [(14, -1), (15, 1), (16, 2), (17, 1), (19, 2)]⟩,
  ⟨[(2, -1), (4, -1), (5, -1), (6, 1), (8, -1), (10, -1), (12, -1), (14, -1)], [(1, -3), (3, 3), (4, 3)], [(7, 1), (9, -1), (11, -1), (12, -1), (13, 1)]⟩,
  ⟨[(2, 3), (4, 3), (13, -3), (14, 3)], [(14, -1), (15, -1), (16, 1), (18, -1), (19, -1), (30, -1), (33, 1)], [(0, 1), (1, -1), (2, -1), (4, -1), (5, -1), (7, -1), (8, 1), (9, 1), (11, 1), (12, 1), (14, 3), (15, -2), (16, -3), (17, -1), (18, -1), (19, -2)]⟩,
  ⟨[(2, -1), (4, -1), (10, -1), (12, -1), (14, -1)], [(2, -3), (5, 3), (13, -3), (20, 3)], [(0, 3), (1, -2), (2, -3), (3, -1), (4, -1), (5, -2), (6, -1), (7, -3), (8, 2), (9, 3), (10, 1), (11, 1), (12, 2), (13, 1), (14, -3), (15, 2), (16, 3), (17, 1), (18, 1), (19, 2)]⟩,
  ⟨[(4, 3), (9, 3), (13, 3)], [(7, 1), (9, 2), (10, -1), (12, -1), (13, -1), (21, 1), (23, 2), (24, -1), (26, -1), (27, -1), (28, 1), (29, 1), (32, 1)], [(7, -1), (8, 1), (9, 1), (11, 1), (12, 1), (16, 1), (19, 1)]⟩,
  ⟨[(4, 3), (9, 3), (10, 3), (14, 3)], [(0, -1), (2, -1), (13, 1), (20, -1), (27, 1), (34, 1)], [(9, 1), (12, 1), (13, 1), (16, -1), (19, -1)]⟩,
  ⟨[(1, -1), (2, -1), (3, 1), (4, -1), (6, -1), (7, -1), (8, 1), (9, -1)], [(13, -3), (22, -3), (24, 3), (25, 3)], [(0, -1), (2, 1), (4, 1), (5, 1), (7, -1), (8, 1), (9, 1), (10, 1), (12, 1)]⟩,
  ⟨[(2, -3), (4, -3), (11, -3), (12, -3), (13, 3), (14, -3)], [(7, 1), (8, 1), (9, -1), (11, 1), (12, 1), (23, -1), (24, 1), (26, 1), (30, -1), (31, 1), (33, 1)], [(0, 1), (1, -1), (2, -1), (3, -1), (5, -1), (7, -1), (8, 1), (9, 1), (10, 1), (12, 1), (14, -3), (15, 2), (16, 3), (17, 1), (18, 1), (19, 2)]⟩,
  ⟨[(0, 2), (1, -1), (2, -1), (3, 1), (4, -1), (5, 1), (10, 1), (11, -1), (12, -1), (13, 1), (14, -1)], [(2, -3), (3, 3), (5, 3)], [(14, -1), (15, 1), (16, 1), (17, 1), (19, 1), (20, 1)]⟩,
  ⟨[(4, 3), (9, 3), (11, -3), (13, 3)], [(7, -1), (9, -2), (10, 1), (12, 1), (14, 1), (16, 2), (17, -1), (19, -1), (23, -1), (24, 1), (26, 1), (30, -1), (31, 1), (33, 1)], [(7, -1), (8, 1), (9, 1), (10, 1), (12, 1), (16, 1), (19, 1)]⟩,
  ⟨[(0, -3), (5, -3)], [(0, 1), (4, 1)], [(7, -1), (9, 1), (12, 1), (13, 1)]⟩
]

def L7_part1 : List (Term 15 35 21 ℤ) := [
  ⟨[(4, 3), (9, 3)], [(13, 1), (20, -1), (21, -1), (23, -1), (27, 1), (28, -1), (30, -1), (34, 1)], [(7, -2), (8, 1), (9, 1), (11, 1), (12, 1), (16, 1), (19, 1)]⟩,
  ⟨[(0, 3), (3, 3), (4, -3), (13, 3), (14, -3)], [(0, 1), (1, 1), (4, 1), (13, 1), (27, 1)], [(0, -1), (1, 1), (2, 1), (4, 1), (5, 1), (7, 1), (8, -1), (9, -1), (11, -1), (12, -1), (14, 1), (15, -1), (16, -1), (18, -1), (19, -1), (20, 1)]⟩,
  ⟨[(10, 3), (14, 3)], [(13, 1), (20, -1), (27, 1), (34, 1)], [(0, 2), (1, -1), (2, -2), (4, -1), (5, -2), (6, -1), (7, -2), (8, 1), (9, 1), (11, 1), (12, 1), (14, -2), (15, 1), (16, 3), (18, 1), (19, 3), (20, 1)]⟩,
  ⟨[(0, -1), (3, -1), (4, 1)], [(13, 3), (27, 3)], [(0, -1), (1, 1), (4, 1), (6, -1), (7, 1), (8, -1), (9, -1), (11, -1), (12, -1), (14, 1), (15, -1), (16, -1), (18, -1), (19, -1), (20, 1)]⟩,
  ⟨[(2, 3), (4, 3), (7, 3), (9, 3), (11, -3), (13, 3)], [(13, -1), (14, -1), (16, -2), (17, 1), (19, 1), (22, -1), (24, 1), (25, 1)], [(7, -1), (8, 1), (9, 1), (10, 1), (12, 1), (14, -1), (16, 1), (18, 1), (19, 1)]⟩,
  ⟨[(1, -3), (3, 3)], [(7, 1), (8, 1), (9, -1), (11, 1), (12, 1)], [(0, -2), (1, 1), (2, 2), (4, 1), (5, 1), (7, -1), (8, 1), (9, 1), (10, 1), (12, 1)]⟩,
  ⟨[(0, -1), (1, 1), (2, 1), (3, -1), (4, 1), (11, 1), (12, 1), (13, -1), (14, 1)], [(2, -3), (3, 3), (5, 3), (13, 3)], [(0, 1), (1, -1), (2, -1), (3, -1), (5, -1), (7, -1), (8, 1), (9, 1), (10, 1), (12, 1), (14, -1), (15, 1), (16, 1), (17, 1), (19, 1), (20, 1)]⟩,
  ⟨[(2, -3), (4, -3), (7, -3), (9, -3)], [(7, 1), (8, 1), (9, 1), (12, -1), (13, -1), (14, -1), (15, -1), (16, -1), (19, 1), (20, 1)], [(7, 4), (8, -2), (9, -4), (10, -1), (11, -2), (12, -3), (14, -1), (16, 1), (18, 1), (19, 1)]⟩,
  ⟨[(1, 1), (3, -1), (6, 1), (8, -1), (11, 1), (13, -1)], [(7, -1), (9, -2), (10, 1), (12, 1), (13, -1), (22, -1), (24, 1), (25, 1)], [(7, -3), (8, 3), (9, 3), (10, 3), (12, 3)]⟩,
  ⟨[(3, 3), (8, 3), (13, 3)], [(7, -1), (9, -2), (10, 1), (12, 1), (13, 1), (22, 1), (23, -2), (24, 1), (25, 1), (26, 1), (27, 1)], [(7, -1), (8, 1), (9, 1), (11, 1), (12, 1)]⟩,
  ⟨[(0, 1), (1, -1), (2, -1), (3, 1), (4, -1)], [(13, 3)], [(1, -1), (3, -1), (4, 1), (6, -1), (7, -1), (8, 1), (9, 1), (10, 1), (12, 1), (14, -1), (15, 1), (16, 1), (17, 1), (19, 1), (20, 1)]⟩,
  ⟨[(8, 3), (9, -3)], [(0, -1), (2, -1), (13, 1), (14, -1), (15, -1), (16, -1), (19, 1), (20, -1), (27, 1), (29, 1), (33, -1), (34, 1)], [(2, -1), (5, -1), (9, 1), (12, 1)]⟩,
  ⟨[(2, 3), (4, 3), (12, 3), (14, 3)], [(2, -1), (5, 1), (7, 1), (8, 1), (9, -1), (11, 1), (12, 1), (14, -1), (15, -1), (16, 1), (18, -1), (19, -1), (23, -1), (24, 1), (26, 1), (30, -1), (31, 1), (33, 1)], [(14, -3), (15, 2), (16, 3), (17, 1), (18, 1), (19, 2)]⟩,
  ⟨[(0, -3), (4, -3), (10, -3), (14, -3)], [(0, -1), (2, -1), (3, -1), (4, -1), (5, 1)], [(0, 2), (1, -1), (2, -2), (4, -1), (5, -2), (6, -1), (7, -2), (8, 1), (9, 2), (11, 1), (12, 2), (13, 1)]⟩,
  ⟨[(1, 3), (2, 3), (3, -3), (4, 3), (11, 3), (12, 3), (13, -3), (14, 3)], [(2, 1), (3, -1), (5, -1), (7, 1), (8, 1), (9, -1), (11, 1), (12, 1), (23, -1), (24, 1), (26, 1)], [(0, 1), (1, -1), (2, -1), (3, -1), (5, -1), (7, -1), (8, 1), (9, 1), (10, 1), (12, 1)]⟩,
  ⟨[(4, -3), (13, 3), (14, -3)], [(7, 1), (8, 1), (9, -1), (11, 1), (12, 1), (14, -1), (15, -1), (16, 1), (18, -1), (19, -1), (22, 1), (23, -2), (24, -1), (26, 2), (28, 1), (29, 1), (30, -1), (32, 1), (33, 1)], [(0, 1), (1, -1), (2, -1), (4, -1), (5, -1), (7, -1), (8, 1), (9, 1), (11, 1), (12, 1), (14, -2), (15, 1), (16, 2), (18, 1), (19, 2)]⟩,
  ⟨[(1, -3), (3, 3), (4, -3), (8, 3), (9, -3)], [(7, -1), (9, -2), (10, 1), (12, 1), (23, -1), (24, 1), (26, 1)], [(2, 1), (5, 1), (7, -1), (8, 1), (9, 1), (10, 1), (12, 1)]⟩,
  ⟨[(13, -3), (14, 3)], [(13, -1), (27, -1), (28, 1), (29, 1), (32, 1)], [(0, 1), (1, -1), (2, -1), (4, -1), (5, -1), (7, -1), (8, 1), (9, 1), (11, 1), (12, 1), (14, -1), (15, 1), (16, 2), (18, 1), (19, 2)]⟩,
  ⟨[(3, 3)], [(21, -1), (23, -1), (24, -1), (25, -1), (26, 1)], [(0, -1), (2, 1), (5, 1), (7, -1), (8, 1), (9, 1), (11, 1), (12, 1)]⟩,
  ⟨[(2, 3), (3, 3), (6, 3), (7, 3)], [(7, 1), (8, 1), (9, -1), (11, 1), (12, 1), (23, -1), (26, 1)], [(0, 4), (1, -3), (2, -4), (3, -1), (4, -2), (5, -3), (7, -1), (8, 1), (9, 1), (11, 1), (12, 1)]⟩,
  ⟨[(2, 1), (4, 1), (7, 1), (9, 1), (12, 1), (14, 1)], [(1, 1), (3, -1), (4, -1), (13, 1), (14, 1), (16, 2), (17, -1), (19, -1), (29, -1), (31, 1), (32, 1)], [(14, -3), (16, 3), (18, 3), (19, 3)]⟩,
  ⟨[(0, -3), (8, 3), (9, -3)], [(0, -1), (2, -1), (13, 1), (27, 1)], [(2, 1), (5, 1), (13, 1)]⟩,
  ⟨[(0, 3), (5, 3)], [(1, -1), (2, -1), (3, 1), (4, 2), (6, 1)], [(0, -3), (1, 2), (2, 3), (3, 1), (4, 1), (5, 2), (6, 1), (7, 4), (8, -5), (9, -4), (10, -3), (11, -2), (12, -2), (14, -1), (15, 1), (16, 1), (17, 1), (19, 1), (20, 1)]⟩,
  ⟨[(10, 1), (12, 1), (14, 1)], [(13, -3), (20, 3)], [(0, 3), (1, -2), (2, -3), (3, -1), (4, -1), (5, -2), (6, -1), (7, -4), (8, 2), (9, 4), (10, 1), (11, 2), (12, 3), (14, -2), (15, 2), (16, 2), (17, 1), (19, 1), (20, 1)]⟩,
  ⟨[(0, 3), (5, 3)], [(2, -1), (4, 2), (6, 1)], [(7, -1), (8, 1), (9, 1), (11, 1), (12, 1)]⟩,
  ⟨[(2, -3), (11, -3), (12, -3)], [(7, 1), (10, 2), (11, 1), (14, -1), (16, -1), (17, -1), (18, -1), (19, 1), (23, -1), (24, 1), (26, 1)], [(0, 1), (1, -1), (2, -1), (5, -1), (7, -1), (8, 1), (9, 1), (12, 1), (14, 1), (15, -1), (16, -2), (17, -1), (19, -2)]⟩,
  ⟨[(4, 3), (11, -3), (12, -3)], [(14, 1), (15, 1), (16, 1), (19, -1), (29, -1), (31, 1), (32, 1)], [(0, 1), (1, -1), (2, -1), (5, -1), (7, -1), (8, 1), (9, 1), (12, 1), (14, -2), (15, 1), (16, 2), (18, 1), (19, 2)]⟩,
  ⟨[(6, 3), (7, 3), (8, -3), (9, 3)], [(1, -1), (3, 1), (4, 1), (13, -1), (14, -1), (15, -1), (16, -1), (19, 1), (20, 1), (30, -1), (33, 1)], [(0, 1), (2, -1), (4, -1), (5, -1), (7, -1), (9, 1), (11, 1), (12, 1)]⟩,
  ⟨[(1, 3), (2, 3), (11, 3), (12, 3)], [(7, 1), (10, 2), (11, 1), (23, -1), (24, 1), (26, 1)], [(0, 1), (1, -1), (2, -1), (5, -1), (7, -1), (8, 1), (9, 1), (12, 1)]⟩,
  ⟨[(4, -3), (8, 3), (9, -3)], [(13, 1), (14, -1), (15, -1), (16, -1), (19, 1), (20, -1), (21, -1), (23, -1), (27, 1), (29, 1), (33, -1), (34, 1)], [(2, 1), (5, 1), (7, -2), (8, 1), (9, 1), (11, 1), (12, 1)]⟩,
  ⟨[(4, -3), (14, -3)], [(0, -1), (2, -1), (3, -1), (4, -1), (5, 1), (7, -1), (8, -1), (9, 1), (11, -1), (12, -1), (14, 1), (15, 1), (16, -1), (18, 1), (19, 1), (22, -1), (23, 2), (24, 1), (26, -2), (29, -1), (30, 2), (31, 1), (33, -2)], [(14, -2), (15, 1), (16, 2), (18, 1), (19, 2)]⟩,
  ⟨[(11, 3), (12, 3), (13, -3), (14, 3)], [(13, -1), (14, -1), (16, -2), (17, 1), (19, 1)], [(0, 1), (1, -1), (2, -1), (3, -1), (5, -1), (7, -1), (8, 1), (9, 1), (10, 1), (12, 1), (14, -2), (15, 1), (16, 2), (17, 1), (18, 1), (19, 2)]⟩,
  ⟨[(0, 3)], [(0, -1), (3, -1), (4, -1), (6, -1), (27, 1)], [(6, -1), (13, 1)]⟩,
  ⟨[(2, 3), (11, 3), (12, 3), (13, -3), (14, 3)], [(14, 1), (16, 2), (17, -1), (19, -1), (30, -1), (31, 1), (33, 1)], [(0, 1), (1, -1), (2, -1), (3, -1), (5, -1), (7, -1), (8, 1), (9, 1), (10, 1), (12, 1), (14, -1), (15, 1), (16, 2), (17, 1), (19, 2)]⟩,
  ⟨[(4, -1), (9, -1), (14, -1)], [(0, 1), (2, 1), (13, -1), (14, 1), (16, 2), (17, -1), (19, -1), (27, -1), (29, 1), (30, -2), (31, 1), (32, 1), (33, 1)], [(16, 3), (19, 3)]⟩,
  ⟨[(2, -3), (4, -3), (7, -3), (9, -3), (11, 3)], [(7, -1), (8, -1), (9, -1), (12, 1), (14, 1), (15, 1), (16, 1), (19, -1), (22, -1), (24, 1), (25, 1), (29, -1), (31, 1), (32, 1)], [(7, -1), (8, 1), (9, 1), (12, 1), (14, -1), (16, 1), (18, 1), (19, 1)]⟩,
  ⟨[(6, 3), (8, -3)], [(7, 1), (8, 1), (9, 1), (12, -1), (13, -1), (14, -1), (15, -1), (16, -1), (19, 1), (20, 1), (23, -1), (26, 1), (30, -1), (33, 1)], [(7, -3), (8, 2), (9, 3), (10, 1), (11, 1), (12, 2)]⟩,
  ⟨[(4, 3)], [(13, 1), (14, -1), (15, -1), (16, -1), (19, 1), (20, -1), (27, 1), (28, 1), (29, 1), (30, 1), (33, -1), (34, 1)], [(0, 2), (1, -1), (2, -1), (4, -1), (5, -1), (7, -2), (8, 1), (9, 1), (11, 1), (12, 1), (14, -2), (15, 1), (16, 2), (18, 1), (19, 2)]⟩,
  ⟨[(2, 1), (4, 1), (7, 1), (9, 1), (10, 1), (12, 1), (14, 1)], [(1, -3), (3, 3), (4, 3), (13, -3), (20, 3)], [(7, 1), (9, -1), (11, -1), (12, -1), (13, 1), (14, -1), (16, 1), (18, 1), (19, 1)]⟩
]

def L7_terms : List (Term 15 35 21 ℤ) :=
  L7_part0 ++ L7_part1

theorem L7_slice0 : checkSlice L7_terms 0 ((mmTarget 3 5 7 3 0 (fun _ => [])) 0) = true :=
  checkSlice_of_pack 32768 L7_terms 0 ((mmTarget 3 5 7 3 0 (fun _ => [])) 0) (by decide +kernel) (by decide +kernel)

theorem L7_slice1 : checkSlice L7_terms 1 ((mmTarget 3 5 7 3 0 (fun _ => [])) 1) = true :=
  checkSlice_of_pack 32768 L7_terms 1 ((mmTarget 3 5 7 3 0 (fun _ => [])) 1) (by decide +kernel) (by decide +kernel)

theorem L7_slice2 : checkSlice L7_terms 2 ((mmTarget 3 5 7 3 0 (fun _ => [])) 2) = true :=
  checkSlice_of_pack 32768 L7_terms 2 ((mmTarget 3 5 7 3 0 (fun _ => [])) 2) (by decide +kernel) (by decide +kernel)

theorem L7_slice3 : checkSlice L7_terms 3 ((mmTarget 3 5 7 3 0 (fun _ => [])) 3) = true :=
  checkSlice_of_pack 32768 L7_terms 3 ((mmTarget 3 5 7 3 0 (fun _ => [])) 3) (by decide +kernel) (by decide +kernel)

theorem L7_slice4 : checkSlice L7_terms 4 ((mmTarget 3 5 7 3 0 (fun _ => [])) 4) = true :=
  checkSlice_of_pack 32768 L7_terms 4 ((mmTarget 3 5 7 3 0 (fun _ => [])) 4) (by decide +kernel) (by decide +kernel)

theorem L7_slice5 : checkSlice L7_terms 5 ((mmTarget 3 5 7 3 0 (fun _ => [])) 5) = true :=
  checkSlice_of_pack 32768 L7_terms 5 ((mmTarget 3 5 7 3 0 (fun _ => [])) 5) (by decide +kernel) (by decide +kernel)

theorem L7_slice6 : checkSlice L7_terms 6 ((mmTarget 3 5 7 3 0 (fun _ => [])) 6) = true :=
  checkSlice_of_pack 32768 L7_terms 6 ((mmTarget 3 5 7 3 0 (fun _ => [])) 6) (by decide +kernel) (by decide +kernel)

theorem L7_slice7 : checkSlice L7_terms 7 ((mmTarget 3 5 7 3 0 (fun _ => [])) 7) = true :=
  checkSlice_of_pack 32768 L7_terms 7 ((mmTarget 3 5 7 3 0 (fun _ => [])) 7) (by decide +kernel) (by decide +kernel)

theorem L7_slice8 : checkSlice L7_terms 8 ((mmTarget 3 5 7 3 0 (fun _ => [])) 8) = true :=
  checkSlice_of_pack 32768 L7_terms 8 ((mmTarget 3 5 7 3 0 (fun _ => [])) 8) (by decide +kernel) (by decide +kernel)

theorem L7_slice9 : checkSlice L7_terms 9 ((mmTarget 3 5 7 3 0 (fun _ => [])) 9) = true :=
  checkSlice_of_pack 32768 L7_terms 9 ((mmTarget 3 5 7 3 0 (fun _ => [])) 9) (by decide +kernel) (by decide +kernel)

theorem L7_slice10 : checkSlice L7_terms 10 ((mmTarget 3 5 7 3 0 (fun _ => [])) 10) = true :=
  checkSlice_of_pack 32768 L7_terms 10 ((mmTarget 3 5 7 3 0 (fun _ => [])) 10) (by decide +kernel) (by decide +kernel)

theorem L7_slice11 : checkSlice L7_terms 11 ((mmTarget 3 5 7 3 0 (fun _ => [])) 11) = true :=
  checkSlice_of_pack 32768 L7_terms 11 ((mmTarget 3 5 7 3 0 (fun _ => [])) 11) (by decide +kernel) (by decide +kernel)

theorem L7_slice12 : checkSlice L7_terms 12 ((mmTarget 3 5 7 3 0 (fun _ => [])) 12) = true :=
  checkSlice_of_pack 32768 L7_terms 12 ((mmTarget 3 5 7 3 0 (fun _ => [])) 12) (by decide +kernel) (by decide +kernel)

theorem L7_slice13 : checkSlice L7_terms 13 ((mmTarget 3 5 7 3 0 (fun _ => [])) 13) = true :=
  checkSlice_of_pack 32768 L7_terms 13 ((mmTarget 3 5 7 3 0 (fun _ => [])) 13) (by decide +kernel) (by decide +kernel)

theorem L7_slice14 : checkSlice L7_terms 14 ((mmTarget 3 5 7 3 0 (fun _ => [])) 14) = true :=
  checkSlice_of_pack 32768 L7_terms 14 ((mmTarget 3 5 7 3 0 (fun _ => [])) 14) (by decide +kernel) (by decide +kernel)

theorem L7_checked : check L7_terms (mmTarget 3 5 7 3 0 (fun _ => [])) = true := by
  rw [check_eq_true_iff]
  intro i
  fin_cases i
  · exact L7_slice0
  · exact L7_slice1
  · exact L7_slice2
  · exact L7_slice3
  · exact L7_slice4
  · exact L7_slice5
  · exact L7_slice6
  · exact L7_slice7
  · exact L7_slice8
  · exact L7_slice9
  · exact L7_slice10
  · exact L7_slice11
  · exact L7_slice12
  · exact L7_slice13
  · exact L7_slice14

theorem L7_length : L7_terms.length = 79 := by
  decide +kernel

theorem L7_rank_le (S : Type) [CommRing S] (hD : IsUnit ((3 : ℤ) : S)) :
    tensorRank (Tensor.matMul 3 5 7 : Tensor _ _ _ S) ≤ 79 :=
  (rank_le_of_check (m := 3) (n := 5) (p := 7) 3 0 (fun _ => []) L7_terms L7_checked S
    (by simp) hD).trans_eq
    L7_length

theorem bound (S : Type) [CommRing S] (hD2 : IsUnit ((2 : ℤ) : S)) (hD3 : IsUnit ((3 : ℤ) : S)) (hD4 : IsUnit ((4 : ℤ) : S)) (hD64 : IsUnit ((64 : ℤ) : S)) :
    tensorRank (Tensor.matMul 3 19 19 : Tensor _ _ _ S) ≤ 807 := by
  have h1 : tensorRank (Tensor.matMul 3 4 6 : Tensor _ _ _ S) ≤ 54 :=
    L1_rank_le S hD2
  have h2 : tensorRank (Tensor.matMul 3 4 6 : Tensor _ _ _ S) ≤ 54 :=
    L1_rank_le S hD2
  have h3 : tensorRank (Tensor.matMul 3 4 7 : Tensor _ _ _ S) ≤ 63 :=
    L2_rank_le S hD4
  have h4 : tensorRank (Tensor.matMul 3 4 13 : Tensor _ _ _ S) ≤ 117 :=
    (rank_add_p 3 4 6 7).trans (Nat.add_le_add h2 h3)
  have h5 : tensorRank (Tensor.matMul 3 4 19 : Tensor _ _ _ S) ≤ 171 :=
    (rank_add_p 3 4 6 13).trans (Nat.add_le_add h1 h4)
  have h6 : tensorRank (Tensor.matMul 3 6 3 : Tensor _ _ _ S) ≤ 40 :=
    L3_rank_le S hD64
  have h7 : tensorRank (Tensor.matMul 3 6 3 : Tensor _ _ _ S) ≤ 40 :=
    L3_rank_le S hD64
  have h8 : tensorRank (Tensor.matMul 3 6 3 : Tensor _ _ _ S) ≤ 40 :=
    L3_rank_le S hD64
  have h9 : tensorRank (Tensor.matMul 3 6 3 : Tensor _ _ _ S) ≤ 40 :=
    L3_rank_le S hD64
  have h10 : tensorRank (Tensor.matMul 3 6 3 : Tensor _ _ _ S) ≤ 40 :=
    L3_rank_le S hD64
  have h11 : tensorRank (Tensor.matMul 3 6 4 : Tensor _ _ _ S) ≤ 54 :=
    L4_rank_le S hD2
  have h12 : tensorRank (Tensor.matMul 3 6 7 : Tensor _ _ _ S) ≤ 94 :=
    (rank_add_p 3 6 3 4).trans (Nat.add_le_add h10 h11)
  have h13 : tensorRank (Tensor.matMul 3 6 10 : Tensor _ _ _ S) ≤ 134 :=
    (rank_add_p 3 6 3 7).trans (Nat.add_le_add h9 h12)
  have h14 : tensorRank (Tensor.matMul 3 6 13 : Tensor _ _ _ S) ≤ 174 :=
    (rank_add_p 3 6 3 10).trans (Nat.add_le_add h8 h13)
  have h15 : tensorRank (Tensor.matMul 3 6 16 : Tensor _ _ _ S) ≤ 214 :=
    (rank_add_p 3 6 3 13).trans (Nat.add_le_add h7 h14)
  have h16 : tensorRank (Tensor.matMul 3 6 19 : Tensor _ _ _ S) ≤ 254 :=
    (rank_add_p 3 6 3 16).trans (Nat.add_le_add h6 h15)
  have h17 : tensorRank (Tensor.matMul 3 3 6 : Tensor _ _ _ S) ≤ 40 :=
    L5_rank_le S hD64
  have h18 : tensorRank (Tensor.matMul 3 6 6 : Tensor _ _ _ S) ≤ 80 :=
    L6_rank_le S hD64
  have h19 : tensorRank (Tensor.matMul 3 9 6 : Tensor _ _ _ S) ≤ 120 :=
    (rank_add_n 3 3 6 6).trans (Nat.add_le_add h17 h18)
  have h20 : tensorRank (Tensor.matMul 3 3 6 : Tensor _ _ _ S) ≤ 40 :=
    L5_rank_le S hD64
  have h21 : tensorRank (Tensor.matMul 3 6 6 : Tensor _ _ _ S) ≤ 80 :=
    L6_rank_le S hD64
  have h22 : tensorRank (Tensor.matMul 3 9 6 : Tensor _ _ _ S) ≤ 120 :=
    (rank_add_n 3 3 6 6).trans (Nat.add_le_add h20 h21)
  have h23 : tensorRank (Tensor.matMul 3 4 7 : Tensor _ _ _ S) ≤ 63 :=
    L2_rank_le S hD4
  have h24 : tensorRank (Tensor.matMul 3 5 7 : Tensor _ _ _ S) ≤ 79 :=
    L7_rank_le S hD3
  have h25 : tensorRank (Tensor.matMul 3 9 7 : Tensor _ _ _ S) ≤ 142 :=
    (rank_add_n 3 4 5 7).trans (Nat.add_le_add h23 h24)
  have h26 : tensorRank (Tensor.matMul 3 9 13 : Tensor _ _ _ S) ≤ 262 :=
    (rank_add_p 3 9 6 7).trans (Nat.add_le_add h22 h25)
  have h27 : tensorRank (Tensor.matMul 3 9 19 : Tensor _ _ _ S) ≤ 382 :=
    (rank_add_p 3 9 6 13).trans (Nat.add_le_add h19 h26)
  have h28 : tensorRank (Tensor.matMul 3 15 19 : Tensor _ _ _ S) ≤ 636 :=
    (rank_add_n 3 6 9 19).trans (Nat.add_le_add h16 h27)
  have h29 : tensorRank (Tensor.matMul 3 19 19 : Tensor _ _ _ S) ≤ 807 :=
    (rank_add_n 3 4 15 19).trans (Nat.add_le_add h5 h28)
  exact h29

theorem main (R : Type) [Field R] [CharZero R] :
    OpenTanuki.bilinearRank (Catalogue.matrixMultiplication R 3 19 19) ≤ 808 := by
  rw [matrixMultiplication, Phase1.bilinearRank_tensorBilin]
  have hD2 : IsUnit ((2 : ℤ) : R) := isUnit_iff_ne_zero.mpr (by norm_num)
  have hD3 : IsUnit ((3 : ℤ) : R) := isUnit_iff_ne_zero.mpr (by norm_num)
  have hD4 : IsUnit ((4 : ℤ) : R) := isUnit_iff_ne_zero.mpr (by norm_num)
  have hD64 : IsUnit ((64 : ℤ) : R) := isUnit_iff_ne_zero.mpr (by norm_num)
  exact (bound R hD2 hD3 hD4 hD64).trans (by norm_num)

end MatrixAlgebras.R001986