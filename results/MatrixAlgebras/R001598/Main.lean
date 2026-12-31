import Catalogue.MatrixAlgebras
import Catalogue.RankHelpers.ExplicitMaps
import OpenTanuki.Catalogue.StructuredMatMul
import OpenTanuki.Catalogue.MatMulCycle
import OpenTanuki.Standard.Strassen
import OpenTanuki.Standard.TwoByTwo

/-! The tensor rank of `⟨2, 5, 6⟩` is at most `47`. -/

namespace MatrixAlgebras.R001598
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


/-! A decomposition of `75` times `⟨2, 5, 6⟩` into 47 products with integer coefficients. -/

def L1_part0 : List (Term 10 30 12 ℤ) := [
  ⟨[(0, 15), (1, -30), (2, -15), (3, 25), (4, -22), (5, -15), (6, 30), (7, 15), (8, -25), (9, 22)], [(0, 5), (1, -15), (2, 5), (3, -10), (5, 15), (6, -10), (7, 10), (9, 15), (10, -5), (11, 5), (12, 3), (13, -9), (14, 3), (15, -9), (16, 3), (17, 9), (18, -50), (19, 20), (20, 15), (21, 45), (22, -10), (23, 20), (24, -35), (25, 5), (26, 15), (27, 30), (28, -10), (29, 20)], [(0, -1), (3, -1), (4, -1), (5, -1)]⟩,
  ⟨[(0, 15), (1, -15), (2, -15), (3, 15), (4, -12), (8, 5), (9, -5)], [(0, 5), (3, -5), (4, -20), (5, 20), (10, 10), (11, -10), (12, 6), (15, -6), (16, -12), (17, 12), (18, -20), (21, 20), (22, 5), (23, -5), (24, -20), (27, 20), (28, -10), (29, 10)], [(0, -1), (1, -1), (2, -1), (4, -1), (5, -1), (6, -1), (7, -1), (8, -1), (11, -1)]⟩,
  ⟨[(0, 3), (2, -5), (3, -1), (4, 1), (5, -3), (7, 5), (8, 1), (9, -1)], [(0, 30), (1, -10), (2, -10), (3, -20), (5, -20), (12, 27), (13, -9), (14, -9), (15, -18), (17, -18), (18, -15), (19, 5), (20, 5), (21, 10), (23, 10), (24, -15), (25, 5), (26, 5), (27, 10), (29, 10)], [(0, 5), (1, 5), (2, 5), (3, 5)]⟩,
  ⟨[(0, 5), (1, -5), (2, -5), (3, 5), (4, -4), (5, -5), (6, 5), (7, 5), (8, -5), (9, 4)], [(0, 5), (1, -30), (2, 10), (3, 5), (5, 30), (6, -20), (7, 20), (9, 15), (10, -5), (11, 5), (13, -18), (14, 6), (15, 3), (16, 3), (17, 21), (18, -80), (19, 40), (20, 30), (21, 55), (22, -10), (23, 30), (24, -50), (25, 10), (26, 30), (27, 40), (28, -10), (29, 30)], [(6, -3), (7, -3), (8, -3), (11, -3)]⟩,
  ⟨[(6, 15), (8, -10), (9, 10)], [(0, 15), (1, -10), (3, -15), (4, 10), (6, -15), (7, 15), (9, 15), (10, 5), (12, 15), (13, -9), (15, -15), (16, 6), (17, -3), (18, -40), (19, 20), (21, 40), (22, 5), (23, 10), (24, -25), (25, 5), (27, 25), (28, 5), (29, 10)], [(6, 1), (7, 1), (10, 1), (11, 1)]⟩,
  ⟨[(0, 15), (2, -20), (4, -6)], [(0, 15), (1, -20), (4, 5), (6, -10), (7, 10), (12, 6), (13, -12), (15, 3), (16, 3), (17, 3), (18, 15), (19, 5), (21, -10), (22, -10), (23, -10), (24, 30), (25, -10), (27, -10), (28, -10), (29, -10)], [(0, -1), (2, -1), (3, -1), (6, -1), (8, -1), (9, -1)]⟩,
  ⟨[(1, 15), (3, -10), (4, 10)], [(0, 80), (1, -50), (2, -10), (3, -50), (5, -10), (6, -60), (7, 35), (8, 15), (9, 40), (10, -5), (11, 15), (12, 54), (13, -33), (14, -9), (15, -36), (16, 3), (17, -6), (18, -130), (19, 55), (20, 45), (21, 90), (22, -10), (23, 35), (24, -55), (25, 10), (26, 30), (27, 45), (28, -10), (29, 20)], [(1, 1), (2, 1), (3, -1), (4, -1)]⟩,
  ⟨[(0, 150), (1, -150), (2, -175), (3, 150), (4, -165)], [(0, 4), (3, -4), (5, -4), (6, -2), (9, 2), (11, 2), (12, 3), (15, -3), (17, -3), (18, -3), (21, 3), (23, 3)], [(0, -1), (1, -1), (2, -2), (6, -1), (7, -1), (8, -2)]⟩,
  ⟨[(0, 30), (2, -45), (4, -6)], [(0, 15), (1, -5), (2, -5), (3, -10), (5, -5), (12, 9), (13, -3), (14, -3), (15, -6), (17, -3), (18, -30), (19, 10), (20, 10), (21, 20), (23, 10), (24, -30), (25, 10), (26, 10), (27, 20), (29, 10)], [(0, 1), (2, 1), (4, 1), (5, 1), (6, 1), (8, 1), (10, 1), (11, 1)]⟩,
  ⟨[(0, 15), (1, -15), (2, -15), (3, 15), (4, -12), (5, -15), (6, 30), (7, 15), (8, -25), (9, 22)], [(0, 25), (1, -35), (2, 5), (3, -10), (5, 15), (6, -20), (7, 20), (9, 15), (10, -5), (11, 5), (12, 15), (13, -21), (14, 3), (15, -9), (16, 3), (17, 9), (18, -55), (19, 25), (20, 15), (21, 45), (22, -10), (23, 20), (24, -25), (25, -5), (26, 15), (27, 30), (28, -10), (29, 20)], [(0, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (11, 1)]⟩,
  ⟨[(0, 30), (2, -45), (4, -6), (5, -30), (6, 15), (7, 45), (8, -10), (9, 16)], [(0, 25), (1, -15), (2, -5), (3, -20), (5, -5), (6, -15), (7, 15), (9, 15), (12, 18), (13, -12), (14, -3), (15, -15), (17, -3), (18, -50), (19, 30), (20, 10), (21, 40), (23, 10), (24, -35), (25, 15), (26, 10), (27, 25), (29, 10)], [(1, 1), (2, -1), (6, -1), (8, -1), (10, -1), (11, -1)]⟩,
  ⟨[(5, 30), (6, -15), (7, -35), (8, 20), (9, -23)], [(4, 5), (5, -5), (16, 3), (17, -3), (22, -10), (23, 10), (28, -10), (29, 10)], [(0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (8, 1), (9, 1), (10, 1)]⟩,
  ⟨[(5, 30), (6, -15), (7, -45), (8, 10), (9, -16)], [(0, 10), (2, -5), (3, -5), (5, -5), (12, 6), (14, -3), (15, -3), (17, -3), (18, -20), (20, 10), (21, 10), (23, 10), (24, -20), (26, 10), (27, 10), (29, 10)], [(1, 1), (2, -1), (7, 1), (8, -1)]⟩,
  ⟨[(6, 15), (7, -10), (8, -20), (9, 17)], [(0, 5), (1, 5), (2, -5), (4, 10), (5, -5), (12, 3), (13, 3), (14, -3), (16, 9), (17, -3), (18, -35), (19, 15), (20, 10), (21, 25), (22, -5), (23, 10), (24, -35), (25, 15), (26, 10), (27, 25), (28, -5), (29, 10)], [(6, -1), (7, -2), (8, -1)]⟩,
  ⟨[(0, 15), (1, -15), (2, -15), (3, 15), (4, -12), (5, -15), (7, 25), (8, 5), (9, -5)], [(0, 15), (1, -5), (2, -5), (3, -10), (5, -15), (12, 9), (13, -3), (14, -3), (15, -6), (17, -12), (18, 45), (19, -15), (20, -15), (21, -30), (23, -10), (24, 45), (25, -15), (26, -15), (27, -30), (29, -10)], [(0, -1), (1, -1), (2, -1), (3, -1), (6, -1), (7, -1), (8, -1), (11, -1)]⟩,
  ⟨[(5, 30), (6, -30), (7, -35), (8, 25), (9, -28)], [(0, 15), (1, -5), (2, -5), (3, -10), (5, -10), (12, 9), (13, -3), (14, -3), (15, -6), (17, -6), (18, -30), (19, 10), (20, 10), (21, 20), (23, 20), (24, -30), (25, 10), (26, 10), (27, 20), (29, 20)], [(8, 1), (10, -1), (11, -1)]⟩,
  ⟨[(0, 30), (1, -30), (2, -35), (3, 25), (4, -28)], [(0, 40), (1, -20), (3, -20), (5, -20), (6, -20), (7, 10), (9, 10), (11, 10), (12, 24), (13, -12), (15, -12), (17, -12), (18, -10), (19, 5), (21, 5), (23, 5), (24, 20), (25, -10), (27, -10), (29, -10)], [(2, 1), (4, -1), (5, -1)]⟩,
  ⟨[(0, 30), (1, -30), (2, -35), (3, 30), (4, -33), (8, -5), (9, 5)], [(0, 10), (1, 5), (2, 5), (3, -15), (5, -15), (6, -10), (9, 10), (11, 10), (12, 9), (13, 3), (14, 3), (15, -12), (17, -12), (18, 5), (19, -10), (20, -10), (21, 5), (23, 5), (24, 20), (25, -10), (26, -10), (27, -10), (29, -10)], [(0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 2)]⟩,
  ⟨[(6, 15), (7, 20), (8, 10), (9, -4)], [(0, 40), (1, -40), (3, -20), (6, -20), (7, 20), (9, 15), (12, 24), (13, -24), (15, -15), (18, -10), (19, 10), (21, 15), (24, 20), (25, -20)], [(6, -1), (7, -2), (8, -1), (9, 1), (11, -1)]⟩,
  ⟨[(0, 15), (2, -20), (4, -6), (5, -30), (6, 15), (7, 45), (8, -10), (9, 16)], [(0, 20), (1, -10), (2, -5), (3, -5), (4, -10), (5, -5), (12, 15), (13, -9), (14, -3), (15, -3), (16, -9), (17, -3), (18, 25), (19, 5), (20, -15), (21, -15), (22, 5), (23, -15), (24, 25), (25, 5), (26, -15), (27, -15), (28, 5), (29, -15)], [(1, -1), (2, 1), (6, 1), (8, 1), (9, 1)]⟩,
  ⟨[(0, 3), (1, -3), (2, -5), (3, 2), (4, -2)], [(0, 30), (1, -10), (2, -10), (3, -10), (4, -10), (5, -10), (12, 27), (13, -9), (14, -9), (15, -9), (16, -9), (17, -9), (18, -15), (19, 5), (20, 5), (21, 5), (22, 5), (23, 5), (24, -15), (25, 5), (26, 5), (27, 5), (28, 5), (29, 5)], [(0, -5), (1, -5), (3, -5)]⟩,
  ⟨[(0, 30), (1, -15), (2, -45), (3, 10), (4, -16), (5, -30), (6, 15), (7, 45), (8, -10), (9, 16)], [(0, 5), (1, -5), (2, -5), (3, -10), (4, 10), (5, 5), (6, -15), (7, 15), (9, 15), (13, -3), (14, -3), (15, -6), (16, 9), (17, 6), (18, -40), (19, 25), (20, 10), (21, 35), (22, -5), (23, 5), (24, -25), (25, 10), (26, 10), (27, 20), (28, -5), (29, 5)], [(1, -1), (2, 1)]⟩,
  ⟨[(3, 5), (4, -5), (8, -5), (9, 5)], [(0, 15), (1, -25), (2, 15), (3, -10), (5, 15), (6, 15), (7, 5), (8, -15), (9, -5), (10, -5), (11, -15), (13, -12), (14, 12), (15, -3), (16, 3), (17, 15), (19, 5), (20, -5), (21, 10), (22, -10), (23, -15), (25, -10), (26, 10), (27, 10), (28, -10)], [(0, -1), (1, -1), (2, -1), (4, -1), (5, -1)]⟩,
  ⟨[(0, 15), (1, -15), (2, -15), (3, 20), (4, -17)], [(0, 5), (1, -15), (2, 5), (4, -10), (5, 25), (6, -10), (7, 10), (10, 10), (11, -10), (12, 3), (13, -9), (14, 3), (16, -6), (17, 18), (18, -50), (19, 20), (20, 15), (21, 25), (22, 10), (24, -35), (25, 5), (26, 15), (27, 25), (28, -5), (29, 15)], [(4, 1)]⟩,
  ⟨[(7, 10), (8, 10), (9, -7)], [(0, 95), (1, -85), (2, -5), (3, -50), (4, -10), (5, -5), (6, -40), (7, 40), (9, 30), (12, 57), (13, -51), (14, -3), (15, -36), (16, -9), (17, -3), (18, 25), (19, 5), (20, -15), (22, 5), (23, -15), (24, 85), (25, -55), (26, -15), (27, -30), (28, 5), (29, -15)], [(6, 1), (7, 2), (8, 1), (9, -1), (11, 1)]⟩,
  ⟨[(1, 60), (2, -10), (3, -50), (4, 47)], [(0, 10), (3, -10), (5, -10), (12, 9), (15, -9), (17, -9), (18, -5), (21, 5), (23, 5), (24, -5), (27, 5), (29, 5)], [(0, -1), (1, -2), (2, -1), (3, 1), (5, -1)]⟩,
  ⟨[(1, 1), (3, -1), (4, 1), (6, -1), (8, 1), (9, -1)], [(0, 65), (1, -50), (2, -10), (3, -35), (5, -10), (6, -5), (7, 15), (8, -5), (9, 5), (10, -5), (11, -5), (12, 36), (13, -30), (14, -6), (15, -21), (16, 3), (17, -3), (18, -50), (19, 30), (20, 20), (21, 35), (22, -10), (23, 10), (24, -20), (26, 20), (27, 20), (28, -10), (29, 10)], [(8, 15)]⟩,
  ⟨[(0, 30), (1, -15), (2, -35), (3, 20), (4, -23), (5, -30), (6, 15), (7, 35), (8, -20), (9, 23)], [(0, 45), (1, -25), (2, -5), (3, -30), (4, 10), (5, -15), (6, -5), (7, 10), (9, 10), (11, -5), (12, 24), (13, -15), (14, -3), (15, -18), (16, 9), (17, -6), (18, -20), (19, 15), (20, 10), (21, 25), (22, -5), (23, -5), (24, -5), (26, 10), (27, 10), (28, -5), (29, -5)], [(0, 1), (2, 1), (3, 1), (4, 1)]⟩,
  ⟨[(1, 3), (3, -3), (4, 3), (5, -3), (7, 5), (8, 1), (9, -1)], [(0, 35), (1, -25), (2, -5), (3, -30), (5, -5), (6, -10), (7, 10), (9, 10), (12, 30), (13, -18), (14, -6), (15, -24), (17, -6), (18, -65), (19, 25), (20, 20), (21, 45), (23, 20), (24, -50), (25, 10), (26, 20), (27, 30), (29, 20)], [(0, -5), (1, -5), (2, -5), (3, -5), (8, -5)]⟩,
  ⟨[(0, 30), (1, -30), (2, -35), (3, 30), (4, -33), (5, -30), (6, 30), (7, 35), (8, -30), (9, 33)], [(0, 55), (1, -40), (2, -10), (3, -25), (4, 10), (5, -10), (6, -15), (7, 20), (9, 10), (11, -5), (12, 27), (13, -24), (14, -6), (15, -12), (16, 9), (18, -45), (19, 35), (20, 20), (21, 30), (22, -5), (24, -15), (25, 5), (26, 20), (27, 15), (28, -5)], [(6, 1), (7, 1), (8, 2)]⟩,
  ⟨[(0, 15), (2, -20), (4, -6), (5, 15), (6, -30), (7, -15), (8, 25), (9, -22)], [(0, 15), (1, -20), (3, 5), (5, 5), (6, -10), (7, 10), (12, 6), (13, -12), (15, 6), (17, 6), (18, 15), (19, 5), (21, -20), (23, -20), (24, 30), (25, -10), (27, -20), (29, -20)], [(0, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 1)]⟩,
  ⟨[(0, 15), (1, -15), (2, -15), (3, 15), (4, -12)], [(4, 20), (5, -20), (10, -10), (11, 10), (16, 12), (17, -12), (22, -5), (23, 5), (28, 10), (29, -10)], [(0, -1), (1, -1), (2, -1), (5, -1), (6, -1), (7, -1), (8, -1), (11, -1)]⟩,
  ⟨[(0, 30), (1, -30), (2, -35), (3, 30), (4, -33), (5, -30), (6, 15), (7, 45), (8, -10), (9, 16)], [(0, 10), (2, -10), (12, 3), (14, -6), (15, 3), (17, 3), (18, 15), (20, -5), (21, -10), (23, -10), (24, 15), (26, -5), (27, -10), (29, -10)], [(1, 1), (2, -1), (6, -1), (7, -1), (8, -2)]⟩,
  ⟨[(5, 15), (7, -25), (8, -5), (9, 5)], [(0, 20), (1, -20), (3, -20), (6, -10), (7, 10), (9, 10), (12, 12), (13, -12), (15, -12), (18, -5), (19, 5), (21, 5), (24, 10), (25, -10), (27, -10)], [(0, -1), (1, -1), (2, -1), (3, -1), (6, -1), (7, -1), (8, -1), (9, -1)]⟩,
  ⟨[(0, 30), (2, -45), (4, -6), (5, -30), (6, 15), (7, 35), (8, -20), (9, 23)], [(0, 15), (1, -5), (2, -5), (3, -10), (4, 10), (5, -5), (12, 9), (13, -3), (14, -3), (15, -6), (16, 9), (17, -3), (18, -30), (19, 10), (20, 10), (21, 20), (22, -5), (23, 10), (24, -30), (25, 10), (26, 10), (27, 20), (28, -5), (29, 10)], [(0, -1), (2, -1), (3, -1), (4, -1), (6, -1), (8, -1), (10, -1), (11, -1)]⟩,
  ⟨[(5, 15), (6, -15), (7, -15), (8, 20), (9, -17)], [(0, 5), (3, -5), (4, 5), (5, -5), (12, 6), (15, -6), (16, 6), (17, -6), (18, -20), (21, 20), (22, -20), (23, 20), (24, -20), (27, 20), (28, -20), (29, 20)], [(10, -1)]⟩,
  ⟨[(1, 1), (3, -1), (4, 1)], [(0, 40), (2, -20), (3, -20), (5, -20), (6, -20), (8, 10), (9, 10), (11, 10), (12, 24), (14, -12), (15, -12), (17, -12), (18, -10), (20, 5), (21, 5), (23, 5), (24, 20), (26, -10), (27, -10), (29, -10)], [(2, -15), (8, -15)]⟩,
  ⟨[(0, 30), (1, -30), (2, -35), (3, 30), (4, -33), (5, -30), (6, 15), (7, 35), (8, -20), (9, 23)], [(0, 35), (1, -35), (2, 5), (3, -20), (4, 10), (5, -5), (6, -15), (7, 20), (9, 10), (11, -5), (12, 18), (13, -21), (14, 3), (15, -12), (16, 9), (18, -40), (19, 25), (20, 15), (21, 30), (22, -5), (24, -10), (25, -5), (26, 15), (27, 15), (28, -5)], [(0, -1), (2, -1), (3, -1), (4, -1), (6, -1), (7, -1), (8, -2)]⟩,
  ⟨[(5, 15), (6, -30), (7, -15), (8, 25), (9, -22)], [(0, 5), (3, -5), (5, -5), (12, 6), (15, -6), (17, -6), (18, -20), (21, 20), (23, 20), (24, -20), (27, 20), (29, 20)], [(0, 1), (3, 1), (4, 1), (5, 1), (6, 1), (9, 1), (10, 1), (11, 1)]⟩,
  ⟨[(0, 10), (2, -15), (4, -2), (5, -10), (7, 15), (9, 2)], [(0, 25), (1, -15), (2, -5), (3, -20), (4, 10), (5, -5), (6, -15), (7, 15), (9, 15), (12, 18), (13, -12), (14, -3), (15, -15), (16, 9), (17, -3), (18, -50), (19, 30), (20, 10), (21, 40), (22, -5), (23, 10), (24, -35), (25, 15), (26, 10), (27, 25), (28, -5), (29, 10)], [(6, 3), (8, 3), (10, 3), (11, 3)]⟩
]

def L1_part1 : List (Term 10 30 12 ℤ) := [
  ⟨[(1, 15), (3, -15), (4, 15), (8, 5), (9, -5)], [(0, 10), (1, 25), (2, -15), (3, -15), (5, -15), (6, -25), (7, -5), (8, 15), (9, 15), (10, 5), (11, 15), (12, 18), (13, 12), (14, -12), (15, -15), (16, -3), (17, -15), (18, -25), (19, -5), (20, 5), (21, 15), (22, 10), (23, 15), (24, -10), (25, 10), (26, -10), (28, 10)], [(0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (8, 1)]⟩,
  ⟨[(1, 15), (2, -10), (3, -20), (4, 17)], [(0, 5), (1, -5), (2, -5), (5, 15), (13, -3), (14, -3), (15, 3), (17, 15), (18, -25), (19, 10), (20, 10), (21, 15), (24, -25), (25, 10), (26, 10), (27, 15)], [(3, 1), (5, -1)]⟩,
  ⟨[(0, 15), (2, -20), (4, -6), (5, -30), (6, 15), (7, 35), (8, -20), (9, 23)], [(0, 5), (1, -15), (2, 5), (4, 15), (6, -10), (7, 10), (12, 3), (13, -9), (14, 3), (16, 12), (18, -50), (19, 20), (20, 15), (21, 25), (22, -15), (23, 25), (24, -35), (25, 5), (26, 15), (27, 25), (28, -15), (29, 25)], [(0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (8, 1), (9, 1)]⟩,
  ⟨[(5, 3), (6, -3), (7, -5), (8, 2), (9, -2)], [(0, 25), (1, -25), (3, -25), (6, -10), (7, 10), (9, 10), (12, 18), (13, -18), (15, -18), (18, -25), (19, 25), (21, 25), (24, -10), (25, 10), (27, 10)], [(6, 5), (7, 5), (9, 5)]⟩,
  ⟨[(0, 15), (2, -20), (4, -6), (5, -15), (7, 20), (9, 6)], [(0, 25), (1, -25), (6, -10), (7, 10), (12, 18), (13, -18), (18, -25), (19, 25), (24, -10), (25, 10)], [(6, -1), (8, -1), (9, -1)]⟩,
  ⟨[(8, 5), (9, -5)], [(0, 10), (1, -5), (2, -5), (3, -5), (4, 20), (5, -5), (10, -10), (12, 3), (13, -3), (14, -3), (16, 12), (18, -10), (19, 10), (20, 10), (22, -5), (24, -10), (25, 10), (26, 10), (28, 10)], [(0, -1), (1, -1), (2, -1), (4, -1), (5, -1), (6, -1), (7, -1), (8, -1), (10, -1), (11, -1)]⟩,
  ⟨[(1, 45), (3, -30), (4, 30)], [(0, 5), (1, -5), (2, -5), (5, 5), (6, -15), (7, 5), (8, 5), (9, 10), (11, 5), (12, 3), (13, -4), (14, -4), (15, 1), (17, 5), (18, -25), (19, 10), (20, 10), (21, 15), (23, 5), (24, -10), (25, 5), (26, 5), (27, 5)], [(0, -1), (1, -2), (2, -1), (3, 1), (5, -1)]⟩
]

def L1_terms : List (Term 10 30 12 ℤ) :=
  L1_part0 ++ L1_part1

theorem L1_slice0 : checkSlice L1_terms 0 ((mmTarget 2 5 6 75 0 (fun _ => [])) 0) = true :=
  checkSlice_of_pack 4194304 L1_terms 0 ((mmTarget 2 5 6 75 0 (fun _ => [])) 0) (by decide +kernel) (by decide +kernel)

theorem L1_slice1 : checkSlice L1_terms 1 ((mmTarget 2 5 6 75 0 (fun _ => [])) 1) = true :=
  checkSlice_of_pack 4194304 L1_terms 1 ((mmTarget 2 5 6 75 0 (fun _ => [])) 1) (by decide +kernel) (by decide +kernel)

theorem L1_slice2 : checkSlice L1_terms 2 ((mmTarget 2 5 6 75 0 (fun _ => [])) 2) = true :=
  checkSlice_of_pack 4194304 L1_terms 2 ((mmTarget 2 5 6 75 0 (fun _ => [])) 2) (by decide +kernel) (by decide +kernel)

theorem L1_slice3 : checkSlice L1_terms 3 ((mmTarget 2 5 6 75 0 (fun _ => [])) 3) = true :=
  checkSlice_of_pack 4194304 L1_terms 3 ((mmTarget 2 5 6 75 0 (fun _ => [])) 3) (by decide +kernel) (by decide +kernel)

theorem L1_slice4 : checkSlice L1_terms 4 ((mmTarget 2 5 6 75 0 (fun _ => [])) 4) = true :=
  checkSlice_of_pack 4194304 L1_terms 4 ((mmTarget 2 5 6 75 0 (fun _ => [])) 4) (by decide +kernel) (by decide +kernel)

theorem L1_slice5 : checkSlice L1_terms 5 ((mmTarget 2 5 6 75 0 (fun _ => [])) 5) = true :=
  checkSlice_of_pack 4194304 L1_terms 5 ((mmTarget 2 5 6 75 0 (fun _ => [])) 5) (by decide +kernel) (by decide +kernel)

theorem L1_slice6 : checkSlice L1_terms 6 ((mmTarget 2 5 6 75 0 (fun _ => [])) 6) = true :=
  checkSlice_of_pack 4194304 L1_terms 6 ((mmTarget 2 5 6 75 0 (fun _ => [])) 6) (by decide +kernel) (by decide +kernel)

theorem L1_slice7 : checkSlice L1_terms 7 ((mmTarget 2 5 6 75 0 (fun _ => [])) 7) = true :=
  checkSlice_of_pack 4194304 L1_terms 7 ((mmTarget 2 5 6 75 0 (fun _ => [])) 7) (by decide +kernel) (by decide +kernel)

theorem L1_slice8 : checkSlice L1_terms 8 ((mmTarget 2 5 6 75 0 (fun _ => [])) 8) = true :=
  checkSlice_of_pack 4194304 L1_terms 8 ((mmTarget 2 5 6 75 0 (fun _ => [])) 8) (by decide +kernel) (by decide +kernel)

theorem L1_slice9 : checkSlice L1_terms 9 ((mmTarget 2 5 6 75 0 (fun _ => [])) 9) = true :=
  checkSlice_of_pack 4194304 L1_terms 9 ((mmTarget 2 5 6 75 0 (fun _ => [])) 9) (by decide +kernel) (by decide +kernel)

theorem L1_checked : check L1_terms (mmTarget 2 5 6 75 0 (fun _ => [])) = true := by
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

theorem L1_length : L1_terms.length = 47 := by
  decide +kernel

theorem L1_rank_le (S : Type) [CommRing S] (hD : IsUnit ((75 : ℤ) : S)) :
    tensorRank (Tensor.matMul 2 5 6 : Tensor _ _ _ S) ≤ 47 :=
  (rank_le_of_check (m := 2) (n := 5) (p := 6) 75 0 (fun _ => []) L1_terms L1_checked S
    (by simp) hD).trans_eq
    L1_length

theorem bound (S : Type) [CommRing S] (hD75 : IsUnit ((75 : ℤ) : S)) :
    tensorRank (Tensor.matMul 2 5 6 : Tensor _ _ _ S) ≤ 47 := by
  have h1 : tensorRank (Tensor.matMul 2 5 6 : Tensor _ _ _ S) ≤ 47 :=
    L1_rank_le S hD75
  exact h1

theorem main (R : Type) [Field R] [CharZero R] :
    OpenTanuki.bilinearRank (Catalogue.matrixMultiplication R 2 5 6) ≤ 48 := by
  rw [matrixMultiplication, Phase1.bilinearRank_tensorBilin]
  have hD75 : IsUnit ((75 : ℤ) : R) := isUnit_iff_ne_zero.mpr (by norm_num)
  exact (bound R hD75).trans (by norm_num)

end MatrixAlgebras.R001598