import Catalogue.MatrixAlgebras
import Catalogue.RankHelpers.ExplicitMaps
import OpenTanuki.Catalogue.StructuredMatMul
import OpenTanuki.Catalogue.MatMulCycle
import OpenTanuki.Standard.Strassen
import OpenTanuki.Standard.TwoByTwo

/-! The tensor rank of `⟨2, 4, 11⟩` is at most `71`. -/

namespace MatrixAlgebras.R001417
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



/-- The rank of `⟨m, n, a + b⟩` is at most the sum of the ranks of `⟨m, n, a⟩` and `⟨m, n, b⟩`. -/
theorem rank_add_p {S : Type} [CommRing S] (m n a b : ℕ) :
    tensorRank (Tensor.matMul m n (a + b) : Tensor _ _ _ S) ≤
      tensorRank (Tensor.matMul m n a : Tensor _ _ _ S) +
        tensorRank (Tensor.matMul m n b : Tensor _ _ _ S) :=
  tensorRank_matMul_add_right_le m n a b

/-! A decomposition of `⟨2, 4, 4⟩` into 26 products with integer coefficients. -/

def L1_part0 : List (Term 8 16 8 ℤ) := [
  ⟨[(2, 1)], [(7, 1), (8, -1), (11, 1)], [(3, 1), (7, 1)]⟩,
  ⟨[(1, 1), (2, -1)], [(7, 1)], [(1, 1), (3, 1)]⟩,
  ⟨[(2, 1), (5, -1)], [(7, 1), (9, 1)], [(1, 1), (7, -1)]⟩,
  ⟨[(2, 1), (6, -1)], [(9, 1), (11, -1), (15, 1)], [(7, 1)]⟩,
  ⟨[(2, 1), (6, -1), (7, -1)], [(8, 1), (15, -1)], [(0, 1), (3, 1), (7, 1)]⟩,
  ⟨[(6, 1), (7, 1)], [(3, 1), (8, -1)], [(0, -1), (3, -1), (4, -1), (7, -1)]⟩,
  ⟨[(5, 1), (6, -1)], [(9, 1)], [(5, -1), (7, -1)]⟩,
  ⟨[(4, 1), (6, 1), (7, 1)], [(3, 1)], [(4, 1), (6, -1), (7, 1)]⟩,
  ⟨[(0, 1), (6, 1), (7, 1)], [(3, 1), (10, 1)], [(0, 1), (3, 1), (6, 1)]⟩,
  ⟨[(5, 1)], [(1, 1), (4, 1), (5, 1), (9, 1)], [(1, 1), (5, 1)]⟩,
  ⟨[(0, 1), (5, -1)], [(1, 1), (6, -1)], [(1, 1), (6, 1)]⟩,
  ⟨[(1, 1), (5, -1)], [(5, 1), (6, 1), (7, -1), (13, 1)], [(1, 1)]⟩,
  ⟨[(1, 1), (3, -1), (5, -1)], [(4, 1), (13, -1)], [(1, 1), (4, -1), (5, 1)]⟩,
  ⟨[(1, 1), (3, -1), (5, -1), (7, 1)], [(13, 1)], [(4, -1), (5, 1)]⟩,
  ⟨[(1, 1), (3, -1)], [(4, 1)], [(0, 1), (1, -1), (4, 1), (5, -1)]⟩,
  ⟨[(0, 1), (1, -1)], [(6, 1)], [(1, 1), (2, -1)]⟩,
  ⟨[(4, 1), (5, -1)], [(1, 1)], [(5, 1), (6, -1)]⟩,
  ⟨[(2, 1), (3, 1), (6, -1), (7, -1)], [(10, 1), (15, 1)], [(0, 1), (3, 1)]⟩,
  ⟨[(0, 1)], [(0, 1), (2, -1), (3, -1), (6, -1), (10, 1)], [(2, -1), (6, -1)]⟩,
  ⟨[(0, 1), (2, 1), (3, 1)], [(10, 1)], [(0, -1), (2, 1), (3, -1)]⟩,
  ⟨[(0, 1), (4, -1)], [(1, 1), (2, 1), (3, 1), (10, -1), (14, 1)], [(6, -1)]⟩,
  ⟨[(0, 1), (4, -1), (7, 1)], [(0, 1), (3, -1), (10, -1), (14, 1)], [(0, 1), (2, 1), (6, 1)]⟩,
  ⟨[(4, 1), (7, -1)], [(0, 1), (3, -1)], [(0, 1), (2, 1), (4, 1), (6, 1)]⟩,
  ⟨[(0, 1), (3, -1), (4, -1), (7, 1)], [(10, 1), (14, -1)], [(0, 1), (2, 1)]⟩,
  ⟨[(7, 1)], [(0, 1), (3, -1), (8, -1), (12, 1), (13, 1)], [(4, 1)]⟩,
  ⟨[(3, 1)], [(4, 1), (10, 1), (12, 1), (14, -1), (15, -1)], [(0, 1)]⟩
]

def L1_terms : List (Term 8 16 8 ℤ) :=
  L1_part0

theorem L1_slice0 : checkSlice L1_terms 0 ((mmTarget 2 4 4 1 0 (fun _ => [])) 0) = true :=
  checkSlice_of_pack 128 L1_terms 0 ((mmTarget 2 4 4 1 0 (fun _ => [])) 0) (by decide +kernel) (by decide +kernel)

theorem L1_slice1 : checkSlice L1_terms 1 ((mmTarget 2 4 4 1 0 (fun _ => [])) 1) = true :=
  checkSlice_of_pack 128 L1_terms 1 ((mmTarget 2 4 4 1 0 (fun _ => [])) 1) (by decide +kernel) (by decide +kernel)

theorem L1_slice2 : checkSlice L1_terms 2 ((mmTarget 2 4 4 1 0 (fun _ => [])) 2) = true :=
  checkSlice_of_pack 128 L1_terms 2 ((mmTarget 2 4 4 1 0 (fun _ => [])) 2) (by decide +kernel) (by decide +kernel)

theorem L1_slice3 : checkSlice L1_terms 3 ((mmTarget 2 4 4 1 0 (fun _ => [])) 3) = true :=
  checkSlice_of_pack 128 L1_terms 3 ((mmTarget 2 4 4 1 0 (fun _ => [])) 3) (by decide +kernel) (by decide +kernel)

theorem L1_slice4 : checkSlice L1_terms 4 ((mmTarget 2 4 4 1 0 (fun _ => [])) 4) = true :=
  checkSlice_of_pack 128 L1_terms 4 ((mmTarget 2 4 4 1 0 (fun _ => [])) 4) (by decide +kernel) (by decide +kernel)

theorem L1_slice5 : checkSlice L1_terms 5 ((mmTarget 2 4 4 1 0 (fun _ => [])) 5) = true :=
  checkSlice_of_pack 128 L1_terms 5 ((mmTarget 2 4 4 1 0 (fun _ => [])) 5) (by decide +kernel) (by decide +kernel)

theorem L1_slice6 : checkSlice L1_terms 6 ((mmTarget 2 4 4 1 0 (fun _ => [])) 6) = true :=
  checkSlice_of_pack 128 L1_terms 6 ((mmTarget 2 4 4 1 0 (fun _ => [])) 6) (by decide +kernel) (by decide +kernel)

theorem L1_slice7 : checkSlice L1_terms 7 ((mmTarget 2 4 4 1 0 (fun _ => [])) 7) = true :=
  checkSlice_of_pack 128 L1_terms 7 ((mmTarget 2 4 4 1 0 (fun _ => [])) 7) (by decide +kernel) (by decide +kernel)

theorem L1_checked : check L1_terms (mmTarget 2 4 4 1 0 (fun _ => [])) = true := by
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

theorem L1_length : L1_terms.length = 26 := by
  decide +kernel

theorem L1_rank_le (S : Type) [CommRing S] :
    tensorRank (Tensor.matMul 2 4 4 : Tensor _ _ _ S) ≤ 26 :=
  (rank_le_of_check (m := 2) (n := 4) (p := 4) 1 0 (fun _ => []) L1_terms L1_checked S
    (by simp) (by simp)).trans_eq
    L1_length

/-! A decomposition of `57` times `⟨2, 4, 7⟩` into 45 products with integer coefficients. -/

def L2_part0 : List (Term 8 28 14 ℤ) := [
  ⟨[(0, 3), (2, 1)], [(0, 10), (1, -20), (2, -49), (4, 11), (5, 20), (6, 19), (7, 81), (8, -143), (9, -357), (11, 53), (12, 162), (13, 171), (14, -87), (15, 155), (16, 356), (18, -90), (19, -174), (20, -152), (21, -19), (22, 38), (23, 57), (25, -57), (26, -38)], [(2, -1), (4, -1), (5, -1), (6, -1), (9, -1), (11, -1), (12, -1), (13, -1)]⟩,
  ⟨[(0, 3), (2, 1), (4, -10), (5, 1), (7, -1)], [(0, 10), (1, -10), (2, -29), (4, 1), (5, 10), (6, 9), (7, 81), (8, -62), (9, -176), (11, -9), (12, 81), (13, 71), (14, -87), (15, 68), (16, 182), (18, -3), (19, -87), (20, -65), (21, -19), (22, 19), (23, 38), (25, -19), (26, -19)], [(0, -1), (3, -1), (4, 1), (9, 1), (11, 1), (12, 1), (13, 1)]⟩,
  ⟨[(0, 16), (1, -10), (2, -9), (3, 7), (4, -16), (5, 10), (6, 9), (7, -7)], [(0, 10), (1, -10), (2, -29), (4, 1), (5, 10), (6, 9), (7, 24), (8, -5), (9, -62), (10, 57), (11, 48), (12, 24), (13, -43), (14, -30), (15, 11), (16, 68), (17, -57), (18, -60), (19, -30), (20, 49), (21, -19), (22, 19), (23, 38), (25, -19), (26, -19)], [(0, 1)]⟩,
  ⟨[(4, 10), (5, -1), (7, 1)], [(0, 1), (2, 1), (4, 1), (6, -2), (7, -9), (8, 19), (9, 67), (11, -9), (13, -58), (14, -3), (15, -19), (16, -79), (18, -3), (20, 82), (21, -19), (23, -19), (25, -19), (27, 38)], [(1, 1), (3, 1), (4, 1), (6, 1), (8, 1), (10, 1), (11, 1), (13, 1)]⟩,
  ⟨[(0, 4), (1, 8), (2, 9), (3, -8), (4, -4), (5, -8), (6, -9), (7, 8)], [(0, 10), (1, -10), (2, -29), (4, 1), (5, 10), (6, 9), (7, 81), (8, -62), (9, -176), (11, 48), (12, 81), (13, 14), (14, -87), (15, 68), (16, 182), (18, -60), (19, -87), (20, -8), (21, -19), (22, 19), (23, 38), (25, -19), (26, -19)], [(0, 1), (1, 1), (3, 2), (6, 1)]⟩,
  ⟨[(4, 7), (5, -1), (6, -1), (7, 4)], [(0, 1), (1, -7), (2, -17), (4, 1), (5, 10), (6, 6), (7, -9), (8, -51), (9, -132), (11, -9), (12, 81), (13, 60), (14, -3), (15, 59), (16, 146), (18, -3), (19, -87), (20, -56), (21, -19), (22, 19), (23, 38), (25, -19), (26, -19)], [(7, -1), (8, -1), (11, -1), (12, 1), (13, -1)]⟩,
  ⟨[(0, 13), (1, -10), (2, -10), (3, 10), (4, -6), (5, 9), (6, 9), (7, -6)], [(0, 1), (1, -7), (2, -17), (4, 1), (5, 10), (6, 6), (7, -9), (8, -32), (9, -94), (10, 19), (11, 10), (12, 62), (13, 22), (14, -3), (15, 59), (16, 146), (18, -3), (19, -87), (20, -56), (21, -19), (22, 38), (23, 76), (24, 19), (26, -38), (27, -38)], [(0, -1), (1, -1), (3, 1), (4, -1), (5, 1), (6, -1), (10, 1)]⟩,
  ⟨[(0, 7), (1, -1), (2, -1), (3, 4)], [(0, 1), (1, -8), (2, -19), (4, 1), (5, 11), (6, 7), (7, -9), (8, -61), (9, -171), (10, 19), (11, 10), (12, 110), (13, 51), (14, -3), (15, 100), (16, 247), (18, -3), (19, -147), (20, -97), (21, -19), (22, 57), (23, 114), (24, 19), (26, -57), (27, -57)], [(0, 1), (1, 1), (4, 1), (5, -1), (6, 1)]⟩,
  ⟨[(0, 2), (1, -3), (2, -3), (3, 3), (4, -2), (5, 3), (6, 3), (7, -3)], [(0, 10), (1, -13), (2, -32), (3, -10), (4, -9), (5, 10), (6, 22), (7, 81), (8, -92), (9, -206), (10, -81), (11, -33), (12, 81), (13, 125), (14, -87), (15, 96), (16, 210), (17, 87), (18, 27), (19, -87), (20, -123), (21, -19), (22, 19), (23, 38), (24, 19), (26, -19), (27, -19)], [(0, 3), (1, 3), (3, 6), (6, 3)]⟩,
  ⟨[(0, 4), (1, -6), (2, -6), (3, 3), (4, -4), (5, 6), (6, 6), (7, -3)], [(1, 1), (2, 1), (6, -1), (8, -9), (9, -9), (13, 9), (15, -3), (16, -3), (20, 3), (22, -19), (23, -19), (27, 19)], [(1, 3), (5, 3)]⟩,
  ⟨[(4, 6), (5, -9), (6, -9), (7, 6)], [(0, 11), (1, -17), (2, -37), (4, 11), (5, 20), (6, 6), (7, 72), (8, -132), (9, -313), (11, 53), (12, 162), (13, 98), (14, -90), (15, 146), (16, 320), (18, -90), (19, -174), (20, -56), (21, -38), (22, 38), (23, 57), (25, -57), (26, -38), (27, 38)], [(0, -1), (1, -2), (3, 1), (4, -1), (6, -1), (7, -1), (8, -2), (10, 1), (11, -1), (13, -1)]⟩,
  ⟨[(0, 13), (1, -10), (2, -10), (3, 10)], [(0, 1), (1, -16), (2, -44), (3, 1), (4, 3), (5, 19), (6, 22), (7, -9), (8, -46), (9, -174), (10, 67), (11, 49), (12, 95), (13, 30), (14, -3), (15, 67), (16, 208), (17, -60), (18, -66), (19, -114), (20, -28), (21, -19), (22, 38), (23, 76), (25, -38), (26, -38)], [(3, -1), (10, -1)]⟩,
  ⟨[(0, 1), (1, 8), (2, 8), (3, -5), (4, 6), (5, -9), (6, -9), (7, 9)], [(1, 7), (2, 17), (5, -10), (6, -7), (8, 51), (9, 132), (12, -81), (13, -51), (15, -59), (16, -146), (19, 87), (20, 59), (22, -19), (23, -38), (26, 19), (27, 19)], [(0, 1), (1, -3), (2, 1), (3, 2), (5, -2), (6, 1), (8, -4), (9, 1), (10, 2), (11, -1), (12, -1)]⟩,
  ⟨[(4, 6), (5, -9), (6, -9), (7, 9)], [(1, 3), (2, 3), (4, 1), (5, -10), (6, 6), (8, 30), (9, 30), (11, -9), (12, -81), (13, 60), (15, -28), (16, -28), (18, -3), (19, 87), (20, -56), (25, -19), (26, 19)], [(0, 1), (2, 1), (3, 2), (5, 1), (6, 1), (7, 1), (9, 1), (10, 2), (12, 1), (13, 1)]⟩,
  ⟨[(4, 10), (5, -1), (7, 1)], [(0, 30), (1, -50), (2, -120), (4, 30), (5, 50), (6, 40), (7, 262), (8, -386), (9, -991), (11, 148), (12, 405), (13, 438), (14, -318), (15, 416), (16, 1025), (18, -204), (19, -435), (20, -386), (21, -95), (22, 95), (23, 190), (25, -95), (26, -95)], [(3, -1), (4, 1), (10, -1), (11, 1)]⟩,
  ⟨[(4, 4), (5, 8), (6, 9), (7, -8)], [(1, 10), (2, 30), (5, -10), (6, -20), (8, 81), (9, 243), (12, -81), (13, -162), (15, -87), (16, -261), (19, 87), (20, 174), (22, -19), (23, -57), (26, 19), (27, 38)], [(0, -1), (1, -1), (3, -2), (6, -1), (7, -1), (8, -1), (10, -2), (13, -1)]⟩,
  ⟨[(0, 1), (1, 8), (2, 8), (3, -5), (4, -10), (5, 1), (7, -1)], [(0, 10), (1, -10), (2, -20), (4, 10), (5, 10), (7, 81), (8, -62), (9, -143), (11, 81), (12, 81), (13, -19), (14, -87), (15, 68), (16, 155), (18, -87), (19, -87), (20, 19), (21, -19), (22, 19), (23, 38), (25, -19), (26, -19)], [(3, -1), (4, 1), (8, 4), (9, -1), (10, -2), (11, 1), (12, 1)]⟩,
  ⟨[(0, 2), (1, -3), (2, -3), (3, 2), (4, -2), (5, 3), (6, 3), (7, -2)], [(1, 3), (2, 12), (4, 9), (6, -12), (7, 38), (8, -27), (9, -32), (10, -38), (11, 33), (12, 38), (13, -6), (14, -57), (15, 48), (16, 78), (17, 57), (18, -27), (19, -57), (20, -21), (21, -19), (22, 19), (23, 38), (24, 19), (26, -19), (27, -19)], [(0, 3)]⟩,
  ⟨[(0, 3), (2, 1), (3, -3), (4, -3), (6, -1), (7, 3)], [(0, 1), (1, -1), (2, -2), (4, 1), (5, 1), (7, -9), (8, 9), (9, 18), (11, -9), (12, -9), (14, -3), (15, 3), (16, 6), (18, -3), (19, -3), (21, -19), (22, 19), (23, 38), (25, -19), (26, -19)], [(10, -1), (12, -1)]⟩,
  ⟨[(0, 1), (1, 8), (2, 8), (3, -5), (4, 6), (5, -9), (6, -9), (7, 6)], [(0, 10), (1, -7), (2, -17), (4, 10), (5, 10), (6, -3), (7, 81), (8, -51), (9, -132), (11, 62), (12, 81), (13, -11), (14, -87), (15, 59), (16, 146), (18, -87), (19, -87), (20, 28), (21, -19), (22, 19), (23, 38), (25, -38), (26, -19), (27, 19)], [(0, 1), (1, 4), (3, -1), (4, 1), (5, 2), (6, 1), (8, 4), (9, -1), (10, -2), (11, 1), (12, 1)]⟩,
  ⟨[(0, 1), (1, 8), (2, 8), (3, -5), (4, -1), (5, -8), (6, -8), (7, 5)], [(0, 10), (1, -7), (2, -17), (4, 10), (5, 10), (6, -3), (7, 81), (8, -51), (9, -132), (11, 81), (12, 81), (13, -30), (14, -87), (15, 59), (16, 146), (18, -87), (19, -87), (20, 28), (21, -19), (22, 19), (23, 38), (25, -19), (26, -19)], [(8, -4), (9, 1), (10, 2), (11, -1), (12, -1)]⟩,
  ⟨[(0, 13), (1, -10), (2, -10), (3, 10), (4, -6), (5, 9), (6, 9), (7, -9)], [(1, 3), (2, 3), (3, 10), (4, 11), (6, -14), (8, 30), (9, 30), (10, 81), (11, 72), (13, -102), (15, -28), (16, -28), (17, -87), (18, -90), (20, 118), (24, -19), (25, -38), (27, 38)], [(0, 1), (2, 1), (3, 2), (5, 1), (6, 1), (10, 1)]⟩,
  ⟨[(0, 13), (1, -10), (2, -10), (3, 10), (4, -13), (5, 10), (6, 10), (7, -10)], [(0, 1), (1, 2), (2, 1), (3, 9), (4, 10), (5, 1), (6, -12), (7, -9), (8, 39), (9, 48), (10, 90), (11, 81), (12, -9), (13, -120), (14, -3), (15, -25), (16, -22), (17, -84), (18, -87), (19, -3), (20, 112), (21, -19), (22, 19), (23, 38), (25, -19), (26, -19)], [(10, -1)]⟩,
  ⟨[(4, 6), (5, -9), (6, -9), (7, 9)], [(1, 20), (2, 50), (5, -30), (6, -20), (8, 162), (9, 405), (12, -243), (13, -162), (15, -174), (16, -435), (19, 261), (20, 174), (22, -38), (23, -95), (26, 57), (27, 38)], [(0, -1), (1, 1), (2, -1), (3, -2), (6, -1), (7, -1), (8, 1), (9, -1), (10, -2), (13, -1)]⟩,
  ⟨[(0, 2), (1, -3), (2, -3), (3, 2), (4, -2), (5, 3), (6, 3), (7, -2)], [(0, 11), (1, -8), (2, -19), (4, 11), (5, 11), (6, -3), (7, 72), (8, -42), (9, -133), (10, 19), (11, 72), (12, 72), (13, -30), (14, -90), (15, 62), (16, 152), (18, -90), (19, -90), (20, 28), (21, -38), (22, 38), (23, 57), (24, 19), (25, -38), (26, -38)], [(1, 9), (3, -3), (4, 3), (5, 3), (6, 3)]⟩,
  ⟨[(0, 1), (1, 8), (2, 8), (3, -5)], [(0, 10), (1, -17), (2, -37), (4, 10), (5, 20), (6, 7), (7, 81), (8, -113), (9, -275), (11, 62), (12, 162), (13, 51), (14, -87), (15, 127), (16, 301), (18, -87), (19, -174), (20, -40), (21, -19), (22, 38), (23, 76), (25, -38), (26, -38)], [(1, -4), (2, 1), (3, 2), (4, -1), (5, -1), (8, -4), (9, 1), (10, 2), (11, -1), (12, -1)]⟩,
  ⟨[(4, 10), (5, -1), (7, 1)], [(0, 20), (1, -30), (2, -70), (4, 20), (5, 30), (6, 20), (7, 181), (8, -243), (9, -605), (11, 124), (12, 243), (13, 238), (14, -231), (15, 261), (16, 609), (18, -174), (19, -261), (20, -174), (21, -76), (22, 57), (23, 95), (25, -76), (26, -57), (27, 38)], [(0, -1), (3, 1), (4, -1), (7, -1), (10, 1), (11, -1)]⟩,
  ⟨[(0, 3), (2, 1), (4, -3), (6, -1)], [(0, 10), (1, -10), (2, -29), (4, 1), (5, 10), (6, 9), (7, 81), (8, -81), (9, -252), (11, -9), (12, 81), (13, 90), (14, -87), (15, 87), (16, 258), (18, -3), (19, -87), (20, -84), (21, -19), (22, 19), (23, 38), (25, -19), (26, -19)], [(9, -1), (11, -1), (12, -1), (13, -1)]⟩,
  ⟨[(4, 9), (5, -9), (6, -8), (7, 6)], [(0, 10), (1, -10), (2, -20), (4, 10), (5, 10), (7, 81), (8, -81), (9, -162), (11, 81), (12, 81), (14, -87), (15, 87), (16, 174), (18, -87), (19, -87), (21, -19), (22, 19), (23, 38), (25, -19), (26, -19)], [(8, 4), (9, -1), (10, -1), (12, 1)]⟩,
  ⟨[(0, 3), (2, 1), (3, -3)], [(0, 1), (1, -1), (2, -2), (4, 1), (5, 1), (7, -9), (8, -48), (9, -134), (11, -9), (12, 67), (13, 76), (14, -3), (15, 41), (16, 101), (18, -3), (19, -60), (20, -38), (21, -19), (23, -19), (25, -19), (27, 38)], [(3, -1), (5, -1), (10, -1), (12, -1)]⟩,
  ⟨[(0, 3), (2, 1), (4, 6), (5, -9), (6, -9), (7, 6)], [(0, 10), (1, -10), (2, -20), (4, 10), (5, 10), (7, 81), (8, -81), (9, -181), (11, 62), (12, 81), (13, 19), (14, -87), (15, 87), (16, 174), (18, -87), (19, -87), (21, -19), (22, 19), (23, 19), (25, -38), (26, -19), (27, 19)], [(1, 4), (3, -1), (4, 1), (5, 2), (6, 1), (9, 1), (11, 1), (12, 1), (13, 1)]⟩,
  ⟨[(4, 7), (5, -1), (6, -1), (7, 1)], [(0, 10), (1, -7), (2, -17), (4, 1), (5, 10), (6, 6), (7, 81), (8, -51), (9, -132), (11, -9), (12, 81), (13, 60), (14, -87), (15, 59), (16, 146), (18, -3), (19, -87), (20, -56), (21, -19), (22, 19), (23, 38), (25, -19), (26, -19)], [(7, 1), (9, 1), (10, 1), (12, 1), (13, 1)]⟩,
  ⟨[(0, 10), (1, -1), (3, 1), (4, -10), (5, 1), (7, -1)], [(0, 11), (1, -11), (2, -31), (4, 2), (5, 11), (6, 9), (7, 72), (8, -34), (9, -139), (10, 57), (11, 96), (12, 72), (13, -62), (14, -90), (15, 52), (16, 169), (17, -57), (18, -120), (19, -90), (20, 68), (21, -38), (22, 38), (23, 76), (25, -38), (26, -38)], [(0, -1), (1, -1), (3, -1), (4, -1), (6, -1)]⟩,
  ⟨[(0, 3), (2, 1), (3, -3), (4, -6), (5, 9), (6, 9), (7, -6)], [(0, 1), (1, -1), (2, -2), (4, 1), (5, 1), (7, -9), (8, -10), (9, -39), (11, -9), (12, 10), (13, 38), (14, -3), (15, 3), (16, 6), (18, -3), (19, -3), (21, -19), (23, -19), (25, -19), (27, 38)], [(1, -1), (3, 1), (4, -1), (5, 1), (6, -1), (10, 1), (12, 1)]⟩,
  ⟨[(0, 3), (2, 1), (3, -3), (4, -10), (5, 1), (7, -1)], [(0, 1), (1, -1), (2, -2), (4, 1), (5, 1), (7, -9), (8, -29), (9, -77), (11, -9), (12, 48), (13, 38), (14, -3), (15, 41), (16, 101), (18, -3), (19, -60), (20, -38), (21, -19), (22, 19), (23, 38), (25, -19), (26, -19)], [(0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (10, 1), (12, 1)]⟩,
  ⟨[(0, 2), (1, -3), (2, -3), (3, 2), (4, -2), (5, 3), (6, 3), (7, -2)], [(0, 8), (1, -8), (2, -16), (4, 8), (5, 8), (7, 99), (8, -61), (9, -179), (10, -38), (11, 42), (12, 99), (13, 19), (14, -81), (15, 62), (16, 143), (18, -81), (19, -81), (20, 19), (21, 19), (22, 19), (23, -19), (24, -38), (25, -38), (26, 19), (27, 19)], [(1, 3), (5, 3)]⟩,
  ⟨[(0, 7), (1, -1), (2, -1), (3, 1)], [(0, 10), (1, -7), (2, -26), (3, 10), (4, 21), (5, 10), (6, -14), (7, 81), (8, -32), (9, -146), (10, 81), (11, 134), (12, 81), (13, -102), (14, -87), (15, 40), (16, 154), (17, -87), (18, -177), (19, -87), (20, 137), (21, -19), (22, 19), (23, 38), (24, -19), (25, -76), (26, -19), (27, 57)], [(0, -1), (2, -1), (3, -1), (5, -1), (6, -1)]⟩,
  ⟨[(0, 3), (2, 1), (4, -6), (5, 9), (6, 9), (7, -9)], [(1, 10), (2, 29), (4, -1), (5, -10), (6, -19), (8, 81), (9, 252), (11, 9), (12, -81), (13, -171), (15, -87), (16, -258), (18, 3), (19, 87), (20, 171), (22, -19), (23, -38), (25, 19), (26, 19), (27, 19)], [(1, 1), (2, -1), (5, -1), (9, -1), (11, -1), (12, -1), (13, -1)]⟩,
  ⟨[(0, 13), (1, -10), (2, -10), (3, 10), (4, -10), (5, 1), (7, -1)], [(0, 1), (1, -10), (2, -29), (4, 1), (5, 10), (6, 18), (7, -9), (8, -5), (9, -62), (10, 57), (11, 48), (12, 24), (13, -10), (14, -3), (15, 11), (16, 68), (17, -57), (18, -60), (19, -30), (20, 22), (21, -19), (22, 19), (23, 38), (25, -19), (26, -19)], [(1, 1), (3, 1), (4, 1), (6, 1), (10, 1)]⟩,
  ⟨[(4, 6), (5, -9), (6, -9), (7, 6)], [(0, 19), (1, -13), (2, -23), (4, 19), (5, 10), (6, -6), (7, 171), (8, -92), (9, -154), (11, 133), (12, 81), (13, -60), (14, -171), (15, 115), (16, 202), (18, -171), (19, -87), (20, 56), (21, -19), (22, 38), (23, 76), (25, -57), (26, -19)], [(1, -1), (5, -1), (8, -1), (12, -1)]⟩
]

def L2_part1 : List (Term 8 28 14 ℤ) := [
  ⟨[(4, 3), (5, -9), (6, -10), (7, 9)], [(0, 1), (1, -10), (2, -29), (4, 1), (5, 10), (6, 18), (7, -9), (8, -81), (9, -252), (11, -9), (12, 81), (13, 180), (14, -3), (15, 87), (16, 258), (18, -3), (19, -87), (20, -168), (21, -19), (22, 19), (23, 38), (25, -19), (26, -19)], [(8, 1), (11, 1), (13, 1)]⟩,
  ⟨[(0, 9), (1, -9), (2, -8), (3, 6)], [(0, 10), (1, -10), (2, -20), (4, 10), (5, 10), (7, 81), (8, -62), (9, -162), (11, 62), (12, 81), (14, -87), (15, 68), (16, 155), (18, -87), (19, -87), (20, 19), (21, -19), (22, 19), (23, 19), (25, -38), (26, -19), (27, 19)], [(1, -4), (2, 1), (3, 1), (5, -1)]⟩,
  ⟨[(0, 3), (1, -9), (2, -10), (3, 9)], [(0, 1), (1, -11), (2, -31), (4, 2), (5, 11), (6, 19), (7, -9), (8, -15), (9, -101), (10, 57), (11, 39), (12, 34), (13, 19), (14, -3), (15, 14), (16, 74), (17, -57), (18, -63), (19, -33), (20, 19), (21, -19), (22, 19), (23, 19), (25, -38), (26, -19), (27, 19)], [(1, -1), (4, -1), (6, -1)]⟩,
  ⟨[(4, 26), (5, -11), (6, -9), (7, 8)], [(0, 10), (1, -10), (2, -20), (4, 10), (5, 10), (7, 62), (8, -81), (9, -181), (11, 62), (12, 81), (13, 38), (14, -87), (15, 87), (16, 174), (18, -87), (19, -87), (21, -38), (22, 19), (23, 19), (25, -38), (26, -19), (27, 38)], [(0, 1), (7, 1)]⟩,
  ⟨[(0, 2), (1, -3), (2, -3), (3, 3), (4, -2), (5, 3), (6, 3), (7, -3)], [(1, 3), (2, 4), (3, 10), (4, 11), (6, -14), (8, 30), (9, 21), (10, 81), (11, 72), (13, -102), (15, -28), (16, -31), (17, -87), (18, -90), (20, 118), (23, -19), (24, -19), (25, -38), (27, 38)], [(1, 3), (2, -3), (5, -3)]⟩
]

def L2_terms : List (Term 8 28 14 ℤ) :=
  L2_part0 ++ L2_part1

theorem L2_slice0 : checkSlice L2_terms 0 ((mmTarget 2 4 7 57 0 (fun _ => [])) 0) = true :=
  checkSlice_of_pack 8388608 L2_terms 0 ((mmTarget 2 4 7 57 0 (fun _ => [])) 0) (by decide +kernel) (by decide +kernel)

theorem L2_slice1 : checkSlice L2_terms 1 ((mmTarget 2 4 7 57 0 (fun _ => [])) 1) = true :=
  checkSlice_of_pack 8388608 L2_terms 1 ((mmTarget 2 4 7 57 0 (fun _ => [])) 1) (by decide +kernel) (by decide +kernel)

theorem L2_slice2 : checkSlice L2_terms 2 ((mmTarget 2 4 7 57 0 (fun _ => [])) 2) = true :=
  checkSlice_of_pack 8388608 L2_terms 2 ((mmTarget 2 4 7 57 0 (fun _ => [])) 2) (by decide +kernel) (by decide +kernel)

theorem L2_slice3 : checkSlice L2_terms 3 ((mmTarget 2 4 7 57 0 (fun _ => [])) 3) = true :=
  checkSlice_of_pack 8388608 L2_terms 3 ((mmTarget 2 4 7 57 0 (fun _ => [])) 3) (by decide +kernel) (by decide +kernel)

theorem L2_slice4 : checkSlice L2_terms 4 ((mmTarget 2 4 7 57 0 (fun _ => [])) 4) = true :=
  checkSlice_of_pack 8388608 L2_terms 4 ((mmTarget 2 4 7 57 0 (fun _ => [])) 4) (by decide +kernel) (by decide +kernel)

theorem L2_slice5 : checkSlice L2_terms 5 ((mmTarget 2 4 7 57 0 (fun _ => [])) 5) = true :=
  checkSlice_of_pack 8388608 L2_terms 5 ((mmTarget 2 4 7 57 0 (fun _ => [])) 5) (by decide +kernel) (by decide +kernel)

theorem L2_slice6 : checkSlice L2_terms 6 ((mmTarget 2 4 7 57 0 (fun _ => [])) 6) = true :=
  checkSlice_of_pack 8388608 L2_terms 6 ((mmTarget 2 4 7 57 0 (fun _ => [])) 6) (by decide +kernel) (by decide +kernel)

theorem L2_slice7 : checkSlice L2_terms 7 ((mmTarget 2 4 7 57 0 (fun _ => [])) 7) = true :=
  checkSlice_of_pack 8388608 L2_terms 7 ((mmTarget 2 4 7 57 0 (fun _ => [])) 7) (by decide +kernel) (by decide +kernel)

theorem L2_checked : check L2_terms (mmTarget 2 4 7 57 0 (fun _ => [])) = true := by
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

theorem L2_length : L2_terms.length = 45 := by
  decide +kernel

theorem L2_rank_le (S : Type) [CommRing S] (hD : IsUnit ((57 : ℤ) : S)) :
    tensorRank (Tensor.matMul 2 4 7 : Tensor _ _ _ S) ≤ 45 :=
  (rank_le_of_check (m := 2) (n := 4) (p := 7) 57 0 (fun _ => []) L2_terms L2_checked S
    (by simp) hD).trans_eq
    L2_length

theorem bound (S : Type) [CommRing S] (hD57 : IsUnit ((57 : ℤ) : S)) :
    tensorRank (Tensor.matMul 2 4 11 : Tensor _ _ _ S) ≤ 71 := by
  have h1 : tensorRank (Tensor.matMul 2 4 4 : Tensor _ _ _ S) ≤ 26 :=
    L1_rank_le S
  have h2 : tensorRank (Tensor.matMul 2 4 7 : Tensor _ _ _ S) ≤ 45 :=
    L2_rank_le S hD57
  have h3 : tensorRank (Tensor.matMul 2 4 11 : Tensor _ _ _ S) ≤ 71 :=
    (rank_add_p 2 4 4 7).trans (Nat.add_le_add h1 h2)
  exact h3

theorem main (R : Type) [Field R] [CharZero R] :
    OpenTanuki.bilinearRank (Catalogue.matrixMultiplication R 2 4 11) ≤ 71 := by
  rw [matrixMultiplication, Phase1.bilinearRank_tensorBilin]
  have hD57 : IsUnit ((57 : ℤ) : R) := isUnit_iff_ne_zero.mpr (by norm_num)
  exact bound R hD57

end MatrixAlgebras.R001417