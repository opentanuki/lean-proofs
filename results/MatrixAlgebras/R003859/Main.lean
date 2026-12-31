import Catalogue.MatrixAlgebras
import Catalogue.RankHelpers.ExplicitMaps
import OpenTanuki.Catalogue.StructuredMatMul
import OpenTanuki.Catalogue.MatMulCycle
import OpenTanuki.Standard.Strassen
import OpenTanuki.Standard.TwoByTwo

/-! The tensor rank of `⟨11, 11, 11⟩` is at most `955`. -/

namespace MatrixAlgebras.R003859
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



/-- The rank of `⟨a + b, n, p⟩` is at most the sum of the ranks of `⟨a, n, p⟩` and `⟨b, n, p⟩`. -/
theorem rank_add_m {S : Type} [CommRing S] (a b n p : ℕ) :
    tensorRank (Tensor.matMul (a + b) n p : Tensor _ _ _ S) ≤
      tensorRank (Tensor.matMul a n p : Tensor _ _ _ S) +
        tensorRank (Tensor.matMul b n p : Tensor _ _ _ S) := by
  rw [← Tensor.tensorRank_matMul_cycle (a + b) n p, ← Tensor.tensorRank_matMul_cycle a n p,
    ← Tensor.tensorRank_matMul_cycle b n p]
  exact tensorRank_matMul_add_right_le n p a b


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

/-! A decomposition of `⟨3, 4, 4⟩` into 38 products with integer coefficients. -/

def L1_part0 : List (Term 12 16 12 ℤ) := [
  ⟨[(1, 1)], [(4, 1), (7, 1), (8, -1)], [(0, 1), (1, -1), (4, 1)]⟩,
  ⟨[(1, 1), (6, 1)], [(6, -1), (8, -1)], [(2, -1), (4, -1)]⟩,
  ⟨[(5, 1), (6, 1), (9, -1)], [(6, -1), (9, 1), (10, 1), (11, 1)], [(5, 1), (10, 1)]⟩,
  ⟨[(1, 1), (5, -1), (7, 1)], [(7, -1), (12, 1)], [(0, 1), (3, -1), (4, 1)]⟩,
  ⟨[(0, -1)], [(0, -1), (3, -1), (8, 1)], [(0, 1), (2, 1), (8, 1)]⟩,
  ⟨[(0, -1), (10, -1)], [(1, 1), (8, 1)], [(1, -1), (8, -1)]⟩,
  ⟨[(0, -1), (8, 1), (11, 1)], [(3, -1), (12, -1)], [(0, -1), (3, 1), (8, -1)]⟩,
  ⟨[(10, -1)], [(1, 1), (9, -1), (11, -1)], [(1, 1), (9, 1), (10, -1)]⟩,
  ⟨[(6, -1)], [(6, -1), (10, 1), (11, 1)], [(2, -1), (5, 1), (6, -1)]⟩,
  ⟨[(9, -1)], [(0, -1), (1, -1), (4, 1), (5, 1), (7, 1), (12, 1)], [(5, -1), (9, -1)]⟩,
  ⟨[(11, 1)], [(3, -1), (13, 1), (15, 1)], [(11, 1)]⟩,
  ⟨[(8, -1), (11, -1)], [(3, -1)], [(0, -1), (3, 1), (6, -1), (7, 1), (8, -1), (10, -1), (11, 1)]⟩,
  ⟨[(5, 1), (7, -1), (9, -1)], [(7, -1), (13, 1)], [(5, -1), (9, -1), (11, 1)]⟩,
  ⟨[(3, -1)], [(11, 1), (12, 1), (15, 1)], [(3, -1)]⟩,
  ⟨[(0, -1), (8, 1), (9, 1)], [(0, -1), (1, -1), (12, 1)], [(8, -1)]⟩,
  ⟨[(4, 1), (8, -1), (11, -1)], [(3, -1), (14, -1)], [(6, 1), (7, -1), (10, 1)]⟩,
  ⟨[(4, 1), (8, -1)], [(1, 1), (2, 1), (14, -1)], [(10, -1)]⟩,
  ⟨[(2, -1), (3, 1), (10, 1)], [(11, 1), (13, -1)], [(1, -1), (9, -1), (11, 1)]⟩,
  ⟨[(0, -1), (1, -1), (2, -1)], [(8, -1)], [(0, 1), (1, -1), (2, -1)]⟩,
  ⟨[(2, -1), (3, 1), (6, 1)], [(11, 1), (14, -1)], [(2, -1), (6, -1), (7, 1)]⟩,
  ⟨[(2, -1), (10, 1)], [(4, 1), (5, 1), (7, 1), (8, -1), (9, -1), (13, -1)], [(1, 1)]⟩,
  ⟨[(0, -2), (2, -1), (6, 1)], [(8, -1), (10, -1), (14, -1)], [(2, 1)]⟩,
  ⟨[(1, 1), (2, 1), (10, -1)], [(4, 1), (5, 1), (7, 1)], [(1, 1)]⟩,
  ⟨[(0, -1), (1, 1), (3, -1), (5, -1), (7, 1), (8, 1), (11, 1)], [(12, 1)], [(0, -1), (3, 1)]⟩,
  ⟨[(4, 1), (9, 1)], [(0, -1), (1, -1), (4, 1), (12, 1)], [(5, -1), (8, 1), (9, -1)]⟩,
  ⟨[(1, 1), (4, -1), (5, -1)], [(4, 1), (6, 1), (12, 1)], [(4, -1)]⟩,
  ⟨[(4, 1)], [(0, -1), (4, 1), (12, 1)], [(4, -1), (5, 1), (8, -1), (9, 1)]⟩,
  ⟨[(2, -1), (3, 1), (5, -1), (7, 1), (9, 1), (10, 1), (11, -1)], [(13, -1)], [(9, 1), (11, -1)]⟩,
  ⟨[(4, 1), (8, -1), (10, -1)], [(1, 1)], [(8, 1), (9, -1), (10, 1)]⟩,
  ⟨[(2, -1), (3, 1)], [(11, 1)], [(1, 1), (2, 1), (3, -1), (6, 1), (7, -1), (9, 1), (11, -1)]⟩,
  ⟨[(0, -1)], [(0, -1), (2, 1), (3, -1), (10, -2), (14, -2)], [(2, -1)]⟩,
  ⟨[(7, -1)], [(7, -1), (14, -1), (15, -1)], [(7, 1)]⟩,
  ⟨[(5, 1), (7, -1)], [(7, -1)], [(0, 1), (3, -1), (4, 1), (5, 1), (7, -1), (9, 1), (11, -1)]⟩,
  ⟨[(4, 1), (5, 1), (6, 1)], [(6, -1)], [(4, 1), (6, -1), (10, -1)]⟩,
  ⟨[(5, 1), (6, 1), (9, -1), (10, -1)], [(9, -1), (10, -1), (11, -1)], [(10, 1)]⟩,
  ⟨[(4, 1)], [(2, -1), (3, -1), (6, 1)], [(6, -1), (10, -1)]⟩,
  ⟨[(2, -1), (3, 1), (4, -1), (6, 1), (7, -1), (8, 1), (11, 1)], [(14, 1)], [(6, -1), (7, 1)]⟩,
  ⟨[(5, 1), (9, -1)], [(5, 1), (6, 1), (9, -1), (10, -1), (11, -1), (13, 1)], [(5, 1)]⟩
]

def L1_terms : List (Term 12 16 12 ℤ) :=
  L1_part0

theorem L1_slice0 : checkSlice L1_terms 0 ((mmTarget 3 4 4 1 0 (fun _ => [])) 0) = true :=
  checkSlice_of_pack 128 L1_terms 0 ((mmTarget 3 4 4 1 0 (fun _ => [])) 0) (by decide +kernel) (by decide +kernel)

theorem L1_slice1 : checkSlice L1_terms 1 ((mmTarget 3 4 4 1 0 (fun _ => [])) 1) = true :=
  checkSlice_of_pack 128 L1_terms 1 ((mmTarget 3 4 4 1 0 (fun _ => [])) 1) (by decide +kernel) (by decide +kernel)

theorem L1_slice2 : checkSlice L1_terms 2 ((mmTarget 3 4 4 1 0 (fun _ => [])) 2) = true :=
  checkSlice_of_pack 128 L1_terms 2 ((mmTarget 3 4 4 1 0 (fun _ => [])) 2) (by decide +kernel) (by decide +kernel)

theorem L1_slice3 : checkSlice L1_terms 3 ((mmTarget 3 4 4 1 0 (fun _ => [])) 3) = true :=
  checkSlice_of_pack 128 L1_terms 3 ((mmTarget 3 4 4 1 0 (fun _ => [])) 3) (by decide +kernel) (by decide +kernel)

theorem L1_slice4 : checkSlice L1_terms 4 ((mmTarget 3 4 4 1 0 (fun _ => [])) 4) = true :=
  checkSlice_of_pack 128 L1_terms 4 ((mmTarget 3 4 4 1 0 (fun _ => [])) 4) (by decide +kernel) (by decide +kernel)

theorem L1_slice5 : checkSlice L1_terms 5 ((mmTarget 3 4 4 1 0 (fun _ => [])) 5) = true :=
  checkSlice_of_pack 128 L1_terms 5 ((mmTarget 3 4 4 1 0 (fun _ => [])) 5) (by decide +kernel) (by decide +kernel)

theorem L1_slice6 : checkSlice L1_terms 6 ((mmTarget 3 4 4 1 0 (fun _ => [])) 6) = true :=
  checkSlice_of_pack 128 L1_terms 6 ((mmTarget 3 4 4 1 0 (fun _ => [])) 6) (by decide +kernel) (by decide +kernel)

theorem L1_slice7 : checkSlice L1_terms 7 ((mmTarget 3 4 4 1 0 (fun _ => [])) 7) = true :=
  checkSlice_of_pack 128 L1_terms 7 ((mmTarget 3 4 4 1 0 (fun _ => [])) 7) (by decide +kernel) (by decide +kernel)

theorem L1_slice8 : checkSlice L1_terms 8 ((mmTarget 3 4 4 1 0 (fun _ => [])) 8) = true :=
  checkSlice_of_pack 128 L1_terms 8 ((mmTarget 3 4 4 1 0 (fun _ => [])) 8) (by decide +kernel) (by decide +kernel)

theorem L1_slice9 : checkSlice L1_terms 9 ((mmTarget 3 4 4 1 0 (fun _ => [])) 9) = true :=
  checkSlice_of_pack 128 L1_terms 9 ((mmTarget 3 4 4 1 0 (fun _ => [])) 9) (by decide +kernel) (by decide +kernel)

theorem L1_slice10 : checkSlice L1_terms 10 ((mmTarget 3 4 4 1 0 (fun _ => [])) 10) = true :=
  checkSlice_of_pack 128 L1_terms 10 ((mmTarget 3 4 4 1 0 (fun _ => [])) 10) (by decide +kernel) (by decide +kernel)

theorem L1_slice11 : checkSlice L1_terms 11 ((mmTarget 3 4 4 1 0 (fun _ => [])) 11) = true :=
  checkSlice_of_pack 128 L1_terms 11 ((mmTarget 3 4 4 1 0 (fun _ => [])) 11) (by decide +kernel) (by decide +kernel)

theorem L1_checked : check L1_terms (mmTarget 3 4 4 1 0 (fun _ => [])) = true := by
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

theorem L1_length : L1_terms.length = 38 := by
  decide +kernel

theorem L1_rank_le (S : Type) [CommRing S] :
    tensorRank (Tensor.matMul 3 4 4 : Tensor _ _ _ S) ≤ 38 :=
  (rank_le_of_check (m := 3) (n := 4) (p := 4) 1 0 (fun _ => []) L1_terms L1_checked S
    (by simp) (by simp)).trans_eq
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

/-! A decomposition of `3` times `⟨3, 7, 5⟩` into 79 products with integer coefficients. -/

def L3_part0 : List (Term 21 35 15 ℤ) := [
  ⟨[(0, 4), (1, -2), (2, -4), (3, -1), (4, -2), (5, -3), (7, -4), (8, 2), (9, 4), (10, 1), (11, 2), (12, 3), (14, -3), (15, 2), (16, 3), (17, 1), (18, 1), (19, 2)], [(14, -1), (29, 1), (31, -1), (32, 1)], [(2, 3), (4, 3)]⟩,
  ⟨[(0, -4), (1, 3), (2, 4), (3, 1), (4, 2), (5, 3), (7, -3), (8, 3), (9, 3), (12, 3)], [(1, 3), (6, 3), (21, 3)], [(1, 1), (2, 1), (6, 1), (7, 1)]⟩,
  ⟨[(7, 1), (8, -1), (9, -1), (11, -1), (12, -1), (14, -4), (15, 3), (16, 4), (17, 1), (18, 2), (19, 3)], [(1, 1), (2, -1), (6, 1), (7, -1), (11, -1), (12, 1), (13, -1), (14, -1), (21, 1), (22, -1), (26, 1), (27, -1), (28, 1), (29, 1)], [(2, 3), (7, 3), (13, -3)]⟩,
  ⟨[(7, 1), (9, 2), (10, 2), (11, -2), (12, 3), (14, -4), (15, 3), (16, 4), (17, 1), (18, 2), (19, 3)], [(11, -1), (12, 1), (13, -1), (14, -1), (26, 1), (27, -1), (28, 1), (29, 1)], [(2, -3), (7, -3)]⟩,
  ⟨[(7, 1), (8, -1), (9, -1), (12, -1), (14, -2), (15, 2), (16, 3), (17, 1), (19, 3)], [(1, 1), (2, -1), (11, 1), (12, -1), (16, 1), (17, -1), (21, 1), (22, -1), (26, -1), (27, 1)], [(11, -3)]⟩,
  ⟨[(14, -4), (15, 3), (16, 4), (17, 1), (18, 2), (19, 3)], [(2, -3), (7, -2), (9, -1), (17, -1), (19, 1), (22, -4), (24, 1)], [(2, -1), (7, -1), (12, -1)]⟩,
  ⟨[(7, -1), (8, 1), (9, 2), (10, 1), (12, 2)], [(1, -1), (2, 1), (11, -4), (12, 4), (13, -3), (14, -3), (26, 3), (27, -3), (28, 3), (29, 3)], [(6, -3)]⟩,
  ⟨[(0, 3), (1, -2), (2, -3), (3, -1), (4, -1), (5, -2), (6, -1), (7, -3), (8, 5), (9, 3), (10, 4), (11, 1), (12, 1), (13, 1), (14, 2), (15, -2), (16, -2), (17, -2), (19, -2), (20, -2)], [(5, -2), (10, -2), (15, 3), (20, 4), (30, 2)], [(0, 1), (5, 1)]⟩,
  ⟨[(0, 3), (1, -2), (2, -3), (3, -1), (4, -1), (5, -2), (6, -1), (7, -3), (8, 2), (9, 3), (10, 1), (11, 1), (12, 1), (13, 1), (14, -1), (15, 1), (16, 1), (17, 1), (19, 1), (20, 1)], [(5, -1), (10, 2), (20, 2), (25, -3), (30, 1)], [(0, 1), (5, 1)]⟩,
  ⟨[(0, 3), (1, -3), (2, -3), (5, -3), (7, -3), (8, 3), (9, 3), (12, 3), (14, -7), (15, 6), (16, 7), (17, 1), (18, 2), (19, 6)], [(7, 1), (9, -1), (17, -1), (19, 1), (22, -1), (24, 1)], [(11, 1), (12, 1)]⟩,
  ⟨[(0, 1), (2, -1), (4, -1), (5, -1), (7, -4), (8, 2), (9, 4), (10, 1), (11, 2), (12, 3)], [(1, 1), (2, -1), (6, 1), (7, -1), (11, 1), (12, -1), (14, -1), (26, -1), (27, 1), (29, 1), (31, -1), (32, 1)], [(2, -3), (4, -3), (6, -3), (7, -3), (8, 3), (9, -3)]⟩,
  ⟨[(20, 3)], [(0, -1), (5, -1), (10, -1), (15, 1), (20, -1), (25, 1), (30, -1), (33, 1), (34, 1)], [(10, -1)]⟩,
  ⟨[(0, 4), (1, -3), (2, -4), (3, -1), (4, -2), (5, -3), (7, -4), (8, 3), (9, 4), (10, 1), (11, 2), (12, 3)], [(2, 1), (12, 4), (14, -3), (27, -3), (29, 3)], [(6, 1), (7, 1)]⟩,
  ⟨[(7, -1), (8, 1), (9, 1), (11, 1), (12, 1), (14, -1), (16, 1), (19, 1)], [(1, 1), (2, -1), (3, 1), (4, 1), (6, 1), (7, -1), (8, 1), (9, 1), (11, -1), (12, 1), (13, -1), (14, -1), (21, 1), (22, -1), (23, 1), (24, 1), (26, 1), (27, -1), (28, 1), (29, 1)], [(13, -3)]⟩,
  ⟨[(0, -4), (1, 3), (2, 4), (3, 1), (4, 2), (5, 3), (7, 1), (9, 2), (10, 2), (11, -2), (12, 3)], [(2, 1), (11, -3), (12, 4), (13, -3), (14, -3), (26, 3), (27, -3), (28, 3), (29, 3)], [(2, 1), (6, 1), (7, 1)]⟩,
  ⟨[(0, 2), (1, -2), (2, -3), (3, -1), (5, -3), (7, -1), (8, 1), (9, 1), (12, 1)], [(11, -1), (13, -1), (16, 1), (18, 1), (26, 1), (28, 1)], [(1, -3)]⟩,
  ⟨[(7, -2), (8, 1), (9, 2), (11, 1), (12, 2)], [(1, 1), (2, -1), (6, 1), (7, -1), (8, 1), (9, 1), (11, 1), (12, -1), (26, -1), (27, 1), (28, -1), (29, -1), (31, 1), (32, -1), (33, 1), (34, 1)], [(8, -3)]⟩,
  ⟨[(7, -3), (8, 3), (9, 3), (12, 3), (14, -4), (15, 3), (16, 4), (17, 1), (18, 2), (19, 3)], [(1, -3), (6, -3), (7, 1), (9, -1), (17, -1), (19, 1), (21, -3), (22, -1), (24, 1)], [(2, 1), (7, 1), (11, -1)]⟩,
  ⟨[(0, -1), (2, -2), (3, -2), (4, 2), (5, -3), (7, 1), (9, 2), (10, 2), (11, -2), (12, 3), (14, -3), (15, 3), (16, 6), (17, 3), (19, 6)], [(2, 1), (12, 1)], [(2, -1)]⟩,
  ⟨[(0, -1), (2, 1), (4, 1), (5, 1), (7, -1), (8, 1), (9, 1), (12, 1)], [(1, -3), (6, -3), (8, -3), (11, -3), (18, 3), (23, 3), (26, 3)], [(1, 1), (2, 1), (4, 1), (6, 1), (7, 1), (8, -1), (9, 1)]⟩,
  ⟨[(2, 1), (5, 1), (7, -1), (8, 1), (9, 1), (11, 1), (12, 1)], [(1, -1), (3, -1), (11, -2), (13, -2), (16, 1), (18, 1), (26, 1), (28, 1), (31, 1), (33, 1)], [(3, -3), (4, 3), (8, -3), (9, 3)]⟩,
  ⟨[(9, 1), (12, 1), (13, 1)], [(0, 3), (10, 3)], [(4, 1), (5, 1), (8, 1), (10, 1), (14, 1)]⟩,
  ⟨[(14, 1), (15, -1), (16, -1), (18, -1), (19, -1), (20, 1)], [(0, 3), (5, 3), (20, 3)], [(0, -1), (3, -1), (4, 1), (10, -1), (13, -1), (14, 1)]⟩,
  ⟨[(0, 3), (1, -2), (2, -3), (3, -1), (4, -1), (5, -2), (6, -1), (7, -3), (8, 2), (9, 3), (10, 1), (11, 1), (12, 2), (13, 1)], [(10, -3), (25, 3)], [(0, 2), (2, 1), (4, 1), (5, 1), (10, 1), (12, 1), (14, 1)]⟩,
  ⟨[(0, 1), (1, -1), (2, -1), (4, -1), (5, -1), (7, -1), (8, 1), (9, 1), (11, 1), (12, 1)], [(0, 1), (1, -1), (5, 1), (6, -1), (8, -1), (11, 1), (13, 2), (18, 1), (20, 1), (21, -1), (26, -1), (28, -2)], [(3, 3), (4, -3), (13, 3), (14, -3)]⟩,
  ⟨[(0, 2), (1, -1), (2, -2), (4, -1), (5, -2), (6, -1), (7, -2), (8, 1), (9, 2), (11, 1), (12, 2), (13, 1), (14, -2), (15, 1), (16, 2), (18, 1), (19, 2)], [(0, 1), (10, 1), (15, 1), (20, 1), (25, -1), (31, 1), (32, -1), (33, 1), (34, 1)], [(4, -3), (10, -3), (14, -3)]⟩,
  ⟨[(0, 1), (2, -1), (4, -1), (5, -1), (13, 1)], [(5, 3), (15, -3), (20, -3), (31, 3)], [(0, 1), (6, 1), (7, 1), (8, -1), (9, 1)]⟩,
  ⟨[(7, -1), (8, 1), (9, 1), (12, 1)], [(1, 3), (6, 2), (8, -1), (16, 1), (18, 1), (21, 4), (23, 1)], [(1, -3), (6, -3), (11, -3)]⟩,
  ⟨[(7, -1), (8, 1), (9, 1), (10, 1), (12, 1), (14, -2), (15, 1), (16, 2), (18, 1), (19, 1)], [(13, -1), (14, -1), (18, 1), (19, 1), (28, 1), (29, 1)], [(11, 3), (13, -3)]⟩,
  ⟨[(14, -1), (15, 1), (16, 2), (17, 1), (19, 2)], [(1, 1), (2, -1), (13, -1), (14, -1), (16, 2), (17, -2), (18, 1), (19, 1), (21, 1), (22, -1), (28, 1), (29, 1)], [(2, -3), (12, -3)]⟩,
  ⟨[(7, 1), (9, -1), (11, -1), (12, -1), (13, 1)], [(5, -3), (15, 3), (20, 3)], [(2, -1), (4, -1), (5, -1), (6, 1), (8, -1), (10, -1), (12, -1), (14, -1)]⟩,
  ⟨[(0, 1), (1, -1), (2, -1), (4, -1), (5, -1), (7, -1), (8, 1), (9, 1), (11, 1), (12, 1), (14, 3), (15, -2), (16, -3), (17, -1), (18, -1), (19, -2)], [(2, -1), (7, -1), (12, 1), (14, -1), (22, -1), (27, -1), (29, 1)], [(2, 3), (4, 3), (13, -3), (14, 3)]⟩,
  ⟨[(0, 3), (1, -2), (2, -3), (3, -1), (4, -1), (5, -2), (6, -1), (7, -3), (8, 2), (9, 3), (10, 1), (11, 1), (12, 2), (13, 1), (14, -3), (15, 2), (16, 3), (17, 1), (18, 1), (19, 2)], [(10, -3), (25, 3), (31, -3), (32, 3)], [(2, -1), (4, -1), (10, -1), (12, -1), (14, -1)]⟩,
  ⟨[(7, -1), (8, 1), (9, 1), (11, 1), (12, 1), (16, 1), (19, 1)], [(1, 1), (3, 1), (4, 1), (9, 1), (11, 2), (13, 2), (16, -1), (18, -1), (24, 1), (26, -1), (28, -1), (31, -1), (33, -1)], [(4, 3), (9, 3), (13, 3)]⟩,
  ⟨[(9, 1), (12, 1), (13, 1), (16, -1), (19, -1)], [(0, -1), (10, -1), (31, 1), (32, -1), (33, 1), (34, 1)], [(4, 3), (9, 3), (10, 3), (14, 3)]⟩,
  ⟨[(0, -1), (2, 1), (4, 1), (5, 1), (7, -1), (8, 1), (9, 1), (10, 1), (12, 1)], [(8, -3), (18, 3), (23, 3), (31, -3)], [(1, -1), (2, -1), (3, 1), (4, -1), (6, -1), (7, -1), (8, 1), (9, -1)]⟩,
  ⟨[(0, 1), (1, -1), (2, -1), (3, -1), (5, -1), (7, -1), (8, 1), (9, 1), (10, 1), (12, 1), (14, -3), (15, 2), (16, 3), (17, 1), (18, 1), (19, 2)], [(1, 1), (6, 1), (11, -1), (13, -1), (14, -1), (18, 1), (19, 1), (21, 1), (26, 1), (28, 1), (29, 1)], [(2, -3), (4, -3), (11, -3), (12, -3), (13, 3), (14, -3)]⟩,
  ⟨[(14, -1), (15, 1), (16, 1), (17, 1), (19, 1), (20, 1)], [(10, -3), (15, 3), (25, 3)], [(0, 2), (1, -1), (2, -1), (3, 1), (4, -1), (5, 1), (10, 1), (11, -1), (12, -1), (13, 1), (14, -1)]⟩,
  ⟨[(7, -1), (8, 1), (9, 1), (10, 1), (12, 1), (16, 1), (19, 1)], [(1, -1), (2, 1), (11, -2), (12, 2), (13, -1), (14, -1), (16, 1), (17, -1), (18, 1), (19, 1), (26, 1), (27, -1), (28, 1), (29, 1)], [(4, 3), (9, 3), (11, -3), (13, 3)]⟩,
  ⟨[(7, -1), (9, 1), (12, 1), (13, 1)], [(0, 3), (20, 3)], [(0, -1), (5, -1)]⟩
]

def L3_part1 : List (Term 21 35 15 ℤ) := [
  ⟨[(7, -2), (8, 1), (9, 1), (11, 1), (12, 1), (16, 1), (19, 1)], [(3, -1), (4, -1), (13, -1), (14, -1), (31, 1), (32, -1), (33, 1), (34, 1)], [(4, 3), (9, 3)]⟩,
  ⟨[(0, -1), (1, 1), (2, 1), (4, 1), (5, 1), (7, 1), (8, -1), (9, -1), (11, -1), (12, -1), (14, 1), (15, -1), (16, -1), (18, -1), (19, -1), (20, 1)], [(0, 3), (5, 3), (20, 3), (31, 3), (33, 3)], [(0, 1), (3, 1), (4, -1), (13, 1), (14, -1)]⟩,
  ⟨[(0, 2), (1, -1), (2, -2), (4, -1), (5, -2), (6, -1), (7, -2), (8, 1), (9, 1), (11, 1), (12, 1), (14, -2), (15, 1), (16, 3), (18, 1), (19, 3), (20, 1)], [(31, 1), (32, -1), (33, 1), (34, 1)], [(10, 3), (14, 3)]⟩,
  ⟨[(0, -1), (1, 1), (4, 1), (6, -1), (7, 1), (8, -1), (9, -1), (11, -1), (12, -1), (14, 1), (15, -1), (16, -1), (18, -1), (19, -1), (20, 1)], [(31, 3), (33, 3)], [(0, -1), (3, -1), (4, 1)]⟩,
  ⟨[(7, -1), (8, 1), (9, 1), (10, 1), (12, 1), (14, -1), (16, 1), (18, 1), (19, 1)], [(2, -1), (8, -1), (12, -2), (17, 1), (18, 1), (23, 1), (27, 1), (31, -1)], [(2, 3), (4, 3), (7, 3), (9, 3), (11, -3), (13, 3)]⟩,
  ⟨[(0, -2), (1, 1), (2, 2), (4, 1), (5, 1), (7, -1), (8, 1), (9, 1), (10, 1), (12, 1)], [(1, 1), (6, 1), (11, -1), (21, 1), (26, 1)], [(1, -3), (3, 3)]⟩,
  ⟨[(0, 1), (1, -1), (2, -1), (3, -1), (5, -1), (7, -1), (8, 1), (9, 1), (10, 1), (12, 1), (14, -1), (15, 1), (16, 1), (17, 1), (19, 1), (20, 1)], [(10, -3), (15, 3), (25, 3), (31, 3)], [(0, -1), (1, 1), (2, 1), (3, -1), (4, 1), (11, 1), (12, 1), (13, -1), (14, 1)]⟩,
  ⟨[(7, 4), (8, -2), (9, -4), (10, -1), (11, -2), (12, -3), (14, -1), (16, 1), (18, 1), (19, 1)], [(1, 1), (2, -1), (6, 1), (7, -1), (11, 1), (12, -1), (26, -1), (27, 1), (31, -1), (32, 1)], [(2, -3), (4, -3), (7, -3), (9, -3)]⟩,
  ⟨[(7, -3), (8, 3), (9, 3), (10, 3), (12, 3)], [(1, -1), (8, -1), (11, -2), (16, 1), (18, 1), (23, 1), (26, 1), (31, -1)], [(1, 1), (3, -1), (6, 1), (8, -1), (11, 1), (13, -1)]⟩,
  ⟨[(7, -1), (8, 1), (9, 1), (11, 1), (12, 1)], [(1, -1), (8, 1), (11, -2), (13, -2), (16, 1), (18, 1), (23, 1), (26, 1), (28, 1), (31, 1), (33, 1)], [(3, 3), (8, 3), (13, 3)]⟩,
  ⟨[(1, -1), (3, -1), (4, 1), (6, -1), (7, -1), (8, 1), (9, 1), (10, 1), (12, 1), (14, -1), (15, 1), (16, 1), (17, 1), (19, 1), (20, 1)], [(31, 3)], [(0, 1), (1, -1), (2, -1), (3, 1), (4, -1)]⟩,
  ⟨[(2, -1), (5, -1), (9, 1), (12, 1)], [(0, -1), (2, -1), (7, -1), (9, 1), (10, -1), (12, -1), (27, 1), (29, -1), (31, 1), (32, -1), (33, 1), (34, 1)], [(8, 3), (9, -3)]⟩,
  ⟨[(14, -3), (15, 2), (16, 3), (17, 1), (18, 1), (19, 2)], [(1, 1), (2, -1), (6, 1), (7, -1), (10, -1), (11, -1), (12, 1), (13, -1), (14, -1), (18, 1), (19, 1), (21, 1), (22, -1), (25, 1), (26, 1), (27, -1), (28, 1), (29, 1)], [(2, 3), (4, 3), (12, 3), (14, 3)]⟩,
  ⟨[(0, 2), (1, -1), (2, -2), (4, -1), (5, -2), (6, -1), (7, -2), (8, 1), (9, 2), (11, 1), (12, 2), (13, 1)], [(0, -1), (10, -1), (15, -1), (20, -1), (25, 1)], [(0, -3), (4, -3), (10, -3), (14, -3)]⟩,
  ⟨[(0, 1), (1, -1), (2, -1), (3, -1), (5, -1), (7, -1), (8, 1), (9, 1), (10, 1), (12, 1)], [(1, 1), (6, 1), (10, 1), (11, -1), (13, -1), (15, -1), (18, 1), (21, 1), (25, -1), (26, 1), (28, 1)], [(1, 3), (2, 3), (3, -3), (4, 3), (11, 3), (12, 3), (13, -3), (14, 3)]⟩,
  ⟨[(0, 1), (1, -1), (2, -1), (4, -1), (5, -1), (7, -1), (8, 1), (9, 1), (11, 1), (12, 1), (14, -2), (15, 1), (16, 2), (18, 1), (19, 2)], [(1, 1), (2, -1), (4, 1), (6, 1), (7, -1), (8, 1), (9, 1), (11, -1), (12, 1), (13, -2), (14, -1), (18, -1), (21, 1), (22, -1), (24, 1), (26, 1), (27, -1), (28, 2), (29, 1)], [(4, -3), (13, 3), (14, -3)]⟩,
  ⟨[(2, 1), (5, 1), (7, -1), (8, 1), (9, 1), (10, 1), (12, 1)], [(1, -1), (11, -2), (13, -1), (16, 1), (18, 1), (26, 1), (28, 1)], [(1, -3), (3, 3), (4, -3), (8, 3), (9, -3)]⟩,
  ⟨[(0, 1), (1, -1), (2, -1), (4, -1), (5, -1), (7, -1), (8, 1), (9, 1), (11, 1), (12, 1), (14, -1), (15, 1), (16, 2), (18, 1), (19, 2)], [(4, 1), (9, 1), (24, 1), (31, -1), (33, -1)], [(13, -3), (14, 3)]⟩,
  ⟨[(0, -1), (2, 1), (5, 1), (7, -1), (8, 1), (9, 1), (11, 1), (12, 1)], [(3, -1), (13, -1), (18, -1), (23, -1), (28, 1)], [(3, 3)]⟩,
  ⟨[(0, 4), (1, -3), (2, -4), (3, -1), (4, -2), (5, -3), (7, -1), (8, 1), (9, 1), (11, 1), (12, 1)], [(1, 1), (6, 1), (11, -1), (13, -1), (21, 1), (26, 1), (28, 1)], [(2, 3), (3, 3), (6, 3), (7, 3)]⟩,
  ⟨[(14, -3), (16, 3), (18, 3), (19, 3)], [(2, 1), (5, 1), (9, -1), (12, 2), (15, -1), (17, -1), (19, 1), (20, -1), (24, 1), (27, -1), (31, 1)], [(2, 1), (4, 1), (7, 1), (9, 1), (12, 1), (14, 1)]⟩,
  ⟨[(2, 3), (5, 3), (13, 3)], [(0, -1), (10, -1), (31, 1), (33, 1)], [(0, -1), (8, 1), (9, -1)]⟩,
  ⟨[(0, -3), (1, 2), (2, 3), (3, 1), (4, 1), (5, 2), (6, 1), (7, 4), (8, -5), (9, -4), (10, -3), (11, -2), (12, -2), (14, -1), (15, 1), (16, 1), (17, 1), (19, 1), (20, 1)], [(5, -1), (10, -1), (15, 1), (20, 2), (30, 1)], [(0, 3), (5, 3)]⟩,
  ⟨[(0, 3), (1, -2), (2, -3), (3, -1), (4, -1), (5, -2), (6, -1), (7, -4), (8, 2), (9, 4), (10, 1), (11, 2), (12, 3), (14, -2), (15, 2), (16, 2), (17, 1), (19, 1), (20, 1)], [(31, -3), (32, 3)], [(10, 1), (12, 1), (14, 1)]⟩,
  ⟨[(7, -1), (8, 1), (9, 1), (11, 1), (12, 1)], [(10, -1), (20, 2), (30, 1)], [(0, 3), (5, 3)]⟩,
  ⟨[(0, 1), (1, -1), (2, -1), (5, -1), (7, -1), (8, 1), (9, 1), (12, 1), (14, 1), (15, -1), (16, -2), (17, -1), (19, -2)], [(1, 1), (2, -1), (12, -1), (13, -1), (16, 2), (17, -1), (18, 1), (21, 1), (22, -1), (27, 1), (28, 1)], [(2, -3), (11, -3), (12, -3)]⟩,
  ⟨[(0, 1), (1, -1), (2, -1), (5, -1), (7, -1), (8, 1), (9, 1), (12, 1), (14, -2), (15, 1), (16, 2), (18, 1), (19, 2)], [(2, 1), (7, 1), (9, -1), (12, 1), (19, 1), (24, 1), (27, -1)], [(4, 3), (11, -3), (12, -3)]⟩,
  ⟨[(0, 1), (2, -1), (4, -1), (5, -1), (7, -1), (9, 1), (11, 1), (12, 1)], [(2, -1), (5, -1), (7, -1), (12, -1), (14, -1), (15, 1), (20, 1), (27, 1), (29, 1), (31, -1), (32, 1)], [(6, 3), (7, 3), (8, -3), (9, 3)]⟩,
  ⟨[(0, 1), (1, -1), (2, -1), (5, -1), (7, -1), (8, 1), (9, 1), (12, 1)], [(1, 1), (13, -1), (16, 2), (18, 1), (21, 1), (28, 1)], [(1, 3), (2, 3), (11, 3), (12, 3)]⟩,
  ⟨[(2, 1), (5, 1), (7, -2), (8, 1), (9, 1), (11, 1), (12, 1)], [(2, -1), (3, -1), (7, -1), (9, 1), (12, -1), (13, -1), (27, 1), (29, -1), (31, 1), (32, -1), (33, 1), (34, 1)], [(4, -3), (8, 3), (9, -3)]⟩,
  ⟨[(14, -2), (15, 1), (16, 2), (18, 1), (19, 2)], [(0, -1), (1, -1), (2, 1), (6, -1), (7, 1), (8, -1), (9, -1), (10, -1), (11, 1), (12, -1), (13, 2), (14, 2), (15, -1), (18, 1), (19, 1), (20, -1), (21, -1), (22, 1), (25, 1), (26, -1), (27, 1), (28, -2), (29, -2)], [(4, -3), (14, -3)]⟩,
  ⟨[(0, 1), (1, -1), (2, -1), (3, -1), (5, -1), (7, -1), (8, 1), (9, 1), (10, 1), (12, 1), (14, -2), (15, 1), (16, 2), (17, 1), (18, 1), (19, 2)], [(2, -1), (12, -2), (17, 1), (27, 1), (31, -1)], [(11, 3), (12, 3), (13, -3), (14, 3)]⟩,
  ⟨[(6, -1), (13, 1)], [(0, -1), (15, -1), (20, -1), (30, -1), (33, 1)], [(0, 3)]⟩,
  ⟨[(0, 1), (1, -1), (2, -1), (3, -1), (5, -1), (7, -1), (8, 1), (9, 1), (10, 1), (12, 1), (14, -1), (15, 1), (16, 2), (17, 1), (19, 2)], [(2, 1), (12, 2), (14, -1), (17, -1), (19, 1), (27, -1), (29, 1)], [(2, 3), (11, 3), (12, 3), (13, -3), (14, 3)]⟩,
  ⟨[(16, 3), (19, 3)], [(0, 1), (2, 1), (9, 1), (10, 1), (12, 2), (14, -2), (17, -1), (19, 1), (24, 1), (27, -1), (29, 1), (31, -1), (33, -1)], [(4, -1), (9, -1), (14, -1)]⟩,
  ⟨[(7, -1), (8, 1), (9, 1), (12, 1), (14, -1), (16, 1), (18, 1), (19, 1)], [(1, -1), (2, 1), (6, -1), (7, 1), (8, -1), (9, -1), (11, -1), (12, 1), (18, 1), (19, 1), (23, 1), (24, 1), (26, 1), (27, -1)], [(2, -3), (4, -3), (7, -3), (9, -3), (11, 3)]⟩,
  ⟨[(7, -3), (8, 2), (9, 3), (10, 1), (11, 1), (12, 2)], [(1, 1), (2, -1), (6, 1), (7, -1), (11, 1), (12, -1), (13, -1), (14, -1), (26, -1), (27, 1), (28, 1), (29, 1), (31, -1), (32, 1)], [(6, 3), (8, -3)]⟩,
  ⟨[(0, 2), (1, -1), (2, -1), (4, -1), (5, -1), (7, -2), (8, 1), (9, 1), (11, 1), (12, 1), (14, -2), (15, 1), (16, 2), (18, 1), (19, 2)], [(2, -1), (4, 1), (7, -1), (9, 1), (12, -1), (14, 1), (27, 1), (29, -1), (31, 1), (32, -1), (33, 1), (34, 1)], [(4, 3)]⟩,
  ⟨[(7, 1), (9, -1), (11, -1), (12, -1), (13, 1), (14, -1), (16, 1), (18, 1), (19, 1)], [(5, -3), (15, 3), (20, 3), (31, -3), (32, 3)], [(2, 1), (4, 1), (7, 1), (9, 1), (10, 1), (12, 1), (14, 1)]⟩
]

def L3_terms : List (Term 21 35 15 ℤ) :=
  L3_part0 ++ L3_part1

theorem L3_slice0 : checkSlice L3_terms 0 ((mmTarget 3 7 5 3 0 (fun _ => [])) 0) = true :=
  checkSlice_of_pack 16384 L3_terms 0 ((mmTarget 3 7 5 3 0 (fun _ => [])) 0) (by decide +kernel) (by decide +kernel)

theorem L3_slice1 : checkSlice L3_terms 1 ((mmTarget 3 7 5 3 0 (fun _ => [])) 1) = true :=
  checkSlice_of_pack 16384 L3_terms 1 ((mmTarget 3 7 5 3 0 (fun _ => [])) 1) (by decide +kernel) (by decide +kernel)

theorem L3_slice2 : checkSlice L3_terms 2 ((mmTarget 3 7 5 3 0 (fun _ => [])) 2) = true :=
  checkSlice_of_pack 16384 L3_terms 2 ((mmTarget 3 7 5 3 0 (fun _ => [])) 2) (by decide +kernel) (by decide +kernel)

theorem L3_slice3 : checkSlice L3_terms 3 ((mmTarget 3 7 5 3 0 (fun _ => [])) 3) = true :=
  checkSlice_of_pack 16384 L3_terms 3 ((mmTarget 3 7 5 3 0 (fun _ => [])) 3) (by decide +kernel) (by decide +kernel)

theorem L3_slice4 : checkSlice L3_terms 4 ((mmTarget 3 7 5 3 0 (fun _ => [])) 4) = true :=
  checkSlice_of_pack 16384 L3_terms 4 ((mmTarget 3 7 5 3 0 (fun _ => [])) 4) (by decide +kernel) (by decide +kernel)

theorem L3_slice5 : checkSlice L3_terms 5 ((mmTarget 3 7 5 3 0 (fun _ => [])) 5) = true :=
  checkSlice_of_pack 16384 L3_terms 5 ((mmTarget 3 7 5 3 0 (fun _ => [])) 5) (by decide +kernel) (by decide +kernel)

theorem L3_slice6 : checkSlice L3_terms 6 ((mmTarget 3 7 5 3 0 (fun _ => [])) 6) = true :=
  checkSlice_of_pack 16384 L3_terms 6 ((mmTarget 3 7 5 3 0 (fun _ => [])) 6) (by decide +kernel) (by decide +kernel)

theorem L3_slice7 : checkSlice L3_terms 7 ((mmTarget 3 7 5 3 0 (fun _ => [])) 7) = true :=
  checkSlice_of_pack 16384 L3_terms 7 ((mmTarget 3 7 5 3 0 (fun _ => [])) 7) (by decide +kernel) (by decide +kernel)

theorem L3_slice8 : checkSlice L3_terms 8 ((mmTarget 3 7 5 3 0 (fun _ => [])) 8) = true :=
  checkSlice_of_pack 16384 L3_terms 8 ((mmTarget 3 7 5 3 0 (fun _ => [])) 8) (by decide +kernel) (by decide +kernel)

theorem L3_slice9 : checkSlice L3_terms 9 ((mmTarget 3 7 5 3 0 (fun _ => [])) 9) = true :=
  checkSlice_of_pack 16384 L3_terms 9 ((mmTarget 3 7 5 3 0 (fun _ => [])) 9) (by decide +kernel) (by decide +kernel)

theorem L3_slice10 : checkSlice L3_terms 10 ((mmTarget 3 7 5 3 0 (fun _ => [])) 10) = true :=
  checkSlice_of_pack 16384 L3_terms 10 ((mmTarget 3 7 5 3 0 (fun _ => [])) 10) (by decide +kernel) (by decide +kernel)

theorem L3_slice11 : checkSlice L3_terms 11 ((mmTarget 3 7 5 3 0 (fun _ => [])) 11) = true :=
  checkSlice_of_pack 16384 L3_terms 11 ((mmTarget 3 7 5 3 0 (fun _ => [])) 11) (by decide +kernel) (by decide +kernel)

theorem L3_slice12 : checkSlice L3_terms 12 ((mmTarget 3 7 5 3 0 (fun _ => [])) 12) = true :=
  checkSlice_of_pack 16384 L3_terms 12 ((mmTarget 3 7 5 3 0 (fun _ => [])) 12) (by decide +kernel) (by decide +kernel)

theorem L3_slice13 : checkSlice L3_terms 13 ((mmTarget 3 7 5 3 0 (fun _ => [])) 13) = true :=
  checkSlice_of_pack 16384 L3_terms 13 ((mmTarget 3 7 5 3 0 (fun _ => [])) 13) (by decide +kernel) (by decide +kernel)

theorem L3_slice14 : checkSlice L3_terms 14 ((mmTarget 3 7 5 3 0 (fun _ => [])) 14) = true :=
  checkSlice_of_pack 16384 L3_terms 14 ((mmTarget 3 7 5 3 0 (fun _ => [])) 14) (by decide +kernel) (by decide +kernel)

theorem L3_slice15 : checkSlice L3_terms 15 ((mmTarget 3 7 5 3 0 (fun _ => [])) 15) = true :=
  checkSlice_of_pack 16384 L3_terms 15 ((mmTarget 3 7 5 3 0 (fun _ => [])) 15) (by decide +kernel) (by decide +kernel)

theorem L3_slice16 : checkSlice L3_terms 16 ((mmTarget 3 7 5 3 0 (fun _ => [])) 16) = true :=
  checkSlice_of_pack 16384 L3_terms 16 ((mmTarget 3 7 5 3 0 (fun _ => [])) 16) (by decide +kernel) (by decide +kernel)

theorem L3_slice17 : checkSlice L3_terms 17 ((mmTarget 3 7 5 3 0 (fun _ => [])) 17) = true :=
  checkSlice_of_pack 16384 L3_terms 17 ((mmTarget 3 7 5 3 0 (fun _ => [])) 17) (by decide +kernel) (by decide +kernel)

theorem L3_slice18 : checkSlice L3_terms 18 ((mmTarget 3 7 5 3 0 (fun _ => [])) 18) = true :=
  checkSlice_of_pack 16384 L3_terms 18 ((mmTarget 3 7 5 3 0 (fun _ => [])) 18) (by decide +kernel) (by decide +kernel)

theorem L3_slice19 : checkSlice L3_terms 19 ((mmTarget 3 7 5 3 0 (fun _ => [])) 19) = true :=
  checkSlice_of_pack 16384 L3_terms 19 ((mmTarget 3 7 5 3 0 (fun _ => [])) 19) (by decide +kernel) (by decide +kernel)

theorem L3_slice20 : checkSlice L3_terms 20 ((mmTarget 3 7 5 3 0 (fun _ => [])) 20) = true :=
  checkSlice_of_pack 16384 L3_terms 20 ((mmTarget 3 7 5 3 0 (fun _ => [])) 20) (by decide +kernel) (by decide +kernel)

theorem L3_checked : check L3_terms (mmTarget 3 7 5 3 0 (fun _ => [])) = true := by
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
  · exact L3_slice18
  · exact L3_slice19
  · exact L3_slice20

theorem L3_length : L3_terms.length = 79 := by
  decide +kernel

theorem L3_rank_le (S : Type) [CommRing S] (hD : IsUnit ((3 : ℤ) : S)) :
    tensorRank (Tensor.matMul 3 7 5 : Tensor _ _ _ S) ≤ 79 :=
  (rank_le_of_check (m := 3) (n := 7) (p := 5) 3 0 (fun _ => []) L3_terms L3_checked S
    (by simp) hD).trans_eq
    L3_length

/-! A decomposition of `64` times `⟨3, 3, 6⟩` into 40 products with integer coefficients. -/

def L4_part0 : List (Term 9 18 18 ℤ) := [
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

def L4_terms : List (Term 9 18 18 ℤ) :=
  L4_part0

theorem L4_slice0 : checkSlice L4_terms 0 ((mmTarget 3 3 6 64 0 (fun _ => [])) 0) = true :=
  checkSlice_of_pack 131072 L4_terms 0 ((mmTarget 3 3 6 64 0 (fun _ => [])) 0) (by decide +kernel) (by decide +kernel)

theorem L4_slice1 : checkSlice L4_terms 1 ((mmTarget 3 3 6 64 0 (fun _ => [])) 1) = true :=
  checkSlice_of_pack 131072 L4_terms 1 ((mmTarget 3 3 6 64 0 (fun _ => [])) 1) (by decide +kernel) (by decide +kernel)

theorem L4_slice2 : checkSlice L4_terms 2 ((mmTarget 3 3 6 64 0 (fun _ => [])) 2) = true :=
  checkSlice_of_pack 131072 L4_terms 2 ((mmTarget 3 3 6 64 0 (fun _ => [])) 2) (by decide +kernel) (by decide +kernel)

theorem L4_slice3 : checkSlice L4_terms 3 ((mmTarget 3 3 6 64 0 (fun _ => [])) 3) = true :=
  checkSlice_of_pack 131072 L4_terms 3 ((mmTarget 3 3 6 64 0 (fun _ => [])) 3) (by decide +kernel) (by decide +kernel)

theorem L4_slice4 : checkSlice L4_terms 4 ((mmTarget 3 3 6 64 0 (fun _ => [])) 4) = true :=
  checkSlice_of_pack 131072 L4_terms 4 ((mmTarget 3 3 6 64 0 (fun _ => [])) 4) (by decide +kernel) (by decide +kernel)

theorem L4_slice5 : checkSlice L4_terms 5 ((mmTarget 3 3 6 64 0 (fun _ => [])) 5) = true :=
  checkSlice_of_pack 131072 L4_terms 5 ((mmTarget 3 3 6 64 0 (fun _ => [])) 5) (by decide +kernel) (by decide +kernel)

theorem L4_slice6 : checkSlice L4_terms 6 ((mmTarget 3 3 6 64 0 (fun _ => [])) 6) = true :=
  checkSlice_of_pack 131072 L4_terms 6 ((mmTarget 3 3 6 64 0 (fun _ => [])) 6) (by decide +kernel) (by decide +kernel)

theorem L4_slice7 : checkSlice L4_terms 7 ((mmTarget 3 3 6 64 0 (fun _ => [])) 7) = true :=
  checkSlice_of_pack 131072 L4_terms 7 ((mmTarget 3 3 6 64 0 (fun _ => [])) 7) (by decide +kernel) (by decide +kernel)

theorem L4_slice8 : checkSlice L4_terms 8 ((mmTarget 3 3 6 64 0 (fun _ => [])) 8) = true :=
  checkSlice_of_pack 131072 L4_terms 8 ((mmTarget 3 3 6 64 0 (fun _ => [])) 8) (by decide +kernel) (by decide +kernel)

theorem L4_checked : check L4_terms (mmTarget 3 3 6 64 0 (fun _ => [])) = true := by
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

theorem L4_length : L4_terms.length = 40 := by
  decide +kernel

theorem L4_rank_le (S : Type) [CommRing S] (hD : IsUnit ((64 : ℤ) : S)) :
    tensorRank (Tensor.matMul 3 3 6 : Tensor _ _ _ S) ≤ 40 :=
  (rank_le_of_check (m := 3) (n := 3) (p := 6) 64 0 (fun _ => []) L4_terms L4_checked S
    (by simp) hD).trans_eq
    L4_length

/-! A decomposition of `2` times `⟨3, 4, 6⟩` into 54 products with integer coefficients. -/

def L5_part0 : List (Term 12 24 18 ℤ) := [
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

def L5_part1 : List (Term 12 24 18 ℤ) := [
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

def L5_terms : List (Term 12 24 18 ℤ) :=
  L5_part0 ++ L5_part1

theorem L5_slice0 : checkSlice L5_terms 0 ((mmTarget 3 4 6 2 0 (fun _ => [])) 0) = true :=
  checkSlice_of_pack 1024 L5_terms 0 ((mmTarget 3 4 6 2 0 (fun _ => [])) 0) (by decide +kernel) (by decide +kernel)

theorem L5_slice1 : checkSlice L5_terms 1 ((mmTarget 3 4 6 2 0 (fun _ => [])) 1) = true :=
  checkSlice_of_pack 1024 L5_terms 1 ((mmTarget 3 4 6 2 0 (fun _ => [])) 1) (by decide +kernel) (by decide +kernel)

theorem L5_slice2 : checkSlice L5_terms 2 ((mmTarget 3 4 6 2 0 (fun _ => [])) 2) = true :=
  checkSlice_of_pack 1024 L5_terms 2 ((mmTarget 3 4 6 2 0 (fun _ => [])) 2) (by decide +kernel) (by decide +kernel)

theorem L5_slice3 : checkSlice L5_terms 3 ((mmTarget 3 4 6 2 0 (fun _ => [])) 3) = true :=
  checkSlice_of_pack 1024 L5_terms 3 ((mmTarget 3 4 6 2 0 (fun _ => [])) 3) (by decide +kernel) (by decide +kernel)

theorem L5_slice4 : checkSlice L5_terms 4 ((mmTarget 3 4 6 2 0 (fun _ => [])) 4) = true :=
  checkSlice_of_pack 1024 L5_terms 4 ((mmTarget 3 4 6 2 0 (fun _ => [])) 4) (by decide +kernel) (by decide +kernel)

theorem L5_slice5 : checkSlice L5_terms 5 ((mmTarget 3 4 6 2 0 (fun _ => [])) 5) = true :=
  checkSlice_of_pack 1024 L5_terms 5 ((mmTarget 3 4 6 2 0 (fun _ => [])) 5) (by decide +kernel) (by decide +kernel)

theorem L5_slice6 : checkSlice L5_terms 6 ((mmTarget 3 4 6 2 0 (fun _ => [])) 6) = true :=
  checkSlice_of_pack 1024 L5_terms 6 ((mmTarget 3 4 6 2 0 (fun _ => [])) 6) (by decide +kernel) (by decide +kernel)

theorem L5_slice7 : checkSlice L5_terms 7 ((mmTarget 3 4 6 2 0 (fun _ => [])) 7) = true :=
  checkSlice_of_pack 1024 L5_terms 7 ((mmTarget 3 4 6 2 0 (fun _ => [])) 7) (by decide +kernel) (by decide +kernel)

theorem L5_slice8 : checkSlice L5_terms 8 ((mmTarget 3 4 6 2 0 (fun _ => [])) 8) = true :=
  checkSlice_of_pack 1024 L5_terms 8 ((mmTarget 3 4 6 2 0 (fun _ => [])) 8) (by decide +kernel) (by decide +kernel)

theorem L5_slice9 : checkSlice L5_terms 9 ((mmTarget 3 4 6 2 0 (fun _ => [])) 9) = true :=
  checkSlice_of_pack 1024 L5_terms 9 ((mmTarget 3 4 6 2 0 (fun _ => [])) 9) (by decide +kernel) (by decide +kernel)

theorem L5_slice10 : checkSlice L5_terms 10 ((mmTarget 3 4 6 2 0 (fun _ => [])) 10) = true :=
  checkSlice_of_pack 1024 L5_terms 10 ((mmTarget 3 4 6 2 0 (fun _ => [])) 10) (by decide +kernel) (by decide +kernel)

theorem L5_slice11 : checkSlice L5_terms 11 ((mmTarget 3 4 6 2 0 (fun _ => [])) 11) = true :=
  checkSlice_of_pack 1024 L5_terms 11 ((mmTarget 3 4 6 2 0 (fun _ => [])) 11) (by decide +kernel) (by decide +kernel)

theorem L5_checked : check L5_terms (mmTarget 3 4 6 2 0 (fun _ => [])) = true := by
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
  · exact L5_slice9
  · exact L5_slice10
  · exact L5_slice11

theorem L5_length : L5_terms.length = 54 := by
  decide +kernel

theorem L5_rank_le (S : Type) [CommRing S] (hD : IsUnit ((2 : ℤ) : S)) :
    tensorRank (Tensor.matMul 3 4 6 : Tensor _ _ _ S) ≤ 54 :=
  (rank_le_of_check (m := 3) (n := 4) (p := 6) 2 0 (fun _ => []) L5_terms L5_checked S
    (by simp) hD).trans_eq
    L5_length

/-! A decomposition of `784485` times `⟨8, 3, 4⟩` into 73 products with integer coefficients. -/

def L6_part0 : List (Term 24 12 32 ℤ) := [
  ⟨[(0, -6), (1, -8), (2, -6), (6, 6), (7, 8), (8, 6), (9, -3), (10, -4), (11, -3), (12, 9), (13, 9), (14, 6), (18, -3), (19, -3), (20, -2), (21, 3), (22, 3), (23, 2)], [(1, 784485), (3, -784485), (6, -784485), (7, 784485), (9, -784485), (10, 784485)], [(3, -1), (7, -1), (11, -1), (12, 3), (15, -1), (16, -3), (18, 1), (19, 1), (20, 19), (21, -1), (22, -8), (23, -9), (24, -31), (25, 1), (26, 12), (27, 11), (28, -19), (29, 1), (30, 8), (31, 7)]⟩,
  ⟨[(0, -3), (1, -1), (6, 3), (7, 1), (10, 1), (11, 1)], [(1, 784485), (2, -784485), (9, -784485), (10, 784485)], [(2, 1), (6, 1), (10, 1), (14, 1), (22, 1), (26, 1), (30, 1)]⟩,
  ⟨[(0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (16, 1), (22, 1)], [(0, -522990), (1, -1307475), (5, 784485), (8, 784485), (9, 784485)], [(0, 1), (4, 1), (8, 1), (20, 1), (21, 1), (22, 1), (23, 1)]⟩,
  ⟨[(0, -16), (1, -9), (2, -16), (6, 16), (7, 9), (8, 16), (9, -15), (10, -15), (11, -15), (12, 73), (13, 45), (14, 45), (18, -13), (19, -6), (20, -6), (21, 7)], [(2, 1170), (3, -1170), (10, -1755), (11, 1755)], [(0, -144), (3, 105), (4, 72), (7, 33), (8, 72), (11, 33), (12, 432), (15, -144), (18, 57), (20, 333), (21, 99), (22, -320), (23, 69), (24, -234), (25, -270), (26, 248), (27, -102), (28, -405), (29, -99), (30, 248), (31, 69)]⟩,
  ⟨[(0, -6), (1, -8), (2, -6), (6, 6), (7, 8), (8, 6), (9, -3), (10, -4), (11, -3), (12, 9), (13, 8), (14, 5), (18, -3), (19, -3), (20, -2), (21, 3), (22, 3), (23, 2)], [(1, -261495), (3, 261495), (4, -87165), (5, 174330), (7, -261495), (8, 87165), (9, 87165)], [(18, 3), (19, 3), (20, -21), (21, 9), (22, -8), (23, -8), (24, 39), (25, -18), (26, 8), (27, 8), (28, 21), (29, -9), (30, 8), (31, 8)]⟩,
  ⟨[(0, 3), (1, 39), (2, 8), (3, 3), (4, 3), (5, 2), (6, 3), (7, -33), (8, -4), (10, 9), (11, 3), (13, 24), (19, 9), (22, -18)], [(1, 348660), (3, -261495), (5, -348660), (6, 261495), (10, -261495), (11, 261495)], [(3, -1), (7, -1), (11, -1), (20, 1), (21, -1), (22, -1), (23, -3), (24, -1), (25, 1), (26, 1), (27, 1), (28, -1), (29, 1), (30, 1), (31, 1)]⟩,
  ⟨[(0, 3), (1, 34), (2, 3), (3, 3), (4, 4), (5, 3), (6, 3), (7, -26), (8, 3), (10, 6), (13, 36), (14, 12), (19, 6), (20, -3), (22, -15), (23, 3)], [(1, 348660), (3, -261495), (5, -348660), (7, 261495)], [(3, 1), (7, 1), (11, 1), (23, 2)]⟩,
  ⟨[(1, -10), (7, 10), (10, -2), (12, 9), (14, 5), (18, -3), (19, -6), (20, -2), (21, 3), (22, 9), (23, 2)], [(0, -9685), (1, 19370), (3, -29055), (4, 9685), (5, -19370), (7, 29055)], [(20, -3), (21, -21), (22, -28), (23, -28), (24, 21), (25, 21), (26, 28), (27, 28), (28, 3), (29, 21), (30, 28), (31, 28)]⟩,
  ⟨[(0, -3), (1, -4), (2, -3), (6, -3), (7, -4), (8, -3), (15, 3), (16, 4), (17, 3), (21, 3), (22, 4), (23, 3)], [(0, -58110), (1, -58110), (8, 87165), (9, 87165)], [(20, 24), (21, -12), (22, -16), (23, -16), (24, -6), (25, 3), (26, 4), (27, 4), (28, -6), (29, 3), (30, 4), (31, 4)]⟩,
  ⟨[(0, 3), (1, 3), (2, 4), (3, -3), (4, -2), (5, -2), (6, -6), (7, -7), (8, -6), (9, 3), (10, 3), (11, 3), (12, 3), (13, 3), (14, 3), (15, 3), (16, 3), (17, 2), (21, 3), (22, 3), (23, 2)], [(0, 87165), (1, 174330)], [(0, 1), (4, -2), (8, 1), (20, 2)]⟩,
  ⟨[(0, -87165), (1, -87165), (6, 87165), (7, 87165), (9, 87165), (10, 87165), (11, 87165)], [(1, -3), (2, 3), (4, 3), (5, 3), (6, -9), (7, 9), (8, -4), (9, -1), (10, 9), (11, -12)], [(0, -6), (4, 3), (6, 6), (8, 3), (10, 3), (12, 18), (14, 9), (20, 21), (21, -3), (22, 3), (23, -4), (24, -24), (25, 3), (27, 4), (28, -24), (29, 3), (31, 4)]⟩,
  ⟨[(0, 3), (1, 3), (2, 4), (3, -3), (4, -2), (5, -2), (7, -1), (8, -2), (9, 3), (10, 3), (11, 3)], [(1, -116220), (2, 87165)], [(2, 1), (6, -2), (10, 1), (22, 2)]⟩,
  ⟨[(0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 2), (8, 1)], [(1, 784485), (2, -522990), (5, -261495), (9, -784485), (10, 784485)], [(0, -2), (1, 2), (2, 3), (3, 3), (4, 1), (5, -1), (8, 1), (9, -1), (12, 6), (13, -6), (14, -6), (15, -6), (20, 2), (21, -2), (28, -3), (29, 3), (30, 3), (31, 3)]⟩,
  ⟨[(0, -6), (1, -5), (2, -6), (6, 6), (7, 5), (8, 6), (9, -3), (10, -3), (11, -3), (12, 9), (13, 9), (14, 9), (18, -3), (19, -3), (20, -3), (21, 3), (22, 3), (23, 3)], [(1, 87165), (2, 174330), (3, -261495), (5, -261495), (7, 261495), (9, 261495), (10, -261495)], [(0, -6), (3, -1), (4, 3), (7, -4), (8, 3), (11, -4), (12, 18), (15, -6), (20, 30), (21, -12), (22, -16), (23, -24), (24, -42), (25, 21), (26, 28), (27, 28), (28, -33), (29, 12), (30, 16), (31, 19)]⟩,
  ⟨[(0, 11), (1, 11), (2, 11), (6, -17), (7, -17), (8, -17), (9, 1), (10, 1), (11, 1), (12, 25), (13, 25), (14, 25), (15, 3), (16, 3), (17, 3), (18, 3), (19, 3), (20, 3), (21, -6), (22, -6), (23, -6)], [(0, -13410), (1, 26820), (3, -40230), (8, 20115), (9, -40230), (11, 60345)], [(0, 42), (3, 12), (4, -21), (7, -12), (8, -21), (12, -126), (15, -24), (20, -147), (21, 21), (22, 49), (23, 33), (24, 168), (25, -21), (26, -28), (28, 168), (29, -21), (30, -28)]⟩,
  ⟨[(0, -31), (1, -31), (2, -20), (6, 25), (7, 25), (8, 16), (9, -5), (10, -5), (11, -3), (12, -15), (13, -15), (14, -10), (15, 3), (16, 3), (17, 2), (18, -12), (19, -12), (20, -8), (21, 24), (22, 24), (23, 16)], [(0, -1), (1, 2), (3, -3), (8, 1), (9, -2), (11, 3)], [(12, -784485), (16, 784485), (20, -4706910), (24, 7844850), (28, 4706910)]⟩,
  ⟨[(0, 3), (1, 3), (2, 8), (3, 3), (4, 6), (5, 2), (6, 3), (8, -4), (11, 3)], [(5, 1045980), (6, -784485), (9, -1045980), (10, 784485)], [(12, 1), (13, -1), (14, -1), (15, -1), (16, -1), (17, 1), (18, 1), (19, 1), (20, 6), (21, -6), (22, -6), (23, -6), (24, -10), (25, 10), (26, 10), (27, 10), (28, -6), (29, 6), (30, 6), (31, 6)]⟩,
  ⟨[(0, 33), (1, 33), (2, 32), (4, -1), (5, -1), (6, -33), (7, -32), (8, -31), (9, 6), (10, 6), (11, 6), (12, 24), (13, 24), (14, 24), (18, 9), (19, 9), (20, 9), (21, -18), (22, -18), (23, -18)], [(1, 116220), (2, 174330), (3, -261495), (10, -261495), (11, 261495)], [(0, 6), (3, -2), (4, -3), (7, 1), (8, -3), (11, 1), (12, -18), (15, 6), (20, -21), (21, 3), (22, 3), (23, 9), (24, 24), (25, -3), (26, -3), (27, -10), (28, 24), (29, -3), (30, -3), (31, -10)]⟩,
  ⟨[(0, -36), (1, -108), (2, -36), (6, 36), (7, 108), (8, 36), (9, -18), (10, -36), (11, -18), (12, 48), (14, 32), (18, 27), (19, 9), (20, 18), (21, -27), (22, 9), (23, -18)], [(6, -29055), (7, 29055), (10, 29055), (11, -29055)], [(3, 11), (7, 14), (11, 11), (12, -9), (15, 3), (16, 9), (20, -42), (23, 19), (24, 78), (28, 42), (31, 3)]⟩,
  ⟨[(0, 6), (1, 8), (2, 6), (6, -6), (7, -8), (8, -6), (9, 3), (10, 4), (11, 3), (12, 3), (13, 4), (14, 3)], [(4, -87165), (5, -87165), (8, 87165), (9, 87165)], [(16, -18), (17, 9), (18, 12), (19, 12), (20, 102), (21, -51), (22, -68), (23, -68), (24, -156), (25, 78), (26, 104), (27, 104), (28, -102), (29, 51), (30, 68), (31, 68)]⟩,
  ⟨[(4, -87165), (7, 87165)], [(1, 4), (5, -3)], [(4, -6), (5, 6), (6, 6), (7, 6), (8, -3), (9, 3), (10, 3), (11, 3), (12, -9), (13, 9), (14, 9), (15, 9), (20, -10), (21, 10), (22, 10), (23, 10), (24, 4), (25, -4), (26, -4), (27, -4), (28, 4), (29, -4), (30, -4), (31, -4)]⟩,
  ⟨[(0, -3), (1, -3), (2, -2), (4, 1), (5, 1), (6, 3), (7, 2), (8, 1)], [(1, 145275), (2, -174330), (9, -261495), (10, 261495)], [(0, -12), (1, 6), (2, 5), (3, 8), (4, 6), (5, -3), (6, -1), (7, -4), (8, 6), (9, -3), (10, -4), (11, -4), (12, 36), (13, -18), (14, -18), (15, -24), (20, 36), (21, -18), (22, -20), (23, -24), (24, -42), (25, 21), (26, 21), (27, 28), (28, -42), (29, 21), (30, 21), (31, 28)]⟩,
  ⟨[(0, 33), (1, 21), (2, 20), (6, -33), (7, -21), (8, -20), (9, 6), (10, 3), (11, 3), (12, 24), (13, 16), (14, 16), (18, 9), (19, 6), (20, 6), (21, -18), (22, -12), (23, -12)], [(2, 261495), (3, -261495), (10, -261495), (11, 261495)], [(20, 6), (21, -3), (22, -3), (23, -4), (24, -6), (25, 3), (26, 3), (27, 4), (28, -6), (29, 3), (30, 3), (31, 4)]⟩,
  ⟨[(0, 126), (1, 129), (2, 126), (6, -258), (7, -255), (8, -208), (9, 27), (10, 27), (11, 27), (12, 45), (13, 45), (14, 45), (15, 66), (16, 63), (17, 41), (18, 36), (19, 36), (20, 36), (21, 3), (23, -22)], [(0, -9685), (1, -9685), (2, 87165), (3, -87165), (4, 29055), (5, 29055), (6, -87165), (7, 87165), (8, -29055), (9, -29055)], [(20, -6), (21, 3), (22, 7), (23, 4), (24, 6), (25, -3), (26, -4), (27, -4), (28, 6), (29, -3), (30, -4), (31, -4)]⟩,
  ⟨[(0, 3), (1, 5), (2, 8), (3, 3), (4, 2), (5, 2), (6, 3), (7, -1), (8, -4), (10, 3), (11, 3)], [(1, -348660), (2, 261495), (5, 348660), (6, -261495)], [(2, 1), (6, 1), (10, 1), (22, 2)]⟩,
  ⟨[(0, -3), (1, -4), (2, -3), (6, 3), (7, 4), (8, 3)], [(1, -174330), (2, 174330), (9, 261495), (10, -261495)], [(0, -12), (1, 6), (2, 8), (3, 8), (4, 6), (5, -3), (6, -4), (7, -4), (8, 6), (9, -3), (10, -4), (11, -4), (12, 36), (13, -18), (14, -24), (15, -24), (20, 36), (21, -18), (22, -24), (23, -24), (24, -42), (25, 21), (26, 28), (27, 28), (28, -42), (29, 21), (30, 28), (31, 28)]⟩,
  ⟨[(0, 54), (1, 25), (2, 54), (6, -54), (7, -43), (8, -54), (9, 27), (10, 23), (11, 27), (12, -63), (13, -45), (14, -35), (16, 9), (18, 21), (19, 6), (20, 14), (21, -21), (22, 9), (23, -14)], [(0, -9685), (1, 19370), (3, -29055), (4, 9685), (5, -19370), (7, 29055)], [(20, 15), (21, -3), (22, -4), (23, -4), (24, -24), (25, 3), (26, 4), (27, 4), (28, -15), (29, 3), (30, 4), (31, 4)]⟩,
  ⟨[(0, -39), (1, -39), (2, -26), (6, 33), (7, 33), (8, 22), (9, -9), (10, -9), (11, -6), (12, -15), (13, -15), (14, -10), (15, 3), (16, 3), (17, 2), (18, -12), (19, -12), (20, -8), (21, 24), (22, 24), (23, 16)], [(4, 1), (5, 1), (6, -3), (7, 3), (8, -1), (9, -1), (10, 3), (11, -3)], [(12, -784485), (16, 784485), (20, -4968405), (24, 8106345), (28, 4968405)]⟩,
  ⟨[(0, 6), (1, 6), (2, 6), (4, 1), (6, -6), (7, -7), (8, -6), (9, 3), (10, 3), (11, 3), (12, 3), (13, 3), (14, 3)], [(1, 29055), (4, 87165), (5, 87165), (8, -87165), (9, -87165)], [(0, -3), (4, 6), (8, -3), (16, -9), (17, 9), (18, 12), (19, 12), (20, 45), (21, -51), (22, -68), (23, -68), (24, -78), (25, 78), (26, 104), (27, 104), (28, -51), (29, 51), (30, 68), (31, 68)]⟩,
  ⟨[(0, -6), (1, -5), (2, -6), (6, 6), (7, 5), (8, 6), (9, -3), (10, -3), (11, -3), (12, 12), (13, 8), (14, 8), (18, -3), (19, -2), (20, -2), (21, 3), (22, 2), (23, 2)], [(2, 1), (3, -1), (6, -3), (7, 3), (10, 3), (11, -3)], [(18, 261495), (22, -1481805), (26, 2266290), (30, 1481805)]⟩,
  ⟨[(0, 2), (1, 2), (2, 2), (6, -2), (7, -2), (8, -2), (9, 1), (10, 1), (11, 1)], [(4, -261495), (5, 522990), (7, -784485), (8, 348660), (9, -697320), (11, 1045980)], [(6, 6), (7, 6), (10, 3), (11, 3), (14, 9), (15, 9), (22, 10), (23, 10), (26, -4), (27, -4), (30, -4), (31, -4)]⟩,
  ⟨[(0, -3), (1, -1), (6, -3), (7, -5), (8, -4), (10, 1), (11, 1), (13, 1), (14, 1), (15, 3), (16, 3), (17, 2), (21, 3), (22, 3), (23, 2)], [(0, -784485), (1, -784485), (8, 784485), (9, 784485)], [(0, 1), (4, 1), (8, 1), (16, 1), (20, -5), (24, 11), (28, 7)]⟩,
  ⟨[(0, -3), (1, -3), (2, -2), (4, 1), (5, 1), (6, -3), (7, -4), (8, -3), (15, 3), (16, 3), (17, 2), (21, 3), (22, 3), (23, 2)], [(0, -58110), (1, -29055), (8, 87165), (9, 87165)], [(0, -9), (3, 3), (4, 9), (7, -3), (12, 18), (15, -6), (20, 3), (21, 9), (22, 9), (23, 5), (24, -21), (27, 7), (28, -21), (31, 7)]⟩,
  ⟨[(3, -3), (4, -4), (5, -3), (6, 3), (7, 4), (8, 3)], [(1, 29055)], [(0, -6), (1, 3), (2, 4), (3, 4), (4, 12), (5, -6), (6, -8), (7, -8), (8, -6), (9, 3), (10, 4), (11, 4), (20, -12), (21, 6), (22, 8), (23, 8)]⟩,
  ⟨[(0, -30), (1, -30), (2, -30), (3, 3), (4, 4), (5, 3), (6, 27), (7, 26), (8, 27), (9, -6), (10, -6), (11, -6), (12, -36), (13, -36), (14, -32), (18, -6), (19, -6), (20, -7), (21, 15), (22, 15), (23, 16)], [(1, 116220), (3, -87165)], [(3, 1), (7, -2), (11, 1), (23, 2)]⟩,
  ⟨[(12, 3), (13, 3), (14, 3), (18, -1), (19, -1), (20, -1), (21, 1), (22, 1), (23, 1)], [(1, -261495), (3, 261495), (5, 784485), (7, -784485), (9, -784485), (11, 784485)], [(0, -6), (3, -1), (4, 3), (7, -4), (8, 3), (11, -4), (12, 18), (15, -6), (20, 21), (21, -3), (22, -7), (23, -15), (24, -24), (25, 3), (26, 4), (27, 4), (28, -24), (29, 3), (30, 4), (31, 7)]⟩,
  ⟨[(0, 3), (1, 3), (2, 2), (3, 3), (4, 6), (5, 4), (6, 3)], [(1, 52299), (9, -52299)], [(0, -4), (1, 4), (2, 4), (3, 4), (4, -10), (5, 10), (6, 10), (7, 10), (8, -7), (9, 7), (10, 7), (11, 7), (12, -13), (13, 13), (14, 13), (15, 13), (20, -14), (21, 14), (22, 14), (23, 14)]⟩,
  ⟨[(0, -3), (1, -17), (2, -16), (6, 3), (7, 15), (8, 14), (10, -3), (11, -3), (13, -5), (14, -5), (16, 1), (17, 1), (19, -4), (20, -4), (22, 8), (23, 8)], [(0, 87165), (1, 87165), (2, -261495), (3, 261495), (4, -87165), (5, -87165), (6, 261495), (7, -261495)], [(20, 6), (21, -3), (22, -4), (23, -4), (24, -6), (25, 3), (26, 4), (27, 4), (28, -6), (29, 3), (30, 4), (31, 4)]⟩,
  ⟨[(0, -1), (1, -1), (2, -2), (3, -1), (4, -2), (5, -2), (6, -1), (8, -1), (17, 1), (23, 1)], [(0, -522990), (1, -1045980), (8, 784485), (9, 1568970)], [(20, -1), (21, 1), (22, 1), (23, 1)]⟩,
  ⟨[(6, -58110), (7, -58110), (8, -38740), (15, 29055), (16, 29055), (17, 19370), (21, 29055), (22, 29055), (23, 19370)], [(0, 16), (1, 16), (2, -198), (3, 198), (4, -75), (5, -75), (6, 225), (7, -225), (8, 84), (9, 84), (10, -27), (11, 27)], [(20, -6), (21, 3), (22, 7), (23, 4), (24, 6), (25, -3), (26, -4), (27, -4), (28, 6), (29, -3), (30, -4), (31, -4)]⟩
]

def L6_part1 : List (Term 24 12 32 ℤ) := [
  ⟨[(0, 3), (1, 3), (2, 8), (3, 3), (4, 6), (5, 2), (6, 3), (8, -4), (11, 3), (14, 3)], [(4, -87165), (5, -174330), (8, 87165), (9, 174330)], [(16, -3), (17, 3), (18, 3), (19, 3), (20, 20), (21, -20), (22, -20), (23, -20), (24, -32), (25, 32), (26, 32), (27, 32), (28, -20), (29, 20), (30, 20), (31, 20)]⟩,
  ⟨[(0, -33), (1, -33), (2, -32), (4, 1), (5, 1), (6, 27), (7, 26), (8, 27), (9, -6), (10, -6), (11, -6), (12, -24), (13, -24), (14, -24), (15, 3), (16, 3), (17, 2), (18, -9), (19, -9), (20, -9), (21, 21), (22, 21), (23, 20)], [(0, 58110), (1, -232440), (3, 261495), (8, -87165), (9, 174330), (11, -261495)], [(0, -6), (3, 3), (4, 3), (7, -3), (8, 3), (12, 18), (15, -6), (20, 18), (23, -4), (24, -21), (27, 7), (28, -21), (31, 7)]⟩,
  ⟨[(0, 3), (1, 4), (2, 3), (3, 3), (4, 4), (5, 3), (6, 3), (7, 4), (8, 3)], [(1, -87165), (5, 87165)], [(0, -6), (1, 3), (2, 4), (3, 4), (4, -6), (5, 3), (6, 4), (7, 4), (8, -6), (9, 3), (10, 4), (11, 4), (20, -12), (21, 6), (22, 8), (23, 8)]⟩,
  ⟨[(0, 9), (1, 9), (2, 6), (6, -3), (7, -3), (8, -2), (9, 3), (10, 3), (11, 2), (12, -9), (13, -9), (14, -6), (15, -3), (16, -3), (17, -2), (18, 3), (19, 3), (20, 2), (21, -6), (22, -6), (23, -4)], [(1, -784485), (3, 784485), (9, 784485), (11, -784485)], [(3, 1), (7, 1), (11, 1), (12, -3), (15, 1), (16, 3), (20, -18), (23, 1), (24, 30), (27, 1), (28, 18), (31, 1)]⟩,
  ⟨[(0, -3), (1, -3), (2, 28), (3, -3), (4, -6), (5, -5), (6, -3), (8, -29), (11, 6), (14, 24), (20, 9), (23, -18)], [(1, 348660), (3, -261495), (9, -348660), (11, 261495)], [(20, 1), (21, -1), (22, -1), (23, -1), (24, -1), (25, 1), (26, 1), (27, 1), (28, -1), (29, 1), (30, 1), (31, 1)]⟩,
  ⟨[(0, -6), (1, -5), (2, -6), (6, 6), (7, 5), (8, 6), (9, -3), (10, -3), (11, -3), (12, 9), (13, 6), (14, 6), (18, -3), (19, -2), (20, -2), (21, 3), (22, 2), (23, 2)], [(2, -261495), (3, 261495), (6, 261495), (7, -261495)], [(18, 3), (20, 6), (21, -3), (22, -24), (23, -4), (24, -6), (25, 3), (26, 36), (27, 4), (28, -6), (29, 3), (30, 24), (31, 4)]⟩,
  ⟨[(0, -3), (1, -3), (2, -2), (3, -3), (4, -6), (5, -9), (6, -3), (8, 5)], [(1, -52299), (9, 52299)], [(0, -1), (1, 1), (2, 1), (3, 1), (4, 5), (5, -5), (6, -5), (7, -5), (8, 2), (9, -2), (10, -2), (11, -2), (12, 8), (13, -8), (14, -8), (15, -8), (20, 9), (21, -9), (22, -9), (23, -9), (24, -5), (25, 5), (26, 5), (27, 5), (28, -5), (29, 5), (30, 5), (31, 5)]⟩,
  ⟨[(0, -42), (1, -43), (2, -42), (6, 36), (7, 37), (8, 36), (9, -9), (10, -9), (11, -9), (12, -15), (13, -15), (14, -15), (15, 3), (16, 3), (17, 3), (18, -12), (19, -12), (20, -12), (21, 24), (22, 24), (23, 24)], [(0, -87165), (1, 87165), (2, 87165), (3, -261495), (4, 87165), (5, 87165), (6, -261495), (7, 261495), (9, -261495), (10, 261495)], [(0, -6), (4, 3), (8, 3), (12, 18), (20, 21), (21, -3), (22, -4), (23, -4), (24, -24), (25, 3), (26, 4), (27, 4), (28, -24), (29, 3), (30, 4), (31, 4)]⟩,
  ⟨[(12, 87165), (13, 87165), (14, 58110)], [(6, -1), (7, 1), (10, 1), (11, -1)], [(3, -469), (7, -565), (11, -469), (12, 369), (15, -123), (16, -369), (19, 27), (20, 1713), (23, -965), (24, -3189), (27, 231), (28, -1713), (31, 27)]⟩,
  ⟨[(0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 1), (8, 1), (14, 4), (20, -1), (23, 1)], [(1, -1045980), (3, 784485), (5, 3137940), (7, -2353455), (9, -3137940), (11, 2353455)], [(20, 1), (21, -1), (22, -1), (23, -1), (24, -2), (25, 2), (26, 2), (27, 2), (28, -1), (29, 1), (30, 1), (31, 1)]⟩,
  ⟨[(0, -295), (1, -287), (2, -295), (6, 295), (7, 287), (8, 295), (9, -81), (10, -81), (11, -81), (12, -23), (13, -55), (14, -55), (18, -100), (19, -92), (20, -92), (21, 157), (22, 149), (23, 149)], [(2, 1170), (3, -1170), (10, -1755), (11, 1755)], [(0, 126), (3, -36), (4, -63), (7, 27), (8, -63), (11, 27), (12, -378), (15, 126), (18, 6), (20, -459), (21, 81), (22, 131), (23, 219), (24, 540), (25, -99), (26, -68), (27, -246), (28, 522), (29, -81), (30, -68), (31, -228)]⟩,
  ⟨[(0, 3), (1, 5), (2, 8), (3, 3), (4, 2), (5, 2), (6, 3), (7, -7), (8, -4), (10, 3), (11, 3), (13, 3), (14, 3), (16, 3), (22, 3)], [(0, 261495), (1, 522990), (4, -261495), (5, -522990)], [(0, 1), (4, 1), (8, 1), (20, 2)]⟩,
  ⟨[(0, -261495), (1, -261495), (2, -174330), (6, 261495), (7, 261495), (8, 174330)], [(4, -3), (5, -3), (6, 9), (7, -9), (8, 4), (9, 4), (10, -12), (11, 12)], [(6, 6), (10, 3), (14, 9), (22, 10), (26, -4), (30, -4)]⟩,
  ⟨[(0, -6), (1, -6), (2, -6), (4, -1), (6, 6), (7, 7), (8, 6), (9, -3), (10, -3), (11, -3), (12, 9), (13, 9), (14, 5), (18, -3), (19, -3), (20, -2), (21, 3), (22, 3), (23, 2)], [(1, 116220), (3, -87165), (4, 87165), (5, -174330), (7, 261495), (8, -87165), (9, 174330), (11, -261495)], [(18, 3), (19, 3), (20, -9), (21, 9), (22, -8), (23, -8), (24, 18), (25, -18), (26, 8), (27, 8), (28, 9), (29, -9), (30, 8), (31, 8)]⟩,
  ⟨[(0, 6), (1, 5), (2, 6), (6, -6), (7, -5), (8, -6), (9, 3), (10, 3), (11, 3)], [(1, 87165), (2, -87165), (5, -261495), (6, 261495), (9, 261495), (10, -261495)], [(0, -6), (2, 1), (4, 3), (6, 4), (8, 3), (10, 4), (12, 18), (14, 6), (20, 21), (21, -3), (22, 4), (23, -4), (24, -24), (25, 3), (26, 4), (27, 4), (28, -24), (29, 3), (30, 1), (31, 4)]⟩,
  ⟨[(0, 6), (1, 8), (2, 6), (6, -6), (7, -8), (8, -6), (9, 3), (10, 4), (11, 3)], [(5, 261495), (6, -261495), (9, -261495), (10, 261495)], [(12, 9), (13, -9), (14, -12), (15, -12), (16, -9), (17, 9), (18, 12), (19, 12), (20, 57), (21, -57), (22, -76), (23, -76), (24, -93), (25, 93), (26, 124), (27, 124), (28, -57), (29, 57), (30, 76), (31, 76)]⟩,
  ⟨[(0, 58), (1, 58), (2, 58), (6, -66), (7, -66), (8, -66), (9, 10), (10, 10), (11, 10), (12, 68), (13, 68), (14, 68), (15, 4), (16, 4), (17, 4), (18, 17), (19, 17), (20, 17), (21, -34), (22, -34), (23, -34)], [(0, 13410), (1, -26820), (3, 40230), (8, -20115), (9, 40230), (11, -60345)], [(0, 12), (3, 9), (4, -6), (7, -9), (8, -6), (12, -36), (15, -18), (20, -42), (21, 6), (22, 14), (23, 2), (24, 48), (25, -6), (26, -8), (27, 13), (28, 48), (29, -6), (30, -8), (31, 13)]⟩,
  ⟨[(0, -17), (1, -17), (2, -16), (6, 15), (7, 15), (8, 14), (9, -3), (10, -3), (11, -3), (12, -5), (13, -5), (14, -5), (15, 1), (16, 1), (17, 1), (18, -4), (19, -4), (20, -4), (21, 8), (22, 8), (23, 8)], [(0, -87165), (1, -87165), (2, 261495), (3, -261495), (4, 261495), (5, 261495), (6, -784485), (7, 784485), (8, -261495), (9, -261495), (10, 784485), (11, -784485)], [(0, 6), (4, -3), (8, -3), (12, -18), (20, -21), (21, 3), (22, 7), (23, 4), (24, 24), (25, -3), (26, -4), (27, -4), (28, 24), (29, -3), (30, -4), (31, -4)]⟩,
  ⟨[(0, 6), (1, 6), (2, 6), (4, 1), (6, -6), (7, -7), (8, -6), (9, 3), (10, 3), (11, 3)], [(1, -29055), (5, -261495), (6, 261495), (9, 261495), (10, -261495)], [(2, -1), (3, -1), (6, 2), (7, 2), (10, -1), (11, -1), (12, 9), (13, -9), (14, -9), (15, -9), (16, -9), (17, 9), (18, 12), (19, 12), (20, 54), (21, -54), (22, -73), (23, -73), (24, -90), (25, 90), (26, 116), (27, 116), (28, -54), (29, 54), (30, 71), (31, 71)]⟩,
  ⟨[(0, -6), (1, -6), (2, -6), (4, -1), (6, 6), (7, 7), (8, 6), (9, -3), (10, -3), (11, -3), (12, 12), (13, 12), (14, 8), (18, -3), (19, -3), (20, -2), (21, 3), (22, 3), (23, 2)], [(1, -116220), (3, 87165), (6, 261495), (7, -261495), (10, -261495), (11, 261495)], [(3, -1), (7, 2), (11, -1), (18, 3), (19, 3), (22, -17), (23, -19), (26, 26), (27, 26), (30, 17), (31, 17)]⟩,
  ⟨[(0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 2), (8, 1), (13, 4), (14, 4), (19, -1), (20, -1), (22, 1), (23, 1)], [(1, 1045980), (2, -522990), (3, -261495), (5, -1045980), (7, 784485), (10, 784485), (11, -784485)], [(3, -1), (7, -1), (11, -1), (20, 3), (21, -3), (22, -3), (23, -5), (24, -6), (25, 6), (26, 6), (27, 6), (28, -3), (29, 3), (30, 3), (31, 3)]⟩,
  ⟨[(0, -1), (1, -1), (6, -5), (7, -5), (8, -4), (9, 1), (10, 1), (11, 1), (15, 3), (16, 3), (17, 2), (21, 3), (22, 3), (23, 2)], [(1, -261495), (3, 261495), (4, 261495), (5, 261495), (8, -348660), (9, -87165), (11, -261495)], [(0, 6), (4, -3), (7, 6), (8, -3), (11, 3), (12, -27), (15, 9), (16, 9), (20, -75), (21, 3), (22, 7), (23, 14), (24, 114), (25, -3), (26, -4), (27, -8), (28, 78), (29, -3), (30, -4), (31, -8)]⟩,
  ⟨[(0, -6), (1, -5), (2, -6), (6, 6), (7, 7), (8, 6), (9, -3), (10, -3), (11, -3), (12, 9), (13, 9), (14, 9), (16, -1), (18, -3), (19, -3), (20, -3), (21, 3), (22, 2), (23, 3)], [(0, 58110), (1, -203385), (3, 261495), (5, 261495), (7, -261495), (8, -87165), (9, -87165)], [(20, -15), (21, 3), (22, 7), (23, 7), (24, 24), (25, -3), (26, -4), (27, -4), (28, 15), (29, -3), (30, -4), (31, -4)]⟩,
  ⟨[(0, -1), (1, -1), (6, -5), (7, -5), (8, -4), (9, 1), (10, 1), (11, 1), (12, 1), (13, 1), (14, 1), (15, 3), (16, 3), (17, 2), (21, 3), (22, 3), (23, 2)], [(0, -17433), (1, -17433), (4, 52299), (5, 52299), (8, -52299), (9, -52299)], [(0, 168), (4, 123), (8, 168), (16, -45), (20, 489), (21, 51), (22, 119), (23, 68), (24, 18), (25, -51), (26, -68), (27, -68), (29, -51), (30, -68), (31, -68)]⟩,
  ⟨[(0, -6), (1, -8), (2, -6), (6, 6), (7, 8), (8, 6), (9, -3), (10, -4), (11, -3), (12, 9), (13, 12), (14, 9), (18, -3), (19, -4), (20, -3), (21, 3), (22, 4), (23, 3)], [(1, -261495), (3, 261495), (5, 261495), (7, -261495)], [(20, 24), (21, -12), (22, -16), (23, -16), (24, -42), (25, 21), (26, 28), (27, 28), (28, -24), (29, 12), (30, 16), (31, 16)]⟩,
  ⟨[(0, 3), (1, 9), (2, 8), (3, 3), (4, 3), (5, 2), (6, 3), (7, -3), (8, -4), (10, 3), (11, 3), (13, 3), (14, 3)], [(1, -87165), (4, 87165), (5, 174330), (8, -87165), (9, -87165)], [(0, 3), (4, 3), (8, 3), (16, -3), (17, 3), (18, 3), (19, 3), (20, 26), (21, -20), (22, -20), (23, -20), (24, -32), (25, 32), (26, 32), (27, 32), (28, -20), (29, 20), (30, 20), (31, 20)]⟩,
  ⟨[(0, -33), (1, -31), (2, -20), (6, 27), (7, 25), (8, 16), (9, -6), (10, -5), (11, -3), (12, -15), (13, -15), (14, -10), (15, 3), (16, 3), (17, 2), (18, -12), (19, -12), (20, -8), (21, 24), (22, 24), (23, 16)], [(0, 87165), (1, -174330), (3, 261495), (4, -87165), (5, -87165), (6, 261495), (7, -261495), (9, 261495), (10, -261495)], [(12, -9), (16, 9), (20, -51), (21, -3), (22, -4), (23, -4), (24, 87), (25, 3), (26, 4), (27, 4), (28, 51), (29, 3), (30, 4), (31, 4)]⟩,
  ⟨[(0, -1), (1, -1), (2, -2), (3, -1), (4, -2), (5, -2), (6, -1), (8, 1)], [(1, -697320), (2, 522990), (9, 1045980), (10, -784485)], [(0, 2), (1, -2), (2, -2), (3, -2), (4, -1), (5, 1), (6, 1), (7, 1), (8, -1), (9, 1), (10, 1), (11, 1), (12, -6), (13, 6), (14, 6), (15, 6), (20, -5), (21, 5), (22, 5), (23, 5), (24, 6), (25, -6), (26, -6), (27, -6), (28, 6), (29, -6), (30, -6), (31, -6)]⟩,
  ⟨[(0, 3), (1, 9), (2, 8), (3, 3), (4, 3), (5, 2), (6, 3), (7, -3), (8, -4), (10, 3), (11, 3)], [(1, 87165), (5, -348660), (6, 261495), (9, 261495), (10, -261495)], [(2, 1), (3, 1), (6, 1), (7, 1), (10, 1), (11, 1), (12, 3), (13, -3), (14, -3), (15, -3), (16, -3), (17, 3), (18, 3), (19, 3), (20, 17), (21, -17), (22, -15), (23, -15), (24, -29), (25, 29), (26, 29), (27, 29), (28, -17), (29, 17), (30, 17), (31, 17)]⟩,
  ⟨[(0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 1), (8, 1)], [(1, -87165), (5, 261495), (9, -261495)], [(0, 1), (1, -1), (2, -1), (3, -1), (4, 4), (5, -4), (6, -4), (7, -4), (8, 4), (9, -4), (10, -4), (11, -4), (12, 6), (13, -6), (14, -6), (15, -6), (20, 11), (21, -11), (22, -11), (23, -11), (28, -3), (29, 3), (30, 3), (31, 3)]⟩,
  ⟨[(0, 18), (1, 54), (2, 18), (6, -18), (7, -54), (8, -18), (9, 9), (10, 18), (11, 9), (12, 78), (13, 102), (14, 52), (18, -27), (19, -18), (20, -18), (21, 27), (22, 9), (23, 18)], [(6, -29055), (7, 29055), (10, 29055), (11, -29055)], [(3, 13), (7, 19), (11, 13), (12, -18), (15, 6), (16, 18), (20, -93), (23, 23), (24, 165), (27, -3), (28, 93), (31, 3)]⟩,
  ⟨[(0, -3), (1, -3), (2, -2), (6, -3), (7, -3), (8, -2), (15, 3), (16, 3), (17, 2), (21, 3), (22, 3), (23, 2)], [(4, -261495), (5, -261495), (8, 348660), (9, 348660)], [(4, -18), (7, 6), (8, -9), (11, 3), (12, -27), (15, 9), (20, -30), (23, 10), (24, 12), (27, -4), (28, 12), (31, -4)]⟩,
  ⟨[(0, -96), (1, -91), (2, -30), (6, -300), (7, -295), (8, -234), (9, 51), (10, 51), (11, 51), (12, 51), (13, 51), (14, 51), (15, 198), (16, 193), (17, 132), (21, 198), (22, 193), (23, 132)], [(0, 5811), (1, 5811), (4, -17433), (5, -17433), (8, 17433), (9, 17433)], [(0, 9), (4, 9), (8, 9), (20, 12), (21, 3), (22, 7), (23, 4), (24, 24), (25, -3), (26, -4), (27, -4), (28, 15), (29, -3), (30, -4), (31, -4)]⟩
]

def L6_terms : List (Term 24 12 32 ℤ) :=
  L6_part0 ++ L6_part1

theorem L6_slice0 : checkSlice L6_terms 0 ((mmTarget 8 3 4 784485 0 (fun _ => [])) 0) = true :=
  checkSlice_of_pack 549755813888 L6_terms 0 ((mmTarget 8 3 4 784485 0 (fun _ => [])) 0) (by decide +kernel) (by decide +kernel)

theorem L6_slice1 : checkSlice L6_terms 1 ((mmTarget 8 3 4 784485 0 (fun _ => [])) 1) = true :=
  checkSlice_of_pack 549755813888 L6_terms 1 ((mmTarget 8 3 4 784485 0 (fun _ => [])) 1) (by decide +kernel) (by decide +kernel)

theorem L6_slice2 : checkSlice L6_terms 2 ((mmTarget 8 3 4 784485 0 (fun _ => [])) 2) = true :=
  checkSlice_of_pack 549755813888 L6_terms 2 ((mmTarget 8 3 4 784485 0 (fun _ => [])) 2) (by decide +kernel) (by decide +kernel)

theorem L6_slice3 : checkSlice L6_terms 3 ((mmTarget 8 3 4 784485 0 (fun _ => [])) 3) = true :=
  checkSlice_of_pack 549755813888 L6_terms 3 ((mmTarget 8 3 4 784485 0 (fun _ => [])) 3) (by decide +kernel) (by decide +kernel)

theorem L6_slice4 : checkSlice L6_terms 4 ((mmTarget 8 3 4 784485 0 (fun _ => [])) 4) = true :=
  checkSlice_of_pack 549755813888 L6_terms 4 ((mmTarget 8 3 4 784485 0 (fun _ => [])) 4) (by decide +kernel) (by decide +kernel)

theorem L6_slice5 : checkSlice L6_terms 5 ((mmTarget 8 3 4 784485 0 (fun _ => [])) 5) = true :=
  checkSlice_of_pack 549755813888 L6_terms 5 ((mmTarget 8 3 4 784485 0 (fun _ => [])) 5) (by decide +kernel) (by decide +kernel)

theorem L6_slice6 : checkSlice L6_terms 6 ((mmTarget 8 3 4 784485 0 (fun _ => [])) 6) = true :=
  checkSlice_of_pack 549755813888 L6_terms 6 ((mmTarget 8 3 4 784485 0 (fun _ => [])) 6) (by decide +kernel) (by decide +kernel)

theorem L6_slice7 : checkSlice L6_terms 7 ((mmTarget 8 3 4 784485 0 (fun _ => [])) 7) = true :=
  checkSlice_of_pack 549755813888 L6_terms 7 ((mmTarget 8 3 4 784485 0 (fun _ => [])) 7) (by decide +kernel) (by decide +kernel)

theorem L6_slice8 : checkSlice L6_terms 8 ((mmTarget 8 3 4 784485 0 (fun _ => [])) 8) = true :=
  checkSlice_of_pack 549755813888 L6_terms 8 ((mmTarget 8 3 4 784485 0 (fun _ => [])) 8) (by decide +kernel) (by decide +kernel)

theorem L6_slice9 : checkSlice L6_terms 9 ((mmTarget 8 3 4 784485 0 (fun _ => [])) 9) = true :=
  checkSlice_of_pack 549755813888 L6_terms 9 ((mmTarget 8 3 4 784485 0 (fun _ => [])) 9) (by decide +kernel) (by decide +kernel)

theorem L6_slice10 : checkSlice L6_terms 10 ((mmTarget 8 3 4 784485 0 (fun _ => [])) 10) = true :=
  checkSlice_of_pack 549755813888 L6_terms 10 ((mmTarget 8 3 4 784485 0 (fun _ => [])) 10) (by decide +kernel) (by decide +kernel)

theorem L6_slice11 : checkSlice L6_terms 11 ((mmTarget 8 3 4 784485 0 (fun _ => [])) 11) = true :=
  checkSlice_of_pack 549755813888 L6_terms 11 ((mmTarget 8 3 4 784485 0 (fun _ => [])) 11) (by decide +kernel) (by decide +kernel)

theorem L6_slice12 : checkSlice L6_terms 12 ((mmTarget 8 3 4 784485 0 (fun _ => [])) 12) = true :=
  checkSlice_of_pack 549755813888 L6_terms 12 ((mmTarget 8 3 4 784485 0 (fun _ => [])) 12) (by decide +kernel) (by decide +kernel)

theorem L6_slice13 : checkSlice L6_terms 13 ((mmTarget 8 3 4 784485 0 (fun _ => [])) 13) = true :=
  checkSlice_of_pack 549755813888 L6_terms 13 ((mmTarget 8 3 4 784485 0 (fun _ => [])) 13) (by decide +kernel) (by decide +kernel)

theorem L6_slice14 : checkSlice L6_terms 14 ((mmTarget 8 3 4 784485 0 (fun _ => [])) 14) = true :=
  checkSlice_of_pack 549755813888 L6_terms 14 ((mmTarget 8 3 4 784485 0 (fun _ => [])) 14) (by decide +kernel) (by decide +kernel)

theorem L6_slice15 : checkSlice L6_terms 15 ((mmTarget 8 3 4 784485 0 (fun _ => [])) 15) = true :=
  checkSlice_of_pack 549755813888 L6_terms 15 ((mmTarget 8 3 4 784485 0 (fun _ => [])) 15) (by decide +kernel) (by decide +kernel)

theorem L6_slice16 : checkSlice L6_terms 16 ((mmTarget 8 3 4 784485 0 (fun _ => [])) 16) = true :=
  checkSlice_of_pack 549755813888 L6_terms 16 ((mmTarget 8 3 4 784485 0 (fun _ => [])) 16) (by decide +kernel) (by decide +kernel)

theorem L6_slice17 : checkSlice L6_terms 17 ((mmTarget 8 3 4 784485 0 (fun _ => [])) 17) = true :=
  checkSlice_of_pack 549755813888 L6_terms 17 ((mmTarget 8 3 4 784485 0 (fun _ => [])) 17) (by decide +kernel) (by decide +kernel)

theorem L6_slice18 : checkSlice L6_terms 18 ((mmTarget 8 3 4 784485 0 (fun _ => [])) 18) = true :=
  checkSlice_of_pack 549755813888 L6_terms 18 ((mmTarget 8 3 4 784485 0 (fun _ => [])) 18) (by decide +kernel) (by decide +kernel)

theorem L6_slice19 : checkSlice L6_terms 19 ((mmTarget 8 3 4 784485 0 (fun _ => [])) 19) = true :=
  checkSlice_of_pack 549755813888 L6_terms 19 ((mmTarget 8 3 4 784485 0 (fun _ => [])) 19) (by decide +kernel) (by decide +kernel)

theorem L6_slice20 : checkSlice L6_terms 20 ((mmTarget 8 3 4 784485 0 (fun _ => [])) 20) = true :=
  checkSlice_of_pack 549755813888 L6_terms 20 ((mmTarget 8 3 4 784485 0 (fun _ => [])) 20) (by decide +kernel) (by decide +kernel)

theorem L6_slice21 : checkSlice L6_terms 21 ((mmTarget 8 3 4 784485 0 (fun _ => [])) 21) = true :=
  checkSlice_of_pack 549755813888 L6_terms 21 ((mmTarget 8 3 4 784485 0 (fun _ => [])) 21) (by decide +kernel) (by decide +kernel)

theorem L6_slice22 : checkSlice L6_terms 22 ((mmTarget 8 3 4 784485 0 (fun _ => [])) 22) = true :=
  checkSlice_of_pack 549755813888 L6_terms 22 ((mmTarget 8 3 4 784485 0 (fun _ => [])) 22) (by decide +kernel) (by decide +kernel)

theorem L6_slice23 : checkSlice L6_terms 23 ((mmTarget 8 3 4 784485 0 (fun _ => [])) 23) = true :=
  checkSlice_of_pack 549755813888 L6_terms 23 ((mmTarget 8 3 4 784485 0 (fun _ => [])) 23) (by decide +kernel) (by decide +kernel)

theorem L6_checked : check L6_terms (mmTarget 8 3 4 784485 0 (fun _ => [])) = true := by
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
  · exact L6_slice18
  · exact L6_slice19
  · exact L6_slice20
  · exact L6_slice21
  · exact L6_slice22
  · exact L6_slice23

theorem L6_length : L6_terms.length = 73 := by
  decide +kernel

theorem L6_rank_le (S : Type) [CommRing S] (hD : IsUnit ((784485 : ℤ) : S)) :
    tensorRank (Tensor.matMul 8 3 4 : Tensor _ _ _ S) ≤ 73 :=
  (rank_le_of_check (m := 8) (n := 3) (p := 4) 784485 0 (fun _ => []) L6_terms L6_checked S
    (by simp) hD).trans_eq
    L6_length

/-! A decomposition of `4` times `⟨4, 3, 7⟩` into 63 products with integer coefficients. -/

def L7_part0 : List (Term 12 21 28 ℤ) := [
  ⟨[(1, -2), (10, -2)], [(7, -1), (8, 1), (10, -1), (12, -1), (13, -1)], [(6, 1), (20, -1), (27, 1)]⟩,
  ⟨[(0, 2), (1, -2), (3, 1), (4, -1)], [(1, -1), (5, 1), (6, 1)], [(1, -1), (3, -2), (4, 2), (6, 2), (8, -2), (15, 1), (22, 1)]⟩,
  ⟨[(4, -1), (5, 1), (10, 2), (11, -2)], [(14, 1), (17, 1), (20, 1)], [(0, 1), (7, 2), (14, 1), (21, -1), (23, 2), (26, 2), (27, -2)]⟩,
  ⟨[(0, 2), (6, 2)], [(1, -1), (4, -1), (6, 1)], [(4, -2), (6, -1), (15, -2), (20, -1), (27, 1)]⟩,
  ⟨[(3, -1), (5, -1), (9, 2), (11, 2)], [(17, 1)], [(0, 1), (3, 1), (7, 2), (10, -2), (14, 1), (17, 1), (21, -1), (23, 2), (24, 1), (26, 2), (27, -2)]⟩,
  ⟨[(2, -2), (11, -2)], [(14, 1), (19, 1), (20, 1)], [(0, -2), (6, 1), (20, -1), (26, -2), (27, 1)]⟩,
  ⟨[(2, 4), (5, 2)], [(5, -1), (12, 1), (19, 1)], [(5, 1), (19, -1), (26, -1)]⟩,
  ⟨[(1, 2), (2, -2), (4, 1), (5, -1)], [(12, 1)], [(5, 1), (6, -2), (12, 2), (19, 1), (26, 1)]⟩,
  ⟨[(4, -1), (5, -1), (10, 2), (11, -2)], [(7, 1), (14, 1), (17, 1), (20, 1)], [(0, -1), (7, -2), (14, -1), (21, 1)]⟩,
  ⟨[(3, 1), (5, 1), (6, -2), (11, 2)], [(0, 1), (18, 1)], [(6, -1), (14, -2), (20, 1), (25, 2), (27, 1)]⟩,
  ⟨[(5, 2), (8, 4)], [(2, 1), (9, -1), (16, -1)], [(2, 1), (16, -1), (23, 1)]⟩,
  ⟨[(4, -1), (5, 1), (7, 2), (8, -2)], [(16, 1), (18, -1), (20, 1)], [(2, 1), (9, 2), (14, 2), (16, -1), (19, 2), (20, -2), (23, 1)]⟩,
  ⟨[(5, 2), (11, 4)], [(0, 1), (7, -1), (14, -1)], [(0, 1), (14, 1), (21, -1)]⟩,
  ⟨[(1, 2), (3, -1), (4, 1), (6, 2)], [(1, -1), (5, 1), (6, 1), (11, 1)], [(4, 2), (6, 1), (20, 1), (27, -1)]⟩,
  ⟨[(0, 2), (9, 2)], [(1, 1), (3, -1), (6, -1)], [(3, -2), (6, 1), (20, -1), (22, 2), (27, 1)]⟩,
  ⟨[(1, -2), (2, 2), (4, 1), (5, 1)], [(12, 1), (15, -1), (19, 1), (20, 1)], [(5, -1), (12, 2), (19, 1), (26, 1)]⟩,
  ⟨[(0, 2), (2, 2), (3, -1), (5, 1)], [(5, -1), (15, 1)], [(1, 1), (5, -1), (8, 2), (12, 2), (15, -1), (19, 1), (22, -1), (26, 1)]⟩,
  ⟨[(3, 1), (5, 1), (6, -2), (8, -2)], [(18, 1)], [(2, 1), (4, -1), (9, 2), (11, 2), (14, 2), (16, -1), (18, -1), (19, 2), (20, -2), (23, 1), (25, -1)]⟩,
  ⟨[(0, 2), (3, -1), (4, 1), (7, 2)], [(2, 1), (4, -1), (6, 1), (8, 1)], [(6, 1), (15, 2), (20, 1), (27, -1)]⟩,
  ⟨[(1, 2), (2, -2), (4, -1), (5, 1)], [(15, -1), (19, 1), (20, 1)], [(0, 2), (2, 2), (5, -1), (6, -2), (12, 2), (19, 1), (26, 1)]⟩,
  ⟨[(6, 2), (9, 2)], [(3, 1), (4, -1), (6, 1)], [(6, 1), (17, 2), (20, -1), (25, -2), (27, -1)]⟩,
  ⟨[(3, 1), (5, 1), (8, 2), (9, -2)], [(2, -1), (17, 1)], [(6, 1), (17, 2), (20, -1), (23, 2), (27, -1)]⟩,
  ⟨[(0, -2), (1, 2), (3, 1), (4, -1)], [(8, 1)], [(1, 1), (6, 2), (8, -2), (15, 1), (22, 1)]⟩,
  ⟨[(0, -2), (3, 1), (5, 1), (11, 2)], [(0, 1), (15, 1)], [(0, -2), (6, 1), (20, -1), (22, 2), (27, 1)]⟩,
  ⟨[(1, -2), (4, 1), (5, -1), (8, -2)], [(9, 1), (15, 1), (19, -1), (20, -1)], [(2, -2), (6, 1), (20, 1), (27, -1)]⟩,
  ⟨[(3, -1), (4, 1), (6, 2), (10, 2)], [(0, -1), (3, -1), (6, -1), (11, -1)], [(6, 1), (20, -1), (25, -2), (27, -1)]⟩,
  ⟨[(5, 2)], [(20, 1)], [(0, -1), (2, -1), (5, 1), (7, -2), (9, -2), (12, -2), (13, 2), (14, -1), (16, 1), (19, -1), (21, 1), (23, -1), (26, -1)]⟩,
  ⟨[(2, 2), (4, -1), (5, 1), (7, 2)], [(12, 1), (16, -1), (18, 1), (20, -1)], [(6, -1), (19, 2), (20, -1), (27, 1)]⟩,
  ⟨[(8, 2), (11, 2)], [(14, 1), (16, 1), (20, 1)], [(6, 1), (14, 2), (20, -1), (23, 2), (27, -1)]⟩,
  ⟨[(1, -2), (3, 1), (4, -1), (9, -2)], [(1, -1), (5, 1), (6, 1), (10, -1)], [(3, 2), (6, -1), (20, 1), (27, -1)]⟩,
  ⟨[(3, 1), (5, 1), (6, 2), (8, 2)], [(2, 1)], [(2, 1), (4, -1), (9, 2), (11, 2), (15, -2), (16, 1), (17, 2), (18, 1), (20, -2), (23, 1), (25, -1)]⟩,
  ⟨[(0, -2), (1, 2), (3, 1), (4, 1)], [(1, 1), (5, -1), (6, -1), (8, 1)], [(1, 1), (8, 2), (15, -1), (22, -1)]⟩,
  ⟨[(4, 1), (5, -1), (7, 2), (8, -2)], [(9, 1)], [(2, 1), (9, 2), (16, 1), (20, -2), (23, 1)]⟩,
  ⟨[(1, 2), (7, 2)], [(8, -1), (9, 1), (11, -1), (12, 1), (13, 1)], [(6, 1), (20, 1), (27, -1)]⟩,
  ⟨[(0, -2), (3, 1), (5, 1), (8, 2)], [(2, 1), (15, 1)], [(2, -2), (6, 1), (15, 2), (20, 1), (27, -1)]⟩,
  ⟨[(3, 1), (4, 1), (6, -2), (7, 2)], [(2, -1), (4, 1), (6, -1), (11, 1)], [(4, -1), (11, 2), (18, 1), (25, -1)]⟩,
  ⟨[(3, 1), (4, -1), (6, 2), (7, -2)], [(2, 1), (4, -1), (6, 1)], [(4, 1), (11, -2), (15, 2), (17, -2), (18, -1), (20, 2), (25, 1)]⟩,
  ⟨[(3, 1), (4, 1), (9, -2), (10, 2)], [(0, 1), (3, 1), (6, 1), (10, 1)], [(3, -1), (10, 2), (17, -1), (24, 1)]⟩,
  ⟨[(4, -1), (5, 1), (8, 2), (10, 2)], [(9, -1), (14, 1), (17, 1), (20, 1)], [(6, -1), (20, 1), (23, -2), (27, 1)]⟩,
  ⟨[(3, 2)], [(6, 1)], [(1, 1), (3, 1), (4, -1), (8, 2), (10, -2), (11, 2), (13, 2), (15, -1), (17, 1), (18, 1), (22, -1), (24, -1), (25, -1)]⟩
]

def L7_part1 : List (Term 12 21 28 ℤ) := [
  ⟨[(0, 4), (3, -2)], [(1, 1), (8, 1), (15, -1)], [(1, 1), (15, -1), (22, -1)]⟩,
  ⟨[(3, 1), (5, 1), (9, 2), (11, 2)], [(0, 1)], [(0, 1), (3, 1), (7, 2), (10, -2), (14, 1), (17, 1), (21, 1), (22, -2), (24, -1), (25, -2), (27, -2)]⟩,
  ⟨[(3, 2), (6, -4)], [(4, 1), (11, 1), (18, -1)], [(4, 1), (18, -1), (25, 1)]⟩,
  ⟨[(3, 2), (9, -4)], [(3, 1), (10, 1), (17, -1)], [(3, 1), (17, 1), (24, -1)]⟩,
  ⟨[(3, 1), (5, -1), (6, -2), (8, -2)], [(2, 1), (18, -1)], [(2, 1), (4, -1), (9, 2), (11, 2), (16, -1), (18, 1), (23, 1), (25, -1)]⟩,
  ⟨[(2, -2), (4, 1), (5, -1), (10, -2)], [(12, 1), (14, -1), (17, -1), (20, -1)], [(6, 1), (20, -1), (26, -2), (27, 1)]⟩,
  ⟨[(4, -1), (5, -1), (7, 2), (8, -2)], [(9, 1), (16, 1), (18, -1), (20, 1)], [(2, -1), (9, -2), (16, 1), (23, -1)]⟩,
  ⟨[(0, 2), (2, 2), (3, -1), (5, -1)], [(15, 1)], [(0, -2), (1, 1), (2, -2), (5, 1), (6, 2), (8, -2), (12, -2), (15, 1), (19, -1), (22, 1), (26, -1)]⟩,
  ⟨[(3, 1), (4, -1), (7, -2), (9, -2)], [(2, 1), (4, -1), (6, 1), (10, -1)], [(6, 1), (17, 2), (20, -1), (27, -1)]⟩,
  ⟨[(2, 2), (3, 1), (5, 1), (9, -2)], [(5, -1), (17, 1)], [(3, 2), (6, -1), (20, 1), (26, 2), (27, -1)]⟩,
  ⟨[(4, -1), (5, 1), (7, 2), (11, 2)], [(7, 1), (16, -1), (18, 1), (20, -1)], [(6, 1), (14, 2), (20, -1), (27, -1)]⟩,
  ⟨[(4, 1), (5, -1), (10, 2), (11, -2)], [(7, 1)], [(0, 1), (7, 2), (14, 1), (21, 1), (27, -2)]⟩,
  ⟨[(3, 1), (4, -1), (6, -2), (7, 2)], [(11, 1)], [(4, 1), (11, -2), (18, 1), (20, 2), (25, 1)]⟩,
  ⟨[(3, -1), (5, 1), (9, 2), (11, 2)], [(0, 1), (17, 1)], [(0, -1), (3, -1), (7, -2), (10, 2), (14, -1), (17, -1), (21, 1), (24, 1)]⟩,
  ⟨[(0, 2), (3, -1), (4, 1), (10, 2)], [(0, 1), (3, 1), (6, 1), (8, 1)], [(6, 1), (20, -1), (22, 2), (27, 1)]⟩,
  ⟨[(3, 1), (4, -1), (9, -2), (10, 2)], [(10, 1)], [(3, 1), (10, -2), (17, 1), (24, 1), (27, -2)]⟩,
  ⟨[(7, 2), (10, 2)], [(7, 1), (9, 1), (10, 1), (11, -1), (13, 1)], [(6, -1), (20, 1), (27, 1)]⟩,
  ⟨[(1, 2), (4, -1), (5, 1), (11, 2)], [(7, 1), (15, 1), (19, -1), (20, -1)], [(0, 2), (6, -1), (20, 1), (27, -1)]⟩,
  ⟨[(0, 2), (2, 2), (3, 1), (5, 1)], [(5, 1)], [(1, 1), (3, 2), (4, -2), (5, 1), (6, -2), (8, 2), (12, 2), (15, -1), (19, 1), (22, -1), (26, 1)]⟩,
  ⟨[(2, 2), (3, 1), (5, 1), (6, -2)], [(5, 1), (18, 1)], [(4, 2), (6, 1), (19, -2), (20, 1), (27, -1)]⟩,
  ⟨[(2, 2), (8, 2)], [(16, 1), (19, 1), (20, 1)], [(2, 2), (6, -1), (19, 2), (20, -1), (27, 1)]⟩,
  ⟨[(3, 1), (4, -1), (9, 2), (10, -2)], [(0, 1), (3, 1), (6, 1)], [(3, -1), (10, 2), (17, -1), (22, 2), (24, 1), (25, 2), (27, 2)]⟩,
  ⟨[(4, 4)], [(13, 1)], [(13, 1)]⟩
]

def L7_terms : List (Term 12 21 28 ℤ) :=
  L7_part0 ++ L7_part1

theorem L7_slice0 : checkSlice L7_terms 0 ((mmTarget 4 3 7 4 0 (fun _ => [])) 0) = true :=
  checkSlice_of_pack 2048 L7_terms 0 ((mmTarget 4 3 7 4 0 (fun _ => [])) 0) (by decide +kernel) (by decide +kernel)

theorem L7_slice1 : checkSlice L7_terms 1 ((mmTarget 4 3 7 4 0 (fun _ => [])) 1) = true :=
  checkSlice_of_pack 2048 L7_terms 1 ((mmTarget 4 3 7 4 0 (fun _ => [])) 1) (by decide +kernel) (by decide +kernel)

theorem L7_slice2 : checkSlice L7_terms 2 ((mmTarget 4 3 7 4 0 (fun _ => [])) 2) = true :=
  checkSlice_of_pack 2048 L7_terms 2 ((mmTarget 4 3 7 4 0 (fun _ => [])) 2) (by decide +kernel) (by decide +kernel)

theorem L7_slice3 : checkSlice L7_terms 3 ((mmTarget 4 3 7 4 0 (fun _ => [])) 3) = true :=
  checkSlice_of_pack 2048 L7_terms 3 ((mmTarget 4 3 7 4 0 (fun _ => [])) 3) (by decide +kernel) (by decide +kernel)

theorem L7_slice4 : checkSlice L7_terms 4 ((mmTarget 4 3 7 4 0 (fun _ => [])) 4) = true :=
  checkSlice_of_pack 2048 L7_terms 4 ((mmTarget 4 3 7 4 0 (fun _ => [])) 4) (by decide +kernel) (by decide +kernel)

theorem L7_slice5 : checkSlice L7_terms 5 ((mmTarget 4 3 7 4 0 (fun _ => [])) 5) = true :=
  checkSlice_of_pack 2048 L7_terms 5 ((mmTarget 4 3 7 4 0 (fun _ => [])) 5) (by decide +kernel) (by decide +kernel)

theorem L7_slice6 : checkSlice L7_terms 6 ((mmTarget 4 3 7 4 0 (fun _ => [])) 6) = true :=
  checkSlice_of_pack 2048 L7_terms 6 ((mmTarget 4 3 7 4 0 (fun _ => [])) 6) (by decide +kernel) (by decide +kernel)

theorem L7_slice7 : checkSlice L7_terms 7 ((mmTarget 4 3 7 4 0 (fun _ => [])) 7) = true :=
  checkSlice_of_pack 2048 L7_terms 7 ((mmTarget 4 3 7 4 0 (fun _ => [])) 7) (by decide +kernel) (by decide +kernel)

theorem L7_slice8 : checkSlice L7_terms 8 ((mmTarget 4 3 7 4 0 (fun _ => [])) 8) = true :=
  checkSlice_of_pack 2048 L7_terms 8 ((mmTarget 4 3 7 4 0 (fun _ => [])) 8) (by decide +kernel) (by decide +kernel)

theorem L7_slice9 : checkSlice L7_terms 9 ((mmTarget 4 3 7 4 0 (fun _ => [])) 9) = true :=
  checkSlice_of_pack 2048 L7_terms 9 ((mmTarget 4 3 7 4 0 (fun _ => [])) 9) (by decide +kernel) (by decide +kernel)

theorem L7_slice10 : checkSlice L7_terms 10 ((mmTarget 4 3 7 4 0 (fun _ => [])) 10) = true :=
  checkSlice_of_pack 2048 L7_terms 10 ((mmTarget 4 3 7 4 0 (fun _ => [])) 10) (by decide +kernel) (by decide +kernel)

theorem L7_slice11 : checkSlice L7_terms 11 ((mmTarget 4 3 7 4 0 (fun _ => [])) 11) = true :=
  checkSlice_of_pack 2048 L7_terms 11 ((mmTarget 4 3 7 4 0 (fun _ => [])) 11) (by decide +kernel) (by decide +kernel)

theorem L7_checked : check L7_terms (mmTarget 4 3 7 4 0 (fun _ => [])) = true := by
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

theorem L7_length : L7_terms.length = 63 := by
  decide +kernel

theorem L7_rank_le (S : Type) [CommRing S] (hD : IsUnit ((4 : ℤ) : S)) :
    tensorRank (Tensor.matMul 4 3 7 : Tensor _ _ _ S) ≤ 63 :=
  (rank_le_of_check (m := 4) (n := 3) (p := 7) 4 0 (fun _ => []) L7_terms L7_checked S
    (by simp) hD).trans_eq
    L7_length

/-! A decomposition of `784485` times `⟨4, 8, 3⟩` into 73 products with integer coefficients. -/

def L8_part0 : List (Term 32 24 12 ℤ) := [
  ⟨[(3, 3), (4, -3), (5, 19), (6, -31), (7, -19), (13, -1), (14, 1), (15, 1), (20, 1), (21, -8), (22, 12), (23, 8), (24, -1), (25, -1), (26, -1), (27, -1), (28, 1), (29, -9), (30, 11), (31, 7)], [(0, -6), (1, -8), (2, -6), (6, 6), (7, 8), (8, 6), (9, -3), (10, -4), (11, -3), (12, 9), (13, 9), (14, 6), (18, -3), (19, -3), (20, -2), (21, 3), (22, 3), (23, 2)], [(3, 784485), (5, -784485), (7, -784485), (8, 784485), (9, -784485), (10, 784485)]⟩,
  ⟨[(16, 1), (17, 1), (18, 1), (19, 1), (21, 1), (22, 1), (23, 1)], [(0, -3), (1, -1), (6, 3), (7, 1), (10, 1), (11, 1)], [(3, 784485), (5, -784485), (6, -784485), (8, 784485)]⟩,
  ⟨[(0, 1), (1, 1), (2, 1), (5, 1), (13, 1), (21, 1), (29, 1)], [(0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (16, 1), (22, 1)], [(0, -522990), (2, 784485), (3, -1307475), (4, 784485), (5, 784485)]⟩,
  ⟨[(0, -144), (1, 72), (2, 72), (3, 432), (5, 333), (6, -234), (7, -405), (13, 99), (14, -270), (15, -99), (20, 57), (21, -320), (22, 248), (23, 248), (24, 105), (25, 33), (26, 33), (27, -144), (29, 69), (30, -102), (31, 69)], [(0, -16), (1, -9), (2, -16), (6, 16), (7, 9), (8, 16), (9, -15), (10, -15), (11, -15), (12, 73), (13, 45), (14, 45), (18, -13), (19, -6), (20, -6), (21, 7)], [(6, 1170), (8, -1755), (9, -1170), (11, 1755)]⟩,
  ⟨[(5, -21), (6, 39), (7, 21), (13, 9), (14, -18), (15, -9), (20, 3), (21, -8), (22, 8), (23, 8), (28, 3), (29, -8), (30, 8), (31, 8)], [(0, -6), (1, -8), (2, -6), (6, 6), (7, 8), (8, 6), (9, -3), (10, -4), (11, -3), (12, 9), (13, 8), (14, 5), (18, -3), (19, -3), (20, -2), (21, 3), (22, 3), (23, 2)], [(1, -87165), (2, 87165), (3, -261495), (4, 174330), (5, 87165), (9, 261495), (10, -261495)]⟩,
  ⟨[(5, 1), (6, -1), (7, -1), (13, -1), (14, 1), (15, 1), (21, -1), (22, 1), (23, 1), (24, -1), (25, -1), (26, -1), (29, -3), (30, 1), (31, 1)], [(0, 3), (1, 39), (2, 8), (3, 3), (4, 3), (5, 2), (6, 3), (7, -33), (8, -4), (10, 9), (11, 3), (13, 24), (19, 9), (22, -18)], [(3, 348660), (4, -348660), (7, 261495), (8, -261495), (9, -261495), (11, 261495)]⟩,
  ⟨[(24, 87165), (25, 87165), (26, 87165), (29, 174330)], [(0, 3), (1, 34), (2, 3), (3, 3), (4, 4), (5, 3), (6, 3), (7, -26), (8, 3), (10, 6), (13, 36), (14, 12), (19, 6), (20, -3), (22, -15), (23, 3)], [(3, 4), (4, -4), (9, -3), (10, 3)]⟩,
  ⟨[(5, -3), (6, 21), (7, 3), (13, -21), (14, 21), (15, 21), (21, -28), (22, 28), (23, 28), (29, -28), (30, 28), (31, 28)], [(1, -10), (7, 10), (10, -2), (12, 9), (14, 5), (18, -3), (19, -6), (20, -2), (21, 3), (22, 9), (23, 2)], [(0, -9685), (1, 9685), (3, 19370), (4, -19370), (9, -29055), (10, 29055)]⟩,
  ⟨[(5, 24), (6, -6), (7, -6), (13, -12), (14, 3), (15, 3), (21, -16), (22, 4), (23, 4), (29, -16), (30, 4), (31, 4)], [(0, -3), (1, -4), (2, -3), (6, -3), (7, -4), (8, -3), (15, 3), (16, 4), (17, 3), (21, 3), (22, 4), (23, 3)], [(0, -58110), (2, 87165), (3, -58110), (5, 87165)]⟩,
  ⟨[(0, 1), (1, -2), (2, 1), (5, 2)], [(0, 3), (1, 3), (2, 4), (3, -3), (4, -2), (5, -2), (6, -6), (7, -7), (8, -6), (9, 3), (10, 3), (11, 3), (12, 3), (13, 3), (14, 3), (15, 3), (16, 3), (17, 2), (21, 3), (22, 3), (23, 2)], [(0, 87165), (3, 174330)]⟩,
  ⟨[(0, -6), (1, 3), (2, 3), (3, 18), (5, 21), (6, -24), (7, -24), (13, -3), (14, 3), (15, 3), (17, 6), (18, 3), (19, 9), (21, 3), (29, -4), (30, 4), (31, 4)], [(0, -87165), (1, -87165), (6, 87165), (7, 87165), (9, 87165), (10, 87165), (11, 87165)], [(1, 3), (2, -4), (3, -3), (4, 3), (5, -1), (6, 3), (7, -9), (8, 9), (10, 9), (11, -12)]⟩,
  ⟨[(16, 1), (17, -2), (18, 1), (21, 2)], [(0, 3), (1, 3), (2, 4), (3, -3), (4, -2), (5, -2), (7, -1), (8, -2), (9, 3), (10, 3), (11, 3)], [(3, -116220), (6, 87165)]⟩,
  ⟨[(0, -2), (1, 1), (2, 1), (3, 6), (5, 2), (7, -3), (8, 2), (9, -1), (10, -1), (11, -6), (13, -2), (15, 3), (16, 3), (19, -6), (23, 3), (24, 3), (27, -6), (31, 3)], [(0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 2), (8, 1)], [(3, 784485), (4, -261495), (5, -784485), (6, -522990), (8, 784485)]⟩,
  ⟨[(0, -6), (1, 3), (2, 3), (3, 18), (5, 30), (6, -42), (7, -33), (13, -12), (14, 21), (15, 12), (21, -16), (22, 28), (23, 16), (24, -1), (25, -4), (26, -4), (27, -6), (29, -24), (30, 28), (31, 19)], [(0, -6), (1, -5), (2, -6), (6, 6), (7, 5), (8, 6), (9, -3), (10, -3), (11, -3), (12, 9), (13, 9), (14, 9), (18, -3), (19, -3), (20, -3), (21, 3), (22, 3), (23, 3)], [(3, 87165), (4, -261495), (5, 261495), (6, 174330), (8, -261495), (9, -261495), (10, 261495)]⟩,
  ⟨[(0, 42), (1, -21), (2, -21), (3, -126), (5, -147), (6, 168), (7, 168), (13, 21), (14, -21), (15, -21), (21, 49), (22, -28), (23, -28), (24, 12), (25, -12), (27, -24), (29, 33)], [(0, 11), (1, 11), (2, 11), (6, -17), (7, -17), (8, -17), (9, 1), (10, 1), (11, 1), (12, 25), (13, 25), (14, 25), (15, 3), (16, 3), (17, 3), (18, 3), (19, 3), (20, 3), (21, -6), (22, -6), (23, -6)], [(0, -13410), (2, 20115), (3, 26820), (5, -40230), (9, -40230), (11, 60345)]⟩,
  ⟨[(3, -784485), (4, 784485), (5, -4706910), (6, 7844850), (7, 4706910)], [(0, -31), (1, -31), (2, -20), (6, 25), (7, 25), (8, 16), (9, -5), (10, -5), (11, -3), (12, -15), (13, -15), (14, -10), (15, 3), (16, 3), (17, 2), (18, -12), (19, -12), (20, -8), (21, 24), (22, 24), (23, 16)], [(0, -1), (2, 1), (3, 2), (5, -2), (9, -3), (11, 3)]⟩,
  ⟨[(3, 1), (4, -1), (5, 6), (6, -10), (7, -6), (11, -1), (12, 1), (13, -6), (14, 10), (15, 6), (19, -1), (20, 1), (21, -6), (22, 10), (23, 6), (27, -1), (28, 1), (29, -6), (30, 10), (31, 6)], [(0, 3), (1, 3), (2, 8), (3, 3), (4, 6), (5, 2), (6, 3), (8, -4), (11, 3)], [(4, 1045980), (5, -1045980), (7, -784485), (8, 784485)]⟩,
  ⟨[(0, 6), (1, -3), (2, -3), (3, -18), (5, -21), (6, 24), (7, 24), (13, 3), (14, -3), (15, -3), (21, 3), (22, -3), (23, -3), (24, -2), (25, 1), (26, 1), (27, 6), (29, 9), (30, -10), (31, -10)], [(0, 33), (1, 33), (2, 32), (4, -1), (5, -1), (6, -33), (7, -32), (8, -31), (9, 6), (10, 6), (11, 6), (12, 24), (13, 24), (14, 24), (18, 9), (19, 9), (20, 9), (21, -18), (22, -18), (23, -18)], [(3, 116220), (6, 174330), (8, -261495), (9, -261495), (11, 261495)]⟩,
  ⟨[(3, -9), (4, 9), (5, -42), (6, 78), (7, 42), (24, 11), (25, 14), (26, 11), (27, 3), (29, 19), (31, 3)], [(0, -36), (1, -108), (2, -36), (6, 36), (7, 108), (8, 36), (9, -18), (10, -36), (11, -18), (12, 48), (14, 32), (18, 27), (19, 9), (20, 18), (21, -27), (22, 9), (23, -18)], [(7, -29055), (8, 29055), (10, 29055), (11, -29055)]⟩,
  ⟨[(4, -18), (5, 102), (6, -156), (7, -102), (12, 9), (13, -51), (14, 78), (15, 51), (20, 12), (21, -68), (22, 104), (23, 68), (28, 12), (29, -68), (30, 104), (31, 68)], [(0, 6), (1, 8), (2, 6), (6, -6), (7, -8), (8, -6), (9, 3), (10, 4), (11, 3), (12, 3), (13, 4), (14, 3)], [(1, -87165), (2, 87165), (4, -87165), (5, 87165)]⟩,
  ⟨[(1, -6), (2, -3), (3, -9), (5, -10), (6, 4), (7, 4), (9, 6), (10, 3), (11, 9), (13, 10), (14, -4), (15, -4), (17, 6), (18, 3), (19, 9), (21, 10), (22, -4), (23, -4), (25, 6), (26, 3), (27, 9), (29, 10), (30, -4), (31, -4)], [(4, -87165), (7, 87165)], [(3, 4), (4, -3)]⟩,
  ⟨[(0, -12), (1, 6), (2, 6), (3, 36), (5, 36), (6, -42), (7, -42), (8, 6), (9, -3), (10, -3), (11, -18), (13, -18), (14, 21), (15, 21), (16, 5), (17, -1), (18, -4), (19, -18), (21, -20), (22, 21), (23, 21), (24, 8), (25, -4), (26, -4), (27, -24), (29, -24), (30, 28), (31, 28)], [(0, -3), (1, -3), (2, -2), (4, 1), (5, 1), (6, 3), (7, 2), (8, 1)], [(3, 145275), (5, -261495), (6, -174330), (8, 261495)]⟩,
  ⟨[(5, 6), (6, -6), (7, -6), (13, -3), (14, 3), (15, 3), (21, -3), (22, 3), (23, 3), (29, -4), (30, 4), (31, 4)], [(0, 33), (1, 21), (2, 20), (6, -33), (7, -21), (8, -20), (9, 6), (10, 3), (11, 3), (12, 24), (13, 16), (14, 16), (18, 9), (19, 6), (20, 6), (21, -18), (22, -12), (23, -12)], [(6, 261495), (8, -261495), (9, -261495), (11, 261495)]⟩,
  ⟨[(5, -6), (6, 6), (7, 6), (13, 3), (14, -3), (15, -3), (21, 7), (22, -4), (23, -4), (29, 4), (30, -4), (31, -4)], [(0, 126), (1, 129), (2, 126), (6, -258), (7, -255), (8, -208), (9, 27), (10, 27), (11, 27), (12, 45), (13, 45), (14, 45), (15, 66), (16, 63), (17, 41), (18, 36), (19, 36), (20, 36), (21, 3), (23, -22)], [(0, -9685), (1, 29055), (2, -29055), (3, -9685), (4, 29055), (5, -29055), (6, 87165), (7, -87165), (9, -87165), (10, 87165)]⟩,
  ⟨[(16, 87165), (17, 87165), (18, 87165), (21, 174330)], [(0, 3), (1, 5), (2, 8), (3, 3), (4, 2), (5, 2), (6, 3), (7, -1), (8, -4), (10, 3), (11, 3)], [(3, -4), (4, 4), (6, 3), (7, -3)]⟩,
  ⟨[(0, -12), (1, 6), (2, 6), (3, 36), (5, 36), (6, -42), (7, -42), (8, 6), (9, -3), (10, -3), (11, -18), (13, -18), (14, 21), (15, 21), (16, 8), (17, -4), (18, -4), (19, -24), (21, -24), (22, 28), (23, 28), (24, 8), (25, -4), (26, -4), (27, -24), (29, -24), (30, 28), (31, 28)], [(0, -3), (1, -4), (2, -3), (6, 3), (7, 4), (8, 3)], [(3, -174330), (5, 261495), (6, 174330), (8, -261495)]⟩,
  ⟨[(5, 15), (6, -24), (7, -15), (13, -3), (14, 3), (15, 3), (21, -4), (22, 4), (23, 4), (29, -4), (30, 4), (31, 4)], [(0, 54), (1, 25), (2, 54), (6, -54), (7, -43), (8, -54), (9, 27), (10, 23), (11, 27), (12, -63), (13, -45), (14, -35), (16, 9), (18, 21), (19, 6), (20, 14), (21, -21), (22, 9), (23, -14)], [(0, -9685), (1, 9685), (3, 19370), (4, -19370), (9, -29055), (10, 29055)]⟩,
  ⟨[(3, -784485), (4, 784485), (5, -4968405), (6, 8106345), (7, 4968405)], [(0, -39), (1, -39), (2, -26), (6, 33), (7, 33), (8, 22), (9, -9), (10, -9), (11, -6), (12, -15), (13, -15), (14, -10), (15, 3), (16, 3), (17, 2), (18, -12), (19, -12), (20, -8), (21, 24), (22, 24), (23, 16)], [(1, 1), (2, -1), (4, 1), (5, -1), (7, -3), (8, 3), (10, 3), (11, -3)]⟩,
  ⟨[(0, -3), (1, 6), (2, -3), (4, -9), (5, 45), (6, -78), (7, -51), (12, 9), (13, -51), (14, 78), (15, 51), (20, 12), (21, -68), (22, 104), (23, 68), (28, 12), (29, -68), (30, 104), (31, 68)], [(0, 6), (1, 6), (2, 6), (4, 1), (6, -6), (7, -7), (8, -6), (9, 3), (10, 3), (11, 3), (12, 3), (13, 3), (14, 3)], [(1, 87165), (2, -87165), (3, 29055), (4, 87165), (5, -87165)]⟩,
  ⟨[(20, 261495), (21, -1481805), (22, 2266290), (23, 1481805)], [(0, -6), (1, -5), (2, -6), (6, 6), (7, 5), (8, 6), (9, -3), (10, -3), (11, -3), (12, 12), (13, 8), (14, 8), (18, -3), (19, -2), (20, -2), (21, 3), (22, 2), (23, 2)], [(6, 1), (7, -3), (8, 3), (9, -1), (10, 3), (11, -3)]⟩,
  ⟨[(17, 6), (18, 3), (19, 9), (21, 10), (22, -4), (23, -4), (25, 6), (26, 3), (27, 9), (29, 10), (30, -4), (31, -4)], [(0, 2), (1, 2), (2, 2), (6, -2), (7, -2), (8, -2), (9, 1), (10, 1), (11, 1)], [(1, -261495), (2, 348660), (4, 522990), (5, -697320), (10, -784485), (11, 1045980)]⟩,
  ⟨[(0, 1), (1, 1), (2, 1), (4, 1), (5, -5), (6, 11), (7, 7)], [(0, -3), (1, -1), (6, -3), (7, -5), (8, -4), (10, 1), (11, 1), (13, 1), (14, 1), (15, 3), (16, 3), (17, 2), (21, 3), (22, 3), (23, 2)], [(0, -784485), (2, 784485), (3, -784485), (5, 784485)]⟩,
  ⟨[(0, -9), (1, 9), (3, 18), (5, 3), (6, -21), (7, -21), (13, 9), (21, 9), (24, 3), (25, -3), (27, -6), (29, 5), (30, 7), (31, 7)], [(0, -3), (1, -3), (2, -2), (4, 1), (5, 1), (6, -3), (7, -4), (8, -3), (15, 3), (16, 3), (17, 2), (21, 3), (22, 3), (23, 2)], [(0, -58110), (2, 87165), (3, -29055), (5, 87165)]⟩,
  ⟨[(0, -6), (1, 12), (2, -6), (5, -12), (8, 3), (9, -6), (10, 3), (13, 6), (16, 4), (17, -8), (18, 4), (21, 8), (24, 4), (25, -8), (26, 4), (29, 8)], [(3, -3), (4, -4), (5, -3), (6, 3), (7, 4), (8, 3)], [(3, 29055)]⟩,
  ⟨[(24, 1), (25, -2), (26, 1), (29, 2)], [(0, -30), (1, -30), (2, -30), (3, 3), (4, 4), (5, 3), (6, 27), (7, 26), (8, 27), (9, -6), (10, -6), (11, -6), (12, -36), (13, -36), (14, -32), (18, -6), (19, -6), (20, -7), (21, 15), (22, 15), (23, 16)], [(3, 116220), (9, -87165)]⟩,
  ⟨[(0, -6), (1, 3), (2, 3), (3, 18), (5, 21), (6, -24), (7, -24), (13, -3), (14, 3), (15, 3), (21, -7), (22, 4), (23, 4), (24, -1), (25, -4), (26, -4), (27, -6), (29, -15), (30, 4), (31, 7)], [(12, 3), (13, 3), (14, 3), (18, -1), (19, -1), (20, -1), (21, 1), (22, 1), (23, 1)], [(3, -261495), (4, 784485), (5, -784485), (9, 261495), (10, -784485), (11, 784485)]⟩,
  ⟨[(0, -4), (1, -10), (2, -7), (3, -13), (5, -14), (8, 4), (9, 10), (10, 7), (11, 13), (13, 14), (16, 4), (17, 10), (18, 7), (19, 13), (21, 14), (24, 4), (25, 10), (26, 7), (27, 13), (29, 14)], [(0, 3), (1, 3), (2, 2), (3, 3), (4, 6), (5, 4), (6, 3)], [(3, 52299), (5, -52299)]⟩,
  ⟨[(5, 6), (6, -6), (7, -6), (13, -3), (14, 3), (15, 3), (21, -4), (22, 4), (23, 4), (29, -4), (30, 4), (31, 4)], [(0, -3), (1, -17), (2, -16), (6, 3), (7, 15), (8, 14), (10, -3), (11, -3), (13, -5), (14, -5), (16, 1), (17, 1), (19, -4), (20, -4), (22, 8), (23, 8)], [(0, 87165), (1, -87165), (3, 87165), (4, -87165), (6, -261495), (7, 261495), (9, 261495), (10, -261495)]⟩,
  ⟨[(5, -261495), (13, 261495), (21, 261495), (29, 261495)], [(0, -1), (1, -1), (2, -2), (3, -1), (4, -2), (5, -2), (6, -1), (8, -1), (17, 1), (23, 1)], [(0, -2), (2, 3), (3, -4), (5, 6)]⟩,
  ⟨[(5, -6), (6, 6), (7, 6), (13, 3), (14, -3), (15, -3), (21, 7), (22, -4), (23, -4), (29, 4), (30, -4), (31, -4)], [(6, -58110), (7, -58110), (8, -38740), (15, 29055), (16, 29055), (17, 19370), (21, 29055), (22, 29055), (23, 19370)], [(0, 16), (1, -75), (2, 84), (3, 16), (4, -75), (5, 84), (6, -198), (7, 225), (8, -27), (9, 198), (10, -225), (11, 27)]⟩
]

def L8_part1 : List (Term 32 24 12 ℤ) := [
  ⟨[(4, -3), (5, 20), (6, -32), (7, -20), (12, 3), (13, -20), (14, 32), (15, 20), (20, 3), (21, -20), (22, 32), (23, 20), (28, 3), (29, -20), (30, 32), (31, 20)], [(0, 3), (1, 3), (2, 8), (3, 3), (4, 6), (5, 2), (6, 3), (8, -4), (11, 3), (14, 3)], [(1, -87165), (2, 87165), (4, -174330), (5, 174330)]⟩,
  ⟨[(0, -6), (1, 3), (2, 3), (3, 18), (5, 18), (6, -21), (7, -21), (24, 3), (25, -3), (27, -6), (29, -4), (30, 7), (31, 7)], [(0, -33), (1, -33), (2, -32), (4, 1), (5, 1), (6, 27), (7, 26), (8, 27), (9, -6), (10, -6), (11, -6), (12, -24), (13, -24), (14, -24), (15, 3), (16, 3), (17, 2), (18, -9), (19, -9), (20, -9), (21, 21), (22, 21), (23, 20)], [(0, 58110), (2, -87165), (3, -232440), (5, 174330), (9, 261495), (11, -261495)]⟩,
  ⟨[(0, -6), (1, -6), (2, -6), (5, -12), (8, 3), (9, 3), (10, 3), (13, 6), (16, 4), (17, 4), (18, 4), (21, 8), (24, 4), (25, 4), (26, 4), (29, 8)], [(0, 3), (1, 4), (2, 3), (3, 3), (4, 4), (5, 3), (6, 3), (7, 4), (8, 3)], [(3, -87165), (4, 87165)]⟩,
  ⟨[(3, -3), (4, 3), (5, -18), (6, 30), (7, 18), (24, 1), (25, 1), (26, 1), (27, 1), (29, 1), (30, 1), (31, 1)], [(0, 9), (1, 9), (2, 6), (6, -3), (7, -3), (8, -2), (9, 3), (10, 3), (11, 2), (12, -9), (13, -9), (14, -6), (15, -3), (16, -3), (17, -2), (18, 3), (19, 3), (20, 2), (21, -6), (22, -6), (23, -4)], [(3, -784485), (5, 784485), (9, 784485), (11, -784485)]⟩,
  ⟨[(5, 1), (6, -1), (7, -1), (13, -1), (14, 1), (15, 1), (21, -1), (22, 1), (23, 1), (29, -1), (30, 1), (31, 1)], [(0, -3), (1, -3), (2, 28), (3, -3), (4, -6), (5, -5), (6, -3), (8, -29), (11, 6), (14, 24), (20, 9), (23, -18)], [(3, 348660), (5, -348660), (9, -261495), (11, 261495)]⟩,
  ⟨[(5, 6), (6, -6), (7, -6), (13, -3), (14, 3), (15, 3), (20, 3), (21, -24), (22, 36), (23, 24), (29, -4), (30, 4), (31, 4)], [(0, -6), (1, -5), (2, -6), (6, 6), (7, 5), (8, 6), (9, -3), (10, -3), (11, -3), (12, 9), (13, 6), (14, 6), (18, -3), (19, -2), (20, -2), (21, 3), (22, 2), (23, 2)], [(6, -261495), (7, 261495), (9, 261495), (10, -261495)]⟩,
  ⟨[(0, -1), (1, 5), (2, 2), (3, 8), (5, 9), (6, -5), (7, -5), (8, 1), (9, -5), (10, -2), (11, -8), (13, -9), (14, 5), (15, 5), (16, 1), (17, -5), (18, -2), (19, -8), (21, -9), (22, 5), (23, 5), (24, 1), (25, -5), (26, -2), (27, -8), (29, -9), (30, 5), (31, 5)], [(0, -3), (1, -3), (2, -2), (3, -3), (4, -6), (5, -9), (6, -3), (8, 5)], [(3, -52299), (5, 52299)]⟩,
  ⟨[(0, -6), (1, 3), (2, 3), (3, 18), (5, 21), (6, -24), (7, -24), (13, -3), (14, 3), (15, 3), (21, -4), (22, 4), (23, 4), (29, -4), (30, 4), (31, 4)], [(0, -42), (1, -43), (2, -42), (6, 36), (7, 37), (8, 36), (9, -9), (10, -9), (11, -9), (12, -15), (13, -15), (14, -15), (15, 3), (16, 3), (17, 3), (18, -12), (19, -12), (20, -12), (21, 24), (22, 24), (23, 24)], [(0, -87165), (1, 87165), (3, 87165), (4, 87165), (5, -261495), (6, 87165), (7, -261495), (8, 261495), (9, -261495), (10, 261495)]⟩,
  ⟨[(3, 369), (4, -369), (5, 1713), (6, -3189), (7, -1713), (24, -469), (25, -565), (26, -469), (27, -123), (28, 27), (29, -965), (30, 231), (31, 27)], [(12, 87165), (13, 87165), (14, 58110)], [(7, -1), (8, 1), (10, 1), (11, -1)]⟩,
  ⟨[(5, 1), (6, -2), (7, -1), (13, -1), (14, 2), (15, 1), (21, -1), (22, 2), (23, 1), (29, -1), (30, 2), (31, 1)], [(0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 1), (8, 1), (14, 4), (20, -1), (23, 1)], [(3, -1045980), (4, 3137940), (5, -3137940), (9, 784485), (10, -2353455), (11, 2353455)]⟩,
  ⟨[(0, 126), (1, -63), (2, -63), (3, -378), (5, -459), (6, 540), (7, 522), (13, 81), (14, -99), (15, -81), (20, 6), (21, 131), (22, -68), (23, -68), (24, -36), (25, 27), (26, 27), (27, 126), (29, 219), (30, -246), (31, -228)], [(0, -295), (1, -287), (2, -295), (6, 295), (7, 287), (8, 295), (9, -81), (10, -81), (11, -81), (12, -23), (13, -55), (14, -55), (18, -100), (19, -92), (20, -92), (21, 157), (22, 149), (23, 149)], [(6, 1170), (8, -1755), (9, -1170), (11, 1755)]⟩,
  ⟨[(0, 261495), (1, 261495), (2, 261495), (5, 522990)], [(0, 3), (1, 5), (2, 8), (3, 3), (4, 2), (5, 2), (6, 3), (7, -7), (8, -4), (10, 3), (11, 3), (13, 3), (14, 3), (16, 3), (22, 3)], [(0, 1), (1, -1), (3, 2), (4, -2)]⟩,
  ⟨[(17, 522990), (18, 261495), (19, 784485), (21, 871650), (22, -348660), (23, -348660)], [(0, -3), (1, -3), (2, -2), (6, 3), (7, 3), (8, 2)], [(1, -3), (2, 4), (4, -3), (5, 4), (7, 9), (8, -12), (10, -9), (11, 12)]⟩,
  ⟨[(5, -9), (6, 18), (7, 9), (13, 9), (14, -18), (15, -9), (20, 3), (21, -8), (22, 8), (23, 8), (28, 3), (29, -8), (30, 8), (31, 8)], [(0, -6), (1, -6), (2, -6), (4, -1), (6, 6), (7, 7), (8, 6), (9, -3), (10, -3), (11, -3), (12, 9), (13, 9), (14, 5), (18, -3), (19, -3), (20, -2), (21, 3), (22, 3), (23, 2)], [(1, 87165), (2, -87165), (3, 116220), (4, -174330), (5, 174330), (9, -87165), (10, 261495), (11, -261495)]⟩,
  ⟨[(0, -6), (1, 3), (2, 3), (3, 18), (5, 21), (6, -24), (7, -24), (13, -3), (14, 3), (15, 3), (16, 1), (17, 4), (18, 4), (19, 6), (21, 4), (22, 4), (23, 1), (29, -4), (30, 4), (31, 4)], [(0, 6), (1, 5), (2, 6), (6, -6), (7, -5), (8, -6), (9, 3), (10, 3), (11, 3)], [(3, 87165), (4, -261495), (5, 261495), (6, -87165), (7, 261495), (8, -261495)]⟩,
  ⟨[(3, 9), (4, -9), (5, 57), (6, -93), (7, -57), (11, -9), (12, 9), (13, -57), (14, 93), (15, 57), (19, -12), (20, 12), (21, -76), (22, 124), (23, 76), (27, -12), (28, 12), (29, -76), (30, 124), (31, 76)], [(0, 6), (1, 8), (2, 6), (6, -6), (7, -8), (8, -6), (9, 3), (10, 4), (11, 3)], [(4, 261495), (5, -261495), (7, -261495), (8, 261495)]⟩,
  ⟨[(0, 12), (1, -6), (2, -6), (3, -36), (5, -42), (6, 48), (7, 48), (13, 6), (14, -6), (15, -6), (21, 14), (22, -8), (23, -8), (24, 9), (25, -9), (27, -18), (29, 2), (30, 13), (31, 13)], [(0, 58), (1, 58), (2, 58), (6, -66), (7, -66), (8, -66), (9, 10), (10, 10), (11, 10), (12, 68), (13, 68), (14, 68), (15, 4), (16, 4), (17, 4), (18, 17), (19, 17), (20, 17), (21, -34), (22, -34), (23, -34)], [(0, 13410), (2, -20115), (3, -26820), (5, 40230), (9, 40230), (11, -60345)]⟩,
  ⟨[(0, 6), (1, -3), (2, -3), (3, -18), (5, -21), (6, 24), (7, 24), (13, 3), (14, -3), (15, -3), (21, 7), (22, -4), (23, -4), (29, 4), (30, -4), (31, -4)], [(0, -17), (1, -17), (2, -16), (6, 15), (7, 15), (8, 14), (9, -3), (10, -3), (11, -3), (12, -5), (13, -5), (14, -5), (15, 1), (16, 1), (17, 1), (18, -4), (19, -4), (20, -4), (21, 8), (22, 8), (23, 8)], [(0, -87165), (1, 261495), (2, -261495), (3, -87165), (4, 261495), (5, -261495), (6, 261495), (7, -784485), (8, 784485), (9, -261495), (10, 784485), (11, -784485)]⟩,
  ⟨[(3, 9), (4, -9), (5, 54), (6, -90), (7, -54), (11, -9), (12, 9), (13, -54), (14, 90), (15, 54), (16, -1), (17, 2), (18, -1), (19, -9), (20, 12), (21, -73), (22, 116), (23, 71), (24, -1), (25, 2), (26, -1), (27, -9), (28, 12), (29, -73), (30, 116), (31, 71)], [(0, 6), (1, 6), (2, 6), (4, 1), (6, -6), (7, -7), (8, -6), (9, 3), (10, 3), (11, 3)], [(3, -29055), (4, -261495), (5, 261495), (7, 261495), (8, -261495)]⟩,
  ⟨[(20, 3), (21, -17), (22, 26), (23, 17), (24, -1), (25, 2), (26, -1), (28, 3), (29, -19), (30, 26), (31, 17)], [(0, -6), (1, -6), (2, -6), (4, -1), (6, 6), (7, 7), (8, 6), (9, -3), (10, -3), (11, -3), (12, 12), (13, 12), (14, 8), (18, -3), (19, -3), (20, -2), (21, 3), (22, 3), (23, 2)], [(3, -116220), (7, 261495), (8, -261495), (9, 87165), (10, -261495), (11, 261495)]⟩,
  ⟨[(5, 3), (6, -6), (7, -3), (13, -3), (14, 6), (15, 3), (21, -3), (22, 6), (23, 3), (24, -1), (25, -1), (26, -1), (29, -5), (30, 6), (31, 3)], [(0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 2), (8, 1), (13, 4), (14, 4), (19, -1), (20, -1), (22, 1), (23, 1)], [(3, 1045980), (4, -1045980), (6, -522990), (8, 784485), (9, -261495), (10, 784485), (11, -784485)]⟩,
  ⟨[(0, 6), (1, -3), (2, -3), (3, -27), (4, 9), (5, -75), (6, 114), (7, 78), (13, 3), (14, -3), (15, -3), (21, 7), (22, -4), (23, -4), (25, 6), (26, 3), (27, 9), (29, 14), (30, -8), (31, -8)], [(0, -1), (1, -1), (6, -5), (7, -5), (8, -4), (9, 1), (10, 1), (11, 1), (15, 3), (16, 3), (17, 2), (21, 3), (22, 3), (23, 2)], [(1, 261495), (2, -348660), (3, -261495), (4, 261495), (5, -87165), (9, 261495), (11, -261495)]⟩,
  ⟨[(5, -15), (6, 24), (7, 15), (13, 3), (14, -3), (15, -3), (21, 7), (22, -4), (23, -4), (29, 7), (30, -4), (31, -4)], [(0, -6), (1, -5), (2, -6), (6, 6), (7, 7), (8, 6), (9, -3), (10, -3), (11, -3), (12, 9), (13, 9), (14, 9), (16, -1), (18, -3), (19, -3), (20, -3), (21, 3), (22, 2), (23, 3)], [(0, 58110), (2, -87165), (3, -203385), (4, 261495), (5, -87165), (9, 261495), (10, -261495)]⟩,
  ⟨[(0, 168), (1, 123), (2, 168), (4, -45), (5, 489), (6, 18), (13, 51), (14, -51), (15, -51), (21, 119), (22, -68), (23, -68), (29, 68), (30, -68), (31, -68)], [(0, -1), (1, -1), (6, -5), (7, -5), (8, -4), (9, 1), (10, 1), (11, 1), (12, 1), (13, 1), (14, 1), (15, 3), (16, 3), (17, 2), (21, 3), (22, 3), (23, 2)], [(0, -17433), (1, 52299), (2, -52299), (3, -17433), (4, 52299), (5, -52299)]⟩,
  ⟨[(5, 24), (6, -42), (7, -24), (13, -12), (14, 21), (15, 12), (21, -16), (22, 28), (23, 16), (29, -16), (30, 28), (31, 16)], [(0, -6), (1, -8), (2, -6), (6, 6), (7, 8), (8, 6), (9, -3), (10, -4), (11, -3), (12, 9), (13, 12), (14, 9), (18, -3), (19, -4), (20, -3), (21, 3), (22, 4), (23, 3)], [(3, -261495), (4, 261495), (9, 261495), (10, -261495)]⟩,
  ⟨[(0, 3), (1, 3), (2, 3), (4, -3), (5, 26), (6, -32), (7, -20), (12, 3), (13, -20), (14, 32), (15, 20), (20, 3), (21, -20), (22, 32), (23, 20), (28, 3), (29, -20), (30, 32), (31, 20)], [(0, 3), (1, 9), (2, 8), (3, 3), (4, 3), (5, 2), (6, 3), (7, -3), (8, -4), (10, 3), (11, 3), (13, 3), (14, 3)], [(1, 87165), (2, -87165), (3, -87165), (4, 174330), (5, -87165)]⟩,
  ⟨[(3, -9), (4, 9), (5, -51), (6, 87), (7, 51), (13, -3), (14, 3), (15, 3), (21, -4), (22, 4), (23, 4), (29, -4), (30, 4), (31, 4)], [(0, -33), (1, -31), (2, -20), (6, 27), (7, 25), (8, 16), (9, -6), (10, -5), (11, -3), (12, -15), (13, -15), (14, -10), (15, 3), (16, 3), (17, 2), (18, -12), (19, -12), (20, -8), (21, 24), (22, 24), (23, 16)], [(0, 87165), (1, -87165), (3, -174330), (4, -87165), (5, 261495), (7, 261495), (8, -261495), (9, 261495), (10, -261495)]⟩,
  ⟨[(0, 2), (1, -1), (2, -1), (3, -6), (5, -5), (6, 6), (7, 6), (8, -2), (9, 1), (10, 1), (11, 6), (13, 5), (14, -6), (15, -6), (16, -2), (17, 1), (18, 1), (19, 6), (21, 5), (22, -6), (23, -6), (24, -2), (25, 1), (26, 1), (27, 6), (29, 5), (30, -6), (31, -6)], [(0, -1), (1, -1), (2, -2), (3, -1), (4, -2), (5, -2), (6, -1), (8, 1)], [(3, -697320), (5, 1045980), (6, 522990), (8, -784485)]⟩,
  ⟨[(3, 3), (4, -3), (5, 17), (6, -29), (7, -17), (11, -3), (12, 3), (13, -17), (14, 29), (15, 17), (16, 1), (17, 1), (18, 1), (19, -3), (20, 3), (21, -15), (22, 29), (23, 17), (24, 1), (25, 1), (26, 1), (27, -3), (28, 3), (29, -15), (30, 29), (31, 17)], [(0, 3), (1, 9), (2, 8), (3, 3), (4, 3), (5, 2), (6, 3), (7, -3), (8, -4), (10, 3), (11, 3)], [(3, 87165), (4, -348660), (5, 261495), (7, 261495), (8, -261495)]⟩,
  ⟨[(0, 1), (1, 4), (2, 4), (3, 6), (5, 11), (7, -3), (8, -1), (9, -4), (10, -4), (11, -6), (13, -11), (15, 3), (16, -1), (17, -4), (18, -4), (19, -6), (21, -11), (23, 3), (24, -1), (25, -4), (26, -4), (27, -6), (29, -11), (31, 3)], [(0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 1), (8, 1)], [(3, -87165), (4, 261495), (5, -261495)]⟩,
  ⟨[(3, -18), (4, 18), (5, -93), (6, 165), (7, 93), (24, 13), (25, 19), (26, 13), (27, 6), (29, 23), (30, -3), (31, 3)], [(0, 18), (1, 54), (2, 18), (6, -18), (7, -54), (8, -18), (9, 9), (10, 18), (11, 9), (12, 78), (13, 102), (14, 52), (18, -27), (19, -18), (20, -18), (21, 27), (22, 9), (23, 18)], [(7, -29055), (8, 29055), (10, 29055), (11, -29055)]⟩,
  ⟨[(1, -18), (2, -9), (3, -27), (5, -30), (6, 12), (7, 12), (25, 6), (26, 3), (27, 9), (29, 10), (30, -4), (31, -4)], [(0, -3), (1, -3), (2, -2), (6, -3), (7, -3), (8, -2), (15, 3), (16, 3), (17, 2), (21, 3), (22, 3), (23, 2)], [(1, -261495), (2, 348660), (4, -261495), (5, 348660)]⟩,
  ⟨[(0, 9), (1, 9), (2, 9), (5, 12), (6, 24), (7, 15), (13, 3), (14, -3), (15, -3), (21, 7), (22, -4), (23, -4), (29, 4), (30, -4), (31, -4)], [(0, -96), (1, -91), (2, -30), (6, -300), (7, -295), (8, -234), (9, 51), (10, 51), (11, 51), (12, 51), (13, 51), (14, 51), (15, 198), (16, 193), (17, 132), (21, 198), (22, 193), (23, 132)], [(0, 5811), (1, -17433), (2, 17433), (3, 5811), (4, -17433), (5, 17433)]⟩
]

def L8_terms : List (Term 32 24 12 ℤ) :=
  L8_part0 ++ L8_part1

theorem L8_slice0 : checkSlice L8_terms 0 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 0) = true :=
  checkSlice_of_pack 1099511627776 L8_terms 0 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 0) (by decide +kernel) (by decide +kernel)

theorem L8_slice1 : checkSlice L8_terms 1 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 1) = true :=
  checkSlice_of_pack 1099511627776 L8_terms 1 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 1) (by decide +kernel) (by decide +kernel)

theorem L8_slice2 : checkSlice L8_terms 2 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 2) = true :=
  checkSlice_of_pack 1099511627776 L8_terms 2 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 2) (by decide +kernel) (by decide +kernel)

theorem L8_slice3 : checkSlice L8_terms 3 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 3) = true :=
  checkSlice_of_pack 1099511627776 L8_terms 3 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 3) (by decide +kernel) (by decide +kernel)

theorem L8_slice4 : checkSlice L8_terms 4 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 4) = true :=
  checkSlice_of_pack 1099511627776 L8_terms 4 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 4) (by decide +kernel) (by decide +kernel)

theorem L8_slice5 : checkSlice L8_terms 5 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 5) = true :=
  checkSlice_of_pack 1099511627776 L8_terms 5 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 5) (by decide +kernel) (by decide +kernel)

theorem L8_slice6 : checkSlice L8_terms 6 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 6) = true :=
  checkSlice_of_pack 1099511627776 L8_terms 6 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 6) (by decide +kernel) (by decide +kernel)

theorem L8_slice7 : checkSlice L8_terms 7 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 7) = true :=
  checkSlice_of_pack 1099511627776 L8_terms 7 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 7) (by decide +kernel) (by decide +kernel)

theorem L8_slice8 : checkSlice L8_terms 8 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 8) = true :=
  checkSlice_of_pack 1099511627776 L8_terms 8 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 8) (by decide +kernel) (by decide +kernel)

theorem L8_slice9 : checkSlice L8_terms 9 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 9) = true :=
  checkSlice_of_pack 1099511627776 L8_terms 9 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 9) (by decide +kernel) (by decide +kernel)

theorem L8_slice10 : checkSlice L8_terms 10 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 10) = true :=
  checkSlice_of_pack 1099511627776 L8_terms 10 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 10) (by decide +kernel) (by decide +kernel)

theorem L8_slice11 : checkSlice L8_terms 11 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 11) = true :=
  checkSlice_of_pack 1099511627776 L8_terms 11 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 11) (by decide +kernel) (by decide +kernel)

theorem L8_slice12 : checkSlice L8_terms 12 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 12) = true :=
  checkSlice_of_pack 1099511627776 L8_terms 12 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 12) (by decide +kernel) (by decide +kernel)

theorem L8_slice13 : checkSlice L8_terms 13 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 13) = true :=
  checkSlice_of_pack 1099511627776 L8_terms 13 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 13) (by decide +kernel) (by decide +kernel)

theorem L8_slice14 : checkSlice L8_terms 14 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 14) = true :=
  checkSlice_of_pack 1099511627776 L8_terms 14 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 14) (by decide +kernel) (by decide +kernel)

theorem L8_slice15 : checkSlice L8_terms 15 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 15) = true :=
  checkSlice_of_pack 1099511627776 L8_terms 15 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 15) (by decide +kernel) (by decide +kernel)

theorem L8_slice16 : checkSlice L8_terms 16 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 16) = true :=
  checkSlice_of_pack 1099511627776 L8_terms 16 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 16) (by decide +kernel) (by decide +kernel)

theorem L8_slice17 : checkSlice L8_terms 17 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 17) = true :=
  checkSlice_of_pack 1099511627776 L8_terms 17 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 17) (by decide +kernel) (by decide +kernel)

theorem L8_slice18 : checkSlice L8_terms 18 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 18) = true :=
  checkSlice_of_pack 1099511627776 L8_terms 18 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 18) (by decide +kernel) (by decide +kernel)

theorem L8_slice19 : checkSlice L8_terms 19 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 19) = true :=
  checkSlice_of_pack 1099511627776 L8_terms 19 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 19) (by decide +kernel) (by decide +kernel)

theorem L8_slice20 : checkSlice L8_terms 20 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 20) = true :=
  checkSlice_of_pack 1099511627776 L8_terms 20 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 20) (by decide +kernel) (by decide +kernel)

theorem L8_slice21 : checkSlice L8_terms 21 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 21) = true :=
  checkSlice_of_pack 1099511627776 L8_terms 21 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 21) (by decide +kernel) (by decide +kernel)

theorem L8_slice22 : checkSlice L8_terms 22 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 22) = true :=
  checkSlice_of_pack 1099511627776 L8_terms 22 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 22) (by decide +kernel) (by decide +kernel)

theorem L8_slice23 : checkSlice L8_terms 23 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 23) = true :=
  checkSlice_of_pack 1099511627776 L8_terms 23 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 23) (by decide +kernel) (by decide +kernel)

theorem L8_slice24 : checkSlice L8_terms 24 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 24) = true :=
  checkSlice_of_pack 1099511627776 L8_terms 24 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 24) (by decide +kernel) (by decide +kernel)

theorem L8_slice25 : checkSlice L8_terms 25 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 25) = true :=
  checkSlice_of_pack 1099511627776 L8_terms 25 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 25) (by decide +kernel) (by decide +kernel)

theorem L8_slice26 : checkSlice L8_terms 26 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 26) = true :=
  checkSlice_of_pack 1099511627776 L8_terms 26 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 26) (by decide +kernel) (by decide +kernel)

theorem L8_slice27 : checkSlice L8_terms 27 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 27) = true :=
  checkSlice_of_pack 1099511627776 L8_terms 27 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 27) (by decide +kernel) (by decide +kernel)

theorem L8_slice28 : checkSlice L8_terms 28 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 28) = true :=
  checkSlice_of_pack 1099511627776 L8_terms 28 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 28) (by decide +kernel) (by decide +kernel)

theorem L8_slice29 : checkSlice L8_terms 29 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 29) = true :=
  checkSlice_of_pack 1099511627776 L8_terms 29 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 29) (by decide +kernel) (by decide +kernel)

theorem L8_slice30 : checkSlice L8_terms 30 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 30) = true :=
  checkSlice_of_pack 1099511627776 L8_terms 30 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 30) (by decide +kernel) (by decide +kernel)

theorem L8_slice31 : checkSlice L8_terms 31 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 31) = true :=
  checkSlice_of_pack 1099511627776 L8_terms 31 ((mmTarget 4 8 3 784485 0 (fun _ => [])) 31) (by decide +kernel) (by decide +kernel)

theorem L8_checked : check L8_terms (mmTarget 4 8 3 784485 0 (fun _ => [])) = true := by
  rw [check_eq_true_iff]
  intro i
  fin_cases i
  · exact L8_slice0
  · exact L8_slice1
  · exact L8_slice2
  · exact L8_slice3
  · exact L8_slice4
  · exact L8_slice5
  · exact L8_slice6
  · exact L8_slice7
  · exact L8_slice8
  · exact L8_slice9
  · exact L8_slice10
  · exact L8_slice11
  · exact L8_slice12
  · exact L8_slice13
  · exact L8_slice14
  · exact L8_slice15
  · exact L8_slice16
  · exact L8_slice17
  · exact L8_slice18
  · exact L8_slice19
  · exact L8_slice20
  · exact L8_slice21
  · exact L8_slice22
  · exact L8_slice23
  · exact L8_slice24
  · exact L8_slice25
  · exact L8_slice26
  · exact L8_slice27
  · exact L8_slice28
  · exact L8_slice29
  · exact L8_slice30
  · exact L8_slice31

theorem L8_length : L8_terms.length = 73 := by
  decide +kernel

theorem L8_rank_le (S : Type) [CommRing S] (hD : IsUnit ((784485 : ℤ) : S)) :
    tensorRank (Tensor.matMul 4 8 3 : Tensor _ _ _ S) ≤ 73 :=
  (rank_le_of_check (m := 4) (n := 8) (p := 3) 784485 0 (fun _ => []) L8_terms L8_checked S
    (by simp) hD).trans_eq
    L8_length

/-! A decomposition of `⟨2, 2, 2⟩` into 7 products with integer coefficients. -/

def L9_part0 : List (Term 4 4 4 ℤ) := [
  ⟨[(2, 1), (3, -1)], [(1, 1)], [(1, -1), (3, 1)]⟩,
  ⟨[(0, 1), (2, 1), (3, -1)], [(1, 1), (2, 1), (3, 1)], [(1, 1), (2, -1)]⟩,
  ⟨[(0, 1), (1, -1), (2, 1), (3, -1)], [(2, 1), (3, 1)], [(1, -1)]⟩,
  ⟨[(1, 1)], [(2, 1)], [(0, 1), (1, -1)]⟩,
  ⟨[(0, 1), (2, 1)], [(0, 1), (1, 1), (2, 1), (3, 1)], [(2, 1)]⟩,
  ⟨[(0, 1)], [(0, 1)], [(0, 1), (2, -1)]⟩,
  ⟨[(3, 1)], [(1, 1), (3, 1)], [(2, -1), (3, 1)]⟩
]

def L9_terms : List (Term 4 4 4 ℤ) :=
  L9_part0

theorem L9_slice0 : checkSlice L9_terms 0 ((mmTarget 2 2 2 1 0 (fun _ => [])) 0) = true :=
  checkSlice_of_pack 64 L9_terms 0 ((mmTarget 2 2 2 1 0 (fun _ => [])) 0) (by decide +kernel) (by decide +kernel)

theorem L9_slice1 : checkSlice L9_terms 1 ((mmTarget 2 2 2 1 0 (fun _ => [])) 1) = true :=
  checkSlice_of_pack 64 L9_terms 1 ((mmTarget 2 2 2 1 0 (fun _ => [])) 1) (by decide +kernel) (by decide +kernel)

theorem L9_slice2 : checkSlice L9_terms 2 ((mmTarget 2 2 2 1 0 (fun _ => [])) 2) = true :=
  checkSlice_of_pack 64 L9_terms 2 ((mmTarget 2 2 2 1 0 (fun _ => [])) 2) (by decide +kernel) (by decide +kernel)

theorem L9_slice3 : checkSlice L9_terms 3 ((mmTarget 2 2 2 1 0 (fun _ => [])) 3) = true :=
  checkSlice_of_pack 64 L9_terms 3 ((mmTarget 2 2 2 1 0 (fun _ => [])) 3) (by decide +kernel) (by decide +kernel)

theorem L9_checked : check L9_terms (mmTarget 2 2 2 1 0 (fun _ => [])) = true := by
  rw [check_eq_true_iff]
  intro i
  fin_cases i
  · exact L9_slice0
  · exact L9_slice1
  · exact L9_slice2
  · exact L9_slice3

theorem L9_length : L9_terms.length = 7 := by
  decide +kernel

theorem L9_rank_le (S : Type) [CommRing S] :
    tensorRank (Tensor.matMul 2 2 2 : Tensor _ _ _ S) ≤ 7 :=
  (rank_le_of_check (m := 2) (n := 2) (p := 2) 1 0 (fun _ => []) L9_terms L9_checked S
    (by simp) (by simp)).trans_eq
    L9_length

/-! A decomposition of `8` times `⟨4, 4, 4⟩` into 48 products with integer coefficients. -/

def L10_part0 : List (Term 16 16 16 ℤ) := [
  ⟨[(0, -1), (1, 1), (2, 1), (3, 1), (4, -1), (5, 1), (6, 1), (7, 1), (8, 1), (9, -1), (10, -1), (11, -1), (12, -1), (13, 1), (14, 1), (15, 1)], [(8, -2), (12, -2)], [(8, 1), (9, -1), (11, 1), (12, -1), (13, 1), (15, -1)]⟩,
  ⟨[(0, -4), (4, 4), (8, 4), (12, -4)], [(1, 1), (3, 1), (5, -1), (7, -1)], [(0, -1), (3, -1), (4, 1), (7, 1)]⟩,
  ⟨[(2, 1), (6, -1), (10, -1), (14, -1)], [(1, 4), (9, 4)], [(5, -1), (6, 1), (13, -1), (14, 1)]⟩,
  ⟨[(2, -1), (3, -1), (6, -1), (7, -1), (10, 1), (11, -1), (14, 1), (15, -1)], [(9, 2), (10, 2), (12, 2), (14, -2)], [(1, -2), (2, 1), (3, 1), (5, -2), (6, 1), (7, 1), (10, 1), (11, -1), (14, 1), (15, -1)]⟩,
  ⟨[(0, -1), (1, -1), (2, -1), (3, 1), (4, 1), (5, 1), (6, 1), (7, -1), (8, -1), (9, -1), (10, -1), (11, 1), (12, -1), (13, -1), (14, -1), (15, 1)], [(0, 1), (2, -1), (3, -1), (4, 1), (6, -1), (7, -1)], [(11, 2), (15, 2)]⟩,
  ⟨[(0, 1), (1, 1), (2, -1), (3, 1), (4, -1), (5, -1), (6, 1), (7, -1), (8, -1), (9, -1), (10, 1), (11, -1), (12, 1), (13, 1), (14, -1), (15, 1)], [(5, 2), (7, 2), (13, 2), (15, 2)], [(4, 1), (5, -1), (6, 1), (12, -1), (13, 1), (14, -1)]⟩,
  ⟨[(3, 1), (7, -1), (11, -1), (15, -1)], [(5, -4), (13, 4)], [(1, 1), (3, -1), (9, -1), (11, 1)]⟩,
  ⟨[(0, -1), (1, -1), (2, -1), (3, 1), (4, 1), (5, 1), (6, 1), (7, -1), (8, -1), (9, -1), (10, -1), (11, 1), (12, 1), (13, 1), (14, 1), (15, -1)], [(0, 1), (3, -1), (8, 1), (11, -1)], [(7, -2), (15, -2)]⟩,
  ⟨[(2, 1), (3, 1), (6, -1), (7, -1), (8, 1), (9, -1), (12, 1), (13, -1)], [(0, -1), (1, -1), (2, 1), (3, 1), (4, 1), (5, 1), (6, -1), (7, -1), (8, 1), (9, -1), (10, -1), (11, -1), (12, 1), (13, -1), (14, -1), (15, -1)], [(0, 1), (1, -1), (2, -1), (3, 1), (4, -1), (5, 1), (6, 1), (7, -1), (8, 1), (9, -1), (10, 1), (11, 1), (12, 1), (13, -1), (14, 1), (15, 1)]⟩,
  ⟨[(0, 4), (4, 4), (8, 4), (12, -4)], [(1, 1), (2, 1), (3, 1), (9, -1), (10, -1), (11, -1)], [(0, 1), (3, 1), (8, 1), (11, 1)]⟩,
  ⟨[(0, -1), (1, -1), (2, -1), (3, 1), (4, 1), (5, 1), (6, 1), (7, -1), (8, 1), (9, 1), (10, 1), (11, -1), (12, -1), (13, -1), (14, -1), (15, 1)], [(5, 1), (7, 1), (13, -1), (15, -1)], [(3, -2), (11, 2)]⟩,
  ⟨[(1, 1), (3, 1), (4, -1), (6, 1), (9, 1), (11, 1), (12, -1), (14, 1)], [(0, -1), (1, -1), (2, -1), (3, 1), (4, 1), (5, -1), (6, -1), (7, -1), (8, 1), (9, 1), (10, 1), (11, -1), (12, 1), (13, -1), (14, -1), (15, -1)], [(0, 2), (1, -2), (2, 1), (3, 1), (6, 1), (7, -1), (8, 2), (9, -2), (10, 1), (11, 1), (14, 1), (15, -1)]⟩,
  ⟨[(2, 4), (6, -4), (10, 4), (14, 4)], [(0, 1), (2, -1), (3, -1), (8, -1), (10, 1), (11, 1)], [(1, -1), (2, 1), (9, -1), (10, 1)]⟩,
  ⟨[(2, 4), (6, 4), (10, -4), (14, -4)], [(8, 1), (10, -1), (12, -1), (14, 1)], [(1, 1), (2, -1), (5, 1), (6, -1)]⟩,
  ⟨[(0, -1), (2, -1), (4, -1), (6, 1), (8, 1), (10, 1), (12, -1), (14, 1)], [(1, 2), (8, -2)], [(0, 1), (1, -1), (2, 1), (3, 1), (4, -1), (5, -1), (6, 1), (7, -1), (8, -1), (9, 1), (10, -1), (11, -1), (12, -1), (13, -1), (14, 1), (15, -1)]⟩,
  ⟨[(0, -1), (1, -1), (2, 1), (3, -1), (4, 1), (5, 1), (6, -1), (7, 1), (8, -1), (9, -1), (10, 1), (11, -1), (12, 1), (13, 1), (14, -1), (15, 1)], [(0, 2), (3, -2), (8, -2), (11, 2)], [(0, -1), (1, 1), (2, -1), (8, -1), (9, 1), (10, -1)]⟩,
  ⟨[(0, 1), (1, 1), (4, 1), (5, 1), (8, -1), (9, 1), (12, -1), (13, 1)], [(1, -2), (2, -2), (4, 2), (6, -2)], [(2, -1), (3, 1), (6, -1), (7, 1), (8, 2), (10, 1), (11, 1), (12, 2), (14, 1), (15, 1)]⟩,
  ⟨[(0, -1), (1, 1), (2, 1), (3, 1), (4, -1), (5, 1), (6, 1), (7, 1), (8, 1), (9, -1), (10, -1), (11, -1), (12, 1), (13, -1), (14, -1), (15, -1)], [(4, 2), (6, -2), (12, 2), (14, -2)], [(4, 1), (5, -1), (7, 1), (12, -1), (13, 1), (15, -1)]⟩,
  ⟨[(1, 1), (3, 1), (4, -1), (6, 1), (9, -1), (11, -1), (12, 1), (14, -1)], [(0, 1), (1, -1), (2, -1), (3, -1), (4, 1), (5, 1), (6, -1), (7, 1), (8, -1), (9, 1), (10, 1), (11, 1), (12, 1), (13, 1), (14, -1), (15, 1)], [(2, -1), (3, 1), (4, -2), (5, 2), (6, -1), (7, -1), (10, 1), (11, -1), (12, 2), (13, -2), (14, 1), (15, 1)]⟩,
  ⟨[(0, -1), (1, 1), (2, -1), (3, -1), (4, -1), (5, 1), (6, -1), (7, -1), (8, 1), (9, -1), (10, 1), (11, 1), (12, 1), (13, -1), (14, 1), (15, 1)], [(4, -1), (6, 1), (12, 1), (14, -1)], [(2, 2), (10, -2)]⟩,
  ⟨[(2, 4), (6, -4), (10, -4), (14, 4)], [(9, 1), (11, 1), (13, 1), (15, 1)], [(9, -1), (10, 1), (13, 1), (14, -1)]⟩,
  ⟨[(0, 1), (2, 1), (5, -1), (7, 1), (8, 1), (10, 1), (13, -1), (15, 1)], [(0, 1), (1, 1), (2, 1), (3, -1), (4, -1), (5, 1), (6, 1), (7, 1), (8, 1), (9, 1), (10, 1), (11, -1), (12, 1), (13, -1), (14, -1), (15, -1)], [(2, 1), (3, -1), (6, -1), (7, -1), (10, 1), (11, -1), (14, -1), (15, -1)]⟩,
  ⟨[(3, -4), (7, 4), (11, -4), (15, -4)], [(4, 1), (6, -1), (7, -1), (12, 1), (14, -1), (15, -1)], [(5, 1), (7, -1), (13, -1), (15, 1)]⟩,
  ⟨[(0, 1), (1, -1), (2, 1), (3, 1), (4, -1), (5, 1), (6, -1), (7, -1), (8, 1), (9, -1), (10, 1), (11, 1), (12, 1), (13, -1), (14, 1), (15, 1)], [(0, 1), (2, -1), (3, -1), (4, -1), (6, 1), (7, 1)], [(2, -2), (6, 2)]⟩,
  ⟨[(0, 1), (1, 1), (4, -1), (5, -1), (10, 1), (11, -1), (14, 1), (15, -1)], [(0, 1), (1, 1), (2, -1), (3, -1), (4, 1), (5, 1), (6, -1), (7, -1), (8, -1), (9, 1), (10, 1), (11, 1), (12, 1), (13, -1), (14, -1), (15, -1)], [(0, -1), (1, 1), (2, -1), (3, -1), (4, 1), (5, -1), (6, 1), (7, 1), (8, -1), (9, 1), (10, -1), (11, 1), (12, -1), (13, 1), (14, -1), (15, 1)]⟩,
  ⟨[(0, 1), (1, -1), (2, 1), (3, 1), (4, 1), (5, -1), (6, 1), (7, 1), (8, 1), (9, -1), (10, 1), (11, 1), (12, -1), (13, 1), (14, -1), (15, -1)], [(9, -1), (10, -1), (11, -1), (13, -1), (14, -1), (15, -1)], [(10, -2), (14, 2)]⟩,
  ⟨[(1, 4), (5, 4), (9, 4), (13, 4)], [(1, -1), (2, -1), (5, -1), (6, -1)], [(8, -1), (10, -1), (12, -1), (14, -1)]⟩,
  ⟨[(2, -1), (3, -1), (6, -1), (7, -1), (8, -1), (9, 1), (12, 1), (13, -1)], [(0, -1), (1, 1), (2, 1), (3, 1), (4, 1), (5, -1), (6, -1), (7, -1), (8, -1), (9, -1), (10, -1), (11, -1), (12, -1), (13, -1), (14, -1), (15, -1)], [(0, 1), (1, -1), (2, 1), (3, 1), (4, 1), (5, -1), (6, 1), (7, 1), (8, 1), (9, -1), (10, -1), (11, 1), (12, -1), (13, 1), (14, 1), (15, -1)]⟩,
  ⟨[(0, 1), (1, -1), (2, -1), (3, -1), (4, -1), (5, 1), (6, 1), (7, 1), (8, -1), (9, 1), (10, 1), (11, 1), (12, -1), (13, 1), (14, 1), (15, 1)], [(1, -2), (5, 2)], [(0, 1), (1, -1), (3, 1), (4, -1), (5, 1), (7, -1)]⟩,
  ⟨[(3, 4), (7, 4), (11, 4), (15, 4)], [(9, -1), (10, -1), (13, 1), (14, 1)], [(1, 1), (3, -1), (5, 1), (7, -1)]⟩,
  ⟨[(1, 4), (5, -4), (9, 4), (13, -4)], [(0, 1), (3, -1), (4, -1), (7, 1)], [(0, -1), (2, -1), (4, 1), (6, 1)]⟩,
  ⟨[(0, -1), (2, -1), (5, 1), (7, -1), (8, 1), (10, 1), (13, -1), (15, 1)], [(0, -1), (1, 1), (2, 1), (3, 1), (4, -1), (5, -1), (6, 1), (7, -1), (8, -1), (9, 1), (10, 1), (11, 1), (12, 1), (13, 1), (14, -1), (15, 1)], [(2, -1), (3, -1), (6, 1), (7, -1), (10, 1), (11, 1), (14, -1), (15, 1)]⟩,
  ⟨[(0, -1), (1, -1), (2, 1), (3, -1), (4, 1), (5, 1), (6, -1), (7, 1), (8, 1), (9, 1), (10, -1), (11, 1), (12, 1), (13, 1), (14, -1), (15, 1)], [(1, -2), (5, -2)], [(8, 1), (9, -1), (10, 1), (12, 1), (13, -1), (14, 1)]⟩,
  ⟨[(2, 1), (3, 1), (6, -1), (7, -1), (10, -1), (11, 1), (14, 1), (15, -1)], [(8, 2), (11, -2), (13, -2), (15, -2)], [(2, 1), (3, -1), (6, -1), (7, 1), (9, -2), (10, 1), (11, 1), (13, 2), (14, -1), (15, -1)]⟩,
  ⟨[(0, 1), (1, 1), (4, 1), (5, 1), (10, 1), (11, -1), (14, -1), (15, 1)], [(0, 1), (1, -1), (2, -1), (3, -1), (4, 1), (5, -1), (6, -1), (7, -1), (8, 1), (9, 1), (10, 1), (11, 1), (12, -1), (13, -1), (14, -1), (15, -1)], [(0, 1), (1, -1), (2, 1), (3, -1), (4, 1), (5, -1), (6, 1), (7, -1), (8, 1), (9, -1), (10, 1), (11, 1), (12, -1), (13, 1), (14, -1), (15, -1)]⟩,
  ⟨[(0, 1), (1, -1), (2, 1), (3, 1), (4, 1), (5, -1), (6, 1), (7, 1), (8, 1), (9, -1), (10, 1), (11, 1), (12, 1), (13, -1), (14, 1), (15, 1)], [(1, -1), (2, -1), (9, -1), (10, -1)], [(6, -2), (14, -2)]⟩,
  ⟨[(1, -4), (5, -4), (9, -4), (13, 4)], [(5, -1), (6, -1), (7, -1), (13, -1), (14, -1), (15, -1)], [(4, 1), (6, 1), (12, -1), (14, -1)]⟩,
  ⟨[(1, 1), (3, 1), (5, 1), (7, -1), (9, 1), (11, 1), (13, -1), (15, 1)], [(4, 2), (6, -2), (7, -2), (13, -2), (14, -2), (15, -2)], [(0, -1), (1, 1), (2, -1), (3, -1), (4, 1), (5, 1), (6, 1), (7, -1), (8, -1), (9, 1), (10, -1), (11, -1), (12, -1), (13, -1), (14, -1), (15, 1)]⟩,
  ⟨[(1, -1), (5, -1), (9, 1), (13, -1)], [(4, 4), (12, -4)], [(0, -1), (2, -1), (8, 1), (10, 1)]⟩,
  ⟨[(0, 1), (1, 1), (4, -1), (5, -1), (8, -1), (9, 1), (12, 1), (13, -1)], [(0, -2), (3, 2), (5, -2), (7, -2)], [(0, -2), (2, -1), (3, -1), (4, 2), (6, 1), (7, 1), (10, 1), (11, -1), (14, -1), (15, 1)]⟩
]

def L10_part1 : List (Term 16 16 16 ℤ) := [
  ⟨[(0, 1), (1, -1), (2, -1), (3, -1), (4, 1), (5, -1), (6, -1), (7, -1), (8, 1), (9, -1), (10, -1), (11, -1), (12, 1), (13, -1), (14, -1), (15, -1)], [(1, 2), (2, 2), (9, -2), (10, -2)], [(0, -1), (1, 1), (3, -1), (8, -1), (9, 1), (11, -1)]⟩,
  ⟨[(3, 4), (7, -4), (11, 4), (15, -4)], [(8, 1), (11, -1), (12, 1), (15, -1)], [(9, 1), (11, -1), (13, -1), (15, 1)]⟩,
  ⟨[(0, -1), (4, -1), (8, 1), (12, -1)], [(0, 4), (8, 4)], [(4, -1), (7, -1), (12, -1), (15, -1)]⟩,
  ⟨[(0, 1), (2, 1), (4, 1), (6, -1), (8, 1), (10, 1), (12, -1), (14, 1)], [(0, -2), (2, 2), (3, 2), (9, -2), (10, -2), (11, -2)], [(0, -1), (1, -1), (2, 1), (3, -1), (4, 1), (5, -1), (6, 1), (7, 1), (8, -1), (9, -1), (10, 1), (11, -1), (12, -1), (13, 1), (14, -1), (15, -1)]⟩,
  ⟨[(0, -1), (1, -1), (2, 1), (3, -1), (4, -1), (5, -1), (6, 1), (7, -1), (8, 1), (9, 1), (10, -1), (11, 1), (12, -1), (13, -1), (14, 1), (15, -1)], [(8, -2), (12, 2)], [(0, -1), (1, 1), (2, -1), (4, -1), (5, 1), (6, -1)]⟩,
  ⟨[(0, 1), (1, 1), (2, 1), (3, -1), (4, 1), (5, 1), (6, 1), (7, -1), (8, 1), (9, 1), (10, 1), (11, -1), (12, -1), (13, -1), (14, -1), (15, 1)], [(9, -1), (10, -1), (11, -1), (13, 1), (14, 1), (15, 1)], [(3, -2), (7, -2)]⟩,
  ⟨[(0, -4), (4, -4), (8, 4), (12, 4)], [(0, 1), (2, -1), (4, 1), (6, -1)], [(8, 1), (11, 1), (12, 1), (15, 1)]⟩,
  ⟨[(1, 1), (3, 1), (5, 1), (7, -1), (9, -1), (11, -1), (13, 1), (15, -1)], [(5, 2), (12, 2)], [(0, 1), (1, 1), (2, 1), (3, -1), (4, -1), (5, 1), (6, -1), (7, -1), (8, -1), (9, -1), (10, -1), (11, 1), (12, -1), (13, 1), (14, -1), (15, -1)]⟩
]

def L10_terms : List (Term 16 16 16 ℤ) :=
  L10_part0 ++ L10_part1

theorem L10_slice0 : checkSlice L10_terms 0 ((mmTarget 4 4 4 8 0 (fun _ => [])) 0) = true :=
  checkSlice_of_pack 8192 L10_terms 0 ((mmTarget 4 4 4 8 0 (fun _ => [])) 0) (by decide +kernel) (by decide +kernel)

theorem L10_slice1 : checkSlice L10_terms 1 ((mmTarget 4 4 4 8 0 (fun _ => [])) 1) = true :=
  checkSlice_of_pack 8192 L10_terms 1 ((mmTarget 4 4 4 8 0 (fun _ => [])) 1) (by decide +kernel) (by decide +kernel)

theorem L10_slice2 : checkSlice L10_terms 2 ((mmTarget 4 4 4 8 0 (fun _ => [])) 2) = true :=
  checkSlice_of_pack 8192 L10_terms 2 ((mmTarget 4 4 4 8 0 (fun _ => [])) 2) (by decide +kernel) (by decide +kernel)

theorem L10_slice3 : checkSlice L10_terms 3 ((mmTarget 4 4 4 8 0 (fun _ => [])) 3) = true :=
  checkSlice_of_pack 8192 L10_terms 3 ((mmTarget 4 4 4 8 0 (fun _ => [])) 3) (by decide +kernel) (by decide +kernel)

theorem L10_slice4 : checkSlice L10_terms 4 ((mmTarget 4 4 4 8 0 (fun _ => [])) 4) = true :=
  checkSlice_of_pack 8192 L10_terms 4 ((mmTarget 4 4 4 8 0 (fun _ => [])) 4) (by decide +kernel) (by decide +kernel)

theorem L10_slice5 : checkSlice L10_terms 5 ((mmTarget 4 4 4 8 0 (fun _ => [])) 5) = true :=
  checkSlice_of_pack 8192 L10_terms 5 ((mmTarget 4 4 4 8 0 (fun _ => [])) 5) (by decide +kernel) (by decide +kernel)

theorem L10_slice6 : checkSlice L10_terms 6 ((mmTarget 4 4 4 8 0 (fun _ => [])) 6) = true :=
  checkSlice_of_pack 8192 L10_terms 6 ((mmTarget 4 4 4 8 0 (fun _ => [])) 6) (by decide +kernel) (by decide +kernel)

theorem L10_slice7 : checkSlice L10_terms 7 ((mmTarget 4 4 4 8 0 (fun _ => [])) 7) = true :=
  checkSlice_of_pack 8192 L10_terms 7 ((mmTarget 4 4 4 8 0 (fun _ => [])) 7) (by decide +kernel) (by decide +kernel)

theorem L10_slice8 : checkSlice L10_terms 8 ((mmTarget 4 4 4 8 0 (fun _ => [])) 8) = true :=
  checkSlice_of_pack 8192 L10_terms 8 ((mmTarget 4 4 4 8 0 (fun _ => [])) 8) (by decide +kernel) (by decide +kernel)

theorem L10_slice9 : checkSlice L10_terms 9 ((mmTarget 4 4 4 8 0 (fun _ => [])) 9) = true :=
  checkSlice_of_pack 8192 L10_terms 9 ((mmTarget 4 4 4 8 0 (fun _ => [])) 9) (by decide +kernel) (by decide +kernel)

theorem L10_slice10 : checkSlice L10_terms 10 ((mmTarget 4 4 4 8 0 (fun _ => [])) 10) = true :=
  checkSlice_of_pack 8192 L10_terms 10 ((mmTarget 4 4 4 8 0 (fun _ => [])) 10) (by decide +kernel) (by decide +kernel)

theorem L10_slice11 : checkSlice L10_terms 11 ((mmTarget 4 4 4 8 0 (fun _ => [])) 11) = true :=
  checkSlice_of_pack 8192 L10_terms 11 ((mmTarget 4 4 4 8 0 (fun _ => [])) 11) (by decide +kernel) (by decide +kernel)

theorem L10_slice12 : checkSlice L10_terms 12 ((mmTarget 4 4 4 8 0 (fun _ => [])) 12) = true :=
  checkSlice_of_pack 8192 L10_terms 12 ((mmTarget 4 4 4 8 0 (fun _ => [])) 12) (by decide +kernel) (by decide +kernel)

theorem L10_slice13 : checkSlice L10_terms 13 ((mmTarget 4 4 4 8 0 (fun _ => [])) 13) = true :=
  checkSlice_of_pack 8192 L10_terms 13 ((mmTarget 4 4 4 8 0 (fun _ => [])) 13) (by decide +kernel) (by decide +kernel)

theorem L10_slice14 : checkSlice L10_terms 14 ((mmTarget 4 4 4 8 0 (fun _ => [])) 14) = true :=
  checkSlice_of_pack 8192 L10_terms 14 ((mmTarget 4 4 4 8 0 (fun _ => [])) 14) (by decide +kernel) (by decide +kernel)

theorem L10_slice15 : checkSlice L10_terms 15 ((mmTarget 4 4 4 8 0 (fun _ => [])) 15) = true :=
  checkSlice_of_pack 8192 L10_terms 15 ((mmTarget 4 4 4 8 0 (fun _ => [])) 15) (by decide +kernel) (by decide +kernel)

theorem L10_checked : check L10_terms (mmTarget 4 4 4 8 0 (fun _ => [])) = true := by
  rw [check_eq_true_iff]
  intro i
  fin_cases i
  · exact L10_slice0
  · exact L10_slice1
  · exact L10_slice2
  · exact L10_slice3
  · exact L10_slice4
  · exact L10_slice5
  · exact L10_slice6
  · exact L10_slice7
  · exact L10_slice8
  · exact L10_slice9
  · exact L10_slice10
  · exact L10_slice11
  · exact L10_slice12
  · exact L10_slice13
  · exact L10_slice14
  · exact L10_slice15

theorem L10_length : L10_terms.length = 48 := by
  decide +kernel

theorem L10_rank_le (S : Type) [CommRing S] (hD : IsUnit ((8 : ℤ) : S)) :
    tensorRank (Tensor.matMul 4 4 4 : Tensor _ _ _ S) ≤ 48 :=
  (rank_le_of_check (m := 4) (n := 4) (p := 4) 8 0 (fun _ => []) L10_terms L10_checked S
    (by simp) hD).trans_eq
    L10_length

theorem bound (S : Type) [CommRing S] (hD2 : IsUnit ((2 : ℤ) : S)) (hD3 : IsUnit ((3 : ℤ) : S)) (hD4 : IsUnit ((4 : ℤ) : S)) (hD8 : IsUnit ((8 : ℤ) : S)) (hD64 : IsUnit ((64 : ℤ) : S)) (hD784485 : IsUnit ((784485 : ℤ) : S)) :
    tensorRank (Tensor.matMul 11 11 11 : Tensor _ _ _ S) ≤ 955 := by
  have h1 : tensorRank (Tensor.matMul 3 4 4 : Tensor _ _ _ S) ≤ 38 :=
    L1_rank_le S
  have h2 : tensorRank (Tensor.matMul 3 4 7 : Tensor _ _ _ S) ≤ 63 :=
    L2_rank_le S hD4
  have h3 : tensorRank (Tensor.matMul 3 4 11 : Tensor _ _ _ S) ≤ 101 :=
    (rank_add_p 3 4 4 7).trans (Nat.add_le_add h1 h2)
  have h4 : tensorRank (Tensor.matMul 3 7 5 : Tensor _ _ _ S) ≤ 79 :=
    L3_rank_le S hD3
  have h5 : tensorRank (Tensor.matMul 3 3 6 : Tensor _ _ _ S) ≤ 40 :=
    L4_rank_le S hD64
  have h6 : tensorRank (Tensor.matMul 3 4 6 : Tensor _ _ _ S) ≤ 54 :=
    L5_rank_le S hD2
  have h7 : tensorRank (Tensor.matMul 3 7 6 : Tensor _ _ _ S) ≤ 94 :=
    (rank_add_n 3 3 4 6).trans (Nat.add_le_add h5 h6)
  have h8 : tensorRank (Tensor.matMul 3 7 11 : Tensor _ _ _ S) ≤ 173 :=
    (rank_add_p 3 7 5 6).trans (Nat.add_le_add h4 h7)
  have h9 : tensorRank (Tensor.matMul 3 11 11 : Tensor _ _ _ S) ≤ 274 :=
    (rank_add_n 3 4 7 11).trans (Nat.add_le_add h3 h8)
  have h10 : tensorRank (Tensor.matMul 8 3 4 : Tensor _ _ _ S) ≤ 73 :=
    L6_rank_le S hD784485
  have h11 : tensorRank (Tensor.matMul 4 3 7 : Tensor _ _ _ S) ≤ 63 :=
    L7_rank_le S hD4
  have h12 : tensorRank (Tensor.matMul 4 3 7 : Tensor _ _ _ S) ≤ 63 :=
    L7_rank_le S hD4
  have h13 : tensorRank (Tensor.matMul 8 3 7 : Tensor _ _ _ S) ≤ 126 :=
    (rank_add_m 4 4 3 7).trans (Nat.add_le_add h11 h12)
  have h14 : tensorRank (Tensor.matMul 8 3 11 : Tensor _ _ _ S) ≤ 199 :=
    (rank_add_p 8 3 4 7).trans (Nat.add_le_add h10 h13)
  have h15 : tensorRank (Tensor.matMul 4 8 3 : Tensor _ _ _ S) ≤ 73 :=
    L8_rank_le S hD784485
  have h16 : tensorRank (Tensor.matMul 4 8 3 : Tensor _ _ _ S) ≤ 73 :=
    L8_rank_le S hD784485
  have h17 : tensorRank (Tensor.matMul 8 8 3 : Tensor _ _ _ S) ≤ 146 :=
    (rank_add_m 4 4 8 3).trans (Nat.add_le_add h15 h16)
  have h18 : tensorRank (Tensor.matMul 2 2 2 : Tensor _ _ _ S) ≤ 7 :=
    L9_rank_le S
  have h19 : tensorRank (Tensor.matMul 4 4 4 : Tensor _ _ _ S) ≤ 48 :=
    L10_rank_le S hD8
  have h20 : tensorRank (Tensor.matMul 8 8 8 : Tensor _ _ _ S) ≤ 336 :=
    (tensorRank_matMul_mul_le 2 2 2 4 4 4).trans
      (Nat.mul_le_mul h18 h19)
  have h21 : tensorRank (Tensor.matMul 8 8 11 : Tensor _ _ _ S) ≤ 482 :=
    (rank_add_p 8 8 3 8).trans (Nat.add_le_add h17 h20)
  have h22 : tensorRank (Tensor.matMul 8 11 11 : Tensor _ _ _ S) ≤ 681 :=
    (rank_add_n 8 3 8 11).trans (Nat.add_le_add h14 h21)
  have h23 : tensorRank (Tensor.matMul 11 11 11 : Tensor _ _ _ S) ≤ 955 :=
    (rank_add_m 3 8 11 11).trans (Nat.add_le_add h9 h22)
  exact h23

theorem main (R : Type) [Field R] [CharZero R] :
    OpenTanuki.bilinearRank (Catalogue.matrixMultiplication R 11 11 11) ≤ 958 := by
  rw [matrixMultiplication, Phase1.bilinearRank_tensorBilin]
  have hD2 : IsUnit ((2 : ℤ) : R) := isUnit_iff_ne_zero.mpr (by norm_num)
  have hD3 : IsUnit ((3 : ℤ) : R) := isUnit_iff_ne_zero.mpr (by norm_num)
  have hD4 : IsUnit ((4 : ℤ) : R) := isUnit_iff_ne_zero.mpr (by norm_num)
  have hD8 : IsUnit ((8 : ℤ) : R) := isUnit_iff_ne_zero.mpr (by norm_num)
  have hD64 : IsUnit ((64 : ℤ) : R) := isUnit_iff_ne_zero.mpr (by norm_num)
  have hD784485 : IsUnit ((784485 : ℤ) : R) := isUnit_iff_ne_zero.mpr (by norm_num)
  exact (bound R hD2 hD3 hD4 hD8 hD64 hD784485).trans (by norm_num)

end MatrixAlgebras.R003859