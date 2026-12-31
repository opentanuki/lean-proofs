import Catalogue.MatrixAlgebras
import Catalogue.RankHelpers.ExplicitMaps
import OpenTanuki.Catalogue.StructuredMatMul
import OpenTanuki.Catalogue.MatMulCycle
import OpenTanuki.Standard.Strassen
import OpenTanuki.Standard.TwoByTwo

/-! The tensor rank of `⟨11, 11, 11⟩` is at most `972`. -/

namespace MatrixAlgebras.R003864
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
  (terms.map fun t => if coefficient t.a i = 0 then 0 else
    coefficient t.a i * (packV B K t.b * packV B 1 t.c)).sum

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
  have h : ∀ t : Term M N K ℤ, (if coefficient t.a i = 0 then 0 else
      coefficient t.a i * (packV B K t.b * packV B 1 t.c)) =
      ∑ j : Fin N, ∑ o : Fin K, coefficient t.a i * coefficient t.b j * coefficient t.c o *
        ((B : ℤ) ^ (o.val + K * j.val)) := by
    intro t
    by_cases hc : coefficient t.a i = 0
    · simp [hc]
    simp only [hc, ↓reduceIte]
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

/-! A decomposition of `⟨2, 5, 5⟩` into 40 products with integer coefficients. -/

def L1_part0 : List (Term 10 25 10 ℤ) := [
  ⟨[(5, 1)], [(1, 1), (6, 1)], [(5, 1), (6, 1)]⟩,
  ⟨[(1, 1), (5, 1), (6, -1)], [(0, 1), (1, -1), (6, -1)], [(1, -1), (5, 1)]⟩,
  ⟨[(0, 1), (1, -1), (5, -1), (6, 1)], [(0, 1), (1, -1), (11, -1), (16, -1), (21, 1)], [(1, -1)]⟩,
  ⟨[(0, 1), (1, -1), (3, -1), (5, -1), (6, 1)], [(2, 1), (16, 1)], [(1, -1), (6, -1), (7, -1)]⟩,
  ⟨[(0, 1), (1, -1), (4, 1), (5, -1), (6, 1)], [(4, 1), (21, -1)], [(1, -1), (6, -1), (9, -1)]⟩,
  ⟨[(1, 1), (6, -1), (7, -1)], [(3, 1), (8, 1), (10, 1)], [(0, -1), (3, 1), (5, -1)]⟩,
  ⟨[(0, 1)], [(0, 1)], [(0, 1), (1, 1)]⟩,
  ⟨[(5, 1), (6, -1)], [(2, 1), (3, 1), (4, 1), (6, 1)], [(1, -1), (6, -1)]⟩,
  ⟨[(0, 1), (1, -1), (4, 1)], [(4, 1)], [(1, 1), (4, 1), (6, 1), (9, 1)]⟩,
  ⟨[(0, 1), (1, -1), (4, 1), (5, -1), (6, 1), (9, -1)], [(21, 1)], [(6, -1), (9, -1)]⟩,
  ⟨[(0, 1), (1, -1), (2, -1), (5, -1), (6, 1), (7, 1)], [(11, 1)], [(6, 1), (8, 1)]⟩,
  ⟨[(6, 1), (7, 1)], [(3, 1), (8, 1), (12, 1), (14, -1)], [(0, -1), (3, 1), (5, -1), (8, 1)]⟩,
  ⟨[(1, 1), (2, 1), (3, 1), (6, -1), (7, -1)], [(12, 1), (18, 1)], [(0, -1), (3, 1), (5, -1), (7, -1), (8, 1)]⟩,
  ⟨[(1, 1), (2, 1), (4, -1), (6, -1), (7, -1), (9, 1)], [(23, 1)], [(5, -1), (8, 1), (9, 1)]⟩,
  ⟨[(1, 1), (6, -1), (8, 1)], [(2, 1), (7, 1), (12, -1), (15, -1), (18, -1)], [(0, -1), (2, 1), (5, -1)]⟩,
  ⟨[(6, 1), (8, -1)], [(2, 1), (7, 1), (12, -1), (19, 1)], [(0, -1), (2, 1), (5, -1), (7, 1)]⟩,
  ⟨[(8, 1)], [(2, 1), (7, 1), (12, -1), (16, -1), (17, 1), (18, 1)], [(7, 1)]⟩,
  ⟨[(1, 1), (3, -1), (6, -1), (8, 1)], [(15, 1), (18, 1), (22, -1)], [(0, -1), (2, 1)]⟩,
  ⟨[(1, 1), (3, -1), (4, 1), (6, -1), (8, 1)], [(19, 1), (22, 1)], [(0, -1), (2, 1), (5, -1), (7, 1), (9, 1)]⟩,
  ⟨[(1, 1), (2, 1), (3, 1)], [(12, 1)], [(0, 1), (2, 1), (3, -1), (5, 1), (7, 1), (8, -1)]⟩,
  ⟨[(1, 1), (3, -1), (4, 1)], [(19, 1)], [(0, 1), (2, -1), (4, -1), (5, 1), (7, -1), (9, -1)]⟩,
  ⟨[(1, 1), (2, 1), (4, -1), (6, -1), (7, -1)], [(14, 1), (23, 1)], [(0, 1), (3, -1), (5, 1), (8, -1), (9, -1)]⟩,
  ⟨[(1, 1), (6, -1), (9, -1)], [(4, 1), (9, 1), (14, -1), (19, 1), (20, -1), (22, -1), (23, -1)], [(0, 1), (4, 1), (5, 1)]⟩,
  ⟨[(1, 1), (2, 1), (4, -1)], [(14, 1)], [(0, -1), (3, 1), (4, 1), (5, -1), (8, 1), (9, 1)]⟩,
  ⟨[(1, 1), (3, -1), (4, 1), (6, -1), (8, 1), (9, -1)], [(22, 1)], [(5, 1), (7, -1), (9, -1)]⟩,
  ⟨[(3, 1)], [(2, 1), (12, -1), (15, 1), (17, 1), (18, 1)], [(2, 1)]⟩,
  ⟨[(4, 1)], [(4, 1), (14, -1), (19, -1), (20, 1), (22, 1), (23, 1), (24, -1)], [(4, -1)]⟩,
  ⟨[(1, 1), (4, 1), (6, -1), (9, -1)], [(20, 1), (22, 1), (23, 1)], [(0, 1), (4, 1)]⟩,
  ⟨[(0, 1), (1, -1), (2, -1), (5, -1), (6, 1)], [(3, 1), (11, 1)], [(1, -1), (6, -1), (8, -1)]⟩,
  ⟨[(1, 1)], [(2, 1), (3, 1), (4, -1), (5, 1), (7, 1), (8, 1), (9, -1), (12, -1), (14, 1), (19, -1)], [(0, 1), (5, 1)]⟩,
  ⟨[(1, 1), (2, 1), (6, -1), (7, -1)], [(10, 1), (18, 1), (23, -1)], [(0, 1), (3, -1)]⟩,
  ⟨[(0, 1), (1, -1), (2, -1)], [(3, 1)], [(1, 1), (3, 1), (6, 1), (8, 1)]⟩,
  ⟨[(6, 1), (9, 1)], [(4, 1), (9, 1), (14, -1), (19, 1)], [(0, 1), (4, 1), (5, 1), (9, 1)]⟩,
  ⟨[(1, 1), (6, -1)], [(0, 1), (1, -1), (5, 1), (6, -1), (10, -1), (15, 1), (18, 1), (20, -1), (22, -1), (23, -1)], [(5, -1)]⟩,
  ⟨[(7, 1)], [(3, 1), (8, 1), (11, 1), (13, -1)], [(8, -1)]⟩,
  ⟨[(0, 1), (1, -1), (3, -1), (5, -1), (6, 1), (8, 1)], [(16, 1)], [(6, 1), (7, 1)]⟩,
  ⟨[(9, 1)], [(4, 1), (9, 1), (14, -1), (19, 1), (21, 1), (22, 1), (23, 1), (24, -1)], [(9, -1)]⟩,
  ⟨[(1, 1), (2, 1), (3, 1), (6, -1), (7, -1), (8, -1)], [(18, 1)], [(5, 1), (7, 1), (8, -1)]⟩,
  ⟨[(0, 1), (1, -1), (3, -1)], [(2, 1)], [(1, 1), (2, 1), (6, 1), (7, 1)]⟩,
  ⟨[(2, 1)], [(3, 1), (10, 1), (13, 1)], [(3, 1)]⟩
]

def L1_terms : List (Term 10 25 10 ℤ) :=
  L1_part0

theorem L1_slice0 : checkSlice L1_terms 0 ((mmTarget 2 5 5 1 0 (fun _ => [])) 0) = true :=
  checkSlice_of_pack 512 L1_terms 0 ((mmTarget 2 5 5 1 0 (fun _ => [])) 0) (by decide +kernel) (by decide +kernel)

theorem L1_slice1 : checkSlice L1_terms 1 ((mmTarget 2 5 5 1 0 (fun _ => [])) 1) = true :=
  checkSlice_of_pack 512 L1_terms 1 ((mmTarget 2 5 5 1 0 (fun _ => [])) 1) (by decide +kernel) (by decide +kernel)

theorem L1_slice2 : checkSlice L1_terms 2 ((mmTarget 2 5 5 1 0 (fun _ => [])) 2) = true :=
  checkSlice_of_pack 512 L1_terms 2 ((mmTarget 2 5 5 1 0 (fun _ => [])) 2) (by decide +kernel) (by decide +kernel)

theorem L1_slice3 : checkSlice L1_terms 3 ((mmTarget 2 5 5 1 0 (fun _ => [])) 3) = true :=
  checkSlice_of_pack 512 L1_terms 3 ((mmTarget 2 5 5 1 0 (fun _ => [])) 3) (by decide +kernel) (by decide +kernel)

theorem L1_slice4 : checkSlice L1_terms 4 ((mmTarget 2 5 5 1 0 (fun _ => [])) 4) = true :=
  checkSlice_of_pack 512 L1_terms 4 ((mmTarget 2 5 5 1 0 (fun _ => [])) 4) (by decide +kernel) (by decide +kernel)

theorem L1_slice5 : checkSlice L1_terms 5 ((mmTarget 2 5 5 1 0 (fun _ => [])) 5) = true :=
  checkSlice_of_pack 512 L1_terms 5 ((mmTarget 2 5 5 1 0 (fun _ => [])) 5) (by decide +kernel) (by decide +kernel)

theorem L1_slice6 : checkSlice L1_terms 6 ((mmTarget 2 5 5 1 0 (fun _ => [])) 6) = true :=
  checkSlice_of_pack 512 L1_terms 6 ((mmTarget 2 5 5 1 0 (fun _ => [])) 6) (by decide +kernel) (by decide +kernel)

theorem L1_slice7 : checkSlice L1_terms 7 ((mmTarget 2 5 5 1 0 (fun _ => [])) 7) = true :=
  checkSlice_of_pack 512 L1_terms 7 ((mmTarget 2 5 5 1 0 (fun _ => [])) 7) (by decide +kernel) (by decide +kernel)

theorem L1_slice8 : checkSlice L1_terms 8 ((mmTarget 2 5 5 1 0 (fun _ => [])) 8) = true :=
  checkSlice_of_pack 512 L1_terms 8 ((mmTarget 2 5 5 1 0 (fun _ => [])) 8) (by decide +kernel) (by decide +kernel)

theorem L1_slice9 : checkSlice L1_terms 9 ((mmTarget 2 5 5 1 0 (fun _ => [])) 9) = true :=
  checkSlice_of_pack 512 L1_terms 9 ((mmTarget 2 5 5 1 0 (fun _ => [])) 9) (by decide +kernel) (by decide +kernel)

theorem L1_checked : check L1_terms (mmTarget 2 5 5 1 0 (fun _ => [])) = true := by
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

theorem L1_length : L1_terms.length = 40 := by
  decide +kernel

theorem L1_rank_le (S : Type) [CommRing S] :
    tensorRank (Tensor.matMul 2 5 5 : Tensor _ _ _ S) ≤ 40 :=
  (rank_le_of_check (m := 2) (n := 5) (p := 5) 1 0 (fun _ => []) L1_terms L1_checked S
    (by simp) (by simp)).trans_eq
    L1_length

/-! A decomposition of `75` times `⟨2, 5, 6⟩` into 47 products with integer coefficients. -/

def L2_part0 : List (Term 10 30 12 ℤ) := [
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

def L2_part1 : List (Term 10 30 12 ℤ) := [
  ⟨[(1, 15), (3, -15), (4, 15), (8, 5), (9, -5)], [(0, 10), (1, 25), (2, -15), (3, -15), (5, -15), (6, -25), (7, -5), (8, 15), (9, 15), (10, 5), (11, 15), (12, 18), (13, 12), (14, -12), (15, -15), (16, -3), (17, -15), (18, -25), (19, -5), (20, 5), (21, 15), (22, 10), (23, 15), (24, -10), (25, 10), (26, -10), (28, 10)], [(0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (8, 1)]⟩,
  ⟨[(1, 15), (2, -10), (3, -20), (4, 17)], [(0, 5), (1, -5), (2, -5), (5, 15), (13, -3), (14, -3), (15, 3), (17, 15), (18, -25), (19, 10), (20, 10), (21, 15), (24, -25), (25, 10), (26, 10), (27, 15)], [(3, 1), (5, -1)]⟩,
  ⟨[(0, 15), (2, -20), (4, -6), (5, -30), (6, 15), (7, 35), (8, -20), (9, 23)], [(0, 5), (1, -15), (2, 5), (4, 15), (6, -10), (7, 10), (12, 3), (13, -9), (14, 3), (16, 12), (18, -50), (19, 20), (20, 15), (21, 25), (22, -15), (23, 25), (24, -35), (25, 5), (26, 15), (27, 25), (28, -15), (29, 25)], [(0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (8, 1), (9, 1)]⟩,
  ⟨[(5, 3), (6, -3), (7, -5), (8, 2), (9, -2)], [(0, 25), (1, -25), (3, -25), (6, -10), (7, 10), (9, 10), (12, 18), (13, -18), (15, -18), (18, -25), (19, 25), (21, 25), (24, -10), (25, 10), (27, 10)], [(6, 5), (7, 5), (9, 5)]⟩,
  ⟨[(0, 15), (2, -20), (4, -6), (5, -15), (7, 20), (9, 6)], [(0, 25), (1, -25), (6, -10), (7, 10), (12, 18), (13, -18), (18, -25), (19, 25), (24, -10), (25, 10)], [(6, -1), (8, -1), (9, -1)]⟩,
  ⟨[(8, 5), (9, -5)], [(0, 10), (1, -5), (2, -5), (3, -5), (4, 20), (5, -5), (10, -10), (12, 3), (13, -3), (14, -3), (16, 12), (18, -10), (19, 10), (20, 10), (22, -5), (24, -10), (25, 10), (26, 10), (28, 10)], [(0, -1), (1, -1), (2, -1), (4, -1), (5, -1), (6, -1), (7, -1), (8, -1), (10, -1), (11, -1)]⟩,
  ⟨[(1, 45), (3, -30), (4, 30)], [(0, 5), (1, -5), (2, -5), (5, 5), (6, -15), (7, 5), (8, 5), (9, 10), (11, 5), (12, 3), (13, -4), (14, -4), (15, 1), (17, 5), (18, -25), (19, 10), (20, 10), (21, 15), (23, 5), (24, -10), (25, 5), (26, 5), (27, 5)], [(0, -1), (1, -2), (2, -1), (3, 1), (5, -1)]⟩
]

def L2_terms : List (Term 10 30 12 ℤ) :=
  L2_part0 ++ L2_part1

theorem L2_slice0 : checkSlice L2_terms 0 ((mmTarget 2 5 6 75 0 (fun _ => [])) 0) = true :=
  checkSlice_of_pack 4194304 L2_terms 0 ((mmTarget 2 5 6 75 0 (fun _ => [])) 0) (by decide +kernel) (by decide +kernel)

theorem L2_slice1 : checkSlice L2_terms 1 ((mmTarget 2 5 6 75 0 (fun _ => [])) 1) = true :=
  checkSlice_of_pack 4194304 L2_terms 1 ((mmTarget 2 5 6 75 0 (fun _ => [])) 1) (by decide +kernel) (by decide +kernel)

theorem L2_slice2 : checkSlice L2_terms 2 ((mmTarget 2 5 6 75 0 (fun _ => [])) 2) = true :=
  checkSlice_of_pack 4194304 L2_terms 2 ((mmTarget 2 5 6 75 0 (fun _ => [])) 2) (by decide +kernel) (by decide +kernel)

theorem L2_slice3 : checkSlice L2_terms 3 ((mmTarget 2 5 6 75 0 (fun _ => [])) 3) = true :=
  checkSlice_of_pack 4194304 L2_terms 3 ((mmTarget 2 5 6 75 0 (fun _ => [])) 3) (by decide +kernel) (by decide +kernel)

theorem L2_slice4 : checkSlice L2_terms 4 ((mmTarget 2 5 6 75 0 (fun _ => [])) 4) = true :=
  checkSlice_of_pack 4194304 L2_terms 4 ((mmTarget 2 5 6 75 0 (fun _ => [])) 4) (by decide +kernel) (by decide +kernel)

theorem L2_slice5 : checkSlice L2_terms 5 ((mmTarget 2 5 6 75 0 (fun _ => [])) 5) = true :=
  checkSlice_of_pack 4194304 L2_terms 5 ((mmTarget 2 5 6 75 0 (fun _ => [])) 5) (by decide +kernel) (by decide +kernel)

theorem L2_slice6 : checkSlice L2_terms 6 ((mmTarget 2 5 6 75 0 (fun _ => [])) 6) = true :=
  checkSlice_of_pack 4194304 L2_terms 6 ((mmTarget 2 5 6 75 0 (fun _ => [])) 6) (by decide +kernel) (by decide +kernel)

theorem L2_slice7 : checkSlice L2_terms 7 ((mmTarget 2 5 6 75 0 (fun _ => [])) 7) = true :=
  checkSlice_of_pack 4194304 L2_terms 7 ((mmTarget 2 5 6 75 0 (fun _ => [])) 7) (by decide +kernel) (by decide +kernel)

theorem L2_slice8 : checkSlice L2_terms 8 ((mmTarget 2 5 6 75 0 (fun _ => [])) 8) = true :=
  checkSlice_of_pack 4194304 L2_terms 8 ((mmTarget 2 5 6 75 0 (fun _ => [])) 8) (by decide +kernel) (by decide +kernel)

theorem L2_slice9 : checkSlice L2_terms 9 ((mmTarget 2 5 6 75 0 (fun _ => [])) 9) = true :=
  checkSlice_of_pack 4194304 L2_terms 9 ((mmTarget 2 5 6 75 0 (fun _ => [])) 9) (by decide +kernel) (by decide +kernel)

theorem L2_checked : check L2_terms (mmTarget 2 5 6 75 0 (fun _ => [])) = true := by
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

theorem L2_length : L2_terms.length = 47 := by
  decide +kernel

theorem L2_rank_le (S : Type) [CommRing S] (hD : IsUnit ((75 : ℤ) : S)) :
    tensorRank (Tensor.matMul 2 5 6 : Tensor _ _ _ S) ≤ 47 :=
  (rank_le_of_check (m := 2) (n := 5) (p := 6) 75 0 (fun _ => []) L2_terms L2_checked S
    (by simp) hD).trans_eq
    L2_length

/-! A decomposition of `⟨2, 6, 1⟩` into 12 products with integer coefficients. -/

def L3_part0 : List (Term 12 6 2 ℤ) := [
  ⟨[(0, 1)], [(0, 1)], [(0, 1)]⟩,
  ⟨[(1, 1)], [(1, 1)], [(0, 1)]⟩,
  ⟨[(2, 1)], [(2, 1)], [(0, 1)]⟩,
  ⟨[(3, 1)], [(3, 1)], [(0, 1)]⟩,
  ⟨[(4, 1)], [(4, 1)], [(0, 1)]⟩,
  ⟨[(5, 1)], [(5, 1)], [(0, 1)]⟩,
  ⟨[(6, 1)], [(0, 1)], [(1, 1)]⟩,
  ⟨[(7, 1)], [(1, 1)], [(1, 1)]⟩,
  ⟨[(8, 1)], [(2, 1)], [(1, 1)]⟩,
  ⟨[(9, 1)], [(3, 1)], [(1, 1)]⟩,
  ⟨[(10, 1)], [(4, 1)], [(1, 1)]⟩,
  ⟨[(11, 1)], [(5, 1)], [(1, 1)]⟩
]

def L3_terms : List (Term 12 6 2 ℤ) :=
  L3_part0

theorem L3_slice0 : checkSlice L3_terms 0 ((mmTarget 2 6 1 1 0 (fun _ => [])) 0) = true :=
  checkSlice_of_pack 8 L3_terms 0 ((mmTarget 2 6 1 1 0 (fun _ => [])) 0) (by decide +kernel) (by decide +kernel)

theorem L3_slice1 : checkSlice L3_terms 1 ((mmTarget 2 6 1 1 0 (fun _ => [])) 1) = true :=
  checkSlice_of_pack 8 L3_terms 1 ((mmTarget 2 6 1 1 0 (fun _ => [])) 1) (by decide +kernel) (by decide +kernel)

theorem L3_slice2 : checkSlice L3_terms 2 ((mmTarget 2 6 1 1 0 (fun _ => [])) 2) = true :=
  checkSlice_of_pack 8 L3_terms 2 ((mmTarget 2 6 1 1 0 (fun _ => [])) 2) (by decide +kernel) (by decide +kernel)

theorem L3_slice3 : checkSlice L3_terms 3 ((mmTarget 2 6 1 1 0 (fun _ => [])) 3) = true :=
  checkSlice_of_pack 8 L3_terms 3 ((mmTarget 2 6 1 1 0 (fun _ => [])) 3) (by decide +kernel) (by decide +kernel)

theorem L3_slice4 : checkSlice L3_terms 4 ((mmTarget 2 6 1 1 0 (fun _ => [])) 4) = true :=
  checkSlice_of_pack 8 L3_terms 4 ((mmTarget 2 6 1 1 0 (fun _ => [])) 4) (by decide +kernel) (by decide +kernel)

theorem L3_slice5 : checkSlice L3_terms 5 ((mmTarget 2 6 1 1 0 (fun _ => [])) 5) = true :=
  checkSlice_of_pack 8 L3_terms 5 ((mmTarget 2 6 1 1 0 (fun _ => [])) 5) (by decide +kernel) (by decide +kernel)

theorem L3_slice6 : checkSlice L3_terms 6 ((mmTarget 2 6 1 1 0 (fun _ => [])) 6) = true :=
  checkSlice_of_pack 8 L3_terms 6 ((mmTarget 2 6 1 1 0 (fun _ => [])) 6) (by decide +kernel) (by decide +kernel)

theorem L3_slice7 : checkSlice L3_terms 7 ((mmTarget 2 6 1 1 0 (fun _ => [])) 7) = true :=
  checkSlice_of_pack 8 L3_terms 7 ((mmTarget 2 6 1 1 0 (fun _ => [])) 7) (by decide +kernel) (by decide +kernel)

theorem L3_slice8 : checkSlice L3_terms 8 ((mmTarget 2 6 1 1 0 (fun _ => [])) 8) = true :=
  checkSlice_of_pack 8 L3_terms 8 ((mmTarget 2 6 1 1 0 (fun _ => [])) 8) (by decide +kernel) (by decide +kernel)

theorem L3_slice9 : checkSlice L3_terms 9 ((mmTarget 2 6 1 1 0 (fun _ => [])) 9) = true :=
  checkSlice_of_pack 8 L3_terms 9 ((mmTarget 2 6 1 1 0 (fun _ => [])) 9) (by decide +kernel) (by decide +kernel)

theorem L3_slice10 : checkSlice L3_terms 10 ((mmTarget 2 6 1 1 0 (fun _ => [])) 10) = true :=
  checkSlice_of_pack 8 L3_terms 10 ((mmTarget 2 6 1 1 0 (fun _ => [])) 10) (by decide +kernel) (by decide +kernel)

theorem L3_slice11 : checkSlice L3_terms 11 ((mmTarget 2 6 1 1 0 (fun _ => [])) 11) = true :=
  checkSlice_of_pack 8 L3_terms 11 ((mmTarget 2 6 1 1 0 (fun _ => [])) 11) (by decide +kernel) (by decide +kernel)

theorem L3_checked : check L3_terms (mmTarget 2 6 1 1 0 (fun _ => [])) = true := by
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

theorem L3_length : L3_terms.length = 12 := by
  decide +kernel

theorem L3_rank_le (S : Type) [CommRing S] :
    tensorRank (Tensor.matMul 2 6 1 : Tensor _ _ _ S) ≤ 12 :=
  (rank_le_of_check (m := 2) (n := 6) (p := 1) 1 0 (fun _ => []) L3_terms L3_checked S
    (by simp) (by simp)).trans_eq
    L3_length

/-! A decomposition of `75` times `⟨2, 6, 5⟩` into 47 products with integer coefficients. -/

def L4_part0 : List (Term 12 30 10 ℤ) := [
  ⟨[(0, -1), (3, -1), (4, -1), (5, -1)], [(0, 5), (1, -10), (2, 3), (3, -50), (4, -35), (5, -15), (6, 10), (7, -9), (8, 20), (9, 5), (10, 5), (12, 3), (13, 15), (14, 15), (15, -10), (16, 15), (17, -9), (18, 45), (19, 30), (21, -5), (22, 3), (23, -10), (24, -10), (25, 15), (26, 5), (27, 9), (28, 20), (29, 20)], [(0, 15), (1, -30), (2, -15), (3, 25), (4, -22), (5, -15), (6, 30), (7, 15), (8, -25), (9, 22)]⟩,
  ⟨[(0, -1), (1, -1), (2, -1), (4, -1), (5, -1), (6, -1), (7, -1), (8, -1), (11, -1)], [(0, 5), (2, 6), (3, -20), (4, -20), (15, -5), (17, -6), (18, 20), (19, 20), (20, -20), (21, 10), (22, -12), (23, 5), (24, -10), (25, 20), (26, -10), (27, 12), (28, -5), (29, 10)], [(0, 15), (1, -15), (2, -15), (3, 15), (4, -12), (8, 5), (9, -5)]⟩,
  ⟨[(0, 5), (1, 5), (2, 5), (3, 5)], [(0, 30), (2, 27), (3, -15), (4, -15), (5, -10), (7, -9), (8, 5), (9, 5), (10, -10), (12, -9), (13, 5), (14, 5), (15, -20), (17, -18), (18, 10), (19, 10), (25, -20), (27, -18), (28, 10), (29, 10)], [(0, 3), (2, -5), (3, -1), (4, 1), (5, -3), (7, 5), (8, 1), (9, -1)]⟩,
  ⟨[(6, -3), (7, -3), (8, -3), (11, -3)], [(0, 5), (1, -20), (3, -80), (4, -50), (5, -30), (6, 20), (7, -18), (8, 40), (9, 10), (10, 10), (12, 6), (13, 30), (14, 30), (15, 5), (16, 15), (17, 3), (18, 55), (19, 40), (21, -5), (22, 3), (23, -10), (24, -10), (25, 30), (26, 5), (27, 21), (28, 30), (29, 30)], [(0, 5), (1, -5), (2, -5), (3, 5), (4, -4), (5, -5), (6, 5), (7, 5), (8, -5), (9, 4)]⟩,
  ⟨[(6, 1), (7, 1), (10, 1), (11, 1)], [(0, 15), (1, -15), (2, 15), (3, -40), (4, -25), (5, -10), (6, 15), (7, -9), (8, 20), (9, 5), (15, -15), (16, 15), (17, -15), (18, 40), (19, 25), (20, 10), (21, 5), (22, 6), (23, 5), (24, 5), (27, -3), (28, 10), (29, 10)], [(6, 15), (8, -10), (9, 10)]⟩,
  ⟨[(0, -1), (2, -1), (3, -1), (6, -1), (8, -1), (9, -1)], [(0, 15), (1, -10), (2, 6), (3, 15), (4, 30), (5, -20), (6, 10), (7, -12), (8, 5), (9, -10), (17, 3), (18, -10), (19, -10), (20, 5), (22, 3), (23, -10), (24, -10), (27, 3), (28, -10), (29, -10)], [(0, 15), (2, -20), (4, -6)]⟩,
  ⟨[(1, 1), (2, 1), (3, -1), (4, -1)], [(0, 80), (1, -60), (2, 54), (3, -130), (4, -55), (5, -50), (6, 35), (7, -33), (8, 55), (9, 10), (10, -10), (11, 15), (12, -9), (13, 45), (14, 30), (15, -50), (16, 40), (17, -36), (18, 90), (19, 45), (21, -5), (22, 3), (23, -10), (24, -10), (25, -10), (26, 15), (27, -6), (28, 35), (29, 20)], [(1, 15), (3, -10), (4, 10)]⟩,
  ⟨[(0, -1), (1, -1), (2, -2), (6, -1), (7, -1), (8, -2)], [(0, 4), (1, -2), (2, 3), (3, -3), (15, -4), (16, 2), (17, -3), (18, 3), (25, -4), (26, 2), (27, -3), (28, 3)], [(0, 150), (1, -150), (2, -175), (3, 150), (4, -165)]⟩,
  ⟨[(0, 1), (2, 1), (4, 1), (5, 1), (6, 1), (8, 1), (10, 1), (11, 1)], [(0, 15), (2, 9), (3, -30), (4, -30), (5, -5), (7, -3), (8, 10), (9, 10), (10, -5), (12, -3), (13, 10), (14, 10), (15, -10), (17, -6), (18, 20), (19, 20), (25, -5), (27, -3), (28, 10), (29, 10)], [(0, 30), (2, -45), (4, -6)]⟩,
  ⟨[(0, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (11, 1)], [(0, 25), (1, -20), (2, 15), (3, -55), (4, -25), (5, -35), (6, 20), (7, -21), (8, 25), (9, -5), (10, 5), (12, 3), (13, 15), (14, 15), (15, -10), (16, 15), (17, -9), (18, 45), (19, 30), (21, -5), (22, 3), (23, -10), (24, -10), (25, 15), (26, 5), (27, 9), (28, 20), (29, 20)], [(0, 15), (1, -15), (2, -15), (3, 15), (4, -12), (5, -15), (6, 30), (7, 15), (8, -25), (9, 22)]⟩,
  ⟨[(1, 1), (2, -1), (6, -1), (8, -1), (10, -1), (11, -1)], [(0, 25), (1, -15), (2, 18), (3, -50), (4, -35), (5, -15), (6, 15), (7, -12), (8, 30), (9, 15), (10, -5), (12, -3), (13, 10), (14, 10), (15, -20), (16, 15), (17, -15), (18, 40), (19, 25), (25, -5), (27, -3), (28, 10), (29, 10)], [(0, 30), (2, -45), (4, -6), (5, -30), (6, 15), (7, 45), (8, -10), (9, 16)]⟩,
  ⟨[(0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (8, 1), (9, 1), (10, 1)], [(20, 5), (22, 3), (23, -10), (24, -10), (25, -5), (27, -3), (28, 10), (29, 10)], [(5, 30), (6, -15), (7, -35), (8, 20), (9, -23)]⟩,
  ⟨[(1, 1), (2, -1), (7, 1), (8, -1)], [(0, 10), (2, 6), (3, -20), (4, -20), (10, -5), (12, -3), (13, 10), (14, 10), (15, -5), (17, -3), (18, 10), (19, 10), (25, -5), (27, -3), (28, 10), (29, 10)], [(5, 30), (6, -15), (7, -45), (8, 10), (9, -16)]⟩,
  ⟨[(6, -1), (7, -2), (8, -1)], [(0, 5), (2, 3), (3, -35), (4, -35), (5, 5), (7, 3), (8, 15), (9, 15), (10, -5), (12, -3), (13, 10), (14, 10), (18, 25), (19, 25), (20, 10), (22, 9), (23, -5), (24, -5), (25, -5), (27, -3), (28, 10), (29, 10)], [(6, 15), (7, -10), (8, -20), (9, 17)]⟩,
  ⟨[(0, -1), (1, -1), (2, -1), (3, -1), (6, -1), (7, -1), (8, -1), (11, -1)], [(0, 15), (2, 9), (3, 45), (4, 45), (5, -5), (7, -3), (8, -15), (9, -15), (10, -5), (12, -3), (13, -15), (14, -15), (15, -10), (17, -6), (18, -30), (19, -30), (25, -15), (27, -12), (28, -10), (29, -10)], [(0, 15), (1, -15), (2, -15), (3, 15), (4, -12), (5, -15), (7, 25), (8, 5), (9, -5)]⟩,
  ⟨[(8, 1), (10, -1), (11, -1)], [(0, 15), (2, 9), (3, -30), (4, -30), (5, -5), (7, -3), (8, 10), (9, 10), (10, -5), (12, -3), (13, 10), (14, 10), (15, -10), (17, -6), (18, 20), (19, 20), (25, -10), (27, -6), (28, 20), (29, 20)], [(5, 30), (6, -30), (7, -35), (8, 25), (9, -28)]⟩,
  ⟨[(2, 1), (4, -1), (5, -1)], [(0, 40), (1, -20), (2, 24), (3, -10), (4, 20), (5, -20), (6, 10), (7, -12), (8, 5), (9, -10), (15, -20), (16, 10), (17, -12), (18, 5), (19, -10), (25, -20), (26, 10), (27, -12), (28, 5), (29, -10)], [(0, 30), (1, -30), (2, -35), (3, 25), (4, -28)]⟩,
  ⟨[(0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 2)], [(0, 10), (1, -10), (2, 9), (3, 5), (4, 20), (5, 5), (7, 3), (8, -10), (9, -10), (10, 5), (12, 3), (13, -10), (14, -10), (15, -15), (16, 10), (17, -12), (18, 5), (19, -10), (25, -15), (26, 10), (27, -12), (28, 5), (29, -10)], [(0, 30), (1, -30), (2, -35), (3, 30), (4, -33), (8, -5), (9, 5)]⟩,
  ⟨[(6, -1), (7, -2), (8, -1), (9, 1), (11, -1)], [(0, 40), (1, -20), (2, 24), (3, -10), (4, 20), (5, -40), (6, 20), (7, -24), (8, 10), (9, -20), (15, -20), (16, 15), (17, -15), (18, 15)], [(6, 15), (7, 20), (8, 10), (9, -4)]⟩,
  ⟨[(1, -1), (2, 1), (6, 1), (8, 1), (9, 1)], [(0, 20), (2, 15), (3, 25), (4, 25), (5, -10), (7, -9), (8, 5), (9, 5), (10, -5), (12, -3), (13, -15), (14, -15), (15, -5), (17, -3), (18, -15), (19, -15), (20, -10), (22, -9), (23, 5), (24, 5), (25, -5), (27, -3), (28, -15), (29, -15)], [(0, 15), (2, -20), (4, -6), (5, -30), (6, 15), (7, 45), (8, -10), (9, 16)]⟩,
  ⟨[(0, -5), (1, -5), (3, -5)], [(0, 30), (2, 27), (3, -15), (4, -15), (5, -10), (7, -9), (8, 5), (9, 5), (10, -10), (12, -9), (13, 5), (14, 5), (15, -10), (17, -9), (18, 5), (19, 5), (20, -10), (22, -9), (23, 5), (24, 5), (25, -10), (27, -9), (28, 5), (29, 5)], [(0, 3), (1, -3), (2, -5), (3, 2), (4, -2)]⟩,
  ⟨[(1, -1), (2, 1)], [(0, 5), (1, -15), (3, -40), (4, -25), (5, -5), (6, 15), (7, -3), (8, 25), (9, 10), (10, -5), (12, -3), (13, 10), (14, 10), (15, -10), (16, 15), (17, -6), (18, 35), (19, 20), (20, 10), (22, 9), (23, -5), (24, -5), (25, 5), (27, 6), (28, 5), (29, 5)], [(0, 30), (1, -15), (2, -45), (3, 10), (4, -16), (5, -30), (6, 15), (7, 45), (8, -10), (9, 16)]⟩,
  ⟨[(0, -1), (1, -1), (2, -1), (4, -1), (5, -1)], [(0, 15), (1, 15), (5, -25), (6, 5), (7, -12), (8, 5), (9, -10), (10, 15), (11, -15), (12, 12), (13, -5), (14, 10), (15, -10), (16, -5), (17, -3), (18, 10), (19, 10), (21, -5), (22, 3), (23, -10), (24, -10), (25, 15), (26, -15), (27, 15), (28, -15)], [(3, 5), (4, -5), (8, -5), (9, 5)]⟩,
  ⟨[(4, 1)], [(0, 5), (1, -10), (2, 3), (3, -50), (4, -35), (5, -15), (6, 10), (7, -9), (8, 20), (9, 5), (10, 5), (12, 3), (13, 15), (14, 15), (18, 25), (19, 25), (20, -10), (21, 10), (22, -6), (23, 10), (24, -5), (25, 25), (26, -10), (27, 18), (29, 15)], [(0, 15), (1, -15), (2, -15), (3, 20), (4, -17)]⟩,
  ⟨[(6, 1), (7, 2), (8, 1), (9, -1), (11, 1)], [(0, 95), (1, -40), (2, 57), (3, 25), (4, 85), (5, -85), (6, 40), (7, -51), (8, 5), (9, -55), (10, -5), (12, -3), (13, -15), (14, -15), (15, -50), (16, 30), (17, -36), (19, -30), (20, -10), (22, -9), (23, 5), (24, 5), (25, -5), (27, -3), (28, -15), (29, -15)], [(7, 10), (8, 10), (9, -7)]⟩,
  ⟨[(0, -1), (1, -2), (2, -1), (3, 1), (5, -1)], [(0, 10), (2, 9), (3, -5), (4, -5), (15, -10), (17, -9), (18, 5), (19, 5), (25, -10), (27, -9), (28, 5), (29, 5)], [(1, 60), (2, -10), (3, -50), (4, 47)]⟩,
  ⟨[(8, 15)], [(0, 65), (1, -5), (2, 36), (3, -50), (4, -20), (5, -50), (6, 15), (7, -30), (8, 30), (10, -10), (11, -5), (12, -6), (13, 20), (14, 20), (15, -35), (16, 5), (17, -21), (18, 35), (19, 20), (21, -5), (22, 3), (23, -10), (24, -10), (25, -10), (26, -5), (27, -3), (28, 10), (29, 10)], [(1, 1), (3, -1), (4, 1), (6, -1), (8, 1), (9, -1)]⟩,
  ⟨[(0, 1), (2, 1), (3, 1), (4, 1)], [(0, 45), (1, -5), (2, 24), (3, -20), (4, -5), (5, -25), (6, 10), (7, -15), (8, 15), (10, -5), (12, -3), (13, 10), (14, 10), (15, -30), (16, 10), (17, -18), (18, 25), (19, 10), (20, 10), (22, 9), (23, -5), (24, -5), (25, -15), (26, -5), (27, -6), (28, -5), (29, -5)], [(0, 30), (1, -15), (2, -35), (3, 20), (4, -23), (5, -30), (6, 15), (7, 35), (8, -20), (9, 23)]⟩,
  ⟨[(0, -5), (1, -5), (2, -5), (3, -5), (8, -5)], [(0, 35), (1, -10), (2, 30), (3, -65), (4, -50), (5, -25), (6, 10), (7, -18), (8, 25), (9, 10), (10, -5), (12, -6), (13, 20), (14, 20), (15, -30), (16, 10), (17, -24), (18, 45), (19, 30), (25, -5), (27, -6), (28, 20), (29, 20)], [(1, 3), (3, -3), (4, 3), (5, -3), (7, 5), (8, 1), (9, -1)]⟩,
  ⟨[(6, 1), (7, 1), (8, 2)], [(0, 55), (1, -15), (2, 27), (3, -45), (4, -15), (5, -40), (6, 20), (7, -24), (8, 35), (9, 5), (10, -10), (12, -6), (13, 20), (14, 20), (15, -25), (16, 10), (17, -12), (18, 30), (19, 15), (20, 10), (22, 9), (23, -5), (24, -5), (25, -10), (26, -5)], [(0, 30), (1, -30), (2, -35), (3, 30), (4, -33), (5, -30), (6, 30), (7, 35), (8, -30), (9, 33)]⟩,
  ⟨[(0, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 1)], [(0, 15), (1, -10), (2, 6), (3, 15), (4, 30), (5, -20), (6, 10), (7, -12), (8, 5), (9, -10), (15, 5), (17, 6), (18, -20), (19, -20), (25, 5), (27, 6), (28, -20), (29, -20)], [(0, 15), (2, -20), (4, -6), (5, 15), (6, -30), (7, -15), (8, 25), (9, -22)]⟩,
  ⟨[(0, -1), (1, -1), (2, -1), (5, -1), (6, -1), (7, -1), (8, -1), (11, -1)], [(20, 20), (21, -10), (22, 12), (23, -5), (24, 10), (25, -20), (26, 10), (27, -12), (28, 5), (29, -10)], [(0, 15), (1, -15), (2, -15), (3, 15), (4, -12)]⟩,
  ⟨[(1, 1), (2, -1), (6, -1), (7, -1), (8, -2)], [(0, 10), (2, 3), (3, 15), (4, 15), (10, -10), (12, -6), (13, -5), (14, -5), (17, 3), (18, -10), (19, -10), (27, 3), (28, -10), (29, -10)], [(0, 30), (1, -30), (2, -35), (3, 30), (4, -33), (5, -30), (6, 15), (7, 45), (8, -10), (9, 16)]⟩,
  ⟨[(0, -1), (1, -1), (2, -1), (3, -1), (6, -1), (7, -1), (8, -1), (9, -1)], [(0, 20), (1, -10), (2, 12), (3, -5), (4, 10), (5, -20), (6, 10), (7, -12), (8, 5), (9, -10), (15, -20), (16, 10), (17, -12), (18, 5), (19, -10)], [(5, 15), (7, -25), (8, -5), (9, 5)]⟩,
  ⟨[(0, -1), (2, -1), (3, -1), (4, -1), (6, -1), (8, -1), (10, -1), (11, -1)], [(0, 15), (2, 9), (3, -30), (4, -30), (5, -5), (7, -3), (8, 10), (9, 10), (10, -5), (12, -3), (13, 10), (14, 10), (15, -10), (17, -6), (18, 20), (19, 20), (20, 10), (22, 9), (23, -5), (24, -5), (25, -5), (27, -3), (28, 10), (29, 10)], [(0, 30), (2, -45), (4, -6), (5, -30), (6, 15), (7, 35), (8, -20), (9, 23)]⟩,
  ⟨[(10, -1)], [(0, 5), (2, 6), (3, -20), (4, -20), (15, -5), (17, -6), (18, 20), (19, 20), (20, 5), (22, 6), (23, -20), (24, -20), (25, -5), (27, -6), (28, 20), (29, 20)], [(5, 15), (6, -15), (7, -15), (8, 20), (9, -17)]⟩,
  ⟨[(2, -15), (8, -15)], [(0, 40), (1, -20), (2, 24), (3, -10), (4, 20), (10, -20), (11, 10), (12, -12), (13, 5), (14, -10), (15, -20), (16, 10), (17, -12), (18, 5), (19, -10), (25, -20), (26, 10), (27, -12), (28, 5), (29, -10)], [(1, 1), (3, -1), (4, 1)]⟩,
  ⟨[(0, -1), (2, -1), (3, -1), (4, -1), (6, -1), (7, -1), (8, -2)], [(0, 35), (1, -15), (2, 18), (3, -40), (4, -10), (5, -35), (6, 20), (7, -21), (8, 25), (9, -5), (10, 5), (12, 3), (13, 15), (14, 15), (15, -20), (16, 10), (17, -12), (18, 30), (19, 15), (20, 10), (22, 9), (23, -5), (24, -5), (25, -5), (26, -5)], [(0, 30), (1, -30), (2, -35), (3, 30), (4, -33), (5, -30), (6, 15), (7, 35), (8, -20), (9, 23)]⟩,
  ⟨[(0, 1), (3, 1), (4, 1), (5, 1), (6, 1), (9, 1), (10, 1), (11, 1)], [(0, 5), (2, 6), (3, -20), (4, -20), (15, -5), (17, -6), (18, 20), (19, 20), (25, -5), (27, -6), (28, 20), (29, 20)], [(5, 15), (6, -30), (7, -15), (8, 25), (9, -22)]⟩,
  ⟨[(6, 3), (8, 3), (10, 3), (11, 3)], [(0, 25), (1, -15), (2, 18), (3, -50), (4, -35), (5, -15), (6, 15), (7, -12), (8, 30), (9, 15), (10, -5), (12, -3), (13, 10), (14, 10), (15, -20), (16, 15), (17, -15), (18, 40), (19, 25), (20, 10), (22, 9), (23, -5), (24, -5), (25, -5), (27, -3), (28, 10), (29, 10)], [(0, 10), (2, -15), (4, -2), (5, -10), (7, 15), (9, 2)]⟩
]

def L4_part1 : List (Term 12 30 10 ℤ) := [
  ⟨[(0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (8, 1)], [(0, 10), (1, -25), (2, 18), (3, -25), (4, -10), (5, 25), (6, -5), (7, 12), (8, -5), (9, 10), (10, -15), (11, 15), (12, -12), (13, 5), (14, -10), (15, -15), (16, 15), (17, -15), (18, 15), (21, 5), (22, -3), (23, 10), (24, 10), (25, -15), (26, 15), (27, -15), (28, 15)], [(1, 15), (3, -15), (4, 15), (8, 5), (9, -5)]⟩,
  ⟨[(3, 1), (5, -1)], [(0, 5), (3, -25), (4, -25), (5, -5), (7, -3), (8, 10), (9, 10), (10, -5), (12, -3), (13, 10), (14, 10), (17, 3), (18, 15), (19, 15), (25, 15), (27, 15)], [(1, 15), (2, -10), (3, -20), (4, 17)]⟩,
  ⟨[(0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (8, 1), (9, 1)], [(0, 5), (1, -10), (2, 3), (3, -50), (4, -35), (5, -15), (6, 10), (7, -9), (8, 20), (9, 5), (10, 5), (12, 3), (13, 15), (14, 15), (18, 25), (19, 25), (20, 15), (22, 12), (23, -15), (24, -15), (28, 25), (29, 25)], [(0, 15), (2, -20), (4, -6), (5, -30), (6, 15), (7, 35), (8, -20), (9, 23)]⟩,
  ⟨[(6, 5), (7, 5), (9, 5)], [(0, 25), (1, -10), (2, 18), (3, -25), (4, -10), (5, -25), (6, 10), (7, -18), (8, 25), (9, 10), (15, -25), (16, 10), (17, -18), (18, 25), (19, 10)], [(5, 3), (6, -3), (7, -5), (8, 2), (9, -2)]⟩,
  ⟨[(6, -1), (8, -1), (9, -1)], [(0, 25), (1, -10), (2, 18), (3, -25), (4, -10), (5, -25), (6, 10), (7, -18), (8, 25), (9, 10)], [(0, 15), (2, -20), (4, -6), (5, -15), (7, 20), (9, 6)]⟩,
  ⟨[(0, -1), (1, -1), (2, -1), (4, -1), (5, -1), (6, -1), (7, -1), (8, -1), (10, -1), (11, -1)], [(0, 10), (2, 3), (3, -10), (4, -10), (5, -5), (7, -3), (8, 10), (9, 10), (10, -5), (12, -3), (13, 10), (14, 10), (15, -5), (20, 20), (21, -10), (22, 12), (23, -5), (24, 10), (25, -5)], [(8, 5), (9, -5)]⟩,
  ⟨[(0, -1), (1, -2), (2, -1), (3, 1), (5, -1)], [(0, 5), (1, -15), (2, 3), (3, -25), (4, -10), (5, -5), (6, 5), (7, -4), (8, 10), (9, 5), (10, -5), (11, 5), (12, -4), (13, 10), (14, 5), (16, 10), (17, 1), (18, 15), (19, 5), (25, 5), (26, 5), (27, 5), (28, 5)], [(1, 45), (3, -30), (4, 30)]⟩
]

def L4_terms : List (Term 12 30 10 ℤ) :=
  L4_part0 ++ L4_part1

theorem L4_slice0 : checkSlice L4_terms 0 ((mmTarget 2 6 5 75 0 (fun _ => [])) 0) = true :=
  checkSlice_of_pack 4194304 L4_terms 0 ((mmTarget 2 6 5 75 0 (fun _ => [])) 0) (by decide +kernel) (by decide +kernel)

theorem L4_slice1 : checkSlice L4_terms 1 ((mmTarget 2 6 5 75 0 (fun _ => [])) 1) = true :=
  checkSlice_of_pack 4194304 L4_terms 1 ((mmTarget 2 6 5 75 0 (fun _ => [])) 1) (by decide +kernel) (by decide +kernel)

theorem L4_slice2 : checkSlice L4_terms 2 ((mmTarget 2 6 5 75 0 (fun _ => [])) 2) = true :=
  checkSlice_of_pack 4194304 L4_terms 2 ((mmTarget 2 6 5 75 0 (fun _ => [])) 2) (by decide +kernel) (by decide +kernel)

theorem L4_slice3 : checkSlice L4_terms 3 ((mmTarget 2 6 5 75 0 (fun _ => [])) 3) = true :=
  checkSlice_of_pack 4194304 L4_terms 3 ((mmTarget 2 6 5 75 0 (fun _ => [])) 3) (by decide +kernel) (by decide +kernel)

theorem L4_slice4 : checkSlice L4_terms 4 ((mmTarget 2 6 5 75 0 (fun _ => [])) 4) = true :=
  checkSlice_of_pack 4194304 L4_terms 4 ((mmTarget 2 6 5 75 0 (fun _ => [])) 4) (by decide +kernel) (by decide +kernel)

theorem L4_slice5 : checkSlice L4_terms 5 ((mmTarget 2 6 5 75 0 (fun _ => [])) 5) = true :=
  checkSlice_of_pack 4194304 L4_terms 5 ((mmTarget 2 6 5 75 0 (fun _ => [])) 5) (by decide +kernel) (by decide +kernel)

theorem L4_slice6 : checkSlice L4_terms 6 ((mmTarget 2 6 5 75 0 (fun _ => [])) 6) = true :=
  checkSlice_of_pack 4194304 L4_terms 6 ((mmTarget 2 6 5 75 0 (fun _ => [])) 6) (by decide +kernel) (by decide +kernel)

theorem L4_slice7 : checkSlice L4_terms 7 ((mmTarget 2 6 5 75 0 (fun _ => [])) 7) = true :=
  checkSlice_of_pack 4194304 L4_terms 7 ((mmTarget 2 6 5 75 0 (fun _ => [])) 7) (by decide +kernel) (by decide +kernel)

theorem L4_slice8 : checkSlice L4_terms 8 ((mmTarget 2 6 5 75 0 (fun _ => [])) 8) = true :=
  checkSlice_of_pack 4194304 L4_terms 8 ((mmTarget 2 6 5 75 0 (fun _ => [])) 8) (by decide +kernel) (by decide +kernel)

theorem L4_slice9 : checkSlice L4_terms 9 ((mmTarget 2 6 5 75 0 (fun _ => [])) 9) = true :=
  checkSlice_of_pack 4194304 L4_terms 9 ((mmTarget 2 6 5 75 0 (fun _ => [])) 9) (by decide +kernel) (by decide +kernel)

theorem L4_slice10 : checkSlice L4_terms 10 ((mmTarget 2 6 5 75 0 (fun _ => [])) 10) = true :=
  checkSlice_of_pack 4194304 L4_terms 10 ((mmTarget 2 6 5 75 0 (fun _ => [])) 10) (by decide +kernel) (by decide +kernel)

theorem L4_slice11 : checkSlice L4_terms 11 ((mmTarget 2 6 5 75 0 (fun _ => [])) 11) = true :=
  checkSlice_of_pack 4194304 L4_terms 11 ((mmTarget 2 6 5 75 0 (fun _ => [])) 11) (by decide +kernel) (by decide +kernel)

theorem L4_checked : check L4_terms (mmTarget 2 6 5 75 0 (fun _ => [])) = true := by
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

theorem L4_length : L4_terms.length = 47 := by
  decide +kernel

theorem L4_rank_le (S : Type) [CommRing S] (hD : IsUnit ((75 : ℤ) : S)) :
    tensorRank (Tensor.matMul 2 6 5 : Tensor _ _ _ S) ≤ 47 :=
  (rank_le_of_check (m := 2) (n := 6) (p := 5) 75 0 (fun _ => []) L4_terms L4_checked S
    (by simp) hD).trans_eq
    L4_length

/-! A decomposition of `⟨4, 2, 4⟩` into 26 products with integer coefficients. -/

def L5_part0 : List (Term 8 8 16 ℤ) := [
  ⟨[(6, 1), (7, 1)], [(2, 1)], [(2, -1), (13, 1), (14, 1)]⟩,
  ⟨[(2, 1), (6, 1)], [(1, 1), (2, -1)], [(13, 1)]⟩,
  ⟨[(2, 1), (7, -1)], [(2, 1), (5, -1)], [(6, 1), (13, 1)]⟩,
  ⟨[(7, 1)], [(2, 1), (6, -1)], [(6, 1), (14, -1), (15, 1)]⟩,
  ⟨[(0, 1), (6, 1), (7, 1)], [(2, 1), (6, -1), (7, -1)], [(2, 1), (15, -1)]⟩,
  ⟨[(0, -1), (1, -1), (6, -1), (7, -1)], [(6, 1), (7, 1)], [(2, -1), (12, 1)]⟩,
  ⟨[(3, -1), (7, -1)], [(5, 1), (6, -1)], [(6, 1)]⟩,
  ⟨[(1, 1), (5, -1), (7, 1)], [(4, 1), (6, 1), (7, 1)], [(12, 1)]⟩,
  ⟨[(0, 1), (5, 1), (6, 1)], [(0, 1), (6, 1), (7, 1)], [(10, 1), (12, 1)]⟩,
  ⟨[(2, 1), (3, 1)], [(5, 1)], [(1, 1), (4, 1), (5, 1), (6, 1)]⟩,
  ⟨[(2, 1), (5, 1)], [(0, 1), (5, -1)], [(4, 1), (9, -1)]⟩,
  ⟨[(2, 1)], [(1, 1), (5, -1)], [(5, 1), (7, 1), (9, 1), (13, -1)]⟩,
  ⟨[(1, -1), (2, 1), (3, 1)], [(1, 1), (3, -1), (5, -1)], [(1, 1), (7, -1)]⟩,
  ⟨[(1, -1), (3, 1)], [(1, 1), (3, -1), (5, -1), (7, 1)], [(7, 1)]⟩,
  ⟨[(0, 1), (1, 1), (2, -1), (3, -1)], [(1, 1), (3, -1)], [(1, 1)]⟩,
  ⟨[(2, 1), (4, -1)], [(0, 1), (1, -1)], [(9, 1)]⟩,
  ⟨[(3, 1), (5, -1)], [(4, 1), (5, -1)], [(4, 1)]⟩,
  ⟨[(0, 1), (6, 1)], [(2, 1), (3, 1), (6, -1), (7, -1)], [(10, 1), (15, 1)]⟩,
  ⟨[(4, -1), (5, -1)], [(0, 1)], [(0, 1), (8, -1), (9, -1), (10, 1), (12, -1)]⟩,
  ⟨[(0, -1), (4, 1), (6, -1)], [(0, 1), (2, 1), (3, 1)], [(10, 1)]⟩,
  ⟨[(5, -1)], [(0, 1), (4, -1)], [(4, 1), (8, 1), (10, -1), (11, 1), (12, 1)]⟩,
  ⟨[(0, 1), (4, 1), (5, 1)], [(0, 1), (4, -1), (7, 1)], [(0, 1), (10, -1), (11, 1), (12, -1)]⟩,
  ⟨[(0, 1), (1, 1), (4, 1), (5, 1)], [(4, 1), (7, -1)], [(0, 1), (12, -1)]⟩,
  ⟨[(0, 1), (4, 1)], [(0, 1), (3, -1), (4, -1), (7, 1)], [(10, 1), (11, -1)]⟩,
  ⟨[(1, 1)], [(7, 1)], [(0, 1), (2, -1), (3, 1), (7, 1), (12, -1)]⟩,
  ⟨[(0, 1)], [(3, 1)], [(1, 1), (3, 1), (10, 1), (11, -1), (15, -1)]⟩
]

def L5_terms : List (Term 8 8 16 ℤ) :=
  L5_part0

theorem L5_slice0 : checkSlice L5_terms 0 ((mmTarget 4 2 4 1 0 (fun _ => [])) 0) = true :=
  checkSlice_of_pack 128 L5_terms 0 ((mmTarget 4 2 4 1 0 (fun _ => [])) 0) (by decide +kernel) (by decide +kernel)

theorem L5_slice1 : checkSlice L5_terms 1 ((mmTarget 4 2 4 1 0 (fun _ => [])) 1) = true :=
  checkSlice_of_pack 128 L5_terms 1 ((mmTarget 4 2 4 1 0 (fun _ => [])) 1) (by decide +kernel) (by decide +kernel)

theorem L5_slice2 : checkSlice L5_terms 2 ((mmTarget 4 2 4 1 0 (fun _ => [])) 2) = true :=
  checkSlice_of_pack 128 L5_terms 2 ((mmTarget 4 2 4 1 0 (fun _ => [])) 2) (by decide +kernel) (by decide +kernel)

theorem L5_slice3 : checkSlice L5_terms 3 ((mmTarget 4 2 4 1 0 (fun _ => [])) 3) = true :=
  checkSlice_of_pack 128 L5_terms 3 ((mmTarget 4 2 4 1 0 (fun _ => [])) 3) (by decide +kernel) (by decide +kernel)

theorem L5_slice4 : checkSlice L5_terms 4 ((mmTarget 4 2 4 1 0 (fun _ => [])) 4) = true :=
  checkSlice_of_pack 128 L5_terms 4 ((mmTarget 4 2 4 1 0 (fun _ => [])) 4) (by decide +kernel) (by decide +kernel)

theorem L5_slice5 : checkSlice L5_terms 5 ((mmTarget 4 2 4 1 0 (fun _ => [])) 5) = true :=
  checkSlice_of_pack 128 L5_terms 5 ((mmTarget 4 2 4 1 0 (fun _ => [])) 5) (by decide +kernel) (by decide +kernel)

theorem L5_slice6 : checkSlice L5_terms 6 ((mmTarget 4 2 4 1 0 (fun _ => [])) 6) = true :=
  checkSlice_of_pack 128 L5_terms 6 ((mmTarget 4 2 4 1 0 (fun _ => [])) 6) (by decide +kernel) (by decide +kernel)

theorem L5_slice7 : checkSlice L5_terms 7 ((mmTarget 4 2 4 1 0 (fun _ => [])) 7) = true :=
  checkSlice_of_pack 128 L5_terms 7 ((mmTarget 4 2 4 1 0 (fun _ => [])) 7) (by decide +kernel) (by decide +kernel)

theorem L5_checked : check L5_terms (mmTarget 4 2 4 1 0 (fun _ => [])) = true := by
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

theorem L5_length : L5_terms.length = 26 := by
  decide +kernel

theorem L5_rank_le (S : Type) [CommRing S] :
    tensorRank (Tensor.matMul 4 2 4 : Tensor _ _ _ S) ≤ 26 :=
  (rank_le_of_check (m := 4) (n := 2) (p := 4) 1 0 (fun _ => []) L5_terms L5_checked S
    (by simp) (by simp)).trans_eq
    L5_length

/-! A decomposition of `57` times `⟨4, 2, 7⟩` into 45 products with integer coefficients. -/

def L6_part0 : List (Term 8 14 28 ℤ) := [
  ⟨[(0, 3), (4, 1)], [(2, -1), (4, -1), (5, -1), (6, -1), (9, -1), (11, -1), (12, -1), (13, -1)], [(0, 10), (1, -20), (2, -49), (4, 11), (5, 20), (6, 19), (7, 81), (8, -143), (9, -357), (11, 53), (12, 162), (13, 171), (14, -87), (15, 155), (16, 356), (18, -90), (19, -174), (20, -152), (21, -19), (22, 38), (23, 57), (25, -57), (26, -38)]⟩,
  ⟨[(0, 3), (1, -10), (3, 1), (4, 1), (7, -1)], [(0, -1), (3, -1), (4, 1), (9, 1), (11, 1), (12, 1), (13, 1)], [(0, 10), (1, -10), (2, -29), (4, 1), (5, 10), (6, 9), (7, 81), (8, -62), (9, -176), (11, -9), (12, 81), (13, 71), (14, -87), (15, 68), (16, 182), (18, -3), (19, -87), (20, -65), (21, -19), (22, 19), (23, 38), (25, -19), (26, -19)]⟩,
  ⟨[(0, 16), (1, -16), (2, -10), (3, 10), (4, -9), (5, 9), (6, 7), (7, -7)], [(0, 1)], [(0, 10), (1, -10), (2, -29), (4, 1), (5, 10), (6, 9), (7, 24), (8, -5), (9, -62), (10, 57), (11, 48), (12, 24), (13, -43), (14, -30), (15, 11), (16, 68), (17, -57), (18, -60), (19, -30), (20, 49), (21, -19), (22, 19), (23, 38), (25, -19), (26, -19)]⟩,
  ⟨[(1, 10), (3, -1), (7, 1)], [(1, 1), (3, 1), (4, 1), (6, 1), (8, 1), (10, 1), (11, 1), (13, 1)], [(0, 1), (2, 1), (4, 1), (6, -2), (7, -9), (8, 19), (9, 67), (11, -9), (13, -58), (14, -3), (15, -19), (16, -79), (18, -3), (20, 82), (21, -19), (23, -19), (25, -19), (27, 38)]⟩,
  ⟨[(0, 4), (1, -4), (2, 8), (3, -8), (4, 9), (5, -9), (6, -8), (7, 8)], [(0, 1), (1, 1), (3, 2), (6, 1)], [(0, 10), (1, -10), (2, -29), (4, 1), (5, 10), (6, 9), (7, 81), (8, -62), (9, -176), (11, 48), (12, 81), (13, 14), (14, -87), (15, 68), (16, 182), (18, -60), (19, -87), (20, -8), (21, -19), (22, 19), (23, 38), (25, -19), (26, -19)]⟩,
  ⟨[(1, 7), (3, -1), (5, -1), (7, 4)], [(7, -1), (8, -1), (11, -1), (12, 1), (13, -1)], [(0, 1), (1, -7), (2, -17), (4, 1), (5, 10), (6, 6), (7, -9), (8, -51), (9, -132), (11, -9), (12, 81), (13, 60), (14, -3), (15, 59), (16, 146), (18, -3), (19, -87), (20, -56), (21, -19), (22, 19), (23, 38), (25, -19), (26, -19)]⟩,
  ⟨[(0, 13), (1, -6), (2, -10), (3, 9), (4, -10), (5, 9), (6, 10), (7, -6)], [(0, -1), (1, -1), (3, 1), (4, -1), (5, 1), (6, -1), (10, 1)], [(0, 1), (1, -7), (2, -17), (4, 1), (5, 10), (6, 6), (7, -9), (8, -32), (9, -94), (10, 19), (11, 10), (12, 62), (13, 22), (14, -3), (15, 59), (16, 146), (18, -3), (19, -87), (20, -56), (21, -19), (22, 38), (23, 76), (24, 19), (26, -38), (27, -38)]⟩,
  ⟨[(0, 7), (2, -1), (4, -1), (6, 4)], [(0, 1), (1, 1), (4, 1), (5, -1), (6, 1)], [(0, 1), (1, -8), (2, -19), (4, 1), (5, 11), (6, 7), (7, -9), (8, -61), (9, -171), (10, 19), (11, 10), (12, 110), (13, 51), (14, -3), (15, 100), (16, 247), (18, -3), (19, -147), (20, -97), (21, -19), (22, 57), (23, 114), (24, 19), (26, -57), (27, -57)]⟩,
  ⟨[(0, 2), (1, -2), (2, -3), (3, 3), (4, -3), (5, 3), (6, 3), (7, -3)], [(0, 3), (1, 3), (3, 6), (6, 3)], [(0, 10), (1, -13), (2, -32), (3, -10), (4, -9), (5, 10), (6, 22), (7, 81), (8, -92), (9, -206), (10, -81), (11, -33), (12, 81), (13, 125), (14, -87), (15, 96), (16, 210), (17, 87), (18, 27), (19, -87), (20, -123), (21, -19), (22, 19), (23, 38), (24, 19), (26, -19), (27, -19)]⟩,
  ⟨[(0, 4), (1, -4), (2, -6), (3, 6), (4, -6), (5, 6), (6, 3), (7, -3)], [(1, 3), (5, 3)], [(1, 1), (2, 1), (6, -1), (8, -9), (9, -9), (13, 9), (15, -3), (16, -3), (20, 3), (22, -19), (23, -19), (27, 19)]⟩,
  ⟨[(1, 6), (3, -9), (5, -9), (7, 6)], [(0, -1), (1, -2), (3, 1), (4, -1), (6, -1), (7, -1), (8, -2), (10, 1), (11, -1), (13, -1)], [(0, 11), (1, -17), (2, -37), (4, 11), (5, 20), (6, 6), (7, 72), (8, -132), (9, -313), (11, 53), (12, 162), (13, 98), (14, -90), (15, 146), (16, 320), (18, -90), (19, -174), (20, -56), (21, -38), (22, 38), (23, 57), (25, -57), (26, -38), (27, 38)]⟩,
  ⟨[(0, 13), (2, -10), (4, -10), (6, 10)], [(3, -1), (10, -1)], [(0, 1), (1, -16), (2, -44), (3, 1), (4, 3), (5, 19), (6, 22), (7, -9), (8, -46), (9, -174), (10, 67), (11, 49), (12, 95), (13, 30), (14, -3), (15, 67), (16, 208), (17, -60), (18, -66), (19, -114), (20, -28), (21, -19), (22, 38), (23, 76), (25, -38), (26, -38)]⟩,
  ⟨[(0, 1), (1, 6), (2, 8), (3, -9), (4, 8), (5, -9), (6, -5), (7, 9)], [(0, 1), (1, -3), (2, 1), (3, 2), (5, -2), (6, 1), (8, -4), (9, 1), (10, 2), (11, -1), (12, -1)], [(1, 7), (2, 17), (5, -10), (6, -7), (8, 51), (9, 132), (12, -81), (13, -51), (15, -59), (16, -146), (19, 87), (20, 59), (22, -19), (23, -38), (26, 19), (27, 19)]⟩,
  ⟨[(1, 6), (3, -9), (5, -9), (7, 9)], [(0, 1), (2, 1), (3, 2), (5, 1), (6, 1), (7, 1), (9, 1), (10, 2), (12, 1), (13, 1)], [(1, 3), (2, 3), (4, 1), (5, -10), (6, 6), (8, 30), (9, 30), (11, -9), (12, -81), (13, 60), (15, -28), (16, -28), (18, -3), (19, 87), (20, -56), (25, -19), (26, 19)]⟩,
  ⟨[(1, 10), (3, -1), (7, 1)], [(3, -1), (4, 1), (10, -1), (11, 1)], [(0, 30), (1, -50), (2, -120), (4, 30), (5, 50), (6, 40), (7, 262), (8, -386), (9, -991), (11, 148), (12, 405), (13, 438), (14, -318), (15, 416), (16, 1025), (18, -204), (19, -435), (20, -386), (21, -95), (22, 95), (23, 190), (25, -95), (26, -95)]⟩,
  ⟨[(1, 4), (3, 8), (5, 9), (7, -8)], [(0, -1), (1, -1), (3, -2), (6, -1), (7, -1), (8, -1), (10, -2), (13, -1)], [(1, 10), (2, 30), (5, -10), (6, -20), (8, 81), (9, 243), (12, -81), (13, -162), (15, -87), (16, -261), (19, 87), (20, 174), (22, -19), (23, -57), (26, 19), (27, 38)]⟩,
  ⟨[(0, 1), (1, -10), (2, 8), (3, 1), (4, 8), (6, -5), (7, -1)], [(3, -1), (4, 1), (8, 4), (9, -1), (10, -2), (11, 1), (12, 1)], [(0, 10), (1, -10), (2, -20), (4, 10), (5, 10), (7, 81), (8, -62), (9, -143), (11, 81), (12, 81), (13, -19), (14, -87), (15, 68), (16, 155), (18, -87), (19, -87), (20, 19), (21, -19), (22, 19), (23, 38), (25, -19), (26, -19)]⟩,
  ⟨[(0, 2), (1, -2), (2, -3), (3, 3), (4, -3), (5, 3), (6, 2), (7, -2)], [(0, 3)], [(1, 3), (2, 12), (4, 9), (6, -12), (7, 38), (8, -27), (9, -32), (10, -38), (11, 33), (12, 38), (13, -6), (14, -57), (15, 48), (16, 78), (17, 57), (18, -27), (19, -57), (20, -21), (21, -19), (22, 19), (23, 38), (24, 19), (26, -19), (27, -19)]⟩,
  ⟨[(0, 3), (1, -3), (4, 1), (5, -1), (6, -3), (7, 3)], [(10, -1), (12, -1)], [(0, 1), (1, -1), (2, -2), (4, 1), (5, 1), (7, -9), (8, 9), (9, 18), (11, -9), (12, -9), (14, -3), (15, 3), (16, 6), (18, -3), (19, -3), (21, -19), (22, 19), (23, 38), (25, -19), (26, -19)]⟩,
  ⟨[(0, 1), (1, 6), (2, 8), (3, -9), (4, 8), (5, -9), (6, -5), (7, 6)], [(0, 1), (1, 4), (3, -1), (4, 1), (5, 2), (6, 1), (8, 4), (9, -1), (10, -2), (11, 1), (12, 1)], [(0, 10), (1, -7), (2, -17), (4, 10), (5, 10), (6, -3), (7, 81), (8, -51), (9, -132), (11, 62), (12, 81), (13, -11), (14, -87), (15, 59), (16, 146), (18, -87), (19, -87), (20, 28), (21, -19), (22, 19), (23, 38), (25, -38), (26, -19), (27, 19)]⟩,
  ⟨[(0, 1), (1, -1), (2, 8), (3, -8), (4, 8), (5, -8), (6, -5), (7, 5)], [(8, -4), (9, 1), (10, 2), (11, -1), (12, -1)], [(0, 10), (1, -7), (2, -17), (4, 10), (5, 10), (6, -3), (7, 81), (8, -51), (9, -132), (11, 81), (12, 81), (13, -30), (14, -87), (15, 59), (16, 146), (18, -87), (19, -87), (20, 28), (21, -19), (22, 19), (23, 38), (25, -19), (26, -19)]⟩,
  ⟨[(0, 13), (1, -6), (2, -10), (3, 9), (4, -10), (5, 9), (6, 10), (7, -9)], [(0, 1), (2, 1), (3, 2), (5, 1), (6, 1), (10, 1)], [(1, 3), (2, 3), (3, 10), (4, 11), (6, -14), (8, 30), (9, 30), (10, 81), (11, 72), (13, -102), (15, -28), (16, -28), (17, -87), (18, -90), (20, 118), (24, -19), (25, -38), (27, 38)]⟩,
  ⟨[(0, 13), (1, -13), (2, -10), (3, 10), (4, -10), (5, 10), (6, 10), (7, -10)], [(10, -1)], [(0, 1), (1, 2), (2, 1), (3, 9), (4, 10), (5, 1), (6, -12), (7, -9), (8, 39), (9, 48), (10, 90), (11, 81), (12, -9), (13, -120), (14, -3), (15, -25), (16, -22), (17, -84), (18, -87), (19, -3), (20, 112), (21, -19), (22, 19), (23, 38), (25, -19), (26, -19)]⟩,
  ⟨[(1, 6), (3, -9), (5, -9), (7, 9)], [(0, -1), (1, 1), (2, -1), (3, -2), (6, -1), (7, -1), (8, 1), (9, -1), (10, -2), (13, -1)], [(1, 20), (2, 50), (5, -30), (6, -20), (8, 162), (9, 405), (12, -243), (13, -162), (15, -174), (16, -435), (19, 261), (20, 174), (22, -38), (23, -95), (26, 57), (27, 38)]⟩,
  ⟨[(0, 2), (1, -2), (2, -3), (3, 3), (4, -3), (5, 3), (6, 2), (7, -2)], [(1, 9), (3, -3), (4, 3), (5, 3), (6, 3)], [(0, 11), (1, -8), (2, -19), (4, 11), (5, 11), (6, -3), (7, 72), (8, -42), (9, -133), (10, 19), (11, 72), (12, 72), (13, -30), (14, -90), (15, 62), (16, 152), (18, -90), (19, -90), (20, 28), (21, -38), (22, 38), (23, 57), (24, 19), (25, -38), (26, -38)]⟩,
  ⟨[(0, 1), (2, 8), (4, 8), (6, -5)], [(1, -4), (2, 1), (3, 2), (4, -1), (5, -1), (8, -4), (9, 1), (10, 2), (11, -1), (12, -1)], [(0, 10), (1, -17), (2, -37), (4, 10), (5, 20), (6, 7), (7, 81), (8, -113), (9, -275), (11, 62), (12, 162), (13, 51), (14, -87), (15, 127), (16, 301), (18, -87), (19, -174), (20, -40), (21, -19), (22, 38), (23, 76), (25, -38), (26, -38)]⟩,
  ⟨[(1, 10), (3, -1), (7, 1)], [(0, -1), (3, 1), (4, -1), (7, -1), (10, 1), (11, -1)], [(0, 20), (1, -30), (2, -70), (4, 20), (5, 30), (6, 20), (7, 181), (8, -243), (9, -605), (11, 124), (12, 243), (13, 238), (14, -231), (15, 261), (16, 609), (18, -174), (19, -261), (20, -174), (21, -76), (22, 57), (23, 95), (25, -76), (26, -57), (27, 38)]⟩,
  ⟨[(0, 3), (1, -3), (4, 1), (5, -1)], [(9, -1), (11, -1), (12, -1), (13, -1)], [(0, 10), (1, -10), (2, -29), (4, 1), (5, 10), (6, 9), (7, 81), (8, -81), (9, -252), (11, -9), (12, 81), (13, 90), (14, -87), (15, 87), (16, 258), (18, -3), (19, -87), (20, -84), (21, -19), (22, 19), (23, 38), (25, -19), (26, -19)]⟩,
  ⟨[(1, 9), (3, -9), (5, -8), (7, 6)], [(8, 4), (9, -1), (10, -1), (12, 1)], [(0, 10), (1, -10), (2, -20), (4, 10), (5, 10), (7, 81), (8, -81), (9, -162), (11, 81), (12, 81), (14, -87), (15, 87), (16, 174), (18, -87), (19, -87), (21, -19), (22, 19), (23, 38), (25, -19), (26, -19)]⟩,
  ⟨[(0, 3), (4, 1), (6, -3)], [(3, -1), (5, -1), (10, -1), (12, -1)], [(0, 1), (1, -1), (2, -2), (4, 1), (5, 1), (7, -9), (8, -48), (9, -134), (11, -9), (12, 67), (13, 76), (14, -3), (15, 41), (16, 101), (18, -3), (19, -60), (20, -38), (21, -19), (23, -19), (25, -19), (27, 38)]⟩,
  ⟨[(0, 3), (1, 6), (3, -9), (4, 1), (5, -9), (7, 6)], [(1, 4), (3, -1), (4, 1), (5, 2), (6, 1), (9, 1), (11, 1), (12, 1), (13, 1)], [(0, 10), (1, -10), (2, -20), (4, 10), (5, 10), (7, 81), (8, -81), (9, -181), (11, 62), (12, 81), (13, 19), (14, -87), (15, 87), (16, 174), (18, -87), (19, -87), (21, -19), (22, 19), (23, 19), (25, -38), (26, -19), (27, 19)]⟩,
  ⟨[(1, 7), (3, -1), (5, -1), (7, 1)], [(7, 1), (9, 1), (10, 1), (12, 1), (13, 1)], [(0, 10), (1, -7), (2, -17), (4, 1), (5, 10), (6, 6), (7, 81), (8, -51), (9, -132), (11, -9), (12, 81), (13, 60), (14, -87), (15, 59), (16, 146), (18, -3), (19, -87), (20, -56), (21, -19), (22, 19), (23, 38), (25, -19), (26, -19)]⟩,
  ⟨[(0, 10), (1, -10), (2, -1), (3, 1), (6, 1), (7, -1)], [(0, -1), (1, -1), (3, -1), (4, -1), (6, -1)], [(0, 11), (1, -11), (2, -31), (4, 2), (5, 11), (6, 9), (7, 72), (8, -34), (9, -139), (10, 57), (11, 96), (12, 72), (13, -62), (14, -90), (15, 52), (16, 169), (17, -57), (18, -120), (19, -90), (20, 68), (21, -38), (22, 38), (23, 76), (25, -38), (26, -38)]⟩,
  ⟨[(0, 3), (1, -6), (3, 9), (4, 1), (5, 9), (6, -3), (7, -6)], [(1, -1), (3, 1), (4, -1), (5, 1), (6, -1), (10, 1), (12, 1)], [(0, 1), (1, -1), (2, -2), (4, 1), (5, 1), (7, -9), (8, -10), (9, -39), (11, -9), (12, 10), (13, 38), (14, -3), (15, 3), (16, 6), (18, -3), (19, -3), (21, -19), (23, -19), (25, -19), (27, 38)]⟩,
  ⟨[(0, 3), (1, -10), (3, 1), (4, 1), (6, -3), (7, -1)], [(0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (10, 1), (12, 1)], [(0, 1), (1, -1), (2, -2), (4, 1), (5, 1), (7, -9), (8, -29), (9, -77), (11, -9), (12, 48), (13, 38), (14, -3), (15, 41), (16, 101), (18, -3), (19, -60), (20, -38), (21, -19), (22, 19), (23, 38), (25, -19), (26, -19)]⟩,
  ⟨[(0, 2), (1, -2), (2, -3), (3, 3), (4, -3), (5, 3), (6, 2), (7, -2)], [(1, 3), (5, 3)], [(0, 8), (1, -8), (2, -16), (4, 8), (5, 8), (7, 99), (8, -61), (9, -179), (10, -38), (11, 42), (12, 99), (13, 19), (14, -81), (15, 62), (16, 143), (18, -81), (19, -81), (20, 19), (21, 19), (22, 19), (23, -19), (24, -38), (25, -38), (26, 19), (27, 19)]⟩,
  ⟨[(0, 7), (2, -1), (4, -1), (6, 1)], [(0, -1), (2, -1), (3, -1), (5, -1), (6, -1)], [(0, 10), (1, -7), (2, -26), (3, 10), (4, 21), (5, 10), (6, -14), (7, 81), (8, -32), (9, -146), (10, 81), (11, 134), (12, 81), (13, -102), (14, -87), (15, 40), (16, 154), (17, -87), (18, -177), (19, -87), (20, 137), (21, -19), (22, 19), (23, 38), (24, -19), (25, -76), (26, -19), (27, 57)]⟩,
  ⟨[(0, 3), (1, -6), (3, 9), (4, 1), (5, 9), (7, -9)], [(1, 1), (2, -1), (5, -1), (9, -1), (11, -1), (12, -1), (13, -1)], [(1, 10), (2, 29), (4, -1), (5, -10), (6, -19), (8, 81), (9, 252), (11, 9), (12, -81), (13, -171), (15, -87), (16, -258), (18, 3), (19, 87), (20, 171), (22, -19), (23, -38), (25, 19), (26, 19), (27, 19)]⟩,
  ⟨[(0, 13), (1, -10), (2, -10), (3, 1), (4, -10), (6, 10), (7, -1)], [(1, 1), (3, 1), (4, 1), (6, 1), (10, 1)], [(0, 1), (1, -10), (2, -29), (4, 1), (5, 10), (6, 18), (7, -9), (8, -5), (9, -62), (10, 57), (11, 48), (12, 24), (13, -10), (14, -3), (15, 11), (16, 68), (17, -57), (18, -60), (19, -30), (20, 22), (21, -19), (22, 19), (23, 38), (25, -19), (26, -19)]⟩,
  ⟨[(1, 6), (3, -9), (5, -9), (7, 6)], [(1, -1), (5, -1), (8, -1), (12, -1)], [(0, 19), (1, -13), (2, -23), (4, 19), (5, 10), (6, -6), (7, 171), (8, -92), (9, -154), (11, 133), (12, 81), (13, -60), (14, -171), (15, 115), (16, 202), (18, -171), (19, -87), (20, 56), (21, -19), (22, 38), (23, 76), (25, -57), (26, -19)]⟩
]

def L6_part1 : List (Term 8 14 28 ℤ) := [
  ⟨[(1, 3), (3, -9), (5, -10), (7, 9)], [(8, 1), (11, 1), (13, 1)], [(0, 1), (1, -10), (2, -29), (4, 1), (5, 10), (6, 18), (7, -9), (8, -81), (9, -252), (11, -9), (12, 81), (13, 180), (14, -3), (15, 87), (16, 258), (18, -3), (19, -87), (20, -168), (21, -19), (22, 19), (23, 38), (25, -19), (26, -19)]⟩,
  ⟨[(0, 9), (2, -9), (4, -8), (6, 6)], [(1, -4), (2, 1), (3, 1), (5, -1)], [(0, 10), (1, -10), (2, -20), (4, 10), (5, 10), (7, 81), (8, -62), (9, -162), (11, 62), (12, 81), (14, -87), (15, 68), (16, 155), (18, -87), (19, -87), (20, 19), (21, -19), (22, 19), (23, 19), (25, -38), (26, -19), (27, 19)]⟩,
  ⟨[(0, 3), (2, -9), (4, -10), (6, 9)], [(1, -1), (4, -1), (6, -1)], [(0, 1), (1, -11), (2, -31), (4, 2), (5, 11), (6, 19), (7, -9), (8, -15), (9, -101), (10, 57), (11, 39), (12, 34), (13, 19), (14, -3), (15, 14), (16, 74), (17, -57), (18, -63), (19, -33), (20, 19), (21, -19), (22, 19), (23, 19), (25, -38), (26, -19), (27, 19)]⟩,
  ⟨[(1, 26), (3, -11), (5, -9), (7, 8)], [(0, 1), (7, 1)], [(0, 10), (1, -10), (2, -20), (4, 10), (5, 10), (7, 62), (8, -81), (9, -181), (11, 62), (12, 81), (13, 38), (14, -87), (15, 87), (16, 174), (18, -87), (19, -87), (21, -38), (22, 19), (23, 19), (25, -38), (26, -19), (27, 38)]⟩,
  ⟨[(0, 2), (1, -2), (2, -3), (3, 3), (4, -3), (5, 3), (6, 3), (7, -3)], [(1, 3), (2, -3), (5, -3)], [(1, 3), (2, 4), (3, 10), (4, 11), (6, -14), (8, 30), (9, 21), (10, 81), (11, 72), (13, -102), (15, -28), (16, -31), (17, -87), (18, -90), (20, 118), (23, -19), (24, -19), (25, -38), (27, 38)]⟩
]

def L6_terms : List (Term 8 14 28 ℤ) :=
  L6_part0 ++ L6_part1

theorem L6_slice0 : checkSlice L6_terms 0 ((mmTarget 4 2 7 57 0 (fun _ => [])) 0) = true :=
  checkSlice_of_pack 8388608 L6_terms 0 ((mmTarget 4 2 7 57 0 (fun _ => [])) 0) (by decide +kernel) (by decide +kernel)

theorem L6_slice1 : checkSlice L6_terms 1 ((mmTarget 4 2 7 57 0 (fun _ => [])) 1) = true :=
  checkSlice_of_pack 8388608 L6_terms 1 ((mmTarget 4 2 7 57 0 (fun _ => [])) 1) (by decide +kernel) (by decide +kernel)

theorem L6_slice2 : checkSlice L6_terms 2 ((mmTarget 4 2 7 57 0 (fun _ => [])) 2) = true :=
  checkSlice_of_pack 8388608 L6_terms 2 ((mmTarget 4 2 7 57 0 (fun _ => [])) 2) (by decide +kernel) (by decide +kernel)

theorem L6_slice3 : checkSlice L6_terms 3 ((mmTarget 4 2 7 57 0 (fun _ => [])) 3) = true :=
  checkSlice_of_pack 8388608 L6_terms 3 ((mmTarget 4 2 7 57 0 (fun _ => [])) 3) (by decide +kernel) (by decide +kernel)

theorem L6_slice4 : checkSlice L6_terms 4 ((mmTarget 4 2 7 57 0 (fun _ => [])) 4) = true :=
  checkSlice_of_pack 8388608 L6_terms 4 ((mmTarget 4 2 7 57 0 (fun _ => [])) 4) (by decide +kernel) (by decide +kernel)

theorem L6_slice5 : checkSlice L6_terms 5 ((mmTarget 4 2 7 57 0 (fun _ => [])) 5) = true :=
  checkSlice_of_pack 8388608 L6_terms 5 ((mmTarget 4 2 7 57 0 (fun _ => [])) 5) (by decide +kernel) (by decide +kernel)

theorem L6_slice6 : checkSlice L6_terms 6 ((mmTarget 4 2 7 57 0 (fun _ => [])) 6) = true :=
  checkSlice_of_pack 8388608 L6_terms 6 ((mmTarget 4 2 7 57 0 (fun _ => [])) 6) (by decide +kernel) (by decide +kernel)

theorem L6_slice7 : checkSlice L6_terms 7 ((mmTarget 4 2 7 57 0 (fun _ => [])) 7) = true :=
  checkSlice_of_pack 8388608 L6_terms 7 ((mmTarget 4 2 7 57 0 (fun _ => [])) 7) (by decide +kernel) (by decide +kernel)

theorem L6_checked : check L6_terms (mmTarget 4 2 7 57 0 (fun _ => [])) = true := by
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

theorem L6_length : L6_terms.length = 45 := by
  decide +kernel

theorem L6_rank_le (S : Type) [CommRing S] (hD : IsUnit ((57 : ℤ) : S)) :
    tensorRank (Tensor.matMul 4 2 7 : Tensor _ _ _ S) ≤ 45 :=
  (rank_le_of_check (m := 4) (n := 2) (p := 7) 57 0 (fun _ => []) L6_terms L6_checked S
    (by simp) hD).trans_eq
    L6_length

/-! A decomposition of `⟨5, 2, 5⟩` into 40 products with integer coefficients. -/

def L7_part0 : List (Term 10 10 25 ℤ) := [
  ⟨[(1, 1), (3, 1)], [(5, 1)], [(5, 1), (6, 1)]⟩,
  ⟨[(1, 1), (2, -1)], [(1, 1), (5, 1), (6, -1)], [(0, 1), (5, -1), (6, -1)]⟩,
  ⟨[(2, -1)], [(0, 1), (1, -1), (5, -1), (6, 1)], [(0, 1), (5, -1), (7, -1), (8, -1), (9, 1)]⟩,
  ⟨[(2, -1), (3, -1), (5, -1)], [(0, 1), (1, -1), (3, -1), (5, -1), (6, 1)], [(8, 1), (10, 1)]⟩,
  ⟨[(2, -1), (3, -1), (9, -1)], [(0, 1), (1, -1), (4, 1), (5, -1), (6, 1)], [(9, -1), (20, 1)]⟩,
  ⟨[(0, -1), (1, -1), (6, 1)], [(1, 1), (6, -1), (7, -1)], [(2, 1), (15, 1), (16, 1)]⟩,
  ⟨[(0, 1), (2, 1)], [(0, 1)], [(0, 1)]⟩,
  ⟨[(2, -1), (3, -1)], [(5, 1), (6, -1)], [(6, 1), (10, 1), (15, 1), (20, 1)]⟩,
  ⟨[(2, 1), (3, 1), (8, 1), (9, 1)], [(0, 1), (1, -1), (4, 1)], [(20, 1)]⟩,
  ⟨[(3, -1), (9, -1)], [(0, 1), (1, -1), (4, 1), (5, -1), (6, 1), (9, -1)], [(9, 1)]⟩,
  ⟨[(3, 1), (7, 1)], [(0, 1), (1, -1), (2, -1), (5, -1), (6, 1), (7, 1)], [(7, 1)]⟩,
  ⟨[(0, -1), (1, -1), (6, 1), (7, 1)], [(6, 1), (7, 1)], [(12, 1), (15, 1), (16, 1), (22, -1)]⟩,
  ⟨[(0, -1), (1, -1), (5, -1), (6, 1), (7, 1)], [(1, 1), (2, 1), (3, 1), (6, -1), (7, -1)], [(12, 1), (18, 1)]⟩,
  ⟨[(1, -1), (7, 1), (9, 1)], [(1, 1), (2, 1), (4, -1), (6, -1), (7, -1), (9, 1)], [(19, 1)]⟩,
  ⟨[(0, -1), (1, -1), (4, 1)], [(1, 1), (6, -1), (8, 1)], [(3, -1), (10, 1), (11, 1), (12, -1), (18, -1)]⟩,
  ⟨[(0, -1), (1, -1), (4, 1), (5, 1)], [(6, 1), (8, -1)], [(10, 1), (11, 1), (12, -1), (23, 1)]⟩,
  ⟨[(5, 1)], [(8, 1)], [(8, -1), (10, 1), (11, 1), (12, -1), (13, 1), (18, 1)]⟩,
  ⟨[(0, -1), (4, 1)], [(1, 1), (3, -1), (6, -1), (8, 1)], [(3, 1), (14, -1), (18, 1)]⟩,
  ⟨[(0, -1), (1, -1), (4, 1), (5, 1), (9, 1)], [(1, 1), (3, -1), (4, 1), (6, -1), (8, 1)], [(14, 1), (23, 1)]⟩,
  ⟨[(0, 1), (1, 1), (4, 1), (5, 1), (6, -1), (7, -1)], [(1, 1), (2, 1), (3, 1)], [(12, 1)]⟩,
  ⟨[(0, 1), (1, 1), (4, -1), (5, -1), (8, -1), (9, -1)], [(1, 1), (3, -1), (4, 1)], [(23, 1)]⟩,
  ⟨[(0, 1), (1, 1), (6, -1), (7, -1), (9, -1)], [(1, 1), (2, 1), (4, -1), (6, -1), (7, -1)], [(19, 1), (22, 1)]⟩,
  ⟨[(0, 1), (1, 1), (8, 1)], [(1, 1), (6, -1), (9, -1)], [(4, -1), (14, -1), (19, -1), (20, 1), (21, 1), (22, -1), (23, 1)]⟩,
  ⟨[(0, -1), (1, -1), (6, 1), (7, 1), (8, 1), (9, 1)], [(1, 1), (2, 1), (4, -1)], [(22, 1)]⟩,
  ⟨[(1, 1), (5, -1), (9, -1)], [(1, 1), (3, -1), (4, 1), (6, -1), (8, 1), (9, -1)], [(14, 1)]⟩,
  ⟨[(4, 1)], [(3, 1)], [(3, 1), (10, 1), (12, -1), (13, 1), (18, 1)]⟩,
  ⟨[(8, -1)], [(4, 1)], [(4, 1), (14, 1), (19, 1), (20, 1), (22, -1), (23, -1), (24, -1)]⟩,
  ⟨[(0, 1), (8, 1)], [(1, 1), (4, 1), (6, -1), (9, -1)], [(4, 1), (14, 1), (19, 1)]⟩,
  ⟨[(2, -1), (3, -1), (7, -1)], [(0, 1), (1, -1), (2, -1), (5, -1), (6, 1)], [(7, 1), (15, 1)]⟩,
  ⟨[(0, 1), (1, 1)], [(1, 1)], [(1, 1), (10, 1), (11, 1), (12, -1), (15, 1), (16, 1), (20, -1), (21, -1), (22, 1), (23, -1)]⟩,
  ⟨[(0, 1), (6, -1)], [(1, 1), (2, 1), (6, -1), (7, -1)], [(2, 1), (18, 1), (19, -1)]⟩,
  ⟨[(2, 1), (3, 1), (6, 1), (7, 1)], [(0, 1), (1, -1), (2, -1)], [(15, 1)]⟩,
  ⟨[(0, 1), (1, 1), (8, 1), (9, 1)], [(6, 1), (9, 1)], [(20, 1), (21, 1), (22, -1), (23, 1)]⟩,
  ⟨[(1, -1)], [(1, 1), (6, -1)], [(0, 1), (1, 1), (2, -1), (3, 1), (4, -1), (5, -1), (6, -1), (14, -1), (18, 1), (19, -1)]⟩,
  ⟨[(7, -1)], [(7, 1)], [(7, 1), (15, 1), (16, 1), (17, -1)]⟩,
  ⟨[(3, 1), (5, 1)], [(0, 1), (1, -1), (3, -1), (5, -1), (6, 1), (8, 1)], [(8, 1)]⟩,
  ⟨[(9, -1)], [(9, 1)], [(9, 1), (14, 1), (19, 1), (20, 1), (21, 1), (22, -1), (23, 1), (24, -1)]⟩,
  ⟨[(1, 1), (5, 1), (7, -1)], [(1, 1), (2, 1), (3, 1), (6, -1), (7, -1), (8, -1)], [(18, 1)]⟩,
  ⟨[(2, 1), (3, 1), (4, 1), (5, 1)], [(0, 1), (1, -1), (3, -1)], [(10, 1)]⟩,
  ⟨[(6, 1)], [(2, 1)], [(2, 1), (15, 1), (17, 1)]⟩
]

def L7_terms : List (Term 10 10 25 ℤ) :=
  L7_part0

theorem L7_slice0 : checkSlice L7_terms 0 ((mmTarget 5 2 5 1 0 (fun _ => [])) 0) = true :=
  checkSlice_of_pack 512 L7_terms 0 ((mmTarget 5 2 5 1 0 (fun _ => [])) 0) (by decide +kernel) (by decide +kernel)

theorem L7_slice1 : checkSlice L7_terms 1 ((mmTarget 5 2 5 1 0 (fun _ => [])) 1) = true :=
  checkSlice_of_pack 512 L7_terms 1 ((mmTarget 5 2 5 1 0 (fun _ => [])) 1) (by decide +kernel) (by decide +kernel)

theorem L7_slice2 : checkSlice L7_terms 2 ((mmTarget 5 2 5 1 0 (fun _ => [])) 2) = true :=
  checkSlice_of_pack 512 L7_terms 2 ((mmTarget 5 2 5 1 0 (fun _ => [])) 2) (by decide +kernel) (by decide +kernel)

theorem L7_slice3 : checkSlice L7_terms 3 ((mmTarget 5 2 5 1 0 (fun _ => [])) 3) = true :=
  checkSlice_of_pack 512 L7_terms 3 ((mmTarget 5 2 5 1 0 (fun _ => [])) 3) (by decide +kernel) (by decide +kernel)

theorem L7_slice4 : checkSlice L7_terms 4 ((mmTarget 5 2 5 1 0 (fun _ => [])) 4) = true :=
  checkSlice_of_pack 512 L7_terms 4 ((mmTarget 5 2 5 1 0 (fun _ => [])) 4) (by decide +kernel) (by decide +kernel)

theorem L7_slice5 : checkSlice L7_terms 5 ((mmTarget 5 2 5 1 0 (fun _ => [])) 5) = true :=
  checkSlice_of_pack 512 L7_terms 5 ((mmTarget 5 2 5 1 0 (fun _ => [])) 5) (by decide +kernel) (by decide +kernel)

theorem L7_slice6 : checkSlice L7_terms 6 ((mmTarget 5 2 5 1 0 (fun _ => [])) 6) = true :=
  checkSlice_of_pack 512 L7_terms 6 ((mmTarget 5 2 5 1 0 (fun _ => [])) 6) (by decide +kernel) (by decide +kernel)

theorem L7_slice7 : checkSlice L7_terms 7 ((mmTarget 5 2 5 1 0 (fun _ => [])) 7) = true :=
  checkSlice_of_pack 512 L7_terms 7 ((mmTarget 5 2 5 1 0 (fun _ => [])) 7) (by decide +kernel) (by decide +kernel)

theorem L7_slice8 : checkSlice L7_terms 8 ((mmTarget 5 2 5 1 0 (fun _ => [])) 8) = true :=
  checkSlice_of_pack 512 L7_terms 8 ((mmTarget 5 2 5 1 0 (fun _ => [])) 8) (by decide +kernel) (by decide +kernel)

theorem L7_slice9 : checkSlice L7_terms 9 ((mmTarget 5 2 5 1 0 (fun _ => [])) 9) = true :=
  checkSlice_of_pack 512 L7_terms 9 ((mmTarget 5 2 5 1 0 (fun _ => [])) 9) (by decide +kernel) (by decide +kernel)

theorem L7_checked : check L7_terms (mmTarget 5 2 5 1 0 (fun _ => [])) = true := by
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

theorem L7_length : L7_terms.length = 40 := by
  decide +kernel

theorem L7_rank_le (S : Type) [CommRing S] :
    tensorRank (Tensor.matMul 5 2 5 : Tensor _ _ _ S) ≤ 40 :=
  (rank_le_of_check (m := 5) (n := 2) (p := 5) 1 0 (fun _ => []) L7_terms L7_checked S
    (by simp) (by simp)).trans_eq
    L7_length

/-! A decomposition of `75` times `⟨5, 2, 6⟩` into 47 products with integer coefficients. -/

def L8_part0 : List (Term 10 12 30 ℤ) := [
  ⟨[(0, 15), (1, -15), (2, -30), (3, 30), (4, -15), (5, 15), (6, 25), (7, -25), (8, -22), (9, 22)], [(0, -1), (3, -1), (4, -1), (5, -1)], [(0, 5), (1, -15), (2, 5), (3, -10), (5, 15), (6, -10), (7, 10), (9, 15), (10, -5), (11, 5), (12, 3), (13, -9), (14, 3), (15, -9), (16, 3), (17, 9), (18, -50), (19, 20), (20, 15), (21, 45), (22, -10), (23, 20), (24, -35), (25, 5), (26, 15), (27, 30), (28, -10), (29, 20)]⟩,
  ⟨[(0, 15), (2, -15), (4, -15), (6, 15), (7, 5), (8, -12), (9, -5)], [(0, -1), (1, -1), (2, -1), (4, -1), (5, -1), (6, -1), (7, -1), (8, -1), (11, -1)], [(0, 5), (3, -5), (4, -20), (5, 20), (10, 10), (11, -10), (12, 6), (15, -6), (16, -12), (17, 12), (18, -20), (21, 20), (22, 5), (23, -5), (24, -20), (27, 20), (28, -10), (29, 10)]⟩,
  ⟨[(0, 3), (1, -3), (4, -5), (5, 5), (6, -1), (7, 1), (8, 1), (9, -1)], [(0, 5), (1, 5), (2, 5), (3, 5)], [(0, 30), (1, -10), (2, -10), (3, -20), (5, -20), (12, 27), (13, -9), (14, -9), (15, -18), (17, -18), (18, -15), (19, 5), (20, 5), (21, 10), (23, 10), (24, -15), (25, 5), (26, 5), (27, 10), (29, 10)]⟩,
  ⟨[(0, 5), (1, -5), (2, -5), (3, 5), (4, -5), (5, 5), (6, 5), (7, -5), (8, -4), (9, 4)], [(6, -3), (7, -3), (8, -3), (11, -3)], [(0, 5), (1, -30), (2, 10), (3, 5), (5, 30), (6, -20), (7, 20), (9, 15), (10, -5), (11, 5), (13, -18), (14, 6), (15, 3), (16, 3), (17, 21), (18, -80), (19, 40), (20, 30), (21, 55), (22, -10), (23, 30), (24, -50), (25, 10), (26, 30), (27, 40), (28, -10), (29, 30)]⟩,
  ⟨[(3, 15), (7, -10), (9, 10)], [(6, 1), (7, 1), (10, 1), (11, 1)], [(0, 15), (1, -10), (3, -15), (4, 10), (6, -15), (7, 15), (9, 15), (10, 5), (12, 15), (13, -9), (15, -15), (16, 6), (17, -3), (18, -40), (19, 20), (21, 40), (22, 5), (23, 10), (24, -25), (25, 5), (27, 25), (28, 5), (29, 10)]⟩,
  ⟨[(0, 15), (4, -20), (8, -6)], [(0, -1), (2, -1), (3, -1), (6, -1), (8, -1), (9, -1)], [(0, 15), (1, -20), (4, 5), (6, -10), (7, 10), (12, 6), (13, -12), (15, 3), (16, 3), (17, 3), (18, 15), (19, 5), (21, -10), (22, -10), (23, -10), (24, 30), (25, -10), (27, -10), (28, -10), (29, -10)]⟩,
  ⟨[(2, 15), (6, -10), (8, 10)], [(1, 1), (2, 1), (3, -1), (4, -1)], [(0, 80), (1, -50), (2, -10), (3, -50), (5, -10), (6, -60), (7, 35), (8, 15), (9, 40), (10, -5), (11, 15), (12, 54), (13, -33), (14, -9), (15, -36), (16, 3), (17, -6), (18, -130), (19, 55), (20, 45), (21, 90), (22, -10), (23, 35), (24, -55), (25, 10), (26, 30), (27, 45), (28, -10), (29, 20)]⟩,
  ⟨[(0, 150), (2, -150), (4, -175), (6, 150), (8, -165)], [(0, -1), (1, -1), (2, -2), (6, -1), (7, -1), (8, -2)], [(0, 4), (3, -4), (5, -4), (6, -2), (9, 2), (11, 2), (12, 3), (15, -3), (17, -3), (18, -3), (21, 3), (23, 3)]⟩,
  ⟨[(0, 30), (4, -45), (8, -6)], [(0, 1), (2, 1), (4, 1), (5, 1), (6, 1), (8, 1), (10, 1), (11, 1)], [(0, 15), (1, -5), (2, -5), (3, -10), (5, -5), (12, 9), (13, -3), (14, -3), (15, -6), (17, -3), (18, -30), (19, 10), (20, 10), (21, 20), (23, 10), (24, -30), (25, 10), (26, 10), (27, 20), (29, 10)]⟩,
  ⟨[(0, 15), (1, -15), (2, -15), (3, 30), (4, -15), (5, 15), (6, 15), (7, -25), (8, -12), (9, 22)], [(0, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (11, 1)], [(0, 25), (1, -35), (2, 5), (3, -10), (5, 15), (6, -20), (7, 20), (9, 15), (10, -5), (11, 5), (12, 15), (13, -21), (14, 3), (15, -9), (16, 3), (17, 9), (18, -55), (19, 25), (20, 15), (21, 45), (22, -10), (23, 20), (24, -25), (25, -5), (26, 15), (27, 30), (28, -10), (29, 20)]⟩,
  ⟨[(0, 30), (1, -30), (3, 15), (4, -45), (5, 45), (7, -10), (8, -6), (9, 16)], [(1, 1), (2, -1), (6, -1), (8, -1), (10, -1), (11, -1)], [(0, 25), (1, -15), (2, -5), (3, -20), (5, -5), (6, -15), (7, 15), (9, 15), (12, 18), (13, -12), (14, -3), (15, -15), (17, -3), (18, -50), (19, 30), (20, 10), (21, 40), (23, 10), (24, -35), (25, 15), (26, 10), (27, 25), (29, 10)]⟩,
  ⟨[(1, 30), (3, -15), (5, -35), (7, 20), (9, -23)], [(0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (8, 1), (9, 1), (10, 1)], [(4, 5), (5, -5), (16, 3), (17, -3), (22, -10), (23, 10), (28, -10), (29, 10)]⟩,
  ⟨[(1, 30), (3, -15), (5, -45), (7, 10), (9, -16)], [(1, 1), (2, -1), (7, 1), (8, -1)], [(0, 10), (2, -5), (3, -5), (5, -5), (12, 6), (14, -3), (15, -3), (17, -3), (18, -20), (20, 10), (21, 10), (23, 10), (24, -20), (26, 10), (27, 10), (29, 10)]⟩,
  ⟨[(3, 15), (5, -10), (7, -20), (9, 17)], [(6, -1), (7, -2), (8, -1)], [(0, 5), (1, 5), (2, -5), (4, 10), (5, -5), (12, 3), (13, 3), (14, -3), (16, 9), (17, -3), (18, -35), (19, 15), (20, 10), (21, 25), (22, -5), (23, 10), (24, -35), (25, 15), (26, 10), (27, 25), (28, -5), (29, 10)]⟩,
  ⟨[(0, 15), (1, -15), (2, -15), (4, -15), (5, 25), (6, 15), (7, 5), (8, -12), (9, -5)], [(0, -1), (1, -1), (2, -1), (3, -1), (6, -1), (7, -1), (8, -1), (11, -1)], [(0, 15), (1, -5), (2, -5), (3, -10), (5, -15), (12, 9), (13, -3), (14, -3), (15, -6), (17, -12), (18, 45), (19, -15), (20, -15), (21, -30), (23, -10), (24, 45), (25, -15), (26, -15), (27, -30), (29, -10)]⟩,
  ⟨[(1, 30), (3, -30), (5, -35), (7, 25), (9, -28)], [(8, 1), (10, -1), (11, -1)], [(0, 15), (1, -5), (2, -5), (3, -10), (5, -10), (12, 9), (13, -3), (14, -3), (15, -6), (17, -6), (18, -30), (19, 10), (20, 10), (21, 20), (23, 20), (24, -30), (25, 10), (26, 10), (27, 20), (29, 20)]⟩,
  ⟨[(0, 30), (2, -30), (4, -35), (6, 25), (8, -28)], [(2, 1), (4, -1), (5, -1)], [(0, 40), (1, -20), (3, -20), (5, -20), (6, -20), (7, 10), (9, 10), (11, 10), (12, 24), (13, -12), (15, -12), (17, -12), (18, -10), (19, 5), (21, 5), (23, 5), (24, 20), (25, -10), (27, -10), (29, -10)]⟩,
  ⟨[(0, 30), (2, -30), (4, -35), (6, 30), (7, -5), (8, -33), (9, 5)], [(0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 2)], [(0, 10), (1, 5), (2, 5), (3, -15), (5, -15), (6, -10), (9, 10), (11, 10), (12, 9), (13, 3), (14, 3), (15, -12), (17, -12), (18, 5), (19, -10), (20, -10), (21, 5), (23, 5), (24, 20), (25, -10), (26, -10), (27, -10), (29, -10)]⟩,
  ⟨[(3, 15), (5, 20), (7, 10), (9, -4)], [(6, -1), (7, -2), (8, -1), (9, 1), (11, -1)], [(0, 40), (1, -40), (3, -20), (6, -20), (7, 20), (9, 15), (12, 24), (13, -24), (15, -15), (18, -10), (19, 10), (21, 15), (24, 20), (25, -20)]⟩,
  ⟨[(0, 15), (1, -30), (3, 15), (4, -20), (5, 45), (7, -10), (8, -6), (9, 16)], [(1, -1), (2, 1), (6, 1), (8, 1), (9, 1)], [(0, 20), (1, -10), (2, -5), (3, -5), (4, -10), (5, -5), (12, 15), (13, -9), (14, -3), (15, -3), (16, -9), (17, -3), (18, 25), (19, 5), (20, -15), (21, -15), (22, 5), (23, -15), (24, 25), (25, 5), (26, -15), (27, -15), (28, 5), (29, -15)]⟩,
  ⟨[(0, 3), (2, -3), (4, -5), (6, 2), (8, -2)], [(0, -5), (1, -5), (3, -5)], [(0, 30), (1, -10), (2, -10), (3, -10), (4, -10), (5, -10), (12, 27), (13, -9), (14, -9), (15, -9), (16, -9), (17, -9), (18, -15), (19, 5), (20, 5), (21, 5), (22, 5), (23, 5), (24, -15), (25, 5), (26, 5), (27, 5), (28, 5), (29, 5)]⟩,
  ⟨[(0, 30), (1, -30), (2, -15), (3, 15), (4, -45), (5, 45), (6, 10), (7, -10), (8, -16), (9, 16)], [(1, -1), (2, 1)], [(0, 5), (1, -5), (2, -5), (3, -10), (4, 10), (5, 5), (6, -15), (7, 15), (9, 15), (13, -3), (14, -3), (15, -6), (16, 9), (17, 6), (18, -40), (19, 25), (20, 10), (21, 35), (22, -5), (23, 5), (24, -25), (25, 10), (26, 10), (27, 20), (28, -5), (29, 5)]⟩,
  ⟨[(6, 5), (7, -5), (8, -5), (9, 5)], [(0, -1), (1, -1), (2, -1), (4, -1), (5, -1)], [(0, 15), (1, -25), (2, 15), (3, -10), (5, 15), (6, 15), (7, 5), (8, -15), (9, -5), (10, -5), (11, -15), (13, -12), (14, 12), (15, -3), (16, 3), (17, 15), (19, 5), (20, -5), (21, 10), (22, -10), (23, -15), (25, -10), (26, 10), (27, 10), (28, -10)]⟩,
  ⟨[(0, 15), (2, -15), (4, -15), (6, 20), (8, -17)], [(4, 1)], [(0, 5), (1, -15), (2, 5), (4, -10), (5, 25), (6, -10), (7, 10), (10, 10), (11, -10), (12, 3), (13, -9), (14, 3), (16, -6), (17, 18), (18, -50), (19, 20), (20, 15), (21, 25), (22, 10), (24, -35), (25, 5), (26, 15), (27, 25), (28, -5), (29, 15)]⟩,
  ⟨[(5, 10), (7, 10), (9, -7)], [(6, 1), (7, 2), (8, 1), (9, -1), (11, 1)], [(0, 95), (1, -85), (2, -5), (3, -50), (4, -10), (5, -5), (6, -40), (7, 40), (9, 30), (12, 57), (13, -51), (14, -3), (15, -36), (16, -9), (17, -3), (18, 25), (19, 5), (20, -15), (22, 5), (23, -15), (24, 85), (25, -55), (26, -15), (27, -30), (28, 5), (29, -15)]⟩,
  ⟨[(2, 60), (4, -10), (6, -50), (8, 47)], [(0, -1), (1, -2), (2, -1), (3, 1), (5, -1)], [(0, 10), (3, -10), (5, -10), (12, 9), (15, -9), (17, -9), (18, -5), (21, 5), (23, 5), (24, -5), (27, 5), (29, 5)]⟩,
  ⟨[(2, 1), (3, -1), (6, -1), (7, 1), (8, 1), (9, -1)], [(8, 15)], [(0, 65), (1, -50), (2, -10), (3, -35), (5, -10), (6, -5), (7, 15), (8, -5), (9, 5), (10, -5), (11, -5), (12, 36), (13, -30), (14, -6), (15, -21), (16, 3), (17, -3), (18, -50), (19, 30), (20, 20), (21, 35), (22, -10), (23, 10), (24, -20), (26, 20), (27, 20), (28, -10), (29, 10)]⟩,
  ⟨[(0, 30), (1, -30), (2, -15), (3, 15), (4, -35), (5, 35), (6, 20), (7, -20), (8, -23), (9, 23)], [(0, 1), (2, 1), (3, 1), (4, 1)], [(0, 45), (1, -25), (2, -5), (3, -30), (4, 10), (5, -15), (6, -5), (7, 10), (9, 10), (11, -5), (12, 24), (13, -15), (14, -3), (15, -18), (16, 9), (17, -6), (18, -20), (19, 15), (20, 10), (21, 25), (22, -5), (23, -5), (24, -5), (26, 10), (27, 10), (28, -5), (29, -5)]⟩,
  ⟨[(1, -3), (2, 3), (5, 5), (6, -3), (7, 1), (8, 3), (9, -1)], [(0, -5), (1, -5), (2, -5), (3, -5), (8, -5)], [(0, 35), (1, -25), (2, -5), (3, -30), (5, -5), (6, -10), (7, 10), (9, 10), (12, 30), (13, -18), (14, -6), (15, -24), (17, -6), (18, -65), (19, 25), (20, 20), (21, 45), (23, 20), (24, -50), (25, 10), (26, 20), (27, 30), (29, 20)]⟩,
  ⟨[(0, 30), (1, -30), (2, -30), (3, 30), (4, -35), (5, 35), (6, 30), (7, -30), (8, -33), (9, 33)], [(6, 1), (7, 1), (8, 2)], [(0, 55), (1, -40), (2, -10), (3, -25), (4, 10), (5, -10), (6, -15), (7, 20), (9, 10), (11, -5), (12, 27), (13, -24), (14, -6), (15, -12), (16, 9), (18, -45), (19, 35), (20, 20), (21, 30), (22, -5), (24, -15), (25, 5), (26, 20), (27, 15), (28, -5)]⟩,
  ⟨[(0, 15), (1, 15), (3, -30), (4, -20), (5, -15), (7, 25), (8, -6), (9, -22)], [(0, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 1)], [(0, 15), (1, -20), (3, 5), (5, 5), (6, -10), (7, 10), (12, 6), (13, -12), (15, 6), (17, 6), (18, 15), (19, 5), (21, -20), (23, -20), (24, 30), (25, -10), (27, -20), (29, -20)]⟩,
  ⟨[(0, 15), (2, -15), (4, -15), (6, 15), (8, -12)], [(0, -1), (1, -1), (2, -1), (5, -1), (6, -1), (7, -1), (8, -1), (11, -1)], [(4, 20), (5, -20), (10, -10), (11, 10), (16, 12), (17, -12), (22, -5), (23, 5), (28, 10), (29, -10)]⟩,
  ⟨[(0, 30), (1, -30), (2, -30), (3, 15), (4, -35), (5, 45), (6, 30), (7, -10), (8, -33), (9, 16)], [(1, 1), (2, -1), (6, -1), (7, -1), (8, -2)], [(0, 10), (2, -10), (12, 3), (14, -6), (15, 3), (17, 3), (18, 15), (20, -5), (21, -10), (23, -10), (24, 15), (26, -5), (27, -10), (29, -10)]⟩,
  ⟨[(1, 15), (5, -25), (7, -5), (9, 5)], [(0, -1), (1, -1), (2, -1), (3, -1), (6, -1), (7, -1), (8, -1), (9, -1)], [(0, 20), (1, -20), (3, -20), (6, -10), (7, 10), (9, 10), (12, 12), (13, -12), (15, -12), (18, -5), (19, 5), (21, 5), (24, 10), (25, -10), (27, -10)]⟩,
  ⟨[(0, 30), (1, -30), (3, 15), (4, -45), (5, 35), (7, -20), (8, -6), (9, 23)], [(0, -1), (2, -1), (3, -1), (4, -1), (6, -1), (8, -1), (10, -1), (11, -1)], [(0, 15), (1, -5), (2, -5), (3, -10), (4, 10), (5, -5), (12, 9), (13, -3), (14, -3), (15, -6), (16, 9), (17, -3), (18, -30), (19, 10), (20, 10), (21, 20), (22, -5), (23, 10), (24, -30), (25, 10), (26, 10), (27, 20), (28, -5), (29, 10)]⟩,
  ⟨[(1, 15), (3, -15), (5, -15), (7, 20), (9, -17)], [(10, -1)], [(0, 5), (3, -5), (4, 5), (5, -5), (12, 6), (15, -6), (16, 6), (17, -6), (18, -20), (21, 20), (22, -20), (23, 20), (24, -20), (27, 20), (28, -20), (29, 20)]⟩,
  ⟨[(2, 1), (6, -1), (8, 1)], [(2, -15), (8, -15)], [(0, 40), (2, -20), (3, -20), (5, -20), (6, -20), (8, 10), (9, 10), (11, 10), (12, 24), (14, -12), (15, -12), (17, -12), (18, -10), (20, 5), (21, 5), (23, 5), (24, 20), (26, -10), (27, -10), (29, -10)]⟩,
  ⟨[(0, 30), (1, -30), (2, -30), (3, 15), (4, -35), (5, 35), (6, 30), (7, -20), (8, -33), (9, 23)], [(0, -1), (2, -1), (3, -1), (4, -1), (6, -1), (7, -1), (8, -2)], [(0, 35), (1, -35), (2, 5), (3, -20), (4, 10), (5, -5), (6, -15), (7, 20), (9, 10), (11, -5), (12, 18), (13, -21), (14, 3), (15, -12), (16, 9), (18, -40), (19, 25), (20, 15), (21, 30), (22, -5), (24, -10), (25, -5), (26, 15), (27, 15), (28, -5)]⟩,
  ⟨[(1, 15), (3, -30), (5, -15), (7, 25), (9, -22)], [(0, 1), (3, 1), (4, 1), (5, 1), (6, 1), (9, 1), (10, 1), (11, 1)], [(0, 5), (3, -5), (5, -5), (12, 6), (15, -6), (17, -6), (18, -20), (21, 20), (23, 20), (24, -20), (27, 20), (29, 20)]⟩,
  ⟨[(0, 10), (1, -10), (4, -15), (5, 15), (8, -2), (9, 2)], [(6, 3), (8, 3), (10, 3), (11, 3)], [(0, 25), (1, -15), (2, -5), (3, -20), (4, 10), (5, -5), (6, -15), (7, 15), (9, 15), (12, 18), (13, -12), (14, -3), (15, -15), (16, 9), (17, -3), (18, -50), (19, 30), (20, 10), (21, 40), (22, -5), (23, 10), (24, -35), (25, 15), (26, 10), (27, 25), (28, -5), (29, 10)]⟩
]

def L8_part1 : List (Term 10 12 30 ℤ) := [
  ⟨[(2, 15), (6, -15), (7, 5), (8, 15), (9, -5)], [(0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (8, 1)], [(0, 10), (1, 25), (2, -15), (3, -15), (5, -15), (6, -25), (7, -5), (8, 15), (9, 15), (10, 5), (11, 15), (12, 18), (13, 12), (14, -12), (15, -15), (16, -3), (17, -15), (18, -25), (19, -5), (20, 5), (21, 15), (22, 10), (23, 15), (24, -10), (25, 10), (26, -10), (28, 10)]⟩,
  ⟨[(2, 15), (4, -10), (6, -20), (8, 17)], [(3, 1), (5, -1)], [(0, 5), (1, -5), (2, -5), (5, 15), (13, -3), (14, -3), (15, 3), (17, 15), (18, -25), (19, 10), (20, 10), (21, 15), (24, -25), (25, 10), (26, 10), (27, 15)]⟩,
  ⟨[(0, 15), (1, -30), (3, 15), (4, -20), (5, 35), (7, -20), (8, -6), (9, 23)], [(0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (8, 1), (9, 1)], [(0, 5), (1, -15), (2, 5), (4, 15), (6, -10), (7, 10), (12, 3), (13, -9), (14, 3), (16, 12), (18, -50), (19, 20), (20, 15), (21, 25), (22, -15), (23, 25), (24, -35), (25, 5), (26, 15), (27, 25), (28, -15), (29, 25)]⟩,
  ⟨[(1, 3), (3, -3), (5, -5), (7, 2), (9, -2)], [(6, 5), (7, 5), (9, 5)], [(0, 25), (1, -25), (3, -25), (6, -10), (7, 10), (9, 10), (12, 18), (13, -18), (15, -18), (18, -25), (19, 25), (21, 25), (24, -10), (25, 10), (27, 10)]⟩,
  ⟨[(0, 15), (1, -15), (4, -20), (5, 20), (8, -6), (9, 6)], [(6, -1), (8, -1), (9, -1)], [(0, 25), (1, -25), (6, -10), (7, 10), (12, 18), (13, -18), (18, -25), (19, 25), (24, -10), (25, 10)]⟩,
  ⟨[(7, 5), (9, -5)], [(0, -1), (1, -1), (2, -1), (4, -1), (5, -1), (6, -1), (7, -1), (8, -1), (10, -1), (11, -1)], [(0, 10), (1, -5), (2, -5), (3, -5), (4, 20), (5, -5), (10, -10), (12, 3), (13, -3), (14, -3), (16, 12), (18, -10), (19, 10), (20, 10), (22, -5), (24, -10), (25, 10), (26, 10), (28, 10)]⟩,
  ⟨[(2, 45), (6, -30), (8, 30)], [(0, -1), (1, -2), (2, -1), (3, 1), (5, -1)], [(0, 5), (1, -5), (2, -5), (5, 5), (6, -15), (7, 5), (8, 5), (9, 10), (11, 5), (12, 3), (13, -4), (14, -4), (15, 1), (17, 5), (18, -25), (19, 10), (20, 10), (21, 15), (23, 5), (24, -10), (25, 5), (26, 5), (27, 5)]⟩
]

def L8_terms : List (Term 10 12 30 ℤ) :=
  L8_part0 ++ L8_part1

theorem L8_slice0 : checkSlice L8_terms 0 ((mmTarget 5 2 6 75 0 (fun _ => [])) 0) = true :=
  checkSlice_of_pack 4194304 L8_terms 0 ((mmTarget 5 2 6 75 0 (fun _ => [])) 0) (by decide +kernel) (by decide +kernel)

theorem L8_slice1 : checkSlice L8_terms 1 ((mmTarget 5 2 6 75 0 (fun _ => [])) 1) = true :=
  checkSlice_of_pack 4194304 L8_terms 1 ((mmTarget 5 2 6 75 0 (fun _ => [])) 1) (by decide +kernel) (by decide +kernel)

theorem L8_slice2 : checkSlice L8_terms 2 ((mmTarget 5 2 6 75 0 (fun _ => [])) 2) = true :=
  checkSlice_of_pack 4194304 L8_terms 2 ((mmTarget 5 2 6 75 0 (fun _ => [])) 2) (by decide +kernel) (by decide +kernel)

theorem L8_slice3 : checkSlice L8_terms 3 ((mmTarget 5 2 6 75 0 (fun _ => [])) 3) = true :=
  checkSlice_of_pack 4194304 L8_terms 3 ((mmTarget 5 2 6 75 0 (fun _ => [])) 3) (by decide +kernel) (by decide +kernel)

theorem L8_slice4 : checkSlice L8_terms 4 ((mmTarget 5 2 6 75 0 (fun _ => [])) 4) = true :=
  checkSlice_of_pack 4194304 L8_terms 4 ((mmTarget 5 2 6 75 0 (fun _ => [])) 4) (by decide +kernel) (by decide +kernel)

theorem L8_slice5 : checkSlice L8_terms 5 ((mmTarget 5 2 6 75 0 (fun _ => [])) 5) = true :=
  checkSlice_of_pack 4194304 L8_terms 5 ((mmTarget 5 2 6 75 0 (fun _ => [])) 5) (by decide +kernel) (by decide +kernel)

theorem L8_slice6 : checkSlice L8_terms 6 ((mmTarget 5 2 6 75 0 (fun _ => [])) 6) = true :=
  checkSlice_of_pack 4194304 L8_terms 6 ((mmTarget 5 2 6 75 0 (fun _ => [])) 6) (by decide +kernel) (by decide +kernel)

theorem L8_slice7 : checkSlice L8_terms 7 ((mmTarget 5 2 6 75 0 (fun _ => [])) 7) = true :=
  checkSlice_of_pack 4194304 L8_terms 7 ((mmTarget 5 2 6 75 0 (fun _ => [])) 7) (by decide +kernel) (by decide +kernel)

theorem L8_slice8 : checkSlice L8_terms 8 ((mmTarget 5 2 6 75 0 (fun _ => [])) 8) = true :=
  checkSlice_of_pack 4194304 L8_terms 8 ((mmTarget 5 2 6 75 0 (fun _ => [])) 8) (by decide +kernel) (by decide +kernel)

theorem L8_slice9 : checkSlice L8_terms 9 ((mmTarget 5 2 6 75 0 (fun _ => [])) 9) = true :=
  checkSlice_of_pack 4194304 L8_terms 9 ((mmTarget 5 2 6 75 0 (fun _ => [])) 9) (by decide +kernel) (by decide +kernel)

theorem L8_checked : check L8_terms (mmTarget 5 2 6 75 0 (fun _ => [])) = true := by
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

theorem L8_length : L8_terms.length = 47 := by
  decide +kernel

theorem L8_rank_le (S : Type) [CommRing S] (hD : IsUnit ((75 : ℤ) : S)) :
    tensorRank (Tensor.matMul 5 2 6 : Tensor _ _ _ S) ≤ 47 :=
  (rank_le_of_check (m := 5) (n := 2) (p := 6) 75 0 (fun _ => []) L8_terms L8_checked S
    (by simp) hD).trans_eq
    L8_length

/-! A decomposition of `⟨9, 9, 1⟩` into 81 products with integer coefficients. -/

def L9_part0 : List (Term 81 9 9 ℤ) := [
  ⟨[(0, 1)], [(0, 1)], [(0, 1)]⟩,
  ⟨[(1, 1)], [(1, 1)], [(0, 1)]⟩,
  ⟨[(2, 1)], [(2, 1)], [(0, 1)]⟩,
  ⟨[(3, 1)], [(3, 1)], [(0, 1)]⟩,
  ⟨[(4, 1)], [(4, 1)], [(0, 1)]⟩,
  ⟨[(5, 1)], [(5, 1)], [(0, 1)]⟩,
  ⟨[(6, 1)], [(6, 1)], [(0, 1)]⟩,
  ⟨[(7, 1)], [(7, 1)], [(0, 1)]⟩,
  ⟨[(8, 1)], [(8, 1)], [(0, 1)]⟩,
  ⟨[(9, 1)], [(0, 1)], [(1, 1)]⟩,
  ⟨[(10, 1)], [(1, 1)], [(1, 1)]⟩,
  ⟨[(11, 1)], [(2, 1)], [(1, 1)]⟩,
  ⟨[(12, 1)], [(3, 1)], [(1, 1)]⟩,
  ⟨[(13, 1)], [(4, 1)], [(1, 1)]⟩,
  ⟨[(14, 1)], [(5, 1)], [(1, 1)]⟩,
  ⟨[(15, 1)], [(6, 1)], [(1, 1)]⟩,
  ⟨[(16, 1)], [(7, 1)], [(1, 1)]⟩,
  ⟨[(17, 1)], [(8, 1)], [(1, 1)]⟩,
  ⟨[(18, 1)], [(0, 1)], [(2, 1)]⟩,
  ⟨[(19, 1)], [(1, 1)], [(2, 1)]⟩,
  ⟨[(20, 1)], [(2, 1)], [(2, 1)]⟩,
  ⟨[(21, 1)], [(3, 1)], [(2, 1)]⟩,
  ⟨[(22, 1)], [(4, 1)], [(2, 1)]⟩,
  ⟨[(23, 1)], [(5, 1)], [(2, 1)]⟩,
  ⟨[(24, 1)], [(6, 1)], [(2, 1)]⟩,
  ⟨[(25, 1)], [(7, 1)], [(2, 1)]⟩,
  ⟨[(26, 1)], [(8, 1)], [(2, 1)]⟩,
  ⟨[(27, 1)], [(0, 1)], [(3, 1)]⟩,
  ⟨[(28, 1)], [(1, 1)], [(3, 1)]⟩,
  ⟨[(29, 1)], [(2, 1)], [(3, 1)]⟩,
  ⟨[(30, 1)], [(3, 1)], [(3, 1)]⟩,
  ⟨[(31, 1)], [(4, 1)], [(3, 1)]⟩,
  ⟨[(32, 1)], [(5, 1)], [(3, 1)]⟩,
  ⟨[(33, 1)], [(6, 1)], [(3, 1)]⟩,
  ⟨[(34, 1)], [(7, 1)], [(3, 1)]⟩,
  ⟨[(35, 1)], [(8, 1)], [(3, 1)]⟩,
  ⟨[(36, 1)], [(0, 1)], [(4, 1)]⟩,
  ⟨[(37, 1)], [(1, 1)], [(4, 1)]⟩,
  ⟨[(38, 1)], [(2, 1)], [(4, 1)]⟩,
  ⟨[(39, 1)], [(3, 1)], [(4, 1)]⟩
]

def L9_part1 : List (Term 81 9 9 ℤ) := [
  ⟨[(40, 1)], [(4, 1)], [(4, 1)]⟩,
  ⟨[(41, 1)], [(5, 1)], [(4, 1)]⟩,
  ⟨[(42, 1)], [(6, 1)], [(4, 1)]⟩,
  ⟨[(43, 1)], [(7, 1)], [(4, 1)]⟩,
  ⟨[(44, 1)], [(8, 1)], [(4, 1)]⟩,
  ⟨[(45, 1)], [(0, 1)], [(5, 1)]⟩,
  ⟨[(46, 1)], [(1, 1)], [(5, 1)]⟩,
  ⟨[(47, 1)], [(2, 1)], [(5, 1)]⟩,
  ⟨[(48, 1)], [(3, 1)], [(5, 1)]⟩,
  ⟨[(49, 1)], [(4, 1)], [(5, 1)]⟩,
  ⟨[(50, 1)], [(5, 1)], [(5, 1)]⟩,
  ⟨[(51, 1)], [(6, 1)], [(5, 1)]⟩,
  ⟨[(52, 1)], [(7, 1)], [(5, 1)]⟩,
  ⟨[(53, 1)], [(8, 1)], [(5, 1)]⟩,
  ⟨[(54, 1)], [(0, 1)], [(6, 1)]⟩,
  ⟨[(55, 1)], [(1, 1)], [(6, 1)]⟩,
  ⟨[(56, 1)], [(2, 1)], [(6, 1)]⟩,
  ⟨[(57, 1)], [(3, 1)], [(6, 1)]⟩,
  ⟨[(58, 1)], [(4, 1)], [(6, 1)]⟩,
  ⟨[(59, 1)], [(5, 1)], [(6, 1)]⟩,
  ⟨[(60, 1)], [(6, 1)], [(6, 1)]⟩,
  ⟨[(61, 1)], [(7, 1)], [(6, 1)]⟩,
  ⟨[(62, 1)], [(8, 1)], [(6, 1)]⟩,
  ⟨[(63, 1)], [(0, 1)], [(7, 1)]⟩,
  ⟨[(64, 1)], [(1, 1)], [(7, 1)]⟩,
  ⟨[(65, 1)], [(2, 1)], [(7, 1)]⟩,
  ⟨[(66, 1)], [(3, 1)], [(7, 1)]⟩,
  ⟨[(67, 1)], [(4, 1)], [(7, 1)]⟩,
  ⟨[(68, 1)], [(5, 1)], [(7, 1)]⟩,
  ⟨[(69, 1)], [(6, 1)], [(7, 1)]⟩,
  ⟨[(70, 1)], [(7, 1)], [(7, 1)]⟩,
  ⟨[(71, 1)], [(8, 1)], [(7, 1)]⟩,
  ⟨[(72, 1)], [(0, 1)], [(8, 1)]⟩,
  ⟨[(73, 1)], [(1, 1)], [(8, 1)]⟩,
  ⟨[(74, 1)], [(2, 1)], [(8, 1)]⟩,
  ⟨[(75, 1)], [(3, 1)], [(8, 1)]⟩,
  ⟨[(76, 1)], [(4, 1)], [(8, 1)]⟩,
  ⟨[(77, 1)], [(5, 1)], [(8, 1)]⟩,
  ⟨[(78, 1)], [(6, 1)], [(8, 1)]⟩,
  ⟨[(79, 1)], [(7, 1)], [(8, 1)]⟩
]

def L9_part2 : List (Term 81 9 9 ℤ) := [
  ⟨[(80, 1)], [(8, 1)], [(8, 1)]⟩
]

def L9_terms : List (Term 81 9 9 ℤ) :=
  L9_part0 ++ L9_part1 ++ L9_part2

theorem L9_slice0 : checkSlice L9_terms 0 ((mmTarget 9 9 1 1 0 (fun _ => [])) 0) = true :=
  checkSlice_of_pack 8 L9_terms 0 ((mmTarget 9 9 1 1 0 (fun _ => [])) 0) (by decide +kernel) (by decide +kernel)

theorem L9_slice1 : checkSlice L9_terms 1 ((mmTarget 9 9 1 1 0 (fun _ => [])) 1) = true :=
  checkSlice_of_pack 8 L9_terms 1 ((mmTarget 9 9 1 1 0 (fun _ => [])) 1) (by decide +kernel) (by decide +kernel)

theorem L9_slice2 : checkSlice L9_terms 2 ((mmTarget 9 9 1 1 0 (fun _ => [])) 2) = true :=
  checkSlice_of_pack 8 L9_terms 2 ((mmTarget 9 9 1 1 0 (fun _ => [])) 2) (by decide +kernel) (by decide +kernel)

theorem L9_slice3 : checkSlice L9_terms 3 ((mmTarget 9 9 1 1 0 (fun _ => [])) 3) = true :=
  checkSlice_of_pack 8 L9_terms 3 ((mmTarget 9 9 1 1 0 (fun _ => [])) 3) (by decide +kernel) (by decide +kernel)

theorem L9_slice4 : checkSlice L9_terms 4 ((mmTarget 9 9 1 1 0 (fun _ => [])) 4) = true :=
  checkSlice_of_pack 8 L9_terms 4 ((mmTarget 9 9 1 1 0 (fun _ => [])) 4) (by decide +kernel) (by decide +kernel)

theorem L9_slice5 : checkSlice L9_terms 5 ((mmTarget 9 9 1 1 0 (fun _ => [])) 5) = true :=
  checkSlice_of_pack 8 L9_terms 5 ((mmTarget 9 9 1 1 0 (fun _ => [])) 5) (by decide +kernel) (by decide +kernel)

theorem L9_slice6 : checkSlice L9_terms 6 ((mmTarget 9 9 1 1 0 (fun _ => [])) 6) = true :=
  checkSlice_of_pack 8 L9_terms 6 ((mmTarget 9 9 1 1 0 (fun _ => [])) 6) (by decide +kernel) (by decide +kernel)

theorem L9_slice7 : checkSlice L9_terms 7 ((mmTarget 9 9 1 1 0 (fun _ => [])) 7) = true :=
  checkSlice_of_pack 8 L9_terms 7 ((mmTarget 9 9 1 1 0 (fun _ => [])) 7) (by decide +kernel) (by decide +kernel)

theorem L9_slice8 : checkSlice L9_terms 8 ((mmTarget 9 9 1 1 0 (fun _ => [])) 8) = true :=
  checkSlice_of_pack 8 L9_terms 8 ((mmTarget 9 9 1 1 0 (fun _ => [])) 8) (by decide +kernel) (by decide +kernel)

theorem L9_slice9 : checkSlice L9_terms 9 ((mmTarget 9 9 1 1 0 (fun _ => [])) 9) = true :=
  checkSlice_of_pack 8 L9_terms 9 ((mmTarget 9 9 1 1 0 (fun _ => [])) 9) (by decide +kernel) (by decide +kernel)

theorem L9_slice10 : checkSlice L9_terms 10 ((mmTarget 9 9 1 1 0 (fun _ => [])) 10) = true :=
  checkSlice_of_pack 8 L9_terms 10 ((mmTarget 9 9 1 1 0 (fun _ => [])) 10) (by decide +kernel) (by decide +kernel)

theorem L9_slice11 : checkSlice L9_terms 11 ((mmTarget 9 9 1 1 0 (fun _ => [])) 11) = true :=
  checkSlice_of_pack 8 L9_terms 11 ((mmTarget 9 9 1 1 0 (fun _ => [])) 11) (by decide +kernel) (by decide +kernel)

theorem L9_slice12 : checkSlice L9_terms 12 ((mmTarget 9 9 1 1 0 (fun _ => [])) 12) = true :=
  checkSlice_of_pack 8 L9_terms 12 ((mmTarget 9 9 1 1 0 (fun _ => [])) 12) (by decide +kernel) (by decide +kernel)

theorem L9_slice13 : checkSlice L9_terms 13 ((mmTarget 9 9 1 1 0 (fun _ => [])) 13) = true :=
  checkSlice_of_pack 8 L9_terms 13 ((mmTarget 9 9 1 1 0 (fun _ => [])) 13) (by decide +kernel) (by decide +kernel)

theorem L9_slice14 : checkSlice L9_terms 14 ((mmTarget 9 9 1 1 0 (fun _ => [])) 14) = true :=
  checkSlice_of_pack 8 L9_terms 14 ((mmTarget 9 9 1 1 0 (fun _ => [])) 14) (by decide +kernel) (by decide +kernel)

theorem L9_slice15 : checkSlice L9_terms 15 ((mmTarget 9 9 1 1 0 (fun _ => [])) 15) = true :=
  checkSlice_of_pack 8 L9_terms 15 ((mmTarget 9 9 1 1 0 (fun _ => [])) 15) (by decide +kernel) (by decide +kernel)

theorem L9_slice16 : checkSlice L9_terms 16 ((mmTarget 9 9 1 1 0 (fun _ => [])) 16) = true :=
  checkSlice_of_pack 8 L9_terms 16 ((mmTarget 9 9 1 1 0 (fun _ => [])) 16) (by decide +kernel) (by decide +kernel)

theorem L9_slice17 : checkSlice L9_terms 17 ((mmTarget 9 9 1 1 0 (fun _ => [])) 17) = true :=
  checkSlice_of_pack 8 L9_terms 17 ((mmTarget 9 9 1 1 0 (fun _ => [])) 17) (by decide +kernel) (by decide +kernel)

theorem L9_slice18 : checkSlice L9_terms 18 ((mmTarget 9 9 1 1 0 (fun _ => [])) 18) = true :=
  checkSlice_of_pack 8 L9_terms 18 ((mmTarget 9 9 1 1 0 (fun _ => [])) 18) (by decide +kernel) (by decide +kernel)

theorem L9_slice19 : checkSlice L9_terms 19 ((mmTarget 9 9 1 1 0 (fun _ => [])) 19) = true :=
  checkSlice_of_pack 8 L9_terms 19 ((mmTarget 9 9 1 1 0 (fun _ => [])) 19) (by decide +kernel) (by decide +kernel)

theorem L9_slice20 : checkSlice L9_terms 20 ((mmTarget 9 9 1 1 0 (fun _ => [])) 20) = true :=
  checkSlice_of_pack 8 L9_terms 20 ((mmTarget 9 9 1 1 0 (fun _ => [])) 20) (by decide +kernel) (by decide +kernel)

theorem L9_slice21 : checkSlice L9_terms 21 ((mmTarget 9 9 1 1 0 (fun _ => [])) 21) = true :=
  checkSlice_of_pack 8 L9_terms 21 ((mmTarget 9 9 1 1 0 (fun _ => [])) 21) (by decide +kernel) (by decide +kernel)

theorem L9_slice22 : checkSlice L9_terms 22 ((mmTarget 9 9 1 1 0 (fun _ => [])) 22) = true :=
  checkSlice_of_pack 8 L9_terms 22 ((mmTarget 9 9 1 1 0 (fun _ => [])) 22) (by decide +kernel) (by decide +kernel)

theorem L9_slice23 : checkSlice L9_terms 23 ((mmTarget 9 9 1 1 0 (fun _ => [])) 23) = true :=
  checkSlice_of_pack 8 L9_terms 23 ((mmTarget 9 9 1 1 0 (fun _ => [])) 23) (by decide +kernel) (by decide +kernel)

theorem L9_slice24 : checkSlice L9_terms 24 ((mmTarget 9 9 1 1 0 (fun _ => [])) 24) = true :=
  checkSlice_of_pack 8 L9_terms 24 ((mmTarget 9 9 1 1 0 (fun _ => [])) 24) (by decide +kernel) (by decide +kernel)

theorem L9_slice25 : checkSlice L9_terms 25 ((mmTarget 9 9 1 1 0 (fun _ => [])) 25) = true :=
  checkSlice_of_pack 8 L9_terms 25 ((mmTarget 9 9 1 1 0 (fun _ => [])) 25) (by decide +kernel) (by decide +kernel)

theorem L9_slice26 : checkSlice L9_terms 26 ((mmTarget 9 9 1 1 0 (fun _ => [])) 26) = true :=
  checkSlice_of_pack 8 L9_terms 26 ((mmTarget 9 9 1 1 0 (fun _ => [])) 26) (by decide +kernel) (by decide +kernel)

theorem L9_slice27 : checkSlice L9_terms 27 ((mmTarget 9 9 1 1 0 (fun _ => [])) 27) = true :=
  checkSlice_of_pack 8 L9_terms 27 ((mmTarget 9 9 1 1 0 (fun _ => [])) 27) (by decide +kernel) (by decide +kernel)

theorem L9_slice28 : checkSlice L9_terms 28 ((mmTarget 9 9 1 1 0 (fun _ => [])) 28) = true :=
  checkSlice_of_pack 8 L9_terms 28 ((mmTarget 9 9 1 1 0 (fun _ => [])) 28) (by decide +kernel) (by decide +kernel)

theorem L9_slice29 : checkSlice L9_terms 29 ((mmTarget 9 9 1 1 0 (fun _ => [])) 29) = true :=
  checkSlice_of_pack 8 L9_terms 29 ((mmTarget 9 9 1 1 0 (fun _ => [])) 29) (by decide +kernel) (by decide +kernel)

theorem L9_slice30 : checkSlice L9_terms 30 ((mmTarget 9 9 1 1 0 (fun _ => [])) 30) = true :=
  checkSlice_of_pack 8 L9_terms 30 ((mmTarget 9 9 1 1 0 (fun _ => [])) 30) (by decide +kernel) (by decide +kernel)

theorem L9_slice31 : checkSlice L9_terms 31 ((mmTarget 9 9 1 1 0 (fun _ => [])) 31) = true :=
  checkSlice_of_pack 8 L9_terms 31 ((mmTarget 9 9 1 1 0 (fun _ => [])) 31) (by decide +kernel) (by decide +kernel)

theorem L9_slice32 : checkSlice L9_terms 32 ((mmTarget 9 9 1 1 0 (fun _ => [])) 32) = true :=
  checkSlice_of_pack 8 L9_terms 32 ((mmTarget 9 9 1 1 0 (fun _ => [])) 32) (by decide +kernel) (by decide +kernel)

theorem L9_slice33 : checkSlice L9_terms 33 ((mmTarget 9 9 1 1 0 (fun _ => [])) 33) = true :=
  checkSlice_of_pack 8 L9_terms 33 ((mmTarget 9 9 1 1 0 (fun _ => [])) 33) (by decide +kernel) (by decide +kernel)

theorem L9_slice34 : checkSlice L9_terms 34 ((mmTarget 9 9 1 1 0 (fun _ => [])) 34) = true :=
  checkSlice_of_pack 8 L9_terms 34 ((mmTarget 9 9 1 1 0 (fun _ => [])) 34) (by decide +kernel) (by decide +kernel)

theorem L9_slice35 : checkSlice L9_terms 35 ((mmTarget 9 9 1 1 0 (fun _ => [])) 35) = true :=
  checkSlice_of_pack 8 L9_terms 35 ((mmTarget 9 9 1 1 0 (fun _ => [])) 35) (by decide +kernel) (by decide +kernel)

theorem L9_slice36 : checkSlice L9_terms 36 ((mmTarget 9 9 1 1 0 (fun _ => [])) 36) = true :=
  checkSlice_of_pack 8 L9_terms 36 ((mmTarget 9 9 1 1 0 (fun _ => [])) 36) (by decide +kernel) (by decide +kernel)

theorem L9_slice37 : checkSlice L9_terms 37 ((mmTarget 9 9 1 1 0 (fun _ => [])) 37) = true :=
  checkSlice_of_pack 8 L9_terms 37 ((mmTarget 9 9 1 1 0 (fun _ => [])) 37) (by decide +kernel) (by decide +kernel)

theorem L9_slice38 : checkSlice L9_terms 38 ((mmTarget 9 9 1 1 0 (fun _ => [])) 38) = true :=
  checkSlice_of_pack 8 L9_terms 38 ((mmTarget 9 9 1 1 0 (fun _ => [])) 38) (by decide +kernel) (by decide +kernel)

theorem L9_slice39 : checkSlice L9_terms 39 ((mmTarget 9 9 1 1 0 (fun _ => [])) 39) = true :=
  checkSlice_of_pack 8 L9_terms 39 ((mmTarget 9 9 1 1 0 (fun _ => [])) 39) (by decide +kernel) (by decide +kernel)

theorem L9_slice40 : checkSlice L9_terms 40 ((mmTarget 9 9 1 1 0 (fun _ => [])) 40) = true :=
  checkSlice_of_pack 8 L9_terms 40 ((mmTarget 9 9 1 1 0 (fun _ => [])) 40) (by decide +kernel) (by decide +kernel)

theorem L9_slice41 : checkSlice L9_terms 41 ((mmTarget 9 9 1 1 0 (fun _ => [])) 41) = true :=
  checkSlice_of_pack 8 L9_terms 41 ((mmTarget 9 9 1 1 0 (fun _ => [])) 41) (by decide +kernel) (by decide +kernel)

theorem L9_slice42 : checkSlice L9_terms 42 ((mmTarget 9 9 1 1 0 (fun _ => [])) 42) = true :=
  checkSlice_of_pack 8 L9_terms 42 ((mmTarget 9 9 1 1 0 (fun _ => [])) 42) (by decide +kernel) (by decide +kernel)

theorem L9_slice43 : checkSlice L9_terms 43 ((mmTarget 9 9 1 1 0 (fun _ => [])) 43) = true :=
  checkSlice_of_pack 8 L9_terms 43 ((mmTarget 9 9 1 1 0 (fun _ => [])) 43) (by decide +kernel) (by decide +kernel)

theorem L9_slice44 : checkSlice L9_terms 44 ((mmTarget 9 9 1 1 0 (fun _ => [])) 44) = true :=
  checkSlice_of_pack 8 L9_terms 44 ((mmTarget 9 9 1 1 0 (fun _ => [])) 44) (by decide +kernel) (by decide +kernel)

theorem L9_slice45 : checkSlice L9_terms 45 ((mmTarget 9 9 1 1 0 (fun _ => [])) 45) = true :=
  checkSlice_of_pack 8 L9_terms 45 ((mmTarget 9 9 1 1 0 (fun _ => [])) 45) (by decide +kernel) (by decide +kernel)

theorem L9_slice46 : checkSlice L9_terms 46 ((mmTarget 9 9 1 1 0 (fun _ => [])) 46) = true :=
  checkSlice_of_pack 8 L9_terms 46 ((mmTarget 9 9 1 1 0 (fun _ => [])) 46) (by decide +kernel) (by decide +kernel)

theorem L9_slice47 : checkSlice L9_terms 47 ((mmTarget 9 9 1 1 0 (fun _ => [])) 47) = true :=
  checkSlice_of_pack 8 L9_terms 47 ((mmTarget 9 9 1 1 0 (fun _ => [])) 47) (by decide +kernel) (by decide +kernel)

theorem L9_slice48 : checkSlice L9_terms 48 ((mmTarget 9 9 1 1 0 (fun _ => [])) 48) = true :=
  checkSlice_of_pack 8 L9_terms 48 ((mmTarget 9 9 1 1 0 (fun _ => [])) 48) (by decide +kernel) (by decide +kernel)

theorem L9_slice49 : checkSlice L9_terms 49 ((mmTarget 9 9 1 1 0 (fun _ => [])) 49) = true :=
  checkSlice_of_pack 8 L9_terms 49 ((mmTarget 9 9 1 1 0 (fun _ => [])) 49) (by decide +kernel) (by decide +kernel)

theorem L9_slice50 : checkSlice L9_terms 50 ((mmTarget 9 9 1 1 0 (fun _ => [])) 50) = true :=
  checkSlice_of_pack 8 L9_terms 50 ((mmTarget 9 9 1 1 0 (fun _ => [])) 50) (by decide +kernel) (by decide +kernel)

theorem L9_slice51 : checkSlice L9_terms 51 ((mmTarget 9 9 1 1 0 (fun _ => [])) 51) = true :=
  checkSlice_of_pack 8 L9_terms 51 ((mmTarget 9 9 1 1 0 (fun _ => [])) 51) (by decide +kernel) (by decide +kernel)

theorem L9_slice52 : checkSlice L9_terms 52 ((mmTarget 9 9 1 1 0 (fun _ => [])) 52) = true :=
  checkSlice_of_pack 8 L9_terms 52 ((mmTarget 9 9 1 1 0 (fun _ => [])) 52) (by decide +kernel) (by decide +kernel)

theorem L9_slice53 : checkSlice L9_terms 53 ((mmTarget 9 9 1 1 0 (fun _ => [])) 53) = true :=
  checkSlice_of_pack 8 L9_terms 53 ((mmTarget 9 9 1 1 0 (fun _ => [])) 53) (by decide +kernel) (by decide +kernel)

theorem L9_slice54 : checkSlice L9_terms 54 ((mmTarget 9 9 1 1 0 (fun _ => [])) 54) = true :=
  checkSlice_of_pack 8 L9_terms 54 ((mmTarget 9 9 1 1 0 (fun _ => [])) 54) (by decide +kernel) (by decide +kernel)

theorem L9_slice55 : checkSlice L9_terms 55 ((mmTarget 9 9 1 1 0 (fun _ => [])) 55) = true :=
  checkSlice_of_pack 8 L9_terms 55 ((mmTarget 9 9 1 1 0 (fun _ => [])) 55) (by decide +kernel) (by decide +kernel)

theorem L9_slice56 : checkSlice L9_terms 56 ((mmTarget 9 9 1 1 0 (fun _ => [])) 56) = true :=
  checkSlice_of_pack 8 L9_terms 56 ((mmTarget 9 9 1 1 0 (fun _ => [])) 56) (by decide +kernel) (by decide +kernel)

theorem L9_slice57 : checkSlice L9_terms 57 ((mmTarget 9 9 1 1 0 (fun _ => [])) 57) = true :=
  checkSlice_of_pack 8 L9_terms 57 ((mmTarget 9 9 1 1 0 (fun _ => [])) 57) (by decide +kernel) (by decide +kernel)

theorem L9_slice58 : checkSlice L9_terms 58 ((mmTarget 9 9 1 1 0 (fun _ => [])) 58) = true :=
  checkSlice_of_pack 8 L9_terms 58 ((mmTarget 9 9 1 1 0 (fun _ => [])) 58) (by decide +kernel) (by decide +kernel)

theorem L9_slice59 : checkSlice L9_terms 59 ((mmTarget 9 9 1 1 0 (fun _ => [])) 59) = true :=
  checkSlice_of_pack 8 L9_terms 59 ((mmTarget 9 9 1 1 0 (fun _ => [])) 59) (by decide +kernel) (by decide +kernel)

theorem L9_slice60 : checkSlice L9_terms 60 ((mmTarget 9 9 1 1 0 (fun _ => [])) 60) = true :=
  checkSlice_of_pack 8 L9_terms 60 ((mmTarget 9 9 1 1 0 (fun _ => [])) 60) (by decide +kernel) (by decide +kernel)

theorem L9_slice61 : checkSlice L9_terms 61 ((mmTarget 9 9 1 1 0 (fun _ => [])) 61) = true :=
  checkSlice_of_pack 8 L9_terms 61 ((mmTarget 9 9 1 1 0 (fun _ => [])) 61) (by decide +kernel) (by decide +kernel)

theorem L9_slice62 : checkSlice L9_terms 62 ((mmTarget 9 9 1 1 0 (fun _ => [])) 62) = true :=
  checkSlice_of_pack 8 L9_terms 62 ((mmTarget 9 9 1 1 0 (fun _ => [])) 62) (by decide +kernel) (by decide +kernel)

theorem L9_slice63 : checkSlice L9_terms 63 ((mmTarget 9 9 1 1 0 (fun _ => [])) 63) = true :=
  checkSlice_of_pack 8 L9_terms 63 ((mmTarget 9 9 1 1 0 (fun _ => [])) 63) (by decide +kernel) (by decide +kernel)

theorem L9_slice64 : checkSlice L9_terms 64 ((mmTarget 9 9 1 1 0 (fun _ => [])) 64) = true :=
  checkSlice_of_pack 8 L9_terms 64 ((mmTarget 9 9 1 1 0 (fun _ => [])) 64) (by decide +kernel) (by decide +kernel)

theorem L9_slice65 : checkSlice L9_terms 65 ((mmTarget 9 9 1 1 0 (fun _ => [])) 65) = true :=
  checkSlice_of_pack 8 L9_terms 65 ((mmTarget 9 9 1 1 0 (fun _ => [])) 65) (by decide +kernel) (by decide +kernel)

theorem L9_slice66 : checkSlice L9_terms 66 ((mmTarget 9 9 1 1 0 (fun _ => [])) 66) = true :=
  checkSlice_of_pack 8 L9_terms 66 ((mmTarget 9 9 1 1 0 (fun _ => [])) 66) (by decide +kernel) (by decide +kernel)

theorem L9_slice67 : checkSlice L9_terms 67 ((mmTarget 9 9 1 1 0 (fun _ => [])) 67) = true :=
  checkSlice_of_pack 8 L9_terms 67 ((mmTarget 9 9 1 1 0 (fun _ => [])) 67) (by decide +kernel) (by decide +kernel)

theorem L9_slice68 : checkSlice L9_terms 68 ((mmTarget 9 9 1 1 0 (fun _ => [])) 68) = true :=
  checkSlice_of_pack 8 L9_terms 68 ((mmTarget 9 9 1 1 0 (fun _ => [])) 68) (by decide +kernel) (by decide +kernel)

theorem L9_slice69 : checkSlice L9_terms 69 ((mmTarget 9 9 1 1 0 (fun _ => [])) 69) = true :=
  checkSlice_of_pack 8 L9_terms 69 ((mmTarget 9 9 1 1 0 (fun _ => [])) 69) (by decide +kernel) (by decide +kernel)

theorem L9_slice70 : checkSlice L9_terms 70 ((mmTarget 9 9 1 1 0 (fun _ => [])) 70) = true :=
  checkSlice_of_pack 8 L9_terms 70 ((mmTarget 9 9 1 1 0 (fun _ => [])) 70) (by decide +kernel) (by decide +kernel)

theorem L9_slice71 : checkSlice L9_terms 71 ((mmTarget 9 9 1 1 0 (fun _ => [])) 71) = true :=
  checkSlice_of_pack 8 L9_terms 71 ((mmTarget 9 9 1 1 0 (fun _ => [])) 71) (by decide +kernel) (by decide +kernel)

theorem L9_slice72 : checkSlice L9_terms 72 ((mmTarget 9 9 1 1 0 (fun _ => [])) 72) = true :=
  checkSlice_of_pack 8 L9_terms 72 ((mmTarget 9 9 1 1 0 (fun _ => [])) 72) (by decide +kernel) (by decide +kernel)

theorem L9_slice73 : checkSlice L9_terms 73 ((mmTarget 9 9 1 1 0 (fun _ => [])) 73) = true :=
  checkSlice_of_pack 8 L9_terms 73 ((mmTarget 9 9 1 1 0 (fun _ => [])) 73) (by decide +kernel) (by decide +kernel)

theorem L9_slice74 : checkSlice L9_terms 74 ((mmTarget 9 9 1 1 0 (fun _ => [])) 74) = true :=
  checkSlice_of_pack 8 L9_terms 74 ((mmTarget 9 9 1 1 0 (fun _ => [])) 74) (by decide +kernel) (by decide +kernel)

theorem L9_slice75 : checkSlice L9_terms 75 ((mmTarget 9 9 1 1 0 (fun _ => [])) 75) = true :=
  checkSlice_of_pack 8 L9_terms 75 ((mmTarget 9 9 1 1 0 (fun _ => [])) 75) (by decide +kernel) (by decide +kernel)

theorem L9_slice76 : checkSlice L9_terms 76 ((mmTarget 9 9 1 1 0 (fun _ => [])) 76) = true :=
  checkSlice_of_pack 8 L9_terms 76 ((mmTarget 9 9 1 1 0 (fun _ => [])) 76) (by decide +kernel) (by decide +kernel)

theorem L9_slice77 : checkSlice L9_terms 77 ((mmTarget 9 9 1 1 0 (fun _ => [])) 77) = true :=
  checkSlice_of_pack 8 L9_terms 77 ((mmTarget 9 9 1 1 0 (fun _ => [])) 77) (by decide +kernel) (by decide +kernel)

theorem L9_slice78 : checkSlice L9_terms 78 ((mmTarget 9 9 1 1 0 (fun _ => [])) 78) = true :=
  checkSlice_of_pack 8 L9_terms 78 ((mmTarget 9 9 1 1 0 (fun _ => [])) 78) (by decide +kernel) (by decide +kernel)

theorem L9_slice79 : checkSlice L9_terms 79 ((mmTarget 9 9 1 1 0 (fun _ => [])) 79) = true :=
  checkSlice_of_pack 8 L9_terms 79 ((mmTarget 9 9 1 1 0 (fun _ => [])) 79) (by decide +kernel) (by decide +kernel)

theorem L9_slice80 : checkSlice L9_terms 80 ((mmTarget 9 9 1 1 0 (fun _ => [])) 80) = true :=
  checkSlice_of_pack 8 L9_terms 80 ((mmTarget 9 9 1 1 0 (fun _ => [])) 80) (by decide +kernel) (by decide +kernel)

theorem L9_checked : check L9_terms (mmTarget 9 9 1 1 0 (fun _ => [])) = true := by
  rw [check_eq_true_iff]
  intro i
  fin_cases i
  · exact L9_slice0
  · exact L9_slice1
  · exact L9_slice2
  · exact L9_slice3
  · exact L9_slice4
  · exact L9_slice5
  · exact L9_slice6
  · exact L9_slice7
  · exact L9_slice8
  · exact L9_slice9
  · exact L9_slice10
  · exact L9_slice11
  · exact L9_slice12
  · exact L9_slice13
  · exact L9_slice14
  · exact L9_slice15
  · exact L9_slice16
  · exact L9_slice17
  · exact L9_slice18
  · exact L9_slice19
  · exact L9_slice20
  · exact L9_slice21
  · exact L9_slice22
  · exact L9_slice23
  · exact L9_slice24
  · exact L9_slice25
  · exact L9_slice26
  · exact L9_slice27
  · exact L9_slice28
  · exact L9_slice29
  · exact L9_slice30
  · exact L9_slice31
  · exact L9_slice32
  · exact L9_slice33
  · exact L9_slice34
  · exact L9_slice35
  · exact L9_slice36
  · exact L9_slice37
  · exact L9_slice38
  · exact L9_slice39
  · exact L9_slice40
  · exact L9_slice41
  · exact L9_slice42
  · exact L9_slice43
  · exact L9_slice44
  · exact L9_slice45
  · exact L9_slice46
  · exact L9_slice47
  · exact L9_slice48
  · exact L9_slice49
  · exact L9_slice50
  · exact L9_slice51
  · exact L9_slice52
  · exact L9_slice53
  · exact L9_slice54
  · exact L9_slice55
  · exact L9_slice56
  · exact L9_slice57
  · exact L9_slice58
  · exact L9_slice59
  · exact L9_slice60
  · exact L9_slice61
  · exact L9_slice62
  · exact L9_slice63
  · exact L9_slice64
  · exact L9_slice65
  · exact L9_slice66
  · exact L9_slice67
  · exact L9_slice68
  · exact L9_slice69
  · exact L9_slice70
  · exact L9_slice71
  · exact L9_slice72
  · exact L9_slice73
  · exact L9_slice74
  · exact L9_slice75
  · exact L9_slice76
  · exact L9_slice77
  · exact L9_slice78
  · exact L9_slice79
  · exact L9_slice80

theorem L9_length : L9_terms.length = 81 := by
  decide +kernel

theorem L9_rank_le (S : Type) [CommRing S] :
    tensorRank (Tensor.matMul 9 9 1 : Tensor _ _ _ S) ≤ 81 :=
  (rank_le_of_check (m := 9) (n := 9) (p := 1) 1 0 (fun _ => []) L9_terms L9_checked S
    (by simp) (by simp)).trans_eq
    L9_length

/-! A decomposition of `⟨3, 3, 2⟩` into 15 products with integer coefficients. -/

def L10_part0 : List (Term 9 6 6 ℤ) := [
  ⟨[(0, 1), (6, 1), (7, 1)], [(0, 1), (1, 1)], [(5, 1)]⟩,
  ⟨[(0, 1), (8, 1)], [(0, 1), (5, -1)], [(0, 1), (5, -1)]⟩,
  ⟨[(1, 1), (2, -1), (8, -1)], [(4, -1), (5, -1)], [(0, 1)]⟩,
  ⟨[(8, 1)], [(0, -1), (4, -1)], [(0, 1), (4, -1)]⟩,
  ⟨[(3, 1), (6, 1), (8, -1)], [(0, 1)], [(4, 1), (5, -1)]⟩,
  ⟨[(4, 1), (5, -1), (7, 1)], [(2, 1)], [(2, 1)]⟩,
  ⟨[(3, 1), (7, -1)], [(0, 1), (1, 1), (3, -1)], [(2, 1), (4, -1), (5, 1)]⟩,
  ⟨[(1, 1), (5, 1)], [(2, 1), (4, 1), (5, 1)], [(0, 1), (1, -1), (3, 1)]⟩,
  ⟨[(1, 1)], [(2, 1), (3, 1), (4, 1), (5, 1)], [(1, 1), (3, -1)]⟩,
  ⟨[(3, 1)], [(1, -1), (3, 1)], [(2, 1), (3, -1), (4, -1), (5, 1)]⟩,
  ⟨[(7, 1)], [(0, 1), (1, 1), (2, -1), (3, -1)], [(2, 1), (4, -1)]⟩,
  ⟨[(1, 1), (3, 1), (4, 1)], [(3, 1)], [(3, 1)]⟩,
  ⟨[(5, 1)], [(2, -1), (4, -1)], [(0, 1), (1, -1), (2, -1), (3, 1)]⟩,
  ⟨[(0, 1)], [(1, 1), (5, 1)], [(1, 1), (5, -1)]⟩,
  ⟨[(0, 1), (2, -1), (5, -1)], [(5, 1)], [(0, 1), (1, -1)]⟩
]

def L10_terms : List (Term 9 6 6 ℤ) :=
  L10_part0

theorem L10_slice0 : checkSlice L10_terms 0 ((mmTarget 3 3 2 1 0 (fun _ => [])) 0) = true :=
  checkSlice_of_pack 64 L10_terms 0 ((mmTarget 3 3 2 1 0 (fun _ => [])) 0) (by decide +kernel) (by decide +kernel)

theorem L10_slice1 : checkSlice L10_terms 1 ((mmTarget 3 3 2 1 0 (fun _ => [])) 1) = true :=
  checkSlice_of_pack 64 L10_terms 1 ((mmTarget 3 3 2 1 0 (fun _ => [])) 1) (by decide +kernel) (by decide +kernel)

theorem L10_slice2 : checkSlice L10_terms 2 ((mmTarget 3 3 2 1 0 (fun _ => [])) 2) = true :=
  checkSlice_of_pack 64 L10_terms 2 ((mmTarget 3 3 2 1 0 (fun _ => [])) 2) (by decide +kernel) (by decide +kernel)

theorem L10_slice3 : checkSlice L10_terms 3 ((mmTarget 3 3 2 1 0 (fun _ => [])) 3) = true :=
  checkSlice_of_pack 64 L10_terms 3 ((mmTarget 3 3 2 1 0 (fun _ => [])) 3) (by decide +kernel) (by decide +kernel)

theorem L10_slice4 : checkSlice L10_terms 4 ((mmTarget 3 3 2 1 0 (fun _ => [])) 4) = true :=
  checkSlice_of_pack 64 L10_terms 4 ((mmTarget 3 3 2 1 0 (fun _ => [])) 4) (by decide +kernel) (by decide +kernel)

theorem L10_slice5 : checkSlice L10_terms 5 ((mmTarget 3 3 2 1 0 (fun _ => [])) 5) = true :=
  checkSlice_of_pack 64 L10_terms 5 ((mmTarget 3 3 2 1 0 (fun _ => [])) 5) (by decide +kernel) (by decide +kernel)

theorem L10_slice6 : checkSlice L10_terms 6 ((mmTarget 3 3 2 1 0 (fun _ => [])) 6) = true :=
  checkSlice_of_pack 64 L10_terms 6 ((mmTarget 3 3 2 1 0 (fun _ => [])) 6) (by decide +kernel) (by decide +kernel)

theorem L10_slice7 : checkSlice L10_terms 7 ((mmTarget 3 3 2 1 0 (fun _ => [])) 7) = true :=
  checkSlice_of_pack 64 L10_terms 7 ((mmTarget 3 3 2 1 0 (fun _ => [])) 7) (by decide +kernel) (by decide +kernel)

theorem L10_slice8 : checkSlice L10_terms 8 ((mmTarget 3 3 2 1 0 (fun _ => [])) 8) = true :=
  checkSlice_of_pack 64 L10_terms 8 ((mmTarget 3 3 2 1 0 (fun _ => [])) 8) (by decide +kernel) (by decide +kernel)

theorem L10_checked : check L10_terms (mmTarget 3 3 2 1 0 (fun _ => [])) = true := by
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

theorem L10_length : L10_terms.length = 15 := by
  decide +kernel

theorem L10_rank_le (S : Type) [CommRing S] :
    tensorRank (Tensor.matMul 3 3 2 : Tensor _ _ _ S) ≤ 15 :=
  (rank_le_of_check (m := 3) (n := 3) (p := 2) 1 0 (fun _ => []) L10_terms L10_checked S
    (by simp) (by simp)).trans_eq
    L10_length

/-! A decomposition of `⟨3, 3, 5⟩` into 36 products with integer coefficients. -/

def L11_part0 : List (Term 9 15 15 ℤ) := [
  ⟨[(8, 1)], [(10, 1)], [(10, 1), (14, -1)]⟩,
  ⟨[(2, 1), (5, 1)], [(4, 1), (9, -1), (14, -1)], [(5, 1), (9, -1)]⟩,
  ⟨[(2, 1), (4, -1), (5, 1)], [(4, 1), (9, -1), (10, -1), (14, -1)], [(4, -1), (5, -1), (9, 1)]⟩,
  ⟨[(0, 1), (2, 1), (4, -1), (5, 1)], [(4, 1), (8, 1)], [(4, 1), (8, -1)]⟩,
  ⟨[(3, 1), (4, 1), (6, -1)], [(4, 1), (5, -1), (9, -1), (10, -1), (14, -1)], [(5, -1), (14, -1)]⟩,
  ⟨[(3, 1), (6, -1)], [(0, 1), (4, 1), (5, -1), (9, -1), (10, -1), (14, -1)], [(5, 1)]⟩,
  ⟨[(4, 1), (5, -1)], [(10, 1), (14, 1)], [(4, 1), (6, 1), (9, -1)]⟩,
  ⟨[(3, 1), (4, 1), (6, -1), (8, -1)], [(6, 1), (7, 1), (10, -1), (14, -1)], [(6, 1), (14, 1)]⟩,
  ⟨[(2, 1)], [(10, 1)], [(0, 1), (4, -1), (5, -1), (9, 1)]⟩,
  ⟨[(3, 1), (4, 1), (6, -1), (7, -1)], [(5, 1), (6, 1), (7, 1), (9, 1)], [(14, -1)]⟩,
  ⟨[(1, 1), (2, -1), (4, 1), (5, -1)], [(8, 1), (9, 1)], [(4, 1)]⟩,
  ⟨[(0, 1), (1, 1)], [(8, 1)], [(3, 1), (4, -1), (13, -1)]⟩,
  ⟨[(3, 1), (4, 1)], [(4, 1)], [(8, -1), (9, 1), (14, 1)]⟩,
  ⟨[(0, 1), (2, 1), (3, 1), (5, 1)], [(2, 1), (3, 1), (4, 1)], [(8, 1)]⟩,
  ⟨[(0, 1), (1, 1), (7, 1)], [(0, 1), (3, 1), (8, -1), (13, -1)], [(0, 1), (13, -1)]⟩,
  ⟨[(0, 1)], [(3, 1), (8, -1), (13, -1)], [(0, -1), (2, -1), (3, 1)]⟩,
  ⟨[(0, 1), (1, 1), (7, 1), (8, -1)], [(1, 1), (13, 1)], [(1, 1), (13, -1)]⟩,
  ⟨[(7, 1)], [(5, 1)], [(0, -1), (10, 1), (14, -1)]⟩,
  ⟨[(6, 1)], [(0, 1)], [(5, 1), (10, 1), (13, -1)]⟩,
  ⟨[(7, 1), (8, -1)], [(6, 1), (7, 1)], [(1, -1), (11, 1), (14, -1)]⟩,
  ⟨[(3, 1), (6, -1), (8, -1)], [(1, 1), (6, -1), (7, -1), (11, -1), (12, -1)], [(6, 1), (12, 1)]⟩,
  ⟨[(0, 1), (2, 1), (5, 1)], [(2, 1), (3, 1), (8, -1), (13, -1)], [(2, 1), (8, -1)]⟩,
  ⟨[(1, 1), (7, 1), (8, -1)], [(1, 1), (6, -1), (7, -1), (11, -1)], [(1, -1), (11, 1), (12, -1)]⟩,
  ⟨[(1, 1), (7, 1)], [(0, 2), (1, -1), (3, 2), (5, -2), (6, 1), (8, -2), (11, 1), (13, -2)], [(11, 1), (12, -1)]⟩,
  ⟨[(3, 1), (6, -1)], [(1, 1), (2, 1), (6, -1), (7, -1), (11, -1), (12, -1)], [(12, -1)]⟩,
  ⟨[(0, 1), (1, 1), (6, 1), (7, 1)], [(0, 1), (1, 1), (3, 1)], [(13, 1)]⟩,
  ⟨[(6, 1), (8, 1)], [(1, 1)], [(6, 1), (11, 1), (13, -1)]⟩,
  ⟨[(3, 1), (5, 1), (6, -1), (8, -1)], [(10, 1), (11, 1), (12, 1), (14, 1)], [(6, 1)]⟩,
  ⟨[(3, 1)], [(2, 1)], [(7, 1), (8, -1), (12, 1)]⟩,
  ⟨[(1, 1), (7, 1)], [(0, 1), (3, 1), (5, -1), (8, -1), (13, -1)], [(0, -1), (11, -2), (12, 2)]⟩,
  ⟨[(2, 1), (5, 1)], [(2, 1), (3, 1), (8, -1), (12, -1), (13, -1)], [(2, -1)]⟩,
  ⟨[(5, 1)], [(12, 1)], [(2, -1), (6, -1), (7, 1)]⟩,
  ⟨[(1, 1), (2, -1), (7, 1), (8, -1)], [(11, 1), (13, 1)], [(1, -1)]⟩,
  ⟨[(0, 1), (2, 1)], [(13, 1)], [(1, -1), (3, 1), (8, -1)]⟩,
  ⟨[(1, 1)], [(7, 1)], [(1, -1), (2, 1), (11, 1), (12, -1)]⟩,
  ⟨[(4, 1)], [(7, 1)], [(6, -1), (7, 1)]⟩
]

def L11_terms : List (Term 9 15 15 ℤ) :=
  L11_part0

theorem L11_slice0 : checkSlice L11_terms 0 ((mmTarget 3 3 5 1 0 (fun _ => [])) 0) = true :=
  checkSlice_of_pack 256 L11_terms 0 ((mmTarget 3 3 5 1 0 (fun _ => [])) 0) (by decide +kernel) (by decide +kernel)

theorem L11_slice1 : checkSlice L11_terms 1 ((mmTarget 3 3 5 1 0 (fun _ => [])) 1) = true :=
  checkSlice_of_pack 256 L11_terms 1 ((mmTarget 3 3 5 1 0 (fun _ => [])) 1) (by decide +kernel) (by decide +kernel)

theorem L11_slice2 : checkSlice L11_terms 2 ((mmTarget 3 3 5 1 0 (fun _ => [])) 2) = true :=
  checkSlice_of_pack 256 L11_terms 2 ((mmTarget 3 3 5 1 0 (fun _ => [])) 2) (by decide +kernel) (by decide +kernel)

theorem L11_slice3 : checkSlice L11_terms 3 ((mmTarget 3 3 5 1 0 (fun _ => [])) 3) = true :=
  checkSlice_of_pack 256 L11_terms 3 ((mmTarget 3 3 5 1 0 (fun _ => [])) 3) (by decide +kernel) (by decide +kernel)

theorem L11_slice4 : checkSlice L11_terms 4 ((mmTarget 3 3 5 1 0 (fun _ => [])) 4) = true :=
  checkSlice_of_pack 256 L11_terms 4 ((mmTarget 3 3 5 1 0 (fun _ => [])) 4) (by decide +kernel) (by decide +kernel)

theorem L11_slice5 : checkSlice L11_terms 5 ((mmTarget 3 3 5 1 0 (fun _ => [])) 5) = true :=
  checkSlice_of_pack 256 L11_terms 5 ((mmTarget 3 3 5 1 0 (fun _ => [])) 5) (by decide +kernel) (by decide +kernel)

theorem L11_slice6 : checkSlice L11_terms 6 ((mmTarget 3 3 5 1 0 (fun _ => [])) 6) = true :=
  checkSlice_of_pack 256 L11_terms 6 ((mmTarget 3 3 5 1 0 (fun _ => [])) 6) (by decide +kernel) (by decide +kernel)

theorem L11_slice7 : checkSlice L11_terms 7 ((mmTarget 3 3 5 1 0 (fun _ => [])) 7) = true :=
  checkSlice_of_pack 256 L11_terms 7 ((mmTarget 3 3 5 1 0 (fun _ => [])) 7) (by decide +kernel) (by decide +kernel)

theorem L11_slice8 : checkSlice L11_terms 8 ((mmTarget 3 3 5 1 0 (fun _ => [])) 8) = true :=
  checkSlice_of_pack 256 L11_terms 8 ((mmTarget 3 3 5 1 0 (fun _ => [])) 8) (by decide +kernel) (by decide +kernel)

theorem L11_checked : check L11_terms (mmTarget 3 3 5 1 0 (fun _ => [])) = true := by
  rw [check_eq_true_iff]
  intro i
  fin_cases i
  · exact L11_slice0
  · exact L11_slice1
  · exact L11_slice2
  · exact L11_slice3
  · exact L11_slice4
  · exact L11_slice5
  · exact L11_slice6
  · exact L11_slice7
  · exact L11_slice8

theorem L11_length : L11_terms.length = 36 := by
  decide +kernel

theorem L11_rank_le (S : Type) [CommRing S] :
    tensorRank (Tensor.matMul 3 3 5 : Tensor _ _ _ S) ≤ 36 :=
  (rank_le_of_check (m := 3) (n := 3) (p := 5) 1 0 (fun _ => []) L11_terms L11_checked S
    (by simp) (by simp)).trans_eq
    L11_length

theorem bound (S : Type) [CommRing S] (hD57 : IsUnit ((57 : ℤ) : S)) (hD75 : IsUnit ((75 : ℤ) : S)) :
    tensorRank (Tensor.matMul 11 11 11 : Tensor _ _ _ S) ≤ 972 := by
  have h1 : tensorRank (Tensor.matMul 2 5 5 : Tensor _ _ _ S) ≤ 40 :=
    L1_rank_le S
  have h2 : tensorRank (Tensor.matMul 2 5 6 : Tensor _ _ _ S) ≤ 47 :=
    L2_rank_le S hD75
  have h3 : tensorRank (Tensor.matMul 2 5 11 : Tensor _ _ _ S) ≤ 87 :=
    (rank_add_p 2 5 5 6).trans (Nat.add_le_add h1 h2)
  have h4 : tensorRank (Tensor.matMul 2 6 1 : Tensor _ _ _ S) ≤ 12 :=
    L3_rank_le S
  have h5 : tensorRank (Tensor.matMul 2 6 5 : Tensor _ _ _ S) ≤ 47 :=
    L4_rank_le S hD75
  have h6 : tensorRank (Tensor.matMul 2 6 5 : Tensor _ _ _ S) ≤ 47 :=
    L4_rank_le S hD75
  have h7 : tensorRank (Tensor.matMul 2 6 10 : Tensor _ _ _ S) ≤ 94 :=
    (rank_add_p 2 6 5 5).trans (Nat.add_le_add h5 h6)
  have h8 : tensorRank (Tensor.matMul 2 6 11 : Tensor _ _ _ S) ≤ 106 :=
    (rank_add_p 2 6 1 10).trans (Nat.add_le_add h4 h7)
  have h9 : tensorRank (Tensor.matMul 2 11 11 : Tensor _ _ _ S) ≤ 193 :=
    (rank_add_n 2 5 6 11).trans (Nat.add_le_add h3 h8)
  have h10 : tensorRank (Tensor.matMul 4 2 4 : Tensor _ _ _ S) ≤ 26 :=
    L5_rank_le S
  have h11 : tensorRank (Tensor.matMul 4 2 7 : Tensor _ _ _ S) ≤ 45 :=
    L6_rank_le S hD57
  have h12 : tensorRank (Tensor.matMul 4 2 11 : Tensor _ _ _ S) ≤ 71 :=
    (rank_add_p 4 2 4 7).trans (Nat.add_le_add h10 h11)
  have h13 : tensorRank (Tensor.matMul 5 2 5 : Tensor _ _ _ S) ≤ 40 :=
    L7_rank_le S
  have h14 : tensorRank (Tensor.matMul 5 2 6 : Tensor _ _ _ S) ≤ 47 :=
    L8_rank_le S hD75
  have h15 : tensorRank (Tensor.matMul 5 2 11 : Tensor _ _ _ S) ≤ 87 :=
    (rank_add_p 5 2 5 6).trans (Nat.add_le_add h13 h14)
  have h16 : tensorRank (Tensor.matMul 9 2 11 : Tensor _ _ _ S) ≤ 158 :=
    (rank_add_m 4 5 2 11).trans (Nat.add_le_add h12 h15)
  have h17 : tensorRank (Tensor.matMul 9 9 1 : Tensor _ _ _ S) ≤ 81 :=
    L9_rank_le S
  have h18 : tensorRank (Tensor.matMul 3 3 2 : Tensor _ _ _ S) ≤ 15 :=
    L10_rank_le S
  have h19 : tensorRank (Tensor.matMul 3 3 5 : Tensor _ _ _ S) ≤ 36 :=
    L11_rank_le S
  have h20 : tensorRank (Tensor.matMul 9 9 10 : Tensor _ _ _ S) ≤ 540 :=
    (tensorRank_matMul_mul_le 3 3 2 3 3 5).trans
      (Nat.mul_le_mul h18 h19)
  have h21 : tensorRank (Tensor.matMul 9 9 11 : Tensor _ _ _ S) ≤ 621 :=
    (rank_add_p 9 9 1 10).trans (Nat.add_le_add h17 h20)
  have h22 : tensorRank (Tensor.matMul 9 11 11 : Tensor _ _ _ S) ≤ 779 :=
    (rank_add_n 9 2 9 11).trans (Nat.add_le_add h16 h21)
  have h23 : tensorRank (Tensor.matMul 11 11 11 : Tensor _ _ _ S) ≤ 972 :=
    (rank_add_m 2 9 11 11).trans (Nat.add_le_add h9 h22)
  exact h23

theorem main (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 2) :
    OpenTanuki.bilinearRank (Catalogue.matrixMultiplication R 11 11 11) ≤ 972 := by
  rw [matrixMultiplication, Phase1.bilinearRank_tensorBilin]
  have _hcard := hcard
  have h2z : (2 : R) = 0 := by
    have h := hcard ▸ Nat.cast_card_eq_zero R
    exact_mod_cast h
  have hD57 : IsUnit ((57 : ℤ) : R) := by
    rw [show ((57 : ℤ) : R) = 2 * 28 + 1 by norm_num, h2z, zero_mul, zero_add]
    exact isUnit_one
  have hD75 : IsUnit ((75 : ℤ) : R) := by
    rw [show ((75 : ℤ) : R) = 2 * 37 + 1 by norm_num, h2z, zero_mul, zero_add]
    exact isUnit_one
  exact bound R hD57 hD75

end MatrixAlgebras.R003864