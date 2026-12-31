import Catalogue.MatrixAlgebras
import Catalogue.RankHelpers.ExplicitMaps
import OpenTanuki.Catalogue.StructuredMatMul
import OpenTanuki.Catalogue.MatMulCycle
import OpenTanuki.Standard.Strassen
import OpenTanuki.Standard.TwoByTwo

/-! The tensor rank of `⟨3, 24, 24⟩` is at most `1280`. -/

namespace MatrixAlgebras.R002031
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

/-! A decomposition of `64` times `⟨3, 3, 6⟩` into 40 products with integer coefficients. -/

def L1_part0 : List (Term 9 18 18 ℤ) := [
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

def L1_terms : List (Term 9 18 18 ℤ) :=
  L1_part0

theorem L1_slice0 : checkSlice L1_terms 0 ((mmTarget 3 3 6 64 0 (fun _ => [])) 0) = true :=
  checkSlice_of_pack 131072 L1_terms 0 ((mmTarget 3 3 6 64 0 (fun _ => [])) 0) (by decide +kernel) (by decide +kernel)

theorem L1_slice1 : checkSlice L1_terms 1 ((mmTarget 3 3 6 64 0 (fun _ => [])) 1) = true :=
  checkSlice_of_pack 131072 L1_terms 1 ((mmTarget 3 3 6 64 0 (fun _ => [])) 1) (by decide +kernel) (by decide +kernel)

theorem L1_slice2 : checkSlice L1_terms 2 ((mmTarget 3 3 6 64 0 (fun _ => [])) 2) = true :=
  checkSlice_of_pack 131072 L1_terms 2 ((mmTarget 3 3 6 64 0 (fun _ => [])) 2) (by decide +kernel) (by decide +kernel)

theorem L1_slice3 : checkSlice L1_terms 3 ((mmTarget 3 3 6 64 0 (fun _ => [])) 3) = true :=
  checkSlice_of_pack 131072 L1_terms 3 ((mmTarget 3 3 6 64 0 (fun _ => [])) 3) (by decide +kernel) (by decide +kernel)

theorem L1_slice4 : checkSlice L1_terms 4 ((mmTarget 3 3 6 64 0 (fun _ => [])) 4) = true :=
  checkSlice_of_pack 131072 L1_terms 4 ((mmTarget 3 3 6 64 0 (fun _ => [])) 4) (by decide +kernel) (by decide +kernel)

theorem L1_slice5 : checkSlice L1_terms 5 ((mmTarget 3 3 6 64 0 (fun _ => [])) 5) = true :=
  checkSlice_of_pack 131072 L1_terms 5 ((mmTarget 3 3 6 64 0 (fun _ => [])) 5) (by decide +kernel) (by decide +kernel)

theorem L1_slice6 : checkSlice L1_terms 6 ((mmTarget 3 3 6 64 0 (fun _ => [])) 6) = true :=
  checkSlice_of_pack 131072 L1_terms 6 ((mmTarget 3 3 6 64 0 (fun _ => [])) 6) (by decide +kernel) (by decide +kernel)

theorem L1_slice7 : checkSlice L1_terms 7 ((mmTarget 3 3 6 64 0 (fun _ => [])) 7) = true :=
  checkSlice_of_pack 131072 L1_terms 7 ((mmTarget 3 3 6 64 0 (fun _ => [])) 7) (by decide +kernel) (by decide +kernel)

theorem L1_slice8 : checkSlice L1_terms 8 ((mmTarget 3 3 6 64 0 (fun _ => [])) 8) = true :=
  checkSlice_of_pack 131072 L1_terms 8 ((mmTarget 3 3 6 64 0 (fun _ => [])) 8) (by decide +kernel) (by decide +kernel)

theorem L1_checked : check L1_terms (mmTarget 3 3 6 64 0 (fun _ => [])) = true := by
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

theorem L1_length : L1_terms.length = 40 := by
  decide +kernel

theorem L1_rank_le (S : Type) [CommRing S] (hD : IsUnit ((64 : ℤ) : S)) :
    tensorRank (Tensor.matMul 3 3 6 : Tensor _ _ _ S) ≤ 40 :=
  (rank_le_of_check (m := 3) (n := 3) (p := 6) 64 0 (fun _ => []) L1_terms L1_checked S
    (by simp) hD).trans_eq
    L1_length

theorem bound (S : Type) [CommRing S] (hD64 : IsUnit ((64 : ℤ) : S)) :
    tensorRank (Tensor.matMul 3 24 24 : Tensor _ _ _ S) ≤ 1280 := by
  have h1 : tensorRank (Tensor.matMul 3 3 6 : Tensor _ _ _ S) ≤ 40 :=
    L1_rank_le S hD64
  have h2 : tensorRank (Tensor.matMul 3 3 6 : Tensor _ _ _ S) ≤ 40 :=
    L1_rank_le S hD64
  have h3 : tensorRank (Tensor.matMul 3 3 6 : Tensor _ _ _ S) ≤ 40 :=
    L1_rank_le S hD64
  have h4 : tensorRank (Tensor.matMul 3 3 6 : Tensor _ _ _ S) ≤ 40 :=
    L1_rank_le S hD64
  have h5 : tensorRank (Tensor.matMul 3 3 12 : Tensor _ _ _ S) ≤ 80 :=
    (rank_add_p 3 3 6 6).trans (Nat.add_le_add h3 h4)
  have h6 : tensorRank (Tensor.matMul 3 3 18 : Tensor _ _ _ S) ≤ 120 :=
    (rank_add_p 3 3 6 12).trans (Nat.add_le_add h2 h5)
  have h7 : tensorRank (Tensor.matMul 3 3 24 : Tensor _ _ _ S) ≤ 160 :=
    (rank_add_p 3 3 6 18).trans (Nat.add_le_add h1 h6)
  have h8 : tensorRank (Tensor.matMul 3 3 6 : Tensor _ _ _ S) ≤ 40 :=
    L1_rank_le S hD64
  have h9 : tensorRank (Tensor.matMul 3 3 6 : Tensor _ _ _ S) ≤ 40 :=
    L1_rank_le S hD64
  have h10 : tensorRank (Tensor.matMul 3 3 6 : Tensor _ _ _ S) ≤ 40 :=
    L1_rank_le S hD64
  have h11 : tensorRank (Tensor.matMul 3 3 6 : Tensor _ _ _ S) ≤ 40 :=
    L1_rank_le S hD64
  have h12 : tensorRank (Tensor.matMul 3 3 12 : Tensor _ _ _ S) ≤ 80 :=
    (rank_add_p 3 3 6 6).trans (Nat.add_le_add h10 h11)
  have h13 : tensorRank (Tensor.matMul 3 3 18 : Tensor _ _ _ S) ≤ 120 :=
    (rank_add_p 3 3 6 12).trans (Nat.add_le_add h9 h12)
  have h14 : tensorRank (Tensor.matMul 3 3 24 : Tensor _ _ _ S) ≤ 160 :=
    (rank_add_p 3 3 6 18).trans (Nat.add_le_add h8 h13)
  have h15 : tensorRank (Tensor.matMul 3 3 6 : Tensor _ _ _ S) ≤ 40 :=
    L1_rank_le S hD64
  have h16 : tensorRank (Tensor.matMul 3 3 6 : Tensor _ _ _ S) ≤ 40 :=
    L1_rank_le S hD64
  have h17 : tensorRank (Tensor.matMul 3 3 6 : Tensor _ _ _ S) ≤ 40 :=
    L1_rank_le S hD64
  have h18 : tensorRank (Tensor.matMul 3 3 6 : Tensor _ _ _ S) ≤ 40 :=
    L1_rank_le S hD64
  have h19 : tensorRank (Tensor.matMul 3 3 12 : Tensor _ _ _ S) ≤ 80 :=
    (rank_add_p 3 3 6 6).trans (Nat.add_le_add h17 h18)
  have h20 : tensorRank (Tensor.matMul 3 3 18 : Tensor _ _ _ S) ≤ 120 :=
    (rank_add_p 3 3 6 12).trans (Nat.add_le_add h16 h19)
  have h21 : tensorRank (Tensor.matMul 3 3 24 : Tensor _ _ _ S) ≤ 160 :=
    (rank_add_p 3 3 6 18).trans (Nat.add_le_add h15 h20)
  have h22 : tensorRank (Tensor.matMul 3 3 6 : Tensor _ _ _ S) ≤ 40 :=
    L1_rank_le S hD64
  have h23 : tensorRank (Tensor.matMul 3 3 6 : Tensor _ _ _ S) ≤ 40 :=
    L1_rank_le S hD64
  have h24 : tensorRank (Tensor.matMul 3 3 6 : Tensor _ _ _ S) ≤ 40 :=
    L1_rank_le S hD64
  have h25 : tensorRank (Tensor.matMul 3 3 6 : Tensor _ _ _ S) ≤ 40 :=
    L1_rank_le S hD64
  have h26 : tensorRank (Tensor.matMul 3 3 12 : Tensor _ _ _ S) ≤ 80 :=
    (rank_add_p 3 3 6 6).trans (Nat.add_le_add h24 h25)
  have h27 : tensorRank (Tensor.matMul 3 3 18 : Tensor _ _ _ S) ≤ 120 :=
    (rank_add_p 3 3 6 12).trans (Nat.add_le_add h23 h26)
  have h28 : tensorRank (Tensor.matMul 3 3 24 : Tensor _ _ _ S) ≤ 160 :=
    (rank_add_p 3 3 6 18).trans (Nat.add_le_add h22 h27)
  have h29 : tensorRank (Tensor.matMul 3 3 6 : Tensor _ _ _ S) ≤ 40 :=
    L1_rank_le S hD64
  have h30 : tensorRank (Tensor.matMul 3 3 6 : Tensor _ _ _ S) ≤ 40 :=
    L1_rank_le S hD64
  have h31 : tensorRank (Tensor.matMul 3 3 6 : Tensor _ _ _ S) ≤ 40 :=
    L1_rank_le S hD64
  have h32 : tensorRank (Tensor.matMul 3 3 6 : Tensor _ _ _ S) ≤ 40 :=
    L1_rank_le S hD64
  have h33 : tensorRank (Tensor.matMul 3 3 12 : Tensor _ _ _ S) ≤ 80 :=
    (rank_add_p 3 3 6 6).trans (Nat.add_le_add h31 h32)
  have h34 : tensorRank (Tensor.matMul 3 3 18 : Tensor _ _ _ S) ≤ 120 :=
    (rank_add_p 3 3 6 12).trans (Nat.add_le_add h30 h33)
  have h35 : tensorRank (Tensor.matMul 3 3 24 : Tensor _ _ _ S) ≤ 160 :=
    (rank_add_p 3 3 6 18).trans (Nat.add_le_add h29 h34)
  have h36 : tensorRank (Tensor.matMul 3 3 6 : Tensor _ _ _ S) ≤ 40 :=
    L1_rank_le S hD64
  have h37 : tensorRank (Tensor.matMul 3 3 6 : Tensor _ _ _ S) ≤ 40 :=
    L1_rank_le S hD64
  have h38 : tensorRank (Tensor.matMul 3 3 6 : Tensor _ _ _ S) ≤ 40 :=
    L1_rank_le S hD64
  have h39 : tensorRank (Tensor.matMul 3 3 6 : Tensor _ _ _ S) ≤ 40 :=
    L1_rank_le S hD64
  have h40 : tensorRank (Tensor.matMul 3 3 12 : Tensor _ _ _ S) ≤ 80 :=
    (rank_add_p 3 3 6 6).trans (Nat.add_le_add h38 h39)
  have h41 : tensorRank (Tensor.matMul 3 3 18 : Tensor _ _ _ S) ≤ 120 :=
    (rank_add_p 3 3 6 12).trans (Nat.add_le_add h37 h40)
  have h42 : tensorRank (Tensor.matMul 3 3 24 : Tensor _ _ _ S) ≤ 160 :=
    (rank_add_p 3 3 6 18).trans (Nat.add_le_add h36 h41)
  have h43 : tensorRank (Tensor.matMul 3 3 6 : Tensor _ _ _ S) ≤ 40 :=
    L1_rank_le S hD64
  have h44 : tensorRank (Tensor.matMul 3 3 6 : Tensor _ _ _ S) ≤ 40 :=
    L1_rank_le S hD64
  have h45 : tensorRank (Tensor.matMul 3 3 6 : Tensor _ _ _ S) ≤ 40 :=
    L1_rank_le S hD64
  have h46 : tensorRank (Tensor.matMul 3 3 6 : Tensor _ _ _ S) ≤ 40 :=
    L1_rank_le S hD64
  have h47 : tensorRank (Tensor.matMul 3 3 12 : Tensor _ _ _ S) ≤ 80 :=
    (rank_add_p 3 3 6 6).trans (Nat.add_le_add h45 h46)
  have h48 : tensorRank (Tensor.matMul 3 3 18 : Tensor _ _ _ S) ≤ 120 :=
    (rank_add_p 3 3 6 12).trans (Nat.add_le_add h44 h47)
  have h49 : tensorRank (Tensor.matMul 3 3 24 : Tensor _ _ _ S) ≤ 160 :=
    (rank_add_p 3 3 6 18).trans (Nat.add_le_add h43 h48)
  have h50 : tensorRank (Tensor.matMul 3 3 6 : Tensor _ _ _ S) ≤ 40 :=
    L1_rank_le S hD64
  have h51 : tensorRank (Tensor.matMul 3 3 6 : Tensor _ _ _ S) ≤ 40 :=
    L1_rank_le S hD64
  have h52 : tensorRank (Tensor.matMul 3 3 6 : Tensor _ _ _ S) ≤ 40 :=
    L1_rank_le S hD64
  have h53 : tensorRank (Tensor.matMul 3 3 6 : Tensor _ _ _ S) ≤ 40 :=
    L1_rank_le S hD64
  have h54 : tensorRank (Tensor.matMul 3 3 12 : Tensor _ _ _ S) ≤ 80 :=
    (rank_add_p 3 3 6 6).trans (Nat.add_le_add h52 h53)
  have h55 : tensorRank (Tensor.matMul 3 3 18 : Tensor _ _ _ S) ≤ 120 :=
    (rank_add_p 3 3 6 12).trans (Nat.add_le_add h51 h54)
  have h56 : tensorRank (Tensor.matMul 3 3 24 : Tensor _ _ _ S) ≤ 160 :=
    (rank_add_p 3 3 6 18).trans (Nat.add_le_add h50 h55)
  have h57 : tensorRank (Tensor.matMul 3 6 24 : Tensor _ _ _ S) ≤ 320 :=
    (rank_add_n 3 3 3 24).trans (Nat.add_le_add h49 h56)
  have h58 : tensorRank (Tensor.matMul 3 9 24 : Tensor _ _ _ S) ≤ 480 :=
    (rank_add_n 3 3 6 24).trans (Nat.add_le_add h42 h57)
  have h59 : tensorRank (Tensor.matMul 3 12 24 : Tensor _ _ _ S) ≤ 640 :=
    (rank_add_n 3 3 9 24).trans (Nat.add_le_add h35 h58)
  have h60 : tensorRank (Tensor.matMul 3 15 24 : Tensor _ _ _ S) ≤ 800 :=
    (rank_add_n 3 3 12 24).trans (Nat.add_le_add h28 h59)
  have h61 : tensorRank (Tensor.matMul 3 18 24 : Tensor _ _ _ S) ≤ 960 :=
    (rank_add_n 3 3 15 24).trans (Nat.add_le_add h21 h60)
  have h62 : tensorRank (Tensor.matMul 3 21 24 : Tensor _ _ _ S) ≤ 1120 :=
    (rank_add_n 3 3 18 24).trans (Nat.add_le_add h14 h61)
  have h63 : tensorRank (Tensor.matMul 3 24 24 : Tensor _ _ _ S) ≤ 1280 :=
    (rank_add_n 3 3 21 24).trans (Nat.add_le_add h7 h62)
  exact h63

theorem main (R : Type) [Field R] [CharZero R] :
    OpenTanuki.bilinearRank (Catalogue.matrixMultiplication R 3 24 24) ≤ 1280 := by
  rw [matrixMultiplication, Phase1.bilinearRank_tensorBilin]
  have hD64 : IsUnit ((64 : ℤ) : R) := isUnit_iff_ne_zero.mpr (by norm_num)
  exact bound R hD64

end MatrixAlgebras.R002031