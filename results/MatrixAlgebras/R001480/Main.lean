import Catalogue.MatrixAlgebras
import Catalogue.RankHelpers.ExplicitMaps
import OpenTanuki.Catalogue.StructuredMatMul
import OpenTanuki.Catalogue.MatMulCycle
import OpenTanuki.Standard.Strassen
import OpenTanuki.Standard.TwoByTwo

/-! The tensor rank of `⟨2, 4, 6⟩` is at most `39`. -/

namespace MatrixAlgebras.R001480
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


/-! A decomposition of `566865` times `⟨2, 4, 6⟩` into 39 products with integer coefficients. -/

def L1_part0 : List (Term 8 24 12 ℤ) := [
  ⟨[(0, 33345), (1, -33345), (2, 33345)], [(1, 665), (2, -665), (3, -665), (4, -570), (5, -1425), (6, -130), (7, 716), (8, -733), (9, -603), (10, -536), (11, -1386), (12, -45), (15, 45), (17, 90), (18, -175), (19, 96), (20, -113), (21, 62), (22, 79), (23, -51)], [(1, -1), (3, 1), (4, -1), (5, -1)]⟩,
  ⟨[(0, 1), (1, -1), (2, 1), (3, 1), (4, -1), (5, 1), (6, -1), (7, -1)], [(0, 1444), (1, -1140), (2, 1425), (3, -855), (4, -589), (5, 304), (6, 958), (7, -1140), (8, 1020), (9, -675), (10, -292), (11, 142), (12, -306), (14, -225), (15, 180), (16, 126), (17, 9), (18, 90), (19, -135), (21, -90), (22, -9), (23, 9)], [(7, -12597), (10, 12597)]⟩,
  ⟨[(0, 3866), (1, -3857), (2, 3933), (3, 152), (4, -161), (5, 152), (6, -228), (7, -152)], [(0, 1235), (1, -1235), (2, 1235), (4, -1235), (5, 2470), (6, 650), (7, -650), (8, 641), (10, -650), (11, 1300), (12, -585), (13, 585), (14, -585), (16, 585), (17, -1170), (20, -9)], [(0, -17), (2, 17), (3, -17), (6, -17), (8, 17), (10, 17), (11, 17)]⟩,
  ⟨[(4, 62985), (5, -62985), (6, 62985)], [(0, 10412), (1, -6802), (2, 6802), (3, -3610), (4, -6802), (5, 6384), (6, 10313), (7, -6793), (8, 6802), (9, -3511), (10, -6793), (11, 6573), (12, -99), (15, 99), (17, 198), (18, -270), (19, 189), (20, -180), (21, 90), (22, 189), (23, -189)], [(7, -1), (9, 1), (10, -1), (11, -1)]⟩,
  ⟨[(0, 1), (1, -1), (2, 1), (3, 1), (4, -6), (5, 6), (6, -6), (7, -1)], [(0, 380), (1, -190), (2, 190), (3, -190), (4, -190), (6, 512), (7, -310), (8, 307), (9, -205), (10, -310), (11, 210), (12, 135), (13, -120), (14, 120), (15, -15), (16, -120), (17, 210), (18, 42), (19, -30), (20, 27), (21, -15), (22, -30), (23, 30)], [(0, -37791), (1, -37791), (4, -37791), (6, -37791), (7, 37791), (9, -113373), (11, 37791)]⟩,
  ⟨[(0, 755820), (1, -755820), (2, 188955), (3, 755820)], [(0, 133), (2, 133), (4, -133), (5, 133), (6, 130), (8, 130), (10, -130), (11, 130), (12, -3), (14, -3), (16, 3), (17, -3), (18, -3), (20, -3), (22, 3), (23, -3)], [(1, -1), (4, 1), (7, -1), (10, 1)]⟩,
  ⟨[(0, 188955), (1, -188955), (2, 188955), (3, 188955)], [(0, 95), (1, -38), (2, 57), (3, -38), (4, 19), (5, -57), (6, 107), (7, -62), (8, 66), (9, -41), (10, -5), (11, -15), (12, 12), (13, -24), (14, 9), (15, -3), (16, -24), (17, 42), (18, 12), (19, -6), (20, 9), (21, -3), (22, -6), (23, 6)], [(0, 1), (1, -1), (3, 3), (5, -1), (6, 1), (7, -1), (9, 3), (11, -1)]⟩,
  ⟨[(0, 902), (1, -893), (2, 912), (3, 38), (4, -902), (5, 893), (6, -912), (7, -38)], [(0, 380), (1, -190), (2, 190), (3, -190), (4, -190), (6, 533), (7, -334), (8, 331), (9, -202), (10, -334), (11, 261), (12, 165), (13, -150), (14, 150), (15, -15), (16, -150), (17, 270), (18, 18), (19, -9), (20, 6), (21, -12), (22, -9), (23, -9)], [(10, -221), (11, -221)]⟩,
  ⟨[(4, 177905), (5, -167960), (6, 251940), (7, 167960)], [(0, 95), (1, -19), (4, -76), (5, 95), (6, 77), (7, -10), (8, 6), (10, -67), (11, 77), (12, -18), (13, 9), (14, 6), (16, 9), (17, -18), (20, -3)], [(0, -1), (2, 1), (3, -1), (6, -1), (8, 1), (9, -1)]⟩,
  ⟨[(4, 5364775), (5, -5374720), (6, 5353725), (7, 146965)], [(0, 152), (1, -95), (2, 95), (3, -57), (4, -95), (5, 76), (6, 161), (7, -104), (8, 104), (9, -57), (10, -104), (11, 94), (12, 9), (13, -9), (14, 9), (16, -9), (17, 18)], [(7, 1), (9, -1), (10, 1), (11, 1)]⟩,
  ⟨[(0, 188955), (1, -188955), (2, 188955), (3, 188955), (4, -51935), (5, 41990), (6, -62985), (7, -41990)], [(0, 152), (1, -76), (2, 95), (3, -57), (4, -19), (6, 125), (7, -76), (8, 80), (9, -45), (10, -19), (11, 9), (12, -27), (14, -15), (15, 12), (17, 9), (18, 18), (19, -9), (20, 12), (21, -6), (22, -9), (23, 9)], [(1, 1), (3, -2), (4, 1), (5, 1), (6, -1), (7, 1), (9, -3), (11, 1)]⟩,
  ⟨[(0, 859495), (1, -869440), (2, 848445), (3, 146965)], [(1, 19), (2, -19), (3, -19), (4, 76), (5, -133), (6, 57), (7, -32), (8, 32), (9, -25), (10, 25), (11, -43), (12, 57), (13, -51), (14, 51), (15, -6), (16, -51), (17, 90), (18, 12), (19, -6), (20, 6), (21, -6), (22, -6)], [(1, -1), (3, 1), (4, -1), (5, -1)]⟩,
  ⟨[(6, 62985), (7, -62985)], [(0, 76), (1, -57), (2, 57), (3, -19), (4, -57), (5, 76), (6, 40), (7, -30), (8, 30), (9, -10), (10, -30), (11, 40), (12, -36), (13, 27), (14, -27), (15, 9), (16, 27), (17, -36)], [(3, -1), (4, 2), (5, 1), (9, -1), (10, 2), (11, 1)]⟩,
  ⟨[(4, 366860), (5, -356915), (6, 440895), (7, 356915)], [(1, 38), (2, -57), (3, 19), (4, -19), (6, 27), (7, 20), (8, -24), (9, 10), (10, -37), (11, 27), (12, 27), (13, -18), (14, 33), (15, -9), (16, -18), (17, 27), (20, -3)], [(8, -1), (9, -2), (10, 1), (11, 1)]⟩,
  ⟨[(0, 62985), (1, -62985), (2, 62985)], [(0, 1235), (1, -665), (2, 665), (3, -570), (4, -665), (5, 190), (6, 1262), (7, -656), (8, 647), (9, -615), (10, -656), (11, 82), (12, 45), (15, -45), (17, -90), (18, 72), (19, -36), (20, 27), (21, -45), (22, -36), (23, -18)], [(3, 1), (4, 1), (5, 1)]⟩,
  ⟨[(0, 62985), (1, -62985), (3, 62985), (6, 62985), (7, -62985)], [(0, 76), (1, -57), (2, 57), (3, -19), (4, -57), (5, 76), (6, 31), (7, -30), (8, 21), (9, -10), (10, -21), (11, 31), (12, -36), (13, 27), (14, -27), (15, 9), (16, 27), (17, -36), (18, -9), (20, -9), (22, 9), (23, -9)], [(3, 1), (4, -2), (5, -1), (7, 1), (10, -1)]⟩,
  ⟨[(0, 6), (1, -6), (2, 6), (3, 1), (4, -6), (5, 6), (6, -6), (7, -1)], [(0, 380), (1, -190), (2, 190), (3, -190), (4, -190), (6, 542), (7, -340), (8, 337), (9, -205), (10, -340), (11, 270), (12, 165), (13, -150), (14, 150), (15, -15), (16, -150), (17, 270), (18, 27), (19, -15), (20, 12), (21, -15), (22, -15)], [(0, 37791), (1, 37791), (4, 37791)]⟩,
  ⟨[(0, 1), (1, -1), (2, 1), (3, 1), (4, -1), (5, 1), (6, -1), (7, -1)], [(0, 380), (1, -380), (2, 475), (3, -285), (4, -95), (6, 317), (7, -380), (8, 397), (9, -225), (10, -95), (11, 45), (12, -60), (14, -75), (15, 60), (17, 45), (18, 72), (19, -45), (20, 57), (21, -30), (22, -45), (23, 45)], [(6, 37791), (9, 113373), (10, -37791), (11, -37791)]⟩,
  ⟨[(0, 171), (1, -171), (2, 171), (3, 171), (4, 161), (5, -152), (6, 228), (7, 152)], [(0, 57), (2, -19), (4, -57), (5, 57), (6, 57), (8, -4), (10, -57), (11, 57), (14, 15), (20, -3)], [(0, 1105), (2, -1105), (3, 1105), (6, 1105), (9, 3315), (10, -1105), (11, -1105)]⟩,
  ⟨[(0, 62985), (1, -62985), (3, 62985)], [(0, 1197), (1, 57), (2, 1216), (3, 19), (4, -1216), (5, 1197), (6, 1197), (7, 30), (8, 1207), (9, 10), (10, -1207), (11, 1197), (13, -27), (14, -9), (15, -9), (16, 9), (18, -27), (20, -27), (22, 27), (23, -27)], [(1, 1), (4, -1), (7, 1), (10, -1)]⟩,
  ⟨[(0, 996710), (1, -986765), (2, 1007760), (3, 41990)], [(1, 38), (2, -38), (3, -38), (4, 38), (5, -152), (6, 42), (7, -1), (8, 1), (9, -41), (10, -1), (11, -80), (12, 42), (13, -39), (14, 39), (15, -3), (16, -39), (17, 72), (18, 6), (19, -3), (20, 3), (21, -3), (22, -3)], [(4, -1), (5, -1), (10, -1), (11, -1)]⟩,
  ⟨[(0, 5), (1, -5), (2, 6), (3, 5), (4, -5), (5, 5), (6, -6), (7, -5)], [(1, 38), (2, -57), (3, 19), (4, -19), (6, 27), (7, 20), (8, -30), (9, 10), (10, -37), (11, 27), (12, 27), (13, -18), (14, 27), (15, -9), (16, -18), (17, 27)], [(7, -62985), (8, -62985)]⟩,
  ⟨[(0, 4271930), (1, -4261985), (2, 4345965), (3, 167960)], [(0, 19), (1, -19), (2, 19), (4, -19), (5, 38), (6, 10), (7, -10), (8, 10), (10, -10), (11, 20), (12, -9), (13, 9), (14, -9), (16, 9), (17, -18)], [(0, 1), (2, -1), (4, -1), (5, -1), (6, 1), (8, -1), (10, -1), (11, -1)]⟩,
  ⟨[(0, 3866), (1, -3857), (2, 3933), (3, 152), (4, -3866), (5, 3857), (6, -3933), (7, -152)], [(8, 153), (20, 153)], [(6, -1), (8, 1), (10, 1), (11, 1)]⟩,
  ⟨[(4, 51935), (5, -41990), (6, 62985), (7, 41990)], [(0, 304), (1, -152), (2, 171), (3, -133), (4, -95), (5, 76), (6, 259), (7, -143), (8, 147), (9, -112), (10, -86), (11, 76), (12, -45), (13, 9), (14, -24), (15, 21), (16, 9), (18, 18), (19, -9), (20, 12), (21, -6), (22, -9), (23, 9)], [(1, 1), (3, -2), (4, 1), (5, 1), (7, 1), (9, -2), (10, 1), (11, 1)]⟩,
  ⟨[(0, 902), (1, -893), (2, 912), (3, 38), (4, -47), (5, 38), (6, -57), (7, -38)], [(1, 190), (2, -190), (3, -190), (4, 190), (5, -760), (6, 198), (7, 1), (8, -4), (9, -202), (10, 1), (11, -409), (12, 210), (13, -195), (14, 195), (15, -15), (16, -195), (17, 360), (18, 18), (19, -9), (20, 6), (21, -12), (22, -9), (23, -9)], [(1, 221), (3, -442), (4, 221), (5, 221), (10, 221), (11, 221)]⟩,
  ⟨[(4, 188955), (5, -188955), (6, 188955)], [(0, 380), (1, -190), (2, 190), (3, -190), (4, -190), (6, 506), (7, -307), (8, 301), (9, -202), (10, -307), (11, 207), (12, 135), (13, -120), (14, 120), (15, -15), (16, -120), (17, 210), (18, 36), (19, -27), (20, 21), (21, -12), (22, -27), (23, 27)], [(9, -1), (10, -1), (11, -1)]⟩,
  ⟨[(0, 14), (1, -14), (2, 19), (3, 14), (4, -14), (5, 14), (6, -19), (7, -14)], [(0, 76), (4, -76), (5, 76), (6, 58), (8, -9), (10, -58), (11, 58), (12, -9), (16, 9), (17, -9), (18, -9), (20, -9), (22, 9), (23, -9)], [(7, 12597), (10, -12597)]⟩,
  ⟨[(0, 161), (1, -152), (2, 228), (3, 152), (4, -161), (5, 152), (6, -228), (7, -152)], [(0, 1235), (4, -1235), (5, 1235), (6, 1235), (8, -3), (10, -1235), (11, 1235), (20, -3)], [(0, 51), (2, -51), (3, 51)]⟩,
  ⟨[(4, 124), (5, -133), (6, 114), (7, 133)], [(0, 76), (1, -76), (2, 95), (3, -57), (4, -19), (6, 58), (7, -76), (8, 80), (9, -45), (10, -19), (11, 9), (12, -18), (14, -15), (15, 12), (17, 9), (18, 18), (19, -9), (20, 12), (21, -6), (22, -9), (23, 9)], [(6, 1105), (9, 1105), (10, 1105)]⟩,
  ⟨[(0, 314925), (1, -314925), (2, 377910), (3, 314925)], [(0, 76), (2, 76), (4, -57), (5, 57), (6, 67), (8, 67), (10, -57), (11, 57), (12, -9), (14, -9)], [(2, -1), (4, -1), (8, -1), (10, -1)]⟩,
  ⟨[(0, 47), (1, -38), (2, 57), (3, 38), (4, -47), (5, 38), (6, -57), (7, -38)], [(0, 760), (1, -380), (2, 665), (3, -95), (4, -665), (5, 1140), (6, 607), (7, -236), (8, 524), (9, -83), (10, -521), (11, 879), (12, -165), (13, 150), (14, -150), (15, 15), (16, 150), (17, -270), (18, -18), (19, 9), (20, -6), (21, 12), (22, 9), (23, 9)], [(1, 221), (3, -442), (4, 221), (5, 221)]⟩,
  ⟨[(4, 1133730), (5, -1133730), (6, 1133730), (7, 188955)], [(0, 76), (1, -38), (2, 38), (3, -38), (4, -38), (6, 103), (7, -62), (8, 62), (9, -41), (10, -62), (11, 42), (12, 27), (13, -24), (14, 24), (15, -3), (16, -24), (17, 42), (18, 9), (19, -6), (20, 6), (21, -3), (22, -6), (23, 6)], [(0, -1), (1, -1), (4, -1), (6, -1), (7, -1), (10, -1)]⟩,
  ⟨[(0, 285), (1, -285), (2, 342), (3, 285), (4, -161), (5, 152), (6, -228), (7, -152)], [(0, 76), (4, -57), (5, 57), (6, 67), (10, -57), (11, 57), (12, -9)], [(0, -1105), (2, 1105), (3, -1105), (8, 1105), (10, 1105)]⟩,
  ⟨[(0, 285), (1, -285), (2, 342), (3, 285), (4, 47), (5, -38), (6, 57), (7, 38)], [(1, 38), (2, 19), (3, 19), (4, -19), (6, 27), (7, 20), (8, 37), (9, 10), (10, -37), (11, 27), (12, 27), (13, -18), (14, 18), (15, -9), (16, -18), (17, 27)], [(1, 1105), (3, -2210), (4, 1105), (5, 1105), (7, 1105), (8, 1105)]⟩,
  ⟨[(2, 1), (3, -1), (6, -1), (7, 1)], [(6, 1), (8, 1), (10, -1), (11, 1), (18, 1), (20, 1), (22, -1), (23, 1)], [(3, -566865), (4, 1133730), (5, 566865)]⟩,
  ⟨[(0, 137020), (1, -146965), (2, 125970), (3, 146965)], [(0, 76), (1, -38), (2, 38), (3, -38), (4, 19), (5, -57), (6, 109), (7, -68), (8, 68), (9, -41), (10, -11), (11, -3), (12, 33), (13, -30), (14, 30), (15, -3), (16, -30), (17, 54), (18, 6), (19, -3), (20, 3), (21, -3), (22, -3)], [(0, -1), (1, 1), (3, -2), (5, 1)]⟩,
  ⟨[(0, 20911020), (1, -20344155), (2, 25131015), (3, 20344155)], [(0, 1), (2, 1), (4, -1), (5, 1), (6, 1), (8, 1), (10, -1), (11, 1)], [(2, 1), (3, 2), (4, -1), (5, -1)]⟩,
  ⟨[(0, 902), (1, -893), (2, 912), (3, 38), (4, -1026), (5, 1026), (6, -1026), (7, -171)], [(0, 76), (1, -38), (2, 38), (3, -38), (4, -38), (6, 109), (7, -68), (8, 68), (9, -41), (10, -68), (11, 54), (12, 33), (13, -30), (14, 30), (15, -3), (16, -30), (17, 54), (18, 6), (19, -3), (20, 3), (21, -3), (22, -3)], [(0, -1105), (1, -1105), (4, -1105), (10, 1105), (11, 1105)]⟩
]

def L1_terms : List (Term 8 24 12 ℤ) :=
  L1_part0

theorem L1_slice0 : checkSlice L1_terms 0 ((mmTarget 2 4 6 566865 0 (fun _ => [])) 0) = true :=
  checkSlice_of_pack 274877906944 L1_terms 0 ((mmTarget 2 4 6 566865 0 (fun _ => [])) 0) (by decide +kernel) (by decide +kernel)

theorem L1_slice1 : checkSlice L1_terms 1 ((mmTarget 2 4 6 566865 0 (fun _ => [])) 1) = true :=
  checkSlice_of_pack 274877906944 L1_terms 1 ((mmTarget 2 4 6 566865 0 (fun _ => [])) 1) (by decide +kernel) (by decide +kernel)

theorem L1_slice2 : checkSlice L1_terms 2 ((mmTarget 2 4 6 566865 0 (fun _ => [])) 2) = true :=
  checkSlice_of_pack 274877906944 L1_terms 2 ((mmTarget 2 4 6 566865 0 (fun _ => [])) 2) (by decide +kernel) (by decide +kernel)

theorem L1_slice3 : checkSlice L1_terms 3 ((mmTarget 2 4 6 566865 0 (fun _ => [])) 3) = true :=
  checkSlice_of_pack 274877906944 L1_terms 3 ((mmTarget 2 4 6 566865 0 (fun _ => [])) 3) (by decide +kernel) (by decide +kernel)

theorem L1_slice4 : checkSlice L1_terms 4 ((mmTarget 2 4 6 566865 0 (fun _ => [])) 4) = true :=
  checkSlice_of_pack 274877906944 L1_terms 4 ((mmTarget 2 4 6 566865 0 (fun _ => [])) 4) (by decide +kernel) (by decide +kernel)

theorem L1_slice5 : checkSlice L1_terms 5 ((mmTarget 2 4 6 566865 0 (fun _ => [])) 5) = true :=
  checkSlice_of_pack 274877906944 L1_terms 5 ((mmTarget 2 4 6 566865 0 (fun _ => [])) 5) (by decide +kernel) (by decide +kernel)

theorem L1_slice6 : checkSlice L1_terms 6 ((mmTarget 2 4 6 566865 0 (fun _ => [])) 6) = true :=
  checkSlice_of_pack 274877906944 L1_terms 6 ((mmTarget 2 4 6 566865 0 (fun _ => [])) 6) (by decide +kernel) (by decide +kernel)

theorem L1_slice7 : checkSlice L1_terms 7 ((mmTarget 2 4 6 566865 0 (fun _ => [])) 7) = true :=
  checkSlice_of_pack 274877906944 L1_terms 7 ((mmTarget 2 4 6 566865 0 (fun _ => [])) 7) (by decide +kernel) (by decide +kernel)

theorem L1_checked : check L1_terms (mmTarget 2 4 6 566865 0 (fun _ => [])) = true := by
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

theorem L1_length : L1_terms.length = 39 := by
  decide +kernel

theorem L1_rank_le (S : Type) [CommRing S] (hD : IsUnit ((566865 : ℤ) : S)) :
    tensorRank (Tensor.matMul 2 4 6 : Tensor _ _ _ S) ≤ 39 :=
  (rank_le_of_check (m := 2) (n := 4) (p := 6) 566865 0 (fun _ => []) L1_terms L1_checked S
    (by simp) hD).trans_eq
    L1_length

theorem bound (S : Type) [CommRing S] (hD566865 : IsUnit ((566865 : ℤ) : S)) :
    tensorRank (Tensor.matMul 2 4 6 : Tensor _ _ _ S) ≤ 39 := by
  have h1 : tensorRank (Tensor.matMul 2 4 6 : Tensor _ _ _ S) ≤ 39 :=
    L1_rank_le S hD566865
  exact h1

theorem main (R : Type) [Field R] [CharZero R] :
    OpenTanuki.bilinearRank (Catalogue.matrixMultiplication R 2 4 6) ≤ 39 := by
  rw [matrixMultiplication, Phase1.bilinearRank_tensorBilin]
  have hD566865 : IsUnit ((566865 : ℤ) : R) := isUnit_iff_ne_zero.mpr (by norm_num)
  exact bound R hD566865

end MatrixAlgebras.R001480