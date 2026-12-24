import Catalogue.ProjectiveSpecialLinearGroups
import Catalogue.Properties.Support.SimpleGroups
import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2

/-! The properties of the projective special linear groups `A_n(q) = PSL_{n+1}(q)` that the record
O000502 asserts and that the module `Catalogue.Properties.ProjectiveSpecialLinearGroupAlgebras` does
not prove (that module proves that `A_n(q)` is not abelian and not cyclic).

* For `n ≥ 2` and every field `K`, `SL_{n+1}(K)` is perfect (`specialLinearGroup_isPerfect`): every
  transvection `t_{ij}(a)` is the commutator `[t_{ik}(a), t_{kj}(1)]` for a third index `k`, and
  every diagonal matrix of determinant `1` with two entries different from `1` is a product of
  transvections, as in `SL_2`. Hence `PSL_{n+1}(K)` is perfect (`isPerfectGroup`).
* For `n = 1` and a field with at least `4` elements, `PSL_2(K)` is perfect by Mathlib's
  `SL2Simple.PSL_commutator_eq_top` (`isPerfectGroup_of_four_le_card`).
* In these cases `PSL_{n+1}(K)` is nontrivial and perfect, hence not solvable (`not_isSolvableGroup`,
  `not_isSolvableGroup_of_four_le_card`).
* For every field `K`, the center of `PSL_2(K)` is trivial (`center_eq_bot`), since a matrix that
  commutes with both elementary transvections up to a scalar is scalar. A nontrivial nilpotent group
  has a nontrivial center, so `PSL_{n+1}(K)` is not nilpotent for every `n ≥ 1`
  (`not_isNilpotentGroup`). -/

namespace Catalogue.ProjectiveSpecialLinearGroups

open Matrix Matrix.SpecialLinearGroup Catalogue.Properties
open scoped commutatorElement MatrixGroups

section Embed

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Type*} [Field F]

/-- The matrix that acts as the `2 × 2` matrix `M` on the coordinates `i` and `j` and as the
identity on the other coordinates. -/
def embed2 (i j : ι) (M : Matrix (Fin 2) (Fin 2) F) : Matrix ι ι F :=
  Matrix.of fun a b =>
    if a = i then (if b = i then M 0 0 else if b = j then M 0 1 else 0)
    else if a = j then (if b = i then M 1 0 else if b = j then M 1 1 else 0)
    else if a = b then 1 else 0

/-- The embedding of `2 × 2` matrices on the coordinates `i ≠ j` is multiplicative. -/
theorem embed2_mul {i j : ι} (hij : i ≠ j) (M N : Matrix (Fin 2) (Fin 2) F) :
    embed2 i j (M * N) = embed2 i j M * embed2 i j N := by
  have hji := hij.symm
  ext a b
  rw [Matrix.mul_apply]
  by_cases hai : a = i
  · rw [Fintype.sum_eq_add i j hij (fun k hk => by simp [embed2, hai, hk.1, hk.2])]
    by_cases hbi : b = i
    · simp [embed2, Matrix.mul_apply, Fin.sum_univ_two, hai, hbi, hji]
    · by_cases hbj : b = j
      · simp [embed2, Matrix.mul_apply, Fin.sum_univ_two, hai, hbj, hji]
      · simp [embed2, hai, hbi, hbj]
  · by_cases haj : a = j
    · rw [Fintype.sum_eq_add i j hij (fun k hk => by simp [embed2, haj, hk.1, hk.2, hji])]
      by_cases hbi : b = i
      · simp [embed2, Matrix.mul_apply, Fin.sum_univ_two, haj, hbi, hji]
      · by_cases hbj : b = j
        · simp [embed2, Matrix.mul_apply, Fin.sum_univ_two, haj, hbj, hji]
        · simp [embed2, haj, hbi, hbj, hji]
    · rw [Finset.sum_eq_single a (fun k _ hk => by simp [embed2, hai, haj, Ne.symm hk])
        (by simp)]
      simp [embed2, hai, haj]

omit [Fintype ι] in
/-- The transvection `1 + e_{01}(c)` embeds as `1 + e_{ij}(c)`. -/
theorem embed2_one_add_single {i j : ι} (hij : i ≠ j) (c : F) :
    embed2 i j (1 + Matrix.single 0 1 c) = 1 + Matrix.single i j c := by
  ext a b
  by_cases hai : a = i <;> by_cases haj : a = j <;> by_cases hbi : b = i <;>
    by_cases hbj : b = j <;>
    simp_all [embed2, Matrix.one_apply, Matrix.single_apply, eq_comm]

omit [Fintype ι] in
/-- The transvection `1 + e_{10}(c)` embeds as `1 + e_{ji}(c)`. -/
theorem embed2_one_add_single' {i j : ι} (hij : i ≠ j) (c : F) :
    embed2 i j (1 + Matrix.single 1 0 c) = 1 + Matrix.single j i c := by
  ext a b
  by_cases hai : a = i <;> by_cases haj : a = j <;> by_cases hbi : b = i <;>
    by_cases hbj : b = j <;>
    simp_all [embed2, Matrix.one_apply, Matrix.single_apply, eq_comm]

/-- The diagonal matrix with `c` at `i` and `c⁻¹` at `j` is the embedding of `diag(c, c⁻¹)`. -/
theorem diag2n_eq_embed2 {i j : ι} (hij : i ≠ j) (c : F) (hc : c ≠ 0) :
    (diag2n hij c hc : Matrix ι ι F) =
      embed2 i j (Matrix.diagonal fun k : Fin 2 => if k = 0 then c else c⁻¹) := by
  rw [diag2n_coe]
  ext a b
  by_cases hai : a = i <;> by_cases haj : a = j <;> by_cases hbi : b = i <;>
    by_cases hbj : b = j <;> simp_all [embed2, Matrix.diagonal_apply, eq_comm]

/-- For `i ≠ j`, the diagonal matrix with entries `c` at `i`, `c⁻¹` at `j`, and `1` elsewhere is a
product of six transvections, as in `SL_2`. -/
theorem diag2n_decompose {i j : ι} (hij : i ≠ j) (c : F) (hc : c ≠ 0) :
    diag2n hij c hc = transvection hij c * transvection hij.symm (-c⁻¹) * transvection hij c *
      transvection hij (-1) * transvection hij.symm 1 * transvection hij (-1) := by
  apply Subtype.ext
  have h := congrArg Subtype.val (diag2_decompose c hc)
  simp only [coe_mul, transvection_coe, diag2n_coe] at h
  simp only [coe_mul, transvection_coe]
  rw [diag2n_eq_embed2 hij c hc]
  have h2 : (Matrix.diagonal fun k : Fin 2 => if k = 0 then c else c⁻¹) =
      Matrix.diagonal fun k : Fin 2 => if k = 0 then c else if k = 1 then c⁻¹ else 1 := by
    congr 1; funext k; fin_cases k <;> simp
  rw [h2, h]
  simp only [embed2_mul hij, embed2_one_add_single hij, embed2_one_add_single' hij]

/-- For three distinct indices `i, j, k`, the transvection `t_{ij}(a)` is the commutator
`[t_{ik}(a), t_{kj}(1)]`. -/
theorem transvection_eq_commutator {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hkj : k ≠ j) (a : F) :
    transvection hij a = ⁅transvection hik a, transvection hkj 1⁆ := by
  have z1 : ∀ c d : F, Matrix.single i k c * Matrix.single i k d = 0 :=
    fun c d => Matrix.single_mul_single_of_ne c i k i hik.symm d
  have z2 : ∀ c d : F, Matrix.single k j c * Matrix.single i k d = 0 :=
    fun c d => Matrix.single_mul_single_of_ne c k j i hij.symm d
  have z3 : ∀ c d : F, Matrix.single i j c * Matrix.single i k d = 0 :=
    fun c d => Matrix.single_mul_single_of_ne c i j i hij.symm d
  have z4 : ∀ c d : F, Matrix.single k j c * Matrix.single k j d = 0 :=
    fun c d => Matrix.single_mul_single_of_ne c k j k hkj.symm d
  have z5 : ∀ c d : F, Matrix.single i j c * Matrix.single k j d = 0 :=
    fun c d => Matrix.single_mul_single_of_ne c i j k hkj.symm d
  apply Subtype.ext
  simp only [commutatorElement_def, coe_mul, transvection_inv, transvection_coe]
  rw [← Matrix.single_neg, ← Matrix.single_neg]
  simp only [add_mul, mul_add, one_mul, mul_one, neg_mul, mul_neg, Matrix.single_mul_single_same,
    z1, z2, z3, z4, z5, add_zero]
  abel

/-- Let `ι` have at least three elements and let `K` be a field. Then `SL_ι(K)` is perfect. -/
theorem specialLinearGroup_isPerfect (h3 : 3 ≤ Fintype.card ι) :
    Group.IsPerfect (SpecialLinearGroup ι F) := by
  have hnt : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have htr : ∀ (i j : ι) (hij : i ≠ j) (a : F),
      transvection hij a ∈ commutator (SpecialLinearGroup ι F) := by
    intro i j hij a
    obtain ⟨k, hk⟩ : ∃ k, k ∈ (Finset.univ.erase i).erase j := by
      apply Finset.Nonempty.exists_mem
      rw [← Finset.card_pos, Finset.card_erase_of_mem (by simp [Ne.symm hij]),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      omega
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
    rw [transvection_eq_commutator hij (Ne.symm hk.2) hk.1]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  refine ⟨eq_top_iff.mpr fun A _ => ?_⟩
  refine diagonal_transvection_induction' (· ∈ commutator (SpecialLinearGroup ι F)) A ?_ htr
    (fun _ _ => mul_mem)
  intro i j hij c hc
  rw [diag2n_decompose hij c hc]
  refine mul_mem (mul_mem (mul_mem (mul_mem (mul_mem ?_ ?_) ?_) ?_) ?_) ?_ <;>
    exact htr _ _ _ _

end Embed

section Center

variable {F : Type*} [Field F]

/-- In a field, `x = xz` with `z ≠ 1` forces `x = 0`. -/
private theorem eq_zero_of_eq_mul {x z : F} (h : x = x * z) (hz : z ≠ 1) : x = 0 := by
  have h' : x * (1 - z) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h' with h0 | h0
  · exact h0
  · exact absurd (sub_eq_zero.mp h0).symm hz

/-- Let `A, B ∈ SL_2(F)` with `[B, A] ∈ Z(SL_2(F))` up to order, that is, `AB = BA · z` for a
scalar `z`. Then such a `z` exists with `z² = 1`. -/
private theorem exists_scalar_of_mem_center {A : SL(2, F)}
    (hx : (QuotientGroup.mk A : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) ∈
      Subgroup.center (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F)) (B : SL(2, F)) :
    ∃ z : F, z ^ 2 = 1 ∧ (A : Matrix (Fin 2) (Fin 2) F) * B =
      (B : Matrix (Fin 2) (Fin 2) F) * A * Matrix.scalar (Fin 2) z := by
  have h := Subgroup.mem_center_iff.mp hx (QuotientGroup.mk B)
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq] at h
  obtain ⟨z, hz, hzB⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp h
  refine ⟨z, by simpa using hz, ?_⟩
  have hc : ((A * B : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) =
      ((B * A : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) *
        (((B * A)⁻¹ * (A * B) : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) := by
    rw [← coe_mul]; congr 1; rw [mul_inv_cancel_left]
  rw [← hzB] at hc
  simpa only [coe_mul] using hc

/-- For every field `F`, the center of `PSL_2(F)` is trivial: a matrix of `SL_2(F)` that commutes
up to a scalar with both transvections `t_{01}(1)` and `t_{10}(1)` is scalar. -/
theorem center_eq_bot : Subgroup.center (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective x
  rw [Subgroup.mem_bot, QuotientGroup.eq_one_iff]
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    have := A.2; rwa [Matrix.det_fin_two] at this
  obtain ⟨z, -, hz⟩ := exists_scalar_of_mem_center hx (transvection (zero_ne_one (α := Fin 2)) 1)
  obtain ⟨w, -, hw⟩ := exists_scalar_of_mem_center hx (transvection (one_ne_zero (α := Fin 2)) 1)
  rw [Matrix.scalar_apply] at hz hw
  have z00 := congrFun (congrFun hz 0) 0
  have z10 := congrFun (congrFun hz 1) 0
  have z01 := congrFun (congrFun hz 0) 1
  have z11 := congrFun (congrFun hz 1) 1
  have w00 := congrFun (congrFun hw 0) 0
  have w01 := congrFun (congrFun hw 0) 1
  have w10 := congrFun (congrFun hw 1) 0
  have w11 := congrFun (congrFun hw 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, transvection_coe,
    Matrix.add_apply, Matrix.one_apply, Matrix.single_apply] at z00 z10 z01 z11 w00 w01 w10 w11
  norm_num at z00 z10 z01 z11 w00 w01 w10 w11
  have hc : A 1 0 = 0 ∧ A 0 0 = A 1 1 := by
    by_cases hz1 : z = 1
    · subst hz1
      exact ⟨by linear_combination -z00, by linear_combination z01⟩
    · exfalso
      have hc0 : A 1 0 = 0 := eq_zero_of_eq_mul z10 hz1
      rw [hc0, add_zero] at z00
      rw [hc0, zero_add] at z11
      have ha : A 0 0 = 0 := eq_zero_of_eq_mul z00 hz1
      have hd : A 1 1 = 0 := eq_zero_of_eq_mul z11 hz1
      rw [ha, hd, hc0] at hdet
      simp at hdet
  have hb : A 0 1 = 0 := by
    by_cases hw1 : w = 1
    · subst hw1
      linear_combination w00
    · exfalso
      have hb0 : A 0 1 = 0 := eq_zero_of_eq_mul w01 hw1
      rw [hb0, add_zero] at w00
      rw [hb0, zero_add] at w11
      have ha : A 0 0 = 0 := eq_zero_of_eq_mul w00 hw1
      have hd : A 1 1 = 0 := eq_zero_of_eq_mul w11 hw1
      rw [ha, hd, hb0] at hdet
      simp at hdet
  refine Matrix.SpecialLinearGroup.mem_center_iff.mpr ⟨A 0 0, ?_, ?_⟩
  · rw [Fintype.card_fin, sq]
    rw [hb, hc.1, ← hc.2] at hdet
    linear_combination hdet
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [hb, hc.1, hc.2]

end Center

section Claims

/-- Let `F` be a field with at least `4` elements. Then some `a ≠ 0` has `a² ≠ 1`, since a generator
of the cyclic group `Fˣ` has order at least `3`. -/
private theorem exists_sq_ne_one {F : Type*} [Field F] (hF : 4 ≤ Nat.card F) :
    ∃ a : F, a ≠ 0 ∧ a ^ 2 ≠ 1 := by
  have : Finite F := (Nat.card_pos_iff.1 (by omega)).2
  obtain ⟨x, hx⟩ : IsCyclic Fˣ := by infer_instance
  refine ⟨x, Units.ne_zero x, fun h ↦ ?_⟩
  grw [Nat.card_eq_card_units_add_one F, ← orderOf_eq_card_of_forall_mem_zpowers hx,
    orderOf_le_of_pow_eq_one zero_lt_two (Units.ext <| by simpa using h)] at hF
  omega

/-- Let `n ≥ 2` and let `K` be a field. Then `A_n(K) = PSL_{n+1}(K)` is perfect. -/
theorem isPerfectGroup (n : ℕ) (hn : 2 ≤ n) (K : Type*) [Field K] :
    IsPerfectGroup (ProjectiveSpecialLinearGroups n K) := by
  have : Group.IsPerfect (Matrix.SpecialLinearGroup (Fin (n + 1)) K) :=
    specialLinearGroup_isPerfect (by simp; omega)
  exact (inferInstance : Group.IsPerfect (Matrix.ProjectiveSpecialLinearGroup (Fin (n + 1)) K))

/-- Let `K` be a field with at least `4` elements. Then `A_1(K) = PSL_2(K)` is perfect. -/
theorem isPerfectGroup_of_four_le_card (K : Type*) [Field K] (hK : 4 ≤ Nat.card K) :
    IsPerfectGroup (ProjectiveSpecialLinearGroups 1 K) :=
  ⟨SL2Simple.PSL_commutator_eq_top (exists_sq_ne_one hK)⟩

/-- Let `n ≥ 2` and let `K` be a field. Then `A_n(K) = PSL_{n+1}(K)` is not solvable, since it is
perfect and nontrivial. -/
theorem not_isSolvableGroup (n : ℕ) (hn : 2 ≤ n) (K : Type*) [Field K] :
    ¬ IsSolvableGroup (ProjectiveSpecialLinearGroups n K) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact SimpleGroups.not_isSolvableGroup_of_isPerfectGroup (isPerfectGroup _ hn K)

/-- Let `K` be a field with at least `4` elements. Then `A_1(K) = PSL_2(K)` is not solvable, since
it is perfect and nontrivial. -/
theorem not_isSolvableGroup_of_four_le_card (K : Type*) [Field K] (hK : 4 ≤ Nat.card K) :
    ¬ IsSolvableGroup (ProjectiveSpecialLinearGroups 1 K) :=
  SimpleGroups.not_isSolvableGroup_of_isPerfectGroup (isPerfectGroup_of_four_le_card K hK)

/-- Let `n ≥ 1` and let `K` be a field. Then `A_n(K) = PSL_{n+1}(K)` is not nilpotent: for `n ≥ 2`
it is not solvable, and `PSL_2(K)` is nontrivial with trivial center, while a nontrivial nilpotent
group has a nontrivial center. -/
theorem not_isNilpotentGroup (n : ℕ) (hn : 1 ≤ n) (K : Type*) [Field K] :
    ¬ IsNilpotentGroup (ProjectiveSpecialLinearGroups n K) := by
  rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | h2
  · intro hnil
    have : Group.IsNilpotent (Matrix.ProjectiveSpecialLinearGroup (Fin 2) K) := hnil
    exact Group.IsNilpotent.center_ne_bot _ (center_eq_bot (F := K))
  · exact SimpleGroups.not_isNilpotentGroup_of_not_isSolvableGroup (not_isSolvableGroup n h2 K)

end Claims


end Catalogue.ProjectiveSpecialLinearGroups
