import Catalogue.ProjectiveSpecialLinearGroups
import Catalogue.RankHelpers.FiniteLinearGroups
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.RingTheory.IntegralDomain
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! The order of the projective special linear group `A_n(q) = PSL_{n+1}(q)` over a finite field
`K` with `q` elements. The center of `SL_{n+1}(q)` consists of the scalar matrices `λ I` with
`λ^{n+1} = 1`, and since the unit group of `K` is cyclic of order `q - 1`, there are
`gcd(n + 1, q - 1)` of them. Dividing `|SL_{n+1}(q)|` by this number gives
`|A_n(q)| = q^{n(n+1)/2} ∏_{i=1}^{n} (q^{i+1} - 1) / gcd(n + 1, q - 1)`. -/

namespace Catalogue.ProjectiveSpecialLinearGroups

open Finset GeneralLinearGroupsOverFiniteFields

/-- Let `K` be a finite field with `q` elements. Then `K` has `gcd(k, q - 1)` roots of unity of
order dividing `k`, since its unit group is cyclic of order `q - 1`. -/
theorem natCard_rootsOfUnity (k : ℕ) (K : Type*) [Field K] [Fintype K] {q : ℕ}
    (hq : Fintype.card K = q) : Nat.card (rootsOfUnity k K) = Nat.gcd k (q - 1) := by
  have h : rootsOfUnity k K = (powMonoidHom k : Kˣ →* Kˣ).ker := by
    ext ζ
    rw [mem_rootsOfUnity, MonoidHom.mem_ker, powMonoidHom_apply]
  classical
  rw [h, IsCyclic.card_powMonoidHom_ker, Nat.card_eq_fintype_card, Fintype.card_units, hq,
    Nat.gcd_comm]

/-- Let `K` be a finite field with `q` elements. Then the center of `SL_{n+1}(q)` has
`gcd(n + 1, q - 1)` elements. -/
theorem natCard_center (n : ℕ) (K : Type*) [Field K] [Fintype K] {q : ℕ}
    (hq : Fintype.card K = q) :
    Nat.card (Subgroup.center (Matrix.SpecialLinearGroup (Fin (n + 1)) K)) =
      Nat.gcd (n + 1) (q - 1) := by
  rw [Nat.card_congr (Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity).toEquiv,
    Fintype.card_fin, max_eq_left (by omega), natCard_rootsOfUnity _ K hq]

/-- Let `K` be a finite field with `q` elements. Then the projective special linear group
`A_n(q) = PSL_{n+1}(q)` has `q^{n(n+1)/2} ∏_{i=1}^{n} (q^{i+1} - 1) / gcd(n + 1, q - 1)`
elements. -/
theorem natCard_eq (n : ℕ) (K : Type*) [Field K] [Fintype K] {q : ℕ} (hq : Fintype.card K = q) :
    Nat.card (ProjectiveSpecialLinearGroups n K) =
      (q ^ (n * (n + 1) / 2) * ∏ i ∈ Icc 1 n, (q ^ (i + 1) - 1)) / Nat.gcd (n + 1) (q - 1) := by
  have hSL : Nat.card (Matrix.SpecialLinearGroup (Fin (n + 1)) K) =
      q ^ (n * (n + 1) / 2) * ∏ i ∈ Icc 1 n, (q ^ (i + 1) - 1) := by
    have : Nonempty (Fin (n + 1)) := ⟨0⟩
    have h := Matrix.card_SL_mul_card_units (n := Fin (n + 1)) (R := K)
    have hu : Nat.card Kˣ = q - 1 := by
      classical
      rw [Nat.card_eq_fintype_card, Fintype.card_units, hq]
    rw [Matrix.card_GL_field, hq, prod_pow_sub_pow, hu,
      prod_Icc_one_eq_mul q (n + 1) (by omega)] at h
    have hprod : ∏ i ∈ Icc 2 (n + 1), (q ^ i - 1) = ∏ i ∈ Icc 1 n, (q ^ (i + 1) - 1) := by
      rw [← Finset.map_add_right_Icc 1 n 1, Finset.prod_map]
      rfl
    have hexp : (n + 1) * (n + 1 - 1) / 2 = n * (n + 1) / 2 := by
      rw [Nat.add_sub_cancel, Nat.mul_comm]
    rw [hprod, hexp] at h
    have hq1 : 0 < q - 1 := by
      have := Fintype.one_lt_card (α := K)
      omega
    apply Nat.eq_of_mul_eq_mul_right hq1
    rw [h]
    ring
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (Subgroup.center (Matrix.SpecialLinearGroup (Fin (n + 1)) K))
  rw [natCard_center n K hq, hSL] at h
  rw [ProjectiveSpecialLinearGroups, Matrix.ProjectiveSpecialLinearGroup, h,
    Nat.mul_div_cancel _ (Nat.gcd_pos_of_pos_left _ (by omega))]

end Catalogue.ProjectiveSpecialLinearGroups
