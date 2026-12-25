import Catalogue.GeneralLinearGroupsOverFiniteFields
import Catalogue.SpecialLinearGroupsOverFiniteFields
import Catalogue.ProjectiveGeneralLinearGroups
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

/-! The orders of the general linear group `GL_n(q)`, the special linear group `SL_n(q)`, and the
projective general linear group `PGL_n(q)` over a finite field `K` with `q` elements, in the
forms of their catalogue records:

* `|GL_n(q)| = q^{n(n-1)/2} ∏_{i=1}^{n} (q^i - 1)`;
* `|SL_n(q)| = |PGL_n(q)| = q^{n(n-1)/2} ∏_{i=2}^{n} (q^i - 1)` for `n ≥ 1`.

Mathlib counts `GL_n(q)` as the ordered bases of `K^n`, `∏_{i<n} (q^n - q^i)`, and factoring out
`q^i` from each term gives the first formula. The determinant maps `GL_n(q)` onto the `q - 1`
units of `K` with kernel `SL_n(q)`, and the center of `GL_n(q)` consists of the `q - 1` nonzero
scalar matrices, so both `SL_n(q)` and `PGL_n(q)` have `|GL_n(q)|/(q - 1)` elements. -/

namespace Catalogue.GeneralLinearGroupsOverFiniteFields

open Finset

/-- A product over `i = 1, …, n` is the product over `i = 0, …, n - 1` of the shifted factors. -/
theorem prod_Icc_one_eq_prod_range (f : ℕ → ℕ) : ∀ n : ℕ,
    ∏ i ∈ Icc 1 n, f i = ∏ i ∈ range n, f (i + 1)
  | 0 => rfl
  | n + 1 => by
    rw [prod_Icc_succ_top (by omega), prod_Icc_one_eq_prod_range f n, prod_range_succ]

/-- For natural numbers `q` and `n`, the number `∏_{i<n} (q^n - q^i)` of ordered bases of `𝔽_q^n`
equals `q^{n(n-1)/2} ∏_{i=1}^{n} (q^i - 1)`. -/
theorem prod_pow_sub_pow (q n : ℕ) :
    ∏ i : Fin n, (q ^ n - q ^ (i : ℕ)) = q ^ (n * (n - 1) / 2) * ∏ i ∈ Icc 1 n, (q ^ i - 1) := by
  rw [Fin.prod_univ_eq_prod_range (fun i => q ^ n - q ^ i), prod_Icc_one_eq_prod_range]
  have h1 : ∀ i ∈ range n, q ^ n - q ^ i = q ^ i * (q ^ (n - 1 - i + 1) - 1) := by
    intro i hi
    have hi' := mem_range.mp hi
    rw [Nat.mul_sub, mul_one, ← pow_add]
    congr 2
    omega
  rw [prod_congr rfl h1, prod_mul_distrib, prod_pow_eq_pow_sum, sum_range_id,
    prod_range_reflect (fun j => q ^ (j + 1) - 1) n]

/-- For `n ≥ 1`, the factor `i = 1` splits off the product: `∏_{i=1}^{n} (q^i - 1)` equals
`(q - 1) ∏_{i=2}^{n} (q^i - 1)`. -/
theorem prod_Icc_one_eq_mul (q n : ℕ) (hn : 1 ≤ n) :
    ∏ i ∈ Icc 1 n, (q ^ i - 1) = (q - 1) * ∏ i ∈ Icc 2 n, (q ^ i - 1) := by
  rw [← insert_Icc_add_one_left_eq_Icc hn, prod_insert (by simp), pow_one]
  rfl

/-- Let `K` be a finite field with `q` elements. Then the general linear group `GL_n(q)` has
`q^{n(n-1)/2} ∏_{i=1}^{n} (q^i - 1)` elements. -/
theorem natCard_eq (n : ℕ) (K : Type) [Field K] [Fintype K] {q : ℕ} (hq : Fintype.card K = q) :
    Nat.card (GeneralLinearGroupsOverFiniteFields n K) =
      q ^ (n * (n - 1) / 2) * ∏ i ∈ Icc 1 n, (q ^ i - 1) := by
  rw [GeneralLinearGroupsOverFiniteFields, Matrix.card_GL_field, hq, prod_pow_sub_pow]

/-- Let `K` be a finite field with `q` elements. Then `K` has `q - 1` units. -/
theorem natCard_units (K : Type) [Field K] [Fintype K] {q : ℕ} (hq : Fintype.card K = q) :
    Nat.card Kˣ = q - 1 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_units, hq]

/-- Let `K` be a finite field with `q` elements. Then `q - 1` is positive, since `q ≥ 2`. -/
theorem sub_one_pos (K : Type) [Field K] [Fintype K] {q : ℕ} (hq : Fintype.card K = q) :
    0 < q - 1 := by
  have := Fintype.one_lt_card (α := K)
  omega

/-- Let `K` be a finite field with `q` elements and `n ≥ 1`. Then the center of `GL_n(q)`, the
group of nonzero scalar matrices, has `q - 1` elements. -/
theorem natCard_center (n : ℕ) (hn : 1 ≤ n) (K : Type) [Field K] [Fintype K] {q : ℕ}
    (hq : Fintype.card K = q) :
    Nat.card (Subgroup.center (GL (Fin n) K)) = q - 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar, ← natCard_units K hq]
  refine Nat.card_congr (Equiv.ofInjective _ ?_).symm
  intro a b hab
  have := congrArg (fun g : GL (Fin n) K => (g : Matrix (Fin n) (Fin n) K) ⟨0, hn⟩ ⟨0, hn⟩) hab
  simpa [Units.ext_iff] using this

end Catalogue.GeneralLinearGroupsOverFiniteFields

namespace Catalogue.SpecialLinearGroupsOverFiniteFields

open Finset GeneralLinearGroupsOverFiniteFields

/-- Let `K` be a finite field with `q` elements and `n ≥ 1`. Then the special linear group
`SL_n(q)` has `q^{n(n-1)/2} ∏_{i=2}^{n} (q^i - 1)` elements. -/
theorem natCard_eq (n : ℕ) (hn : 1 ≤ n) (K : Type) [Field K] [Fintype K] {q : ℕ}
    (hq : Fintype.card K = q) :
    Nat.card (SpecialLinearGroupsOverFiniteFields n K) =
      q ^ (n * (n - 1) / 2) * ∏ i ∈ Icc 2 n, (q ^ i - 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h := Matrix.card_SL_mul_card_units (n := Fin n) (R := K)
  have hGL := GeneralLinearGroupsOverFiniteFields.natCard_eq n K hq
  rw [GeneralLinearGroupsOverFiniteFields] at hGL
  rw [hGL, natCard_units K hq, prod_Icc_one_eq_mul q n hn] at h
  apply Nat.eq_of_mul_eq_mul_right (sub_one_pos K hq)
  rw [h]
  ring

end Catalogue.SpecialLinearGroupsOverFiniteFields

namespace Catalogue.ProjectiveGeneralLinearGroups

open Finset GeneralLinearGroupsOverFiniteFields

/-- Let `K` be a finite field with `q` elements and `n ≥ 1`. Then the projective general linear
group `PGL_n(q)` has `q^{n(n-1)/2} ∏_{i=2}^{n} (q^i - 1)` elements. -/
theorem natCard_eq (n : ℕ) (hn : 1 ≤ n) (K : Type) [Field K] [Fintype K] {q : ℕ}
    (hq : Fintype.card K = q) :
    Nat.card (ProjectiveGeneralLinearGroups n K) =
      q ^ (n * (n - 1) / 2) * ∏ i ∈ Icc 2 n, (q ^ i - 1) := by
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center (GL (Fin n) K))
  rw [natCard_center n hn K hq] at h
  have hGL := GeneralLinearGroupsOverFiniteFields.natCard_eq n K hq
  rw [GeneralLinearGroupsOverFiniteFields, prod_Icc_one_eq_mul q n hn] at hGL
  rw [hGL] at h
  apply Nat.eq_of_mul_eq_mul_right (sub_one_pos K hq)
  rw [ProjectiveGeneralLinearGroups, ← h]
  ring

end Catalogue.ProjectiveGeneralLinearGroups
