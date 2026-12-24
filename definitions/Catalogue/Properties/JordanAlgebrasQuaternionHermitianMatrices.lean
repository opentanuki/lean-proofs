import Catalogue.JordanAlgebrasQuaternionHermitianMatrices
import Catalogue.Properties.Families.JordanAlgebras

/-! The properties of the Jordan algebras `H_n(ℍ[F])` of Hermitian matrices over the quaternions
`ℍ[F]` that the record O000411 asserts for `F = ℝ`, where `H_n(ℍ[ℝ])` is the real Jordan algebra
of quaternion Hermitian matrices.

The map `f(x) := ∑ a, x_a E_a` into the `n × n` matrices over `ℍ[F]`, for the basis `E_pp`, then
`u E_pq + ū E_qp` for `u = 1, i, j, k` and `p < q`, is injective and carries the product to the
symmetrized product, `f(x ∘ y) = (f(x) f(y) + f(y) f(x)) / 2` (`embed_mul`), because the basis is
dual to the coordinates and every Hermitian matrix with real diagonal is the combination of the
basis with its coordinates.

* `H_n(ℍ[F])` is a Jordan algebra over every field (`isJordan`), since the symmetrized product of
  an associative algebra satisfies the Jordan identity, and in particular it is commutative
  (`isCommutative`).
* Over every field in which `2 ≠ 0`, such as `ℝ`, `H_n(ℍ[F])` is unital, with the identity matrix
  as identity (`isUnital`), and not associative for `n ≥ 2` (`not_isAssociative`): for
  `a := E_11` and `s := E_12 + E_21`, `(a ∘ a) ∘ s = s/2` while `a ∘ (a ∘ s) = s/4`.

The record's claim that `H_n(ℍ)` is simple is not proved here. -/

namespace Catalogue.JordanAlgebrasQuaternionHermitianMatrices

open OpenTanuki Properties JordanAlgebras Quaternion

variable (n : ℕ) (F : Type*) [Field F]

/-- The dimension `n(2n - 1)` is `n` plus four times the number of pairs `p < q`. -/
theorem dim_eq : n * (2 * n - 1) = n + 4 * (upperPairs n).length := by
  have h := length_upperPairs n
  rcases n with _ | m
  · simp [upperPairs]
  · simp only [Nat.add_sub_cancel] at h
    have : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [this]
    nlinarith

/-- The map `f(x) := ∑ a, x_a E_a` into the matrices over `ℍ[F]` is injective and
`f(x ∘ y) = (f(x) f(y) + f(y) f(x)) / 2`. -/
theorem embed_mul :
    Function.Injective (embed (T := tensor n F) fun a => basisMatrix n F a) ∧
      ∀ x y : JordanAlgebrasQuaternionHermitianMatrices n F,
        embed (fun a => basisMatrix n F a) (x * y) = (2 : F)⁻¹ •
          (embed (fun a => basisMatrix n F a) x * embed (fun a => basisMatrix n F a) y +
            embed (fun a => basisMatrix n F a) y * embed (fun a => basisMatrix n F a) x) :=
  hermitian_embed n 4 (dim_eq n) (unit F) star (component F) (2 : F)⁻¹ (fun _ _ _ => rfl)
    (by norm_num) (by simp [unit])
    (fun s t hs ht => by interval_cases s <;> interval_cases t <;> simp [unit, component])
    (fun t z w => by unfold component; split_ifs <;> simp)
    (fun t r z => by unfold component; split_ifs <;> simp)
    (fun z => by ext <;> simp [Fin.sum_univ_four, unit, component])
    (fun z w => star_add z w) (star_zero _) (fun r z => by ext <;> simp)
    (fun z w => star_mul z w) (fun z => star_star z) (star_one _)
    (fun z => ⟨2 * z.re, by ext <;> simp; ring⟩)

/-- For every `n` and every field `F`, `H_n(ℍ[F])` is a Jordan algebra; for `F = ℝ` this is the
real Jordan algebra of quaternion Hermitian matrices. -/
theorem isJordan : IsJordan (JordanAlgebrasQuaternionHermitianMatrices n F) :=
  Nonassoc.isJordan_of_symmetrized _ _ (embed_mul n F).1 (embed_mul n F).2

/-- For every `n` and every field `F`, `H_n(ℍ[F])` is commutative. -/
theorem isCommutative : IsCommutative (JordanAlgebrasQuaternionHermitianMatrices n F) :=
  isCommutative_iff.2 (isJordan n F).1

/-- For every `n` and every field `F` in which `2 ≠ 0`, such as `ℝ`, `H_n(ℍ[F])` is unital, with
the identity matrix as identity. -/
theorem isUnital (h2 : (2 : F) ≠ 0) :
    Properties.IsUnital (JordanAlgebrasQuaternionHermitianMatrices n F) :=
  isUnital_of_embed _ _ (embed_mul n F).1 (embed_mul n F).2 (mul_inv_cancel₀ h2) _
    (embed_hermitian_one n 4 (dim_eq n) (unit F) star (by simp [unit]))

/-- For every `n ≥ 2` and every field `F` in which `2 ≠ 0`, such as `ℝ`, `H_n(ℍ[F])` is not
associative: `(a ∘ a) ∘ s = s/2` while `a ∘ (a ∘ s) = s/4` for `a := E_11` and
`s := E_12 + E_21`. -/
theorem not_isAssociative {n : ℕ} (hn : 2 ≤ n) {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    ¬IsAssociative (JordanAlgebrasQuaternionHermitianMatrices n F) := by
  obtain ⟨a, s, ha, hs⟩ := hermitianBasisMatrix_witness n 4 (dim_eq n) (unit F) star
    (by simp [unit]) (star_one _) hn (by norm_num)
  obtain ⟨hP, hS, hS0⟩ := single_witness (D := ℍ[F]) hn
  refine not_isAssociative_of_embed _ _ (embed_mul n F).2 (mul_inv_cancel₀ h2) (StructAlg.basis a)
    (StructAlg.basis s) ?_ ?_ ?_
  · rw [embed_basis]; exact (congrArg (fun M => M * M) ha).trans (hP.trans ha.symm)
  · rw [embed_basis, embed_basis]; show basisMatrix n F a * _ + _ * basisMatrix n F a = _
    simp only [basisMatrix] at ha hs ⊢
    rw [ha, hs]; exact hS
  · rw [embed_basis]; show basisMatrix n F s ≠ 0
    simp only [basisMatrix]; rw [hs]; exact hS0

end Catalogue.JordanAlgebrasQuaternionHermitianMatrices
