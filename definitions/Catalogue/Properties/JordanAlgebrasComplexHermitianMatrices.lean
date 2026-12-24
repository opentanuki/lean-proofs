import Catalogue.JordanAlgebrasComplexHermitianMatrices
import Catalogue.Properties.Families.JordanAlgebras

/-! The properties of the Jordan algebras `H_n(F[i])` of Hermitian matrices over `F[i]` that the
record O000230 asserts for `F = ℝ`, where `H_n(ℝ[i])` is the real Jordan algebra of complex
Hermitian matrices.

The map `f(x) := ∑ a, x_a E_a` into the `n × n` matrices over `F[i]`, for the basis `E_11, …,
E_nn`, `E_ij + E_ji`, `i (E_ij - E_ji)` (`i < j`), is injective and carries the product to the
symmetrized product, `f(x ∘ y) = (f(x) f(y) + f(y) f(x)) / 2` (`embed_mul`), because the basis is
dual to the coordinates and every Hermitian matrix with real diagonal is the combination of the
basis with its coordinates.

* `H_n(F[i])` is a Jordan algebra over every field (`isJordan`), since the symmetrized product of
  an associative algebra satisfies the Jordan identity, and in particular it is commutative
  (`isCommutative`).
* `H_n(F[i])` is unital over every field in which `2 ≠ 0`, such as `ℝ` (`isUnital`), with the
  identity matrix as identity. -/

namespace Catalogue.JordanAlgebrasComplexHermitianMatrices

open OpenTanuki Properties JordanAlgebras QuadraticAlgebra

variable (n : ℕ) (F : Type*) [Field F]

/-- The dimension `n^2` is `n` plus twice the number of pairs `i < j`. -/
theorem dim_eq : n * n = n + 2 * (upperPairs n).length := by
  have h := length_upperPairs n
  rcases n with _ | m
  · simp [upperPairs]
  · simp only [Nat.add_sub_cancel] at h
    nlinarith

/-- The map `f(x) := ∑ a, x_a E_a` into the matrices over `F[i]` is injective and
`f(x ∘ y) = (f(x) f(y) + f(y) f(x)) / 2`. -/
theorem embed_mul :
    Function.Injective (embed (T := tensor n F) fun a => basisMatrix n F a) ∧
      ∀ x y : JordanAlgebrasComplexHermitianMatrices n F,
        embed (fun a => basisMatrix n F a) (x * y) = (2 : F)⁻¹ •
          (embed (fun a => basisMatrix n F a) x * embed (fun a => basisMatrix n F a) y +
            embed (fun a => basisMatrix n F a) y * embed (fun a => basisMatrix n F a) x) :=
  hermitian_embed n 2 (dim_eq n) (unit F) star (component F) (2 : F)⁻¹ (fun _ _ _ => rfl)
    two_pos (by simp [unit])
    (fun s t hs ht => by interval_cases s <;> interval_cases t <;> simp [unit, component])
    (fun t z w => by unfold component; split_ifs <;> simp)
    (fun t r z => by unfold component; split_ifs <;> simp)
    (fun z => by ext <;> simp [Fin.sum_univ_two, unit, component])
    (fun z w => star_add z w) (star_zero _) (fun r z => by ext <;> simp) (fun z w => star_mul z w)
    (fun z => star_star z) (star_one _) (fun z => ⟨2 * z.re, by ext <;> simp; ring⟩)

/-- For every `n` and every field `F`, `H_n(F[i])` is a Jordan algebra; for `F = ℝ` this is the
real Jordan algebra of complex Hermitian matrices. -/
theorem isJordan : IsJordan (JordanAlgebrasComplexHermitianMatrices n F) :=
  Nonassoc.isJordan_of_symmetrized _ _ (embed_mul n F).1 (embed_mul n F).2

/-- For every `n` and every field `F`, `H_n(F[i])` is commutative. -/
theorem isCommutative : IsCommutative (JordanAlgebrasComplexHermitianMatrices n F) :=
  isCommutative_iff.2 (isJordan n F).1

/-- For every `n` and every field `F` in which `2 ≠ 0`, such as `ℝ`, `H_n(F[i])` is unital, with
the identity matrix as identity. -/
theorem isUnital (h2 : (2 : F) ≠ 0) :
    Properties.IsUnital (JordanAlgebrasComplexHermitianMatrices n F) :=
  isUnital_of_embed _ _ (embed_mul n F).1 (embed_mul n F).2 (mul_inv_cancel₀ h2) _
    (embed_hermitian_one n 2 (dim_eq n) (unit F) star (by simp [unit]))

end Catalogue.JordanAlgebrasComplexHermitianMatrices
