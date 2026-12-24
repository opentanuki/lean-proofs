import Catalogue.Support.CliffordLie
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The Lie algebra `su(3)` and its bracket: O000323 (Lie algebra su(3)) and M001114 (Lie bracket
of su(3)).

The real Lie algebra `su(3)` is given by its structure constants in the basis
`T_a = -(i/2) λ_a`, `1 ≤ a ≤ 8`, of the Gell-Mann matrices: the totally antisymmetric constants
`f_abc` of Gell-Mann, with `f_123 = 1`, `f_147 = f_246 = f_257 = f_345 = 1/2`,
`f_156 = f_367 = -1/2`, `f_458 = f_678 = √3/2`, and `f_abc = 0` for the triples that are not
permutations of these. The indices are written from `0`. The constants are `f = g/2` for constants
`g` in `ℤ[√3]`, which are alternating and satisfy the Jacobi equations, as checked in `ℤ[√3]`;
the map `ℤ[√3] → ℝ` sending `√3` to `Real.sqrt 3` carries this to `f`, so the product is a Lie
bracket. -/

namespace Catalogue

open OpenTanuki Module

/-- The sign of `(a, b, c)` as a permutation of `(i, j, k)`: `1` for an even permutation, `-1` for
an odd one, and `0` when `(a, b, c)` is not a permutation of `(i, j, k)`. -/
def Su3LieAlgebra.permSign (i j k a b c : Fin 8) : ℤ :=
  if (a, b, c) = (i, j, k) ∨ (a, b, c) = (j, k, i) ∨ (a, b, c) = (k, i, j) then 1
  else if (a, b, c) = (j, i, k) ∨ (a, b, c) = (i, k, j) ∨ (a, b, c) = (k, j, i) then -1
  else 0

/-- The Gell-Mann structure constants `f_abc` of `su(3)`, with indices from `0`: totally
antisymmetric, with `f_123 = 1`, `f_147 = f_246 = f_257 = f_345 = 1/2`, `f_156 = f_367 = -1/2`,
`f_458 = f_678 = √3/2`, and zero on the other triples. -/
noncomputable def Su3LieAlgebra.tensor : Tensor 8 8 8 ℝ :=
  fun a b c =>
    Su3LieAlgebra.permSign 0 1 2 a b c * 1 + Su3LieAlgebra.permSign 0 3 6 a b c * (1 / 2) +
      Su3LieAlgebra.permSign 1 3 5 a b c * (1 / 2) + Su3LieAlgebra.permSign 1 4 6 a b c * (1 / 2) +
      Su3LieAlgebra.permSign 2 3 4 a b c * (1 / 2) + Su3LieAlgebra.permSign 0 4 5 a b c * (-1 / 2) +
      Su3LieAlgebra.permSign 2 5 6 a b c * (-1 / 2) +
      Su3LieAlgebra.permSign 3 4 7 a b c * (Real.sqrt 3 / 2) +
      Su3LieAlgebra.permSign 5 6 7 a b c * (Real.sqrt 3 / 2)

/-- The real Lie algebra `su(3)` of traceless skew-Hermitian `3 × 3` complex matrices, in the basis
`T_a = -(i/2) λ_a` of the Gell-Mann matrices: the real vector space with basis `T_1, …, T_8` and
bracket `[T_a, T_b] := ∑ c, f_abc T_c`, the product of this type. -/
abbrev Su3LieAlgebra : Type :=
  StructAlg ℝ Su3LieAlgebra.tensor

/-- The basis `T_1, …, T_8` of `su(3)`. -/
noncomputable def Su3LieAlgebra.basis : Basis (Fin 8) ℝ Su3LieAlgebra :=
  StructAlg.basis

namespace Su3LieAlgebra

/-- The constants `g = 2f` in `ℤ[√3]`. -/
def tensorZ : Tensor 8 8 8 (ℤ√3) :=
  fun a b c =>
    (permSign 0 1 2 a b c : ℤ√3) * 2 + (permSign 0 3 6 a b c : ℤ√3) +
      (permSign 1 3 5 a b c : ℤ√3) + (permSign 1 4 6 a b c : ℤ√3) +
      (permSign 2 3 4 a b c : ℤ√3) - (permSign 0 4 5 a b c : ℤ√3) -
      (permSign 2 5 6 a b c : ℤ√3) + (permSign 3 4 7 a b c : ℤ√3) * Zsqrtd.sqrtd +
      (permSign 5 6 7 a b c : ℤ√3) * Zsqrtd.sqrtd

/-- The ring homomorphism `ℤ[√3] → ℝ` sending `√3` to `Real.sqrt 3`. -/
noncomputable def toReal : ℤ√3 →+* ℝ :=
  Zsqrtd.lift ⟨Real.sqrt 3, by rw [Real.mul_self_sqrt (by norm_num)]; norm_num⟩

/-- The structure constants are half the images of the constants in `ℤ[√3]`. -/
theorem tensor_eq (a b c : Fin 8) : tensor a b c = (1 / 2) * toReal (tensorZ a b c) := by
  have hs : toReal Zsqrtd.sqrtd = Real.sqrt 3 := by
    simp [toReal, Zsqrtd.lift_apply_apply]
  simp only [tensor, tensorZ, map_add, map_sub, map_mul, map_intCast, map_ofNat, hs]
  ring

/-- The constants `g = 2f` as a table of elements `⟨u, v⟩ = u + v√3` of `ℤ[√3]`. -/
def table : Fin 8 → Fin 8 → Fin 8 → ℤ√3 :=
  ![
    ![
      ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
      ![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
      ![⟨0, 0⟩, ⟨-2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
      ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩],
      ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
      ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
      ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
      ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]],
    ![
      ![⟨0, 0⟩, ⟨0, 0⟩, ⟨-2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
      ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
      ![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
      ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
      ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩],
      ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
      ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
      ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]],
    ![
      ![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
      ![⟨-2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
      ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
      ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
      ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
      ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩],
      ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
      ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]],
    ![
      ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩],
      ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
      ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
      ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
      ![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩],
      ![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
      ![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
      ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]],
    ![
      ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
      ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩],
      ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
      ![⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩],
      ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
      ![⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
      ![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
      ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]],
    ![
      ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
      ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
      ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩],
      ![⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
      ![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
      ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
      ![⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩],
      ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩]],
    ![
      ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
      ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
      ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
      ![⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
      ![⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
      ![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩],
      ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
      ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩]],
    ![
      ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
      ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
      ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
      ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
      ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
      ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩],
      ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩],
      ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]]]

/-- The constants `g` are the entries of the table. -/
theorem tensorZ_eq_table : tensorZ = table := by
  decide +kernel

/-- The constants in `ℤ[√3]` vanish on the diagonal. -/
theorem tensorZ_diag : ∀ a c : Fin 8, tensorZ a a c = 0 := by
  rw [tensorZ_eq_table]
  decide +kernel

/-- The constants in `ℤ[√3]` are antisymmetric. -/
theorem tensorZ_anti : ∀ a b c : Fin 8, tensorZ a b c = -tensorZ b a c := by
  rw [tensorZ_eq_table]
  decide +kernel

/-- The Jacobi equations of the table with first index `0`. -/
theorem table_jacobi_0 : ∀ b c e : Fin 8, ∑ m, table b c m * table 0 m e =
    ∑ m, table 0 b m * table m c e + ∑ m, table 0 c m * table b m e := by
  decide +kernel

/-- The Jacobi equations of the table with first index `1`. -/
theorem table_jacobi_1 : ∀ b c e : Fin 8, ∑ m, table b c m * table 1 m e =
    ∑ m, table 1 b m * table m c e + ∑ m, table 1 c m * table b m e := by
  decide +kernel

/-- The Jacobi equations of the table with first index `2`. -/
theorem table_jacobi_2 : ∀ b c e : Fin 8, ∑ m, table b c m * table 2 m e =
    ∑ m, table 2 b m * table m c e + ∑ m, table 2 c m * table b m e := by
  decide +kernel

/-- The Jacobi equations of the table with first index `3`. -/
theorem table_jacobi_3 : ∀ b c e : Fin 8, ∑ m, table b c m * table 3 m e =
    ∑ m, table 3 b m * table m c e + ∑ m, table 3 c m * table b m e := by
  decide +kernel

/-- The Jacobi equations of the table with first index `4`. -/
theorem table_jacobi_4 : ∀ b c e : Fin 8, ∑ m, table b c m * table 4 m e =
    ∑ m, table 4 b m * table m c e + ∑ m, table 4 c m * table b m e := by
  decide +kernel

/-- The Jacobi equations of the table with first index `5`. -/
theorem table_jacobi_5 : ∀ b c e : Fin 8, ∑ m, table b c m * table 5 m e =
    ∑ m, table 5 b m * table m c e + ∑ m, table 5 c m * table b m e := by
  decide +kernel

/-- The Jacobi equations of the table with first index `6`. -/
theorem table_jacobi_6 : ∀ b c e : Fin 8, ∑ m, table b c m * table 6 m e =
    ∑ m, table 6 b m * table m c e + ∑ m, table 6 c m * table b m e := by
  decide +kernel

/-- The Jacobi equations of the table with first index `7`. -/
theorem table_jacobi_7 : ∀ b c e : Fin 8, ∑ m, table b c m * table 7 m e =
    ∑ m, table 7 b m * table m c e + ∑ m, table 7 c m * table b m e := by
  decide +kernel

/-- The constants in `ℤ[√3]` satisfy the Jacobi equations. -/
theorem tensorZ_jacobi : ∀ a b c e : Fin 8, ∑ m, tensorZ b c m * tensorZ a m e =
    ∑ m, tensorZ a b m * tensorZ m c e + ∑ m, tensorZ a c m * tensorZ b m e := by
  rw [tensorZ_eq_table]
  intro a
  fin_cases a
  exacts [table_jacobi_0, table_jacobi_1, table_jacobi_2, table_jacobi_3, table_jacobi_4,
    table_jacobi_5, table_jacobi_6, table_jacobi_7]

/-- The structure constants are alternating and satisfy the Jacobi equations. -/
theorem tensor_lie :
    (∀ a c, tensor a a c = 0) ∧ (∀ a b c, tensor a b c = -tensor b a c) ∧
      (∀ a b c e, ∑ m, tensor b c m * tensor a m e =
        ∑ m, tensor a b m * tensor m c e + ∑ m, tensor a c m * tensor b m e) :=
  StructAlg.lie_tensor_of_map toReal (1 / 2) tensor_eq tensorZ_diag tensorZ_anti tensorZ_jacobi

end Su3LieAlgebra

/-- `su(3)` is a Lie ring whose bracket is its product. -/
noncomputable instance Su3LieAlgebra.instLieRing : LieRing Su3LieAlgebra :=
  StructAlg.lieRing
    (StructAlg.mul_self_of_tensor (fun i j k => Su3LieAlgebra.tensor_lie.2.1 j i k)
      Su3LieAlgebra.tensor_lie.1)
    (StructAlg.leibniz_of_tensor Su3LieAlgebra.tensor_lie.2.2)

/-- `su(3)` is a Lie algebra over `ℝ`. -/
noncomputable instance Su3LieAlgebra.instLieAlgebra : LieAlgebra ℝ Su3LieAlgebra :=
  StructAlg.lieAlgebra
    (StructAlg.mul_self_of_tensor (fun i j k => Su3LieAlgebra.tensor_lie.2.1 j i k)
      Su3LieAlgebra.tensor_lie.1)
    (StructAlg.leibniz_of_tensor Su3LieAlgebra.tensor_lie.2.2)

/-- The bracket of `su(3)`, the bilinear map with
`[x, y] = ∑_c (∑_{a,b} f_abc x_a y_b) T_c`. -/
noncomputable def su3LieBracket : Su3LieAlgebra →ₗ[ℝ] Su3LieAlgebra →ₗ[ℝ] Su3LieAlgebra :=
  LinearMap.mul ℝ Su3LieAlgebra

/-- The bracket map of `su(3)` is the Lie bracket. -/
theorem su3LieBracket_apply (x y : Su3LieAlgebra) : su3LieBracket x y = ⁅x, y⁆ :=
  rfl

end Catalogue
