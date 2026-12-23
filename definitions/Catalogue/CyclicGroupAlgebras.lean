import Catalogue.Basic
import OpenTanuki.Standard.GroupAlgebra
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! The group algebras of the cyclic groups and their maps: O000355 (Cyclic group algebras),
M001250 (Cyclic convolution), M001251 (Discrete Fourier transform), M001253 (Discrete Fourier
transform of length 2), M001254 (Discrete Fourier transform of length 3), and M001273 (Discrete
Hartley transform).

The cyclic group `C_n` of order `n` is `Fin n` under addition modulo `n`, written
multiplicatively, and `R[C_n]` is Mathlib's `MonoidAlgebra` with the basis `e_0, …, e_{n-1}` of
the group elements. Its structure tensor is the cyclic convolution tensor of the library. The
transforms are linear maps to the coordinate space `Fin n → R`. -/

namespace Catalogue

open OpenTanuki Module

/-- The group algebra `R[C_n]` of the cyclic group of order `n` over a commutative ring `R`:
the free `R`-module with basis `e_0, …, e_{n-1}` and product `e_i e_j := e_{(i + j) mod n}`. -/
abbrev CyclicGroupAlgebras (n : ℕ) (R : Type*) [CommRing R] : Type _ :=
  MonoidAlgebra R (Multiplicative (Fin n))

/-- The basis `e_0, …, e_{n-1}` of `R[C_n]`, where `e_i` is the group element `i`. -/
noncomputable def CyclicGroupAlgebras.basis (n : ℕ) (R : Type*) [CommRing R] :
    Basis (Fin n) R (CyclicGroupAlgebras n R) :=
  (MonoidAlgebra.basis (Multiplicative (Fin n)) R).reindex Multiplicative.toAdd

/-- The basis element `e_i` is the group element `i` in the monoid algebra. -/
theorem CyclicGroupAlgebras.basis_apply (n : ℕ) (R : Type*) [CommRing R] (i : Fin n) :
    CyclicGroupAlgebras.basis n R i = MonoidAlgebra.single (Multiplicative.ofAdd i) 1 := by
  simp [CyclicGroupAlgebras.basis]

/-- The structure tensor of `R[C_n]` in the basis `e_0, …, e_{n-1}` is cyclic convolution. -/
theorem CyclicGroupAlgebras.structureTensor_basis (n : ℕ) [NeZero n] (R : Type*) [CommRing R] :
    structureTensor (CyclicGroupAlgebras.basis n R) = Tensor.cyclicConvolution n := by
  rw [CyclicGroupAlgebras.basis, structureTensor_monoidAlgebra]
  funext i j o
  simp only [Tensor.groupAlgebra, Tensor.twistedGroup, Tensor.cyclicConvolution]
  congr 1
  apply propext
  rw [← Fin.val_add, Fin.val_inj]
  exact ⟨fun h => by simpa using congrArg Multiplicative.toAdd h,
    fun h => by simp [← h]⟩

/-- Cyclic convolution, the multiplication `(x, y) ↦ xy` of `R[C_n]`, whose coordinates are
`z_k := ∑ i < n, x_i y_{(k - i) mod n}`. -/
noncomputable def cyclicConvolution (n : ℕ) [NeZero n] (R : Type*) [CommRing R] :
    CyclicGroupAlgebras n R →ₗ[R] CyclicGroupAlgebras n R →ₗ[R] CyclicGroupAlgebras n R :=
  LinearMap.mul R (CyclicGroupAlgebras n R)

/-- The discrete Fourier transform of length `n` for a principal `n`-th root of unity `ω`:
`x ↦ x̂` with `x̂_k := ∑ j < n, ω^(jk) x_j`. -/
noncomputable def discreteFourierTransform (n : ℕ) (R : Type*) [CommRing R] (ω : R)
    (_hω : IsPrincipalRoot ω n) : CyclicGroupAlgebras n R →ₗ[R] (Fin n → R) :=
  (Matrix.of fun k j : Fin n => ω ^ ((j : ℕ) * k)).mulVecLin ∘ₗ
    (CyclicGroupAlgebras.basis n R).equivFun.toLinearMap

/-- `-1 = e^{-2πi/2}` is a principal square root of unity in the complex numbers. -/
theorem isPrincipalRoot_neg_one_two : IsPrincipalRoot (-1 : ℂ) 2 :=
  IsPrincipalRoot.of_isPrimitiveRoot (IsPrimitiveRoot.neg_one 0 (by norm_num))

/-- `e^{-2πi/3}` is a principal cube root of unity in the complex numbers. -/
theorem isPrincipalRoot_exp_three :
    IsPrincipalRoot (Complex.exp (-2 * Real.pi * Complex.I / 3)) 3 := by
  have h := (Complex.isPrimitiveRoot_exp 3 (by norm_num)).inv
  rw [← Complex.exp_neg] at h
  convert IsPrincipalRoot.of_isPrimitiveRoot h using 2
  push_cast
  ring

/-- The complex discrete Fourier transform of length 2, with `ω := e^{-2πi/2} = -1`:
`x̂_0 := x_0 + x_1` and `x̂_1 := x_0 - x_1`. -/
noncomputable def discreteFourierTransformOfLength2 :
    CyclicGroupAlgebras 2 ℂ →ₗ[ℂ] (Fin 2 → ℂ) :=
  discreteFourierTransform 2 ℂ (-1) isPrincipalRoot_neg_one_two

/-- The complex discrete Fourier transform of length 3, with `ω := e^{-2πi/3}`:
`x̂_k := ∑ j < 3, ω^(jk) x_j`. -/
noncomputable def discreteFourierTransformOfLength3 :
    CyclicGroupAlgebras 3 ℂ →ₗ[ℂ] (Fin 3 → ℂ) :=
  discreteFourierTransform 3 ℂ (Complex.exp (-2 * Real.pi * Complex.I / 3)) isPrincipalRoot_exp_three

/-- The discrete Hartley transform of length `n` over the real numbers:
`H_k := ∑ j < n, x_j cas(2πjk/n)` with `cas θ := cos θ + sin θ`. -/
noncomputable def discreteHartleyTransform (n : ℕ) :
    CyclicGroupAlgebras n ℝ →ₗ[ℝ] (Fin n → ℝ) :=
  (Matrix.of fun k j : Fin n =>
      Real.cos (2 * Real.pi * j * k / n) + Real.sin (2 * Real.pi * j * k / n)).mulVecLin ∘ₗ
    (CyclicGroupAlgebras.basis n ℝ).equivFun.toLinearMap

end Catalogue
