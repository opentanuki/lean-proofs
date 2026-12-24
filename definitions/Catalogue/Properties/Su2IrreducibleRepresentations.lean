import Catalogue.Su2IrreducibleRepresentations
import Catalogue.Maps.Su2WignerDMatrix
import Catalogue.Properties.Support.Representations

/-! The properties of the irreducible representations `Sym^n K²` of SU(2), the binary forms of
degree `n` (record O001051), and the main theorems behind its maps, the Clebsch-Gordan tensors
(M003403, M003404), the Clebsch-Gordan decomposition by transvectants (M003406), and the Wigner
D-matrix (M003408).

* `finrank_eq`: the binary forms of degree `n` have dimension `n + 1`.
* `isIrreducible`: over every field `K` of characteristic zero, the binary forms of degree `n` are
  an irreducible module of sl₂(K) and an irreducible representation of `SL(2, K)`, acting by
  `p(x, y) ↦ p((x, y) g)`.
* `isIrreducible_specialUnitary`: over a field of characteristic zero with an involution and a
  square root `i` of `-1` with `i* = -i`, such as `ℂ`, they are an irreducible representation of
  `SU(2)`.
* The maps: equivariance and nonvanishing of the Clebsch-Gordan tensor, bijectivity of the
  decomposition, the equivalence of the Condon-Shortley tensor with the rational one, and the
  multiplicativity and homogeneity of the Wigner D-matrix. -/

namespace Catalogue

open OpenTanuki OpenTanuki.RepresentationTheory MvPolynomial Module LieAlgebra.SpecialLinear
open Catalogue.Properties.Representations
open scoped TensorProduct DirectSum Quaternion

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Su2IrreducibleRepresentations

/-- The binary forms of degree `n` over a field have dimension `n + 1`. -/
theorem finrank_eq (K : Type*) [Field K] (n : ℕ) :
    finrank K (Su2IrreducibleRepresentations K n) = n + 1 :=
  SU2Rep.finrank_eq K n

/-- Over every field `K` of characteristic zero, the binary forms of degree `n` form an
irreducible module of sl₂(K), acting by `e = x∂_y`, `f = y∂_x`, `h = x∂_x - y∂_y`, and an
irreducible representation of the special linear group `SL(2, K)`, acting by
`p(x, y) ↦ p((x, y) g)`. -/
theorem isIrreducible (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    LieModule.IsIrreducible K (sl (Fin 2) K) (Su2IrreducibleRepresentations K n) ∧
      Representation.IsIrreducible (SU2Rep.slRepresentation K n) :=
  ⟨SU2Rep.isIrreducible, isIrreducible_of_lie (L := sl (Fin 2) K) _ fun W hW A _ hv =>
    Su2.lie_mem_of_forall_slRepresentation_mem W hW A hv⟩

/-- Over a field `K` of characteristic zero with an involution `*` and an element `i` with
`i² = -1` and `i* = -i`, the binary forms of degree `n` form an irreducible representation of the
special unitary group `SU(2)` of `2 × 2` matrices over `K`, acting by `p(x, y) ↦ p((x, y) g)`. -/
theorem isIrreducible_specialUnitary {K : Type*} [Field K] [CharZero K] [StarRing K] {i : K}
    (hi : i * i = -1) (hstar : star i = -i) (n : ℕ) :
    Representation.IsIrreducible (SU2Rep.representation K n) :=
  isIrreducible_of_lie (L := sl (Fin 2) K) _ fun W hW A _ hv =>
    SU2Rep.lie_mem_of_forall_representation_mem hi hstar W hW A hv

/-- The binary forms of degree `n` over `ℂ` form an irreducible representation of the special
unitary group `SU(2)`. -/
theorem isIrreducible_specialUnitary_complex (n : ℕ) :
    Representation.IsIrreducible (SU2Rep.representation ℂ n) :=
  isIrreducible_specialUnitary Complex.I_mul_I Complex.conj_I n

end Su2IrreducibleRepresentations

section Maps

variable (K : Type*) [Field K] [CharZero K]

/-- The Clebsch-Gordan tensor of SU(2) for binary forms of degrees `a, b, c` is equivariant for
sl₂: `C(x·f, g) + C(f, x·g) = x·C(f, g)` for every traceless `2 × 2` matrix `x`. -/
theorem su2ClebschGordanTensor_lie (a b c : ℕ) (x : sl (Fin 2) K)
    (f : Su2IrreducibleRepresentations K a) (g : Su2IrreducibleRepresentations K b) :
    su2ClebschGordanTensor K a b c ⁅x, f⁆ g + su2ClebschGordanTensor K a b c f ⁅x, g⁆ =
      ⁅x, su2ClebschGordanTensor K a b c f g⁆ :=
  (SU2Rep.isEquivariantTensor_iff_tensorBilin _).mp
    (SU2Rep.isEquivariantTensor_cast (SU2Rep.clebschGordanSU2_isEquivariant a b c)) x f g

/-- The Clebsch-Gordan tensor of SU(2) for degrees `a, b, c` is nonzero exactly when
`c = a + b - 2r` for some `r ≤ min(a, b)`. -/
theorem su2ClebschGordanTensor_ne_zero_iff (a b c : ℕ) :
    su2ClebschGordanTensor K a b c ≠ 0 ↔ SU2Rep.Admissible a b c := by
  rw [← SU2Rep.clebschGordanSU2_ne_zero_iff, su2ClebschGordanTensor, Ne,
    SU2Rep.tensorBilin_eq_zero_iff]
  constructor
  · intro h h0
    apply h
    rw [h0]
    funext i j o
    simp [SO3Rep.castTensor]
  · intro h
    exact SO3Rep.castTensor_ne_zero h

/-- The tensor product of two bilinear maps' curried form: lifting the curried form of a linear
map on `M ⊗ N` gives the map back. -/
private theorem lift_curry {R M N P : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P] (f : M ⊗[R] N →ₗ[R] P) :
    TensorProduct.lift (TensorProduct.curry f) = f :=
  TensorProduct.ext' fun _ _ => by simp

/-- Over every field `K` of characteristic zero, the transvectants `(f, g)ᵣ`, `r = 0, …, min(a, b)`,
induce a linear bijection from `Sym^a K² ⊗ Sym^b K²` onto `⊕ Sym^(a+b-2r) K²`. -/
theorem su2TensorProductDecomposition_bijective (a b : ℕ) :
    Function.Bijective (TensorProduct.lift (su2TensorProductDecomposition K a b)) := by
  rw [su2TensorProductDecomposition]
  have h := lift_curry (SU2Rep.transvectantSum K a b).toLinearMap
  rw [h]
  exact SU2Rep.bijective_transvectantSum K a b

/-- When `c = a + b - 2r` for some `r ≤ min(a, b)`, the Condon-Shortley Clebsch-Gordan tensor of
SU(2) and the rational Clebsch-Gordan tensor of SU(2) cast to `ℝ` are equivalent: each is obtained
from the other by linear maps on its three factors. -/
theorem su2CondonShortley_equivalent {a b c : ℕ} (h : SU2Rep.Admissible a b c) :
    Equivalent (condonShortley a b c)
      (SO3Rep.castTensor ℝ (clebschGordanSU2 a b c)) :=
  CondonShortley.condonShortley_equivalent h

end Maps

section Wigner

variable (K : Type*) [CommRing K]

/-- The value at a quaternion `q = a + bi + cj + dk` of the Wigner D-matrix of spin `n/2`: the
matrix whose entry `(s, t)` is the entry `(s, t)` of `su2WignerDMatrix K i n` evaluated at
`(a, b, c, d)`. -/
noncomputable def su2WignerDMatrixAt (i : K) (n : ℕ) (q : ℍ[K]) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of fun s t => eval ![q.re, q.imI, q.imJ, q.imK] (su2WignerDMatrix K i n (finProdFinEquiv (s, t)))

theorem su2WignerDMatrixAt_eq (i : K) (n : ℕ) (q : ℍ[K]) :
    su2WignerDMatrixAt K i n q = (wignerSU2Quat i n).map (aeval ![q.re, q.imI, q.imJ, q.imK]) := by
  ext s t
  simp [su2WignerDMatrixAt, su2WignerDMatrix, vecOfMatrix]

/-- For an element `i` of a commutative ring `K` with `i² = -1`, the Wigner D-matrix of spin
`n/2` is multiplicative on all quaternions over `K`: `D(qr) = D(q) D(r)`. -/
theorem su2WignerDMatrixAt_mul {i : K} (hi : i * i = -1) (n : ℕ) (q r : ℍ[K]) :
    su2WignerDMatrixAt K i n (q * r) = su2WignerDMatrixAt K i n q * su2WignerDMatrixAt K i n r := by
  simp only [su2WignerDMatrixAt_eq]
  exact aeval_wignerSU2Quat_mul hi n q r

/-- The entries of the Wigner D-matrix of spin `n/2` are homogeneous polynomials of degree `n` in
the coordinates of the quaternion. -/
theorem su2WignerDMatrix_isHomogeneous (i : K) (n : ℕ) (t : Fin ((n + 1) * (n + 1))) :
    (su2WignerDMatrix K i n t).IsHomogeneous n :=
  isHomogeneous_wignerSU2Quat i n (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2

end Wigner

end Catalogue
