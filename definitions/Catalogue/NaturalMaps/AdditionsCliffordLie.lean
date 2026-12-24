import Catalogue.Support.NaturalMaps
import Catalogue.ConformalGeometricAlgebra
import Catalogue.DegenerateCliffordAlgebras
import Catalogue.DiracAlgebra
import Catalogue.EvenCliffordAlgebras
import Catalogue.EvenExteriorAlgebras
import Catalogue.ExteriorAlgebras
import Catalogue.GeneralLinearLieAlgebras
import Catalogue.LorentzLieAlgebra
import Catalogue.MotorAlgebra
import Catalogue.OrthogonalLieAlgebras
import Catalogue.PauliAlgebra
import Catalogue.ProjectiveGeometricAlgebra
import Catalogue.Se3LieAlgebra
import Catalogue.Sl2LieAlgebra
import Catalogue.Sl3LieAlgebra
import Catalogue.Sl4LieAlgebra
import Catalogue.SpacetimeAlgebra
import Catalogue.SpecialLinearLieAlgebras
import Catalogue.Su2LieAlgebra
import Catalogue.Su3LieAlgebra

/-! Lean definitions of the addition maps of the exterior, Clifford, and geometric algebras and the Lie algebras of physics: M003454 (Exterior algebra addition), M003457 (Even exterior algebra addition), M003458 (Special linear Lie algebra addition), M003459 (Orthogonal Lie algebra addition), M003558 (Addition in sl₂), M003559 (Addition in sl₃), M003560 (Addition in sl₄), M003572 (General linear Lie algebra addition), M003574 (Addition in su(2)), M003575 (Addition in su(3)), M003576 (Addition in se(3)), M003577 (Addition in the Lorentz algebra), M003579 (Degenerate Clifford addition), M003580 (Even Clifford addition), M003581 (Pauli algebra addition), M003582 (Spacetime algebra addition), M003583 (Dirac algebra addition), M003584 (Projective geometric algebra addition), M003585 (Motor algebra addition), M003586 (Conformal geometric algebra addition). Each map is the polynomial
map `(x, y) ↦ x + y` in the coordinates of the basis of its algebra. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module Polynomial Finset

/-- Exterior algebra addition (M003454), `(x, y) ↦ x + y` in the exterior algebras (O000126):
output coordinate `k` is `x_k + y_k` in the basis `ExteriorAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def exteriorAlgebraAddition (n : ℕ) (R : Type*) [CommRing R] :
    Fin (2 ^ n) → MvPolynomial (Fin ((2 ^ n) + (2 ^ n))) R :=
  basisAddition (ExteriorAlgebras.basis n R)

/-- Even exterior algebra addition (M003457), `(x, y) ↦ x + y` in the even exterior algebras (O000129):
output coordinate `k` is `x_k + y_k` in the basis `EvenExteriorAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def evenExteriorAlgebraAddition (n : ℕ) (R : Type*) [CommRing R] :
    Fin (2 ^ (n - 1)) → MvPolynomial (Fin ((2 ^ (n - 1)) + (2 ^ (n - 1)))) R :=
  basisAddition (EvenExteriorAlgebras.basis n R)

/-- Special linear Lie algebra addition (M003458), `(x, y) ↦ x + y` in the special linear Lie algebras (O000200):
output coordinate `k` is `x_k + y_k` in the basis `SpecialLinearLieAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def specialLinearLieAlgebraAddition (n : ℕ) (F : Type*) [Field F] :
    Fin (n * n - 1) → MvPolynomial (Fin ((n * n - 1) + (n * n - 1))) F :=
  basisAddition (SpecialLinearLieAlgebras.basis n F)

/-- Orthogonal Lie algebra addition (M003459), `(x, y) ↦ x + y` in the orthogonal Lie algebras (O000201):
output coordinate `k` is `x_k + y_k` in the basis `OrthogonalLieAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def orthogonalLieAlgebraAddition (n : ℕ) (F : Type*) [Field F] :
    Fin (n * (n - 1) / 2) → MvPolynomial (Fin ((n * (n - 1) / 2) + (n * (n - 1) / 2))) F :=
  basisAddition (OrthogonalLieAlgebras.basis n F)

/-- Addition in sl₂ (M003558), `(x, y) ↦ x + y` in the Lie algebra sl₂ (O000300):
output coordinate `k` is `x_k + y_k` in the basis `Sl2LieAlgebra.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def additionInSl2 (F : Type*) [Field F] :
    Fin 3 → MvPolynomial (Fin (3 + 3)) F :=
  basisAddition (Sl2LieAlgebra.basis F)

/-- Addition in sl₃ (M003559), `(x, y) ↦ x + y` in the Lie algebra sl₃ (O000301):
output coordinate `k` is `x_k + y_k` in the basis `Sl3LieAlgebra.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def additionInSl3 (F : Type*) [Field F] :
    Fin 8 → MvPolynomial (Fin (8 + 8)) F :=
  basisAddition (Sl3LieAlgebra.basis F)

/-- Addition in sl₄ (M003560), `(x, y) ↦ x + y` in the Lie algebra sl₄ (O000302):
output coordinate `k` is `x_k + y_k` in the basis `Sl4LieAlgebra.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def additionInSl4 (F : Type*) [Field F] :
    Fin 15 → MvPolynomial (Fin (15 + 15)) F :=
  basisAddition (Sl4LieAlgebra.basis F)

/-- General linear Lie algebra addition (M003572), `(x, y) ↦ x + y` in the general linear Lie algebras (O000320):
output coordinate `k` is `x_k + y_k` in the basis `GeneralLinearLieAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def generalLinearLieAlgebraAddition (n : ℕ) (R : Type*) [CommRing R] :
    Fin (n * n) → MvPolynomial (Fin ((n * n) + (n * n))) R :=
  basisAddition (GeneralLinearLieAlgebras.basis n R)

/-- Addition in su(2) (M003574), `(x, y) ↦ x + y` in the Lie algebra su(2) (O000322):
output coordinate `k` is `x_k + y_k` in the basis `Su2LieAlgebra.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def additionInSu2 (F : Type*) [Field F] :
    Fin 3 → MvPolynomial (Fin (3 + 3)) F :=
  basisAddition (Su2LieAlgebra.basis F)

/-- Addition in su(3) (M003575), `(x, y) ↦ x + y` in the Lie algebra su(3) (O000323):
output coordinate `k` is `x_k + y_k` in the basis `Su3LieAlgebra.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def additionInSu3  :
    Fin 8 → MvPolynomial (Fin (8 + 8)) ℝ :=
  basisAddition Su3LieAlgebra.basis

/-- Addition in se(3) (M003576), `(x, y) ↦ x + y` in the Lie algebra se(3) (O000324):
output coordinate `k` is `x_k + y_k` in the basis `Se3LieAlgebra.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def additionInSe3 (R : Type*) [CommRing R] :
    Fin 6 → MvPolynomial (Fin (6 + 6)) R :=
  basisAddition (Se3LieAlgebra.basis R)

/-- Addition in the Lorentz algebra (M003577), `(x, y) ↦ x + y` in the Lorentz Lie algebra (O000325):
output coordinate `k` is `x_k + y_k` in the basis `LorentzLieAlgebra.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def additionInTheLorentzAlgebra (R : Type*) [CommRing R] :
    Fin 6 → MvPolynomial (Fin (6 + 6)) R :=
  basisAddition (LorentzLieAlgebra.basis R)

/-- Degenerate Clifford addition (M003579), `(x, y) ↦ x + y` in the degenerate Clifford algebras (O000340):
output coordinate `k` is `x_k + y_k` in the basis `DegenerateCliffordAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def degenerateCliffordAddition (p q r : ℕ) (R : Type*) [CommRing R] :
    Fin (2 ^ (p + q + r)) → MvPolynomial (Fin ((2 ^ (p + q + r)) + (2 ^ (p + q + r)))) R :=
  basisAddition (DegenerateCliffordAlgebras.basis p q r R)

/-- Even Clifford addition (M003580), `(x, y) ↦ x + y` in the even Clifford algebras (O000341):
output coordinate `k` is `x_k + y_k` in the basis `EvenCliffordAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def evenCliffordAddition (p q r : ℕ) (R : Type*) [CommRing R] :
    Fin (2 ^ (p + q + r - 1)) → MvPolynomial (Fin ((2 ^ (p + q + r - 1)) + (2 ^ (p + q + r - 1)))) R :=
  basisAddition (EvenCliffordAlgebras.basis p q r R)

/-- Pauli algebra addition (M003581), `(x, y) ↦ x + y` in the Pauli algebra (O000342):
output coordinate `k` is `x_k + y_k` in the basis `PauliAlgebra.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def pauliAlgebraAddition (R : Type*) [CommRing R] :
    Fin 8 → MvPolynomial (Fin (8 + 8)) R :=
  basisAddition (PauliAlgebra.basis R)

/-- Spacetime algebra addition (M003582), `(x, y) ↦ x + y` in the spacetime algebra (O000343):
output coordinate `k` is `x_k + y_k` in the basis `SpacetimeAlgebra.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def spacetimeAlgebraAddition (R : Type*) [CommRing R] :
    Fin 16 → MvPolynomial (Fin (16 + 16)) R :=
  basisAddition (SpacetimeAlgebra.basis R)

/-- Dirac algebra addition (M003583), `(x, y) ↦ x + y` in the Dirac algebra (O000344):
output coordinate `k` is `x_k + y_k` in the basis `DiracAlgebra.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def diracAlgebraAddition (R : Type*) [CommRing R] :
    Fin 16 → MvPolynomial (Fin (16 + 16)) R :=
  basisAddition (DiracAlgebra.basis R)

/-- Projective geometric algebra addition (M003584), `(x, y) ↦ x + y` in the projective geometric algebra (O000345):
output coordinate `k` is `x_k + y_k` in the basis `ProjectiveGeometricAlgebra.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def projectiveGeometricAlgebraAddition (R : Type*) [CommRing R] :
    Fin 16 → MvPolynomial (Fin (16 + 16)) R :=
  basisAddition (ProjectiveGeometricAlgebra.basis R)

/-- Motor algebra addition (M003585), `(x, y) ↦ x + y` in the motor algebra (O000346):
output coordinate `k` is `x_k + y_k` in the basis `MotorAlgebra.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def motorAlgebraAddition (R : Type*) [CommRing R] :
    Fin 8 → MvPolynomial (Fin (8 + 8)) R :=
  basisAddition (MotorAlgebra.basis R)

/-- Conformal geometric algebra addition (M003586), `(x, y) ↦ x + y` in the conformal geometric algebra (O000347):
output coordinate `k` is `x_k + y_k` in the basis `ConformalGeometricAlgebra.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def conformalGeometricAlgebraAddition (R : Type*) [CommRing R] :
    Fin 32 → MvPolynomial (Fin (32 + 32)) R :=
  basisAddition (ConformalGeometricAlgebra.basis R)

end Catalogue
