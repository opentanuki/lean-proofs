import Catalogue.Support.NaturalMaps
import Catalogue.AesField
import Catalogue.CliffordAlgebras
import Catalogue.ComplexNumbers
import Catalogue.CyclicGroupAlgebras
import Catalogue.JordanSpinFactors
import Catalogue.MatrixAlgebras
import Catalogue.So3LieAlgebra
import Catalogue.TemperleyLiebAlgebras

/-! Lean definitions of the addition maps of the first algebras of the catalogue (matrices, Clifford algebras, spin factors, Temperley-Lieb algebras, complex numbers, so(3), cyclic group algebras, and the AES field): M003429 (Matrix addition), M003455 (Clifford addition), M003490 (Jordan spin factor addition), M003515 (Temperley-Lieb algebra addition), M003562 (Complex addition), M003573 (Addition in so(3)), M003587 (Cyclic group algebra addition), M003593 (AES field addition). Each map is the polynomial
map `(x, y) ↦ x + y` in the coordinates of the basis of its algebra. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module Polynomial Finset

/-- Matrix addition (M003429), `(x, y) ↦ x + y` in the matrix algebras (O000100):
output coordinate `k` is `x_k + y_k` in the basis `MatrixAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def matrixAddition (n : ℕ) (R : Type*) [CommRing R] :
    Fin (n * n) → MvPolynomial (Fin ((n * n) + (n * n))) R :=
  basisAddition (MatrixAlgebras.basis n R)

/-- Clifford addition (M003455), `(x, y) ↦ x + y` in the Clifford algebras (O000127):
output coordinate `k` is `x_k + y_k` in the basis `CliffordAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def cliffordAddition (p q : ℕ) (R : Type*) [CommRing R] :
    Fin (2 ^ (p + q)) → MvPolynomial (Fin ((2 ^ (p + q)) + (2 ^ (p + q)))) R :=
  basisAddition (CliffordAlgebras.basis p q R)

/-- Jordan spin factor addition (M003490), `(x, y) ↦ x + y` in the Jordan spin factors (O000232):
output coordinate `k` is `x_k + y_k` in the basis `JordanSpinFactors.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def jordanSpinFactorAddition (m : ℕ) (F : Type*) [Field F] :
    Fin (m + 1) → MvPolynomial (Fin ((m + 1) + (m + 1))) F :=
  basisAddition (JordanSpinFactors.basis m F)

/-- Temperley-Lieb algebra addition (M003515), `(x, y) ↦ x + y` in the Temperley-Lieb algebras (O000257):
output coordinate `k` is `x_k + y_k` in the basis `TemperleyLiebAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def temperleyLiebAddition (n : ℕ) (F : Type*) [Field F] (δ : F) :
    Fin (catalan n) → MvPolynomial (Fin ((catalan n) + (catalan n))) F :=
  basisAddition (TemperleyLiebAlgebras.basis n F δ)

/-- Complex addition (M003562), `(x, y) ↦ x + y` in the complex numbers (O000304):
output coordinate `k` is `x_k + y_k` in the basis `ComplexNumbers.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def complexAddition (R : Type*) [CommRing R] :
    Fin 2 → MvPolynomial (Fin (2 + 2)) R :=
  basisAddition (ComplexNumbers.basis R)

/-- Addition in so(3) (M003573), `(x, y) ↦ x + y` in the Lie algebra so(3) (O000321):
output coordinate `k` is `x_k + y_k` in the basis `So3LieAlgebra.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def additionInSo3 (R : Type*) [CommRing R] :
    Fin 3 → MvPolynomial (Fin (3 + 3)) R :=
  basisAddition (So3LieAlgebra.basis R)

/-- Cyclic group algebra addition (M003587), `(x, y) ↦ x + y` in the cyclic group algebras (O000355):
output coordinate `k` is `x_k + y_k` in the basis `CyclicGroupAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def cyclicGroupAlgebraAddition (n : ℕ) (R : Type*) [CommRing R] :
    Fin n → MvPolynomial (Fin (n + n)) R :=
  basisAddition (CyclicGroupAlgebras.basis n R)

/-- AES field addition (M003593), `(x, y) ↦ x + y` in the AES field (O000375):
output coordinate `k` is `x_k + y_k` in the basis `AesField.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def aesFieldAddition  :
    Fin 8 → MvPolynomial (Fin (8 + 8)) (ZMod 2) :=
  basisAddition AesField.basis

end Catalogue
