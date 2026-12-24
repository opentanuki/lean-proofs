import Catalogue.Support.NaturalMaps
import Catalogue.BicomplexNumbers
import Catalogue.Biquaternions
import Catalogue.CayleyDicksonAlgebras
import Catalogue.CayleyDicksonLoopAlgebras
import Catalogue.DualNumbers
import Catalogue.DualQuaternions
import Catalogue.HyperDualNumbers
import Catalogue.HyperbolicQuaternions
import Catalogue.MulticomplexNumbers
import Catalogue.Octonions
import Catalogue.OctonionsCharacteristic2
import Catalogue.Pentarnions
import Catalogue.Sedenions
import Catalogue.SplitComplexNumbers
import Catalogue.SplitOctonions
import Catalogue.SplitQuaternions
import Catalogue.Trigintaduonions
import Catalogue.Trionions

/-! Lean definitions of the addition maps of the Cayley-Dickson and other hypercomplex algebras: M003420 (Octonion addition in characteristic 2), M003421 (Cayley-Dickson addition), M003422 (Cayley-Dickson loop algebra addition), M003424 (Octonion addition), M003425 (Sedenion addition), M003426 (Trigintaduonion addition), M003427 (Pentarnion addition), M003428 (Trionion addition), M003561 (Split octonion addition), M003563 (Dual number addition), M003564 (Split-complex addition), M003565 (Bicomplex addition), M003566 (Multicomplex addition), M003567 (Hyper-dual addition), M003568 (Split-quaternion addition), M003569 (Biquaternion addition), M003570 (Dual quaternion addition), M003571 (Hyperbolic quaternion addition). Each map is the polynomial
map `(x, y) ↦ x + y` in the coordinates of the basis of its algebra. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module Polynomial Finset

/-- Octonion addition in characteristic 2 (M003420), `(x, y) ↦ x + y` in the octonions in characteristic 2 (O000005):
output coordinate `k` is `x_k + y_k` in the basis `OctonionsCharacteristic2.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def octonionAdditionInCharacteristic2 (F : Type*) [Field F] [CharP F 2] :
    Fin 8 → MvPolynomial (Fin (8 + 8)) F :=
  basisAddition (OctonionsCharacteristic2.basis F)

/-- Cayley-Dickson addition (M003421), `(x, y) ↦ x + y` in the Cayley-Dickson algebras (O000006):
output coordinate `k` is `x_k + y_k` in the basis `CayleyDicksonAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def cayleyDicksonAddition (n : ℕ) (R : Type*) [CommRing R] :
    Fin (2 ^ n) → MvPolynomial (Fin ((2 ^ n) + (2 ^ n))) R :=
  basisAddition (CayleyDicksonAlgebras.basis n R)

/-- Cayley-Dickson loop algebra addition (M003422), `(x, y) ↦ x + y` in the Cayley-Dickson loop algebras (O000008):
output coordinate `k` is `x_k + y_k` in the basis `CayleyDicksonLoopAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def cayleyDicksonLoopAlgebraAddition (n : ℕ) (R : Type*) [CommRing R] :
    Fin (2 ^ (n + 1)) → MvPolynomial (Fin ((2 ^ (n + 1)) + (2 ^ (n + 1)))) R :=
  basisAddition (CayleyDicksonLoopAlgebras.basis n R)

/-- Octonion addition (M003424), `(x, y) ↦ x + y` in the octonions (O000010):
output coordinate `k` is `x_k + y_k` in the basis `Octonions.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def octonionAddition (R : Type*) [CommRing R] :
    Fin 8 → MvPolynomial (Fin (8 + 8)) R :=
  basisAddition (Octonions.basis R)

/-- Sedenion addition (M003425), `(x, y) ↦ x + y` in the sedenions (O000011):
output coordinate `k` is `x_k + y_k` in the basis `Sedenions.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def sedenionAddition (R : Type*) [CommRing R] :
    Fin 16 → MvPolynomial (Fin (16 + 16)) R :=
  basisAddition (Sedenions.basis R)

/-- Trigintaduonion addition (M003426), `(x, y) ↦ x + y` in the trigintaduonions (O000012):
output coordinate `k` is `x_k + y_k` in the basis `Trigintaduonions.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def trigintaduonionAddition (R : Type*) [CommRing R] :
    Fin 32 → MvPolynomial (Fin (32 + 32)) R :=
  basisAddition (Trigintaduonions.basis R)

/-- Pentarnion addition (M003427), `(x, y) ↦ x + y` in the pentarnions (O000013):
output coordinate `k` is `x_k + y_k` in the basis `Pentarnions.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def pentarnionAddition (R : Type*) [CommRing R] :
    Fin 5 → MvPolynomial (Fin (5 + 5)) R :=
  basisAddition (Pentarnions.basis R)

/-- Trionion addition (M003428), `(x, y) ↦ x + y` in the trionions (O000014):
output coordinate `k` is `x_k + y_k` in the basis `Trionions.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def trionionAddition (R : Type*) [CommRing R] :
    Fin 3 → MvPolynomial (Fin (3 + 3)) R :=
  basisAddition (Trionions.basis R)

/-- Split octonion addition (M003561), `(x, y) ↦ x + y` in the split octonions (O000303):
output coordinate `k` is `x_k + y_k` in the basis `SplitOctonions.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def splitOctonionAddition (R : Type*) [CommRing R] :
    Fin 8 → MvPolynomial (Fin (8 + 8)) R :=
  basisAddition (SplitOctonions.basis R)

/-- Dual number addition (M003563), `(x, y) ↦ x + y` in the dual numbers (O000305):
output coordinate `k` is `x_k + y_k` in the basis `DualNumbers.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def dualNumberAddition (R : Type*) [CommRing R] :
    Fin 2 → MvPolynomial (Fin (2 + 2)) R :=
  basisAddition (DualNumbers.basis R)

/-- Split-complex addition (M003564), `(x, y) ↦ x + y` in the split-complex numbers (O000306):
output coordinate `k` is `x_k + y_k` in the basis `SplitComplexNumbers.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def splitComplexAddition (R : Type*) [CommRing R] :
    Fin 2 → MvPolynomial (Fin (2 + 2)) R :=
  basisAddition (SplitComplexNumbers.basis R)

/-- Bicomplex addition (M003565), `(x, y) ↦ x + y` in the bicomplex numbers (O000307):
output coordinate `k` is `x_k + y_k` in the basis `BicomplexNumbers.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def bicomplexAddition (R : Type*) [CommRing R] :
    Fin 4 → MvPolynomial (Fin (4 + 4)) R :=
  basisAddition (BicomplexNumbers.basis R)

/-- Multicomplex addition (M003566), `(x, y) ↦ x + y` in the multicomplex numbers (O000308):
output coordinate `k` is `x_k + y_k` in the basis `MulticomplexNumbers.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def multicomplexAddition (n : ℕ) (R : Type*) [CommRing R] :
    Fin (2 ^ n) → MvPolynomial (Fin ((2 ^ n) + (2 ^ n))) R :=
  basisAddition (MulticomplexNumbers.basis n R)

/-- Hyper-dual addition (M003567), `(x, y) ↦ x + y` in the hyper-dual numbers (O000309):
output coordinate `k` is `x_k + y_k` in the basis `HyperDualNumbers.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def hyperDualAddition (R : Type*) [CommRing R] :
    Fin 4 → MvPolynomial (Fin (4 + 4)) R :=
  basisAddition (HyperDualNumbers.basis R)

/-- Split-quaternion addition (M003568), `(x, y) ↦ x + y` in the split quaternions (O000310):
output coordinate `k` is `x_k + y_k` in the basis `SplitQuaternions.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def splitQuaternionAddition (R : Type*) [CommRing R] :
    Fin 4 → MvPolynomial (Fin (4 + 4)) R :=
  basisAddition (SplitQuaternions.basis R)

/-- Biquaternion addition (M003569), `(x, y) ↦ x + y` in the biquaternions (O000311):
output coordinate `k` is `x_k + y_k` in the basis `Biquaternions.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def biquaternionAddition (R : Type*) [CommRing R] :
    Fin 8 → MvPolynomial (Fin (8 + 8)) R :=
  basisAddition (Biquaternions.basis R)

/-- Dual quaternion addition (M003570), `(x, y) ↦ x + y` in the dual quaternions (O000312):
output coordinate `k` is `x_k + y_k` in the basis `DualQuaternions.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def dualQuaternionAddition (R : Type*) [CommRing R] :
    Fin 8 → MvPolynomial (Fin (8 + 8)) R :=
  basisAddition (DualQuaternions.basis R)

/-- Hyperbolic quaternion addition (M003571), `(x, y) ↦ x + y` in the hyperbolic quaternions (O000313):
output coordinate `k` is `x_k + y_k` in the basis `HyperbolicQuaternions.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def hyperbolicQuaternionAddition (R : Type*) [CommRing R] :
    Fin 4 → MvPolynomial (Fin (4 + 4)) R :=
  basisAddition (HyperbolicQuaternions.basis R)

end Catalogue
