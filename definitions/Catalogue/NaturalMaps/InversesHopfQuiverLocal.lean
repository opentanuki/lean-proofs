import Catalogue.Basic
import Catalogue.ErdmannSchrollAlgebra
import Catalogue.ExteriorBosonizationHopfAlgebras
import Catalogue.FominKirillovAlgebras
import Catalogue.QuantumCompleteIntersections
import Catalogue.RadicalSquareZeroPathAlgebras
import Catalogue.SymmetricNakayamaAlgebras
import Catalogue.TaftAlgebras
import Catalogue.TruncatedUnitaryConvolutionAlgebras
import Catalogue.ZigzagAlgebras

/-! Lean definitions of the inverse maps of unital associative algebras: M003613, M003614, M003620, M003621, M003622, M003623, M003624, M003625, M003626. Each is the rational map `x ↦ x⁻¹` in the coordinates
of the basis of its algebra over a field. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module Polynomial Finset

/-- Truncated unitary convolution inverse (M003613), `x ↦ x⁻¹` in the truncated unitary convolution algebras (O000116) over a field: the
coordinates of the inverse of the generic element in the basis of the algebra, as rational
functions of its coordinates. -/
noncomputable def truncatedUnitaryConvolutionInverse (n : ℕ) (R : Type*) [Field R] :
    Fin n → StraightLine.Division.RatFun n R :=
  inverseRational (TruncatedUnitaryConvolutionAlgebras.basis n R)

/-- Quantum complete intersection inverse (M003614), `x ↦ x⁻¹` in the quantum complete intersections (O000122) over a field: the
coordinates of the inverse of the generic element in the basis of the algebra, as rational
functions of its coordinates. -/
noncomputable def quantumCompleteIntersectionInverse (n : ℕ) (K : Type*) [Field K] (q : K) :
    Fin (n * n) → StraightLine.Division.RatFun (n * n) K :=
  inverseRational (QuantumCompleteIntersections.basis n K q)

/-- Radical-square-zero path algebra inverse (M003620), `x ↦ x⁻¹` in the radical-square-zero path algebras (O000265) over a field: the
coordinates of the inverse of the generic element in the basis of the algebra, as rational
functions of its coordinates. -/
noncomputable def radicalSquareZeroPathInverse (v a : ℕ) (s t : Fin a → Fin v) (F : Type*) [Field F] :
    Fin (v + a) → StraightLine.Division.RatFun (v + a) F :=
  inverseRational (RadicalSquareZeroPathAlgebras.basis v a s t F)

/-- Symmetric Nakayama algebra inverse (M003621), `x ↦ x⁻¹` in the symmetric Nakayama algebras of truncated oriented cycles (O000268) over a field: the
coordinates of the inverse of the generic element in the basis of the algebra, as rational
functions of its coordinates. -/
noncomputable def symmetricNakayamaInverse (r m : ℕ) (F : Type*) [Field F] :
    Fin (r * (m * r + 1)) → StraightLine.Division.RatFun (r * (m * r + 1)) F :=
  inverseRational (SymmetricNakayamaAlgebras.basis r m F)

/-- Zigzag algebra inverse (M003622), `x ↦ x⁻¹` in the zigzag algebras of graphs (O000269) over a field: the
coordinates of the inverse of the generic element in the basis of the algebra, as rational
functions of its coordinates. -/
noncomputable def zigzagInverse {v : ℕ} (Γ : SimpleGraph (Fin v)) [DecidableRel Γ.Adj] (F : Type*) [Field F] :
    Fin (2 * v + 2 * #Γ.edgeFinset) → StraightLine.Division.RatFun (2 * v + 2 * #Γ.edgeFinset) F :=
  inverseRational (ZigzagAlgebras.basis Γ F)

/-- Erdmann-Schroll algebra inverse (M003623), `x ↦ x⁻¹` in the basic algebra of the Hecke algebra of S_4 at q = -1 (O000270) over a field: the
coordinates of the inverse of the generic element in the basis of the algebra, as rational
functions of its coordinates. -/
noncomputable def erdmannSchrollInverse (F : Type*) [Field F] :
    Fin 11 → StraightLine.Division.RatFun 11 F :=
  inverseRational (ErdmannSchrollAlgebra.basis F)

/-- Fomin-Kirillov algebra inverse (M003624), `x ↦ x⁻¹` in the Fomin-Kirillov algebra `E_3`
(O000273, `n = 3`) over a field: the coordinates of the inverse of the generic element in the
basis of `E_3`, of dimension 12, as rational functions of its coordinates. This defines the map for
`n = 3` only; the record also allows `n = 4` and `n = 5`, whose algebras `E_4` and `E_5` (of
dimensions 576 and 8294400) have no Lean definition. -/
noncomputable def fominKirillovInverse (F : Type*) [Field F] :
    Fin 12 → StraightLine.Division.RatFun 12 F :=
  inverseRational (FominKirillovAlgebras.basis F)

/-- Hopf algebra E(n) inverse (M003625), `x ↦ x⁻¹` in the Hopf algebras E(n) (O000277) over a field: the
coordinates of the inverse of the generic element in the basis of the algebra, as rational
functions of its coordinates. -/
noncomputable def exteriorBosonizationInverse (n : ℕ) (F : Type*) [Field F] :
    Fin (2 ^ (n + 1)) → StraightLine.Division.RatFun (2 ^ (n + 1)) F :=
  inverseRational (ExteriorBosonizationHopfAlgebras.basis n F)

/-- Taft algebra inverse (M003626), `x ↦ x⁻¹` in the Taft algebras (O000278) over a field: the
coordinates of the inverse of the generic element in the basis of the algebra, as rational
functions of its coordinates. -/
noncomputable def taftInverse (n : ℕ) (F : Type*) [Field F] (ζ : F) (hζ : IsPrimitiveRoot ζ n) :
    Fin (n * n) → StraightLine.Division.RatFun (n * n) F :=
  inverseRational (TaftAlgebras.basis n F ζ hζ)

end Catalogue
