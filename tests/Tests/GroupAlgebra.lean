import Catalogue.GroupAlgebras
import OpenTanuki.GroupTheory.GroupAlgebra

/-! The framework's group algebra basis and maps agree definitionally with the catalogue. -/

namespace OpenTanuki.Tests

open Structures GroupTheory

variable (G R F : Type*) [Group G] [Fintype G] [CommRing R] [Field F]
variable {n k : ℕ}

example (e : G ≃ Fin n) : MagmaAlgebra.basis R G e = Catalogue.GroupAlgebras.basis G R e := rfl

example : groupAlgebraMul G R = Catalogue.groupAlgebraMultiplication G R := rfl

example : invol (G := G) (R := R) = Catalogue.groupAlgebraInvolution G R := rfl

example : commutatorMap (G := G) (R := R) = Catalogue.groupAlgebraCommutator G R := rfl

example (d : Fin k → ℕ) (ρ : (i : Fin k) → G →* Matrix (Fin (d i)) (Fin (d i)) F) :
    fourier d ρ = flattenBlocks d ∘ₗ Catalogue.groupAlgebraFourierTransform G F k d ρ := rfl

end OpenTanuki.Tests
