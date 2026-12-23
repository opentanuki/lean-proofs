import Catalogue.Maps.TemperleyLiebAntiInvolution
import Catalogue.Maps.TemperleyLiebCommutator

/-! Checks of the Temperley-Lieb maps M000900 (anti-involution) and M000801 (commutator) against
their records. The mirror images were computed outside Lean from the record's description: the
diagrams of `TL_3` and `TL_4` were enumerated as noncrossing perfect matchings, ordered by their
Dyck words, reflected by exchanging the top point `i` with the bottom point `i'`, and located in
the basis. For `n = 3` the basis is `1, e_2, e_2 e_1, e_1 e_2, e_1`, and the reflection exchanges
`e_2 e_1` and `e_1 e_2`. -/

namespace Catalogue.Tests.TemperleyLiebMaps

open Catalogue OpenTanuki Module TemperleyLiebAlgebras

/-! The anti-involution on every basis diagram of `TL_3`. -/

example (F : Type*) [Field F] (δ : F) :
    temperleyLiebAntiInvolution 3 F δ (TemperleyLiebAlgebras.basis 3 F δ (index 3 0)) =
      TemperleyLiebAlgebras.basis 3 F δ (index 3 0) :=
  antiInvolution_basis δ _ _ (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    temperleyLiebAntiInvolution 3 F δ (TemperleyLiebAlgebras.basis 3 F δ (index 3 1)) =
      TemperleyLiebAlgebras.basis 3 F δ (index 3 1) :=
  antiInvolution_basis δ _ _ (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    temperleyLiebAntiInvolution 3 F δ (TemperleyLiebAlgebras.basis 3 F δ (index 3 2)) =
      TemperleyLiebAlgebras.basis 3 F δ (index 3 3) :=
  antiInvolution_basis δ _ _ (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    temperleyLiebAntiInvolution 3 F δ (TemperleyLiebAlgebras.basis 3 F δ (index 3 3)) =
      TemperleyLiebAlgebras.basis 3 F δ (index 3 2) :=
  antiInvolution_basis δ _ _ (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    temperleyLiebAntiInvolution 3 F δ (TemperleyLiebAlgebras.basis 3 F δ (index 3 4)) =
      TemperleyLiebAlgebras.basis 3 F δ (index 3 4) :=
  antiInvolution_basis δ _ _ (by decide) (by decide)

/-! The anti-involution on every basis diagram of `TL_4`. -/

example (F : Type*) [Field F] (δ : F) :
    temperleyLiebAntiInvolution 4 F δ (TemperleyLiebAlgebras.basis 4 F δ (index 4 0)) =
      TemperleyLiebAlgebras.basis 4 F δ (index 4 0) :=
  antiInvolution_basis δ _ _ (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    temperleyLiebAntiInvolution 4 F δ (TemperleyLiebAlgebras.basis 4 F δ (index 4 1)) =
      TemperleyLiebAlgebras.basis 4 F δ (index 4 1) :=
  antiInvolution_basis δ _ _ (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    temperleyLiebAntiInvolution 4 F δ (TemperleyLiebAlgebras.basis 4 F δ (index 4 2)) =
      TemperleyLiebAlgebras.basis 4 F δ (index 4 4) :=
  antiInvolution_basis δ _ _ (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    temperleyLiebAntiInvolution 4 F δ (TemperleyLiebAlgebras.basis 4 F δ (index 4 3)) =
      TemperleyLiebAlgebras.basis 4 F δ (index 4 9) :=
  antiInvolution_basis δ _ _ (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    temperleyLiebAntiInvolution 4 F δ (TemperleyLiebAlgebras.basis 4 F δ (index 4 4)) =
      TemperleyLiebAlgebras.basis 4 F δ (index 4 2) :=
  antiInvolution_basis δ _ _ (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    temperleyLiebAntiInvolution 4 F δ (TemperleyLiebAlgebras.basis 4 F δ (index 4 5)) =
      TemperleyLiebAlgebras.basis 4 F δ (index 4 5) :=
  antiInvolution_basis δ _ _ (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    temperleyLiebAntiInvolution 4 F δ (TemperleyLiebAlgebras.basis 4 F δ (index 4 6)) =
      TemperleyLiebAlgebras.basis 4 F δ (index 4 10) :=
  antiInvolution_basis δ _ _ (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    temperleyLiebAntiInvolution 4 F δ (TemperleyLiebAlgebras.basis 4 F δ (index 4 7)) =
      TemperleyLiebAlgebras.basis 4 F δ (index 4 7) :=
  antiInvolution_basis δ _ _ (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    temperleyLiebAntiInvolution 4 F δ (TemperleyLiebAlgebras.basis 4 F δ (index 4 8)) =
      TemperleyLiebAlgebras.basis 4 F δ (index 4 12) :=
  antiInvolution_basis δ _ _ (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    temperleyLiebAntiInvolution 4 F δ (TemperleyLiebAlgebras.basis 4 F δ (index 4 9)) =
      TemperleyLiebAlgebras.basis 4 F δ (index 4 3) :=
  antiInvolution_basis δ _ _ (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    temperleyLiebAntiInvolution 4 F δ (TemperleyLiebAlgebras.basis 4 F δ (index 4 10)) =
      TemperleyLiebAlgebras.basis 4 F δ (index 4 6) :=
  antiInvolution_basis δ _ _ (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    temperleyLiebAntiInvolution 4 F δ (TemperleyLiebAlgebras.basis 4 F δ (index 4 11)) =
      TemperleyLiebAlgebras.basis 4 F δ (index 4 11) :=
  antiInvolution_basis δ _ _ (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    temperleyLiebAntiInvolution 4 F δ (TemperleyLiebAlgebras.basis 4 F δ (index 4 12)) =
      TemperleyLiebAlgebras.basis 4 F δ (index 4 8) :=
  antiInvolution_basis δ _ _ (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    temperleyLiebAntiInvolution 4 F δ (TemperleyLiebAlgebras.basis 4 F δ (index 4 13)) =
      TemperleyLiebAlgebras.basis 4 F δ (index 4 13) :=
  antiInvolution_basis δ _ _ (by decide) (by decide)

/-! The commutator `[e_1, e_2] = e_1 e_2 - e_2 e_1` in `TL_3`, with `e_1 e_2` and `e_2 e_1` the basis
diagrams 3 and 2. -/

example (F : Type*) [Field F] (δ : F) :
    temperleyLiebCommutator 3 F δ (TemperleyLiebAlgebras.basis 3 F δ (index 3 4))
        (TemperleyLiebAlgebras.basis 3 F δ (index 3 1)) =
      TemperleyLiebAlgebras.basis 3 F δ (index 3 3) - TemperleyLiebAlgebras.basis 3 F δ (index 3 2) := by
  have h₁ := basis_mul_basis δ (n := 3) (a := 4) (b := 1) (c := 3) (κ := 0) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have h₂ := basis_mul_basis δ (n := 3) (a := 1) (b := 4) (c := 2) (κ := 0) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  simp [temperleyLiebCommutator, h₁, h₂]

/-! `TL_2` is commutative: the commutator of its two basis diagrams vanishes. -/

example (F : Type*) [Field F] (δ : F) :
    temperleyLiebCommutator 2 F δ (TemperleyLiebAlgebras.basis 2 F δ (index 2 0))
        (TemperleyLiebAlgebras.basis 2 F δ (index 2 1)) = 0 := by
  have h₁ := basis_mul_basis δ (n := 2) (a := 0) (b := 1) (c := 1) (κ := 0) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have h₂ := basis_mul_basis δ (n := 2) (a := 1) (b := 0) (c := 1) (κ := 0) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  simp [temperleyLiebCommutator, h₁, h₂]

end Catalogue.Tests.TemperleyLiebMaps
