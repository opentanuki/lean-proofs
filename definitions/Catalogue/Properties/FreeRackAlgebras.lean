import Catalogue.FreeRackAlgebras
import Catalogue.Properties.FreeRacks

/-! The properties of the free rack algebras `R[FR_k]` that the record O000653 asserts, for
`k ≥ 1` and a nonzero ring `R`: neither associativity nor commutativity, since the free rack has
neither, by the transfer theorems `MagmaAlgebra.isAssociative_iff` and
`MagmaAlgebra.isCommutative_iff`, and no identity (`not_isUnital`), since the right
multiplications of the free rack are injective. -/

namespace Catalogue.FreeRackAlgebras

open OpenTanuki Structures Properties

/-- For `k ≥ 1` and a nonzero ring `R`, the free rack algebra `R[FR_k]` is not associative:
`([x][x])[x] = [(x_1, x_1²)]` and `[x]([x][x]) = [(x_1, x_1)]` for `x = (x_1, 1)`. -/
theorem not_isAssociative {k : ℕ} (hk : 0 < k) (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsAssociative (FreeRackAlgebras k R) := fun h =>
  FreeRacks.not_isAssociative hk ((MagmaAlgebra.isAssociative_iff R).1 h)

/-- For `k ≥ 1` and a nonzero ring `R`, the free rack algebra `R[FR_k]` is not commutative:
`[(x_1, 1)][(x_1, x_1)] = [(x_1, x_1)]` and `[(x_1, x_1)][(x_1, 1)] = [(x_1, x_1²)]`. -/
theorem not_isCommutative {k : ℕ} (hk : 0 < k) (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsCommutative (FreeRackAlgebras k R) := fun h =>
  FreeRacks.not_isCommutative hk ((MagmaAlgebra.isCommutative_iff R).1 h)

open FreeRacks FreeGroup in
/-- For `k ≥ 1` and a nonzero ring `R`, the free rack algebra `R[FR_k]` is not unital. Since
right multiplication in `FR_k` is injective, the coefficient of `[x ▷ y]` in `u[y]` is that of
`[x]` in `u`. For `x = (x_1, 1)` a left identity `u` would then have the coefficient `1` at `[x]`,
from `x ▷ (x_1, x_1) = (x_1, x_1)`, and `0`, from `x ▷ x = (x_1, x_1) ≠ x`. -/
theorem not_isUnital {k : ℕ} (hk : 0 < k) (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ Properties.IsUnital (FreeRackAlgebras k R) := by
  rintro ⟨u, hu⟩
  have hcoeff : ∀ x y : FreeRacks k,
      (u * MonoidAlgebra.single y 1).coeff (x * y) = u.coeff x := fun x y => by
    rw [MonoidAlgebra.coeff_mul_single_eq_coeff_mul x, mul_one]
    exact fun m _ => (mul_right_injective y).eq_iff
  set x : FreeRacks k := ⟨⟨0, hk⟩, 1⟩
  set y : FreeRacks k := ⟨⟨0, hk⟩, of ⟨0, hk⟩⟩
  have hxy : x * y = y := by
    simp only [x, y, mul_def, one_mul, inv_mul_cancel]
  have hxx : x * x = y := by
    simp only [x, y, mul_def, inv_one, mul_one, one_mul]
  have hne : y ≠ x := fun h => of_ne_one _ (congrArg FreeRacks.w h)
  have h1 := hcoeff x y
  rw [(hu _).1, hxy, MonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h1
  have h0 := hcoeff x x
  rw [(hu _).1, hxx, MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne, ← h1] at h0
  exact one_ne_zero h0.symm

end Catalogue.FreeRackAlgebras
