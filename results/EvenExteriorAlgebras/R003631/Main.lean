import Catalogue.EvenExteriorAlgebras
import OpenTanuki.Bilinear.Quantities
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Catalogue.SelectionFlattening
import Mathlib.Basic.Complex.Basic

/-! Multiplication in the even exterior algebra `Λ^even(ℂ^n)` has border rank at least its
dimension `2^(n-1)`: the products with the unit `e_∅` give an identity submatrix of the first
flattening. -/

namespace EvenExteriorAlgebras.R003631
open OpenTanuki Catalogue

theorem even_inj {n a b : ℕ} (h : Blade.even n a = Blade.even n b) : a = b := by
  have h2 := congrArg (· / 2) h
  simp only [Blade.even] at h2
  split_ifs at h2 <;> omega

theorem main (n : ℕ) (h_n : 4 ≤ n) :
    (2 ^ (n - 1)) ≤ OpenTanuki.bilinearBorderRank (Catalogue.evenExteriorProduct n ℂ) := by
  have _ := h_n
  refine le_of_le_of_eq ?_ (OpenTanuki.Phase1.bilinearBorderRank_structAlg _).symm
  apply le_borderRank_of_selection_first _ (fun i => (⟨0, Nat.two_pow_pos _⟩, i))
  intro i i'
  have h0 : Blade.even n 0 = 0 := by simp [Blade.even, Blade.parity]
  by_cases hii : i = i'
  · subst hii
    simp [EvenExteriorAlgebras.tensor, h0]
  · have : Blade.even n i ≠ Blade.even n i' := fun h => hii (Fin.ext (even_inj h))
    simp [EvenExteriorAlgebras.tensor, h0, this, hii]

end EvenExteriorAlgebras.R003631