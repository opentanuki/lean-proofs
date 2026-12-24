import Catalogue.JacobsonWittAlgebras
import Catalogue.Properties.Support.Lie

/-! Properties of the Jacobson-Witt algebras `W(n; 1)` that the record O000215 asserts, for small
`n` and `p`.

* The structure constants over a field of characteristic `p` are the images of those over
  `ZMod p` (`tensor_cast`). For `(n, p)` among `(1, 2)`, `(1, 3)`, `(1, 5)`, `(1, 7)`, and
  `(2, 2)` the constants over `ZMod p` are alternating and satisfy the Jacobi equations, checked
  by evaluation, so the bracket is a Lie bracket (`isLie_one_two`, …). The Jacobi identity for
  general `n` and `p`, and simplicity, are not proved here. -/

namespace Catalogue

open OpenTanuki Properties

namespace JacobsonWittAlgebras

/-- Over a commutative ring of characteristic `p`, the structure constants are the images of those
over `ZMod p`. -/
theorem tensor_cast (n p : ℕ) (R : Type*) [CommRing R] [CharP R p] (a b c : Fin (n * p ^ n)) :
    tensor n p R a b c = ZMod.castHom (dvd_refl p) R (tensor n p (ZMod p) a b c) := by
  simp only [tensor, part, map_sub]
  split_ifs <;> simp only [map_natCast, map_zero]

/-- Over every field of characteristic `p`, constants over `ZMod p` that are alternating and satisfy
the Jacobi equations make the bracket of `W(n; 1)` a Lie bracket. -/
theorem isLie_of_zmod (n p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [CharP F p]
    (h : (∀ a c, tensor n p (ZMod p) a a c = 0) ∧
      (∀ a b c, tensor n p (ZMod p) a b c + tensor n p (ZMod p) b a c = 0) ∧
      ∀ a b c d, ∑ m, tensor n p (ZMod p) b c m * tensor n p (ZMod p) a m d +
        ∑ m, tensor n p (ZMod p) c a m * tensor n p (ZMod p) b m d +
          ∑ m, tensor n p (ZMod p) a b m * tensor n p (ZMod p) c m d = 0) :
    IsLie (JacobsonWittAlgebras n p F) :=
  StructAlg.isLie_of_tensor (fun a c => by rw [tensor_cast n p F, h.1, map_zero])
    (fun a b c => by
      simp only [tensor_cast n p F]
      rw [← map_add, h.2.1, map_zero])
    (fun a b c d => by
      simp only [tensor_cast n p F, ← map_mul, ← map_sum, ← map_add]
      rw [h.2.2, map_zero])

/-- Over `ZMod 3`, the structure constants of `W(1; 1)` are alternating and satisfy the Jacobi
equations. -/
theorem tensor_lie_one_three :
    (∀ a c, tensor 1 3 (ZMod 3) a a c = 0) ∧
      (∀ a b c, tensor 1 3 (ZMod 3) a b c + tensor 1 3 (ZMod 3) b a c = 0) ∧
      ∀ a b c d, ∑ m, tensor 1 3 (ZMod 3) b c m * tensor 1 3 (ZMod 3) a m d +
        ∑ m, tensor 1 3 (ZMod 3) c a m * tensor 1 3 (ZMod 3) b m d +
          ∑ m, tensor 1 3 (ZMod 3) a b m * tensor 1 3 (ZMod 3) c m d = 0 := by
  decide +kernel

/-- Over `ZMod 2`, the structure constants of `W(1; 1)` are alternating and satisfy the Jacobi
equations. -/
theorem tensor_lie_one_two :
    (∀ a c, tensor 1 2 (ZMod 2) a a c = 0) ∧
      (∀ a b c, tensor 1 2 (ZMod 2) a b c + tensor 1 2 (ZMod 2) b a c = 0) ∧
      ∀ a b c d, ∑ m, tensor 1 2 (ZMod 2) b c m * tensor 1 2 (ZMod 2) a m d +
        ∑ m, tensor 1 2 (ZMod 2) c a m * tensor 1 2 (ZMod 2) b m d +
          ∑ m, tensor 1 2 (ZMod 2) a b m * tensor 1 2 (ZMod 2) c m d = 0 := by
  decide +kernel

/-- Over `ZMod 5`, the structure constants of `W(1; 1)` are alternating and satisfy the Jacobi
equations. -/
theorem tensor_lie_one_five :
    (∀ a c, tensor 1 5 (ZMod 5) a a c = 0) ∧
      (∀ a b c, tensor 1 5 (ZMod 5) a b c + tensor 1 5 (ZMod 5) b a c = 0) ∧
      ∀ a b c d, ∑ m, tensor 1 5 (ZMod 5) b c m * tensor 1 5 (ZMod 5) a m d +
        ∑ m, tensor 1 5 (ZMod 5) c a m * tensor 1 5 (ZMod 5) b m d +
          ∑ m, tensor 1 5 (ZMod 5) a b m * tensor 1 5 (ZMod 5) c m d = 0 := by
  decide +kernel

/-- Over `ZMod 2`, the structure constants of `W(2; 1)` are alternating and satisfy the Jacobi
equations. -/
theorem tensor_lie_two_two :
    (∀ a c, tensor 2 2 (ZMod 2) a a c = 0) ∧
      (∀ a b c, tensor 2 2 (ZMod 2) a b c + tensor 2 2 (ZMod 2) b a c = 0) ∧
      ∀ a b c d, ∑ m, tensor 2 2 (ZMod 2) b c m * tensor 2 2 (ZMod 2) a m d +
        ∑ m, tensor 2 2 (ZMod 2) c a m * tensor 2 2 (ZMod 2) b m d +
          ∑ m, tensor 2 2 (ZMod 2) a b m * tensor 2 2 (ZMod 2) c m d = 0 := by
  decide +kernel

/-- Over `ZMod 7`, the structure constants of `W(1; 1)` are alternating and satisfy the Jacobi
equations. -/
theorem tensor_lie_one_seven :
    (∀ a c, tensor 1 7 (ZMod 7) a a c = 0) ∧
      (∀ a b c, tensor 1 7 (ZMod 7) a b c + tensor 1 7 (ZMod 7) b a c = 0) ∧
      ∀ a b c d, ∑ m, tensor 1 7 (ZMod 7) b c m * tensor 1 7 (ZMod 7) a m d +
        ∑ m, tensor 1 7 (ZMod 7) c a m * tensor 1 7 (ZMod 7) b m d +
          ∑ m, tensor 1 7 (ZMod 7) a b m * tensor 1 7 (ZMod 7) c m d = 0 := by
  decide +kernel

/-- Over every field of characteristic `2`, the bracket of `W(1; 1)` is a Lie bracket. -/
theorem isLie_one_two [Fact (Nat.Prime 2)] (F : Type*) [Field F] [CharP F 2] :
    IsLie (JacobsonWittAlgebras 1 2 F) :=
  isLie_of_zmod 1 2 F tensor_lie_one_two

/-- Over every field of characteristic `3`, the bracket of `W(1; 1)` is a Lie bracket. -/
theorem isLie_one_three [Fact (Nat.Prime 3)] (F : Type*) [Field F] [CharP F 3] :
    IsLie (JacobsonWittAlgebras 1 3 F) :=
  isLie_of_zmod 1 3 F tensor_lie_one_three

/-- Over every field of characteristic `5`, the bracket of `W(1; 1)` is a Lie bracket. -/
theorem isLie_one_five [Fact (Nat.Prime 5)] (F : Type*) [Field F] [CharP F 5] :
    IsLie (JacobsonWittAlgebras 1 5 F) :=
  isLie_of_zmod 1 5 F tensor_lie_one_five

/-- Over every field of characteristic `7`, the bracket of `W(1; 1)` is a Lie bracket. -/
theorem isLie_one_seven [Fact (Nat.Prime 7)] (F : Type*) [Field F] [CharP F 7] :
    IsLie (JacobsonWittAlgebras 1 7 F) :=
  isLie_of_zmod 1 7 F tensor_lie_one_seven

/-- Over every field of characteristic `2`, the bracket of `W(2; 1)` is a Lie bracket. -/
theorem isLie_two_two [Fact (Nat.Prime 2)] (F : Type*) [Field F] [CharP F 2] :
    IsLie (JacobsonWittAlgebras 2 2 F) :=
  isLie_of_zmod 2 2 F tensor_lie_two_two

end JacobsonWittAlgebras

end Catalogue
