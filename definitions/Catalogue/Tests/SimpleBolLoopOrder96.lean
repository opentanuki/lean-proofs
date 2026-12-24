import Catalogue.SimpleBolLoopOrder96Algebra

/-! Checks of the definitions of the simple Bol loop of order 96 and its algebra against the records
O000614, O000615, and the maps M002237 to M002242. The product of the loop is checked against its
construction from the permutation group `G`: for the elements numbered `i` and `j`, the permutation
`π_i π_j π_k⁻¹` with `k` the number of their product lies in the stabilizer `H`. The other checks are
the exponent two, the right Bol identity, and the failures of flexibility, of the left Bol identity,
and of commutativity, all computed outside Lean, and the products of the algebra on basis elements. -/

namespace Catalogue.Tests.SimpleBolLoopOrder96

open Catalogue OpenTanuki Structures SimpleBolLoopOrder96

/-- The composite of permutations of `{1, …, 40}` given by image lists, the first applied first. -/
def compose (p q : List ℕ) : List ℕ := (List.range 40).map fun x => q.getD (p.getD x 0 - 1) 0

/-- The inverse of a permutation of `{1, …, 40}` given by its image list. -/
def inverse (p : List ℕ) : List ℕ := (List.range 40).map fun y => p.idxOf (y + 1) + 1

/-- The element numbered `i`. -/
def x (i : Fin 96) : SimpleBolLoopOrder96 := SimpleBolLoopOrder96.equiv.symm i

/-- The coset rule for the elements numbered `i` and `j`: `π_i π_j π_k⁻¹ ∈ H` for the number `k` of
their product. -/
def cosetRule (i j : Fin 96) : Bool :=
  stabilizer.contains (compose (compose (permutations.getD i []) (permutations.getD j []))
    (inverse (permutations.getD (SimpleBolLoopOrder96.equiv (x i * x j)) [])))

/-! The product `x ∘ y` is the element of `K` in the coset `Hxy`, checked for three pairs. -/

example : cosetRule 17 40 = true := by
  decide +kernel

example : cosetRule 50 3 = true := by
  decide +kernel

example : cosetRule 95 94 = true := by
  decide +kernel

/-! Every element has order at most two, and the right Bol identity holds for `x` the element
numbered `1` and all `y` and `z`. -/

example : ∀ a : SimpleBolLoopOrder96, a * a = 1 := by
  decide +kernel

example : (List.finRange 96).all (fun j => (List.finRange 96).all fun k =>
    ((x k * x 1) * x j) * x 1 = x k * ((x 1 * x j) * x 1)) = true := by
  decide +kernel

/-! The loop is not flexible, not left Bol, and not commutative. -/

example : x 1 * (x 32 * x 1) ≠ (x 1 * x 32) * x 1 := by
  decide +kernel

example : x 1 * (x 0 * (x 1 * x 32)) ≠
    (x 1 * (x 0 * x 1)) * x 32 := by
  decide +kernel

example : x 1 * x 28 ≠ x 28 * x 1 := by
  decide +kernel

/-- The first eight rows of the product table of the loop, computed with GAP from the coset rule. -/
def T : List (List ℕ) :=
  [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95],
   [1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14, 19, 18, 17, 16, 23, 22, 21, 20, 27, 26, 25, 24, 36, 37, 38, 39, 70, 65, 71, 64, 28, 29, 30, 31, 66, 69, 67, 68, 47, 46, 45, 44, 91, 88, 92, 95, 94, 93, 89, 90, 61, 60, 63, 62, 57, 56, 59, 58, 33, 35, 42, 40, 41, 43, 34, 32, 78, 79, 76, 77, 74, 75, 72, 73, 85, 84, 87, 86, 81, 80, 83, 82, 55, 48, 49, 54, 52, 51, 50, 53],
   [2, 3, 0, 1, 6, 7, 4, 5, 10, 11, 8, 9, 14, 15, 12, 13, 61, 62, 60, 63, 24, 25, 26, 27, 20, 21, 22, 23, 38, 39, 36, 37, 35, 34, 33, 32, 30, 31, 28, 29, 43, 42, 41, 40, 59, 56, 58, 57, 51, 50, 49, 48, 55, 54, 53, 52, 47, 45, 44, 46, 16, 18, 19, 17, 66, 67, 64, 65, 70, 71, 68, 69, 84, 83, 80, 87, 85, 82, 81, 86, 79, 75, 72, 76, 77, 73, 74, 78, 92, 93, 94, 95, 88, 89, 90, 91],
   [3, 2, 1, 0, 7, 6, 5, 4, 11, 10, 9, 8, 15, 14, 13, 12, 63, 60, 62, 61, 27, 26, 25, 24, 23, 22, 21, 20, 30, 31, 28, 29, 64, 71, 65, 70, 38, 39, 36, 37, 68, 67, 69, 66, 57, 58, 56, 59, 95, 92, 88, 91, 90, 89, 93, 94, 18, 16, 17, 19, 45, 47, 46, 44, 42, 40, 33, 35, 34, 32, 41, 43, 81, 86, 85, 82, 80, 87, 84, 83, 73, 77, 78, 74, 75, 79, 76, 72, 52, 51, 50, 53, 55, 48, 49, 54],
   [4, 5, 6, 7, 0, 1, 2, 3, 12, 13, 14, 15, 8, 9, 10, 11, 18, 19, 16, 17, 22, 23, 20, 21, 26, 27, 24, 25, 37, 36, 39, 38, 65, 70, 64, 71, 29, 28, 31, 30, 69, 66, 68, 67, 46, 47, 44, 45, 49, 48, 51, 50, 53, 52, 55, 54, 57, 56, 59, 58, 61, 60, 63, 62, 40, 42, 35, 33, 32, 34, 43, 41, 86, 81, 82, 85, 87, 80, 83, 84, 75, 79, 76, 72, 73, 77, 78, 74, 93, 92, 95, 94, 89, 88, 91, 90],
   [5, 4, 7, 6, 1, 0, 3, 2, 13, 12, 15, 14, 9, 8, 11, 10, 17, 16, 19, 18, 21, 20, 23, 22, 25, 24, 27, 26, 29, 28, 31, 30, 33, 32, 35, 34, 37, 36, 39, 38, 41, 40, 43, 42, 45, 44, 47, 46, 88, 91, 95, 92, 93, 94, 90, 89, 60, 61, 62, 63, 56, 57, 58, 59, 67, 66, 65, 64, 71, 70, 69, 68, 83, 84, 87, 80, 82, 85, 86, 81, 77, 73, 74, 78, 79, 75, 72, 76, 51, 52, 53, 50, 48, 55, 54, 49],
   [6, 7, 4, 5, 2, 3, 0, 1, 14, 15, 12, 13, 10, 11, 8, 9, 60, 63, 61, 62, 26, 27, 24, 25, 22, 23, 20, 21, 31, 30, 29, 28, 71, 64, 70, 65, 39, 38, 37, 36, 67, 68, 66, 69, 58, 57, 59, 56, 50, 51, 48, 49, 54, 55, 52, 53, 45, 47, 46, 44, 18, 16, 17, 19, 35, 33, 40, 42, 43, 41, 32, 34, 79, 78, 77, 76, 75, 74, 73, 72, 81, 80, 83, 82, 85, 84, 87, 86, 89, 88, 91, 90, 93, 92, 95, 94],
   [7, 6, 5, 4, 3, 2, 1, 0, 15, 14, 13, 12, 11, 10, 9, 8, 62, 61, 63, 60, 25, 24, 27, 26, 21, 20, 23, 22, 39, 38, 37, 36, 34, 35, 32, 33, 31, 30, 29, 28, 42, 43, 40, 41, 56, 59, 57, 58, 92, 95, 91, 88, 89, 90, 94, 93, 16, 18, 19, 17, 47, 45, 44, 46, 65, 64, 67, 66, 69, 68, 71, 70, 73, 72, 75, 74, 77, 76, 79, 78, 84, 85, 86, 87, 80, 81, 82, 83, 48, 55, 54, 49, 51, 52, 53, 50]]

/-- The first eight rows of the left division table of the loop. -/
def LD : List (List ℕ) :=
  [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95],
   [1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14, 19, 18, 17, 16, 23, 22, 21, 20, 27, 26, 25, 24, 36, 37, 38, 39, 71, 64, 70, 65, 28, 29, 30, 31, 67, 68, 66, 69, 47, 46, 45, 44, 89, 90, 94, 93, 92, 95, 91, 88, 61, 60, 63, 62, 57, 56, 59, 58, 35, 33, 40, 42, 43, 41, 32, 34, 78, 79, 76, 77, 74, 75, 72, 73, 85, 84, 87, 86, 81, 80, 83, 82, 49, 54, 55, 48, 50, 53, 52, 51],
   [2, 3, 0, 1, 6, 7, 4, 5, 10, 11, 8, 9, 14, 15, 12, 13, 60, 63, 61, 62, 24, 25, 26, 27, 20, 21, 22, 23, 38, 39, 36, 37, 35, 34, 33, 32, 30, 31, 28, 29, 43, 42, 41, 40, 58, 57, 59, 56, 51, 50, 49, 48, 55, 54, 53, 52, 45, 47, 46, 44, 18, 16, 17, 19, 66, 67, 64, 65, 70, 71, 68, 69, 82, 85, 86, 81, 83, 84, 87, 80, 74, 78, 77, 73, 72, 76, 79, 75, 92, 93, 94, 95, 88, 89, 90, 91],
   [3, 2, 1, 0, 7, 6, 5, 4, 11, 10, 9, 8, 15, 14, 13, 12, 57, 58, 56, 59, 27, 26, 25, 24, 23, 22, 21, 20, 30, 31, 28, 29, 69, 66, 68, 67, 38, 39, 36, 37, 65, 70, 64, 71, 63, 60, 62, 61, 93, 94, 90, 89, 88, 91, 95, 92, 46, 44, 45, 47, 17, 19, 18, 16, 32, 34, 43, 41, 40, 42, 35, 33, 87, 80, 83, 84, 86, 81, 82, 85, 76, 72, 75, 79, 78, 74, 73, 77, 50, 53, 52, 51, 49, 54, 55, 48],
   [4, 5, 6, 7, 0, 1, 2, 3, 12, 13, 14, 15, 8, 9, 10, 11, 18, 19, 16, 17, 22, 23, 20, 21, 26, 27, 24, 25, 37, 36, 39, 38, 68, 67, 69, 66, 29, 28, 31, 30, 64, 71, 65, 70, 46, 47, 44, 45, 49, 48, 51, 50, 53, 52, 55, 54, 57, 56, 59, 58, 61, 60, 63, 62, 34, 32, 41, 43, 42, 40, 33, 35, 83, 84, 87, 80, 82, 85, 86, 81, 77, 73, 74, 78, 79, 75, 72, 76, 93, 92, 95, 94, 89, 88, 91, 90],
   [5, 4, 7, 6, 1, 0, 3, 2, 13, 12, 15, 14, 9, 8, 11, 10, 17, 16, 19, 18, 21, 20, 23, 22, 25, 24, 27, 26, 29, 28, 31, 30, 33, 32, 35, 34, 37, 36, 39, 38, 41, 40, 43, 42, 45, 44, 47, 46, 92, 95, 91, 88, 89, 90, 94, 93, 60, 61, 62, 63, 56, 57, 58, 59, 67, 66, 65, 64, 71, 70, 69, 68, 86, 81, 82, 85, 87, 80, 83, 84, 75, 79, 76, 72, 73, 77, 78, 74, 48, 55, 54, 49, 51, 52, 53, 50],
   [6, 7, 4, 5, 2, 3, 0, 1, 14, 15, 12, 13, 10, 11, 8, 9, 61, 62, 60, 63, 26, 27, 24, 25, 22, 23, 20, 21, 31, 30, 29, 28, 70, 65, 71, 64, 39, 38, 37, 36, 66, 69, 67, 68, 59, 56, 58, 57, 50, 51, 48, 49, 54, 55, 52, 53, 47, 45, 44, 46, 16, 18, 19, 17, 33, 35, 42, 40, 41, 43, 34, 32, 79, 78, 77, 76, 75, 74, 73, 72, 81, 80, 83, 82, 85, 84, 87, 86, 89, 88, 91, 90, 93, 92, 95, 94],
   [7, 6, 5, 4, 3, 2, 1, 0, 15, 14, 13, 12, 11, 10, 9, 8, 56, 59, 57, 58, 25, 24, 27, 26, 21, 20, 23, 22, 39, 38, 37, 36, 34, 35, 32, 33, 31, 30, 29, 28, 42, 43, 40, 41, 62, 61, 63, 60, 88, 91, 95, 92, 93, 94, 90, 89, 44, 46, 47, 45, 19, 17, 16, 18, 65, 64, 67, 66, 69, 68, 71, 70, 73, 72, 75, 74, 77, 76, 79, 78, 84, 85, 86, 87, 80, 81, 82, 83, 51, 52, 53, 50, 48, 55, 54, 49]]

/-- The first eight rows of the right division table of the loop. -/
def RD : List (List ℕ) :=
  [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95],
   [1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14, 19, 18, 17, 16, 23, 22, 21, 20, 27, 26, 25, 24, 36, 37, 38, 39, 70, 65, 71, 64, 28, 29, 30, 31, 66, 69, 67, 68, 47, 46, 45, 44, 91, 88, 92, 95, 94, 93, 89, 90, 61, 60, 63, 62, 57, 56, 59, 58, 33, 35, 42, 40, 41, 43, 34, 32, 78, 79, 76, 77, 74, 75, 72, 73, 85, 84, 87, 86, 81, 80, 83, 82, 55, 48, 49, 54, 52, 51, 50, 53],
   [2, 3, 0, 1, 6, 7, 4, 5, 10, 11, 8, 9, 14, 15, 12, 13, 61, 62, 60, 63, 24, 25, 26, 27, 20, 21, 22, 23, 38, 39, 36, 37, 35, 34, 33, 32, 30, 31, 28, 29, 43, 42, 41, 40, 59, 56, 58, 57, 51, 50, 49, 48, 55, 54, 53, 52, 47, 45, 44, 46, 16, 18, 19, 17, 66, 67, 64, 65, 70, 71, 68, 69, 84, 83, 80, 87, 85, 82, 81, 86, 79, 75, 72, 76, 77, 73, 74, 78, 92, 93, 94, 95, 88, 89, 90, 91],
   [3, 2, 1, 0, 7, 6, 5, 4, 11, 10, 9, 8, 15, 14, 13, 12, 63, 60, 62, 61, 27, 26, 25, 24, 23, 22, 21, 20, 30, 31, 28, 29, 64, 71, 65, 70, 38, 39, 36, 37, 68, 67, 69, 66, 57, 58, 56, 59, 95, 92, 88, 91, 90, 89, 93, 94, 18, 16, 17, 19, 45, 47, 46, 44, 42, 40, 33, 35, 34, 32, 41, 43, 81, 86, 85, 82, 80, 87, 84, 83, 73, 77, 78, 74, 75, 79, 76, 72, 52, 51, 50, 53, 55, 48, 49, 54],
   [4, 5, 6, 7, 0, 1, 2, 3, 12, 13, 14, 15, 8, 9, 10, 11, 18, 19, 16, 17, 22, 23, 20, 21, 26, 27, 24, 25, 37, 36, 39, 38, 65, 70, 64, 71, 29, 28, 31, 30, 69, 66, 68, 67, 46, 47, 44, 45, 49, 48, 51, 50, 53, 52, 55, 54, 57, 56, 59, 58, 61, 60, 63, 62, 40, 42, 35, 33, 32, 34, 43, 41, 86, 81, 82, 85, 87, 80, 83, 84, 75, 79, 76, 72, 73, 77, 78, 74, 93, 92, 95, 94, 89, 88, 91, 90],
   [5, 4, 7, 6, 1, 0, 3, 2, 13, 12, 15, 14, 9, 8, 11, 10, 17, 16, 19, 18, 21, 20, 23, 22, 25, 24, 27, 26, 29, 28, 31, 30, 33, 32, 35, 34, 37, 36, 39, 38, 41, 40, 43, 42, 45, 44, 47, 46, 88, 91, 95, 92, 93, 94, 90, 89, 60, 61, 62, 63, 56, 57, 58, 59, 67, 66, 65, 64, 71, 70, 69, 68, 83, 84, 87, 80, 82, 85, 86, 81, 77, 73, 74, 78, 79, 75, 72, 76, 51, 52, 53, 50, 48, 55, 54, 49],
   [6, 7, 4, 5, 2, 3, 0, 1, 14, 15, 12, 13, 10, 11, 8, 9, 60, 63, 61, 62, 26, 27, 24, 25, 22, 23, 20, 21, 31, 30, 29, 28, 71, 64, 70, 65, 39, 38, 37, 36, 67, 68, 66, 69, 58, 57, 59, 56, 50, 51, 48, 49, 54, 55, 52, 53, 45, 47, 46, 44, 18, 16, 17, 19, 35, 33, 40, 42, 43, 41, 32, 34, 79, 78, 77, 76, 75, 74, 73, 72, 81, 80, 83, 82, 85, 84, 87, 86, 89, 88, 91, 90, 93, 92, 95, 94],
   [7, 6, 5, 4, 3, 2, 1, 0, 15, 14, 13, 12, 11, 10, 9, 8, 62, 61, 63, 60, 25, 24, 27, 26, 21, 20, 23, 22, 39, 38, 37, 36, 34, 35, 32, 33, 31, 30, 29, 28, 42, 43, 40, 41, 56, 59, 57, 58, 92, 95, 91, 88, 89, 90, 94, 93, 16, 18, 19, 17, 47, 45, 44, 46, 65, 64, 67, 66, 69, 68, 71, 70, 73, 72, 75, 74, 77, 76, 79, 78, 84, 85, 86, 87, 80, 81, 82, 83, 48, 55, 54, 49, 51, 52, 53, 50]]

/-! The algebra of the loop. -/

/-! Products of basis elements in the first 8 rows follow the table `T`. -/

example (R : Type*) [CommRing R] : ∀ i j : Fin 96, i.val < 8 →
    SimpleBolLoopOrder96Algebra.basis R i * SimpleBolLoopOrder96Algebra.basis R j = SimpleBolLoopOrder96Algebra.basis R ⟨((T.getD i []).getD j 0) % 96, Nat.mod_lt _ (by decide)⟩ := by
  intro i j h
  rw [SimpleBolLoopOrder96Algebra.basis, MagmaAlgebra.basis_mul_basis]
  congr 1
  revert i j h
  decide +kernel

/-! The left division of the algebra on basis elements in the first 8 rows follows the
table `LD`. -/

example (R : Type*) [CommRing R] : ∀ i j : Fin 96, i.val < 8 →
    simpleBolLoopAlgebraLeftDivision R (SimpleBolLoopOrder96Algebra.basis R i) (SimpleBolLoopOrder96Algebra.basis R j) = SimpleBolLoopOrder96Algebra.basis R ⟨((LD.getD i []).getD j 0) % 96, Nat.mod_lt _ (by decide)⟩ := by
  intro i j h
  rw [simpleBolLoopAlgebraLeftDivision, quasigroupLeftDivision, SimpleBolLoopOrder96Algebra.basis, bilinearExtension_basis]
  congr 1
  revert i j h
  decide +kernel

/-! The right division of the algebra on basis elements in the first 8 rows follows the
table `RD`. -/

example (R : Type*) [CommRing R] : ∀ i j : Fin 96, i.val < 8 →
    simpleBolLoopAlgebraRightDivision R (SimpleBolLoopOrder96Algebra.basis R i) (SimpleBolLoopOrder96Algebra.basis R j) = SimpleBolLoopOrder96Algebra.basis R ⟨((RD.getD i []).getD j 0) % 96, Nat.mod_lt _ (by decide)⟩ := by
  intro i j h
  rw [simpleBolLoopAlgebraRightDivision, quasigroupRightDivision, SimpleBolLoopOrder96Algebra.basis, bilinearExtension_basis]
  congr 1
  revert i j h
  decide +kernel

/-! The commutator of the basis elements `1` and `28`. -/

example (R : Type*) [CommRing R] :
    simpleBolLoopAlgebraCommutator R (SimpleBolLoopOrder96Algebra.basis R 1) (SimpleBolLoopOrder96Algebra.basis R 28) = SimpleBolLoopOrder96Algebra.basis R 36 - SimpleBolLoopOrder96Algebra.basis R 38 := by
  rw [simpleBolLoopAlgebraCommutator, MagmaAlgebra.commutatorMap_apply, SimpleBolLoopOrder96Algebra.basis]
  simp only [MagmaAlgebra.basis_mul_basis]
  congr 2

/-! The associator of the basis elements `1`, `1`, and `32` is not zero. -/

example (R : Type*) [CommRing R] :
    simpleBolLoopAlgebraAssociator R (SimpleBolLoopOrder96Algebra.basis R 1) (SimpleBolLoopOrder96Algebra.basis R 1) (SimpleBolLoopOrder96Algebra.basis R 32) =
      SimpleBolLoopOrder96Algebra.basis R 32 - SimpleBolLoopOrder96Algebra.basis R 34 := by
  rw [simpleBolLoopAlgebraAssociator, MagmaAlgebra.associatorMap, Hypercomplex.associatorMap_apply, SimpleBolLoopOrder96Algebra.basis]
  simp only [MagmaAlgebra.basis_mul_basis]
  congr 2

end Catalogue.Tests.SimpleBolLoopOrder96
