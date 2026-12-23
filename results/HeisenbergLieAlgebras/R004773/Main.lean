import OpenTanuki.Catalogue.StructuredMatrixProducts
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, the bracket of the Heisenberg Lie algebra `𝔥_3` has tensor rank 2.
The first flattening has a `2 × 2` minor with successive unit pivots, which bounds the border
rank below over every field, and the 2 products `[x_i, y_i]` and `[y_i, x_i]` give a decomposition. -/

namespace HeisenbergLieAlgebras.R004773

open OpenTanuki

/-- The bracket tensor of the Heisenberg Lie algebra `𝔥_{2m+1}` in the basis
`x_1, …, x_m, y_1, …, y_m, z`, whose only nonzero brackets of basis elements are `[x_i, y_i] = z`
and `[y_i, x_i] = -z`. -/
def bracketTensor {R : Type*} [CommRing R] (m : ℕ) : Tensor (2 * m + 1) (2 * m + 1) (2 * m + 1) R :=
  fun i j k =>
    if k.val = 2 * m ∧ i.val < m ∧ j.val = i.val + m then 1
    else if k.val = 2 * m ∧ j.val < m ∧ i.val = j.val + m then -1 else 0

/-- The bracket tensor over a ring is the cast of the bracket tensor over `ℤ`. -/
theorem bracketTensor_cast {R : Type*} [CommRing R] (m : ℕ) :
    (fun i j k => ((bracketTensor (R := ℤ) m i j k : ℤ) : R)) = bracketTensor m := by
  funext i j k
  simp only [bracketTensor]
  split_ifs <;> simp

/-- The first factors of the decomposition into the products `[x_i, y_i]` and `[y_i, x_i]`. -/
def decA (m : ℕ) (t : Fin (2 * m)) : Vec (2 * m + 1) ℤ := fun i => if i.val = t.val then 1 else 0

/-- The second factors of the decomposition. -/
def decB (m : ℕ) (t : Fin (2 * m)) : Vec (2 * m + 1) ℤ := fun j =>
  if (t.val < m ∧ j.val = t.val + m) ∨ (m ≤ t.val ∧ j.val + m = t.val) then 1 else 0

/-- The third factors of the decomposition. -/
def decC (m : ℕ) (t : Fin (2 * m)) : Vec (2 * m + 1) ℤ := fun k =>
  if k.val = 2 * m then (if t.val < m then 1 else -1) else 0

/-- Over every field, a decomposition of length `2m` bounds the tensor rank of the bracket of
`𝔥_{2m+1}` by `2m`, once the coefficients are checked. -/
theorem tensorRank_le (F : Type) [Field F] (m : ℕ)
    (h : ∀ i j k, bracketTensor (R := ℤ) m i j k = ∑ t, decA m t i * decB m t j * decC m t k) :
    tensorRank (bracketTensor (R := F) m) ≤ 2 * m := by
  have d := (Decomposition.mk (decA m) (decB m) (decC m) h).map (Int.castRingHom F)
  rw [show (fun i j o => (Int.castRingHom F) (bracketTensor (R := ℤ) m i j o)) =
    bracketTensor (R := F) m from bracketTensor_cast m] at d
  exact OpenTanuki.tensorRank_le d

private def rowTable : List ℕ := [0,1]

private def colTable : List (ℕ × ℕ) := [(1,2),(0,2)]

private def rows (i : Fin 2) : Fin (2 * 1 + 1) := finMod (by decide) (rowTable.getD i.val 0)

private def cols (i : Fin 2) : Fin (2 * 1 + 1) × Fin (2 * 1 + 1) :=
  let x := colTable.getD i.val (0, 0)
  (finMod (by decide) x.1, finMod (by decide) x.2)

private noncomputable abbrev entry (i j : Fin 2) : ℤ := (NaturalFlattening.flatFirst).toFun (bracketTensor (R := ℤ) 1) (rows i) (cols j)

private theorem unit : ∀ i, entry i i = 1 ∨ entry i i = -1 := by
  decide +kernel

private def dirTable : List Bool := [true,true]

private abbrev GoodDir (i : Fin 2) : Prop :=
  if dirTable.getD i.val true = true then ∀ j, i < j → entry i j = 0 else ∀ j, i < j → entry j i = 0

private theorem good0 : ∀ i : Fin 2, 0 ≤ i.val → i.val < 2 → GoodDir i := by
  decide +kernel

private theorem goodDir (i : Fin 2) : GoodDir i :=
  good0 i (by omega) (by omega)

private theorem good (i : Fin 2) :
    (∀ j, i < j → entry i j = 0) ∨ (∀ j, i < j → entry j i = 0) := by
  have h := goodDir i
  unfold GoodDir at h
  split at h
  · exact Or.inl h
  · exact Or.inr h

/-- Over every field, the bracket of `𝔥_3` has border rank at least 2. -/
theorem borderRank_ge (F : Type) [Field F] :
    2 ≤ borderRank (bracketTensor (R := F) 1) := by
  have h := NaturalFlattening.le_borderRank_of_int_sparse_pivots
    (NaturalFlattening.flatFirst) F (bracketTensor (R := ℤ) 1) rows cols unit good
  rw [bracketTensor_cast] at h
  simpa using h

/-- Over every field, the bracket of `𝔥_3` has tensor rank at most 2. -/
theorem tensorRank_le_1 (F : Type) [Field F] : tensorRank (bracketTensor (R := F) 1) ≤ 2 :=
  tensorRank_le F 1 (by decide)

/-- Over the complex numbers, the bracket of `𝔥_3` has tensor rank 2. -/
theorem main : tensorRank (bracketTensor (R := ℂ) 1) = 2 :=
  le_antisymm (tensorRank_le_1 ℂ) ((borderRank_ge ℂ).trans (borderRank_le_tensorRank _))

end HeisenbergLieAlgebras.R004773
