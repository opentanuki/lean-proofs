import OpenTanuki.Border.Flattening
import OpenTanuki.Border.Transform
import OpenTanuki.Standard.Convolution

/-! Koszul bounds from integer certificates, and group algebras given by multiplication tables.
Restrict the first mode of an integer tensor by `e` integer linear forms. An integer `q × q`
submatrix of the Koszul flattening of the restriction with an integer right inverse up to a scale
`d` gives `q ≤ (e - 1)` times the border rank over every field in which `d` is nonzero. The
group algebra tensor of a finite group does not depend on the labelling of the group up to
border rank, and it is the cast of an integer tensor read off from a multiplication table. -/

namespace OpenTanuki

open Matrix

variable {m n k e q : ℕ}

/-- An entry of the Koszul flattening of the integer tensor `T` with its first mode restricted by
the rows of `M`. -/
def koszulRestrictedEntry (T : Tensor m n k ℤ) (M : Fin e → Fin m → ℤ) (ij : Fin e × Fin n)
    (col : (Fin e × Fin e) × Fin k) : ℤ :=
  if col.1.1 < col.1.2 then
    (if ij.1 = col.1.1 then ∑ x, M col.1.2 x * T x ij.2 col.2 else 0) -
      (if ij.1 = col.1.2 then ∑ x, M col.1.1 x * T x ij.2 col.2 else 0)
  else 0

/-- An integer right inverse, up to the scale `d`, of a `q × q` submatrix of the Koszul flattening
of a restriction of `T` to `e` linear forms gives `q ≤ (e - 1)` times the border rank of `T` over
every field in which `d` is nonzero. -/
theorem le_borderRank_of_int_koszul (F : Type) [Field F] (T : Tensor m n k ℤ)
    (M : Fin e → Fin m → ℤ) (rows : Fin q → Fin e × Fin n) (cols : Fin q → (Fin e × Fin e) × Fin k)
    (B : Fin q → Fin q → ℤ) (d : ℤ)
    (hB : ∀ x y, ∑ z, koszulRestrictedEntry T M (rows x) (cols z) * B z y = if x = y then d else 0)
    (hd : (d : F) ≠ 0) : q ≤ (e - 1) * borderRank (fun i j o => (T i j o : F)) := by
  let R : Tensor e n k ℤ := fun i j o => ∑ x, M i x * T x j o
  have hb := NaturalFlattening.koszulFirst.{0}.le_borderRank_of_int_mul_eq_smul_one (F := F) R rows
    cols (Matrix.of B) (d := d) ?_ hd
  · let TF : Tensor m n k F := fun i j o => (T i j o : F)
    let P : Matrix (Fin e) (Fin m) F := Matrix.of fun i x => (M i x : F)
    have hR : (fun i j o => (R i j o : F)) = Tensor.mapFirst P TF := by
      funext i j o
      simp [R, TF, P, Tensor.mapFirst]
    rw [hR] at hb
    have hr : borderRank (Tensor.mapFirst P TF) ≤ borderRank TF :=
      borderRank_le_iff.mpr ((borderRankLE_borderRank _).mapFirst _)
    exact hb.trans (Nat.mul_le_mul_left _ hr)
  · rw [NaturalFlattening.intMatrix_eq]
    funext x y
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.of_apply, Matrix.smul_apply,
      Matrix.one_apply]
    change (∑ z, koszulRestrictedEntry T M (rows x) (cols z) * B z y) = _
    rw [hB]
    split_ifs <;> simp

namespace Tensor

/-- The integer tensor of a multiplication table on `Fin n`. -/
def ofTable (mul : Fin n → Fin n → Fin n) : Tensor n n n ℤ :=
  fun i j o => if mul i j = o then 1 else 0

variable {R : Type*} [CommRing R]

/-- If the labelling `e` turns the group law into the table `mul`, the group algebra tensor is the
cast of the integer tensor of the table. -/
theorem groupAlgebra_eq_ofTable {G : Type*} [Mul G] [DecidableEq G] (e : G ≃ Fin n)
    (mul : Fin n → Fin n → Fin n) (h : ∀ i j, e.symm i * e.symm j = e.symm (mul i j)) :
    (groupAlgebra e : Tensor n n n R) = fun i j o => ((ofTable mul i j o : ℤ) : R) := by
  funext i j o
  simp only [groupAlgebra, twistedGroup, ofTable, h, e.symm.injective.eq_iff]
  split_ifs <;> simp

/-- Relabelling the group does not change the border rank of the group algebra tensor. -/
theorem borderRank_groupAlgebra_congr {F : Type*} [Field F] {G : Type*} [Mul G] [DecidableEq G]
    (e e' : G ≃ Fin n) :
    borderRank (groupAlgebra e' : Tensor n n n F) = borderRank (groupAlgebra e : Tensor n n n F) := by
  have key : ∀ e e' : G ≃ Fin n, borderRank (groupAlgebra e' : Tensor n n n F) ≤
      borderRank (groupAlgebra e : Tensor n n n F) := by
    intro e e'
    let σ : Fin n → Fin n := fun i => e (e'.symm i)
    let P : Matrix (Fin n) (Fin n) F := fun i i' => if σ i = i' then 1 else 0
    have h : (groupAlgebra e' : Tensor n n n F) = (groupAlgebra e).transform P P P := by
      funext i j o
      simp [Tensor.transform, Tensor.mapFirst, Tensor.mapSecond, Tensor.mapThird, P, σ,
        groupAlgebra, twistedGroup]
      rw [Finset.sum_eq_single (e (e'.symm o))]
      · simp
      · intro x _ hx
        simp [Ne.symm hx]
      · simp
    rw [h]
    exact borderRank_transform_le _ _ _ _
  exact le_antisymm (key e e') (key e' e)

end Tensor

end OpenTanuki
