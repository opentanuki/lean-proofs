import OpenTanuki.Structures.TableRelations

/-! The six operations obtained by rearranging the three positions of a Latin table.
Their tensors differ by the corresponding permutation of modes, preserving both ranks. -/

namespace OpenTanuki.Structures.OpTable

open Quasigroup

/-- The orders of the two inputs and the output in the equation `x * y = z`. -/
inductive Parastrophe
  | product | opposite | leftDivision | oppositeLeftDivision | rightDivision | oppositeRightDivision
  deriving DecidableEq

variable {n : ℕ}

private def parastropheProduct (t : OpTable n) (h : t.checkLatin = true) (p : Parastrophe)
    (x y : t.Carrier) : t.Carrier :=
  let _ : Quasigroup t.Carrier := t.quasigroup h
  match p with
  | .product => x * y
  | .opposite => y * x
  | .leftDivision => x ∖ₗ y
  | .oppositeLeftDivision => y ∖ₗ x
  | .rightDivision => x /ᵣ y
  | .oppositeRightDivision => y /ᵣ x

/-- Reinterpret one of the three roles as the output in a Latin table. -/
def parastrophe (t : OpTable n) (h : t.checkLatin = true) (p : Parastrophe) : OpTable n :=
  ofFn (parastropheProduct t h p)

private theorem get_parastrophe (t : OpTable n) (h : t.checkLatin = true) (p : Parastrophe)
    (i j : Fin n) : (t.parastrophe h p).get i j = (parastropheProduct t h p i j : Fin n) :=
  get_ofFn _ _ _

/-- Check a given parastrophe against another table. -/
def checkParastrophe (t u : OpTable n) (h : t.checkLatin = true) (p : Parastrophe) : Bool :=
  all fun x => all fun y => decide ((t.parastrophe h p).get x y = u.get x y)

/-- Passing the parastrophy check is equality with the table in the specified role order. -/
theorem checkParastrophe_iff (t u : OpTable n) (h : t.checkLatin = true) (p : Parastrophe) :
    t.checkParastrophe u h p = true ↔ t.parastrophe h p = u := by
  simp only [checkParastrophe, all_eq_true, decide_eq_true_eq]
  exact ⟨ext_get, fun he _ _ => he ▸ rfl⟩

/-- Permute a cubic tensor to match the corresponding parastrophe. -/
def Parastrophe.tensor {R : Type*} [CommRing R] (p : Parastrophe) (T : Tensor n n n R) :
    Tensor n n n R :=
  match p with
  | .product => T
  | .opposite => T.swap
  | .leftDivision => T.cycle.cycle.swap
  | .oppositeLeftDivision => T.cycle.cycle
  | .rightDivision => T.cycle.swap
  | .oppositeRightDivision => T.cycle

private theorem ldiv_eq_iff {Q : Type*} [Quasigroup Q] (a b c : Q) :
    a ∖ₗ b = c ↔ a * c = b :=
  ⟨fun h => h ▸ mul_ldiv a b, fun h => h ▸ ldiv_mul a c⟩

private theorem rdiv_eq_iff {Q : Type*} [Quasigroup Q] (a b c : Q) :
    a /ᵣ b = c ↔ c * b = a :=
  ⟨fun h => h ▸ rdiv_mul a b, fun h => h ▸ mul_rdiv c b⟩

/-- The tensor of a parastrophe is the original tensor with its modes in the new order. -/
theorem tableTensor_parastrophe (R : Type*) [CommRing R] (t : OpTable n)
    (h : t.checkLatin = true) (p : Parastrophe) :
    tableTensor R (t.parastrophe h p).carrierEquiv = p.tensor (tableTensor R t.carrierEquiv) := by
  let _ : Quasigroup t.Carrier := t.quasigroup h
  funext i j k
  cases p
  · change (if (t.parastrophe h .product).get i j = k then 1 else 0 : R) =
      (if t.get i j = k then 1 else 0 : R)
    rw [get_parastrophe]
    rfl
  · change (if (t.parastrophe h .opposite).get i j = k then 1 else 0 : R) =
      (if t.get j i = k then 1 else 0 : R)
    rw [get_parastrophe]
    rfl
  · change (if (t.parastrophe h .leftDivision).get i j = k then 1 else 0 : R) =
      (if t.get i k = j then 1 else 0 : R)
    rw [get_parastrophe]
    exact ite_cond_congr (propext (ldiv_eq_iff (Q := t.Carrier) i j k))
  · change (if (t.parastrophe h .oppositeLeftDivision).get i j = k then 1 else 0 : R) =
      (if t.get j k = i then 1 else 0 : R)
    rw [get_parastrophe]
    exact ite_cond_congr (propext (ldiv_eq_iff (Q := t.Carrier) j i k))
  · change (if (t.parastrophe h .rightDivision).get i j = k then 1 else 0 : R) =
      (if t.get k j = i then 1 else 0 : R)
    rw [get_parastrophe]
    exact ite_cond_congr (propext (rdiv_eq_iff (Q := t.Carrier) i j k))
  · change (if (t.parastrophe h .oppositeRightDivision).get i j = k then 1 else 0 : R) =
      (if t.get k i = j then 1 else 0 : R)
    rw [get_parastrophe]
    exact ite_cond_congr (propext (rdiv_eq_iff (Q := t.Carrier) j i k))

/-- All six role orders of a Latin table have the same tensor rank. -/
theorem tensorRank_parastrophe (R : Type*) [CommRing R] (t : OpTable n)
    (h : t.checkLatin = true) (p : Parastrophe) :
    tensorRank (tableTensor R (t.parastrophe h p).carrierEquiv) =
      tensorRank (tableTensor R t.carrierEquiv) := by
  rw [tableTensor_parastrophe]
  cases p <;> simp only [Parastrophe.tensor, tensorRank_swap, tensorRank_cycle]

/-- All six role orders of a Latin table have the same border rank over a field. -/
theorem borderRank_parastrophe (F : Type*) [Field F] (t : OpTable n)
    (h : t.checkLatin = true) (p : Parastrophe) :
    borderRank (tableTensor F (t.parastrophe h p).carrierEquiv) =
      borderRank (tableTensor F t.carrierEquiv) := by
  rw [tableTensor_parastrophe]
  cases p <;> simp only [Parastrophe.tensor, borderRank_swap, borderRank_cycle]

end OpenTanuki.Structures.OpTable
