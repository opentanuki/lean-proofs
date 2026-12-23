import OpenTanuki.Catalogue.IntegerCertificate

/-! Structure tensors of some small Leibniz and Zinbiel algebras, given by their multiplication
tables in a fixed basis `e_1, …, e_n` (indices start at zero in Lean). Each table has integer
entries apart from one parameter, and casting the integer table gives the table over any field,
so the integer certificates of `OpenTanuki.Catalogue.IntegerCertificate` apply to them. -/

namespace OpenTanuki

namespace Tensor

variable {R : Type*} [CommRing R]

/-- The one-parametric filiform Leibniz algebra of dimension `n`, with nonzero products
`e_i e_1 = e_{i+1}` for `2 ≤ i ≤ n - 1` and `e_1 e_2 = θ e_n`. -/
def filiformLeibniz (n : ℕ) (θ : R) : Tensor n n n R := fun i j o =>
  if j.val = 0 ∧ 1 ≤ i.val ∧ o.val = i.val + 1 then 1
  else if i.val = 0 ∧ j.val = 1 ∧ o.val + 1 = n then θ else 0

/-- The Leibniz algebra `L³₄(α)`, with nonzero products `e_1 e_3 = α e_1`, `e_2 e_3 = e_2`,
`e_3 e_2 = -e_2`, and `e_3 e_3 = e_1`. -/
def leibnizL34 (α : R) : Tensor 3 3 3 R := fun i j o =>
  if i = 0 ∧ j = 2 ∧ o = 0 then α
  else if i = 1 ∧ j = 2 ∧ o = 1 then 1
  else if i = 2 ∧ j = 1 ∧ o = 1 then -1
  else if i = 2 ∧ j = 2 ∧ o = 0 then 1 else 0

/-- The Zinbiel algebra `Z⁴₄(α)`, with nonzero products `e_1 e_1 = e_3`, `e_1 e_2 = e_4`,
`e_2 e_1 = -α e_3`, and `e_2 e_2 = -e_4`. -/
def zinbielZ44 (α : R) : Tensor 4 4 4 R := fun i j o =>
  if i = 0 ∧ j = 0 ∧ o = 2 then 1
  else if i = 0 ∧ j = 1 ∧ o = 3 then 1
  else if i = 1 ∧ j = 0 ∧ o = 2 then -α
  else if i = 1 ∧ j = 1 ∧ o = 3 then -1 else 0

/-- The Zinbiel algebra `Z⁴₅(α)`, with nonzero products `e_1 e_1 = e_4`, `e_1 e_2 = α e_4`,
`e_2 e_1 = -α e_4`, `e_2 e_2 = e_4`, and `e_3 e_3 = e_4`. -/
def zinbielZ45 (α : R) : Tensor 4 4 4 R := fun i j o =>
  if i = 0 ∧ j = 0 ∧ o = 3 then 1
  else if i = 0 ∧ j = 1 ∧ o = 3 then α
  else if i = 1 ∧ j = 0 ∧ o = 3 then -α
  else if i = 1 ∧ j = 1 ∧ o = 3 then 1
  else if i = 2 ∧ j = 2 ∧ o = 3 then 1 else 0

variable (F : Type*) [Field F]

theorem filiformLeibniz_cast (n : ℕ) (θ : ℤ) :
    (fun i j o => ((filiformLeibniz (R := ℤ) n θ i j o : ℤ) : F)) = filiformLeibniz n (θ : F) := by
  funext i j o
  simp only [filiformLeibniz]
  split_ifs <;> simp

theorem leibnizL34_cast (α : ℤ) :
    (fun i j o => ((leibnizL34 (R := ℤ) α i j o : ℤ) : F)) = leibnizL34 (α : F) := by
  funext i j o
  simp only [leibnizL34]
  split_ifs <;> simp

theorem zinbielZ44_cast (α : ℤ) :
    (fun i j o => ((zinbielZ44 (R := ℤ) α i j o : ℤ) : F)) = zinbielZ44 (α : F) := by
  funext i j o
  simp only [zinbielZ44]
  split_ifs <;> simp

theorem zinbielZ45_cast (α : ℤ) :
    (fun i j o => ((zinbielZ45 (R := ℤ) α i j o : ℤ) : F)) = zinbielZ45 (α : F) := by
  funext i j o
  simp only [zinbielZ45]
  split_ifs <;> simp

end Tensor

end OpenTanuki
