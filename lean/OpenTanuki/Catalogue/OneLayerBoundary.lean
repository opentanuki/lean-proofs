import OpenTanuki.Catalogue.Schoolbook

/-! The one-layer boundary of matrix multiplication. For an `(a+1) × (b+1)` matrix and a
`(b+1) × (c+1)` matrix with entries in row-major order, the map keeps each term `x_ij y_jk` of
their product in which at least one of the indices `i`, `j`, `k` is the last one, and it scales
the term in which all three are the last ones by a constant `λ`. Its coefficients are images of
integers, and for `λ = 0` and `λ = 1` they are `0` or `1`. -/

namespace OpenTanuki

namespace Tensor

/-- The one-layer boundary of `⟨a+1, b+1, c+1⟩` with corner coefficient `lam`. -/
def oneLayerBoundary (R : Type*) [CommRing R] (a b c : ℕ) (lam : R) :
    Tensor ((a + 1) * (b + 1)) ((b + 1) * (c + 1)) ((a + 1) * (c + 1)) R := fun x y z =>
  let i := (finProdFinEquiv.symm x).1
  let j := (finProdFinEquiv.symm x).2
  let k := (finProdFinEquiv.symm y).2
  if i = (finProdFinEquiv.symm z).1 ∧ j = (finProdFinEquiv.symm y).1 ∧
      k = (finProdFinEquiv.symm z).2 then
    if (i : ℕ) < a ∧ (j : ℕ) < b ∧ (k : ℕ) < c then 0
    else if (i : ℕ) = a ∧ (j : ℕ) = b ∧ (k : ℕ) = c then lam else 1
  else 0

theorem oneLayerBoundary_eq_cast (R : Type*) [CommRing R] (a b c : ℕ) {lam : R} {lamZ : ℤ}
    (h : lam = lamZ) (x y z) :
    oneLayerBoundary R a b c lam x y z = (oneLayerBoundary ℤ a b c lamZ x y z : R) := by
  subst h
  simp only [oneLayerBoundary, apply_ite (Int.cast : ℤ → R), Int.cast_one, Int.cast_zero]

theorem oneLayerBoundary_zero_or_one (a b c : ℕ) {lam : ℤ} (hlam : lam = 0 ∨ lam = 1) (x y z) :
    oneLayerBoundary ℤ a b c lam x y z = 0 ∨ oneLayerBoundary ℤ a b c lam x y z = 1 := by
  simp only [oneLayerBoundary]
  split_ifs <;> simp [hlam]

end Tensor

end OpenTanuki
