import Catalogue.TruncatedSkewPolynomialAlgebras
import Mathlib.Algebra.Field.ZMod

/-! Checks of the truncated skew polynomial definitions against the records O000123, M000323,
M000683, and M000684, for `K = ZMod 2`, `g = X^2 + X + 1` (so that `L` is the field with four
elements and `y^2 = y + 1`), and `n = 2`, with the basis `1, y, x, yx` (indices `0, 1, 2, 3`). By the
record's rule `xa = σ(a)x` with `σ(a) = a^2`, `x · y = y^2 x = yx + x`, while `y · y = y + 1`; and for
the field with nine elements and `n = 3`, where `σ^2`, the truncation, and the three maps are
checked. -/

namespace Catalogue.Tests.TruncatedSkewPolynomialAlgebras

open Catalogue OpenTanuki Module Polynomial TruncatedSkewPolynomialAlgebras HopfQuiverLocal

/-- The polynomial `X^2 + X + 1` over `ZMod 2`. -/
private noncomputable def g : (ZMod 2)[X] := X ^ 2 + X + 1

private theorem hg : g.Monic := by
  unfold g; monicity!

private theorem hdeg : g.natDegree = 2 := by
  unfold g; compute_degree!

/-- The basis `1, y` of `L`. -/
private noncomputable def bL : Basis (Fin 2) (ZMod 2) (AdjoinRoot g) :=
  monicQuotientBasis g 2 (by have := degree_le_natDegree (p := g); rwa [hdeg] at this)
    (by have := hg.coeff_natDegree; rwa [hdeg] at this)

private theorem root_sq : AdjoinRoot.root g ^ 2 = AdjoinRoot.root g + 1 := by
  have h : AdjoinRoot.root g ^ 2 + AdjoinRoot.root g + 1 = 0 := by
    have := AdjoinRoot.eval₂_root g
    rwa [g, eval₂_add, eval₂_add, eval₂_X_pow, eval₂_X, eval₂_one] at this
  have h2 : (2 : AdjoinRoot g) = 0 := by
    have : (2 : AdjoinRoot g) = AdjoinRoot.of g 2 := by rw [map_ofNat]
    rw [this, show (2 : ZMod 2) = 0 from rfl, map_zero]
  linear_combination h - (AdjoinRoot.root g + 1) * h2

private theorem bL_apply (i : Fin 2) : bL i = AdjoinRoot.root g ^ (i : ℕ) :=
  monicQuotientBasis_apply _ _ _ _ i

private theorem card_zmod2 : Fintype.card (ZMod 2) = 2 := ZMod.card 2

private theorem he : ∀ k : Fin (2 * 2), indexEquiv 2 2 k =
    (⟨(k : ℕ) / 2, by omega⟩, ⟨(k : ℕ) % 2, by omega⟩) := by
  decide

/-- `x · y = yx + x`: the product of the basis elements with indices `2` and `1`. -/
example : ∀ k, TruncatedSkewPolynomialAlgebras.tensor 2 2 (ZMod 2) g hg hdeg 2 1 k =
    if k = 2 ∨ k = 3 then 1 else 0 := by
  have hr : AdjoinRoot.root g ^ 2 = bL 0 + bL 1 := by
    rw [bL_apply, bL_apply, root_sq, add_comm]
    simp
  intro k
  fin_cases k <;> simp only [TruncatedSkewPolynomialAlgebras.tensor, he] <;>
    norm_num <;> rw [show monicQuotientBasis g 2 _ _ = bL from rfl, hr, map_add, bL.repr_self,
      bL.repr_self] <;> simp

/-- `y · y = y + 1`. -/
example : ∀ k, TruncatedSkewPolynomialAlgebras.tensor 2 2 (ZMod 2) g hg hdeg 1 1 k =
    if k = 0 ∨ k = 1 then 1 else 0 := by
  have hr : AdjoinRoot.root g * AdjoinRoot.root g = bL 0 + bL 1 := by
    rw [bL_apply, bL_apply, ← pow_two, root_sq, add_comm]
    simp
  intro k
  fin_cases k <;> simp only [TruncatedSkewPolynomialAlgebras.tensor, he] <;>
    norm_num <;> rw [show monicQuotientBasis g 2 _ _ = bL from rfl, hr, map_add, bL.repr_self,
      bL.repr_self] <;> simp

/-! The field with nine elements: `K = ZMod 3`, `g = X^2 + 1` (so that `y^2 = -1` and `σ(y) = y^3 = -y`), and
`n = 3`, with the basis `1, y, x, yx, x^2, yx^2` (indices `0` to `5`). Here `q = 3`, `σ^2(y) = y^9 = y`
enters through `x^2 · y`, and the truncation through `x · x^2`; the multiplication, the commutator
`[x, y] = -2yx = yx`, and the square `(y + x)^2 = y^2 + yx + xy + x^2 = -1 + x^2` are computed from
these products. -/

namespace F9

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- The polynomial `X^2 + 1` over `ZMod 3`. -/
private noncomputable def g : (ZMod 3)[X] := X ^ 2 + 1

private theorem hg : g.Monic := by
  unfold g; monicity!

private theorem hdeg : g.natDegree = 2 := by
  unfold g; compute_degree!

/-- The basis `1, y` of `L`. -/
private noncomputable def bL : Basis (Fin 2) (ZMod 3) (AdjoinRoot g) :=
  monicQuotientBasis g 2 (by have := degree_le_natDegree (p := g); rwa [hdeg] at this)
    (by have := hg.coeff_natDegree; rwa [hdeg] at this)

private theorem root_sq : AdjoinRoot.root g ^ 2 = -1 := by
  have h : AdjoinRoot.root g ^ 2 + 1 = 0 := by
    have := AdjoinRoot.eval₂_root g
    rwa [g, eval₂_add, eval₂_X_pow, eval₂_one] at this
  linear_combination h

private theorem bL_apply (i : Fin 2) : bL i = AdjoinRoot.root g ^ (i : ℕ) :=
  monicQuotientBasis_apply _ _ _ _ i

private theorem he : ∀ k : Fin (2 * 3), indexEquiv 2 3 k =
    (⟨(k : ℕ) / 2, by omega⟩, ⟨(k : ℕ) % 2, by omega⟩) := by
  decide

/-- The structure constants with `q = 3`, `m = 2`, `n = 3`. -/
private theorem tensor_apply (u v w : Fin (2 * 3)) : TruncatedSkewPolynomialAlgebras.tensor 2 3 (ZMod 3) g hg hdeg u v w =
    if (u : ℕ) / 2 + (v : ℕ) / 2 = (w : ℕ) / 2 then
      bL.repr (AdjoinRoot.root g ^ ((u : ℕ) % 2) * (AdjoinRoot.root g ^ ((v : ℕ) % 2)) ^ (3 ^ ((u : ℕ) / 2)))
        ⟨(w : ℕ) % 2, by omega⟩
    else 0 := by
  simp only [TruncatedSkewPolynomialAlgebras.tensor, he, ZMod.card]
  rfl

/-- `x · y = σ(y) x = y^3 x = -yx`. -/
private theorem xy : ∀ k, TruncatedSkewPolynomialAlgebras.tensor 2 3 (ZMod 3) g hg hdeg 2 1 k =
    if k = 3 then -1 else 0 := by
  have h : AdjoinRoot.root g ^ 3 = -bL 1 := by
    rw [bL_apply, pow_succ, root_sq]; simp
  intro k
  fin_cases k <;> simp [tensor_apply, h]

/-- `x^2 · y = σ^2(y) x^2 = y^9 x^2 = yx^2`. -/
private theorem x2y : ∀ k, TruncatedSkewPolynomialAlgebras.tensor 2 3 (ZMod 3) g hg hdeg 4 1 k =
    if k = 5 then 1 else 0 := by
  have h : AdjoinRoot.root g ^ 9 = bL 1 := by
    rw [bL_apply, show 9 = 2 * 4 + 1 from rfl, pow_succ, pow_mul, root_sq]; norm_num
  intro k
  fin_cases k <;> simp [tensor_apply, h]

/-- `x · x^2 = 0`, by the truncation at `x^3`. -/
private theorem x_x2 : ∀ k, TruncatedSkewPolynomialAlgebras.tensor 2 3 (ZMod 3) g hg hdeg 2 4 k = 0 := by
  intro k
  fin_cases k <;> simp [tensor_apply]

/-- `y · y = -1`. -/
private theorem yy : ∀ k, TruncatedSkewPolynomialAlgebras.tensor 2 3 (ZMod 3) g hg hdeg 1 1 k =
    if k = 0 then -1 else 0 := by
  have h : AdjoinRoot.root g * AdjoinRoot.root g = -bL 0 := by
    rw [bL_apply, ← pow_two, root_sq]; simp
  intro k
  fin_cases k <;> simp [tensor_apply, h]

/-- `y · x = yx`. -/
private theorem yx : ∀ k, TruncatedSkewPolynomialAlgebras.tensor 2 3 (ZMod 3) g hg hdeg 1 2 k =
    if k = 3 then 1 else 0 := by
  have h : AdjoinRoot.root g = bL 1 := by rw [bL_apply]; simp
  intro k
  fin_cases k <;> simp [tensor_apply, h]

/-- `x · x = x^2`. -/
private theorem xx : ∀ k, TruncatedSkewPolynomialAlgebras.tensor 2 3 (ZMod 3) g hg hdeg 2 2 k =
    if k = 4 then 1 else 0 := by
  have h : bL.repr 1 = Finsupp.single 0 1 := by
    rw [show (1 : AdjoinRoot g) = bL 0 by rw [bL_apply]; simp, bL.repr_self]
  intro k
  fin_cases k <;> simp [tensor_apply, h]

example : ∀ k, (TruncatedSkewPolynomialAlgebras.basis 2 3 (ZMod 3) g hg hdeg).repr
    (truncatedSkewPolynomialMultiplication 2 3 (ZMod 3) g hg hdeg
      (TruncatedSkewPolynomialAlgebras.basis 2 3 (ZMod 3) g hg hdeg 2)
      (TruncatedSkewPolynomialAlgebras.basis 2 3 (ZMod 3) g hg hdeg 1)) k = if k = 3 then -1 else 0 := by
  intro k
  rw [truncatedSkewPolynomialMultiplication, LinearMap.mul_apply', TruncatedSkewPolynomialAlgebras.basis,
    StructAlg.basis_repr, StructAlg.basis_mul_basis_apply, xy]

example : ∀ k, (TruncatedSkewPolynomialAlgebras.basis 2 3 (ZMod 3) g hg hdeg).repr
    (truncatedSkewPolynomialCommutator 2 3 (ZMod 3) g hg hdeg
      (TruncatedSkewPolynomialAlgebras.basis 2 3 (ZMod 3) g hg hdeg 2)
      (TruncatedSkewPolynomialAlgebras.basis 2 3 (ZMod 3) g hg hdeg 1)) k = if k = 3 then 1 else 0 := by
  intro k
  rw [truncatedSkewPolynomialCommutator, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.mul_apply',
    LinearMap.flip_apply, LinearMap.mul_apply', map_sub, Finsupp.sub_apply, TruncatedSkewPolynomialAlgebras.basis,
    StructAlg.basis_repr, StructAlg.basis_repr, StructAlg.basis_mul_basis_apply, StructAlg.basis_mul_basis_apply,
    xy, yx]
  revert k
  decide

example : ∀ o, MvPolynomial.eval (show Fin (2 * 3) → ZMod 3 from
    TruncatedSkewPolynomialAlgebras.basis 2 3 (ZMod 3) g hg hdeg 1 +
      TruncatedSkewPolynomialAlgebras.basis 2 3 (ZMod 3) g hg hdeg 2)
    (truncatedSkewPolynomialSquaring 2 3 (ZMod 3) g hg hdeg o) = if o = 0 then -1 else if o = 4 then 1 else 0 := by
  intro o
  rw [truncatedSkewPolynomialSquaring, TruncatedSkewPolynomialAlgebras.basis, eval_diagonalPolynomial_structAlg,
    add_mul, mul_add, mul_add, StructAlg.add_apply, StructAlg.add_apply, StructAlg.add_apply,
    StructAlg.basis_mul_basis_apply, StructAlg.basis_mul_basis_apply, StructAlg.basis_mul_basis_apply,
    StructAlg.basis_mul_basis_apply, yy, yx, xy, xx]
  revert o
  decide

end F9

end Catalogue.Tests.TruncatedSkewPolynomialAlgebras
