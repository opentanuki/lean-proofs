import Catalogue.Support.JordanNonassociative

/-! The Jordan superalgebras of vector type over truncated polynomials and their multiplication:
O000241 (Jordan superalgebras of vector type over truncated polynomials) and M000491
(Multiplication of the Jordan superalgebras of vector type).

The superalgebra `J(Z, δ) := Z ⊕ Z x` with `Z := F[t]/(t^p)` and `δ := d/dt` is given by its
structure constants in the basis `1, t, …, t^(p-1), x, t x, …, t^(p-1) x`: the element `t^k` has
the index `k` and `t^k x` the index `p + k`, which `finProdFinEquiv` writes as the pair `(0, k)` or
`(1, k)` of `Fin 2 × Fin p`. The even part is `Z` and the odd part `Z x`. The record takes an odd
prime `p` and a field `F` of characteristic `p`; the definitions are stated for every `p` and every
field and agree with the record under these conditions. -/

namespace Catalogue

open OpenTanuki Module

namespace JordanSuperalgebrasVectorType

/-- The grading of the basis `1, …, t^(p-1), x, …, t^(p-1) x` of `J(Z, δ)`: the `t^k` are even
(`0`), and the `t^k x` are odd (`1`). -/
def parity (p : ℕ) (a : Fin (2 * p)) : ZMod 2 :=
  if (finProdFinEquiv.symm a).1 = 0 then 0 else 1

/-- The structure constants of `J(Z, δ)` for the basis elements `t^i s`, `t^j s'`, and `t^l s''`,
where `s, s', s'' ∈ {0, 1}` stand for `1` and `x`: the products `f · g := fg`,
`f · gx = gx · f := (fg) x`, and `fx · gx := δ(f) g - f δ(g)` for `f = t^i` and `g = t^j`. -/
def coeff (F : Type*) [Field F] (s s' s'' : Fin 2) (i j l : ℕ) : F :=
  if s = 0 ∧ s' = 0 then (if s'' = 0 then truncMulCoeff F i j l else 0)
  else if s ≠ s' then (if s'' = 1 then truncMulCoeff F i j l else 0)
  else if s'' = 0 then truncDerivMulCoeff F i j l - truncDerivMulCoeff F j i l
  else 0

/-- The structure constants of `J(Z, δ)` in the basis `1, …, t^(p-1), x, …, t^(p-1) x`. -/
def tensor (p : ℕ) (F : Type*) [Field F] : Tensor (2 * p) (2 * p) (2 * p) F :=
  fun a b c =>
    coeff F (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm c).1
      (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm b).2 (finProdFinEquiv.symm c).2

end JordanSuperalgebrasVectorType

/-- The Jordan superalgebra of vector type `J(Z, δ) := Z ⊕ Z x` over a field `F`, with
`Z := F[t]/(t^p)` and `δ := d/dt`: even part `Z`, odd part `Z x`, and the products `f · g := fg`,
`f · gx = gx · f := (fg) x`, and `fx · gx := δ(f) g - f δ(g)` for `f, g ∈ Z`. -/
abbrev JordanSuperalgebrasVectorType (p : ℕ) (F : Type*) [Field F] : Type _ :=
  StructAlg F (JordanSuperalgebrasVectorType.tensor p F)

/-- The basis `1, t, …, t^(p-1), x, t x, …, t^(p-1) x` of `J(Z, δ)`. -/
noncomputable def JordanSuperalgebrasVectorType.basis (p : ℕ) (F : Type*) [Field F] :
    Basis (Fin (2 * p)) F (JordanSuperalgebrasVectorType p F) :=
  StructAlg.basis

/-- The multiplication of `J(Z, δ)`, the bilinear map `(x, y) ↦ xy`. -/
noncomputable def vectorTypeJordanSuperalgebraMultiplication (p : ℕ) (F : Type*) [Field F] :
    JordanSuperalgebrasVectorType p F →ₗ[F] JordanSuperalgebrasVectorType p F →ₗ[F]
      JordanSuperalgebrasVectorType p F :=
  LinearMap.mul F (JordanSuperalgebrasVectorType p F)

end Catalogue
