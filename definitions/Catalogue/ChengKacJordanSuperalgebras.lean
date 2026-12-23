import Catalogue.Support.JordanNonassociative

/-! The Cheng-Kac Jordan superalgebras over truncated polynomials and their multiplication:
O000239 (Cheng-Kac Jordan superalgebras over truncated polynomials) and M000489 (Multiplication of
the Cheng-Kac superalgebras).

Let `Z := F[t]/(t^p)` and `δ := d/dt`. The superalgebra `JCK(Z, δ)` is free over `Z` with the
basis `1, w_1, w_2, w_3` of its even part and `x, x_1, x_2, x_3` of its odd part, numbered `0` to
`7` in this order. It is given by its structure constants in the basis `t^k b`, ordered by `b`
and then by `k`, so that `t^k b` has the index `p b + k`, which `finProdFinEquiv` writes as the
pair `(b, k)` of `Fin 8 × Fin p`. The record takes an odd prime `p` and a field `F` of
characteristic `p`; the definitions are stated for every `p` and every field and agree with the
record under these conditions. -/

namespace Catalogue

open OpenTanuki Module

namespace ChengKacJordanSuperalgebras

/-- The grading of the basis `t^k b` of `JCK(Z, δ)`: `t^k b` is even (`0`) for
`b ∈ {1, w_1, w_2, w_3}` and odd (`1`) for `b ∈ {x, x_1, x_2, x_3}`. -/
def parity (p : ℕ) (a : Fin (8 * p)) : ZMod 2 :=
  if ((finProdFinEquiv.symm a).1 : ℕ) < 4 then 0 else 1

/-- The sign `s` and the index `k` with `x_{i × j} = s x_k`: `x_{1×2} = -x_{2×1} := x_3`,
`x_{1×3} = -x_{3×1} := x_2`, `x_{3×2} = -x_{2×3} := x_1`, and `x_{i×i} := 0` (sign `0`). -/
def cross (i j : ℕ) : ℤ × ℕ :=
  match i, j with
  | 1, 2 => (1, 3)
  | 2, 1 => (-1, 3)
  | 1, 3 => (1, 2)
  | 3, 1 => (-1, 2)
  | 3, 2 => (1, 1)
  | 2, 3 => (-1, 1)
  | _, _ => (0, 0)

/-- The coefficient of `t^l b''` in the product `(t^i b)(t^j b')` of `JCK(Z, δ)`, for the basis
elements `b, b', b''` of `1, w_1, w_2, w_3, x, x_1, x_2, x_3` (numbered `0` to `7`). With
`f := t^i` and `g := t^j`, the even part is the Jordan algebra over `Z` with
`w_1^2 = w_2^2 = 1 = -w_3^2` and `w_i w_j = 0` for `i ≠ j`, and the other products are
`f · gx := (fg) x`, `f · g x_j := (fg) x_j`, `f w_i · gx := δ(f) g x_i`,
`f w_i · g x_j := -(fg) x_{i×j}`, `fx · gx := δ(f) g - f δ(g)`, `fx · g x_j := -(fg) w_j`,
`f x_i · gx := (fg) w_i`, and `f x_i · g x_j := 0`, where products of an even and an odd element
are commutative. -/
def coeff (F : Type*) [Field F] (b b' b'' : ℕ) (i j l : ℕ) : F :=
  if b < 4 ∧ b' < 4 then
    -- the even Jordan algebra over `Z`
    if b = 0 then (if b'' = b' then truncMulCoeff F i j l else 0)
    else if b' = 0 then (if b'' = b then truncMulCoeff F i j l else 0)
    else if b = b' ∧ b'' = 0 then (if b = 3 then -1 else 1) * truncMulCoeff F i j l
    else 0
  else if b < 4 ∧ 4 ≤ b' then
    -- an even element `t^i b` times an odd element `t^j b'`
    if b = 0 then (if b'' = b' then truncMulCoeff F i j l else 0)
    else if b' = 4 then (if b'' = 4 + b then truncDerivMulCoeff F i j l else 0)
    else if b'' = 4 + (cross b (b' - 4)).2 then
      -((cross b (b' - 4)).1 : F) * truncMulCoeff F i j l
    else 0
  else if 4 ≤ b ∧ b' < 4 then
    -- an odd element `t^i b` times an even element `t^j b'`, by commutativity
    if b' = 0 then (if b'' = b then truncMulCoeff F j i l else 0)
    else if b = 4 then (if b'' = 4 + b' then truncDerivMulCoeff F j i l else 0)
    else if b'' = 4 + (cross b' (b - 4)).2 then
      -((cross b' (b - 4)).1 : F) * truncMulCoeff F j i l
    else 0
  else
    -- two odd elements
    if b = 4 ∧ b' = 4 then
      (if b'' = 0 then truncDerivMulCoeff F i j l - truncDerivMulCoeff F j i l else 0)
    else if b = 4 then (if b'' = b' - 4 then -truncMulCoeff F i j l else 0)
    else if b' = 4 then (if b'' = b - 4 then truncMulCoeff F i j l else 0)
    else 0

/-- The structure constants of `JCK(Z, δ)` in the basis `t^k b`, where the index `p b + k` stands
for `t^k b`. -/
def tensor (p : ℕ) (F : Type*) [Field F] : Tensor (8 * p) (8 * p) (8 * p) F :=
  fun a a' a'' =>
    coeff F (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a').1 (finProdFinEquiv.symm a'').1
      (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm a').2 (finProdFinEquiv.symm a'').2

end ChengKacJordanSuperalgebras

/-- The Cheng-Kac Jordan superalgebra `JCK(Z, δ)` over a field `F`, with `Z := F[t]/(t^p)` and
`δ := d/dt`: even part `Z 1 ⊕ Z w_1 ⊕ Z w_2 ⊕ Z w_3`, odd part `Z x ⊕ Z x_1 ⊕ Z x_2 ⊕ Z x_3`, and
the products of Barreiro, Elduque, and Martínez, Section 2. -/
abbrev ChengKacJordanSuperalgebras (p : ℕ) (F : Type*) [Field F] : Type _ :=
  StructAlg F (ChengKacJordanSuperalgebras.tensor p F)

/-- The basis `t^k b` of `JCK(Z, δ)` for `0 ≤ k < p` and `b ∈ {1, w_1, w_2, w_3, x, x_1, x_2, x_3}`,
ordered by `b` and then by `k`. -/
noncomputable def ChengKacJordanSuperalgebras.basis (p : ℕ) (F : Type*) [Field F] :
    Basis (Fin (8 * p)) F (ChengKacJordanSuperalgebras p F) :=
  StructAlg.basis

/-- The multiplication of `JCK(Z, δ)`, the bilinear map `(x, y) ↦ xy`. -/
noncomputable def chengKacSuperalgebraMultiplication (p : ℕ) (F : Type*) [Field F] :
    ChengKacJordanSuperalgebras p F →ₗ[F] ChengKacJordanSuperalgebras p F →ₗ[F]
      ChengKacJordanSuperalgebras p F :=
  LinearMap.mul F (ChengKacJordanSuperalgebras p F)

end Catalogue
