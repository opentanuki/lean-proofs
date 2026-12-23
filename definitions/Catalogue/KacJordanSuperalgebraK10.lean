import Catalogue.Support.JordanNonassociative

/-! The Kac Jordan superalgebra `K_10` and its multiplication: O000237 (Kac Jordan superalgebra
K10) and M000487 (Multiplication of the Kac superalgebra K10).

The superalgebra `K_10` is given by its structure constants in the basis
`e_1, uz, uw, vz, vw, e_2, z, w, u, v`, with the indices `0` to `9`; the first six are even and
the last four odd. The record lists a set of products, `KacJordanSuperalgebraK10.listed`, and
obtains the others from them by the symmetries of a superalgebra: products involving an even
element are commutative, and products of two odd elements are antisymmetric. The record requires
a field `F` of characteristic other than `2` and `3`. The definitions require an invertible `2`
(`[Invertible (2 : F)]`), with `1/2` its inverse `⅟2`, and are stated also in characteristic `3`,
which the record excludes. -/

namespace Catalogue

open OpenTanuki Module

namespace KacJordanSuperalgebraK10

/-- The grading of the basis `e_1, uz, uw, vz, vw, e_2, z, w, u, v` of `K_10`: the first six
elements are even (`0`), and `z, w, u, v` are odd (`1`). -/
def parity : Fin 10 → ZMod 2 :=
  ![0, 0, 0, 0, 0, 0, 1, 1, 1, 1]

/-- The coefficient of the basis element with index `c` in the products `a · b` of basis elements
that the record lists, in the basis `e_1, uz, uw, vz, vw, e_2, z, w, u, v` (indices `0` to `9`):
`e_1 e_1 := e_1`, `e_2 e_2 := e_2`, `e_1 a := a` for `a ∈ {uz, uw, vz, vw}`,
`e_1 m = e_2 m := m / 2` for odd `m`, `u · z := uz`, `u · w := uw`, `v · z := vz`, `v · w := vw`,
`z · w = u · v := e_1 - 3 e_2`, `uz · vw := 2 e_1`, `uw · vz := -2 e_1`, `uz · w := -u`,
`uz · v := z`, `uw · z := u`, `uw · v := w`, `vz · w := -v`, `vz · u := -z`, `vw · z := v`, and
`vw · u := -w`; it is `0` for the pairs `(a, b)` that the record does not list. -/
def listed (F : Type*) [Field F] [Invertible (2 : F)] (a b c : ℕ) : F :=
  match a, b with
  | 0, 0 => if c = 0 then 1 else 0
  | 5, 5 => if c = 5 then 1 else 0
  | 0, 1 | 0, 2 | 0, 3 | 0, 4 => if c = b then 1 else 0
  | 0, 6 | 0, 7 | 0, 8 | 0, 9 | 5, 6 | 5, 7 | 5, 8 | 5, 9 => if c = b then ⅟2 else 0
  | 8, 6 => if c = 1 then 1 else 0
  | 8, 7 => if c = 2 then 1 else 0
  | 9, 6 => if c = 3 then 1 else 0
  | 9, 7 => if c = 4 then 1 else 0
  | 6, 7 | 8, 9 => if c = 0 then 1 else if c = 5 then -3 else 0
  | 1, 4 => if c = 0 then 2 else 0
  | 2, 3 => if c = 0 then -2 else 0
  | 1, 7 => if c = 8 then -1 else 0
  | 1, 9 => if c = 6 then 1 else 0
  | 2, 6 => if c = 8 then 1 else 0
  | 2, 9 => if c = 7 then 1 else 0
  | 3, 7 => if c = 9 then -1 else 0
  | 3, 8 => if c = 6 then -1 else 0
  | 4, 6 => if c = 9 then 1 else 0
  | 4, 8 => if c = 7 then -1 else 0
  | _, _ => 0

/-- The structure constants of `K_10`: the listed products together with those obtained from them
by the symmetries, `b · a := (-1)^(p(a) p(b)) a · b` for basis elements `a ≠ b` of parities
`p(a)` and `p(b)`. -/
def tensor (F : Type*) [Field F] [Invertible (2 : F)] : Tensor 10 10 10 F :=
  fun a b c =>
    listed F a b c + if a ≠ b then (if 6 ≤ (a : ℕ) ∧ 6 ≤ (b : ℕ) then -1 else 1) * listed F b a c
      else 0

end KacJordanSuperalgebraK10

/-- The Kac Jordan superalgebra `K_10` over a field `F`, with even part spanned by
`e_1, uz, uw, vz, vw, e_2`, odd part spanned by `z, w, u, v`, and the products of Kaygorodov's
Remark A. -/
abbrev KacJordanSuperalgebraK10 (F : Type*) [Field F] [Invertible (2 : F)] : Type _ :=
  StructAlg F (KacJordanSuperalgebraK10.tensor F)

/-- The basis `e_1, uz, uw, vz, vw, e_2, z, w, u, v` of `K_10`. -/
noncomputable def KacJordanSuperalgebraK10.basis (F : Type*) [Field F] [Invertible (2 : F)] :
    Basis (Fin 10) F (KacJordanSuperalgebraK10 F) :=
  StructAlg.basis

/-- The multiplication of `K_10`, the bilinear map `(x, y) ↦ xy`. -/
noncomputable def kacSuperalgebraMultiplication (F : Type*) [Field F] [Invertible (2 : F)] :
    KacJordanSuperalgebraK10 F →ₗ[F] KacJordanSuperalgebraK10 F →ₗ[F] KacJordanSuperalgebraK10 F :=
  LinearMap.mul F (KacJordanSuperalgebraK10 F)

end Catalogue
