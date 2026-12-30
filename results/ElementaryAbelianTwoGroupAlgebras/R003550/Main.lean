import Catalogue.ElementaryAbelian2GroupAlgebras
import OpenTanuki.Algebra.Structure
import Mathlib.Algebra.CharP.CharAndCard
import Mathlib.Data.ZMod.Basic
import OpenTanuki.Algebra.Structure
import Mathlib.Algebra.CharP.CharAndCard
import Mathlib.Data.ZMod.Basic
import OpenTanuki.Algebra.Structure
import Mathlib.Algebra.CharP.CharAndCard
import Mathlib.Data.ZMod.Basic

/-! Over the field with two elements, multiplication in the group algebra of `C_2^4` has tensor rank at
most `64`. The group algebra of `C_2 × C_2` in characteristic `2` is `𝔽_2[x, y]/(x², y²)` with
`x = 1 + g`, `y = 1 + h`, and there the coefficients of the product use the eight products `u_0 v_0`,
`u_1 v_1`, `u_2 v_2`, `u_3 v_3`, `(u_0 + u_1)(v_0 + v_1)`, `(u_0 + u_2)(v_0 + v_2)`, `(u_0 + u_3)(v_0 + v_3)`
and `(u_1 + u_2)(v_1 + v_2)`. The group algebra of `C_2^4` is the tensor square of that of `C_2 × C_2`, and
the Kronecker square of the decomposition has `64` terms. -/

namespace ElementaryAbelianTwoGroupAlgebras.R003550
open OpenTanuki Catalogue

/-- The left factors of the decomposition, in the group basis. -/
def leftZ : Fin 64 → Fin 16 → ZMod 2 :=
  ![![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    ![0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1],
    ![0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1],
    ![0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1],
    ![1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0],
    ![1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0],
    ![1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0],
    ![0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0],
    ![0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1],
    ![0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1],
    ![0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0],
    ![0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0],
    ![0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0],
    ![0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0],
    ![1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0],
    ![0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0],
    ![0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0],
    ![1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0],
    ![1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0],
    ![0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0],
    ![1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0],
    ![0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0],
    ![0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0],
    ![1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0],
    ![1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0],
    ![1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0],
    ![0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0]]

/-- The right factors of the decomposition, in the group basis. -/
def rightZ : Fin 64 → Fin 16 → ZMod 2 :=
  ![![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    ![0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1],
    ![0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1],
    ![0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1],
    ![1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0],
    ![1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0],
    ![1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0],
    ![0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0],
    ![0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1],
    ![0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1],
    ![0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0],
    ![0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0],
    ![0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0],
    ![0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0],
    ![1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0],
    ![0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0],
    ![0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0],
    ![1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0],
    ![1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0],
    ![0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0],
    ![1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0],
    ![0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0],
    ![0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0],
    ![1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0],
    ![1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0],
    ![1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0],
    ![0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0]]

/-- The output factors of the decomposition, in the group basis. -/
def outZ : Fin 64 → Fin 16 → ZMod 2 :=
  ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1],
    ![0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1],
    ![0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1],
    ![0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0],
    ![0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0],
    ![0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1],
    ![0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1],
    ![0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1],
    ![0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1],
    ![0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1],
    ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    ![1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0],
    ![1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0],
    ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    ![0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0],
    ![0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0],
    ![1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0],
    ![1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0],
    ![1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0],
    ![1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0],
    ![1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1],
    ![0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1],
    ![0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1],
    ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    ![1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0],
    ![1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0],
    ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    ![0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1],
    ![0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1],
    ![0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1],
    ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    ![1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0],
    ![1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0],
    ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]]

set_option maxHeartbeats 4000000 in
/-- The decomposition at the output coordinate 0. -/
theorem decomp0 : ∀ i j : Fin 16,
    (Tensor.dyadicConvolution 4 : Tensor (2 ^ 4) (2 ^ 4) (2 ^ 4) (ZMod 2)) i j 0 =
      ∑ t, leftZ t i * rightZ t j * outZ t 0 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
/-- The decomposition at the output coordinate 1. -/
theorem decomp1 : ∀ i j : Fin 16,
    (Tensor.dyadicConvolution 4 : Tensor (2 ^ 4) (2 ^ 4) (2 ^ 4) (ZMod 2)) i j 1 =
      ∑ t, leftZ t i * rightZ t j * outZ t 1 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
/-- The decomposition at the output coordinate 2. -/
theorem decomp2 : ∀ i j : Fin 16,
    (Tensor.dyadicConvolution 4 : Tensor (2 ^ 4) (2 ^ 4) (2 ^ 4) (ZMod 2)) i j 2 =
      ∑ t, leftZ t i * rightZ t j * outZ t 2 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
/-- The decomposition at the output coordinate 3. -/
theorem decomp3 : ∀ i j : Fin 16,
    (Tensor.dyadicConvolution 4 : Tensor (2 ^ 4) (2 ^ 4) (2 ^ 4) (ZMod 2)) i j 3 =
      ∑ t, leftZ t i * rightZ t j * outZ t 3 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
/-- The decomposition at the output coordinate 4. -/
theorem decomp4 : ∀ i j : Fin 16,
    (Tensor.dyadicConvolution 4 : Tensor (2 ^ 4) (2 ^ 4) (2 ^ 4) (ZMod 2)) i j 4 =
      ∑ t, leftZ t i * rightZ t j * outZ t 4 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
/-- The decomposition at the output coordinate 5. -/
theorem decomp5 : ∀ i j : Fin 16,
    (Tensor.dyadicConvolution 4 : Tensor (2 ^ 4) (2 ^ 4) (2 ^ 4) (ZMod 2)) i j 5 =
      ∑ t, leftZ t i * rightZ t j * outZ t 5 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
/-- The decomposition at the output coordinate 6. -/
theorem decomp6 : ∀ i j : Fin 16,
    (Tensor.dyadicConvolution 4 : Tensor (2 ^ 4) (2 ^ 4) (2 ^ 4) (ZMod 2)) i j 6 =
      ∑ t, leftZ t i * rightZ t j * outZ t 6 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
/-- The decomposition at the output coordinate 7. -/
theorem decomp7 : ∀ i j : Fin 16,
    (Tensor.dyadicConvolution 4 : Tensor (2 ^ 4) (2 ^ 4) (2 ^ 4) (ZMod 2)) i j 7 =
      ∑ t, leftZ t i * rightZ t j * outZ t 7 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
/-- The decomposition at the output coordinate 8. -/
theorem decomp8 : ∀ i j : Fin 16,
    (Tensor.dyadicConvolution 4 : Tensor (2 ^ 4) (2 ^ 4) (2 ^ 4) (ZMod 2)) i j 8 =
      ∑ t, leftZ t i * rightZ t j * outZ t 8 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
/-- The decomposition at the output coordinate 9. -/
theorem decomp9 : ∀ i j : Fin 16,
    (Tensor.dyadicConvolution 4 : Tensor (2 ^ 4) (2 ^ 4) (2 ^ 4) (ZMod 2)) i j 9 =
      ∑ t, leftZ t i * rightZ t j * outZ t 9 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
/-- The decomposition at the output coordinate 10. -/
theorem decomp10 : ∀ i j : Fin 16,
    (Tensor.dyadicConvolution 4 : Tensor (2 ^ 4) (2 ^ 4) (2 ^ 4) (ZMod 2)) i j 10 =
      ∑ t, leftZ t i * rightZ t j * outZ t 10 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
/-- The decomposition at the output coordinate 11. -/
theorem decomp11 : ∀ i j : Fin 16,
    (Tensor.dyadicConvolution 4 : Tensor (2 ^ 4) (2 ^ 4) (2 ^ 4) (ZMod 2)) i j 11 =
      ∑ t, leftZ t i * rightZ t j * outZ t 11 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
/-- The decomposition at the output coordinate 12. -/
theorem decomp12 : ∀ i j : Fin 16,
    (Tensor.dyadicConvolution 4 : Tensor (2 ^ 4) (2 ^ 4) (2 ^ 4) (ZMod 2)) i j 12 =
      ∑ t, leftZ t i * rightZ t j * outZ t 12 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
/-- The decomposition at the output coordinate 13. -/
theorem decomp13 : ∀ i j : Fin 16,
    (Tensor.dyadicConvolution 4 : Tensor (2 ^ 4) (2 ^ 4) (2 ^ 4) (ZMod 2)) i j 13 =
      ∑ t, leftZ t i * rightZ t j * outZ t 13 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
/-- The decomposition at the output coordinate 14. -/
theorem decomp14 : ∀ i j : Fin 16,
    (Tensor.dyadicConvolution 4 : Tensor (2 ^ 4) (2 ^ 4) (2 ^ 4) (ZMod 2)) i j 14 =
      ∑ t, leftZ t i * rightZ t j * outZ t 14 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
/-- The decomposition at the output coordinate 15. -/
theorem decomp15 : ∀ i j : Fin 16,
    (Tensor.dyadicConvolution 4 : Tensor (2 ^ 4) (2 ^ 4) (2 ^ 4) (ZMod 2)) i j 15 =
      ∑ t, leftZ t i * rightZ t j * outZ t 15 := by
  decide +kernel


/-- The decomposition of the dyadic convolution tensor over `ZMod 2`. -/
theorem decomp (i j o : Fin 16) :
    (Tensor.dyadicConvolution 4 : Tensor (2 ^ 4) (2 ^ 4) (2 ^ 4) (ZMod 2)) i j o =
      ∑ t, leftZ t i * rightZ t j * outZ t o := by
  fin_cases o
  exacts [decomp0 i j, decomp1 i j, decomp2 i j, decomp3 i j, decomp4 i j, decomp5 i j, decomp6 i j, decomp7 i j, decomp8 i j, decomp9 i j, decomp10 i j, decomp11 i j, decomp12 i j, decomp13 i j, decomp14 i j, decomp15 i j]

theorem main (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 2) :
    OpenTanuki.bilinearRank (Catalogue.dyadicConvolution 4 R) ≤ 64 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : CharP R 2 := charP_of_card_eq_prime hcard
  let φ : ZMod 2 →+* R := ZMod.castHom (dvd_refl 2) R
  have e : OpenTanuki.bilinearRank (Catalogue.dyadicConvolution 4 R) =
      tensorRank (Tensor.dyadicConvolution 4 : Tensor (2 ^ 4) (2 ^ 4) (2 ^ 4) R) := by
    rw [show OpenTanuki.bilinearRank (Catalogue.dyadicConvolution 4 R) =
      algebraRank R (ElementaryAbelian2GroupAlgebras 4 R) from rfl,
      algebraRank_eq (ElementaryAbelian2GroupAlgebras.basis 4 R),
      ElementaryAbelian2GroupAlgebras.structureTensor_basis]
  rw [e]
  refine tensorRank_le
    { a := fun t i => φ (leftZ t i)
      b := fun t j => φ (rightZ t j)
      c := fun t o => φ (outZ t o)
      coefficients := fun i j o => ?_ }
  have h := congrArg φ (decomp i j o)
  simp only [map_sum, map_mul] at h
  rw [← h]
  simp only [Tensor.dyadicConvolution]
  split_ifs <;> simp

end ElementaryAbelianTwoGroupAlgebras.R003550