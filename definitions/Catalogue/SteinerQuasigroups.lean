import OpenTanuki.Structures.Steiner

/-! The Steiner quasigroups: O000622 (Steiner quasigroups).

A Steiner triple system on the points `1, …, v` is given by the framework's `SteinerTable v`, its
operation table on `Fin v`, in which the point `p` has the label `p - 1`. The Steiner quasigroup is
the carrier of this table, whose left and right divisions both equal the product, since the product
is commutative and satisfies `x(xy) = y`. -/

namespace Catalogue

open OpenTanuki Structures

/-- The Steiner quasigroup `Q(S)` of a Steiner triple system `S` on `v` points, given by its table
`t`: the points with `xx := x` and `xy := z` for distinct points `x`, `y` of the block `{x, y, z}`. -/
def SteinerQuasigroups {v : ℕ} (t : SteinerTable v) : Type := t.table.Carrier

namespace SteinerQuasigroups

variable {v : ℕ} (t : SteinerTable v)

/-- The product of the Steiner quasigroup is the table's. -/
instance : Mul (SteinerQuasigroups t) := inferInstanceAs (Mul t.table.Carrier)

/-- Equality of points is decidable. -/
instance : DecidableEq (SteinerQuasigroups t) := inferInstanceAs (DecidableEq (Fin v))

/-- The Steiner quasigroup has `v` points. -/
instance : Fintype (SteinerQuasigroups t) := inferInstanceAs (Fintype (Fin v))

/-- Both divisions of the Steiner quasigroup are its product: `x(xy) = y` and `(yx)x = y`. -/
instance : Quasigroup (SteinerQuasigroups t) where
  ldiv a b := t.table.get a b
  rdiv a b := t.table.get a b
  mul_ldiv a b := t.cancel a b
  ldiv_mul a b := t.cancel a b
  rdiv_mul a b := by
    change t.table.get (t.table.get a b) b = a
    rw [t.commutative (t.table.get a b) b, t.commutative a b]
    exact t.cancel b a
  mul_rdiv a b := by
    change t.table.get (t.table.get a b) b = a
    rw [t.commutative (t.table.get a b) b, t.commutative a b]
    exact t.cancel b a

/-- The numbering `1, …, v` of the points by their labels `0, …, v - 1`. -/
def equiv : SteinerQuasigroups t ≃ Fin v := Equiv.refl _

end SteinerQuasigroups

end Catalogue
