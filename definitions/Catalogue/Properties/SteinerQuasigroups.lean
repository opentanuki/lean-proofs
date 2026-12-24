import Catalogue.SteinerQuasigroups
import Catalogue.Properties.Support.LoopsQuasigroups

/-! The properties of the Steiner quasigroups `Q(S)` that the record O000622 asserts.

* `Q(S)` is idempotent, commutative, and totally symmetric, since the table of a Steiner triple
  system satisfies `xx = x`, `xy = yx`, and `x(xy) = y` (`isIdempotent`, `isCommutative`,
  `isTotallySymmetric`).
* `Q(S)` is not associative when it has two distinct points `x` and `y`, that is, for `v ≥ 2`
  (`not_isAssociative`): `(xx)y = xy` and `x(xy) = y`, and `xy = y = yy` would give `x = y` by
  cancellation. -/

namespace Catalogue

open OpenTanuki Structures Properties

namespace SteinerQuasigroups

variable {v : ℕ} (t : SteinerTable v)

/-- The point of `Q(S)` with the label `p`. -/
def pt (p : Fin v) : SteinerQuasigroups t := p

/-- The product of `Q(S)` is the table's. -/
theorem pt_mul_pt (p q : Fin v) : pt t p * pt t q = pt t (t.table.get p q) :=
  rfl

/-- The Steiner quasigroup `Q(S)` of every Steiner triple system `S` is idempotent: `xx = x`. -/
theorem isIdempotent : IsIdempotent (SteinerQuasigroups t) :=
  fun x => t.idempotent x

/-- The Steiner quasigroup `Q(S)` of every Steiner triple system `S` is commutative. -/
theorem isCommutative : Properties.IsCommutative (SteinerQuasigroups t) :=
  isCommutative_iff.2 fun x y => t.commutative x y

/-- The Steiner quasigroup `Q(S)` of every Steiner triple system `S` is totally symmetric: it is
commutative and `x(xy) = y`. -/
theorem isTotallySymmetric : IsTotallySymmetric (SteinerQuasigroups t) :=
  ⟨isCommutative t, fun x y => t.cancel x y⟩

/-- The Steiner quasigroup `Q(S)` of a Steiner triple system `S` on `v ≥ 2` points is not
associative. -/
theorem not_isAssociative (hv : 2 ≤ v) : ¬Properties.IsAssociative (SteinerQuasigroups t) := by
  intro h
  let p : Fin v := ⟨0, by omega⟩
  let q : Fin v := ⟨1, by omega⟩
  have hpq : p ≠ q := by simp [p, q, Fin.ext_iff]
  have h1 := isAssociative_iff.1 h (pt t p) (pt t p) (pt t q)
  simp only [pt_mul_pt] at h1
  change t.table.get (t.table.get p p) q = t.table.get p (t.table.get p q) at h1
  rw [t.idempotent, t.cancel] at h1
  have h2 := t.cancel q p
  rw [t.commutative q p, h1, t.idempotent] at h2
  exact hpq h2.symm

end SteinerQuasigroups

end Catalogue
