import Catalogue.MatrixAlgebrasOverFieldExtensions
import Catalogue.Properties.Support.MatricesSemigroups
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RingTheory.SimpleRing.Matrix
import Mathlib.RingTheory.SimpleRing.Field

/-! The properties of the algebras `M_n(L)` of matrices over a field extension `L := K[y]/(g)`
that the record O000105 asserts, where `g` is a polynomial over the field `K`, irreducible when the
record calls `L` a field.

* `M_n(L)` is unital and associative for every polynomial `g` (`isUnital`, `isAssociative`), being
  Mathlib's ring of square matrices over the commutative ring `K[y]/(g)`.
* For irreducible `g`, the ring `L` is a field, so `M_n(L)` is simple for `n ≥ 1`, by Mathlib's
  theorem that a matrix ring over a simple ring is simple (`isSimple`), and semisimple, by
  Mathlib's theorem that a matrix ring over a semisimple ring is semisimple (`isSemisimple`). The
  two-sided ideals do not depend on the base field `K`.
* `M_n(L)` is commutative for `n ≤ 1` (`isCommutative`), and for `n ≥ 2` and `g` of positive degree
  it is not commutative, since `E_12 E_21 = E_11` and `E_21 E_12 = E_22` (`not_isCommutative`). -/

namespace Catalogue

open OpenTanuki Properties Polynomial

namespace MatrixAlgebrasOverFieldExtensions

/-- `M_n(L)` is unital, with the identity matrix as its identity. -/
theorem isUnital (n : ℕ) (K : Type*) [Field K] (g : K[X]) :
    Properties.IsUnital (MatrixAlgebrasOverFieldExtensions n K g) :=
  isUnital_of_mulOneClass _

/-- `M_n(L)` is associative. -/
theorem isAssociative (n : ℕ) (K : Type*) [Field K] (g : K[X]) :
    IsAssociative (MatrixAlgebrasOverFieldExtensions n K g) :=
  isAssociative_of_semigroup _

/-- `M_n(L)` is simple for `n ≥ 1` and every irreducible polynomial `g` over a field `K`, since
`L = K[y]/(g)` is then a field. -/
theorem isSimple {n : ℕ} (hn : 0 < n) (K : Type*) [Field K] {g : K[X]} (hg : Irreducible g) :
    IsSimple (MatrixAlgebrasOverFieldExtensions n K g) := by
  have : Fact (Irreducible g) := ⟨hg⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact IsSimpleRing.matrix (Fin n) (AdjoinRoot g)

/-- `M_n(L)` is semisimple for every irreducible polynomial `g` over a field `K`, since
`L = K[y]/(g)` is then a field. -/
theorem isSemisimple (n : ℕ) (K : Type*) [Field K] {g : K[X]} (hg : Irreducible g) :
    IsSemisimple (MatrixAlgebrasOverFieldExtensions n K g) := by
  have : Fact (Irreducible g) := ⟨hg⟩
  exact inferInstanceAs (IsSemisimpleRing (Matrix (Fin n) (Fin n) (AdjoinRoot g)))

/-- `M_n(L)` is commutative for `n ≤ 1`. -/
theorem isCommutative {n : ℕ} (hn : n ≤ 1) (K : Type*) [Field K] (g : K[X]) :
    IsCommutative (MatrixAlgebrasOverFieldExtensions n K g) := by
  have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.2 hn
  exact Matrix.isCommutative_of_subsingleton

/-- `M_n(L)` is not commutative for `n ≥ 2` and every polynomial `g` of positive degree over a
field `K`: the matrix units satisfy `E_12 E_21 = E_11 ≠ E_22 = E_21 E_12`. -/
theorem not_isCommutative {n : ℕ} (hn : 2 ≤ n) (K : Type*) [Field K] {g : K[X]}
    (hg : 0 < g.natDegree) : ¬IsCommutative (MatrixAlgebrasOverFieldExtensions n K g) := by
  have : Nontrivial (AdjoinRoot g) :=
    AdjoinRoot.nontrivial g (by rw [degree_eq_natDegree (ne_zero_of_natDegree_gt hg)]; simp; omega)
  exact Matrix.not_isCommutative (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (by simp [Fin.ext_iff])

end MatrixAlgebrasOverFieldExtensions

end Catalogue
