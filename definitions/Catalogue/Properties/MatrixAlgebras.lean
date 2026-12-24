import Catalogue.MatrixAlgebras
import Catalogue.Properties.Support.MatricesSemigroups
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Unique
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RingTheory.SimpleRing.Matrix

/-! The properties of the matrix algebras `M_n(R)` that the record O000100 asserts.

* `M_n(R)` is unital and associative over every commutative ring (`isUnital`, `isAssociative`),
  being Mathlib's ring of square matrices.
* `M_n(R)` is commutative for `n ≤ 1` (`isCommutative`), and not commutative for `n ≥ 2` over every
  nontrivial commutative ring, since `E_12 E_21 = E_11` and `E_21 E_12 = E_22`
  (`not_isCommutative`).
* Over a field `F`, `M_n(F)` is simple for `n ≥ 1` (`isSimple`), by Mathlib's theorem that a matrix
  ring over a simple ring is simple, semisimple (`isSemisimple`), by Mathlib's theorem that a matrix
  ring over a semisimple ring is semisimple, and Frobenius with the trace form
  `(X, Y) ↦ tr(XY)`, since `tr(X E_ji) = x_ij` (`isFrobenius`).
* Over a field `F`, `M_1(F) ≅ F` is local (`isLocal`), and over every nontrivial commutative ring
  `M_n(R)` is not local for `n ≥ 2`, since `E_11` is an idempotent other than `0` and `1`
  (`not_isLocal`). -/

namespace Catalogue

open OpenTanuki Properties

namespace MatrixAlgebras

/-- `M_n(R)` is unital, with the identity matrix as its identity. -/
theorem isUnital (n : ℕ) (R : Type*) [CommRing R] : Properties.IsUnital (MatrixAlgebras n R) :=
  isUnital_of_mulOneClass _

/-- `M_n(R)` is associative. -/
theorem isAssociative (n : ℕ) (R : Type*) [CommRing R] : IsAssociative (MatrixAlgebras n R) :=
  isAssociative_of_semigroup _

/-- `M_n(R)` is commutative for `n ≤ 1`. -/
theorem isCommutative {n : ℕ} (hn : n ≤ 1) (R : Type*) [CommRing R] :
    IsCommutative (MatrixAlgebras n R) := by
  have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.2 hn
  exact Matrix.isCommutative_of_subsingleton

/-- `M_n(R)` is not commutative for `n ≥ 2` over every nontrivial commutative ring: the matrix
units satisfy `E_12 E_21 = E_11 ≠ E_22 = E_21 E_12`. -/
theorem not_isCommutative {n : ℕ} (hn : 2 ≤ n) (R : Type*) [CommRing R] [Nontrivial R] :
    ¬IsCommutative (MatrixAlgebras n R) :=
  Matrix.not_isCommutative (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (by simp [Fin.ext_iff])

/-- `M_n(F)` is simple for `n ≥ 1` over every field `F`. -/
theorem isSimple {n : ℕ} (hn : 0 < n) (F : Type*) [Field F] : IsSimple (MatrixAlgebras n F) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact IsSimpleRing.matrix (Fin n) F

/-- `M_n(F)` is semisimple over every field `F`. -/
theorem isSemisimple (n : ℕ) (F : Type*) [Field F] : IsSemisimple (MatrixAlgebras n F) :=
  inferInstanceAs (IsSemisimpleRing (Matrix (Fin n) (Fin n) F))

/-- `M_n(F)` is Frobenius over every field `F`, with the linear form `X ↦ tr(X)`: if
`tr(XY) = 0` for every `Y`, then every entry `x_ij = tr(X E_ji)` vanishes. -/
theorem isFrobenius (n : ℕ) (F : Type*) [Field F] : IsFrobenius F (MatrixAlgebras n F) := by
  refine isFrobenius_of_left (Matrix.traceLinearMap (Fin n) F F) fun X hX => ?_
  ext i j
  have h := hX (Matrix.single j i 1)
  rw [Matrix.traceLinearMap_apply, Matrix.trace_mul_single] at h
  simpa using h

/-- `M_n(F)` is local for `n = 1`, that is, for `1 ≤ n ≤ 1`, over every field `F`, since
`M_1(F) ≅ F`. -/
theorem isLocal {n : ℕ} (hn₀ : 0 < n) (hn : n ≤ 1) (F : Type*) [Field F] :
    IsLocal (MatrixAlgebras n F) := by
  obtain rfl : n = 1 := le_antisymm hn hn₀
  exact (isLocal_congr Matrix.uniqueRingEquiv).2 (inferInstanceAs (IsLocalRing F))

/-- `M_n(R)` is not local for `n ≥ 2` over every nontrivial commutative ring, since the matrix unit
`E_11` is an idempotent other than `0` and `1`. -/
theorem not_isLocal {n : ℕ} (hn : 2 ≤ n) (R : Type*) [CommRing R] [Nontrivial R] :
    ¬IsLocal (MatrixAlgebras n R) :=
  not_isLocal_of_isIdempotentElem (Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ 1)
    (Matrix.single_mul_single_self _) (Matrix.single_one_ne_zero _ _)
    (Matrix.single_self_ne_one (j := ⟨1, by omega⟩) (by simp [Fin.ext_iff]))

end MatrixAlgebras

end Catalogue
