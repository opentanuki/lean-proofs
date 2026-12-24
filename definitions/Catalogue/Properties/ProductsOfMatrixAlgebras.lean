import Catalogue.ProductsOfMatrixAlgebras
import Catalogue.Properties.Support.MatricesSemigroups
import Mathlib.RingTheory.SimpleModule.WedderburnArtin

/-! The properties of the products `M_{n_1}(R) × ⋯ × M_{n_k}(R)` of matrix algebras that the
record O000106 asserts, and their commutativity, which the record does not state.

* The product is unital and associative over every commutative ring (`isUnital`,
  `isAssociative`), being Mathlib's product of the matrix rings.
* Over a field, the product is semisimple (`isSemisimple`), by Mathlib's theorems that matrix rings
  over a semisimple ring and finite products of semisimple rings are semisimple.
* The product is commutative when every `n_l ≤ 1` (`isCommutative`), and over a nontrivial
  commutative ring it is not commutative when some `n_l ≥ 2` (`not_isCommutative`), since the
  matrix units `E_12` and `E_21` of that factor do not commute. -/

namespace Catalogue

open OpenTanuki Properties

namespace ProductsOfMatrixAlgebras

/-- The product of matrix algebras is unital, with the tuple of identity matrices as its
identity. -/
theorem isUnital (k : ℕ) (n : Fin k → ℕ) (R : Type*) [CommRing R] :
    Properties.IsUnital (ProductsOfMatrixAlgebras k n R) :=
  isUnital_of_mulOneClass _

/-- The product of matrix algebras is associative. -/
theorem isAssociative (k : ℕ) (n : Fin k → ℕ) (R : Type*) [CommRing R] :
    IsAssociative (ProductsOfMatrixAlgebras k n R) :=
  isAssociative_of_semigroup _

/-- The product of matrix algebras over a field `F` is semisimple. -/
theorem isSemisimple (k : ℕ) (n : Fin k → ℕ) (F : Type*) [Field F] :
    IsSemisimple (ProductsOfMatrixAlgebras k n F) :=
  inferInstanceAs (IsSemisimpleRing ((l : Fin k) → Matrix (Fin (n l)) (Fin (n l)) F))

/-- The product of matrix algebras is commutative when every size `n_l` is at most `1`. -/
theorem isCommutative (k : ℕ) {n : Fin k → ℕ} (hn : ∀ l, n l ≤ 1) (R : Type*) [CommRing R] :
    IsCommutative (ProductsOfMatrixAlgebras k n R) := by
  refine isCommutative_iff.2 fun x y => funext fun l => ?_
  have : Subsingleton (Fin (n l)) := Fin.subsingleton_iff_le_one.2 (hn l)
  exact isCommutative_iff.1 (Matrix.isCommutative_of_subsingleton (R := R)) (x l) (y l)

/-- The product of matrix algebras over a nontrivial commutative ring is not commutative when some
size `n_l` is at least `2`: the matrix units `E_12` and `E_21` of the factor `l` do not
commute. -/
theorem not_isCommutative (k : ℕ) {n : Fin k → ℕ} {l : Fin k} (hl : 2 ≤ n l) (R : Type*)
    [CommRing R] [Nontrivial R] : ¬IsCommutative (ProductsOfMatrixAlgebras k n R) := by
  intro h
  have h1 := congrFun (isCommutative_iff.1 h
    (Pi.single (M := fun l => Matrix (Fin (n l)) (Fin (n l)) R) l
      (Matrix.single ⟨0, by omega⟩ ⟨1, by omega⟩ 1))
    (Pi.single (M := fun l => Matrix (Fin (n l)) (Fin (n l)) R) l
      (Matrix.single ⟨1, by omega⟩ ⟨0, by omega⟩ 1))) l
  rw [Pi.mul_apply, Pi.mul_apply, Pi.single_eq_same, Pi.single_eq_same] at h1
  exact Matrix.single_mul_single_ne (by simp [Fin.ext_iff]) h1

end ProductsOfMatrixAlgebras

end Catalogue
