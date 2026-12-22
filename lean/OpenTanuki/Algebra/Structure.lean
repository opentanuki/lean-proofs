import OpenTanuki.Bilinear
import OpenTanuki.Tensor.Sum
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.Algebra.Algebra.Bilinear

/-! The structure tensor of an algebra, associative or not, in a basis `b`:
`T i j o := (b.repr (b i * b j)) o`. It is the coordinate tensor of multiplication, so its
rank does not depend on the basis. The rank of an algebra that is free of finite rank is
the rank of its multiplication. Isomorphic algebras have equal rank. An algebra that is a
linear retract of another, such as a quotient with a linear section or a subalgebra with
a linear projection, has rank at most that of the larger algebra. The structure tensor of a
product `A × B` is the direct sum of the structure tensors, so its rank is at most the sum
of the ranks and at least each of them. -/

namespace OpenTanuki

open Module

variable {R : Type*} [CommRing R] {d e : ℕ}
variable {A B : Type*} [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A]
  [IsScalarTower R A A] [NonUnitalNonAssocRing B] [Module R B] [SMulCommClass R B B]
  [IsScalarTower R B B]

/-- The structure tensor of `A` in the basis `b`. -/
noncomputable def structureTensor (b : Basis (Fin d) R A) : Tensor d d d R :=
  bilinearTensor b b b (LinearMap.mul R A)

theorem structureTensor_apply (b : Basis (Fin d) R A) (i j o : Fin d) :
    structureTensor b i j o = b.repr (b i * b j) o := rfl

/-- The basis of `A × B` from bases of `A` and `B`, with the basis of `A` first. -/
noncomputable def prodBasis (b : Basis (Fin d) R A) (b' : Basis (Fin e) R B) :
    Basis (Fin (d + e)) R (A × B) :=
  (b.prod b').reindex finSumFinEquiv

/-- The structure tensor of a product is the direct sum of the structure tensors. -/
theorem structureTensor_prod (b : Basis (Fin d) R A) (b' : Basis (Fin e) R B) :
    structureTensor (prodBasis b b') = (structureTensor b).directSum (structureTensor b') := by
  funext i j o
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    induction o using Fin.addCases <;>
    simp [structureTensor_apply, prodBasis, Tensor.directSum]

section Rank

variable (R A) [StrongRankCondition R] [Module.Free R A] [Module.Finite R A]

/-- The rank of the multiplication of `A`. -/
noncomputable def algebraRank : ℕ := bilinearRank (LinearMap.mul R A)

variable {R A}

/-- The rank of an algebra is the rank of its structure tensor in any basis. -/
theorem algebraRank_eq (b : Basis (Fin d) R A) : algebraRank R A = tensorRank (structureTensor b) :=
  bilinearRank_eq b b b _

variable [Module.Free R B] [Module.Finite R B]

/-- Algebras isomorphic through a multiplicative linear equivalence have equal rank. -/
theorem algebraRank_congr (e : A ≃ₗ[R] B) (he : ∀ x y, e (x * y) = e x * e y) :
    algebraRank R B = algebraRank R A :=
  bilinearRank_congr (LinearMap.mul R A) (LinearMap.mul R B) e e e fun x y => (he x y).symm

/-- If multiplication in `B` factors as `x * y = π (ι x * ι y)` through linear maps `ι : B → A`
and `π : A → B`, then `B` has rank at most that of `A`. -/
theorem algebraRank_le_of_factor (ι : B →ₗ[R] A) (π : A →ₗ[R] B)
    (h : ∀ x y, x * y = π (ι x * ι y)) : algebraRank R B ≤ algebraRank R A :=
  bilinearRank_comp_le (LinearMap.mul R A) (LinearMap.mul R B) ι ι π h

/-- The rank of a product is at most the sum of the ranks. -/
theorem algebraRank_prod_le : algebraRank R (A × B) ≤ algebraRank R A + algebraRank R B := by
  rw [algebraRank_eq (prodBasis (Module.finBasis R A) (Module.finBasis R B)), structureTensor_prod,
    algebraRank_eq (Module.finBasis R A), algebraRank_eq (Module.finBasis R B)]
  exact tensorRank_directSum_le _ _

/-- The rank of a product is at least the rank of the first factor. -/
theorem algebraRank_le_prod_left : algebraRank R A ≤ algebraRank R (A × B) := by
  rw [algebraRank_eq (prodBasis (Module.finBasis R A) (Module.finBasis R B)), structureTensor_prod,
    algebraRank_eq (Module.finBasis R A)]
  exact tensorRank_le_directSum_left _ _

/-- The rank of a product is at least the rank of the second factor. -/
theorem algebraRank_le_prod_right : algebraRank R B ≤ algebraRank R (A × B) := by
  rw [algebraRank_eq (prodBasis (Module.finBasis R A) (Module.finBasis R B)), structureTensor_prod,
    algebraRank_eq (Module.finBasis R B)]
  exact tensorRank_le_directSum_right _ _

end Rank

end OpenTanuki
