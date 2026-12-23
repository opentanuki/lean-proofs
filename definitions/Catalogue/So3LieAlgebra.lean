import Catalogue.Basic
import Mathlib.LinearAlgebra.CrossProduct

/-! The Lie algebra `so(3)` and its bracket: O000321 (so(3)) and M001112 (so(3) Lie bracket).

The Lie algebra `so(3)_R` is given by its structure constants, the Levi-Civita symbol, in the
basis `L_1, L_2, L_3`, so that its product is its bracket. In coordinates the bracket is the
cross product, which makes it a Lie algebra over `R`. -/

namespace Catalogue

open OpenTanuki Module

/-- The structure constants of `so(3)`: the Levi-Civita symbol `ε_abc`, which is `1` when
`(a, b, c)` is an even permutation of `(1, 2, 3)`, `-1` when it is an odd one, and `0` when two
indices agree, so that `[L_a, L_b] := ∑ c, ε_abc L_c`. -/
def So3LieAlgebra.tensor (R : Type*) [CommRing R] : Tensor 3 3 3 R :=
  fun a b c =>
    if (a, b, c) = (0, 1, 2) ∨ (a, b, c) = (1, 2, 0) ∨ (a, b, c) = (2, 0, 1) then 1
    else if (a, b, c) = (0, 2, 1) ∨ (a, b, c) = (2, 1, 0) ∨ (a, b, c) = (1, 0, 2) then -1
    else 0

/-- The Lie algebra `so(3)_R` over a commutative ring `R`: the free `R`-module with basis
`L_1, L_2, L_3` and bracket `[L_a, L_b] := ∑ c, ε_abc L_c`, the product of this type. -/
abbrev So3LieAlgebra (R : Type*) [CommRing R] : Type _ :=
  StructAlg R (So3LieAlgebra.tensor R)

/-- The basis `L_1, L_2, L_3` of `so(3)_R`. -/
noncomputable def So3LieAlgebra.basis (R : Type*) [CommRing R] :
    Basis (Fin 3) R (So3LieAlgebra R) :=
  StructAlg.basis

/-- The bracket of `so(3)_R` in coordinates is the cross product. -/
theorem So3LieAlgebra.equivFun_mul {R : Type*} [CommRing R] (u v : So3LieAlgebra R) :
    StructAlg.equivFun (u * v) = crossProduct (StructAlg.equivFun u) (StructAlg.equivFun v) := by
  rw [cross_apply]
  funext k
  rw [StructAlg.equivFun_apply, StructAlg.mul_apply]
  fin_cases k <;> simp [Fin.sum_univ_three, So3LieAlgebra.tensor] <;> ring

/-- The bracket of `so(3)_R` is alternating. -/
theorem So3LieAlgebra.mul_self {R : Type*} [CommRing R] (u : So3LieAlgebra R) : u * u = 0 :=
  StructAlg.equivFun.injective (by rw [So3LieAlgebra.equivFun_mul, cross_self, map_zero])

/-- The bracket of `so(3)_R` satisfies the Jacobi identity in Leibniz form. -/
theorem So3LieAlgebra.leibniz {R : Type*} [CommRing R] (u v w : So3LieAlgebra R) :
    u * (v * w) = u * v * w + v * (u * w) :=
  StructAlg.equivFun.injective (by
    simp only [map_add, So3LieAlgebra.equivFun_mul]
    exact leibniz_cross _ _ _)

/-- `so(3)_R` is a Lie ring whose bracket is its product. -/
instance So3LieAlgebra.instLieRing (R : Type*) [CommRing R] : LieRing (So3LieAlgebra R) :=
  StructAlg.lieRing So3LieAlgebra.mul_self So3LieAlgebra.leibniz

/-- `so(3)_R` is a Lie algebra over `R`. -/
instance So3LieAlgebra.instLieAlgebra (R : Type*) [CommRing R] : LieAlgebra R (So3LieAlgebra R) :=
  StructAlg.lieAlgebra So3LieAlgebra.mul_self So3LieAlgebra.leibniz

/-- The bracket of `so(3)_R`, the bilinear map `(u, v) ↦ [u, v]`, whose coordinates are those of
the cross product `u × v`. -/
noncomputable def so3LieBracket (R : Type*) [CommRing R] :
    So3LieAlgebra R →ₗ[R] So3LieAlgebra R →ₗ[R] So3LieAlgebra R :=
  LinearMap.mul R (So3LieAlgebra R)

/-- The bracket map of `so(3)_R` is the Lie bracket. -/
theorem so3LieBracket_apply {R : Type*} [CommRing R] (u v : So3LieAlgebra R) :
    so3LieBracket R u v = ⁅u, v⁆ :=
  rfl

end Catalogue
