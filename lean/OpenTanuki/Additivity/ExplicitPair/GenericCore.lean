import OpenTanuki.Additivity.ExplicitPair.Assertions
import OpenTanuki.Algebra.CoordinateDerivations
import OpenTanuki.Tensor.FieldChange

/-!
# The explicit pair: modified cores with generic entries

The modified cores of a shape depend only on the core factors `x s i h`. Their coordinates are the
core entries `(x s i h)_d`, indexed by a side `s`, a mode `i`, a term `h` and a coordinate `d`
of the base of mode `i`. Each modified core is a sum of pure tensors whose factors are core
factors or images of core factors under the maps `L_i`. Hence a ring homomorphism maps a modified
core to the modified core of the image parameters and the image maps.

In the generic setting the core entries are independent variables `z_{s,i,h,d}` over `ℚ`. Let
`ℚ(z)` be the field of rational functions in these variables and let `F` be its algebraic
closure. The generic parameters over `F` have the variables as core entries, and keep the integer
signatures and matrices `M` of the explicit pair, which do not enter the modified cores. The
generic form of assertion 1 says that every modified core of either side, with arbitrary maps
`L_i` over `F`, has rank at least `27` over `F`. It is stated here as a proposition and is not
proved. Since rank can only drop under a field extension, the generic assertion over `F` implies
the same bound over `ℚ(z)` for maps with entries in `ℚ(z)`.

In `F` the core entries are algebraically independent over `ℚ`, and `F` is algebraic over the
subfield they generate. Hence `F` carries the coordinate derivations `∂/∂z_{s,i,h,d}`, and the
transcendence degree over `ℚ` of finitely many elements of `F` is the rank of their matrix of
derivatives.
-/

namespace OpenTanuki.Additivity.ExplicitPair

open Finset Matrix MvPolynomial

/-! ## Core entries and ring homomorphisms -/

/-- The core entries of a shape `S`: a side `s`, a mode `i`, a term `h < q` and a coordinate `d`
of the base of mode `i`, standing for the entry `(x s i h)_d`. -/
abbrev Shape.CoreVar (S : Shape) : Type := (_ : Fin 2) × (i : Fin 3) × Fin S.q × Fin (S.n i)

namespace Params

variable {S : Shape}

section Core

variable {R : Type*}

/-- The parameters `P` with the core entries replaced by `v`: the factor `x s i h` becomes the
vector `d ↦ v (s, i, h, d)`, and the signatures and matrices `M` are those of `P`. -/
def withCore (P : Params S R) (v : S.CoreVar → R) : Params S R :=
  { P with x := fun s i h d => v ⟨s, i, h, d⟩ }

@[simp] theorem withCore_x (P : Params S R) (v : S.CoreVar → R) (s : Fin 2) (i : Fin 3)
    (h : Fin S.q) (d : Fin (S.n i)) : (P.withCore v).x s i h d = v ⟨s, i, h, d⟩ := rfl

end Core

section Ring

variable {R : Type*} [CommRing R]

/-- A modified core depends only on the core factors: parameters with the same core factors have
the same modified cores. -/
theorem modifiedCore_congr {P P' : Params S R} (h : P.x = P'.x) (s : Fin 2)
    (L₀ : Matrix (Fin (S.n 0)) (Fin (S.n 0)) R) (L₁ : Matrix (Fin (S.n 1)) (Fin (S.n 1)) R)
    (L₂ : Matrix (Fin (S.n 2)) (Fin (S.n 2)) R) :
    P.modifiedCore s L₀ L₁ L₂ = P'.modifiedCore s L₀ L₁ L₂ := by
  rw [modifiedCore_eq_sum, modifiedCore_eq_sum, h]

variable {S' : Type*} [CommRing S'] (f : R →+* S')

/-- A ring homomorphism `f` maps the modified core of `P` with maps `L_i` to the modified core of
the image parameters with the image maps. -/
theorem tmap_modifiedCore (P : Params S R) (s : Fin 2)
    (L₀ : Matrix (Fin (S.n 0)) (Fin (S.n 0)) R) (L₁ : Matrix (Fin (S.n 1)) (Fin (S.n 1)) R)
    (L₂ : Matrix (Fin (S.n 2)) (Fin (S.n 2)) R) :
    tmap f (P.modifiedCore s L₀ L₁ L₂) =
      (P.map f).modifiedCore s (L₀.map f) (L₁.map f) (L₂.map f) := by
  rw [modifiedCore_eq_sum, modifiedCore_eq_sum, tmap_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp only [tmap_add, tmap_pure, vmap_mulVec]
  rfl

end Ring

end Params

/-! ## The generic parameters of the explicit pair -/

namespace Explicit

/-- The field `ℚ(z)` of rational functions in the core entries `z_{s,i,h,d}` of the explicit
pair. -/
abbrev RatFuncField : Type := FractionRing (MvPolynomial explicitShape.CoreVar ℚ)

/-- The algebraic closure `F` of the field `ℚ(z)` of rational functions in the core entries. -/
abbrev GenericField : Type := RatFuncClosure ℚ explicitShape.CoreVar

/-- The generic parameters over `ℚ(z)`: the core entries are the variables `z_{s,i,h,d}`, and the
signatures and matrices `M` are the integer ones. -/
noncomputable def ratFuncParams : Params explicitShape RatFuncField :=
  (explicitParamsIn RatFuncField).withCore fun v =>
    algebraMap _ _ (X v : MvPolynomial explicitShape.CoreVar ℚ)

/-- The generic parameters over the algebraic closure `F` of `ℚ(z)`: the core entries are the
variables `z_{s,i,h,d}`, and the signatures and matrices `M` are the integer ones. -/
noncomputable def genericParams : Params explicitShape GenericField :=
  (explicitParamsIn GenericField).withCore (closureVar ℚ explicitShape.CoreVar)

/-- The core entries of the generic parameters are the variables `z_{s,i,h,d}`. -/
theorem genericParams_x (s : Fin 2) (i : Fin 3) (h : Fin 53) (d : Fin (explicitShape.n i)) :
    genericParams.x s i h d = closureVar ℚ explicitShape.CoreVar ⟨s, i, h, d⟩ := rfl

/-- The core entries of the generic parameters are algebraically independent over `ℚ`. -/
theorem algebraicIndependent_genericParams :
    AlgebraicIndependent ℚ fun v : explicitShape.CoreVar =>
      genericParams.x v.1 v.2.1 v.2.2.1 v.2.2.2 := by
  convert algebraicIndependent_closureVar ℚ explicitShape.CoreVar using 1 <;>
    first | rfl | exact Subsingleton.elim _ _

/-- The algebraic closure `F` of `ℚ(z)` is algebraic over the subfield generated by the core
entries of the generic parameters. -/
theorem isAlgebraic_genericParams (y : GenericField) :
    IsAlgebraic (IntermediateField.adjoin ℚ
      (Set.range fun v : explicitShape.CoreVar =>
        genericParams.x v.1 v.2.1 v.2.2.1 v.2.2.2)) y := by
  have h := isAlgebraic_adjoin_closureVar ℚ explicitShape.CoreVar y
  have hr : (Set.range fun v : explicitShape.CoreVar => genericParams.x v.1 v.2.1 v.2.2.1 v.2.2.2) =
      Set.range (closureVar ℚ explicitShape.CoreVar) := rfl
  rw [hr]
  -- The two `ℚ`-algebra structures on `F` are equal, since there is only one.
  generalize (DivisionRing.toRatAlgebra : Algebra ℚ GenericField) = I
  obtain rfl : I = @AlgebraicClosure.instAlgebra RatFuncField _ ℚ _ OreLocalization.instAlgebra :=
    Subsingleton.elim _ _
  exact h

/-- The modified core of side `s` of the explicit pair with generic core entries, over the
algebraic closure `F` of `ℚ(z)`, with maps `L₀`, `L₁`, `L₂` over `F`. -/
noncomputable abbrev genericModifiedCore (s : Fin 2) (L₀ : Matrix (Fin 12) (Fin 12) GenericField)
    (L₁ : Matrix (Fin 12) (Fin 12) GenericField) (L₂ : Matrix (Fin 13) (Fin 13) GenericField) :
    Tensor 12 12 13 GenericField :=
  genericParams.modifiedCore s L₀ L₁ L₂

/-- Assertion 1 with generic core entries: over the algebraic closure `F` of `ℚ(z)`, every
modified core of either side, with arbitrary maps `L₀`, `L₁`, `L₂` over `F`, has rank at least
`27` over `F`. This is the generic form of `Explicit.Assertion₁`. -/
def GenericAssertion₁ : Prop :=
  ∀ (s : Fin 2) (L₀ : Matrix (Fin 12) (Fin 12) GenericField)
    (L₁ : Matrix (Fin 12) (Fin 12) GenericField) (L₂ : Matrix (Fin 13) (Fin 13) GenericField),
    27 ≤ tensorRank (genericModifiedCore s L₀ L₁ L₂)

/-- The generic parameters over `F` are the image of the generic parameters over `ℚ(z)`. -/
theorem ratFuncParams_map :
    (ratFuncParams.map (algebraMap RatFuncField GenericField)).x = genericParams.x := rfl

/-- The generic assertion over `F` gives the bound over `ℚ(z)`. If every modified core with
generic core entries has rank at least `27` over the algebraic closure `F` of `ℚ(z)`, then every
modified core of either side with maps `L_i` over `ℚ(z)` has rank at least `27` over `ℚ(z)`. -/
theorem GenericAssertion₁.ratFunc (h : GenericAssertion₁) (s : Fin 2)
    (L₀ : Matrix (Fin (explicitShape.n 0)) (Fin (explicitShape.n 0)) RatFuncField)
    (L₁ : Matrix (Fin (explicitShape.n 1)) (Fin (explicitShape.n 1)) RatFuncField)
    (L₂ : Matrix (Fin (explicitShape.n 2)) (Fin (explicitShape.n 2)) RatFuncField) :
    27 ≤ tensorRank (ratFuncParams.modifiedCore s L₀ L₁ L₂) := by
  set f := algebraMap RatFuncField GenericField
  have e : tmap f (ratFuncParams.modifiedCore s L₀ L₁ L₂) =
      genericParams.modifiedCore s (L₀.map f) (L₁.map f) (L₂.map f) := by
    rw [Params.tmap_modifiedCore]
    exact Params.modifiedCore_congr (P := ratFuncParams.map f) (P' := genericParams)
      ratFuncParams_map s _ _ _
  have h27 : 27 ≤ tensorRank (genericParams.modifiedCore s (L₀.map f) (L₁.map f) (L₂.map f)) :=
    h s _ _ _
  rw [← e] at h27
  exact h27.trans (tensorRank_map_le f _)

end Explicit

end OpenTanuki.Additivity.ExplicitPair
