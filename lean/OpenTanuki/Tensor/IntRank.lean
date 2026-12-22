import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.Localization.FractionRing

/-! The integral column span gives a rank-sized integral factorization of a matrix.
Its rank bounds the rank after casting to any field and equals the rank over the rationals. -/

namespace OpenTanuki

open Matrix Module
open scoped nonZeroDivisors

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Over a principal ideal domain a matrix factors through a space of dimension its rank. -/
theorem exists_matrix_rank_factorization {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (A : Matrix ι κ R) :
    ∃ B : Matrix ι (Fin A.rank) R, ∃ C : Matrix (Fin A.rank) κ R, B * C = A := by
  let W := Submodule.span R (Set.range A.col)
  obtain ⟨r, b⟩ := W.basisOfPid (Pi.basisFun R ι)
  have hr : A.rank = r := by
    rw [Matrix.rank_eq_finrank_span_cols]
    simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis b
  subst r
  let w (j : κ) : W := ⟨A.col j, Submodule.subset_span (Set.mem_range_self j)⟩
  refine ⟨fun i t => (b t).val i, fun t j => b.repr (w j) t, ?_⟩
  funext i j
  change (∑ t, (b t).val i * b.repr (w j) t) = A i j
  have he := congrArg (fun x : W => x.val i) (b.sum_repr (w j))
  simpa only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
    mul_comm, w, Matrix.col_apply] using he

/-- Reduction of an integer matrix to any field can only decrease its rank. -/
theorem matrix_rank_intCast_le (A : Matrix ι κ ℤ) (F : Type*) [Field F] :
    (A.map (Int.castRingHom F)).rank ≤ A.rank := by
  obtain ⟨B, C, h⟩ := exists_matrix_rank_factorization A
  calc
    _ = ((B * C).map (Int.castRingHom F)).rank := by rw [h]
    _ ≤ Fintype.card (Fin A.rank) := by
      rw [Matrix.map_mul]
      exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)
    _ = A.rank := Fintype.card_fin _

/-- The integral rank of a matrix equals its rank over the rationals. -/
theorem matrix_rank_int_eq_rat (A : Matrix ι κ ℤ) :
    A.rank = (A.map (Int.castRingHom ℚ)).rank := by
  classical
  refine le_antisymm ?_ (matrix_rank_intCast_le A ℚ)
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  let W := Submodule.span ℤ (Set.range A.col)
  let V := Submodule.span ℚ (Set.range (A.map (Int.castRingHom ℚ)).col)
  let f : (ι → ℤ) →ₗ[ℤ] (ι → ℚ) :=
    LinearMap.pi fun i => (Algebra.linearMap ℤ ℚ).comp (LinearMap.proj i)
  have hf : W ≤ (V.restrictScalars ℤ).comap f := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span (Set.mem_range_self j)
  let g : W →ₗ[ℤ] V :=
    { toFun := fun w => ⟨f w.val, hf w.prop⟩
      map_add' := fun _ _ => Subtype.ext (f.map_add _ _)
      map_smul' := fun _ _ => Subtype.ext (f.map_smul _ _) }
  have hg : Function.Injective g := by
    intro a b hab
    apply Subtype.ext
    funext i
    exact Int.cast_injective (α := ℚ) (congrArg (fun v : V => v.val i) hab)
  obtain ⟨r, b⟩ := W.basisOfPid (Pi.basisFun ℤ ι)
  have hZ : LinearIndependent ℤ (g ∘ b) := b.linearIndependent.map' g (LinearMap.ker_eq_bot.mpr hg)
  have hQ : LinearIndependent ℚ (g ∘ b) := hZ.localization ℚ ℤ⁰
  calc
    finrank ℤ W = r := by simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis b
    _ ≤ finrank ℚ V := by simpa only [Fintype.card_fin] using hQ.fintype_card_le_finrank

end OpenTanuki
