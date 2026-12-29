import MatrixAlgebras.R017773.Target
import OpenTanuki.Standard.Strassen
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Specialize the finite list of coefficients through a residue field.
This argument does not require an embedding of the entire source field. -/
namespace MatrixAlgebras.R017773
open OpenTanuki

/-- A nonzero finite type rational algebra has a point over each algebraically
closed field of characteristic zero. -/
theorem specialization (R L : Type*) [CommRing R] [Nontrivial R] [Algebra ℚ R]
    [Algebra.FiniteType ℚ R] [Field L] [CharZero L] [IsAlgClosed L] :
    Nonempty (R →+* L) := by
  obtain ⟨I,hI⟩ := Ideal.exists_maximal R
  let : Field (R ⧸ I) := Ideal.Quotient.field I
  let : Module.Finite ℚ (R ⧸ I) := finite_of_finite_type_of_isJacobsonRing ℚ (R ⧸ I)
  let f : (R ⧸ I) →ₐ[ℚ] L := IsAlgClosed.lift
  exact ⟨f.toRingHom.comp (Ideal.Quotient.mk I)⟩

/-- A decomposition over a characteristic-zero field can be specialized
coefficient by coefficient to any algebraically closed field of characteristic zero. -/
theorem specialize_matMul {K : Type*} [Field K] [CharZero K]
    (L : Type*) [Field L] [CharZero L] [IsAlgClosed L] {m n p r : ℕ}
    (d : Decomposition (Tensor.matMul (R := K) m n p) r) :
    Nonempty (Decomposition (Tensor.matMul (R := L) m n p) r) := by
  let a := Function.uncurry d.a
  let b := Function.uncurry d.b
  let c := Function.uncurry d.c
  let S := Set.range a ∪ Set.range b ∪ Set.range c
  have hs : S.Finite :=
    ((Set.finite_range a).union (Set.finite_range b)).union (Set.finite_range c)
  let R := Algebra.adjoin ℚ S
  let : Algebra.FiniteType ℚ R := Algebra.FiniteType.adjoin_of_finite hs
  let A : Fin r → Vec (m*n) R := fun t i =>
    ⟨d.a t i, Algebra.subset_adjoin (Set.mem_union_left _ (Set.mem_union_left _ ⟨(t,i),rfl⟩))⟩
  let B : Fin r → Vec (n*p) R := fun t j =>
    ⟨d.b t j, Algebra.subset_adjoin (Set.mem_union_left _ (Set.mem_union_right _ ⟨(t,j),rfl⟩))⟩
  let C : Fin r → Vec (m*p) R := fun t o =>
    ⟨d.c t o, Algebra.subset_adjoin (Set.mem_union_right _ ⟨(t,o),rfl⟩)⟩
  have coeff : ∀ i j o, Tensor.matMul (R := R) m n p i j o = ∑ t, A t i * B t j * C t o := by
    intro i j o
    apply (show Function.Injective R.val from fun _ _ h => Subtype.ext h)
    rw [map_sum]
    simp only [map_mul]
    have heq := congrFun (congrFun (congrFun (Tensor.matMul_map R.val.toRingHom m n p) i) j) o
    exact heq.trans (d.coefficients i j o)
  let E : Decomposition (Tensor.matMul (R := R) m n p) r := ⟨A,B,C,coeff⟩
  obtain ⟨f⟩ := specialization R L
  exact ⟨Tensor.matMul_map f m n p ▸ E.map f⟩

theorem rank_closed_le (K L : Type*) [Field K] [CharZero K] [Field L] [CharZero L]
    [IsAlgClosed L] (m n p : ℕ) :
    tensorRank (Tensor.matMul (R := L) m n p) ≤ tensorRank (Tensor.matMul (R := K) m n p) := by
  obtain ⟨d⟩ := tensorRank_le_iff.mp (le_refl (tensorRank (Tensor.matMul (R := K) m n p)))
  exact tensorRank_le_iff.mpr (specialize_matMul L d)

/-- The complex matrix multiplication rank is a lower bound over every
characteristic-zero field, including fields of arbitrary cardinality. -/
theorem complex_le_charZero (K : Type*) [Field K] [CharZero K] :
    tensorRank (Tensor.matMul (R := ℂ) 3 3 3) ≤ tensorRank (Tensor.matMul (R := K) 3 3 3) :=
  rank_closed_le K ℂ 3 3 3

theorem closed_eq_complex (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] :
    tensorRank (Tensor.matMul (R := K) 3 3 3) = tensorRank (Tensor.matMul (R := ℂ) 3 3 3) :=
  le_antisymm (rank_closed_le ℂ K 3 3 3) (complex_le_charZero K)

end MatrixAlgebras.R017773
