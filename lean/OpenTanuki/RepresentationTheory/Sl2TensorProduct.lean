import OpenTanuki.RepresentationTheory.Sl2Characters
import OpenTanuki.RepresentationTheory.Sl2Decompose
import OpenTanuki.RepresentationTheory.Sl2Semisimple
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! The formal characters of the canonical sl₂ modules and the uniqueness of their tensor-product
multiplicities. -/

namespace OpenTanuki.RepresentationTheory.Sl2

open scoped BigOperators DirectSum TensorProduct
open LieAlgebra.SpecialLinear

/-- The coroot acts on each divided-power vector with the corresponding integral weight. -/
noncomputable def weightBasis (R : Type*) [CommRing R] (n : ℕ) :
    IntegralWeightBasis (K := R) (V := V R n) (fun _ : Fin 1 => h R) (Fin (n + 1)) where
  basis := dividedPowerBasis R n
  weight := integralWeight n
  lie_basis _ i := by simp only [integralWeight, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
    Int.cast_natCast, lie_h_basis]

@[simp] theorem weightBasis_character (R : Type*) [CommRing R] (n : ℕ) :
    (weightBasis R n).character = formalCharacter n := rfl

/-- Equality of sums of highest-weight characters gives a weight-preserving reindexing. -/
theorem exists_equiv_of_sum_formalCharacter_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℕ) (b : κ → ℕ)
    (h : ∑ i, (formalCharacter (a i)).laurent = ∑ j, (formalCharacter (b j)).laurent) :
    ∃ e : ι ≃ κ, ∀ i, b (e i) = a i := by
  classical
  have hc : (∑ i, Finsupp.single (a i) 1 : ℕ →₀ ℕ) = ∑ j, Finsupp.single (b j) 1 := by
    apply linearIndependent_iff_injective_finsuppLinearCombination.mp
      formalCharacter_laurent_linearIndependent
    simpa only [map_sum, Finsupp.linearCombination_single, one_smul] using h
  have hn (n : ℕ) : Fintype.card {i // a i = n} = Fintype.card {j // b j = n} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole, Nat.cast_id] using
      DFunLike.congr_fun hc n
  let e (n : ℕ) := Fintype.equivOfCardEq (hn n)
  exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩

/-- Any highest-weight decomposition of the tensor product has the Clebsch–Gordan multiplicities. -/
theorem tensor_multiplicities (K : Type*) [Field K] [CharZero K] (m n : ℕ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℕ)
    (e : V K m ⊗[K] V K n ≃ₗ⁅K, sl (Fin 2) K⁆ ⨁ i, V K (a i)) :
    ∃ p : ι ≃ Fin (min m n + 1), ∀ i, a i = m + n - 2 * (p i).val := by
  let b := (weightBasis K m).tensorProduct (weightBasis K n)
  let c := IntegralWeightBasis.directSum fun i => weightBasis K (a i)
  have hχ := congrArg FormalCharacter.laurent (b.character_eq_of_equiv c e)
  dsimp only [b, c] at hχ
  rw [IntegralWeightBasis.character_tensorProduct, IntegralWeightBasis.character_directSum] at hχ
  simp only [weightBasis_character, FormalCharacter.laurent, AddMonoidAlgebra.ofCoeff_sum] at hχ
  have hsum : ∑ i, (formalCharacter (a i)).laurent =
      ∑ k : Fin (min m n + 1), (formalCharacter (m + n - 2 * k.val)).laurent :=
    hχ.symm.trans (formalCharacter_laurent_mul m n)
  obtain ⟨p, hp⟩ := exists_equiv_of_sum_formalCharacter_eq a
    (fun k : Fin (min m n + 1) => m + n - 2 * k.val) hsum
  exact ⟨p, fun i => (hp i).symm⟩

/-- The sl₂ Clebsch–Gordan decomposition over a field of characteristic zero. -/
theorem tensor_equiv (K : Type*) [Field K] [CharZero K] (m n : ℕ) :
    Nonempty (V K m ⊗[K] V K n ≃ₗ⁅K, sl (Fin 2) K⁆
      ⨁ k : Fin (min m n + 1), V K (m + n - 2 * k.val)) := by
  let _ : FiniteDimensional K (V K m ⊗[K] V K n) :=
    ((dividedPowerBasis K m).tensorProduct (dividedPowerBasis K n)).finiteDimensional_of_finite
  obtain ⟨d, a, ⟨e⟩⟩ := exists_highestWeightDecomposition
    (K := K) (M := V K m ⊗[K] V K n) exists_isCompl
  obtain ⟨p, hp⟩ := tensor_multiplicities K m n a e
  let f := directSumLieEquivCongrLeft (R := K) (L := sl (Fin 2) K) (A := fun i => V K (a i)) p
  refine ⟨e.trans (f.trans ?_)⟩
  apply directSumLieEquiv
  intro k
  rw [show a (p.symm k) = m + n - 2 * k.val by simpa only [Equiv.apply_symm_apply] using hp (p.symm k)]

end OpenTanuki.RepresentationTheory.Sl2
