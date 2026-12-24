import OpenTanuki.RepresentationTheory.Lie
import Mathlib.Algebra.Lie.Weights.Basic
import Mathlib.Algebra.Lie.DirectSum
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.DirectSum.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! Integral weights in an ordered Cartan basis and their formal characters.
Weight bases compute the multiplicities of the corresponding simultaneous eigenspaces. -/

namespace OpenTanuki.RepresentationTheory

open scoped BigOperators DirectSum TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A finite multiset of integral weights in simple coroot coordinates. -/
abbrev FormalCharacter (l : ℕ) := (Fin l → ℤ) →₀ ℕ

namespace FormalCharacter

/-- The multiset of a finite indexed list of weights, counting repetitions. -/
def ofWeights {l : ℕ} {ι : Type*} [Fintype ι] (w : ι → Fin l → ℤ) : FormalCharacter l :=
  { support := Finset.univ.image w
    toFun := fun μ => (Finset.univ.filter fun i => w i = μ).card
    mem_support_toFun := fun μ => (Finset.fiber_card_ne_zero_iff_mem_image Finset.univ w μ).symm }

theorem ofWeights_eq_sum {l : ℕ} {ι : Type*} [Fintype ι] (w : ι → Fin l → ℤ) :
    ofWeights w = ∑ i, Finsupp.single (w i) 1 := by
  ext μ
  simp [ofWeights, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole]

/-- The Laurent polynomial whose monomials are the weights. -/
def laurent {l : ℕ} (c : FormalCharacter l) : AddMonoidAlgebra ℕ (Fin l → ℤ) :=
  AddMonoidAlgebra.ofCoeff c

@[simp] theorem laurent_ofWeights {l : ℕ} {ι : Type*} [Fintype ι] (w : ι → Fin l → ℤ) :
    (ofWeights w).laurent = ∑ i, AddMonoidAlgebra.single (w i) 1 := by
  simp only [ofWeights_eq_sum, laurent, AddMonoidAlgebra.ofCoeff_sum, AddMonoidAlgebra.ofCoeff_single]

@[simp] theorem ofWeights_apply {l : ℕ} {ι : Type*} [Fintype ι] (w : ι → Fin l → ℤ)
    (μ : Fin l → ℤ) :
    ofWeights w μ = Fintype.card {i : ι // w i = μ} := by
  exact (Fintype.card_subtype _).symm

end FormalCharacter

/-- A weight is dominant in the basis dual to the simple coroots if each coordinate is nonnegative. -/
def IsDominantWeight {l : ℕ} (μ : Fin l → ℤ) : Prop := ∀ i, 0 ≤ μ i

/-- The simple root whose pairings with simple coroots are the indicated row of the Cartan matrix. -/
def simpleRootWeight {l : ℕ} (cartan : Matrix (Fin l) (Fin l) ℤ) (i : Fin l) : Fin l → ℤ :=
  cartan i

section WeightSpaces

variable {K L V : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V] {l : ℕ}

/-- The simultaneous eigenspace of the chosen Cartan coordinates at an integral weight. -/
def integralWeightSpace (h : Fin l → L) (μ : Fin l → ℤ) : Submodule K V :=
  ⨅ j, (LieModule.toEnd K L V (h j)).eigenspace (μ j : K)

@[simp] theorem mem_integralWeightSpace (h : Fin l → L) (μ : Fin l → ℤ) (v : V) :
    v ∈ integralWeightSpace (K := K) h μ ↔ ∀ j, ⁅h j, v⁆ = (μ j : K) • v := by
  simp [integralWeightSpace]

/-- On an ordered basis of a Lie algebra, the coordinate eigenspace equals its Mathlib weight space. -/
theorem integralWeightSpace_eq_weightSpace (b : Module.Basis (Fin l) K L) (μ : Fin l → ℤ) :
    integralWeightSpace (V := V) b μ =
      (LieModule.weightSpace V (b.constr K fun j => (μ j : K))).toSubmodule := by
  ext v
  rw [mem_integralWeightSpace, LieSubmodule.mem_toSubmodule, LieModule.mem_weightSpace]
  constructor
  · intro hv
    let a : L →ₗ[K] V := (LieModule.toEnd K L V).toLinearMap.flip v
    let c : L →ₗ[K] V := (b.constr K fun j => (μ j : K)).smulRight v
    have e : a = c := b.ext fun j => by
      change ⁅b j, v⁆ = (b.constr K fun j => (μ j : K)) (b j) • v
      simpa using hv j
    exact fun x => DFunLike.congr_fun e x
  · intro hv j
    simpa using hv (b j)

/-- An ordered basis of joint eigenvectors with integral weights in the chosen coordinates. -/
structure IntegralWeightBasis (h : Fin l → L) (ι : Type*) where
  /-- The underlying module basis. -/
  basis : Module.Basis ι K V
  /-- The simultaneous eigenvalues on each basis vector. -/
  weight : ι → Fin l → ℤ
  /-- Each chosen Cartan element acts on each basis vector by its weight coordinate. -/
  lie_basis (j : Fin l) (i : ι) : ⁅h j, basis i⁆ = (weight i j : K) • basis i

end WeightSpaces

namespace IntegralWeightBasis

open Module

section Character

variable {K L V W : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]
  [AddCommGroup W] [Module K W] [LieRingModule L W] [LieModule K L W]
  {l : ℕ} {h : Fin l → L} {ι κ : Type*}

/-- The formal character of a finite integral weight basis. -/
def character [Fintype ι] (b : IntegralWeightBasis (K := K) (V := V) h ι) : FormalCharacter l :=
  FormalCharacter.ofWeights b.weight

end Character

section Dimension

variable {K L V ι : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]
  {l : ℕ} {h : Fin l → L}

/-- The multiplicity at each weight is the dimension of its simultaneous eigenspace. -/
theorem character_apply_eq_finrank [Fintype ι]
    (b : IntegralWeightBasis (K := K) (V := V) h ι) (μ : Fin l → ℤ) :
    b.character μ = finrank K (integralWeightSpace (K := K) (V := V) h μ) := by
  classical
  let v : {i : ι // b.weight i = μ} → V := fun i => b.basis i.1
  have hc (j : Fin l) (i : ι) :
      (b.basis.coord i).comp (LieModule.toEnd K L V (h j)) =
        (b.weight i j : K) • b.basis.coord i := by
    apply b.basis.ext
    intro k
    by_cases hk : k = i
    · subst k
      simp [b.lie_basis, Module.Basis.coord_apply]
    · simp [b.lie_basis, Module.Basis.coord_apply, hk]
  have hs : Submodule.span K (Set.range v) = integralWeightSpace (K := K) (V := V) h μ := by
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      apply (mem_integralWeightSpace (K := K) h μ (v i)).2
      intro j
      simpa only [v, i.2] using b.lie_basis j i.1
    · intro x hx
      rw [mem_integralWeightSpace] at hx
      rw [← b.basis.sum_repr x]
      apply Submodule.sum_mem
      intro i _
      by_cases hi : b.weight i = μ
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
      · have hz : b.basis.repr x i = 0 := by
          by_contra hxi
          apply hi
          funext j
          apply Int.cast_injective (α := K)
          apply mul_right_cancel₀ hxi
          simpa [hx j, Module.Basis.coord_apply, mul_comm] using (DFunLike.congr_fun (hc j i) x).symm
        rw [hz, zero_smul]
        exact zero_mem _
  have hi : LinearIndependent K v := b.basis.linearIndependent.comp _ Subtype.val_injective
  rw [character, FormalCharacter.ofWeights_apply, ← hs, finrank_span_eq_card hi]

end Dimension

variable {K L V W : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]
  [AddCommGroup W] [Module K W] [LieRingModule L W] [LieModule K L W]
  {l : ℕ} {h : Fin l → L} {ι κ : Type*}

/-- A tensor product basis has the sum of the weights in its two factors. -/
noncomputable def tensorProduct (b : IntegralWeightBasis (K := K) (V := V) h ι)
    (c : IntegralWeightBasis (K := K) (V := W) h κ) :
    IntegralWeightBasis (K := K) (V := V ⊗[K] W) h (ι × κ) where
  basis := b.basis.tensorProduct c.basis
  weight p := b.weight p.1 + c.weight p.2
  lie_basis j p := by
    simp only [Module.Basis.tensorProduct_apply', TensorProduct.LieModule.lie_tmul_right,
      b.lie_basis, c.lie_basis, TensorProduct.smul_tmul, TensorProduct.tmul_smul,
      ← add_smul, Pi.add_apply, Int.cast_add]

/-- The formal character of a tensor product is the product of its Laurent polynomials. -/
theorem character_tensorProduct [Fintype ι] [Fintype κ]
    (b : IntegralWeightBasis (K := K) (V := V) h ι)
    (c : IntegralWeightBasis (K := K) (V := W) h κ) :
    (b.tensorProduct c).character.laurent = b.character.laurent * c.character.laurent := by
  simp only [character, FormalCharacter.laurent_ofWeights, tensorProduct, Finset.sum_mul,
    Finset.mul_sum, AddMonoidAlgebra.single_mul_single, mul_one, Fintype.sum_prod_type]
  exact Finset.sum_comm

section DirectSum

variable {β : Type*} [DecidableEq β] {U : β → Type*} {I : β → Type*}
  [∀ j, AddCommGroup (U j)] [∀ j, Module K (U j)]
  [∀ j, LieRingModule L (U j)] [∀ j, LieModule K L (U j)]

/-- The weight basis of a direct sum is the union of the weight bases of its summands. -/
noncomputable def directSum (b : ∀ j, IntegralWeightBasis (K := K) (V := U j) h (I j)) :
    IntegralWeightBasis (K := K) (V := ⨁ j, U j) h (Σ j, I j) where
  basis := DFinsupp.basis fun j => (b j).basis
  weight i := (b i.1).weight i.2
  lie_basis j i := by
    have hb : (DFinsupp.basis fun k => (b k).basis) i = DFinsupp.single i.1 ((b i.1).basis i.2) := by
      rw [DFinsupp.basis, Module.Basis.coe_ofRepr]
      change DFinsupp.mapRange (fun k x => (b k).basis.repr.symm x)
        (fun k => map_zero (b k).basis.repr.symm)
        (sigmaFinsuppEquivDFinsupp (Finsupp.single i 1)) = _
      rw [sigmaFinsuppEquivDFinsupp_single, DFinsupp.mapRange_single,
        Module.Basis.repr_symm_single_one]
    rw [hb, DirectSum.single_eq_lof K]
    have he := LieModuleHom.map_lie (DirectSum.lieModuleOf K β L U i.1) (h j) ((b i.1).basis i.2)
    simpa only [(b i.1).lie_basis, map_smul, DirectSum.lieModuleOf, LieModuleHom.coe_mk]
      using he.symm

omit [LieAlgebra K L] [∀ j, LieModule K L (U j)] in
/-- Formal characters add under finite direct sums. -/
theorem character_directSum [Fintype β] [∀ j, Fintype (I j)]
    (b : ∀ j, IntegralWeightBasis (K := K) (V := U j) h (I j)) :
    (directSum b).character = ∑ j, (b j).character := by
  simp only [character, FormalCharacter.ofWeights_eq_sum, directSum, Fintype.sum_sigma]

end DirectSum

section Equivalence

variable {F L₀ X Y I J : Type*} [Field F] [CharZero F] [LieRing L₀] [LieAlgebra F L₀]
  [AddCommGroup X] [Module F X] [LieRingModule L₀ X]
  [AddCommGroup Y] [Module F Y] [LieRingModule L₀ Y] [LieModule F L₀ Y]
  {r : ℕ} {a : Fin r → L₀}

/-- Equivalent Lie modules have equal formal characters in the same Cartan coordinates. -/
theorem character_eq_of_equiv [Fintype I] [Fintype J]
    (b : IntegralWeightBasis (K := F) (V := X) a I)
    (c : IntegralWeightBasis (K := F) (V := Y) a J) (e : X ≃ₗ⁅F,L₀⁆ Y) :
    b.character = c.character := by
  let d : IntegralWeightBasis (K := F) (V := Y) a I :=
    { basis := b.basis.map e.toLinearEquiv
      weight := b.weight
      lie_basis := fun j i => by
        simp only [Module.Basis.map_apply]
        change ⁅a j, e.toLieModuleHom (b.basis i)⁆ =
          (b.weight i j : F) • e.toLieModuleHom (b.basis i)
        rw [← LieModuleHom.map_lie e.toLieModuleHom, b.lie_basis, map_smul] }
  change d.character = c.character
  ext μ
  simp only [character_apply_eq_finrank]

end Equivalence

end IntegralWeightBasis

end OpenTanuki.RepresentationTheory
