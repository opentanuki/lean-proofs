import OpenTanuki.RepresentationTheory.Matrix
import Mathlib.RepresentationTheory.FinGroupCharZero
import Mathlib.Algebra.Group.ConjFinite
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Characters as functions of the conjugacy class. Averaging a positive definite Hermitian form
gives the relation between conjugation of a character value and inversion of its argument. -/

namespace OpenTanuki.RepresentationTheory

open scoped Matrix ComplexOrder

section ClassFunctions

variable {G K V : Type*} [Group G] [Field K] [AddCommGroup V] [Module K V]

/-- A character factors through the conjugacy classes of the group. -/
noncomputable def characterClass (ρ : Representation K G V) : ConjClasses G → K :=
  Quotient.lift ρ.character fun a b hab => by
    obtain ⟨c, rfl⟩ := isConj_iff.mp hab
    exact (ρ.char_conj a c).symm

@[simp] theorem characterClass_mk (ρ : Representation K G V) (g : G) :
    characterClass ρ (ConjClasses.mk g) = ρ.character g := rfl

end ClassFunctions

variable {G : Type*} [Group G] [Fintype G]

/-- The normalized Hermitian inner product of two complex class functions. -/
noncomputable def classInnerProduct (χ ψ : ConjClasses G → ℂ) : ℂ :=
  (Nat.card G : ℂ)⁻¹ * ∑ g : G, χ (ConjClasses.mk g) * star (ψ (ConjClasses.mk g))

private theorem trace_inv_eq_star {d : ℕ} (ρ : MatrixRep ℂ G d) (g : G) :
    Matrix.trace (ρ g⁻¹) = star (Matrix.trace (ρ g)) := by
  classical
  let form (h : G) := (ρ h)ᴴ * ρ h
  let B := ∑ h : G, form h
  have hpos : B.PosDef := by
    have he : (∑ h ∈ Finset.univ.erase (1 : G), form h) + form 1 = B :=
      Finset.sum_erase_add _ _ (Finset.mem_univ 1)
    have hp := Matrix.posSemidef_sum (Finset.univ.erase (1 : G))
      (fun h _ => Matrix.posSemidef_conjTranspose_mul_self (ρ h))
    have h1 : (form 1).PosDef := by
      simpa only [form, map_one, Matrix.conjTranspose_one, one_mul] using
        (Matrix.PosDef.one : (1 : Matrix (Fin d) (Fin d) ℂ).PosDef)
    exact he ▸ Matrix.PosDef.posSemidef_add hp h1
  have hstable : (ρ g)ᴴ * B * ρ g = B := by
    calc
      _ = ∑ h : G, form (h * g) := by
        simp only [B, form, Finset.mul_sum, Finset.sum_mul, map_mul, Matrix.conjTranspose_mul,
          mul_assoc]
      _ = B := Equiv.sum_comp (Equiv.mulRight g) form
  have ha : (ρ g)ᴴ * B = B * ρ g⁻¹ := by
    have hh := congrArg (fun M => M * ρ g⁻¹) hstable
    rwa [mul_assoc ((ρ g)ᴴ * B), ← map_mul, mul_inv_cancel, map_one, mul_one] at hh
  obtain ⟨U, hU⟩ := hpos.isUnit
  calc
    Matrix.trace (ρ g⁻¹) = Matrix.trace ((↑(U⁻¹) : Matrix (Fin d) (Fin d) ℂ) * (B * ρ g⁻¹)) := by
      rw [← mul_assoc, ← hU, Units.inv_mul, one_mul]
    _ = Matrix.trace ((↑(U⁻¹) : Matrix (Fin d) (Fin d) ℂ) * ((ρ g)ᴴ * B)) := by rw [ha]
    _ = Matrix.trace (ρ g)ᴴ := by
      rw [Matrix.trace_mul_comm, mul_assoc, ← hU, Units.mul_inv, mul_one]
    _ = _ := Matrix.trace_conjTranspose _

/-- The character at the inverse is the complex conjugate of the character. -/
theorem character_inv_eq_star {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (g : G) : ρ.character g⁻¹ = star (ρ.character g) := by
  let b := Module.finBasis ℂ V
  change LinearMap.trace ℂ V (ρ g⁻¹) = star (LinearMap.trace ℂ V (ρ g))
  rw [LinearMap.trace_eq_matrix_trace ℂ b, LinearMap.trace_eq_matrix_trace ℂ b]
  exact trace_inv_eq_star (MatrixRep.ofRepresentation b ρ) g

/-- The Hermitian product agrees with the normalized inverse-character sum. -/
theorem classInnerProduct_characters {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W) :
    classInnerProduct (characterClass ρ) (characterClass σ) =
      (Nat.card G : ℂ)⁻¹ * ∑ g : G, ρ.character g * σ.character g⁻¹ := by
  simp only [classInnerProduct, characterClass_mk, character_inv_eq_star]

open scoped Classical in
/-- The characters of irreducible complex representations are orthonormal. -/
theorem classInnerProduct_irreducible {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    [Representation.IsIrreducible ρ] [Representation.IsIrreducible σ] :
    classInnerProduct (characterClass ρ) (characterClass σ) =
      if Nonempty (σ.Equiv ρ) then 1 else 0 := by
  rw [classInnerProduct_characters]
  let _ := invertibleOfNonzero (NeZero.ne (Nat.card G : ℂ))
  exact Representation.char_orthonormal ρ σ

/-- A finite-dimensional complex representation is simple exactly when its character has norm one. -/
theorem simple_iff_classInnerProduct_eq_one {H : Type} [Group H] [Fintype H] (ρ : FDRep ℂ H) :
    CategoryTheory.Simple ρ ↔ classInnerProduct (characterClass ρ.ρ) (characterClass ρ.ρ) = 1 := by
  rw [FDRep.simple_iff_char_is_norm_one, classInnerProduct_characters,
    inv_mul_eq_one₀ (NeZero.ne (Nat.card H : ℂ))]
  exact eq_comm

/-- The norm-one test also applies directly to Mathlib's unbundled representations. -/
theorem isIrreducible_iff_classInnerProduct_eq_one {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) :
    Representation.IsIrreducible ρ ↔
      classInnerProduct (characterClass ρ) (characterClass ρ) = 1 := by
  constructor
  · intro h
    let _ := h
    classical
    rw [classInnerProduct_irreducible, ite_eq_left ⟨Representation.Equiv.refl ρ⟩]
  · intro h
    let A := MonoidAlgebra ℂ G
    let M := ρ.asModule
    let _ := invertibleOfNonzero (NeZero.ne (Nat.card G : ℂ))
    rw [classInnerProduct_characters, Representation.card_inv_mul_sum_char_mul_char_eq_finrank] at h
    have he : Module.finrank ℂ (Representation.IntertwiningMap ρ ρ) = 1 :=
      Nat.cast_injective (by simpa only [Nat.cast_one] using h)
    have hdim : Module.finrank ℂ (Module.End A M) = 1 :=
      (Representation.IntertwiningMap.equivAlgEnd (ρ := ρ)).toLinearEquiv.finrank_eq.symm.trans he
    have hV : Nontrivial M := not_subsingleton_iff_nontrivial.mp fun hs => by
      let _ := hs
      exact Nat.zero_ne_one ((Module.finrank_eq_zero_of_subsingleton ℂ (Module.End A M)).symm.trans hdim)
    apply (Representation.irreducible_iff_isSimpleModule_asModule ρ).mpr
    refine isSimpleModule_iff_toSpanSingleton_surjective.mpr ⟨hV, fun x hx => ?_⟩
    let N := A ∙ x
    obtain ⟨P, hP⟩ := exists_isCompl N
    let p : Module.End A M := N.projection P hP
    have hpx : p x = x := Submodule.projection_apply_left hP ⟨x, Submodule.mem_span_singleton_self x⟩
    have hp : p ≠ 0 := fun he => hx (hpx.symm.trans (congrArg (fun f : Module.End A M => f x) he))
    obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_nonzero' p hp).mp hdim (1 : Module.End A M)
    have htop : N = ⊤ := top_le_iff.mp fun y _ => by
      have hy := congrArg (fun f : Module.End A M => f y) ht
      change t • p y = y at hy
      rw [← hy, ← algebraMap_smul A]
      exact N.smul_mem _ (Submodule.projection_apply_mem hP y)
    apply LinearMap.range_eq_top.mp
    rw [← LinearMap.span_singleton_eq_range]
    exact htop

/-- The Frobenius–Schur indicator is the average of the character evaluated on squares. -/
noncomputable def frobeniusSchurIndicator (χ : ConjClasses G → ℂ) : ℂ :=
  (Nat.card G : ℂ)⁻¹ * ∑ g : G, χ (ConjClasses.mk (g * g))

end OpenTanuki.RepresentationTheory
