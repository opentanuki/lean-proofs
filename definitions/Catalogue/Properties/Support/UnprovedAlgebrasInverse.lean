import Catalogue.Properties.Transfer
import Mathlib.Basic.PEquiv
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Jacobson.Semiprimary
import Mathlib.Algebra.MonoidAlgebra.Basic

/-! Semisimplicity of the algebras of finite inverse monoids, for the partition
`unproved-algebras`.

Let `M` be a finite monoid represented faithfully by partial bijections `ρ s` of a finite set `X`,
with `ρ (s t) = ρ t ; ρ s` (first `ρ t`, then `ρ s`), and whose partial bijections are closed under
inversion: for every `s` some `s'` has `ρ s' = (ρ s)⁻¹`. Such a monoid is an inverse monoid, and
every finite inverse monoid has such a representation, for example the rook monoids and their
submonoids closed under inversion, and the wreath products `G ≀ R_n`.

* **The regular representation.** For `s, t ∈ M`, let `t` fit `s` when the image of `ρ t` lies in
  the domain of `ρ s` (`Fits`). The matrix `Λ s` indexed by `M × M` has entry `1` at `(s t, t)` for
  the `t` that fit `s` and `0` elsewhere (`regMatrix`). Then `Λ (s r) = Λ s Λ r` (`regMatrix_mul`),
  `Λ 1 = 1`, and the transpose of `Λ s` is `Λ s'` for the inverse `s'` (`regMatrix_transpose`). This
  is the Wagner-Preston representation, by partial bijections of `M` itself.
* **Faithfulness.** The matrices `Λ s` are linearly independent (`regMatrix_linearIndependent`):
  for an element `s` of a nonzero combination whose partial bijection `ρ s` has a largest domain,
  the column of the partial identity `s' s` has the entry of `s` at the row `s` and no other
  contribution, since a partial bijection `ρ r` with `s = r (s' s)` extends `ρ s`.
* **Semisimplicity.** Over a field `K` with a star operation for which `x* x = 0` only for `x = 0`
  and with an order compatible with the star, such as `ℝ` or `ℂ`, the algebra homomorphism
  `x ↦ ∑ x_s Λ s` from `K[M]` is injective and carries `x* := ∑ x_s* s'` to the conjugate transpose.
  For `x` in the Jacobson radical, `x* x` is nilpotent, so the trace of `(∑ x_s Λ s)ᴴ (∑ x_s Λ s)`,
  the sum of the squares of the moduli of its entries, vanishes, and `x = 0`. Hence `K[M]` is
  semisimple (`isSemisimple_monoidAlgebra`). This is Munn's theorem over `ℂ`. -/

namespace Catalogue.Properties.UnprovedAlgebras

open OpenTanuki Properties Finset Matrix

section InverseMonoid

variable {M : Type*} [Monoid M] {X : Type*}

/-- The partial bijection `ρ t` fits `ρ s`: the image of `ρ t` lies in the domain of `ρ s`. -/
def Fits (ρ : M → PEquiv X X) (s t : M) : Prop :=
  ∀ a b, ρ t a = some b → (ρ s b).isSome

/-- The hypotheses on a representation by partial bijections: the identity acts as the identity,
products act as composites (first the right factor), the representation is faithful, and the
partial bijections are closed under inversion. -/
structure IsInverseRep (ρ : M → PEquiv X X) : Prop where
  map_one : ρ 1 = PEquiv.refl X
  map_mul : ∀ s t, ρ (s * t) = (ρ t).trans (ρ s)
  injective : Function.Injective ρ
  exists_inv : ∀ s, ∃ s', ρ s' = (ρ s).symm

variable {ρ : M → PEquiv X X}

omit [Monoid M] in
/-- A composite of partial bijections applies the first and then the second. -/
theorem pequiv_trans_apply {Y Z : Type*} (f : PEquiv X Y) (g : PEquiv Y Z) (a : X) :
    f.trans g a = (f a).bind g := rfl

/-- `t` fits a product `s r` exactly when `t` fits `r` and `r t` fits `s`. -/
theorem fits_mul (h : IsInverseRep ρ) (s r t : M) :
    Fits ρ (s * r) t ↔ Fits ρ r t ∧ Fits ρ s (r * t) := by
  simp only [Fits, h.map_mul, pequiv_trans_apply]
  constructor
  · intro hf
    refine ⟨fun a b hab => ?_, fun a c hac => ?_⟩
    · have := hf a b hab
      cases hr : ρ r b with
      | none => simp [hr] at this
      | some c => simp
    · obtain ⟨b, hb, hbc⟩ := Option.bind_eq_some_iff.mp hac
      have := hf a b hb
      simpa [hbc] using this
  · rintro ⟨h1, h2⟩ a b hab
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (h1 a b hab)
    have := h2 a c (by simp [hab, hc])
    simpa [hc] using this

/-- For the inverse `s'` of `s` and `t` fitting `s`, `s t` fits `s'` and `s' (s t) = t`. -/
theorem fits_inv (h : IsInverseRep ρ) {s s' t : M} (hs' : ρ s' = (ρ s).symm) (ht : Fits ρ s t) :
    Fits ρ s' (s * t) ∧ s' * (s * t) = t := by
  refine ⟨fun a c hac => ?_, h.injective ?_⟩
  · rw [h.map_mul, pequiv_trans_apply] at hac
    obtain ⟨b, -, hbc⟩ := Option.bind_eq_some_iff.mp hac
    rw [hs']
    exact Option.isSome_iff_exists.mpr ⟨b, (PEquiv.eq_some_iff _).mpr hbc⟩
  · rw [h.map_mul, h.map_mul, hs']
    ext a b
    rw [pequiv_trans_apply, pequiv_trans_apply]
    cases hta : ρ t a with
    | none => simp
    | some c =>
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (ht a c hta)
      have hdc : (ρ s).symm d = some c := (PEquiv.eq_some_iff _).mpr hd
      simp [hd, hdc]

variable (K : Type*) [Field K]

open Classical in
/-- The matrix of `s` in the regular representation: the entry at `(u, t)` is `1` when `t` fits `s`
and `u = s t`, and `0` otherwise. -/
noncomputable def regMatrix (ρ : M → PEquiv X X) (s : M) : Matrix M M K :=
  Matrix.of fun u t => if Fits ρ s t ∧ u = s * t then 1 else 0

/-- The regular representation is multiplicative. -/
theorem regMatrix_mul [Fintype M] (h : IsInverseRep ρ) (s r : M) :
    regMatrix K ρ (s * r) = regMatrix K ρ s * regMatrix K ρ r := by
  classical
  ext u t
  rw [Matrix.mul_apply, Finset.sum_eq_single (r * t)]
  · simp only [regMatrix, Matrix.of_apply, fits_mul h, mul_assoc]
    by_cases h1 : Fits ρ r t
    · by_cases h2 : Fits ρ s (r * t) <;> by_cases h3 : u = s * (r * t) <;> simp [h1, h2, h3]
    · simp [h1]
  · intro v _ hv
    simp [regMatrix, hv]
  · simp

/-- The identity acts as the identity matrix. -/
theorem regMatrix_one [DecidableEq M] (h : IsInverseRep ρ) :
    regMatrix K ρ 1 = 1 := by
  classical
  ext u t
  have hf : Fits ρ 1 t := fun a b _ => by rw [h.map_one]; simp
  simp only [regMatrix, Matrix.of_apply, hf, true_and, one_mul, Matrix.one_apply]

/-- The transpose of the matrix of `s` is the matrix of its inverse. -/
theorem regMatrix_transpose (h : IsInverseRep ρ) {s s' : M}
    (hs' : ρ s' = (ρ s).symm) : (regMatrix K ρ s)ᵀ = regMatrix K ρ s' := by
  classical
  have hs : ρ s = (ρ s').symm := by rw [hs', PEquiv.symm_symm]
  ext t u
  simp only [Matrix.transpose_apply, regMatrix, Matrix.of_apply]
  have key : (Fits ρ s t ∧ u = s * t) ↔ (Fits ρ s' u ∧ t = s' * u) := by
    constructor
    · rintro ⟨ht, rfl⟩
      exact ⟨(fits_inv h hs' ht).1, (fits_inv h hs' ht).2.symm⟩
    · rintro ⟨hu, rfl⟩
      exact ⟨(fits_inv h hs hu).1, (fits_inv h hs hu).2.symm⟩
  exact if_congr key rfl rfl

/-- The number of points in the domain of the partial bijection `ρ s`. -/
noncomputable def domCard [Fintype X] (ρ : M → PEquiv X X) (s : M) : ℕ :=
  (univ.filter fun a => (ρ s a).isSome).card

/-- The matrices of the regular representation are linearly independent. -/
theorem regMatrix_linearIndependent [Fintype M] [Fintype X] (h : IsInverseRep ρ) (c : M → K)
    (hc : ∑ s, c s • regMatrix K ρ s = 0) : c = 0 := by
  classical
  by_contra hne
  have hS : (univ.filter fun s => c s ≠ 0).Nonempty := by
    obtain ⟨s, hs⟩ : ∃ s, c s ≠ 0 := by
      by_contra h'
      push Not at h'
      exact hne (funext h')
    exact ⟨s, by simp [hs]⟩
  obtain ⟨s, hsS, hmax⟩ := Finset.exists_max_image _ (domCard ρ) hS
  have hcs : c s ≠ 0 := by simpa using hsS
  obtain ⟨s', hs'⟩ := h.exists_inv s
  have hρe : ∀ a, ρ (s' * s) a = if (ρ s a).isSome then some a else none := by
    intro a
    rw [h.map_mul, hs', pequiv_trans_apply]
    cases hsa : ρ s a with
    | none => simp
    | some b => simp [(PEquiv.eq_some_iff _).mpr hsa]
  have hfit : Fits ρ s (s' * s) := by
    intro a b hab
    rw [hρe] at hab
    by_cases ha : (ρ s a).isSome
    · simp only [ha, ↓reduceIte, Option.some.injEq] at hab
      rw [← hab]
      exact ha
    · simp [ha] at hab
  have hse : s * (s' * s) = s := by
    apply h.injective
    rw [h.map_mul]
    ext a b
    rw [pequiv_trans_apply, hρe]
    by_cases ha : (ρ s a).isSome
    · simp only [ha, ↓reduceIte, Option.bind_some]
    · simp only [Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at ha
      simp [ha]
  have hentry := congrArg (fun A => A s (s' * s)) hc
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, regMatrix, Matrix.of_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero] at hentry
  rw [Finset.sum_eq_single s] at hentry
  · have hP : Fits ρ s (s' * s) ∧ s = s * (s' * s) := ⟨hfit, hse.symm⟩
    rw [ite_eq_left hP] at hentry
    exact hcs hentry
  · intro r _ hr
    by_cases hcr : c r = 0
    · simp [hcr]
    · rw [ite_eq_right_iff]
      rintro ⟨hfr, hsr⟩
      exfalso
      apply hr
      apply h.injective
      have hle : ∀ a b, ρ s a = some b → ρ r a = some b := by
        intro a b hab
        have := hab
        have ha : (ρ s a).isSome := by simp [hab]
        rw [hsr, h.map_mul, pequiv_trans_apply, hρe] at this
        simpa [ha] using this
      have hsub : (univ.filter fun a => (ρ s a).isSome) ⊆ (univ.filter fun a => (ρ r a).isSome) := by
        intro a ha
        simp only [mem_filter, mem_univ, true_and] at ha ⊢
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ha
        simp [hle a b hb]
      have hcard : domCard ρ r ≤ domCard ρ s := hmax r (by simp [hcr])
      have heq := Finset.eq_of_subset_of_card_le hsub hcard
      ext a b
      constructor
      · intro hrab
        have ha : a ∈ univ.filter fun a => (ρ s a).isSome := by
          rw [heq]
          simp only [mem_filter, mem_univ, true_and]
          exact Option.isSome_iff_exists.mpr ⟨b, hrab⟩
        simp only [mem_filter, mem_univ, true_and] at ha
        obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp ha
        have hrb' := hle a b' hb'
        rw [hrab, Option.some_inj] at hrb'
        rw [hrb']
        exact hb'
      · exact hle a b
  · simp

/-- The regular representation as a monoid homomorphism to the matrices indexed by `M`. -/
noncomputable def regHom [Fintype M] [DecidableEq M] (h : IsInverseRep ρ) : M →* Matrix M M K where
  toFun := regMatrix K ρ
  map_one' := regMatrix_one K h
  map_mul' := regMatrix_mul K h

/-- The algebra of a finite monoid with a faithful representation by partial bijections closed
under inversion, over a field such as `ℝ` or `ℂ` whose star operation satisfies `x* x = 0` only
for `x = 0` and is compatible with its order, is semisimple. -/
theorem isSemisimple_monoidAlgebra [Fintype M] [DecidableEq M] {K : Type*} [Field K] [StarRing K]
    [PartialOrder K] [StarOrderedRing K] [IsProperStar K] [Fintype X] (h : IsInverseRep ρ) :
    IsSemisimple (MonoidAlgebra K M) := by
  classical
  let Λ := MonoidAlgebra.lift K (Matrix M M K) M (regHom K h)
  have hΛ : ∀ x : MonoidAlgebra K M, Λ x = ∑ s, x.coeff s • regMatrix K ρ s := by
    intro x
    rw [MonoidAlgebra.lift_apply, Finsupp.sum_fintype _ _ (by simp)]
    rfl
  have hinj : ∀ x : MonoidAlgebra K M, Λ x = 0 → x = 0 := by
    intro x hx
    rw [hΛ] at hx
    have := regMatrix_linearIndependent K h (fun s => x.coeff s) hx
    rw [← MonoidAlgebra.coeff_eq_zero]
    ext s
    exact congrFun this s
  let inv : M → M := fun s => Classical.choose (h.exists_inv s)
  have hinv : ∀ s, ρ (inv s) = (ρ s).symm := fun s => Classical.choose_spec (h.exists_inv s)
  have hstar : ∀ x : MonoidAlgebra K M,
      Λ (∑ s, MonoidAlgebra.single (inv s) (star (x.coeff s))) = (Λ x)ᴴ := by
    intro x
    rw [map_sum, hΛ, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [MonoidAlgebra.lift_single, Matrix.conjTranspose_smul]
    show star (x.coeff s) • regMatrix K ρ (inv s) = _
    rw [← regMatrix_transpose K h (hinv s)]
    congr 1
    ext u t
    simp only [Matrix.transpose_apply, Matrix.conjTranspose_apply, regMatrix, Matrix.of_apply]
    split_ifs <;> simp
  have : IsArtinianRing (MonoidAlgebra K M) := IsArtinianRing.of_finite K (MonoidAlgebra K M)
  show IsSemisimpleRing (MonoidAlgebra K M)
  rw [IsArtinianRing.isSemisimpleRing_iff_jacobson]
  obtain ⟨n, hn⟩ := (IsSemiprimaryRing.isNilpotent : IsNilpotent (Ring.jacobson (MonoidAlgebra K M)))
  rw [eq_bot_iff]
  intro x hx
  rw [Ideal.mem_bot]
  set y := ∑ s, MonoidAlgebra.single (inv s) (star (x.coeff s))
  have hyx : y * x ∈ Ring.jacobson (MonoidAlgebra K M) := (Ring.jacobson _).mul_mem_left y hx
  have hnil : IsNilpotent (y * x) := ⟨n, by
    have := Ideal.pow_mem_pow hyx n
    rw [hn, Ideal.zero_eq_bot, Ideal.mem_bot] at this
    exact this⟩
  have hM : IsNilpotent ((Λ x)ᴴ * Λ x) := by
    rw [← hstar, ← map_mul]
    exact hnil.map Λ
  have htr := (Matrix.isNilpotent_trace_of_isNilpotent hM).eq_zero
  rw [Matrix.trace_conjTranspose_mul_self_eq_zero_iff] at htr
  exact hinj x htr

end InverseMonoid

end Catalogue.Properties.UnprovedAlgebras
