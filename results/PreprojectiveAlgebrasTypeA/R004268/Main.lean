import Catalogue.PreprojectiveAlgebrasTypeA
import Catalogue.Properties.PreprojectiveAlgebrasTypeA
import OpenTanuki.Algebra.RadicalRank
import OpenTanuki.Algebra.NaiveBounds
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, multiplication in the preprojective algebra `Π(A_3)` has tensor rank
at least `17`. Grade the basis of classes of paths by length. The product of two classes has the
sum of their lengths, and the three trivial paths multiply as orthogonal idempotents, so their
coefficients give an algebra map onto `ℂ^3` whose kernel, spanned by the classes of positive
length, is nilpotent. Passing to the quotient by a nilpotent ideal lowers the rank by at least
twice the dimension of the ideal, so the rank is at least `3 + 2 · 7 = 17`. -/

namespace PreprojectiveAlgebrasTypeA.R004268
open OpenTanuki Catalogue Module HopfQuiverLocal PreprojectiveAlgebrasTypeA

section

variable {d : ℕ} {F : Type*} [Field F] (T : Tensor d d d F) (lvl : Fin d → ℕ)
  (hT : ∀ a b c, T a b c ≠ 0 → lvl a + lvl b ≤ lvl c)
  (hV : ∀ a b c, lvl c = 0 → lvl a = 0 → lvl b = 0 → T a b c = if a = c ∧ b = c then 1 else 0)

include hT hV in
/-- At a coordinate of level zero, the product is the product of the coordinates. -/
theorem mul_apply_vertex (x y : StructAlg F T) (v : Fin d) (hv : lvl v = 0) :
    (x * y) v = x v * y v := by
  rw [StructAlg.mul_apply, Finset.sum_eq_single v, Finset.sum_eq_single v]
  · rw [hV v v v hv hv hv]; simp
  · intro b _ hb
    by_cases h : T v b v = 0
    · rw [h]; simp
    · have := hT v b v h
      rw [hV v b v hv (by omega) (by omega)]; simp [hb]
  · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases h : T a b v = 0
    · rw [h]; simp
    · have := hT a b v h
      rw [hV a b v hv (by omega) (by omega)]; simp [ha]
  · simp

variable (e : StructAlg F T) (h1 : ∀ x : StructAlg F T, e * x = x)
  (h2 : ∀ x : StructAlg F T, x * e = x) (h3 : ∀ x y z : StructAlg F T, x * y * z = x * (y * z))

include hT hV h2 in
theorem unit_vertex (v : Fin d) (hv : lvl v = 0) : e v = 1 := by
  have h := congrFun (h2 (StructAlg.basis v)) v
  rw [mul_apply_vertex T lvl hT hV _ _ v hv] at h
  simpa [StructAlg.basis_apply] using h

/-- The coordinates of level zero, an algebra map. -/
noncomputable def vertexHom :
    letI := StructAlg.ring e h1 h2 h3
    letI : Algebra F (StructAlg F T) := Algebra.ofModule smul_mul_assoc mul_smul_comm
    StructAlg F T →ₐ[F] ({c // lvl c = 0} → F) :=
  letI := StructAlg.ring e h1 h2 h3
  letI : Algebra F (StructAlg F T) := Algebra.ofModule smul_mul_assoc mul_smul_comm
  { toFun := fun x v => x v.1
    map_one' := by
      funext v
      exact unit_vertex T lvl hT hV e h2 v.1 v.2
    map_mul' := fun x y => by
      funext v
      exact mul_apply_vertex T lvl hT hV x y v.1 v.2
    map_zero' := rfl
    map_add' := fun _ _ => rfl
    commutes' := fun c => by
      funext v
      change (c • e) v.1 = c
      rw [StructAlg.smul_apply, unit_vertex T lvl hT hV e h2 v.1 v.2, mul_one] }

include hT hV h1 h2 h3 in
/-- Over a field, an associative unital algebra given by structure constants with a grading of
its basis as above has multiplication rank at least twice its dimension minus the number of basis
vectors of level zero. -/
theorem radical_bound (L : ℕ) (hL : ∀ c, lvl c ≤ L) :
    2 * d - (Finset.univ.filter fun c => lvl c = 0).card ≤ algebraRank F (StructAlg F T) := by
  let := StructAlg.ring e h1 h2 h3
  let : Algebra F (StructAlg F T) := Algebra.ofModule smul_mul_assoc mul_smul_comm
  let φ := vertexHom T lvl hT hV e h1 h2 h3
  let I := RingHom.ker φ
  have hpow : ∀ k, ∀ x ∈ I ^ k, ∀ c, lvl c < k → x c = 0 := by
    intro k
    induction k with
    | zero => intro x _ c h; omega
    | succ k ih =>
      intro x hx
      rw [Submodule.pow_succ] at hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro r hr s hs c hc
        change (r * s) c = 0
        rw [StructAlg.mul_apply]
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
        by_cases hab : T a b c = 0
        · rw [hab]; simp
        · have hle := hT a b c hab
          by_cases ha : lvl a < k
          · rw [ih r hr a ha]; simp
          · have hb : lvl b = 0 := by omega
            have hs' : φ s = 0 := hs
            have := congrFun hs' ⟨b, hb⟩
            change s b = 0 at this
            rw [this]; simp
      · intro x y hx hy c hc
        rw [StructAlg.add_apply, hx c hc, hy c hc, add_zero]
  have hI : IsNilpotent I := by
    refine ⟨L + 1, ?_⟩
    rw [Submodule.zero_eq_bot, eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    funext c
    exact hpow (L + 1) x hx c (by have := hL c; omega)
  have h := algebraRank_quotient_add_two_finrank_le F I hI
  have hsurj : Function.Surjective φ := fun w =>
    ⟨fun c => if h : lvl c = 0 then w ⟨c, h⟩ else 0, by
      funext v
      change (if h : lvl v.1 = 0 then w ⟨v.1, h⟩ else 0) = w v
      split_ifs with h
      · rfl
      · exact absurd v.2 h⟩
  have eQ := Ideal.quotientKerAlgEquivOfSurjective hsurj
  have hdimQ : finrank F (StructAlg F T ⧸ I) = (Finset.univ.filter fun c => lvl c = 0).card := by
    rw [eQ.toLinearEquiv.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_subtype]
  have hdim := (I.restrictScalars F).finrank_quotient_add_finrank
  change finrank F (StructAlg F T ⧸ I) + finrank F (I.restrictScalars F) =
    finrank F (StructAlg F T) at hdim
  rw [finrank_eq_of_basis (StructAlg.basis : Basis (Fin d) F (StructAlg F T))] at hdim
  have hQ := finrank_le_algebraRank F (StructAlg F T ⧸ I)
  change _ ≤ algebraRank F (StructAlg F T)
  omega

end

/-- The length `2t + |i - j|` of the paths in a class. -/
def level (a : Fin (3 * (3 + 1) * (3 + 2) / 6)) : ℕ :=
  2 * ((indexEquiv 3 a).1 : ℕ) + dist (start (indexEquiv 3 a)) (finish (indexEquiv 3 a))

theorem vertex_product : ∀ a b c : Fin (3 * (3 + 1) * (3 + 2) / 6), level c = 0 → level a = 0 →
    level b = 0 → (IsProduct (indexEquiv 3 a) (indexEquiv 3 b) (indexEquiv 3 c) ↔ a = c ∧ b = c) := by
  decide +kernel

theorem card_vertices :
    (Finset.univ.filter fun c : Fin (3 * (3 + 1) * (3 + 2) / 6) => level c = 0).card = 3 := by
  decide +kernel

theorem level_le : ∀ c : Fin (3 * (3 + 1) * (3 + 2) / 6), level c ≤ 4 := by
  decide +kernel

theorem main  :
    17 ≤ OpenTanuki.bilinearRank (Catalogue.preprojectiveTypeAMultiplication 3 ℂ) := by
  have hT : ∀ a b c, PreprojectiveAlgebrasTypeA.tensor 3 ℂ a b c ≠ 0 → level a + level b ≤ level c := by
    intro a b c h
    have hp : IsProduct (indexEquiv 3 a) (indexEquiv 3 b) (indexEquiv 3 c) := by
      by_contra hp
      exact h (by simp [PreprojectiveAlgebrasTypeA.tensor, numbered, relTensor, hp])
    obtain ⟨h1, h2, h3, h4⟩ := hp
    unfold level
    rw [h2, h3]
    omega
  have hV : ∀ a b c, level c = 0 → level a = 0 → level b = 0 →
      PreprojectiveAlgebrasTypeA.tensor 3 ℂ a b c = if a = c ∧ b = c then 1 else 0 := by
    intro a b c hc ha hb
    simp only [PreprojectiveAlgebrasTypeA.tensor, numbered, relTensor, vertex_product a b c hc ha hb]
  have h := radical_bound (PreprojectiveAlgebrasTypeA.tensor 3 ℂ) level hT hV
    (show StructAlg _ _ from unitVec 3 ℂ ∘ indexEquiv 3)
    (StructAlg.mul_of_isLeftUnit (numbered_isLeftUnit _ unit_isLeftUnit))
    (StructAlg.mul_of_isRightUnit (numbered_isRightUnit _ unit_isRightUnit))
    (StructAlg.mul_assoc_of_isAssoc tensor_assoc) 4 level_le
  rw [card_vertices] at h
  exact h

end PreprojectiveAlgebrasTypeA.R004268