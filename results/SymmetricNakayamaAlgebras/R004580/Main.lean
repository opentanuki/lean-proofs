import Catalogue.SymmetricNakayamaAlgebras
import OpenTanuki.Algebra.RadicalRank
import OpenTanuki.Algebra.NaiveBounds
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, multiplication in the symmetric Nakayama algebra `N(r, m)` has tensor
rank at least `2r(mr + 1) - r`. Grade the basis paths by length. The product of two paths has the
sum of their lengths, and the `r` trivial paths multiply as orthogonal idempotents, so their
coefficients give an algebra map onto `ℂ^r` whose kernel, spanned by the paths of positive length,
is nilpotent. Passing to the quotient by a nilpotent ideal lowers the rank by at least twice the
dimension of the ideal, so the rank is at least `r + 2(r(mr + 1) - r)`. -/

namespace SymmetricNakayamaAlgebras.R004580
open OpenTanuki Catalogue Module HopfQuiverLocal SymmetricNakayamaAlgebras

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

/-- The length of the basis path with a given index. -/
def level (r m : ℕ) (a : Fin (r * (m * r + 1))) : ℕ :=
  ((finProdFinEquiv.symm a : Fin r × Fin (m * r + 1)).2 : ℕ)

theorem card_vertices (r m : ℕ) :
    (Finset.univ.filter fun c : Fin (r * (m * r + 1)) => level r m c = 0).card = r := by
  rw [← Fintype.card_subtype]
  have e : {c : Fin (r * (m * r + 1)) // level r m c = 0} ≃ Fin r :=
    { toFun := fun c => (finProdFinEquiv.symm c.1).1
      invFun := fun i => ⟨finProdFinEquiv (i, ⟨0, by omega⟩), by simp [level]⟩
      left_inv := fun c => by
        apply Subtype.ext
        apply finProdFinEquiv.symm.injective
        simp only [Equiv.symm_apply_apply]
        exact Prod.ext rfl (Fin.ext c.2.symm)
      right_inv := fun i => by simp }
  rw [Fintype.card_congr e, Fintype.card_fin]

theorem main (r m : ℕ) (h_r : 2 ≤ r) :
    (2 * r * (m * r + 1) - r) ≤ OpenTanuki.bilinearRank (Catalogue.symmetricNakayamaMultiplication r m ℂ) := by
  have _ := h_r
  have hT : ∀ a b c, SymmetricNakayamaAlgebras.tensor r m ℂ a b c ≠ 0 →
      level r m a + level r m b ≤ level r m c := by
    intro a b c h
    simp only [SymmetricNakayamaAlgebras.tensor, numbered, relTensor] at h
    split_ifs at h with hp
    · exact le_of_eq hp.2.2
    · exact absurd rfl h
  have hV : ∀ a b c, level r m c = 0 → level r m a = 0 → level r m b = 0 →
      SymmetricNakayamaAlgebras.tensor r m ℂ a b c = if a = c ∧ b = c then 1 else 0 := by
    intro a b c hc ha hb
    simp only [SymmetricNakayamaAlgebras.tensor, numbered, relTensor]
    simp only [level] at ha hb hc
    have key : (((finProdFinEquiv.symm a).1 : ℕ) + (finProdFinEquiv.symm a).2) % r =
          (finProdFinEquiv.symm b).1 ∧ (finProdFinEquiv.symm c).1 = (finProdFinEquiv.symm a).1 ∧
          ((finProdFinEquiv.symm a).2 : ℕ) + (finProdFinEquiv.symm b).2 =
            (finProdFinEquiv.symm c).2 ↔ a = c ∧ b = c := by
      rw [ha, hb, hc, add_zero, Nat.mod_eq_of_lt (finProdFinEquiv.symm a).1.isLt]
      constructor
      · rintro ⟨h1, h2, -⟩
        constructor
        · apply finProdFinEquiv.symm.injective
          exact Prod.ext h2.symm (Fin.ext (by rw [ha, hc]))
        · apply finProdFinEquiv.symm.injective
          exact Prod.ext (Fin.ext (by rw [← h1, ← h2])) (Fin.ext (by rw [hb, hc]))
      · rintro ⟨rfl, rfl⟩
        exact ⟨rfl, rfl, rfl⟩
    rw [if_congr key rfl rfl]
  have h := radical_bound (SymmetricNakayamaAlgebras.tensor r m ℂ) (level r m) hT hV
    (show StructAlg _ _ from SymmetricNakayamaAlgebras.one r m ℂ)
    (StructAlg.mul_of_isLeftUnit SymmetricNakayamaAlgebras.one_isLeftUnit)
    (StructAlg.mul_of_isRightUnit SymmetricNakayamaAlgebras.one_isRightUnit)
    (StructAlg.mul_assoc_of_isAssoc SymmetricNakayamaAlgebras.tensor_assoc) (m * r)
    (fun c => by have := (finProdFinEquiv.symm c).2.isLt; simp only [level]; omega)
  rw [card_vertices] at h
  rw [mul_assoc]
  exact h

end SymmetricNakayamaAlgebras.R004580