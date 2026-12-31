import Catalogue.RankHelpers.FiniteInstances
import Catalogue.TaftAlgebras
import OpenTanuki.Algebra.RadicalRank
import OpenTanuki.Algebra.NaiveBounds
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, multiplication in the Taft algebra `T_n(ζ)` has tensor rank at least
`2n^2 - n`. Grade the basis `g^i x^j` by `j`. Products add these degrees, so the span of the basis
vectors of positive degree is a nilpotent two-sided ideal of dimension `n^2 - n`, with a unital
quotient of dimension `n`. Passing to the quotient by a nilpotent ideal lowers the rank by at least
twice the dimension of the ideal, so the rank is at least `n + 2(n^2 - n)`. -/

namespace TaftAlgebras.R004590
open OpenTanuki Catalogue Module HopfQuiverLocal TaftAlgebras

section

variable {d : ℕ} {F : Type*} [Field F] (T : Tensor d d d F) (lvl : Fin d → ℕ)
  (hT : ∀ a b c, T a b c ≠ 0 → lvl a + lvl b ≤ lvl c)
  (e : StructAlg F T) (h1 : ∀ x : StructAlg F T, e * x = x)
  (h2 : ∀ x : StructAlg F T, x * e = x) (h3 : ∀ x y z : StructAlg F T, x * y * z = x * (y * z))

include hT h1 h2 h3 in
/-- Over a field, an associative unital algebra given by structure constants with a grading of
its basis in which products add levels has multiplication rank at least twice its dimension minus
the number of basis vectors of level zero. -/
theorem radical_bound2 (L : ℕ) (hL : ∀ c, lvl c ≤ L) :
    2 * d - (Finset.univ.filter fun c => lvl c = 0).card ≤ algebraRank F (StructAlg F T) := by
  let := StructAlg.ring e h1 h2 h3
  let : Algebra F (StructAlg F T) := Algebra.ofModule smul_mul_assoc mul_smul_comm
  have hmulL : ∀ x y : StructAlg F T, (∀ c, lvl c = 0 → y c = 0) → ∀ c, lvl c = 0 → (x * y) c = 0 := by
    intro x y hy c hc
    rw [StructAlg.mul_apply]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases hab : T a b c = 0
    · rw [hab]; simp
    · have := hT a b c hab
      rw [hy b (by omega)]; simp
  have hmulR : ∀ x y : StructAlg F T, (∀ c, lvl c = 0 → x c = 0) → ∀ c, lvl c = 0 → (x * y) c = 0 := by
    intro x y hx c hc
    rw [StructAlg.mul_apply]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases hab : T a b c = 0
    · rw [hab]; simp
    · have := hT a b c hab
      rw [hx a (by omega)]; simp
  let J : TwoSidedIdeal (StructAlg F T) := TwoSidedIdeal.mk' {x | ∀ c, lvl c = 0 → x c = 0}
    (fun c _ => rfl)
    (fun hx hy c hc => by rw [StructAlg.add_apply, hx c hc, hy c hc, add_zero])
    (fun hx c hc => by rw [StructAlg.neg_apply, hx c hc, neg_zero])
    (fun hy => hmulL _ _ hy)
    (fun hx => hmulR _ _ hx)
  let I := J.asIdeal
  have hmemI : ∀ x, x ∈ I ↔ ∀ c, lvl c = 0 → x c = 0 := fun x => by
    rw [TwoSidedIdeal.mem_asIdeal]; exact TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x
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
            rw [(hmemI s).mp hs b hb]; simp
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
  let π : StructAlg F T →ₗ[F] ({c // lvl c = 0} → F) :=
    { toFun := fun x v => x v.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hsurj : Function.Surjective π := fun w =>
    ⟨fun c => if h : lvl c = 0 then w ⟨c, h⟩ else 0, by
      funext v
      change (if h : lvl v.1 = 0 then w ⟨v.1, h⟩ else 0) = w v
      split_ifs with h
      · rfl
      · exact absurd v.2 h⟩
  have hker : (I.restrictScalars F) = LinearMap.ker π := by
    ext x
    rw [Submodule.restrictScalars_mem, hmemI, LinearMap.mem_ker]
    constructor
    · intro hx; funext v; exact hx v.1 v.2
    · intro hx c hc; exact congrFun hx ⟨c, hc⟩
  have hrn := π.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
    Fintype.card_subtype, ← hker] at hrn
  have hdim := (I.restrictScalars F).finrank_quotient_add_finrank
  change finrank F (StructAlg F T ⧸ I) + finrank F (I.restrictScalars F) =
    finrank F (StructAlg F T) at hdim
  rw [finrank_eq_of_basis (StructAlg.basis : Basis (Fin d) F (StructAlg F T))] at hdim hrn
  have hQ := finrank_le_algebraRank F (StructAlg F T ⧸ I)
  change _ ≤ algebraRank F (StructAlg F T)
  omega

end

/-- The degree in `x` of the basis vector with a given index. -/
def level (n : ℕ) (a : Fin (n * n)) : ℕ := ((finProdFinEquiv.symm a : Fin n × Fin n).2 : ℕ)

theorem card_vertices (n : ℕ) :
    (Finset.univ.filter fun c : Fin (n * n) => level n c = 0).card = n := by
  rw [← Fintype.card_subtype]
  have e : {c : Fin (n * n) // level n c = 0} ≃ Fin n :=
    { toFun := fun c => (finProdFinEquiv.symm c.1).1
      invFun := fun i => ⟨finProdFinEquiv (i, ⟨0, by have := i.isLt; omega⟩), by simp [level]⟩
      left_inv := fun c => by
        apply Subtype.ext
        apply finProdFinEquiv.symm.injective
        simp only [Equiv.symm_apply_apply]
        exact Prod.ext rfl (Fin.ext c.2.symm)
      right_inv := fun i => by simp }
  rw [Fintype.card_congr e, Fintype.card_fin]

theorem main (n : ℕ) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ n) (h_n : 2 ≤ n) :
    (2 * n ^ 2 - n) ≤ OpenTanuki.bilinearRank (Catalogue.taftMultiplication n ℂ ζ hζ) := by
  have _ := h_n
  have hT : ∀ a b c, TaftAlgebras.tensor n ℂ ζ a b c ≠ 0 → level n a + level n b ≤ level n c := by
    intro a b c h
    simp only [TaftAlgebras.tensor, numbered, relTensor] at h
    split_ifs at h with hp
    · exact le_of_eq hp.2
    · exact absurd rfl h
  have h := radical_bound2 (TaftAlgebras.tensor n ℂ ζ) (level n) hT
    (show StructAlg _ _ from TaftAlgebras.one n ℂ)
    (StructAlg.mul_of_isLeftUnit TaftAlgebras.one_isLeftUnit)
    (StructAlg.mul_of_isRightUnit TaftAlgebras.one_isRightUnit)
    (StructAlg.mul_assoc_of_isAssoc (TaftAlgebras.tensor_assoc hζ.pow_eq_one)) n
    (fun c => by have := (finProdFinEquiv.symm c).2.isLt; simp only [level]; omega)
  rw [card_vertices] at h
  rw [sq]
  exact h

end TaftAlgebras.R004590