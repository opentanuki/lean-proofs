import Catalogue.DifferentiationNovikovAlgebras
import Catalogue.RankHelpers.NonassociativeBounds
import Catalogue.RankHelpers.ExplicitMaps
import OpenTanuki.Bilinear.UniformSubstitution

/-! Over every field `F` of characteristic `p ≥ 3`, the product `f ∘ g := f g'` on `F[x]/(x^p)` has
tensor rank at least `2p - 2`. Restricted to `g` without constant term the product is concise in
`g`, a space of dimension `p - 1`. When the coefficient of `x` in `g` is nonzero, `g'` is a unit,
so `f ↦ f g'` is injective. Killing `p - 2` right forms of a decomposition while keeping this
coefficient leaves such a slice, of rank `p`. -/

namespace DifferentiationNovikovAlgebras.R004375
open OpenTanuki Catalogue Module Finset

/-- The shift `z ↦ (0, z₀, z₁, …)`, the inclusion of the span of `x, …, x^{d+2}`. -/
private def shiftIn (F : Type) [Field F] (d : ℕ) : (Fin (d + 2) → F) →ₗ[F] (Fin (d + 3) → F) where
  toFun z := Fin.cons 0 z
  map_add' z w := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j <;> simp
  map_smul' c z := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j <;> simp

private theorem shiftIn_apply_zero (F : Type) [Field F] (d : ℕ) (z : Fin (d + 2) → F) :
    shiftIn F d z 0 = 0 := rfl

private theorem shiftIn_apply_succ (F : Type) [Field F] (d : ℕ) (z : Fin (d + 2) → F)
    (k : Fin (d + 2)) : shiftIn F d z k.succ = z k := rfl

/-- The Novikov product `x ∘ y` at the coordinate `c`, when all coordinates of `x` below `c`
vanish, is `x_c y_1`. -/
private theorem novikov_coord (F : Type) [Field F] (d : ℕ) (x : Fin (d + 3) → F)
    (z : Fin (d + 2) → F) (c : Fin (d + 3)) (hx : ∀ i : Fin (d + 3), (i : ℕ) < c → x i = 0) :
    tensorBilin (DifferentiationNovikovAlgebras.tensor (d + 3) F) x (shiftIn F d z) c =
      x c * z 0 := by
  rw [tensorBilin_apply, Tensor.eval, sum_eq_single c]
  · rw [sum_eq_single (1 : Fin (d + 3))]
    · have h1 : ((1 : Fin (d + 3)) : ℕ) = 1 := rfl
      simp only [DifferentiationNovikovAlgebras.tensor, h1, ↓reduceIte, Nat.cast_one, one_mul]
      exact congrArg (x c * ·) (shiftIn_apply_succ F d z 0)
    · intro j _ hj
      have h1 : ((1 : Fin (d + 3)) : ℕ) = 1 := rfl
      have hj' : ¬ ((c : ℕ) + 1 = c + j) := fun h => hj (Fin.ext (by rw [h1]; omega))
      simp only [DifferentiationNovikovAlgebras.tensor, hj', ↓reduceIte, zero_mul]
    · intro h; exact absurd (mem_univ _) h
  · intro i _ hi
    refine sum_eq_zero fun j _ => ?_
    by_cases hlt : (i : ℕ) < c
    · rw [hx i hlt, mul_zero, zero_mul]
    · by_cases he : (c : ℕ) + 1 = i + j
      · have hj0 : j = 0 := by
          have hic : (i : ℕ) ≠ c := fun h => hi (Fin.ext h)
          have hj0' : (j : ℕ) = 0 := by omega
          exact Fin.ext hj0' 
        rw [hj0, shiftIn_apply_zero, mul_zero]
      · simp only [DifferentiationNovikovAlgebras.tensor, he, ↓reduceIte, zero_mul]
  · intro h; exact absurd (mem_univ _) h

/-- Over a field of characteristic `p ≥ 3`, the product `f ∘ g := f g'` on `F[x]/(x^p)` has
rank at least `2p - 2`: restricted to `g` without constant term it is concise in `g`, and when
the coefficient of `x` in `g` is nonzero the slice `f ↦ f g'` is injective. -/
theorem main (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [CharP F p] (h_p : 3 ≤ p) :
    (2 * p - 2) ≤ OpenTanuki.bilinearRank (Catalogue.differentiationNovikovProduct p F) := by
  have e1 : bilinearRank (differentiationNovikovProduct p F) =
      bilinearRank (tensorBilin (DifferentiationNovikovAlgebras.tensor p F)) := by
    rw [Phase1.bilinearRank_tensorBilin]
    exact Phase1.algebraRank_structAlg _
  rw [e1]
  obtain ⟨d, rfl⟩ : ∃ d, p = d + 3 := ⟨p - 3, by omega⟩
  let g := tensorBilin (DifferentiationNovikovAlgebras.tensor (d + 3) F)
  let g' := g.compl₂ (shiftIn F d)
  have hle : bilinearRank g' ≤
      bilinearRank (tensorBilin (DifferentiationNovikovAlgebras.tensor (d + 3) F)) :=
    bilinearRank_comp_le g g' LinearMap.id (shiftIn F d) LinearMap.id fun _ _ => rfl
  have hchar (c : ℕ) (hc : c < d + 3) (hc0 : c ≠ 0) : (c : F) ≠ 0 := by
    intro h
    have hd := (CharP.cast_eq_zero_iff F (d + 3) c).mp h
    exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
  -- concise in the second argument: `1 ∘ g = g'` determines `g` without constant term
  have hf : ∀ z, g'.flip z = 0 → z = 0 := by
    intro z hz
    funext k
    have hk := congrFun (LinearMap.congr_fun hz (Pi.single 0 1)) k.castSucc
    change g (Pi.single 0 1) (shiftIn F d z) k.castSucc = 0 at hk
    rw [tensorBilin_apply, Tensor.eval, sum_eq_single 0] at hk
    · rw [sum_eq_single k.succ] at hk
      · have hks : ((k.succ : Fin (d + 3)) : ℕ) = k + 1 := Fin.val_succ k
        have hkc : ((k.castSucc : Fin (d + 3)) : ℕ) = k := Fin.val_castSucc k
        simp only [DifferentiationNovikovAlgebras.tensor, hks, hkc, Fin.val_zero, zero_add,
          ↓reduceIte, Pi.single_eq_same, mul_one, shiftIn_apply_succ] at hk
        have hne := hchar (k + 1) (by omega) (by omega)
        exact (mul_eq_zero.mp hk).resolve_left hne
      · intro j _ hj
        have hks : ((k.succ : Fin (d + 3)) : ℕ) = k + 1 := Fin.val_succ k
        have hj' : ¬ ((k : ℕ) + 1 = 0 + j) := fun h => hj (Fin.ext (by rw [hks]; omega))
        simp only [DifferentiationNovikovAlgebras.tensor, Fin.val_castSucc, Fin.val_zero, hj',
          ↓reduceIte, zero_mul]
      · intro h; exact absurd (mem_univ _) h
    · intro i _ hi
      refine sum_eq_zero fun j _ => ?_
      rw [Pi.single_eq_of_ne hi, mul_zero, zero_mul]
    · intro h; exact absurd (mem_univ _) h
  -- the slice `f ↦ f g'` is injective when `g'` has a nonzero constant term
  have hinj : ∀ z, (LinearMap.proj 0 : (Fin (d + 2) → F) →ₗ[F] F) z ≠ 0 →
      Function.Injective (g'.flip z) := by
    intro z hz
    rw [LinearMap.proj_apply] at hz
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hx' : ∀ c : Fin (d + 3), g x (shiftIn F d z) c = 0 := fun c => congrFun hx c
    have key : ∀ n : ℕ, ∀ c : Fin (d + 3), (c : ℕ) = n → x c = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro c hc
        have h := hx' c
        rw [novikov_coord F d x z c fun i hi => ih i (hc ▸ hi) i rfl] at h
        exact (mul_eq_zero.mp h).resolve_right hz
    exact funext fun c => key c c rfl
  have hφ : (LinearMap.proj 0 : (Fin (d + 2) → F) →ₗ[F] F) ≠ 0 := by
    intro h
    have := LinearMap.congr_fun h (Pi.single 0 1)
    simp at this
  have hmain := le_bilinearRank_of_injective_slice_right g' hf (LinearMap.proj 0) hφ
    (q := d + 1) (by simp)
    hinj
  rw [Module.finrank_fin_fun] at hmain
  omega

end DifferentiationNovikovAlgebras.R004375