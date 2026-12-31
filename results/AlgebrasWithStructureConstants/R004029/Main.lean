import Catalogue.AlgebrasWithStructureConstants
import Catalogue.RankHelpers.FiniteInstances
import Mathlib.Data.Complex.Basic
import OpenTanuki.Catalogue.SignedSchoolbook
import OpenTanuki.Bilinear.UniformSubstitution
import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Catalogue.StructureConstants

namespace AlgebrasWithStructureConstants.R004029
open OpenTanuki Catalogue Module Finset

section Generic
variable {F : Type*} [Field F]
variable {M N P : Type*} [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
  [AddCommGroup P] [Module F P] [Module.Finite F M] [Module.Finite F N] [Module.Finite F P]
/-- Substitution in the output: if the values of `f` cover `W` under `Φ`, then some linear map
`π`, the identity on the kernel of `Φ`, removes `dim W` terms. -/
theorem subst_output (f : M →ₗ[F] N →ₗ[F] P) {W : Type*} [AddCommGroup W] [Module F W]
    [Module.Finite F W] (Φ : P →ₗ[F] W)
    (hΦ : ∀ w, w ∈ Submodule.span F (Set.range fun xy : M × N => Φ (f xy.1 xy.2))) :
    ∃ π : P →ₗ[F] P, (∀ z, Φ z = 0 → π z = z) ∧
      bilinearRank (f.compr₂ π) + finrank F W ≤ bilinearRank f := by
  classical
  obtain ⟨a, b, c, h⟩ := exists_bilinearRank_sum f
  have hspan : Submodule.span F ((fun i => Φ (c i)) '' (univ : Finset (Fin (bilinearRank f))))
      = ⊤ := by
    rw [eq_top_iff]
    intro w _
    refine (Submodule.span_le.mpr ?_) (hΦ w)
    rintro _ ⟨⟨x, y⟩, rfl⟩
    simp only
    rw [h, map_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, by simp, rfl⟩)
  obtain ⟨s, -, B, hB⟩ := exists_basis_in univ (fun i => Φ (c i)) hspan
  let π : P →ₗ[F] P := LinearMap.id - ∑ i : s, ((B.coord i) ∘ₗ Φ).smulRight (c i)
  have hπc : ∀ i ∈ s, π (c i) = 0 := by
    intro i hi
    simp only [π, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.sum_apply,
      LinearMap.smulRight_apply, LinearMap.comp_apply]
    rw [show Φ (c i) = B ⟨i, hi⟩ from (hB ⟨i, hi⟩).symm, Finset.sum_eq_single ⟨i, hi⟩]
    · simp
    · intro j _ hj
      rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, ite_eq_right_iff.mpr
        (fun e => absurd e.symm hj), zero_smul]
    · intro h'
      exact absurd (mem_univ _) h'
  have hπz : ∀ z, Φ z = 0 → π z = z := by
    intro z hz
    simp [π, hz]
  refine ⟨π, hπz, ?_⟩
  have hsum : ∀ x y, (f.compr₂ π) x y = ∑ i ∈ univ \ s, (a i x * b i y) • π (c i) := by
    intro x y
    rw [LinearMap.compr₂_apply, h, map_sum, ← Finset.sum_sdiff (subset_univ s)]
    rw [Finset.sum_eq_zero (s := s) (fun i hi => by rw [map_smul, hπc i hi, smul_zero]),
      add_zero]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  have hle := bilinearRank_le_of_sum (univ \ s) a b (fun i => π (c i)) hsum
  have hW : finrank F W = s.card := by
    rw [finrank_eq_card_basis B]
    simp
  have hs : s.card ≤ bilinearRank f := (card_le_univ s).trans (by simp)
  rw [card_sdiff_of_subset (subset_univ s), card_univ, Fintype.card_fin] at hle
  exact by omega

end Generic

section Pencil

variable {F : Type*} [Field F] {d : ℕ}

theorem tensorBilin_single (T : Tensor d d d F) (i j : Fin d) :
    tensorBilin T (Pi.single i 1) (Pi.single j 1) = fun o => T i j o := by
  funext o
  simp [tensorBilin_apply, Tensor.eval, Pi.single_apply]

/-- After an output correction `π` that fixes the vectors with zero coordinate `p`, the coordinate
`q ≠ p` of a product of basis vectors is `T i j q + T i j p * γ` with `γ := (π e_p) q`. -/
theorem compr_val (T : Tensor d d d F) {p q : Fin d} (hpq : p ≠ q)
    (π : (Fin d → F) →ₗ[F] (Fin d → F)) (hπ : ∀ z, z p = 0 → π z = z) (i j : Fin d) :
    π (tensorBilin T (Pi.single i 1) (Pi.single j 1)) q =
      T i j q + T i j p * π (Pi.single p 1) q := by
  classical
  rw [tensorBilin_single]
  have h : (fun o => T i j o) = T i j p • (Pi.single p 1 : Fin d → F) +
      (fun o => if o = p then 0 else T i j o) := by
    funext o
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs with h1 <;> simp [h1]
  rw [h, map_add, map_smul, hπ (fun o => if o = p then 0 else T i j o) (by simp)]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Ne.symm hpq, ite_false]
  ring

/-- Substitution in the output: if the coordinate `p` of some product is nonzero and, after any
correction of the output fixing the vectors with zero coordinate `p`, the coordinate `q` still has
`r` independent slices, then the rank is at least `r + 1`. -/
theorem pencil_lower (T : Tensor d d d F) (p q : Fin d) (i0 j0 : Fin d) (hp : T i0 j0 p ≠ 0) (r : ℕ)
    (hrank : ∀ π : (Fin d → F) →ₗ[F] (Fin d → F), (∀ z, z p = 0 → π z = z) →
      r ≤ Module.finrank F (LinearMap.range (((tensorBilin T).compr₂ π).compr₂
        (LinearMap.proj q : (Fin d → F) →ₗ[F] F)))) :
    r + 1 ≤ tensorRank T := by
  rw [← Phase1.bilinearRank_tensorBilin]
  have hΦ : ∀ w, w ∈ Submodule.span F (Set.range fun xy : (Fin d → F) × (Fin d → F) =>
      (LinearMap.proj p : (Fin d → F) →ₗ[F] F) (tensorBilin T xy.1 xy.2)) := by
    intro w
    have hv : (LinearMap.proj p : (Fin d → F) →ₗ[F] F) (tensorBilin T (Pi.single i0 1) (Pi.single j0 1)) =
        T i0 j0 p := by
      rw [tensorBilin_single]
      rfl
    have hw : w = (w / T i0 j0 p) • (LinearMap.proj p : (Fin d → F) →ₗ[F] F)
        (tensorBilin T (Pi.single i0 1) (Pi.single j0 1)) := by
      rw [hv, smul_eq_mul, div_mul_cancel₀ _ hp]
    rw [hw]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(Pi.single i0 1, Pi.single j0 1), rfl⟩)
  obtain ⟨π, hπ, hle⟩ := subst_output (tensorBilin T) (LinearMap.proj p : (Fin d → F) →ₗ[F] F) hΦ
  have h1 := hrank π hπ
  have h2 := finrank_range_le_bilinearRank (((tensorBilin T).compr₂ π).compr₂
    (LinearMap.proj q : (Fin d → F) →ₗ[F] F))
  have h3 := bilinearRank_comp_le ((tensorBilin T).compr₂ π) (((tensorBilin T).compr₂ π).compr₂
    (LinearMap.proj q : (Fin d → F) →ₗ[F] F)) LinearMap.id LinearMap.id
    (LinearMap.proj q : (Fin d → F) →ₗ[F] F) (fun x y => rfl)
  rw [Module.finrank_self] at hle
  omega

/-- Linearly independent slices give a lower bound for the dimension of the range. -/
theorem le_finrank_range_of_li {M N : Type*} [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
    [Module.Finite F M] (G : M →ₗ[F] N) {r : ℕ} (x : Fin r → M) (hx : LinearIndependent F fun a => G (x a)) :
    r ≤ Module.finrank F (LinearMap.range G) := by
  have hli : LinearIndependent F (fun a => (⟨G (x a), LinearMap.mem_range_self G (x a)⟩ : LinearMap.range G)) :=
    LinearIndependent.of_comp (LinearMap.range G).subtype hx
  simpa using hli.fintype_card_le_finrank

end Pencil

def terms : List (SparseDecomposition.Term 5 5 5 ℤ) := [
  ⟨[(0, 1)], [(0, 1)], [(1, 1)]⟩,
  ⟨[(0, 1)], [(1, 1)], [(2, 1)]⟩,
  ⟨[(1, 1)], [(0, 1)], [(2, 1)]⟩,
  ⟨[(3, 1)], [(4, 1)], [(2, 1)]⟩,
  ⟨[(4, 1)], [(3, 1)], [(2, 1)]⟩
]

theorem upper : tensorRank (Tensor.ofProducts ℂ 5 [((0, 0), 1), ((0, 1), 2), ((1, 0), 2), ((3, 4), 2), ((4, 3), 2)]) ≤ 5 := by
  have e : Tensor.ofProducts ℂ 5 [((0, 0), 1), ((0, 1), 2), ((1, 0), 2), ((3, 4), 2), ((4, 3), 2)] = Tensor.structureConstants (R := ℂ) (Tensor.ofProducts ℤ 5 [((0, 0), 1), ((0, 1), 2), ((1, 0), 2), ((3, 4), 2), ((4, 3), 2)]) := by
    funext a b o
    exact Tensor.ofProducts_eq_cast ℂ 5 _ a b o
  rw [e]
  exact (Tensor.tensorRank_structureConstants_le_of_check _ 1 terms (by decide +kernel) ℂ (by simp)).trans
    (by decide)

theorem lower : 5 ≤ tensorRank (Tensor.ofProducts ℂ 5 [((0, 0), 1), ((0, 1), 2), ((1, 0), 2), ((3, 4), 2), ((4, 3), 2)]) := by
  refine pencil_lower (Tensor.ofProducts ℂ 5 [((0, 0), 1), ((0, 1), 2), ((1, 0), 2), ((3, 4), 2), ((4, 3), 2)]) 1 2 0 0 (by simp [Tensor.ofProducts]) 4 fun π hπ => ?_
  refine le_finrank_range_of_li _ (fun a => Pi.single (![0, 1, 3, 4] a) (1 : ℂ)) ?_
  rw [Fintype.linearIndependent_iff]
  intro c hc
  set γ := π (Pi.single 1 1) 2
  have hv : ∀ i j, (((tensorBilin (Tensor.ofProducts ℂ 5 [((0, 0), 1), ((0, 1), 2), ((1, 0), 2), ((3, 4), 2), ((4, 3), 2)])).compr₂ π).compr₂
      (LinearMap.proj 2 : (Fin 5 → ℂ) →ₗ[ℂ] ℂ)) (Pi.single i 1) (Pi.single j 1) =
      Tensor.ofProducts ℂ 5 [((0, 0), 1), ((0, 1), 2), ((1, 0), 2), ((3, 4), 2), ((4, 3), 2)] i j 2 + Tensor.ofProducts ℂ 5 [((0, 0), 1), ((0, 1), 2), ((1, 0), 2), ((3, 4), 2), ((4, 3), 2)] i j 1 * γ :=
    fun i j => compr_val _ (by decide) π hπ i j
  have e0 : c 0 * γ + c 1 = 0 := by
    have := LinearMap.congr_fun hc (Pi.single (0 : Fin 5) (1 : ℂ))
    simp [hv, Fin.sum_univ_succ, Tensor.ofProducts] at this
    linear_combination this
  have e1 : c 0 = 0 := by
    have := LinearMap.congr_fun hc (Pi.single (1 : Fin 5) (1 : ℂ))
    simp [hv, Fin.sum_univ_succ, Tensor.ofProducts] at this
    linear_combination this
  have e2 : c 2 = 0 := by
    have := LinearMap.congr_fun hc (Pi.single (4 : Fin 5) (1 : ℂ))
    simp [hv, Fin.sum_univ_succ, Tensor.ofProducts] at this
    linear_combination this
  have e3 : c 3 = 0 := by
    have := LinearMap.congr_fun hc (Pi.single (3 : Fin 5) (1 : ℂ))
    simp [hv, Fin.sum_univ_succ, Tensor.ofProducts] at this
    linear_combination this
  intro a
  fin_cases a
  · show c 0 = 0
    linear_combination e1
  · show c 1 = 0
    linear_combination e0 - γ * e1
  · show c 2 = 0
    linear_combination e2
  · show c 3 = 0
    linear_combination e3

theorem main  :
    OpenTanuki.bilinearRank (Catalogue.structureConstantMultiplication 5 ℂ (OpenTanuki.Tensor.ofProducts _ _ [((0, 0), 1), ((0, 1), 2), ((1, 0), 2), ((3, 4), 2), ((4, 3), 2)])) = 5 := by
  unfold Catalogue.structureConstantMultiplication
  show algebraRank ℂ (StructAlg ℂ _) = _
  rw [Phase1.algebraRank_structAlg]
  exact le_antisymm upper lower

end AlgebrasWithStructureConstants.R004029