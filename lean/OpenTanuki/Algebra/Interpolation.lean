import OpenTanuki.Algebra.Product
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Interpolation bounds for the rank of multiplication. Surjective evaluation at the
target and injective evaluation of products at the sample algebras factor multiplication
through the product of the sample algebras. -/

namespace OpenTanuki

variable {F K A B : Type*} [Field F] [CommRing K] [Algebra F K]
  [CommRing A] [Algebra F A] [Module.Finite F A]
  [CommRing B] [Algebra F B] [Module.Finite F B]

/-- Multiplication in the target algebra factors through the sample algebra when target evaluation
is surjective on the input space and sample evaluation is injective on the product space. -/
theorem algebraRank_le_of_interpolation (V W : Submodule F K)
    (hmul : ∀ x y : V, (x : K) * (y : K) ∈ W)
    (target : V →ₗ[F] B) (targetProduct : W →ₗ[F] B)
    (sample : V →ₗ[F] A) (sampleProduct : W →ₗ[F] A)
    (hsurj : Function.Surjective target) (hinj : Function.Injective sampleProduct)
    (ht : ∀ x y : V, targetProduct ⟨x.val * y.val, hmul x y⟩ = target x * target y)
    (hs : ∀ x y : V, sampleProduct ⟨x.val * y.val, hmul x y⟩ = sample x * sample y) :
    algebraRank F B ≤ algebraRank F A := by
  obtain ⟨lift, hlift⟩ := target.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj)
  obtain ⟨recover, hrecover⟩ := sampleProduct.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hinj)
  refine algebraRank_le_of_factor (sample.comp lift) (targetProduct.comp recover) fun x y => ?_
  have htx (z : B) : target (lift z) = z := LinearMap.congr_fun hlift z
  have hrs (z : W) : recover (sampleProduct z) = z := LinearMap.congr_fun hrecover z
  simp only [LinearMap.comp_apply]
  rw [← hs, hrs, ht, htx, htx]

/-- Scalar multiplication as a bilinear map over the scalar field has rank at most one. -/
theorem algebraRank_self_le_one (F : Type*) [Field F] : algebraRank F F ≤ 1 := by
  have h := tensorRank_le_mul_left (structureTensor (Module.finBasis F F))
  rw [← algebraRank_eq, Module.finrank_self, one_mul] at h
  exact h

/-- Componentwise multiplication of `r` scalars has rank at most `r`. -/
theorem algebraRank_pi_self_le (F : Type*) [Field F] {ι : Type*} [Fintype ι] :
    algebraRank F (ι → F) ≤ Fintype.card ι :=
  (algebraRank_pi_le (fun _ : ι => F)).trans (by
    calc
      _ ≤ ∑ _i : ι, 1 := Finset.sum_le_sum fun _ _ => algebraRank_self_le_one F
      _ = _ := by simp)

/-- Injective scalar evaluation on a finite-dimensional space remains injective on a selection
of as many coordinates as the dimension of the space. -/
theorem exists_restrict_evaluation_injective {ι V : Type*} [Fintype ι]
    [AddCommGroup V] [Module F V] [Module.Finite F V] (e : V →ₗ[F] ι → F)
    (he : Function.Injective e) :
    ∃ j : Fin (Module.finrank F V) → ι, Function.Injective j ∧
      Function.Injective (fun v : V => fun i => e v (j i)) := by
  let φ (i : ι) : Module.Dual F V := (LinearMap.proj i).comp e
  have hspan : Submodule.span F (Set.range φ) = ⊤ := by
    apply top_unique
    intro ψ _
    apply mem_span_of_iInf_ker_le_ker
    intro x hx
    have hx₀ : e x = e 0 := by
      rw [map_zero]
      funext i
      exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hx i)
    rw [he hx₀]
    exact (LinearMap.ker ψ).zero_mem
  have hselect := Submodule.exists_fun_fin_finrank_span_eq F (Set.range φ)
  rw [hspan, finrank_top, Subspace.dual_finrank_eq] at hselect
  obtain ⟨ψ, hψ, hψspan, hψind⟩ := hselect
  choose j hj using hψ
  let f : V →ₗ[F] (Fin (Module.finrank F V) → F) := LinearMap.pi (fun i => φ (j i))
  refine ⟨j, fun i k hik => hψind.injective ((hj i).symm.trans (hik ▸ hj k)), ?_⟩
  change Function.Injective f
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro x hx
  have hzero : Submodule.span F (Set.range ψ) ≤ LinearMap.ker (Module.Dual.eval F V x) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hfx : f x = 0 := LinearMap.mem_ker.mp hx
    change ψ i x = 0
    exact (LinearMap.congr_fun (hj i) x).symm.trans (congrFun hfx i)
  have hx₀ : e x = e 0 := by
    rw [map_zero]
    funext i
    have hi : φ i ∈ Submodule.span F (Set.range ψ) := by
      rw [hψspan]
      exact Submodule.mem_top
    exact LinearMap.mem_ker.mp (hzero hi)
  exact (Submodule.mem_bot F).mpr (he hx₀)

/-- With scalar samples, the interpolation bound needs at most the dimension of the product
space, even if more samples are supplied to obtain injectivity. -/
theorem algebraRank_le_finrank_of_scalar_interpolation {ι : Type*} [Fintype ι]
    (V W : Submodule F K) [Module.Finite F W]
    (hmul : ∀ x y : V, (x : K) * (y : K) ∈ W)
    (target : V →ₗ[F] B) (targetProduct : W →ₗ[F] B)
    (sample : V →ₗ[F] ι → F) (sampleProduct : W →ₗ[F] ι → F)
    (hsurj : Function.Surjective target) (hinj : Function.Injective sampleProduct)
    (ht : ∀ x y : V, targetProduct ⟨x.val * y.val, hmul x y⟩ = target x * target y)
    (hs : ∀ x y : V, sampleProduct ⟨x.val * y.val, hmul x y⟩ = sample x * sample y) :
    algebraRank F B ≤ Module.finrank F W := by
  obtain ⟨j, _, h⟩ := exists_restrict_evaluation_injective sampleProduct hinj
  let restrict : (ι → F) →ₗ[F] (Fin (Module.finrank F W) → F) :=
    LinearMap.pi fun i => LinearMap.proj (j i)
  refine (algebraRank_le_of_interpolation V W hmul target targetProduct (restrict.comp sample)
    (restrict.comp sampleProduct) hsurj h ht ?_).trans ?_
  · intro x y
    funext i
    exact congrFun (hs x y) (j i)
  · simpa only [Fintype.card_fin] using algebraRank_pi_self_le F (ι := Fin (Module.finrank F W))

end OpenTanuki
