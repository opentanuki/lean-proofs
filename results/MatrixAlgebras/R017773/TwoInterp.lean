import MatrixAlgebras.R017773.CubicDynamics

/-! When all moving labels have a common kernel direction, evaluating the
lifted identity there recovers any test from its fixed parameter levels. -/
namespace MatrixAlgebras.R017773.TwoImage
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
open MatrixAlgebras.R017773.Joint MatrixAlgebras.R017773.Family MatrixAlgebras.R017773.Frontier
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] {d : SquareAlgorithm K 21}
variable {v : Vec 3 K} {A B : Mat K} {s k u q : Vec 3 K}

open MatrixAlgebras.R017773.CubicCode MatrixAlgebras.R017773.Lifting
variable [IsAlgClosed K] (F : Pair d v) (I : Support 21)

lemma test_scale {i j} (hi : i ∈ F.G) (hj : j ∈ F.G) (eq : F.param i = F.param j) :
    ∃ c : K, ∀ T ∈ tests d v, gamma d j T = c * gamma d i T := by
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp ((F.parameter_iff hi hj).mp eq)
  refine ⟨F.t j * r / F.t i,fun T ht => ?_⟩
  change External.gammaForm d j T = _ * External.gammaForm d i T
  induction ht using Submodule.span_induction with
  | mem T ht =>
    obtain ⟨C,hc,a,rfl⟩ := ht
    obtain ⟨t,ht⟩ := (first_iff _ _ F.R.nonzero C).mp hc
    obtain ⟨x,y,h⟩ := F.coefficients hc ht
    change gamma d j (C a) = _ * gamma d i (C a)
    rw [ht,ht,h,h,← hr,eq,Pi.smul_apply,smul_eq_mul]
    have ne := (F.mem _).mp hi
    field_simp
  | zero => simp
  | add x y _ _ hx hy => rw [map_add,map_add,hx,hy,mul_add]
  | smul c x _ hx => rw [map_smul,map_smul,hx,smul_eq_mul,smul_eq_mul,mul_left_comm]

lemma still_lift (kill : ∀ i ∈ F.moving, point d k i = 0)
    {T} (ht : T ∈ tests d v) :
    ∃ f : Fin 21 → K, Lifting.eval d v f = (fun b => k b • T) ∧
      ∀ i, f i • point d v i = gamma d i T • point d k i := by
  induction ht using Submodule.span_induction with
  | mem T ht =>
    obtain ⟨C,hc,a,rfl⟩ := ht
    obtain ⟨t,ht⟩ := (first_iff _ _ F.R.nonzero C).mp hc
    refine ⟨_,reconstruct F.R.generic.1 F.R.nonzero hc ht a k,fun i => ?_⟩
    by_cases hi : i ∈ F.G
    · by_cases fix : CubicCode.Pair.Fixed d v i
      · obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp (fix k)
        rw [← hr,ht,Pi.smul_apply,smul_eq_mul,smul_smul]
        congr 1
        ring
      rw [kill i ((F.mem_moving i).mpr ⟨hi,fix⟩)]
      simp
    obtain ⟨r,s,coef⟩ := F.coefficients hc ht
    have he := not_ne_iff.mp (mt (F.mem i).mpr hi)
    simp [ht,coef,he]
  | zero => exact ⟨0,by simp; rfl,fun i => by simp [gamma]⟩
  | add x y _ _ hx hy =>
    obtain ⟨f,hf,ef⟩ := hx
    obtain ⟨g,hg,eg⟩ := hy
    refine ⟨f+g,?_,fun i => ?_⟩
    · funext b
      rw [map_add,hf,hg,Pi.add_apply,smul_add]
    change (f i + g i) • _ = External.gammaForm d i (x+y) • _
    rw [add_smul,ef,eg,map_add,add_smul]
    rfl
  | smul c x _ hx =>
    obtain ⟨f,hf,ef⟩ := hx
    refine ⟨c • f,?_,fun i => ?_⟩
    · funext b
      rw [map_smul,hf,Pi.smul_apply,smul_comm]
    change (c * f i) • _ = External.gammaForm d i (c • x) • _
    rw [map_smul,smul_eq_mul,← smul_smul,← smul_smul,ef]
    rfl


omit [IsAlgClosed K] in
lemma test_off {T} (ht : T ∈ tests d v) {i} (hi : i ∉ F.G) : gamma d i T = 0 := by
  change External.gammaForm d i T = 0
  induction ht using Submodule.span_induction with
  | mem T h =>
    obtain ⟨C,hc,a,rfl⟩ := h
    exact on_support d C a i (fun h => hi (F.all C hc h))
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add,hx,hy,add_zero]
  | smul c x _ hx => rw [map_smul,hx,smul_zero]

lemma still_detect (nk : k ≠ 0) (kill : ∀ i ∈ F.moving, point d k i = 0)
    {T} (ht : T ∈ tests d v) (zero : ∀ i ∈ F.still, gamma d i T = 0) : T = 0 := by
  obtain ⟨f,hf,ef⟩ := still_lift F kill ht
  have he : f = 0 := by
    funext i
    apply (smul_eq_zero.mp (show f i • point d v i = 0 from ?_)).resolve_right (F.R.nonzero i)
    rw [ef]
    by_cases hi : i ∈ F.G
    · by_cases fix : CubicCode.Pair.Fixed d v i
      · rw [zero i ((F.mem_still i).mpr ⟨hi,fix⟩),zero_smul]
      rw [kill i ((F.mem_moving i).mpr ⟨hi,fix⟩),smul_zero]
    rw [test_off F ht hi,zero_smul]
  obtain ⟨b,hb⟩ := nonzero_coord nk
  rw [he,map_zero] at hf
  exact (smul_eq_zero.mp (show k b • T = 0 from (congrFun hf b).symm)).resolve_left hb
open Classical

theorem four_le (nk : k ≠ 0) (kill : ∀ i ∈ F.moving, point d k i = 0) :
    4 ≤ (F.still.image F.param).card := by
  classical
  let J := F.still.image F.param
  choose j hj eq using fun t : ↥J => mem_image.mp t.property
  let E : ↥(tests d v) →ₗ[K] (↥J → K) :=
    LinearMap.pi fun t => (External.gammaForm d (j t)).comp (tests d v).subtype
  have inj : Function.Injective E := by
    apply LinearMap.ker_eq_bot.mp
    refine eq_bot_iff.mpr (fun T hT => ?_)
    apply Subtype.ext
    refine still_detect F nk kill T.property (fun i hi => ?_)
    let a : ↥J := ⟨F.param i, mem_image_of_mem _ hi⟩
    obtain ⟨c,hc⟩ := test_scale F ((F.mem_still _).mp (hj a)).1
      ((F.mem_still _).mp hi).1 (eq a)
    have he : gamma d (j a) T.val = 0 := congrFun (LinearMap.mem_ker.mp hT) a
    rw [hc _ T.property,he,mul_zero]
  have h := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi,Fintype.card_coe,F.tests,F.he] at h
  exact h

end
end MatrixAlgebras.R017773.TwoImage

