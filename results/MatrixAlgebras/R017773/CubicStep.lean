import MatrixAlgebras.R017773.CubicLevels

/-! Multiplication by the parameter raises the lifted family into
a rescaled copy of its degree-two space. -/
namespace MatrixAlgebras.R017773.CubicCode
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
open MatrixAlgebras.R017773.Frontier MatrixAlgebras.R017773.Lifting
set_option Elab.async false
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] [IsAlgClosed K]
variable {d : SquareAlgorithm K 21} {v : Vec 3 K}

namespace Pair
variable (F : Pair d v)

set_option linter.unusedSectionVars false in
include F in
lemma expands {C} (hc : C ∈ D d v) : ∃ r s : K, C = r • F.A + s • F.B := by
  let X := K ∙ F.B
  let Y := K ∙ F.A
  have h₁ : Module.finrank K X = 1 := finrank_span_singleton F.nb
  have h₂ : Module.finrank K Y = 1 := finrank_span_singleton
    (show F.A ≠ 0 from fun h => F.ind (by rw [h]; exact Submodule.zero_mem _))
  have hj : Disjoint X Y := Submodule.disjoint_span_singleton_of_notMem F.ind
  have h := Submodule.finrank_sup_add_finrank_inf_eq X Y
  rw [hj.eq_bot,finrank_bot,h₁,h₂] at h
  have he : X ⊔ Y = D d v := Submodule.eq_of_le_of_finrank_le
    (sup_le (Submodule.span_le.mpr <| Set.singleton_subset_iff.mpr F.hb)
      (Submodule.span_le.mpr <| Set.singleton_subset_iff.mpr F.ha)) (by rw [F.hd]; omega)
  rw [← he] at hc
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hc
  obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hx
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hy
  exact ⟨r,s,add_comm _ _⟩

lemma coefficients {C} (hc : C ∈ D d v) {t : Fin 21 → K}
    (ht : ∀ i a, gamma d i (C a) = t i * point d v i a) :
    ∃ r s : K, ∀ i, t i = F.t i * (r + s * F.param i) := by
  obtain ⟨r,s,rfl⟩ := F.expands hc
  refine ⟨r,s,fun i => ?_⟩
  obtain ⟨a,ha⟩ := nonzero_coord (F.R.nonzero i)
  apply mul_right_cancel₀ ha
  rw [← ht,Pi.add_apply,Pi.smul_apply,Pi.smul_apply]
  change External.gammaForm d i (_ + _) = _
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  change r * gamma d i (F.A a) + s * gamma d i (F.B a) = _
  rw [F.av,F.bv]
  ring

def shift : Module.End K (Fin 21 → K) where
  toFun f i := F.param i * f i
  map_add' f g := by funext i; simp [mul_add]
  map_smul' t f := by funext i; simp [mul_left_comm]

def step : Submodule K (Fin 21 → K) :=
  lifted d v ⊔ (lifted d v).map F.shift

namespace Chain
variable {F} (H : F.Chain)

def scale : Module.End K (Fin 21 → K) where
  toFun f i := (F.t i / (H.a ⬝ᵥ point d v i)) * f i
  map_add' f g := by funext i; simp [mul_add]
  map_smul' t f := by funext i; simp [mul_left_comm]

set_option linter.deprecated false in
lemma single (u : Vec 3 K) (a : Fin 3) (z : Vec 3 K) :
    (fun i => (F.t i / (H.a ⬝ᵥ point d v i)) * ((u ⬝ᵥ point d v i) * point d z i a))
      ∈ (secondSpan d v F.G).map H.scale := by
  classical
  let f : Fin 21 → K := fun i => if i ∈ F.G then (u ⬝ᵥ point d v i) *
    ((Pi.single a 1 : Vec 3 K) ⬝ᵥ point d z i) else 0
  refine ⟨f,Submodule.subset_span ⟨u,Pi.single a 1,z,rfl⟩,?_⟩
  funext i
  by_cases hi : i ∈ F.G
  · simp only [scale,f,LinearMap.coe_mk,AddHom.coe_mk,if_pos hi,single_one_dotProduct]
  have ht := not_ne_iff.mp (mt (F.mem i).mpr hi)
  simp [scale,ht]

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
lemma upper : F.step ≤ (secondSpan d v F.G).map H.scale := by
  have both : lifted d v ≤ (secondSpan d v F.G).map H.scale ⊓
      ((secondSpan d v F.G).map H.scale).comap F.shift := by
    apply Submodule.span_le.mpr
    rintro _ ⟨C,hc,t,ht,a,z,rfl⟩
    obtain ⟨r,s,h⟩ := F.coefficients hc ht
    constructor
    · change _ ∈ (secondSpan d v F.G).map H.scale
      convert H.single (r • H.a + s • H.b) a z using 1
      funext i
      rw [h]
      by_cases hi : i ∈ F.G
      · rw [add_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul,
          (H.values i hi).1]
        have ne := H.weight_ne _ hi
        field_simp <;> ring
      have zero := not_ne_iff.mp (mt (F.mem i).mpr hi)
      simp [zero]
    · apply Submodule.mem_comap.mpr
      convert H.single (r • H.b + s • H.c) a z using 1
      funext i
      simp only [shift,LinearMap.coe_mk,AddHom.coe_mk,h]
      by_cases hi : i ∈ F.G
      · rw [add_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul,
          (H.values i hi).2,(H.values i hi).1]
        have ne := H.weight_ne _ hi
        field_simp <;> ring
      have zero := not_ne_iff.mp (mt (F.mem i).mpr hi)
      simp [zero]
  exact sup_le (both.trans inf_le_left) (Submodule.map_le_iff_le_comap.mpr (both.trans inf_le_right))

end Chain

lemma upper : Module.finrank K F.step ≤ Module.finrank K (secondSpan d v F.G) := by
  obtain ⟨H⟩ := F.chain
  exact (Submodule.finrank_mono H.upper).trans (Submodule.finrank_map_le _ _)

lemma first_le : Module.finrank K (lifted d v) ≤ Module.finrank K (secondSpan d v F.G) :=
  (Submodule.finrank_mono (show lifted d v ≤ F.step from le_sup_left)).trans F.upper

end Pair

end
end MatrixAlgebras.R017773.CubicCode

