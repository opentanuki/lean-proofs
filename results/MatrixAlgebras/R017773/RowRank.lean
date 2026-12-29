import MatrixAlgebras.R017773.RowSections

/-! A second transverse sample preserves full projected column rank.
The row relations at the two samples then hold on the entire plane. -/
namespace MatrixAlgebras.R017773.RowRank
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedStationary MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProjectedWitness
open MatrixAlgebras.R017773.RayDimension Filter Topology
open MatrixAlgebras.R017773.Few MatrixAlgebras.R017773.RectCut
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] {d : SquareAlgorithm K 21}
variable {s : Vec 3 K} (P Q : Setup d s)
variable [CompleteSpace K] {x : Vec 3 K}

def codeAt (x z : Vec 3 K) : Vec 3 K →ₗ[K] P.X where
  toFun l i := (l ⬝ᵥ point d z i.val) * betaForm d i.val (vecMulVec x s)
  map_add' a b := by funext i; simp [add_dotProduct,add_mul]
  map_smul' c a := by funext i; simp [smul_dotProduct,mul_assoc]

lemma near (gen : General d s x) (all : Spans P) :
    ∀ᶠ t in 𝓝 (0 : K), ∀ h : Valid P Q t, Spans (move P Q t h) := by
  have hc (l) : Continuous (fun z => codeAt P x z l) := by
    apply continuous_pi
    intro i
    change Continuous (fun z => (l ⬝ᵥ point d z i.val) * betaForm d i.val (vecMulVec x s))
    unfold point
    fun_prop
  have h := LocalRank.lower (codeAt P x) hc P.v
  have ht := (path_continuous P Q).tendsto 0
  rw [path_zero] at ht
  filter_upwards [ht.eventually h] with t hh
  intro hv
  let R := move P Q t hv
  have low : Module.finrank K (P.code x).range ≤ Module.finrank K (R.code x).range := hh
  rw [LinearMap.finrank_range_of_inj (injective P gen all)] at low
  have he := (R.code x).finrank_range_add_finrank_ker
  have inj := LinearMap.ker_eq_bot.mp (show (R.code x).ker = ⊥ from
    Submodule.finrank_eq_zero.mp (by omega))
  intro l hl
  apply inj
  rw [map_zero]
  funext i
  change (l ⬝ᵥ point d R.v i.val) * beta d (vecMulVec x s) i.val = 0
  by_cases h : R.rows x i = 0
  · rw [← R.row_apply x i,h,mul_zero]
  exact mul_eq_zero_of_left (hl i.val (visible R h)) _

lemma another (gen : General d s x) (all : Spans P) (sep : Separated P) :
    ∃ Q : Setup d s, Q.v ∉ K ∙ P.v ∧ Spans Q ∧ Separated Q := by
  obtain ⟨Q,_,hn⟩ := Line.generic d P.ns P.nv
  have ok := ((valid_near P Q).and (near P Q gen all)).and (sep_near P Q sep)
  have nz : ∀ᶠ t in 𝓝[≠] (0 : K), t ≠ 0 := self_mem_nhdsWithin
  obtain ⟨t,⟨⟨hv,hr⟩,hs⟩,ht⟩ := ((ok.filter_mono nhdsWithin_le_nhds).and nz).exists
  refine ⟨move P Q t hv,fun h => hn ?_,hr hv,hs hv⟩
  have h' : P.v + t • Q.v ∈ K ∙ P.v := h
  have hm : t • Q.v ∈ K ∙ P.v := by
    simpa using Submodule.sub_mem _ h' (Submodule.mem_span_singleton_self P.v)
  exact (Submodule.smul_mem_iff _ ht).mp hm

def Low (d : SquareAlgorithm K 21) (s : Vec 3 K) : Prop :=
  ∀ P : Setup d s, Separated P → Module.finrank K P.G ≤ 3

lemma relation (gen : General d s x) (all : Spans P) (sep : Separated P)
    (low : Low d s) (t : Vec 3 K) : mask d s x t ∈ Rel d s := by
  obtain ⟨Q,hn,hq,sq⟩ := another P gen all sep
  refine ⟨support _ _,?_⟩
  intro u z hz C
  obtain ⟨r,b,rfl⟩ := plane_span P.ns P.nv hn P.sv Q.sv hz
  have eq (i : Fin 21) : u ⬝ᵥ point d (r • P.v + b • Q.v) i =
      r * (u ⬝ᵥ point d P.v i) + b * (u ⬝ᵥ point d Q.v i) := by
    simp [point,mulVec_add,mulVec_smul,dotProduct_add,dotProduct_smul]
  simp_rw [eq,add_mul,mul_assoc r,mul_assoc b]
  rw [sum_add_distrib,← mul_sum,← mul_sum,vanish P gen all (low P sep),
    vanish Q gen hq (low Q sq),mul_zero,mul_zero,zero_add]

end
end MatrixAlgebras.R017773.RowRank
