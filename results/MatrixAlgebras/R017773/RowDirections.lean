import MatrixAlgebras.R017773.RowBlocks
import MatrixAlgebras.R017773.SevenSpan

/-! Low product rank forces each block to have proportional projected
columns. Indeed its complementary row already gives two independent
products vanishing on the block. -/
namespace MatrixAlgebras.R017773.RowRank
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedStationary MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProjectedWitness
open MatrixAlgebras.R017773.RayDimension Filter Topology
open MatrixAlgebras.R017773.Few MatrixAlgebras.R017773.RectCut
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] {d : SquareAlgorithm K 21}
variable {s : Vec 3 K} (P Q : Setup d s)
variable {x t : Vec 3 K}

def readPair (i j : P.J) : ↥P.G →ₗ[K] K × K :=
  ((LinearMap.proj i).prod (LinearMap.proj j)).comp P.G.subtype

lemma onto {i j : P.J} (hi : P.rows x i ≠ 0) (hj : P.rows x j ≠ 0)
    (ne : point d P.v i.val ∉ K ∙ point d P.v j.val) (c : K × K) :
    ∃ l, P.code x l i = c.1 ∧ P.code x l j = c.2 := by
  obtain ⟨u,uj,ui⟩ := Conductor.dual (P.active _ j.property) ne
  obtain ⟨v,vi,vj⟩ := Conductor.dual (P.active _ i.property)
    (fun h => ne (Extras.reverse_line (P.active _ j.property) h))
  let r := c.1 / P.rows x i
  let b := c.2 / P.rows x j
  refine ⟨r • u + b • v,?_,?_⟩
  · change ((r • u + b • v) ⬝ᵥ point d P.v i.val) * beta d (vecMulVec x s) i.val = _
    rw [← P.row_apply x i,add_dotProduct,smul_dotProduct,smul_dotProduct,ui,vi,
      smul_zero,add_zero,smul_eq_mul,mul_one,div_mul_cancel₀ _ hi]
  change ((r • u + b • v) ⬝ᵥ point d P.v j.val) * beta d (vecMulVec x s) j.val = _
  rw [← P.row_apply x j,add_dotProduct,smul_dotProduct,smul_dotProduct,uj,vj,
    smul_zero,zero_add,smul_eq_mul,mul_one,div_mul_cancel₀ _ hj]

lemma double (sep : Separated P) (nz : P.rows t ≠ 0)
    {i j : P.J} (hi : P.rows t i = 0) (hj : P.rows t j = 0) :
    2 ≤ Module.finrank K (readPair P i j).ker := by
  obtain ⟨u,hu⟩ := Function.ne_iff.mp nz
  obtain ⟨v,hv,ne⟩ := sep t nz _ (P.active _ u.property)
  let N := (readPair P i j).ker
  let F := (readPair P v u).comp N.subtype
  have surj : Function.Surjective F := by
    intro c
    obtain ⟨l,hl,hl'⟩ := onto P hv hu ne c
    let w : ↥P.G := ⟨P.code t l,P.code_le t ⟨l,rfl⟩⟩
    have member : w ∈ N := by
      apply LinearMap.mem_ker.mpr
      apply Prod.ext
      · change (l ⬝ᵥ point d P.v i.val) * beta d (vecMulVec t s) i.val = 0
        rw [← P.row_apply t i,hi,mul_zero]
      change (l ⬝ᵥ point d P.v j.val) * beta d (vecMulVec t s) j.val = 0
      rw [← P.row_apply t j,hj,mul_zero]
    exact ⟨⟨w,member⟩,Prod.ext hl hl'⟩
  have hf := LinearMap.finrank_le_finrank_of_surjective surj
  rw [Module.finrank_prod,Module.finrank_self] at hf
  exact hf

lemma parallel (gen : General d s x) (sep : Separated P)
    (nz : P.rows t ≠ 0) (small : Module.finrank K P.G ≤ 3)
    (i) (hi : i ∈ blockSet d s t) (j) (hj : j ∈ blockSet d s t) :
    point d P.v i ∈ K ∙ point d P.v j := by
  obtain ⟨inT,ki⟩ := (block_iff _ _).mp hi
  obtain ⟨jnT,kj⟩ := (block_iff _ _).mp hj
  let m : P.J := ⟨i,active P i inT⟩
  let n : P.J := ⟨j,active P j jnT⟩
  have low := double P sep nz ((P.row_apply t m).trans ki) ((P.row_apply t n).trans kj)
  by_contra ne
  have surj : Function.Surjective (readPair P m n) := by
    intro c
    obtain ⟨l,hl,hl'⟩ := onto P (show P.rows x m ≠ 0 by rw [P.row_apply]; exact gen _ inT)
      (show P.rows x n ≠ 0 by rw [P.row_apply]; exact gen _ jnT) ne c
    exact ⟨⟨P.code x l,P.code_le x ⟨l,rfl⟩⟩,Prod.ext hl hl'⟩
  have he := (readPair P m n).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj,finrank_top,Module.finrank_prod,Module.finrank_self] at he
  omega


lemma stable (gen : General d s x) (sep : Separated P) (nz : P.rows t ≠ 0)
    (sq : Separated Q) (low : Low d s)
    {j : Fin 21} (hj : j ∈ blockSet d s t) (ny : point d Q.v j ∉ K ∙ point d P.v j)
    {i} (hi : i ∈ blockSet d s t) :
    ∃ c : K, point d P.v i = c • point d P.v j ∧ point d Q.v i = c • point d Q.v j := by
  have transfer (R : Setup d s) : R.rows t ≠ 0 := by
    obtain ⟨k,hk⟩ := Function.ne_iff.mp nz
    let l : R.J := ⟨k,by rw [R.retained_eq,← P.retained_eq]; exact k.property⟩
    exact fun e => hk (congrFun e l)
  have ns : ∀ᶠ u in 𝓝[≠] (0 : K), u ≠ 0 := self_mem_nhdsWithin
  obtain ⟨a,⟨hv,h⟩,ha⟩ :=
    ((((valid_near P Q).and (sep_near P Q sep)).filter_mono nhdsWithin_le_nhds).and ns).exists
  let R := move P Q a hv
  obtain ⟨p,hp⟩ := Submodule.mem_span_singleton.mp (parallel P gen sep nz (low P sep) _ hi _ hj)
  obtain ⟨q,hq⟩ := Submodule.mem_span_singleton.mp
    (parallel Q gen sq (transfer Q) (low Q sq) _ hi _ hj)
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp
    (parallel R gen (h hv) (transfer R) (low R (h hv)) _ hi _ hj)
  have nj := P.active j (active P _ ((block_iff _ _).mp hj).1)
  obtain ⟨m,mx,my⟩ := Conductor.dual nj ny
  change r • (U d j *ᵥ (P.v + a • Q.v)) = U d i *ᵥ (P.v + a • Q.v) at hr
  unfold point at hp hq mx my
  rw [mulVec_add,mulVec_add,mulVec_smul,mulVec_smul,← hp,← hq] at hr
  have eq : r = q := by
    have e := congrArg (fun v => m ⬝ᵥ v) hr
    simp only [dotProduct_add,dotProduct_smul,mx,my,smul_eq_mul,mul_zero,zero_add,mul_one] at e
    exact mul_right_cancel₀ ha (e.trans (mul_comm a q))
  refine ⟨r,?_,by rw [eq]; exact hq.symm⟩
  rw [smul_add,eq,smul_comm q a,add_left_inj] at hr
  exact hp.symm.trans (eq ▸ hr.symm)

lemma no_four (size : P.J.card = 18) (big : 4 ≤ (blockSet d s t).card) (j : Fin 21)
    (prop : ∀ i ∈ blockSet d s t, ∃ c : K, ∀ z, s ⬝ᵥ z = 0 →
      U d i *ᵥ z = c • (U d j *ᵥ z)) : False := by
  let G := blockSet d s t
  have sub : G ⊆ P.J := fun i hi => active P _ ((block_iff _ _).mp hi).1
  let idB : EraseB d s ∅ := ⟨LinearMap.id,fun _ _ _ => rfl,fun _ i hi => (notMem_empty i hi).elim⟩
  have h := off_cost idB P (by simpa using sub) j prop
  rw [sdiff_empty,size] at h
  change 14 + G.card ≤ 18 at h
  change 4 ≤ G.card at big
  obtain ⟨i,hi,⟨M⟩⟩ := pivotB d P.ns (G := P.J \ G)
    (by rw [card_sdiff_of_subset sub,size]; omega)
  obtain ⟨ip,ix⟩ := mem_sdiff.mp hi
  have sub' : G ⊆ P.J \ {i} := by
    intro l hl
    exact mem_sdiff.mpr ⟨sub hl,fun he => ix ((mem_singleton.mp he) ▸ hl)⟩
  have k := off_cost M P sub' j prop
  rw [card_sdiff_of_subset (singleton_subset_iff.mpr ip),size,card_singleton] at k
  omega

lemma fixed (gen : General d s x) (sep : Separated P) (nz : P.rows t ≠ 0)
    (low : Low d s) (size : P.J.card = 18) (big : 4 ≤ (blockSet d s t).card) :
    ∃ a : Vec 3 K, a ≠ 0 ∧ ∀ i ∈ blockSet d s t, Gone d s a i := by
  obtain ⟨Q,sq,ne⟩ := second_sep P sep
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (blockSet d s t).card by omega)
  have nq : Q.rows t ≠ 0 := by
    obtain ⟨k,hk⟩ := Function.ne_iff.mp nz
    let l : Q.J := ⟨k,by rw [Q.retained_eq,← P.retained_eq]; exact k.property⟩
    exact fun e => hk (congrFun e l)
  by_cases hy : point d Q.v j ∈ K ∙ point d P.v j
  · refine ⟨_,P.active j (active P _ ((block_iff _ _).mp hj).1),fun i hi z hz => ?_⟩
    obtain ⟨a,b,rfl⟩ := TripleRigidity.span ne z hz
    rw [mulVec_add,mulVec_smul,mulVec_smul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (parallel P gen sep nz (low P sep) _ hi _ hj))
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_trans
        (parallel Q gen sq nq (low Q sq) _ hi _ hj) hy))
  exfalso
  apply no_four P size big j
  intro i hi
  obtain ⟨c,hp,hq⟩ := stable P Q gen sep nz sq low hj hy hi
  refine ⟨c,fun z hz => ?_⟩
  obtain ⟨a,b,rfl⟩ := TripleRigidity.span ne z hz
  unfold point at hp hq
  rw [mulVec_add,mulVec_add,mulVec_smul,mulVec_smul,mulVec_smul,mulVec_smul,
    hp,hq,smul_add,smul_comm c a,smul_comm c b]

end
end MatrixAlgebras.R017773.RowRank
