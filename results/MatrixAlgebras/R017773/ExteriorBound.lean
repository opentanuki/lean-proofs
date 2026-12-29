import MatrixAlgebras.R017773.ExteriorRank

/-!
When the second conductor is factored through a single isomorphism,
the alternating projection of the physical space has dimension three.
It vanishes on the nine projected tests and on the two other copies
of the full-image tests. -/

namespace MatrixAlgebras.R017773.Exterior
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
open MatrixAlgebras.R017773.Joint MatrixAlgebras.R017773.OneWord
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] {r : ℕ}
variable {d : SquareAlgorithm K r} {v : Vec 3 K}

lemma transfer (hg : Good d v) (z : Vec 3 K)
    (hz : Full (fun i => wedge d i *ᵥ z)) : Full (fun i => wedge d i *ᵥ v) := by
  obtain ⟨i,j,k,h⟩ := (triple_iff _).mp hz
  exact (triple_iff _).mpr ⟨i,j,k,fun he => h (hg i j k he z)⟩

variable (Q : Factor d v)

lemma outer (ho : Outside d v) : ∃ t : Vec 3 K, t ⬝ᵥ v ≠ 0 ∧ ∀ i, Q.word i = 0 → t ᵥ* V d i = 0 := by
  classical
  let I := univ.filter fun i => Q.word i = 0
  have annih : images d I ≤ (Placement.row Q.f).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,u,rfl⟩
    have he := Q.eval i
    rw [(mem_filter.mp hi).2,zero_smul] at he
    have zero : Q.f ᵥ* V d i = 0 := (bijective Q.inv).1 (he.trans (map_zero Q.A.vecMulLinear).symm)
    change Q.f ⬝ᵥ (V d i *ᵥ u) = 0
    rw [dotProduct_mulVec,zero,zero_dotProduct]
  have hn : v ∉ images d I := by
    intro h
    rw [ho I h] at annih
    apply Q.ne
    funext j
    have hz : Q.f ⬝ᵥ Pi.single j 1 = 0 := annih Submodule.mem_top
    rw [dotProduct_single_one] at hz
    exact hz
  obtain ⟨t,ht,hz⟩ := separate hn
  refine ⟨t,ht,fun i hi => ?_⟩
  funext j
  have h := hz (V d i *ᵥ Pi.single j 1)
    (Submodule.subset_span (show ∃ k ∈ I, ∃ z, V d k *ᵥ z = V d i *ᵥ Pi.single j 1 from
      ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,_,rfl⟩))
  rw [dotProduct_mulVec,dotProduct_single_one] at h
  exact h

def coordinates (t : Vec 3 K) (i : Fin r) :=
  point d v i ⨯₃ ((t ᵥ* V d i) ᵥ* Q.A)

lemma wedge_eq (t : Vec 3 K) (i : Fin r) :
    Q.A.adjugate *ᵥ (wedge d i *ᵥ (Q.f ⨯₃ t)) = Q.word i • coordinates Q t i := by
  unfold wedge coordinates
  rw [← cross_map,← cross_map,Q.eval,map_smul,LinearMap.smul_apply]

lemma projected (hg : Good d v) (ho : Outside d v) :
    ∃ t : Vec 3 K, t ⬝ᵥ v = 0 ∧ Full (coordinates Q t) := by
  obtain ⟨t,ht,kill⟩ := outer Q ho
  have h := full_projected d ht Q.inv
  have at_f : Full (fun i => wedge d i *ᵥ (Q.f ⨯₃ t)) := by
    apply (adj_iff Q.inv _).mp
    intro z hz
    apply h z
    intro i
    by_cases hi : Q.word i = 0
    · simp [kill i hi]
    · have e : z ⬝ᵥ (Q.A.adjugate *ᵥ (wedge d i *ᵥ (Q.f ⨯₃ t))) = 0 := hz i
      rw [wedge_eq,dotProduct_smul,smul_eq_mul] at e
      exact (mul_eq_zero.mp e).resolve_left hi
  have at_v := (adj_iff Q.inv _).mpr (transfer hg _ at_f)
  obtain ⟨b,hb⟩ := normalize Q.ne
  have eq : Q.f ⨯₃ (v ⨯₃ b) = v := by
    rw [cross_cross_eq_smul_sub_smul',dotProduct_comm Q.f b,hb,dotProduct_comm v Q.f,Q.kill,
      one_smul,zero_smul,sub_zero]
  refine ⟨v ⨯₃ b,(dotProduct_comm _ _).trans (dot_self_cross _ _),?_⟩
  intro z hz
  apply at_v z
  intro i
  change z ⬝ᵥ (Q.A.adjugate *ᵥ (wedge d i *ᵥ v)) = 0
  have eq' := wedge_eq Q (v ⨯₃ b) i
  rw [eq] at eq'
  rw [eq',dotProduct_smul,hz,smul_zero]

def reduction (t : Vec 3 K) : ↥(H d v univ) →ₗ[K] Vec 3 K :=
  (extract t Q.A).comp (H d v univ).subtype

lemma surj (t : Vec 3 K) (ht : Full (coordinates Q t)) :
    Function.Surjective (reduction Q t) := by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  intro z _
  by_contra hn
  obtain ⟨w,hw,hz⟩ := separate hn
  have zero := ht w (fun i => hz _ (show coordinates Q t i ∈ (reduction Q t).range from
    ⟨⟨_,Five.y_mem d v i⟩,extract_label d v t Q.A i⟩))
  exact hw (by rw [zero,zero_dotProduct])

lemma symm {T : Mat K} (hT : T ∈ E d v) : skew (T * Q.A) = 0 := by
  have eq (i j : Fin 3) : (T * Q.A) i j = (T * Q.A) j i := by
    have he := Q.valid T hT (Pi.single i 1) (Pi.single j 1)
    simpa using! he
  funext a
  obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  · exact sub_eq_zero.mpr (eq 1 2)
  · exact sub_eq_zero.mpr (eq 2 0)
  · exact sub_eq_zero.mpr (eq 0 1)

include Q in
theorem physical_bound (hv : v ≠ 0) (hg : Good d v) (ho : Outside d v) :
    12 + 2 * Module.finrank K (E d v) ≤ Module.finrank K (H d v univ) := by
  obtain ⟨t,ht,full⟩ := projected Q hg ho
  obtain ⟨i,hi⟩ := nonzero_coord hv
  obtain ⟨j,k,hij,hik,hjk⟩ : ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    · exact ⟨1,2,by decide⟩
    · exact ⟨0,2,by decide⟩
    · exact ⟨0,1,by decide⟩
  let F := (three d v j k).codRestrict (H d v univ) (three_mem d v j k)
  have inj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro f hf
    have zero : three d v j k f = 0 := congrArg Subtype.val hf
    have h₁ : f.1 = 0 := by
      simpa [three,Pi.single_apply,hij,hik,hi] using congrFun zero i
    have h₂ : f.2.1.val = 0 := by
      simpa [three,Pi.single_apply,h₁,hjk] using congrFun zero j
    have h₃ : f.2.2.val = 0 := by
      simpa [three,Pi.single_apply,h₁,hjk.symm] using congrFun zero k
    exact Prod.ext h₁ (Prod.ext (Subtype.ext h₂) (Subtype.ext h₃))
  have sub : F.range ≤ (reduction Q t).ker := by
    rintro _ ⟨f,rfl⟩
    change extract t Q.A (three d v j k f) = 0
    let pure (x : Vec 3 K) (C : Mat K) := fun b => x b • C
    change extract t Q.A (pure v f.1 + pure (Pi.single j 1) f.2.1.val +
      pure (Pi.single k 1) f.2.2.val) = 0
    unfold pure
    rw [map_add,map_add,extract_pure,extract_pure,extract_pure,symm Q f.2.1.property,
      symm Q f.2.2.property,ht,smul_zero,smul_zero,zero_smul,add_zero,add_zero]
  have dim := (reduction Q t).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (surj Q t full),finrank_top,
    show Module.finrank K (Vec 3 K) = 3 by simp [Vec]] at dim
  have le := Submodule.finrank_mono sub
  rw [LinearMap.finrank_range_of_inj inj,Module.finrank_prod,Module.finrank_prod,
    show Module.finrank K (Mat K) = 9 by simp [Mat,Module.finrank_matrix]] at le
  omega

include Q in
theorem bound (hv : v ≠ 0) (hg : Good d v) (ho : Outside d v) :
    12 + 2 * Module.finrank K (E d v) ≤ r := by
  have low := physical_bound Q hv hg ho
  have hu := Physical.rank d v univ
  rw [card_univ,Fintype.card_fin] at hu
  omega

theorem four [IsAlgClosed K] (size : r ≤ 21) (hv : v ≠ 0) (hg : Good d v) (ho : Outside d v)
    (hp : ∀ i, point d v i ≠ 0) (cov : Covers d v) (pos : 1 ≤ Module.finrank K (Z d v)) :
    Module.finrank K (E d v) ≤ 4 := by
  by_contra! high
  have ne : Z d v ≠ ⊥ := by
    intro h
    have hz := Submodule.finrank_eq_zero.mpr h
    omega
  obtain ⟨B,hB,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  obtain ⟨L⟩ := OneWord.factor d v high hv hp cov ⟨B,hB⟩ (fun e => hne (congrArg Subtype.val e))
  have lim := bound L hv hg ho
  omega

end
end MatrixAlgebras.R017773.Exterior

