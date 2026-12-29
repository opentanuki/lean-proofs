import MatrixAlgebras.R017773.LineWedge

/-! The restricted row code in a four-label shortening has zero growth. -/
namespace MatrixAlgebras.R017773.Line.Setup
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.External
noncomputable section
set_option synthInstance.maxSize 512
variable {K : Type*} [Field K] {r : ℕ} {d : SquareAlgorithm K r}
variable {s : Vec 3 K} (P : Setup d s)
variable {A : Finset ↥P.J}

lemma project_surj (e : ↥P.T ≃ₗ[K] (↥A → K)) (he : ∀ z i, e z i = P.read i.val z)
    (S : Finset ↥P.J) (h : S ⊆ A) : Function.Surjective (P.projectSet S) := by
  classical
  intro f
  let t : ↥A → K := fun i => if hi : i.val ∈ S then f ⟨_,hi⟩ else 0
  refine ⟨P.combine P.u (e.symm t),?_⟩
  funext i
  let j : A := ⟨i.val,h i.property⟩
  change P.read j.val (e.symm t) = f i
  rw [← he,e.apply_symm_apply]
  simp [t,j,i.property]

lemma pivot_relation (ht : Module.finrank K P.Z ≤ Module.finrank K P.T + 1)
    (ha : A.card = Module.finrank K P.T)
    (e : ↥P.T ≃ₗ[K] (↥A → K)) (he : ∀ z i, e z i = P.read i.val z)
    (j : A) (z : ↥P.T) (hz : ∀ i : A, i ≠ j → e z i = 0) :
    ∃ l, l ≠ 0 ∧ P.combine l z = 0 := by
  classical
  let S := A.erase j.val
  have hS : S.card + 1 = Module.finrank K P.T := (card_erase_add_one j.property).trans ha
  have htop := LinearMap.range_eq_top.mpr (P.project_surj e he S (erase_subset _ _))
  have sub : (P.evaluateRel z).range ≤ (P.projectSet S).ker := by
    apply P.relation_support
    intro i hi
    let k : A := ⟨i,(mem_erase.mp hi).2⟩
    exact (he z k).symm.trans (hz k fun h => (mem_erase.mp hi).1 (congrArg Subtype.val h))
  have h := Submodule.finrank_mono sub
  have he₁ := LinearMap.finrank_range_add_finrank_ker
    (K := K) (V := ↥P.Z) (V₂ := ↥S → K) (P.projectSet S)
  rw [htop,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at he₁
  have he₂ := LinearMap.finrank_range_add_finrank_ker
    (K := K) (V := Vec 3 K) (V₂ := ↥P.Z) (P.evaluateRel z)
  rw [show Module.finrank K (Vec 3 K) = 3 by simp [Vec]] at he₂
  have hn : (P.evaluateRel z).ker ≠ ⊥ := by
    intro h'
    rw [h',finrank_bot] at he₂
    omega
  obtain ⟨l,hl,hl'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  exact ⟨l,hl',hl⟩

lemma stable_word (gen : P.Strong) (z : ↥P.T) (l : Vec 3 K) (hl : l ≠ 0)
    (hc : P.combine l z = 0) (a : Fin 3) : (P.full (z.val a)).val ∈ P.Y := by
  obtain ⟨L,hL⟩ := (P.full (z.val a)).property
  obtain ⟨x,hx⟩ := gen l hl L.val (by
    intro i hi h
    let j : P.J := ⟨i,hi⟩
    have he := P.combine_eq l z j a
    rw [hc] at he
    have hz : (z.val a).val.2 j = 0 := (mul_eq_zero.mp (show
        (z.val a).val.2 j * (l ⬝ᵥ point d P.v j.val) = 0 from
        he.symm.trans (zero_mul _))).resolve_right h
    change P.restrict L j = 0
    rw [hL,P.full_apply,hz,zero_mul])
  refine ⟨x,?_⟩
  funext i
  rw [P.row_apply,← hx,← hL]
  rfl


def Stable : Prop := ∀ z : ↥P.T, ∀ a : Fin 3, (P.full (z.val a)).val ∈ P.Y

lemma stable (gen : P.Strong) (ht : Module.finrank K P.Z ≤ Module.finrank K P.T + 1) :
    P.Stable := by
  classical
  let _ : AddCommGroup ↥P.T := Submodule.addCommGroup (R := K) (M := P.Cubes) P.T
  let _ : Module.Finite K ↥P.T := FiniteDimensional.finiteDimensional_submodule
    (K := K) (V := P.Cubes) P.T
  obtain ⟨A,_,ha,e,he⟩ := exists_eval_basis_in (F := K) (M := ↥P.T) (ι := ↥P.J) univ P.read P.read_detect
  intro z a
  have hd : z = ∑ j : A, e.symm (Pi.single j (e z j)) := by
    apply e.injective
    rw [map_sum]
    simp only [LinearEquiv.apply_symm_apply]
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  rw [hd]
  simp only [Submodule.coe_sum,Finset.sum_apply,map_sum]
  apply Submodule.sum_mem
  intro j _
  obtain ⟨l,hl,hc⟩ := P.pivot_relation ht ha e he j (e.symm (Pi.single j (e z j))) (by
    intro i hi
    rw [e.apply_symm_apply,Pi.single_eq_of_ne hi])
  exact P.stable_word gen _ _ hl hc a

def embed : ↥P.T →ₗ[K] P.X :=
  P.B.subtype.comp (P.full.comp (P.combine P.u))

lemma embed_mem (h : P.Stable) : P.embed.range ≤ P.Y := by
  rintro _ ⟨z,rfl⟩
  change (P.full (∑ a, P.u a • z.val a)).val ∈ P.Y
  rw [map_sum,Submodule.coe_sum]
  apply Submodule.sum_mem
  intro a _
  rw [map_smul,Submodule.coe_smul]
  exact Submodule.smul_mem _ _ (h z a)

lemma embed_inj : Function.Injective P.embed := by
  intro z w he
  have hu : P.combine P.u z = P.combine P.u w := P.full_inj (Subtype.ext he)
  let _ : AddCommGroup ↥P.T := Submodule.addCommGroup (R := K) (M := P.Cubes) P.T
  apply sub_eq_zero.mp
  apply P.read_detect
  intro i _
  change (P.combine P.u (z - w)).val.2 i = 0
  have eq := map_sub (P.combine P.u) z w
  rw [eq,hu,sub_self]
  rfl

def scaled : P.X →ₗ[K] P.X where
  toFun w i := w i * (P.u ⬝ᵥ point d P.v i.val)
  map_add' x y := by funext i; simp [add_mul]
  map_smul' t x := by funext i; simp [mul_assoc]

lemma scaled_growth (h : P.Stable) (he : P.embed.range = P.Y) :
    P.G ≤ P.Y.map P.scaled := by
  rintro _ ⟨f,rfl⟩
  have lift (a : Fin 3) : ∃ z, P.embed z = (f a).val := by
    change (f a).val ∈ P.embed.range
    rw [he]
    exact (f a).property
  choose z hz using lift
  refine ⟨∑ a, (P.full ((z a).val a)).val,
    Submodule.sum_mem _ (fun a _ => h _ _),?_⟩
  funext i
  change (∑ a, (P.full ((z a).val a)).val) i * (P.u ⬝ᵥ point d P.v i.val) =
    ∑ a, point d P.v i.val a * (f a).val i
  rw [Finset.sum_apply,sum_mul]
  apply sum_congr rfl
  intro a _
  rw [← hz a]
  change _ = _ * (P.full (P.combine P.u (z a))).val i
  rw [P.full_apply,P.full_apply,← P.combine_eq]
  ring

theorem stationary (gen : P.Strong) (size : r ≤ 21) (h : P.J.card ≤ 17) :
    Module.finrank K P.G = 2 := by
  obtain ⟨_,hk,hy,_⟩ := P.seventeen size h
  have hg := P.g_rows
  by_contra hh
  obtain ⟨ht,ht'⟩ := P.saturated_wedge size h (by omega)
  have hs := P.stable gen ht'
  have he : P.embed.range = P.Y := by
    apply Submodule.eq_of_le_of_finrank_le (P.embed_mem hs)
    rw [LinearMap.finrank_range_of_inj P.embed_inj]
    omega
  have hb := (Submodule.finrank_mono (P.scaled_growth hs he)).trans
    (Submodule.finrank_map_le P.scaled P.Y)
  omega

end
end MatrixAlgebras.R017773.Line.Setup

