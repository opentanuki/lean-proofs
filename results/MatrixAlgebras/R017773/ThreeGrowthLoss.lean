import MatrixAlgebras.R017773.ThreeGrowthDims

/-! Comparing the losses on the two sides of a family of square blocks.
If the transpose kernels meet one code trivially, every singular
coordinate is visible to a single generic relation on that code. -/
namespace MatrixAlgebras.R017773.ThreeGrowth
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def unitWord (i : I) : I → ℂ := Pi.single i 1

omit [Fintype I] [DecidableEq I] in
lemma ker_at (M : Labels I) {x : Box I} (h : x ∈ (block M).ker) (i : I) :
    (fun a => x (i,a)) ∈ (M i).mulVecLin.ker :=
  funext fun a => congrFun (show block M x = 0 from h) (i,a)

omit [Fintype I] in
lemma kernel_entry (M : Labels I) {i : I} {x : Col} (h : x ∈ (M i).mulVecLin.ker) :
    (fun z : I × Fin 3 => unitWord i z.1 * x z.2) ∈ (block M).ker := by
  change block M _ = 0
  funext ⟨j,a⟩
  change (M j *ᵥ (unitWord i j • x)) a = 0
  rw [mulVec_smul]
  by_cases he : j = i
  · subst j
    rw [show M i *ᵥ x = 0 from h,smul_zero]
    rfl
  · simp [unitWord,he]

lemma tr_ker (M : Sq) :
    M.mulVecLin.ker = ⊥ ↔ Mᵀ.mulVecLin.ker = ⊥ := by
  have a := M.mulVecLin.finrank_range_add_finrank_ker
  have b := Mᵀ.mulVecLin.finrank_range_add_finrank_ker
  have r : Module.finrank ℂ Mᵀ.mulVecLin.range = Module.finrank ℂ M.mulVecLin.range :=
    rank_transpose _
  rw [← Submodule.finrank_eq_zero, ← Submodule.finrank_eq_zero]
  rw [r] at b
  rw [Nat.add_left_cancel (a.trans b.symm)]

lemma zero_loss_unit (M N : Labels I) (nz : drop (tr M) N = 0) (i : I)
    (h : unitWord i ∈ (code N).range) : (M i).mulVecLin.ker = ⊥ := by
  rw [tr_ker,Submodule.eq_bot_iff]
  intro x hx
  let y : Box I := fun z => unitWord i z.1 * x z.2
  have mem : y ∈ loss (tr M) N := by
    refine ⟨kernel_entry (tr M) hx,fun a => ?_⟩
    simpa [y,Pi.smul_def,mul_comm] using (code N).range.smul_mem (x a) h
  have eq : y = 0 := (Submodule.eq_bot_iff _).mp (Submodule.finrank_eq_zero.mp nz) y mem
  funext a
  simpa [y,unitWord] using congrFun eq (i,a)

lemma unit_sum (x : I → ℂ) : (∑ i, x i • unitWord i) = x := by
  funext j
  simp [unitWord,Finset.sum_apply,Pi.single_apply]

abbrev nullity (M : Labels I) := Module.finrank ℂ (block M).ker

omit [DecidableEq I] in
lemma tr_nullity (M : Labels I) : nullity (tr M) = nullity M := by
  have h := block_nullity (tr M)
  rw [rowdim_tr] at h
  exact Nat.add_right_cancel (h.trans (block_nullity M).symm)

omit [DecidableEq I] in
lemma drop_le (M N : Labels I) : drop M N ≤ nullity M :=
  Submodule.finrank_mono inf_le_left

lemma full_loss (M N : Labels I) (all : drop M N = nullity M) :
    drop (tr M) N = nullity M := by
  have sub : (block M).ker ≤ pile (code N).range := by
    intro x hx
    have eq := Submodule.eq_of_le_of_finrank_eq
      (show loss M N ≤ (block M).ker from inf_le_left) all
    exact (show x ∈ loss M N from eq.symm ▸ hx).2
  have unit (i : I) (h : (M i).mulVecLin.ker ≠ ⊥) : unitWord i ∈ (code N).range := by
    obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    obtain ⟨a,ha⟩ := nonzero_coord nx
    have ht : x a • unitWord i ∈ (code N).range := by
      have hk := sub (kernel_entry M hx) a
      simpa [Pi.smul_def,mul_comm] using hk
    simpa [inv_smul_smul₀ ha] using (code N).range.smul_mem (x a)⁻¹ ht
  have sub' : (block (tr M)).ker ≤ pile (code N).range := by
    intro x hx a
    rw [← unit_sum (fun i => x (i,a))]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases h : (M i).mulVecLin.ker = ⊥
    · have e : (fun j => x (i,j)) = 0 :=
        (Submodule.eq_bot_iff _).mp ((tr_ker _).mp h) _ (ker_at (tr M) hx i)
      rw [show x (i,a) = 0 from congrFun e a,zero_smul]
      exact Submodule.zero_mem _
    exact Submodule.smul_mem _ _ (unit i h)
  rw [drop,loss,inf_eq_left.mpr sub']
  exact tr_nullity M

abbrev Rel (N : Labels I) := (code N).range.dualAnnihilator

lemma generic_rel (N : Labels I) :
    ∃ t : ↥(Rel N), ∀ i, t.val (unitWord i) = 0 → unitWord i ∈ (code N).range := by
  classical
  let l (i : I) : ↥(Rel N) →ₗ[ℂ] ℂ :=
    { toFun := fun t => t.val (unitWord i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let J := {i // (l i).ker ≠ ⊤}
  obtain ⟨t,ht⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun i : J => (l i.val).ker) (fun i => i.property)
  refine ⟨t,fun i hi => (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp ?_⟩
  intro s hs
  have eq : (l i).ker = ⊤ := by_contra fun hn => ht ⟨i,hn⟩ hi
  exact (show (⟨s,hs⟩ : ↥(Rel N)) ∈ (l i).ker by rw [eq]; exact Submodule.mem_top)

def collect (t : (I → ℂ) →ₗ[ℂ] ℂ) : Box I →ₗ[ℂ] Col :=
  LinearMap.pi fun a => t.comp (LinearMap.pi fun i => LinearMap.proj (i,a))

omit [Fintype I] [DecidableEq I] in
lemma scale (M : Labels I) {x : Box I} (h : x ∈ (block M).ker) (r : I → ℂ) :
    (fun z : I × Fin 3 => r z.1 * x z) ∈ (block M).ker := by
  change block M _ = 0
  funext ⟨i,a⟩
  change (M i *ᵥ (r i • fun j => x (i,j))) a = 0
  rw [mulVec_smul,show M i *ᵥ (fun j => x (i,j)) = 0 from ker_at M h i,smul_zero]
  rfl

lemma compare (M N : Labels I) (nz : drop (tr M) N = 0) :
    ∃ L : Submodule ℂ Col,
      Module.finrank ℂ L + drop M N ≤ nullity M ∧
      ∀ x ∈ (block M).ker, ∀ t : (I → ℂ) →ₗ[ℂ] ℂ, collect t x ∈ L := by
  obtain ⟨w,hw⟩ := generic_rel N
  refine ⟨(block M).ker.map (collect w.val),?_,?_⟩
  · have le : loss M N ≤ (block M).ker ⊓ (collect w.val).ker := by
      intro x hx
      exact ⟨hx.1,funext fun a => (Submodule.mem_dualAnnihilator _).mp w.property _ (hx.2 a)⟩
    exact (Nat.add_le_add_left (Submodule.finrank_mono le) _).trans (map_dim _ _).le
  intro x hx t
  let r (i : I) := t (unitWord i) / w.val (unitWord i)
  refine ⟨_,scale M hx r,?_⟩
  funext a
  change w.val (fun i => r i * x (i,a)) = t (fun i => x (i,a))
  rw [← unit_sum (fun i => r i * x (i,a)),← unit_sum (fun i => x (i,a)),map_sum,map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  by_cases h : w.val (unitWord i) = 0
  · have e := (Submodule.eq_bot_iff _).mp (zero_loss_unit M N nz i (hw i h)) _ (ker_at M hx i)
    rw [show x (i,a) = 0 from congrFun e a,mul_zero,zero_mul,zero_mul]
  unfold r
  rw [mul_right_comm,div_mul_cancel₀ _ h,mul_comm]

abbrev RL (N : Labels I) := Fin (Module.finrank ℂ (Rel N))

def relBasis (N : Labels I) (i : RL N) : (I → ℂ) →ₗ[ℂ] ℂ :=
  (Module.finBasis ℂ ↥(Rel N) i).val

omit [DecidableEq I] in
lemma rel_complete (N : Labels I) (x : I → ℂ) (zero : ∀ i, relBasis N i x = 0) :
    x ∈ (code N).range := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro t ht
  let q := (⟨t,ht⟩ : ↥(Rel N))
  let B := Module.finBasis ℂ ↥(Rel N)
  let l : ↥(Rel N) →ₗ[ℂ] ℂ :=
    { toFun := fun a => a.val x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  change l q = 0
  rw [← B.sum_repr q,map_sum]
  apply sum_eq_zero
  intro i _
  rw [map_smul,show l (B i) = 0 from zero i,smul_zero]

omit [DecidableEq I] in
lemma rel_count (K : Labels I) : Fintype.card (RL K) = Fintype.card I - amount K := by
  have q := Subspace.finrank_add_finrank_dualAnnihilator_eq (code K).range
  rw [Module.finrank_pi] at q
  simp only [RL,Fintype.card_fin]
  rw [← q,Nat.add_sub_cancel_left]

omit [DecidableEq I] in
lemma compare_space (M K : Labels I) (L : Submodule ℂ Col)
    (mem : ∀ x ∈ (block M).ker, ∀ t : (I → ℂ) →ₗ[ℂ] ℂ, collect t x ∈ L) :
    nullity M ≤ (Fintype.card I - amount K) * Module.finrank ℂ L + drop M K := by
  let f : ↥(block M).ker →ₗ[ℂ] (RL K → ↥L) := LinearMap.pi fun i =>
    ((collect (relBasis K i)).comp (block M).ker.subtype).codRestrict L
      (fun x => mem x.val x.property (relBasis K i))
  have k : Module.finrank ℂ f.ker ≤ drop M K := by
    let F := (block M).ker.subtype.comp f.ker.subtype
    have inj : Function.Injective F := (block M).ker.subtype_injective.comp f.ker.subtype_injective
    have sub : F.range ≤ loss M K := by
      rintro _ ⟨x,rfl⟩
      refine ⟨x.val.property,fun a => rel_complete K _ ?_⟩
      intro i
      have e : f x.val = 0 := x.property
      exact congrFun (congrArg Subtype.val (congrFun e i)) a
    rw [← LinearMap.finrank_range_of_inj inj]
    exact Submodule.finrank_mono sub
  have q := f.range.finrank_le
  rw [Module.finrank_pi_fintype,sum_const,card_univ,rel_count,smul_eq_mul] at q
  exact f.finrank_range_add_finrank_ker.ge.trans (Nat.add_le_add q k)

/-- If the opposite kernel has no relation on N, the missing dimensions on
a second family K cost at most its relation count times those missing on N. -/
theorem compare_loss (M N K : Labels I) (nz : drop (tr M) N = 0) :
    nullity M ≤ (Fintype.card I - amount K) * (nullity M - drop M N) + drop M K := by
  obtain ⟨L,le,mem⟩ := compare M N nz
  exact (compare_space M K L mem).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_sub_of_add_le le)) _)

end
end MatrixAlgebras.R017773.ThreeGrowth
