import MatrixAlgebras.R017773.ThreeGrowthSix

/-! A projected test on low labels cannot use a single image line.
Such an image line has at most two labels.  The projected slice first
vanishes by rank, then independence of pairs kills its coefficients. -/
namespace MatrixAlgebras.R017773.ThreeGrowth
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Frontier MatrixAlgebras.R017773.TwoConductors
noncomputable section
variable {d : SquareAlgorithm ℂ 21} {v : Col} {J : Finset Idx}

lemma low_line (R : Ready d v) (i : Idx) (hi : (U d i).rank ≤ 1) (z : Col) :
    U d i *ᵥ z ∈ ℂ ∙ point d v i := by
  have sub : ℂ ∙ point d v i ≤ (U d i).mulVecLin.range :=
    by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟩
      exact ⟨v,rfl⟩
  have h := Submodule.eq_of_le_of_finrank_le sub (by
    rw [finrank_span_singleton (R.nonzero i)]
    exact hi)
  rw [h]
  exact ⟨z,rfl⟩

lemma proj_eq (d : SquareAlgorithm ℂ 21) (u z : Col) (C : Sq) (b e : Fin 3) :
    ∑ i, (u ⬝ᵥ (U d i *ᵥ z)) * V d i b e * gamma d i C =
      z b * (u ᵥ* C) e := by
  calc
    _ = ∑ a, u a * (∑ i, (U d i *ᵥ z) a * V d i b e * gamma d i C) := by
      simp only [dotProduct,sum_mul,mul_sum,mul_assoc]
      exact sum_comm
    _ = _ := by
      simp_rw [projected_identity]
      simp only [vecMul_apply,Matrix.col_apply,dotProduct,mul_sum]
      exact sum_congr rfl fun _ _ => by ring

lemma proj_small (d : SquareAlgorithm ℂ 21) (u : Col) (C : Sq) (I : Finset Idx)
    (count : I.card ≤ 2) (off : ∀ j ∉ I, ∀ z, (u ⬝ᵥ (U d j *ᵥ z)) * gamma d j C = 0) :
    u ᵥ* C = 0 := by
  obtain ⟨z,nz,kill⟩ := ProductGrowth.avoid_two (fun i => u ᵥ* U d i) I count
  obtain ⟨b,nb⟩ := nonzero_coord nz
  funext e
  apply (mul_eq_zero.mp (show z b * (u ᵥ* C) e = 0 from ?_)).resolve_left nb
  rw [← proj_eq d]
  apply sum_eq_zero
  intro i _
  by_cases h : i ∈ I
  · rw [dotProduct_mulVec,dotProduct_comm,kill _ h,zero_mul,zero_mul]
  rw [mul_right_comm,off _ h _,zero_mul]

lemma eliminate_line (d : SquareAlgorithm ℂ 21) (u : Col) (C : Sq) (I : Finset Idx)
    (p : Col) (np : u ⬝ᵥ p ≠ 0) (count : I.card ≤ 2)
    (off : ∀ j ∉ I, ∀ z, (u ⬝ᵥ (U d j *ᵥ z)) * gamma d j C = 0)
    (on : ∀ j ∈ I, ∀ z, U d j *ᵥ z ∈ ℂ ∙ p) :
    ∀ i ∈ I, gamma d i C = 0 := by
  classical
  have zero := proj_small d u C I count off
  let f (i : Idx) := if i ∈ I then gamma d i C else 0
  have eq (j a b c e) :
      (u ⬝ᵥ p) * (f j * (U d j a c * V d j b e)) =
      p a * ((u ⬝ᵥ (U d j *ᵥ Pi.single c 1)) * V d j b e * gamma d j C) := by
    by_cases h : j ∈ I
    · obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp (on _ h (Pi.single c 1))
      have hrc : U d j a c = r * p a := by simpa using (congrFun hr a).symm
      rw [← hr,dotProduct_smul,smul_eq_mul,hrc,show f j = gamma d j C by simp [f,h]]
      ring
    rw [mul_right_comm _ (V d j b e),off _ h _,zero_mul,show f j = 0 by simp [f,h]]
    ring
  have rel : (∑ i, f i • vecMulVec (d.a i) (d.b i)) = 0 := by
    ext x y
    obtain ⟨⟨a,c⟩,rfl⟩ := finProdFinEquiv.surjective x
    obtain ⟨⟨b,e⟩,rfl⟩ := finProdFinEquiv.surjective y
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply,Matrix.zero_apply]
    change (∑ j, f j * (U d j a c * V d j b e)) = 0
    apply (mul_eq_zero.mp (show (u ⬝ᵥ p) * _ = 0 from ?_)).resolve_left np
    rw [mul_sum]
    simp_rw [eq]
    rw [← mul_sum,proj_eq,zero]
    simp
  have independent := pair_independent d (le_antisymm (tensorRank_le d) TwentyOne.complex)
  intro i hi
  simpa [f,hi] using Fintype.linearIndependent_iff.mp independent f rel i

def tests (d : SquareAlgorithm ℂ 21) (J : Finset Idx) := (code (sub J (W d))).ker

def read (d : SquareAlgorithm ℂ 21) (J : Finset Idx) (i : Idx) :
    ↥(tests d J) →ₗ[ℂ] ℂ := (External.gammaForm d i).comp (tests d J).subtype

lemma miss (C : ↥(tests d J)) {i : Idx} (hi : i ∈ J) :
    gamma d i C.val = 0 := congrFun
      (show code (sub J (W d)) C.val = 0 from C.property) ⟨i,hi⟩

lemma tests_dim (d : SquareAlgorithm ℂ 21) (J : Finset Idx) :
    amount (sub J (W d)) + Module.finrank ℂ (tests d J) = 9 := by
  have h := (code (sub J (W d))).finrank_range_add_finrank_ker
  rw [show Module.finrank ℂ Sq = 9 by simp [Sq,Mat,Module.finrank_matrix]] at h
  exact h

lemma tests_wide (R : Ready d v) (two : Obstructions.TwoOnLine d)
    (low : ∀ i ∈ Jᶜ, (U d i).rank ≤ 1) :
    Wide (point d v) (read d J) := by
  classical
  intro u C i hi
  by_contra! bad
  let I := supportWord (word (point d v) (read d J) u C)
  have act (j) (hj : j ∈ I) :
      u ⬝ᵥ point d v j ≠ 0 ∧ gamma d j C.val ≠ 0 :=
    (mul_ne_zero_iff.mp ((supportWord_iff _ _).mp hj))
  have on (j) (hj : j ∈ I) (z) : U d j *ᵥ z ∈ ℂ ∙ point d v i := by
    have ext : j ∈ Jᶜ := mem_compl.mpr (fun h => (act j hj).2 (miss C h))
    exact Submodule.mem_span_singleton_trans (low_line R j (low j ext) z)
      (bad j ((supportWord_iff _ _).mp hj))
  have off (j) (hj : j ∉ I) (z) : (u ⬝ᵥ (U d j *ᵥ z)) * gamma d j C.val = 0 := by
    by_cases h : gamma d j C.val = 0
    · rw [h,mul_zero]
    have hz : u ⬝ᵥ point d v j = 0 := by
      by_contra hn
      exact hj ((supportWord_iff _ _).mpr (mul_ne_zero hn h))
    have ext : j ∈ Jᶜ := mem_compl.mpr (fun hm => h (miss C hm))
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp (low_line R j (low j ext) z)
    rw [← ht,dotProduct_smul,hz,smul_zero,zero_mul]
  have hit : i ∈ I := (supportWord_iff _ _).mpr hi
  exact (act i hit).2 (eliminate_line d u C.val I _ (act i hit).1
    (two _ (R.nonzero i) I on) off on i hit)

lemma tests_full (R : Ready d v) (low : ∀ i ∈ Jᶜ, (U d i).rank ≤ 1)
    (many : 3 ≤ Module.finrank ℂ (tests d J)) :
    ∀ u, u ≠ 0 → ∃ C i, word (point d v) (read d J) u C i ≠ 0 := by
  intro u hu
  by_contra! h
  obtain ⟨I,hi,det⟩ := Sections.two le_rfl d u hu
  have inj (C : ↥(tests d J)) (hz : ∀ i ∈ I, read d J i C = 0) : C = 0 := by
    apply Subtype.ext
    refine det C.val ?_ hz
    intro i ho
    obtain ⟨z,nz⟩ := (External.mem_outside _).mp ho
    by_cases j : i ∈ J
    · exact miss C j
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp
      (low_line R i (low i (mem_compl.mpr j)) z)
    have nu : u ⬝ᵥ point d v i ≠ 0 := by
      intro van
      apply nz
      rw [External.b,← hc,dotProduct_smul,van,smul_zero]
    exact (mul_eq_zero.mp (h C i)).resolve_left nu
  obtain ⟨I',sub,n,_⟩ := exists_eval_basis_in I (read d J) inj
  have hle := card_le_card sub
  omega

def extract (v : Col) : Box Idx →ₗ[ℂ] Word :=
  LinearMap.pi fun i => (Placement.row v).comp
    (LinearMap.pi fun a : Fin 3 => LinearMap.proj (i,a))

def cost (d : SquareAlgorithm ℂ 21) (J : Finset Idx) : Submodule ℂ (Box Idx) :=
  (mixed (tr (U d)) (W d)).mulVecLin.range ⊓ (project J).ker

lemma tests_hit (d : SquareAlgorithm ℂ 21) (J : Finset Idx) (v u : Col)
    (C : ↥(tests d J)) :
    word (point d v) (read d J) u C ∈ (cost d J).map (extract v) := by
  let T : Fin 3 → Sq := fun a => u a • C.val
  let y := mixed (tr (U d)) (W d) *ᵥ grid T
  have expand (i : Idx) :
      (fun a => y (i,a)) = gamma d i C.val • (u ᵥ* U d i) := by
    have eq (a : Fin 3) : code (W d) (T a) i = gamma d i C.val * u a := by
      change External.gammaForm d i (u a • C.val) = _
      rw [map_smul,smul_eq_mul,mul_comm]
      rfl
    funext a
    rw [show y (i,a) = _ from mixed_eval _ _ T i a]
    simp_rw [eq]
    change ((U d i)ᵀ *ᵥ (gamma d i C.val • u)) a = _
    rw [mulVec_smul,mulVec_transpose]
  refine ⟨y,⟨⟨_,rfl⟩,?_⟩,?_⟩
  · change project J y = 0
    funext ⟨i,a⟩
    have e := congrFun (expand i.val) a
    rw [miss C i.property,zero_smul] at e
    exact e
  · funext i
    change v ⬝ᵥ (fun a => y (i,a)) = (u ⬝ᵥ (U d i *ᵥ v)) * gamma d i C.val
    rw [expand,dotProduct_smul,smul_eq_mul,dotProduct_comm v,← dotProduct_mulVec,mul_comm]

lemma pay_output (d : SquareAlgorithm ℂ 21) (H : Narrow.Restricted d)
    (J : Finset Idx) (sz : J.card = 6) (low : ∀ i ∈ Jᶜ, (U d i).rank ≤ 1) :
    paid J (tr (U d)) (W d) := by
  obtain ⟨v,R⟩ := H.2.2.1
  have q := tests_dim d J
  have le : amount (sub J (W d)) ≤ 6 := by
    have h := (code (sub J (W d))).range.finrank_le
    rw [Module.finrank_pi,Fintype.card_coe,sz] at h
    exact h
  have det (C : ↥(tests d J)) (hz : ∀ i, read d J i C = 0) : C = 0 := by
    apply Subtype.ext
    by_contra hn
    obtain ⟨i,hi,_⟩ := visible_label d hn R.generic.1
    exact hi (hz i)
  have g := growth (point d v) (read d J) _ (tests_hit d J v)
    R.nonzero det (by omega) (tests_wide R H.2.1 low) (tests_full R low (by omega))
  have bound : Module.finrank ℂ (tests d J) + 2 ≤ room J (tr (U d)) (W d) :=
    g.trans (Submodule.finrank_map_le _ _)
  unfold paid
  omega

end
end MatrixAlgebras.R017773.ThreeGrowth
