import MatrixAlgebras.R017773.TwoConductors
import MatrixAlgebras.R017773.Requirements
import Mathlib.Algebra.Module.Submodule.Union

/-!
Stationarity of the first conductor. A generic vector can be chosen by
excluding finitely many proper subspaces, with no function fields. On a
conductor support the span of the projected points then contains every
column of every active first matrix. -/

namespace MatrixAlgebras.R017773.FirstSupport
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small MatrixAlgebras.R017773.TwoConductors
noncomputable section
variable {K : Type*} [Field K] {r : ℕ}
variable (d : SquareAlgorithm K r) (v : Vec 3 K)

def On (I : Support r) (C : Mat K) : Prop :=
  ∀ i ∉ I, gamma d i C = 0

def support (C : Triple K) : Support r := by
  classical
  exact univ.filter fun i => ∃ a, gamma d i (C a) ≠ 0

@[simp] theorem mem_support (C : Triple K) (i : Fin r) :
    i ∈ support d C ↔ ∃ a, gamma d i (C a) ≠ 0 := by
  classical
  simp [support]

lemma on_support (C : Triple K) (a : Fin 3) : On d (support d C) (C a) :=
  fun _i hi => not_ne_iff.mp fun hn => hi ((mem_support d _ _).mpr ⟨a,hn⟩)

/-- The space spanned by all columns of all tests supported on I,
expressed by its annihilating rows. -/
def columnSpace (I : Support r) : Submodule K (Vec 3 K) where
  carrier := {x | ∀ u : Vec 3 K, (∀ C, On d I C → u ᵥ* C = 0) → u ⬝ᵥ x = 0}
  add_mem' hx hy u hu := by rw [dotProduct_add,hx u hu,hy u hu,add_zero]
  zero_mem' u _ := dotProduct_zero u
  smul_mem' c _ hx u hu := by rw [dotProduct_smul,hx u hu,smul_zero]

def Generic (d : SquareAlgorithm K r) (v : Vec 3 K) : Prop :=
  v ≠ 0 ∧ (∀ i, point d v i = 0 → U d i = 0) ∧
    ∀ I : Support r, ∀ i, point d v i ∈ columnSpace d I →
      ∀ z, U d i *ᵥ z ∈ columnSpace d I

private theorem avoid [Infinite K] {ι : Type*} [Finite ι] (p : ι → Submodule K (Vec 3 K)) :
    ∃ v, ∀ i, v ∈ p i → p i = ⊤ := by
  classical
  let J := {i // p i ≠ ⊤}
  obtain ⟨v,hv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun i : J => p i.val) (fun i => i.property)
  exact ⟨v,fun i hi => by_contra fun hn => hv ⟨i,hn⟩ hi⟩

theorem exists_generic [Infinite K] (d : SquareAlgorithm K r) : ∃ v, Generic d v := by
  let p : Option (Fin r ⊕ Support r × Fin r) → Submodule K (Vec 3 K)
    | none => ⊥
    | some (.inl i) => (U d i).mulVecLin.ker
    | some (.inr (I,i)) => (columnSpace d I).comap (U d i).mulVecLin
  obtain ⟨w,hw⟩ := avoid p
  refine ⟨w,?_,?_,?_⟩
  · intro e
    have zero : (⊥ : Submodule K (Vec 3 K)) = ⊤ := hw none (by rw [e]; exact Submodule.zero_mem _)
    exact bot_ne_top zero
  · intro i hi
    have he : (U d i).mulVecLin.ker = ⊤ := hw (some (.inl i)) hi
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [zero_mulVec]
    exact (show Pi.single j 1 ∈ (U d i).mulVecLin.ker by rw [he]; exact Submodule.mem_top)
  · intro I i hi z
    have he : (columnSpace d I).comap (U d i).mulVecLin = ⊤ := hw (some (.inr (I,i))) hi
    exact (show z ∈ (columnSpace d I).comap (U d i).mulVecLin by rw [he]; exact Submodule.mem_top)

section
variable {d v} {C : Triple K}

lemma reciprocity (hv : v ≠ 0) (hC : C ∈ D d v) (a b e : Fin 3) :
    C a b e = C b a e := by
  obtain ⟨c,hc⟩ := nonzero_coord hv
  apply mul_left_cancel₀ hc
  rw [← projected_identity d,← projected_identity d]
  apply sum_congr rfl
  intro i _
  have hh : (U d i *ᵥ v) b * gamma d i (C a) =
      (U d i *ᵥ v) a * gamma d i (C b) :=
    TwoConductors.parallel ((first_zero d v C).mp hC i) b a
  rw [mul_right_comm,hh,mul_right_comm]

lemma coordinate (hv : v ≠ 0) (hC : C ∈ D d v) :
    ∀ i ∈ support d C, point d v i ∈ columnSpace d (support d C) := by
  intro i hi u hu
  obtain ⟨b,hb⟩ := (mem_support d C i).mp hi
  have eq : (∑ a, u a • C a) = 0 := by
    ext j e
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply]
    simp_rw [fun a => reciprocity hv hC a j e]
    exact congrFun (hu (C j) (on_support d C j)) e
  have hg := congrArg (External.gammaForm d i) eq
  rw [map_sum,map_zero] at hg
  simp only [map_smul,smul_eq_mul] at hg
  apply (mul_eq_zero.mp (show (u ⬝ᵥ point d v i) * gamma d i (C b) = 0 from ?_)).resolve_right hb
  simp only [dotProduct,sum_mul]
  calc
    _ = (point d v i b) * ∑ a, u a * External.gammaForm d i (C a) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro a _
      have hh : point d v i a * gamma d i (C b) =
          point d v i b * External.gammaForm d i (C a) :=
        TwoConductors.parallel ((first_zero d v C).mp hC i) a b
      rw [mul_assoc,hh,← mul_assoc,mul_comm (u a),mul_assoc]
    _ = 0 := by rw [hg,mul_zero]

lemma annihilates {I : Support r} (hv : v ≠ 0) (u : Vec 3 K)
    (hz : ∀ i ∈ I, u ⬝ᵥ point d v i = 0) (T : Mat K) (hT : On d I T) :
    u ᵥ* T = 0 := by
  obtain ⟨c,hc⟩ := nonzero_coord hv
  funext e
  apply mul_left_cancel₀ hc
  change v c * ∑ a, u a * T a e = v c * 0
  rw [mul_zero]
  calc
    _ = ∑ a, u a * (∑ i, (U d i *ᵥ v) a * V d i c e * gamma d i T) := by
      simp_rw [projected_identity]
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ = ∑ i, (u ⬝ᵥ point d v i) * V d i c e * gamma d i T := by
      simp only [dotProduct,point,mul_sum,sum_mul,mul_assoc]
      exact sum_comm
    _ = 0 := sum_eq_zero fun i _ => by
      by_cases hi : i ∈ I
      · rw [hz i hi,zero_mul,zero_mul]
      · rw [hT i hi,mul_zero]

/-- All first-factor columns at active labels belong to the projected span. -/
theorem stationary (hv : Generic d v) (hC : C ∈ D d v)
    (u : Vec 3 K) (hz : ∀ i ∈ support d C, u ⬝ᵥ point d v i = 0) :
    ∀ i ∈ support d C, ∀ z, u ⬝ᵥ (U d i *ᵥ z) = 0 :=
  fun i hi z => hv.2.2 _ i (coordinate hv.1 hC i hi) z u (annihilates hv.1 u hz)

theorem plane_size (size : r ≤ 21) (hv : Generic d v) (hC : C ∈ D d v)
    {u : Vec 3 K} (hu : u ≠ 0) (hz : ∀ i ∈ support d C, u ⬝ᵥ point d v i = 0) :
    (support d C).card ≤ 8 := by
  apply le_trans _ (Sections.eight size d u hu)
  exact card_le_card fun i hi => Frame.mem_labels.mpr (stationary hv hC u hz i hi)

end

section Directions
variable {d v} {C : Triple K}

private lemma ortho {x y u : Vec 3 K} (hx : x ∈ K ∙ y)
    (hu : u ⬝ᵥ y = 0) : u ⬝ᵥ x = 0 := by
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hx
  rw [dotProduct_smul,hu,smul_zero]

/-- Even when the test is not supplied by a conductor, projecting its
support to a point suffices to force full stationarity on a line. -/
theorem single_test (hv : Generic d v) {T : Mat K} (ht : T ≠ 0) {x : Vec 3 K}
    (ray : ∀ i, gamma d i T ≠ 0 → point d v i ∈ K ∙ x) :
    ∀ i, gamma d i T ≠ 0 → ∀ z, U d i *ᵥ z ∈ K ∙ x := by
  classical
  let F := univ.filter (fun i => gamma d i T ≠ 0)
  have hf (i) : i ∈ F ↔ gamma d i T ≠ 0 := by simp [F]
  have on : On d F T := fun i hi => not_ne_iff.mp fun hn => hi ((hf i).mpr hn)
  obtain ⟨i,hi,hne⟩ := visible_label d ht hv.1
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (ray i hi)
  have hnon : x ≠ 0 := fun hx => hne (hc.symm.trans (by rw [hx,smul_zero]))
  have col : x ∈ columnSpace d F := by
    intro u hu
    by_contra h
    have van (l : Vec 3 K) : l ⬝ᵥ x = 0 → l ᵥ* T = 0 :=
      fun hl => annihilates hv.1 l (fun k hk => ortho (ray k ((hf k).mp hk)) hl) T on
    apply ht
    ext a e
    have h₁ := van (Pi.single a (u ⬝ᵥ x) - x a • u) (by
      rw [sub_dotProduct,single_dotProduct,smul_dotProduct,smul_eq_mul,mul_comm,sub_self])
    rw [sub_vecMul,smul_vecMul,hu T on,smul_zero,sub_zero] at h₁
    apply mul_left_cancel₀ h
    simpa [vecMul,single_dotProduct] using congrFun h₁ e
  intro j hj z
  apply Extras.vector_in_line hnon
  intro u hu
  have mem : point d v j ∈ columnSpace d F :=
    by
      obtain ⟨c',hc'⟩ := Submodule.mem_span_singleton.mp (ray j hj)
      rw [← hc']
      exact (columnSpace d F).smul_mem _ col
  exact hv.2.2 F j mem z u (annihilates hv.1 u (fun k hk => ortho (ray k ((hf k).mp hk)) hu))


theorem atom_of_point (cap : Alignment.LineCap d) (hv : Generic d v)
    {T : Mat K} (ht : T ≠ 0) {x : Vec 3 K} (ray : ∀ i, gamma d i T ≠ 0 → point d v i ∈ K ∙ x) :
    (parts d 2).Nonempty := by
  classical
  let F := univ.filter (fun i => gamma d i T ≠ 0)
  have hf (i) : i ∈ F ↔ gamma d i T ≠ 0 := by simp [F]
  obtain ⟨i,hi,hne⟩ := visible_label d ht hv.1
  have hnon : x ≠ 0 := by
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (ray i hi)
    exact fun hx => hne (hc.symm.trans (by rw [hx,smul_zero]))
  have hs : IsSupport (cycle d) T F := by
    intro j
    simpa [beta,gamma] using hf j
  have hl := slice_weight (cycle d) _ _ hs ht
  have hu := cap x hnon F (fun j hj => single_test hv ht ray j ((hf j).mp hj))
  exact ⟨F,(mem_parts d 2 F).mpr ⟨le_antisymm hu hl,T,hs⟩⟩

private lemma projection (hC : C ∈ D d v) (u : Vec 3 K) (i : Fin r) (a : Fin 3) :
    point d v i a * gamma d i (∑ b, u b • C b) =
    (u ⬝ᵥ point d v i) * gamma d i (C a) := by
  change point d v i a * External.gammaForm d i (∑ b, u b • C b) = _
  simp only [map_sum,map_smul,smul_eq_mul,dotProduct,mul_sum,sum_mul]
  apply sum_congr rfl
  intro b _
  have he : point d v i a * External.gammaForm d i (C b) =
      point d v i b * gamma d i (C a) :=
    TwoConductors.parallel ((first_zero d v C).mp hC i) a b
  rw [← mul_assoc,mul_comm (point d v i a),mul_assoc,he,mul_assoc]


def TwoDirections (d : SquareAlgorithm K r) (v : Vec 3 K) (C : Triple K) : Prop :=
  ∃ x y : Vec 3 K, ∀ i ∈ support d C, point d v i ∈ K ∙ x ∨ point d v i ∈ K ∙ y

/-- Project against a functional killing just one of the two directions.
The remaining nonzero test yields an atom. No minimality is needed,
and zero labels are allowed. -/
theorem atom (cap : Alignment.LineCap d) (hv : Generic d v) (hC : C ∈ D d v)
    (hne : C ≠ 0) (rays : TwoDirections d v C) : (parts d 2).Nonempty := by
  classical
  obtain ⟨x,y,hr⟩ := rays
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hne
  change C a ≠ 0 at ha
  have one (z : Vec 3 K) (hz : ∀ i ∈ support d C, point d v i ∈ K ∙ z) :
      (parts d 2).Nonempty :=
    atom_of_point cap hv ha fun j hj => hz j ((mem_support d C j).mpr ⟨a,hj⟩)
  by_cases hx : x = 0
  · apply one y
    intro i hi
    rcases hr i hi with h | h
    · have hp : point d v i = 0 := by simpa [hx] using h
      rw [hp]
      exact Submodule.zero_mem _
    · exact h
  by_cases h : ∀ i ∈ support d C, point d v i ∈ K ∙ x
  · exact one x h
  push Not at h
  obtain ⟨i,hi,hix⟩ := h
  have sep : ∃ u, u ⬝ᵥ x = 0 ∧ u ⬝ᵥ point d v i ≠ 0 := by
    by_contra! hn
    exact hix (Extras.vector_in_line hx hn)
  obtain ⟨u,hu,hui⟩ := sep
  obtain ⟨b,hb⟩ := (mem_support d C i).mp hi
  have ht : (∑ b, u b • C b) ≠ 0 := by
    intro hz
    apply mul_ne_zero hui hb
    rw [← projection hC,hz]
    simp [gamma]
  apply atom_of_point cap hv ht (x := y)
  intro j hj
  by_contra hn
  have hp : point d v j ≠ 0 := fun he => hn (he.symm ▸ Submodule.zero_mem _)
  obtain ⟨c,hc⟩ := nonzero_coord hp
  have nz : (u ⬝ᵥ point d v j) * gamma d j (C c) ≠ 0 := by
    rw [← projection hC]; exact mul_ne_zero hc hj
  obtain ⟨hu',hγ⟩ := mul_ne_zero_iff.mp nz
  exact hu' (ortho ((hr j ((mem_support d C j).mpr ⟨c,hγ⟩)).resolve_right hn) hu)

end Directions
end
end MatrixAlgebras.R017773.FirstSupport

