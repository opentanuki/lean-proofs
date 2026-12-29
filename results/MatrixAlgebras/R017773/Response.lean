import MatrixAlgebras.R017773.Sampling

/-! A dimension argument on the two sampled directions. Four independent
projected products force four independent W among high-rank restrictions.
The proof uses a single injective linear map out of two matrix spaces. -/
namespace MatrixAlgebras.R017773.Response
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small MatrixAlgebras.R017773.Few
open MatrixAlgebras.R017773.Sampling
noncomputable section
variable {K : Type*} [Field K] {d : SquareAlgorithm K 21} {B : Mat K} {X : Support 21}
variable {E : AtomData d B X}

def test (C : Mat K) : Mat K →ₗ[K] K where
  toFun W := ∑ g, ∑ f, W g f * C f g
  map_add' M N := by simp [add_mul,sum_add_distrib]
  map_smul' c M := by
    simp only [Matrix.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def form (d : SquareAlgorithm K 21) (t : Fin 21 → K) :
    Fin 21 ⊕ Fin 21 → Mat K × Mat K →ₗ[K] K
  | Sum.inl i => (External.gammaForm d i).comp (LinearMap.fst _ _ _) +
    (t i) • ((External.gammaForm d i).comp (LinearMap.snd _ _ _))
  | Sum.inr i => (External.gammaForm d i).comp (LinearMap.snd _ _ _)

/-- If fourteen mixed coordinates suffice with the second set of
evaluations, four of the latter must be independent. -/
theorem four_of_detect {I H : Support 21} (size : I.card ≤ 14) (t : Fin 21 → K)
    (detect : ∀ M : Mat K × Mat K, (∀ i ∈ I, gamma d i M.1 + t i * gamma d i M.2 = 0) →
      (∀ i ∈ H, gamma d i M.2 = 0) → M = 0) :
    ∃ Z ⊆ H, Z.card = 4 ∧ LinearIndependent K (fun i : Z => W d i.val) := by
  have inj (M : Mat K × Mat K) (h : ∀ i ∈ I.disjSum H, form d t i M = 0) : M = 0 :=
    detect M (fun i hi => h (.inl i) (inl_mem_disjSum.mpr hi))
      (fun i hi => h (.inr i) (inr_mem_disjSum.mpr hi))
  obtain ⟨S,hs,hc,e,he⟩ := exists_eval_basis_in _ _ inj
  have hS : S.card = 18 := by simpa [Mat,Module.finrank_prod,Module.finrank_matrix] using hc
  have hl : S.toLeft ⊆ I := fun _ hi => inl_mem_disjSum.mp (hs (mem_toLeft.mp hi))
  have hr : S.toRight ⊆ H := fun _ hi => inr_mem_disjSum.mp (hs (mem_toRight.mp hi))
  have h₀ := (card_le_card hl).trans size
  have h₁ : S.toLeft.card + S.toRight.card = S.card := card_toLeft_add_card_toRight
  obtain ⟨Z,hz,h4⟩ := exists_subset_card_eq (show 4 ≤ S.toRight.card by omega)
  refine ⟨Z,hz.trans hr,h4,Fintype.linearIndependent_iff.mpr ?_⟩
  intro c hc' i
  let j : S := ⟨Sum.inr i.val,mem_toRight.mp (hz i.property)⟩
  let M := e.symm (Pi.single j 1)
  have hv (k : Z) : test M.2 (W d k.val) = if k = i then 1 else 0 := by
    let l : S := ⟨Sum.inr k.val,mem_toRight.mp (hz k.property)⟩
    change form d t l.val M = _
    rw [← he]
    have hiff : l = j ↔ k = i := by
      constructor
      · intro hh
        exact Subtype.ext (Sum.inr.inj (congrArg Subtype.val hh))
      · intro hh; subst k; rfl
    simp [M,Pi.single_apply,hiff]
  have hzero := congrArg (test M.2) hc'
  rw [map_sum,map_zero] at hzero
  simpa [map_smul,hv] using hzero

variable (Q : Pair E)

def product (i : Fin 21) : Mat K := vecMulVec (U d i *ᵥ Q.z 0) (E.y ᵥ* V d i)

def high (Q : Pair E) : Support 21 := Xᶜ.filter fun i => 2 ≤ (Q.restrict i).rank

/-- Projection rank at least four at the first sampled direction. -/
def RankFour (Q : Pair E) : Prop :=
  ∃ J ⊆ Xᶜ, J.card = 4 ∧ LinearIndependent K (fun i : J => product Q i.val)

/-- Two independent directions, the first chosen outside the kernels of
all remaining first factors. -/
structure Regular (Q : Pair E) : Prop where
  cross : Q.left.u ⬝ᵥ Q.z 1 = 0
  generic : ∀ i ∉ X, U d i *ᵥ Q.z 0 ≠ 0
  rank : RankFour Q

lemma scalar (h : Regular Q) (i : Fin 21) (hi : i ∉ X) (hl : i ∉ high Q) :
    ∃ a : K, U d i *ᵥ Q.z 1 = a • (U d i *ᵥ Q.z 0) := by
  have hr : (Q.restrict i).rank < 2 :=
    lt_of_not_ge fun hr => hl (mem_filter.mpr ⟨mem_compl.mpr hi,hr⟩)
  apply Alignment.in_line _ (h.generic i hi)
  intro a b
  exact sub_eq_zero.mp (Axes.low_minor _ hr a b)

def mixed (t : Fin 21 → K) (M : Mat K × Mat K) (i : Fin 21) : K :=
  gamma d i M.1 + t i * gamma d i M.2

/-- Combined encoding of two matrices when the second one vanishes
on the high-rank restrictions. -/
theorem recover (t : Fin 21 → K)
    (ht : ∀ i ∉ X, i ∉ high Q → U d i *ᵥ Q.z 1 = t i • (U d i *ᵥ Q.z 0))
    (M : Mat K × Mat K) (hh : ∀ i ∈ high Q, gamma d i M.2 = 0)
    (a c e : Fin 3) :
    (∑ i ∈ Xᶜ, (U d i *ᵥ Q.z 0) a * V d i c e * mixed (d := d) t M i) =
      Q.z 0 c * M.1 a e + Q.z 1 c * M.2 a e := by
  rw [← projected_identity d,← projected_identity d,← sum_add_distrib]
  rw [← sum_subset (subset_univ Xᶜ) (fun i _ hi => ?_)]
  · apply sum_congr rfl
    intro i hi
    unfold mixed
    by_cases h : i ∈ high Q
    · rw [hh i h]; ring
    · rw [ht i (mem_compl.mp hi) h,Pi.smul_apply,smul_eq_mul]; ring
  · have hx := not_not.mp (mt mem_compl.mpr hi)
    rw [E.first ⟨i,hx⟩,Frame.outer_mulVec,Frame.outer_mulVec,Q.left.inPlane,Q.right.inPlane]
    simp

theorem relation (t : Fin 21 → K)
    (ht : ∀ i ∉ X, i ∉ high Q → U d i *ᵥ Q.z 1 = t i • (U d i *ᵥ Q.z 0))
    (M : Mat K × Mat K) (hh : ∀ i ∈ high Q, gamma d i M.2 = 0) :
    (∑ i ∈ Xᶜ, mixed (d := d) t M i • product Q i) = 0 := by
  ext a e
  simp only [Matrix.sum_apply, Matrix.smul_apply, product, vecMulVec_apply, smul_eq_mul,
    Matrix.zero_apply]
  calc
    _ = ∑ c, E.y c * ∑ i ∈ Xᶜ, (U d i *ᵥ Q.z 0) a * V d i c e * mixed (d := d) t M i := by
        simp only [Matrix.vecMul, dotProduct, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = (E.y ⬝ᵥ Q.z 0) * M.1 a e + (E.y ⬝ᵥ Q.z 1) * M.2 a e := by
        simp_rw [recover Q t ht M hh]
        simp only [dotProduct,sum_mul,← sum_add_distrib]
        exact sum_congr rfl fun _ _ => by ring
    _ = 0 := by rw [Q.left.inPlane,Q.right.inPlane,zero_mul,zero_mul,add_zero]

lemma independent_z (h : Regular Q) (a b : K)
    (hz : ∀ c, Q.z 0 c * a + Q.z 1 c * b = 0) : a = 0 ∧ b = 0 := by
  have hv : a • Q.z 0 + b • Q.z 1 = 0 := by
    funext c
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,mul_comm a,mul_comm b,Pi.zero_apply]
      using hz c
  have ha := congrArg (fun v => Q.left.u ⬝ᵥ v) hv
  simp only [dotProduct_add,dotProduct_smul,Q.left.coord,h.cross,smul_eq_mul,mul_one,mul_zero,
    add_zero,dotProduct_zero] at ha
  have hb := congrArg (fun v => Q.right.u ⬝ᵥ v) hv
  simp only [dotProduct_add,dotProduct_smul,Q.right.coord,ha,smul_eq_mul,mul_one,zero_mul,
    zero_add,dotProduct_zero] at hb
  exact ⟨ha,hb⟩

/-- The high-rank output matrices span at least four dimensions. -/
theorem independent_high (h : Regular Q) (hx : X ∈ parts d 1) :
    ∃ Z ⊆ high Q, Z.card = 4 ∧ LinearIndependent K (fun i : Z => W d i.val) := by
  have ht (i : Fin 21) : ∃ a : K, i ∉ X → i ∉ high Q →
      U d i *ᵥ Q.z 1 = a • (U d i *ᵥ Q.z 0) := by
    by_cases hi : i ∈ X
    · exact ⟨0,fun h' => False.elim (h' hi)⟩
    by_cases hh : i ∈ high Q
    · exact ⟨0,fun _ h' => False.elim (h' hh)⟩
    obtain ⟨a,ha⟩ := scalar Q h i hi hh
    exact ⟨a,fun _ _ => ha⟩
  choose t ht using ht
  obtain ⟨J,hj,hc,hli⟩ := h.rank
  have hs : (Xᶜ \ J).card ≤ 14 := by
    rw [card_sdiff_of_subset hj,card_compl,Fintype.card_fin,parts_triple d 1 X hx,hc]
  apply four_of_detect hs t
  intro M hM hh
  have hj0 : ∑ i : J, mixed (d := d) t M i.val • product Q i.val = 0 := by
    rw [sum_coe_sort J (fun i => mixed (d := d) t M i • product Q i)]
    rw [sum_subset hj (fun i hi hn => ?_)]
    · exact relation Q t ht M hh
    rw [mixed,hM i (mem_sdiff.mpr ⟨hi,hn⟩),zero_smul]
  have zero (i) (hi : i ∈ Xᶜ) : mixed (d := d) t M i = 0 := by
    by_cases h' : i ∈ J
    · exact Fintype.linearIndependent_iff.mp hli _ hj0 ⟨i,h'⟩
    exact hM i (mem_sdiff.mpr ⟨hi,h'⟩)
  have each (a e) : M.1 a e = 0 ∧ M.2 a e = 0 := by
    apply independent_z Q h
    intro c
    rw [← recover Q t ht M hh]
    exact sum_eq_zero fun i hi => by rw [zero i hi,mul_zero]
  exact Prod.ext (Matrix.ext fun a e => (each a e).1) (Matrix.ext fun a e => (each a e).2)

theorem samples (h : Regular Q) (hx : X ∈ parts d 1)
    (profile : Stationary X (parts d 2)) (geom : Extras.Geometry E profile) :
    Nonempty (Sampling.Setup E) := by
  obtain ⟨J,hj,hc,hli⟩ := independent_high Q h hx
  refine ⟨⟨profile,geom,Q,?_,J,hj.trans (filter_subset _ _),hc,
    fun i hi => (mem_filter.mp (hj hi)).2,hli⟩⟩
  intro i hi hz
  apply h.generic i hi
  funext a
  exact congrArg (fun M : Restriction K => M a 0) hz

/-- Local two-sample projection data. -/
def Oriented (d : SquareAlgorithm K 21) : Prop :=
  (parts d 2).card = 4 → External.Two (flip d) ∧ FrameMap.Planes d ∧
    ∀ X ∈ two d, ∀ S : Single d X,
      (∃ P : Stationary X (parts d 2), Extras.Geometry S.E P) ∧
      (∃ Q : Pair S.E, Regular Q)

def Data (d : SquareAlgorithm K 21) : Prop :=
  ∀ a, Oriented (atPart d a) ∧ Oriented (flip (atPart d a))

theorem oriented (h : Oriented d) : Sampling.Oriented d := by
  intro hc
  obtain ⟨hf,hp,hs⟩ := h hc
  refine ⟨hf,hp,?_⟩
  intro X hx S
  obtain ⟨⟨profile,geom⟩,⟨T,ht⟩⟩ := hs X hx S
  exact samples T ht (mem_filter.mp hx).1 profile geom

theorem data (h : Data d) : Sampling.Data d :=
  fun a => ⟨oriented (h a).1,oriented (h a).2⟩

theorem few [CharZero K] (hp : Projected d) (h : Data d) (a b : Fin 3) (hab : a ≠ b)
    (hc : (parts d b).card = 4) :
    ((parts d a).filter fun X => (AtomGraph.neighbors X (parts d b)).card = 2).card ≤ 2 :=
  Sampling.few hp (data h) a b hab hc

end
end MatrixAlgebras.R017773.Response
