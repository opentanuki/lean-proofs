import MatrixAlgebras.R017773.LineDouble

/-! The line bound. Compare the fixed row code at two independent
directions of projection. The two copies of the supported test space
have independent evaluations, even after reserving the row code. -/
namespace MatrixAlgebras.R017773.Line
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.External
noncomputable section

variable {K : Type*} [Field K] {r : ℕ} {d : SquareAlgorithm K r} {s x : Vec 3 K}

namespace Setup

variable (P Q : Setup d s)

def Ready (x : Vec 3 K) : Prop :=
  P.Y.map P.scaled = P.G ∧ (P.code x).range = P.G

lemma ready (gen : P.Strong) (size : r ≤ 21) (h : P.J.card ≤ 17) (hx : General d s x) :
    P.Ready x := by
  obtain ⟨_,_,hy,_⟩ := P.seventeen size h
  have hg := P.stationary gen size h
  have ht := P.tests_large gen hx hg.le
  have ho := off_size size d P.ns
  exact ⟨P.scaled_eq hy hg,P.code_full hx hg.le (by omega)⟩

lemma transfer (hp : P.Ready x) (hq : Q.Ready x) (l : Vec 3 K) :
    ∃ t k : Vec 3 K, ∀ i ∈ on d s,
      (l ⬝ᵥ point d P.v i) * beta d (vecMulVec x s) i =
        (P.u ⬝ᵥ point d P.v i) * beta d (vecMulVec t s) i ∧
      (k ⬝ᵥ point d Q.v i) * beta d (vecMulVec x s) i =
        (Q.u ⬝ᵥ point d Q.v i) * beta d (vecMulVec t s) i := by
  have hin : P.code x l ∈ P.Y.map P.scaled := by
    rw [hp.1,← hp.2]
    exact ⟨l,rfl⟩
  obtain ⟨_,⟨t,rfl⟩,ht⟩ := hin
  have hout : Q.scaled (Q.rows t) ∈ (Q.code x).range := by
    rw [hq.2,← hq.1]
    exact ⟨_,⟨t,rfl⟩,rfl⟩
  obtain ⟨k,hk⟩ := hout
  refine ⟨t,k,fun i hi => ?_⟩
  have ip : i ∈ P.J := by rw [P.retained_eq]; exact ((on_iff _).mp hi).1
  have iq : i ∈ Q.J := by rw [Q.retained_eq]; exact ((on_iff _).mp hi).1
  constructor
  · rw [mul_comm (P.u ⬝ᵥ _),← P.row_apply t ⟨i,ip⟩]
    exact (congrFun ht ⟨i,ip⟩).symm
  · rw [mul_comm (Q.u ⬝ᵥ _),← Q.row_apply t ⟨i,iq⟩]
    exact congrFun hk ⟨i,iq⟩

def encode : ↥(E d s) →ₗ[K] (↥(on d s) → K) where
  toFun C i := (P.u ⬝ᵥ point d P.v i.val) * gammaForm d i.val C.val
  map_add' C D := by funext i; simp [mul_add]
  map_smul' a C := by funext i; simp; ring

lemma readout (hp : P.Ready x) (hq : Q.Ready x) (hx : General d s x)
    (C D : ↥(E d s)) (he : P.encode C + Q.encode D = 0) (l : Vec 3 K) :
    ∃ k : Vec 3 K, ∀ B : Mat K, l ⬝ᵥ (C.val *ᵥ (B *ᵥ P.v)) +
      k ⬝ᵥ (D.val *ᵥ (B *ᵥ Q.v)) = 0 := by
  obtain ⟨t,k,hm⟩ := P.transfer Q hp hq l
  refine ⟨k,fun B => ?_⟩
  rw [← P.active_eval,← Q.active_eval,← sum_add_distrib]
  apply sum_eq_zero
  intro i hi
  have hz : (P.u ⬝ᵥ point d P.v i) * gammaForm d i C.val +
      (Q.u ⬝ᵥ point d Q.v i) * gammaForm d i D.val = 0 :=
    congrFun he ⟨i,hi⟩
  obtain ⟨h₁,h₂⟩ := hm i hi
  apply mul_right_cancel₀ (hx i hi)
  rw [zero_mul]
  calc
    _ = ((l ⬝ᵥ point d P.v i) * beta d (vecMulVec x s) i * gammaForm d i C.val +
        (k ⬝ᵥ point d Q.v i) * beta d (vecMulVec x s) i * gammaForm d i D.val) *
        betaForm d i B := by ring
    _ = 0 := by
      rw [h₁,h₂,mul_right_comm _ (beta d _ i),mul_right_comm (Q.u ⬝ᵥ _),
        ← add_mul,hz,zero_mul,zero_mul]


lemma recover_left (hp : P.Ready x) (hq : Q.Ready x) (hx : General d s x)
    (ne : P.v ∉ K ∙ Q.v) (C D : ↥(E d s)) (he : P.encode C + Q.encode D = 0) :
    C = 0 := by
  obtain ⟨w,hw,hw'⟩ := Conductor.dual Q.nv ne
  apply Subtype.ext
  ext a b
  obtain ⟨k,hk⟩ := P.readout Q hp hq hx C D he (Pi.single a 1)
  have h := hk (vecMulVec (Pi.single b 1) w)
  rw [Frame.outer_mulVec,Frame.outer_mulVec,hw,hw',one_smul,zero_smul,
    mulVec_zero,dotProduct_zero,add_zero,single_dotProduct,one_mul,mulVec_single] at h
  simpa using h

def both : (↥(E d s) × ↥(E d s)) →ₗ[K] (↥(on d s) → K) :=
  (P.encode.comp (LinearMap.fst _ _ _)) + (Q.encode.comp (LinearMap.snd _ _ _))

lemma both_inj (hp : P.Ready x) (hq : Q.Ready x) (hx : General d s x)
    (ne : Q.v ∉ K ∙ P.v) : Function.Injective (P.both Q) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  rintro ⟨C,D⟩ he
  change P.encode C + Q.encode D = 0 at he
  have ne' : P.v ∉ K ∙ Q.v := fun h => ne (Extras.reverse_line P.nv h)
  exact Prod.ext (P.recover_left Q hp hq hx ne' C D he)
    (Q.recover_left P hq hp hx ne D C ((add_comm _ _).trans he))

abbrev entry (i : on d s) : ↥P.J :=
  ⟨i.val,by rw [P.retained_eq]; exact ((on_iff _).mp i.property).1⟩

def orth : ↥P.Y →ₗ[K] Module.Dual K (↥(on d s) → K) where
  toFun y :=
    {toFun := fun w => ∑ i : on d s, y.val (P.entry i) * w i
     map_add' := by intros; simp [mul_add,sum_add_distrib]
     map_smul' := by
       intro t w
       simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
       exact sum_congr rfl fun _ _ => by ring}
  map_add' y z := by ext; simp [add_mul,sum_add_distrib]
  map_smul' t y := by ext; simp [mul_sum,mul_assoc]

lemma orth_inj : Function.Injective P.orth := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro y hy
  obtain ⟨t,ht⟩ := y.property
  apply Subtype.ext
  funext i
  by_cases hi : i.val ∈ on d s
  · let j : on d s := ⟨i.val,hi⟩
    have h : (∑ k : on d s, y.val (P.entry k) * (Pi.single j 1 : ↥(on d s) → K) k) = 0 :=
      congrArg (fun f : Module.Dual K (↥(on d s) → K) => f (Pi.single j 1)) hy
    rw [sum_eq_single_of_mem j (mem_univ _),Pi.single_eq_same,mul_one] at h
    · exact h
    intro k _ hk
    rw [Pi.single_eq_of_ne hk,mul_zero]
  have hz : s ᵥ* V d i.val = 0 := by
    by_contra h
    exact hi ((on_iff _).mpr ⟨by rw [← P.retained_eq]; exact i.property,h⟩)
  rw [← ht,P.row_apply,Frame.eval_row,hz,zero_dotProduct]
  rfl

lemma orth_zero (y : ↥P.Y) (C : ↥(E d s)) : P.orth y (Q.encode C) = 0 := by
  obtain ⟨t,ht⟩ := y.property
  change (∑ i : on d s, y.val (P.entry i) * ((Q.u ⬝ᵥ point d Q.v i.val) *
    gammaForm d i.val C.val)) = 0
  rw [← ht]
  calc
    _ = ∑ i ∈ on d s, (Q.u ⬝ᵥ point d Q.v i) * betaForm d i (vecMulVec t s) *
        gammaForm d i C.val := by
      rw [← sum_coe_sort (on d s) (fun i => (Q.u ⬝ᵥ point d Q.v i) *
        betaForm d i (vecMulVec t s) * gammaForm d i C.val)]
      apply sum_congr rfl
      intro i _
      rw [P.row_apply,mul_comm,mul_right_comm]
      rfl
    _ = 0 := by rw [Q.active_eval,Frame.outer_mulVec,Q.sv,zero_smul,mulVec_zero,dotProduct_zero]


theorem bound (hp : P.Ready x) (hq : Q.Ready x) (hx : General d s x)
    (ne : Q.v ∉ K ∙ P.v) :
    2 * Module.finrank K (E d s) + Module.finrank K P.Y ≤ (on d s).card := by
  have le : P.orth.range ≤ (P.both Q).range.dualAnnihilator := by
    rintro _ ⟨y,rfl⟩
    apply (Submodule.mem_dualAnnihilator _).mpr
    rintro _ ⟨⟨C,D⟩,rfl⟩
    change P.orth y (P.encode C + Q.encode D) = 0
    rw [map_add,P.orth_zero P,P.orth_zero Q,add_zero]
  have h := Submodule.finrank_mono le
  have he := Subspace.finrank_add_finrank_dualAnnihilator_eq (P.both Q).range
  rw [LinearMap.finrank_range_of_inj P.orth_inj] at h
  rw [LinearMap.finrank_range_of_inj (P.both_inj Q hp hq hx ne),Module.finrank_prod,
    Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at he
  omega

end Setup

theorem eighteen [Infinite K] (d : SquareAlgorithm K r) (size : r ≤ 21) (hs : s ≠ 0) :
    18 ≤ (retained d s).card := by
  by_contra! h
  obtain ⟨P,hp,_⟩ := generic d hs hs
  obtain ⟨Q,hq,hn⟩ := generic d hs P.nv
  obtain ⟨x,hx⟩ := general d s
  have hi : P.J.card ≤ 17 := by rw [P.retained_eq]; omega
  have hj : Q.J.card ≤ 17 := by rw [Q.retained_eq]; omega
  obtain ⟨_,_,hy,_⟩ := P.seventeen size hi
  have he := P.tests_large hp hx (P.stationary hp size hi).le
  have hb := P.bound Q (P.ready hp size hi hx) (Q.ready hq size hj hx) hx hn
  have ho := off_size size d hs
  have hall : (on d s).card + (off d s).card = (retained d s).card :=
    card_sdiff_add_card_eq_card (fun i hi => ((off_iff i).mp hi).1)
  omega

/-- Any row line leaves at least eighteen labels. -/
theorem rows [Infinite K] (d : SquareAlgorithm K r) (size : r ≤ 21) (hs : s ≠ 0)
    (I : Support r) (h : ∀ i ∈ I, ∀ z, s ⬝ᵥ z = 0 → U d i *ᵥ z = 0) :
    I.card + 18 ≤ r := by
  have le : retained d s ⊆ Iᶜ := by
    intro i hi
    obtain ⟨z,hz,hn⟩ := (retained_iff i).mp hi
    exact mem_compl.mpr fun e => hn (h _ e _ hz)
  have hs' := (eighteen d size hs).trans (card_le_card le)
  have he : I.card + Iᶜ.card = r := by simp
  omega

theorem capacity [Infinite K] (d : SquareAlgorithm K r) (size : r ≤ 21) :
    Shortening.Capacity d := by
  intro s hs I h
  have ht := rows (cycle d) size hs I (by simpa using h)
  omega


theorem columns [Infinite K] (d : SquareAlgorithm K r) (size : r ≤ 21) (hs : s ≠ 0)
    (I : Support r) (h : ∀ i ∈ I, ∀ z, U d i *ᵥ z ∈ K ∙ s) : I.card + 18 ≤ r := by
  let d' := cycle (cycle (Few.flip d))
  have eq (i) : U d' i = (U d i)ᵀ := by
    unfold d'
    rw [cycle_U,cycle_V]
    ext a b
    rfl
  apply rows d' size hs I
  intro i hi z hz
  rw [eq,Matrix.mulVec_transpose]
  funext b
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (h i hi (Pi.single b 1))
  have zero : z ⬝ᵥ (U d i *ᵥ Pi.single b 1) = 0 := by
    rw [← hc,dotProduct_smul,dotProduct_comm,hz,smul_zero]
  rw [dotProduct_mulVec,dotProduct_single_one] at zero
  exact zero

theorem lineCap [Infinite K] (d : SquareAlgorithm K r) (size : r ≤ 21) :
    Alignment.LineCap d := by
  intro s hs I h
  have ht := columns d size hs I h
  omega

end
end MatrixAlgebras.R017773.Line

