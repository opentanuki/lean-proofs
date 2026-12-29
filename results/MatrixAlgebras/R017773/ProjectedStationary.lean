import MatrixAlgebras.R017773.ProjectedWitness

/-! In the full dimension case the five-dimensional first conductor is
stable under multiplication by every normalized point coordinate. -/
namespace MatrixAlgebras.R017773.ProjectedStationary
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.External MatrixAlgebras.R017773.Line
noncomputable section

variable {K : Type*} [Field K] {d : SquareAlgorithm K 21} {s : Vec 3 K}
variable (P : Setup d s)

structure Full : Prop where
  labels : P.J.card = 18
  rank : 4 ≤ Module.finrank K P.G
  five : 5 ≤ Module.finrank K (D d P.v)

lemma full_of_one (hj : P.J.card = 18) (hg : 4 ≤ Module.finrank K P.G)
    (hz : Module.finrank K P.Z ≤ 1) : Full P := by
  have h₁ := P.conductors
  have h₄ := P.b_large
  have h₅ := P.cost
  have h₆ : P.J.card + P.Jᶜ.card = 21 := by simp
  exact ⟨hj,hg,by omega⟩

lemma dims (h : Full P) : Module.finrank K (D d P.v) = 5 ∧
    Module.finrank K P.G = 4 ∧ Module.finrank K P.H = 9 := by
  obtain ⟨hj,hg,hf⟩ := h
  have h₁ := P.h_dim
  have h₂ := P.physical
  omega

abbrev Domain := ↥(D d P.v)

def sum (l : Vec 3 K) : Domain P →ₗ[K] Mat K where
  toFun C := ∑ a, l a • C.val a
  map_add' C T := by simp [smul_add,sum_add_distrib]
  map_smul' t C := by
    simp only [Submodule.coe_smul,Pi.smul_apply,RingHom.id_apply,smul_sum]
    exact sum_congr rfl fun _ _ => smul_comm _ _ _

lemma eval_sum (C : Domain P) (l : Vec 3 K) (i : P.J) :
    (P.u ⬝ᵥ point d P.v i.val) * gammaForm d i.val (sum P l C) =
      (l ⬝ᵥ point d P.v i.val) * gammaForm d i.val (sum P P.u C) := by
  obtain ⟨t,ht⟩ := scalar (P.active _ i.property) ((first_zero d P.v _).mp C.property i.val)
  have he (k : Vec 3 K) : gammaForm d i.val (sum P k C) = t * (k ⬝ᵥ point d P.v i.val) := by
    change gammaForm d i.val (∑ a, k a • C.val a) = _
    rw [map_sum,dotProduct,mul_sum]
    apply sum_congr rfl
    intro a _
    rw [map_smul,smul_eq_mul]
    change k a * coord d C.val i.val a = _
    rw [ht]; ring
  rw [he,he]; ring

def values : Domain P →ₗ[K] P.X :=
  LinearMap.pi fun i : P.J => (gammaForm d i.val).comp (sum P P.u)

lemma values_inj : Function.Injective (values P) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro C hc
  apply Subtype.ext
  funext a
  apply P.n_inj
  change P.n (C.val a) = P.n 0
  rw [map_zero]
  apply LinearMap.ext
  intro w
  change (∑ i : P.J, w i * gammaForm d i.val (C.val a)) = 0
  apply sum_eq_zero
  intro i _
  have he := eval_sum P C (Pi.single a 1) i
  have hz : gammaForm d i.val (sum P P.u C) = 0 := congrFun hc i
  rw [hz,mul_zero] at he
  have e : sum P (Pi.single a 1) C = C.val a := by simp [sum,Pi.single_apply,ite_smul]
  rw [e] at he
  rw [(mul_eq_zero.mp he).resolve_left (P.generic _ i.property),mul_zero]


def pairing (f : P.X) : Module.Dual K ↥P.H where
  toFun w := ∑ i : P.J, f i * w.val i
  map_add' x y := by simp [mul_add,sum_add_distrib]
  map_smul' t x := by
    simp only [Submodule.coe_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

def Models (f : P.X) (z : Vec 3 K) (M : Mat K) : Prop :=
  ∀ a (B : Mat K), (∑ i : P.J, f i * (point d P.v i.val a * betaForm d i.val B)) =
    (M *ᵥ (B *ᵥ z)) a

lemma models (z : Vec 3 K) (hz : s ⬝ᵥ z = 0) (C : Domain P) (l : Vec 3 K)
    {f : P.X} (hf : ∀ i : P.J, ∀ a, f i * point d P.v i.val a =
      (l ⬝ᵥ point d z i.val) * gammaForm d i.val (C.val a)) :
    Models P f z (sum P l C) := by
  intro a B
  have he : (sum P l C *ᵥ (B *ᵥ z)) a = l ⬝ᵥ (C.val a *ᵥ (B *ᵥ z)) := by
    change ((∑ j, l j • C.val j) *ᵥ (B *ᵥ z)) a = _
    rw [sum_mulVec]
    simp only [Finset.sum_apply,smul_mulVec,Pi.smul_apply,smul_eq_mul,dotProduct,mulVec]
    apply sum_congr rfl
    intro j _
    simp_rw [fun e => FirstSupport.reciprocity P.nv C.property j a e]
  rw [he]
  calc
    _ = ∑ i : P.J, (l ⬝ᵥ point d z i.val) * gammaForm d i.val (C.val a) * betaForm d i.val B :=
      sum_congr rfl fun i _ => by rw [← mul_assoc,hf]
    _ = ∑ j, l j * ∑ i : P.J,
          point d z i.val j * betaForm d i.val B * gammaForm d i.val (C.val a) := by
      simp only [dotProduct,sum_mul,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = _ := sum_congr rfl fun j _ => by rw [P.eval z hz]

lemma perpendicular {f : P.X} {z : Vec 3 K} {M : Mat K} (hz : s ⬝ᵥ z = 0)
    (hm : Models P f z M) : pairing P f ∈ P.gEmbed.range.dualAnnihilator := by
  apply (Submodule.mem_dualAnnihilator _).mpr
  rintro _ ⟨w,rfl⟩
  change (∑ i : P.J, f i * w.val i) = 0
  obtain ⟨g,hg⟩ := w.property
  rw [← hg]
  change (∑ i : P.J, f i * ∑ a, point d P.v i.val a * (g a).val i) = 0
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro a _
  obtain ⟨x,hx⟩ := (g a).property
  rw [← hx]
  simp_rw [Setup.row_apply]
  change (∑ i : P.J, f i * (point d P.v i.val a * betaForm d i.val (vecMulVec x s))) = _
  rw [hm,Frame.outer_mulVec,hz,zero_smul,mulVec_zero]
  rfl

lemma identify {z : Vec 3 K} (hn : z ∉ K ∙ P.v)
    {f g : P.X} {M N : Mat K} (hf : Models P f z M) (hg : Models P g z N)
    (he : pairing P f = pairing P g) : M = N := by
  obtain ⟨u,hu,hu'⟩ := Conductor.dual P.nv hn
  ext a e
  let B := vecMulVec (Pi.single e (1 : K)) u
  have hb : B *ᵥ P.v = 0 := by unfold B; rw [Frame.outer_mulVec,hu,zero_smul]
  let t : P.X := fun i => point d P.v i.val a * betaForm d i.val B
  have ht : t ∈ P.H := by
    let v : ↥P.B := ⟨_,⟨⟨B,hb⟩,rfl⟩⟩
    refine ⟨Pi.single a v,?_⟩
    funext i
    change (∑ j, point d P.v i.val j * ((Pi.single a v : Fin 3 → ↥P.B) j).val i) = _
    rw [sum_eq_single_of_mem a (mem_univ _),Pi.single_eq_same]
    · rfl
    intro j _ hj
    rw [Pi.single_eq_of_ne hj]; simp
  have h : (∑ i, f i * t i) = ∑ i, g i * t i :=
    congrArg (fun m : Module.Dual K ↥P.H => m ⟨_,ht⟩) he
  unfold t at h
  rw [hf,hg] at h
  unfold B at h
  rw [Frame.outer_mulVec,hu',one_smul,mulVec_single,mulVec_single] at h
  simpa using h


theorem closure (full : Full P) (l : Vec 3 K) (C : Domain P) :
    ∃ C' : Domain P, sum P P.u C' = sum P l C := by
  obtain ⟨z,hz,hn⟩ := Internal.perpendicular (a := s) P.nv
  have eq : (P.phi z).range = P.gEmbed.range.dualAnnihilator := by
    apply Submodule.eq_of_le_of_finrank_le (P.disjoint z hz)
    have hd := Subspace.finrank_add_finrank_dualAnnihilator_eq P.gEmbed.range
    have hi : Function.Injective P.gEmbed := Submodule.inclusion_injective _
    rw [LinearMap.finrank_range_of_inj hi] at hd
    rw [LinearMap.finrank_range_of_inj (P.phi_inj z hz hn)]
    obtain ⟨h₁,h₂,h₃⟩ := dims P full
    omega
  choose b hb using fun i : P.J => scalar (P.active _ i.property)
    ((first_zero d P.v _).mp C.property i.val)
  let f : P.X := fun i => (l ⬝ᵥ point d z i.val) * b i
  have hf : Models P f z (sum P l C) := models P z hz C l (by
    intro i a
    unfold f
    rw [mul_assoc,← hb]
    rfl)
  have hm := perpendicular P hz hf
  rw [← eq] at hm
  obtain ⟨C',hc⟩ := hm
  refine ⟨C',identify P hn (f := fun i => P.factor z i C') ?_ hf hc⟩
  exact models P z hz C' P.u (P.factor_eq z C')

def direction (i : P.J) : Vec 3 K :=
  (P.u ⬝ᵥ point d P.v i.val)⁻¹ • point d P.v i.val

lemma norm (i : P.J) : P.u ⬝ᵥ direction P i = 1 := by
  rw [direction,dotProduct_smul,smul_eq_mul,inv_mul_cancel₀ (P.generic _ i.property)]

lemma direction_ne (i : P.J) : direction P i ≠ 0 := by
  intro h
  have he := norm P i
  rw [h,dotProduct_zero] at he
  exact zero_ne_one he

lemma in_line (i : P.J) : point d P.v i.val ∈ K ∙ direction P i :=
  Submodule.mem_span_singleton.mpr
    ⟨_,smul_inv_smul₀ (P.generic _ i.property) (point d P.v i.val)⟩

def Closed : Prop := ∀ (l : Vec 3 K) (C : Domain P),
  ∃ C' : Domain P, sum P P.u C' = sum P l C

theorem multiply_closed (full : Closed P) (l : Vec 3 K) {v : P.X} (hv : v ∈ (values P).range) :
    (fun i => (l ⬝ᵥ direction P i) * v i) ∈ (values P).range := by
  obtain ⟨C,rfl⟩ := hv
  obtain ⟨C',hc⟩ := full l C
  refine ⟨C',?_⟩
  funext i
  change gammaForm d i.val (sum P P.u C') =
    (l ⬝ᵥ direction P i) * gammaForm d i.val (sum P P.u C)
  rw [hc,direction,dotProduct_smul,smul_eq_mul,mul_assoc,← eval_sum P,inv_mul_cancel_left₀
    (P.generic _ i.property)]

theorem multiply (full : Full P) (l : Vec 3 K) {v : P.X} (hv : v ∈ (values P).range) :
    (fun i => (l ⬝ᵥ direction P i) * v i) ∈ (values P).range :=
  multiply_closed P (closure P full) l hv

end
end MatrixAlgebras.R017773.ProjectedStationary

