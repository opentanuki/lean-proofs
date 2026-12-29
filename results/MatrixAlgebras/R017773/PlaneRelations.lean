import MatrixAlgebras.R017773.PlaneFirst

/-! The second coefficients of the plane group have at most one
linear relation. Two omissions would give six remaining coordinates
and equality in the simultaneous plane bound. -/
namespace MatrixAlgebras.R017773.PlaneFirst
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.Joint
open MatrixAlgebras.R017773.External MatrixAlgebras.R017773.Internal
set_option Elab.async false
noncomputable section
variable {K : Type*} [Field K]
variable {d : SquareAlgorithm K 21} {v : Vec 3 K}

variable (P : Setup d v)

lemma kernel {B : Mat K} (zero : ∀ i ∈ P.G, beta d B i = 0) (z : Vec 3 K) :
    B *ᵥ z ∈ K ∙ P.x := by
  apply unique P
  intro u
  funext a
  have he := Internal.pair (supp P u) (Pi.single a 1) z B
  rw [sum_eq_zero (fun i hi => by rw [zero i hi,mul_zero,zero_mul]),
    single_dotProduct,one_mul] at he
  exact he.symm

lemma sees {J : Support 21}
    (det : ∀ B, (∀ i ∈ J, beta d B i = 0) → ∀ i ∈ P.G, beta d B i = 0)
    (diff : J.card + 2 ≤ P.G.card) : False := by
  have bound := (card_le_card P.sub).trans (Sections.eight le_rfl d P.l P.hl)
  obtain ⟨u,hu⟩ := normalize P.hx
  let f : Mat K →ₗ[K] Vec 3 K × (J → K) :=
    (LinearMap.pi (imageForm u)).prod (LinearMap.pi fun i : J => betaForm d i.val)
  have van (B : Mat K) (zero : ∀ i ∈ J, beta d B i = 0) (z : Vec 3 K) :
      B *ᵥ z = ((u ᵥ* B) ⬝ᵥ z) • P.x := by
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (kernel P (det B zero) z)
    rw [← dotProduct_mulVec,← ha,dotProduct_smul,hu,smul_eq_mul,mul_one]
  have inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro B hb
    have left : u ᵥ* B = 0 := congrArg Prod.fst hb
    have zero (i) (hi : i ∈ J) : beta d B i = 0 :=
      congrArg (fun e => e.2 ⟨i,hi⟩) hb
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [van B zero,left,zero_dotProduct,zero_smul,zero_mulVec]
  have dim := LinearMap.finrank_le_finrank_of_injective inj
  simp [Mat,Vec,Module.finrank_prod,Module.finrank_matrix,Module.finrank_fintype_fun_eq_card] at dim
  have sur : Function.Surjective f := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank _).mp inj
    simp [Mat,Vec,Module.finrank_prod,Module.finrank_matrix,Module.finrank_fintype_fun_eq_card]
    omega
  suffices P.G.card ≤ 7 by omega
  apply Simultaneous.seven le_rfl P.hl P.hx P.sub
  intro i hi
  funext j
  obtain ⟨B,hB⟩ := sur (Pi.single j 1,0)
  have left : u ᵥ* B = Pi.single j 1 := congrArg Prod.fst hB
  have zero (k) (hk : k ∈ J) : beta d B k = 0 :=
    congrArg (fun e => e.2 ⟨k,hk⟩) hB
  have eq : B = vecMulVec P.x (Pi.single j 1) := by
    apply Matrix.ext_of_mulVec_single
    intro k
    rw [van B zero,left,Frame.outer_mulVec]
  have hz := det B zero i hi
  rw [eq,Frame.eval_row,← dotProduct_mulVec,single_dotProduct,one_mul] at hz
  exact hz

def Rel (f : Fin 21 → K) : Prop := ∀ B : Mat K, ∑ i ∈ P.G, f i * beta d B i = 0

lemma prop {f g : Fin 21 → K} (hf : Rel P f) (hg : Rel P g)
    {j} (hj : j ∈ P.G) (i) (hi : i ∈ P.G) : f j * g i = g j * f i := by
  by_contra bad
  have ne : i ≠ j := fun h => bad (by rw [h,mul_comm])
  let J := (P.G.erase i).erase j
  apply sees P (J := J) _ (by
    have ji := mem_erase.mpr ⟨ne.symm,hj⟩
    rw [show J = _ from rfl,card_erase_of_mem ji,card_erase_of_mem hi]
    have n := card_pos.mpr (show (P.G.erase i).Nonempty from ⟨j,ji⟩)
    rw [card_erase_of_mem hi] at n
    omega)
  intro B zero
  have pair (h : Fin 21 → K) (hh : Rel P h) :
      h i * beta d B i + h j * beta d B j = 0 := by
    have eq := hh B
    rw [← add_sum_erase _ _ hi,← add_sum_erase _ _ (mem_erase.mpr ⟨ne.symm,hj⟩),
      sum_eq_zero (fun k hk => by rw [zero k hk,mul_zero]),add_zero] at eq
    exact eq
  intro k hk
  by_cases ki : k = i
  · rw [ki]
    apply (mul_eq_zero.mp (show (f j * g i - g j * f i) * beta d B i = 0 from ?_)).resolve_left
      (sub_ne_zero.mpr bad)
    linear_combination (f j) * pair g hg - (g j) * pair f hf
  by_cases kj : k = j
  · rw [kj]
    apply (mul_eq_zero.mp (show (f j * g i - g j * f i) * beta d B j = 0 from ?_)).resolve_left
      (sub_ne_zero.mpr bad)
    linear_combination (g i) * pair f hf - (f i) * pair g hg
  exact zero k (mem_erase.mpr ⟨kj,mem_erase.mpr ⟨ki,hk⟩⟩)

def pair (u t z : Vec 3 K) (i : Fin 21) : K := b d u i z * gamma d i (T P t)

lemma pair_eq (u t z : Vec 3 K) (B : Mat K) :
    ∑ i ∈ P.G, pair P u t z i * beta d B i = (u ᵥ* T P t) ⬝ᵥ (B *ᵥ z) := by
  rw [← dotProduct_mulVec,← Internal.pair (supp P t)]
  exact sum_congr rfl fun _ _ => mul_right_comm _ _ _

lemma rel {u t : Vec 3 K} (ht : u ᵥ* T P t = 0) (z : Vec 3 K) :
    Rel P (pair P u t z) := by
  intro B
  rw [pair_eq,ht,zero_dotProduct]

lemma skew (u t z : Vec 3 K) :
    Rel P (fun i => pair P u t z i - pair P t u z i) := by
  intro B
  simp_rw [sub_mul,sum_sub_distrib,pair_eq,exchange P u t,sub_self]

variable {P} {p q : Vec 3 K} {j : Fin 21}

lemma scaled (eq : p ᵥ* T P q = 0) (hj : j ∈ P.G) (z : Vec 3 K) (i) (hi : i ∈ P.G)
    (nq : b d q i v ≠ 0) (nj : b d q j v ≠ 0) :
    b d p j v * b d p i z = b d p j z * b d p i v := by
  have cross := prop P (rel P eq v) (rel P eq z) hj i hi
  have h := mul_ne_zero ((eval P q hj).not.mpr nj) ((eval P q hi).not.mpr nq)
  apply mul_right_cancel₀ h
  unfold pair at cross
  linear_combination cross

lemma at_zero (eq : p ᵥ* T P q = 0) (hj : j ∈ P.G)
    (pj : b d p j v ≠ 0) (qj : b d q j v ≠ 0)
    (i) (hi : i ∈ P.G) (pi : b d p i v = 0)
    (z : Vec 3 K) : b d p i z = 0 := by
  obtain ⟨a,ha⟩ := (mem_support d P.C i).mp (P.group ▸ hi)
  let u : Vec 3 K := Pi.single a 1
  have nz : gamma d i (T P u) ≠ 0 := by
    have he : T P u = P.C a := by simp [T,combine,u,Pi.single_apply]
    rwa [he]
  have cross := prop P (rel P eq v) (skew P p u z) hj i hi
  have ne : pair P p q v j ≠ 0 := mul_ne_zero pj ((eval P q hj).not.mpr qj)
  have h : pair P p q v i = 0 := by rw [pair,pi,zero_mul]
  rw [h,mul_zero] at cross
  have he := (mul_eq_zero.mp cross).resolve_left ne
  rw [pair,pair,(eval P p hi).mpr pi,mul_zero,sub_zero] at he
  exact (mul_eq_zero.mp he).resolve_right nz

lemma roots (eq : p ᵥ* T P q = 0) (hp : p ∉ K ∙ P.l)
    (hj : j ∈ P.G) (pj : b d p j v ≠ 0) (qj : b d q j v ≠ 0)
    (k : Fin 21) : ∃ i ∈ P.G, b d q i v = 0 ∧ b d p i v ≠ 0 ∧ i ≠ k := by
  obtain ⟨z,nz,hj',hk'⟩ := common_kernel (Placement.row (p ᵥ* U d j))
    (Placement.row (p ᵥ* U d k))
  have jz : b d p j z = 0 := by rw [b,dotProduct_mulVec]; exact hj'
  have kz : b d p k z = 0 := by rw [b,dotProduct_mulVec]; exact hk'
  by_contra! no
  apply nz
  apply detect P hp
  intro i hi
  by_cases pi : b d p i v = 0
  · exact at_zero eq hj pj qj i hi pi z
  by_cases qi : b d q i v = 0
  · rw [no i hi qi pi]
    exact kz
  have he := scaled eq hj z i hi qi qj
  rw [jz,zero_mul] at he
  exact (mul_eq_zero.mp he).resolve_left pj

lemma root_image (eq : p ᵥ* T P q = 0) (hj : j ∈ P.G)
    (pj : b d p j v ≠ 0) (qj : b d q j v ≠ 0)
    {a : Vec 3 K} (ha : ∀ w, P.l ⬝ᵥ w = 0 → q ⬝ᵥ w = 0 → w ∈ K ∙ a)
    (i) (hi : i ∈ P.G) (qi : b d q i v = 0) (z) : U d i *ᵥ z ∈ K ∙ a :=
  ha _ (plane P hi z) (at_zero ((exchange P q p).trans eq) hj qj pj i hi qi z)

end
end MatrixAlgebras.R017773.PlaneFirst

