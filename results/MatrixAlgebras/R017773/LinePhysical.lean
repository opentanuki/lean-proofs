import MatrixAlgebras.R017773.Line

/-! Dimension bounds from the multiplication identities after projection. -/
namespace MatrixAlgebras.R017773.Line.Setup
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.External
noncomputable section
set_option synthInstance.maxSize 256

variable {K : Type*} [Field K] {r : ℕ} {d : SquareAlgorithm K r}
variable {s : Vec 3 K} (P : Setup d s)

/-- Evaluate the original formula on a rank-one first input in the plane. -/
lemma eval (z : Vec 3 K) (hz : s ⬝ᵥ z = 0) (a : Fin 3) (B C : Mat K) :
    (∑ i : P.J, point d z i.val a * betaForm d i.val B * gammaForm d i.val C) =
      (C *ᵥ (B *ᵥ z)) a := by
  let t := fun i => point d z i a * betaForm d i B * gammaForm d i C
  change (∑ i : P.J, t i.val) = _
  rw [sum_coe_sort P.J t,sum_subset (subset_univ _) (fun i _ hi => ?_)]
  · have h := Internal.pair (d := d) (I := univ) (C := C)
      (fun i hi => (hi (mem_univ _)).elim) (Pi.single a 1) z B
    simpa only [t,point,b,single_dotProduct,one_mul] using! h
  simp [t,P.zero i hi z hz]

def n : Mat K →ₗ[K] Module.Dual K P.X where
  toFun C :=
    {toFun := fun w => ∑ i : P.J, w i * gammaForm d i.val C
     map_add' := by intros; simp [add_mul,sum_add_distrib]
     map_smul' := by intros; simp [mul_sum,mul_assoc]}
  map_add' M N := by ext; simp [mul_add,sum_add_distrib]
  map_smul' a M := by
    apply LinearMap.ext
    intro w
    change (∑ i : P.J, w i * gammaForm d i.val (a • M)) = a * ∑ i : P.J, w i * gammaForm d i.val M
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by rw [map_smul,smul_eq_mul]; ring

lemma n_inj : Function.Injective P.n := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro C hc
  obtain ⟨j,hj⟩ := nonzero_coord P.nv
  ext a e
  let B := vecMulVec (Pi.single e (1 : K)) (Pi.single j 1)
  let w : P.X := fun i => point d P.v i.val a * betaForm d i.val B
  have h : (∑ i : P.J, point d P.v i.val a * betaForm d i.val B * gammaForm d i.val C) = 0 :=
    congrArg (fun f : Module.Dual K P.X => f w) hc
  rw [P.eval P.v P.sv a B C] at h
  unfold B at h
  rw [Frame.outer_mulVec,single_dotProduct,one_mul,mulVec_smul,Pi.smul_apply,smul_eq_mul,
    mulVec_single] at h
  simpa using (mul_eq_zero.mp h).resolve_left hj

lemma h_dim : Module.finrank K P.H + 9 ≤ P.J.card := by
  have le : P.n.range ≤ P.H.dualAnnihilator := by
    rintro _ ⟨C,rfl⟩
    apply (Submodule.mem_dualAnnihilator _).mpr
    rintro _ ⟨f,rfl⟩
    change (∑ i : P.J, (∑ a, point d P.v i.val a * (f a).val i) * gammaForm d i.val C) = 0
    simp only [sum_mul]
    rw [sum_comm]
    exact sum_eq_zero fun a _ => P.shortCancel a (f a) C
  have h := Submodule.finrank_mono le
  have he := Subspace.finrank_add_finrank_dualAnnihilator_eq P.H
  rw [LinearMap.finrank_range_of_inj P.n_inj] at h
  simp only [Mat,Module.finrank_self,Module.finrank_matrix,Fintype.card_fin] at h
  have hx : Module.finrank K P.X = P.J.card := by simp [X]
  rw [hx] at he
  exact (Nat.add_le_add_left h _).trans he.le


/-- The first conductor gives a linear functional on the product space
for each vector θ in the projection plane. -/
def factor (z : Vec 3 K) (i : P.J) : ↥(D d P.v) →ₗ[K] K :=
  (P.u ⬝ᵥ point d z i.val / (P.u ⬝ᵥ point d P.v i.val)) •
    (∑ a, P.u a • ((gammaForm d i.val).comp
      ((LinearMap.proj a).comp (D d P.v).subtype)))

lemma factor_eq (z : Vec 3 K) (C : ↥(D d P.v)) (i : P.J) (a : Fin 3) :
    P.factor z i C * point d P.v i.val a =
      (P.u ⬝ᵥ point d z i.val) * gammaForm d i.val (C.val a) := by
  let p := point d P.v i.val
  let q := coord d C.val i.val
  have sym : ∀ j, q j * p a = p j * q a := by
    intro j
    rw [mul_comm]
    exact parallel ((first_zero d P.v _).mp C.property i.val) a j
  have eq : (P.u ⬝ᵥ q) * p a = (P.u ⬝ᵥ p) * q a := by
    simp only [dotProduct,sum_mul]
    exact sum_congr rfl fun j _ => by rw [mul_assoc,sym,← mul_assoc]
  have n := P.generic i.val i.property
  unfold factor
  simp only [LinearMap.smul_apply,LinearMap.sum_apply,LinearMap.comp_apply,
    LinearMap.proj_apply,Submodule.subtype_apply,smul_eq_mul]
  change ((P.u ⬝ᵥ point d z i.val) / (P.u ⬝ᵥ p)) * (P.u ⬝ᵥ q) * p a = _ * q a
  rw [mul_assoc,eq,← mul_assoc,div_mul_cancel₀ _ n]

def phi (z : Vec 3 K) : ↥(D d P.v) →ₗ[K] Module.Dual K ↥P.H where
  toFun C :=
    {toFun := fun w => ∑ i : P.J, P.factor z i C * w.val i
     map_add' := by intros; simp [mul_add,sum_add_distrib]
     map_smul' := by
       intro t w
       simp only [Submodule.coe_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
       exact sum_congr rfl fun _ _ => by ring}
  map_add' C E := by ext; simp [add_mul,sum_add_distrib]
  map_smul' t C := by ext; simp [mul_sum,mul_assoc]

lemma component (z : Vec 3 K) (hz : s ⬝ᵥ z = 0) (C : ↥(D d P.v)) (a : Fin 3) (B : Mat K) :
    (∑ i : P.J, P.factor z i C * (point d P.v i.val a * betaForm d i.val B)) =
      P.u ⬝ᵥ (C.val a *ᵥ (B *ᵥ z)) := by
  calc
    _ = ∑ i : P.J, (P.u ⬝ᵥ point d z i.val) * gammaForm d i.val (C.val a) * betaForm d i.val B :=
      sum_congr rfl fun i _ => by rw [← mul_assoc,P.factor_eq]
    _ = ∑ j, P.u j * ∑ i : P.J,
          point d z i.val j * betaForm d i.val B * gammaForm d i.val (C.val a) := by
      simp only [dotProduct,sum_mul,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = _ := sum_congr rfl fun j _ => by rw [P.eval z hz]

lemma recover (z : Vec 3 K) (hz : s ⬝ᵥ z = 0) (C : ↥(D d P.v))
    (hc : P.phi z C = 0) (a : Fin 3) (B : Mat K) (hb : B *ᵥ P.v = 0) :
    P.u ⬝ᵥ (C.val a *ᵥ (B *ᵥ z)) = 0 := by
  let f : ↥P.B := ⟨_,⟨⟨B,hb⟩,rfl⟩⟩
  let w : ↥P.H := ⟨P.product P.B (Pi.single a f),_,rfl⟩
  have he : (∑ i : P.J, P.factor z i C * w.val i) = 0 :=
    congrArg (fun l : Module.Dual K ↥P.H => l w) hc
  rw [← P.component z hz]
  refine Eq.trans (sum_congr rfl fun i _ => ?_) he
  apply congrArg (P.factor z i C * ·)
  change _ = ∑ j, point d P.v i.val j * ((Pi.single a f : Fin 3 → ↥P.B) j).val i
  rw [sum_eq_single_of_mem a (mem_univ _),Pi.single_eq_same]
  · rfl
  intro j _ hj
  rw [Pi.single_eq_of_ne hj]
  simp

lemma phi_inj (z : Vec 3 K) (hz : s ⬝ᵥ z = 0) (hn : z ∉ K ∙ P.v) :
    Function.Injective (P.phi z) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro C hc
  obtain ⟨f,hf,he⟩ := Conductor.dual P.nv hn
  have rowZero (a e : Fin 3) : P.u ⬝ᵥ (C.val a *ᵥ Pi.single e 1) = 0 := by
    have h := P.recover z hz C hc a (vecMulVec (Pi.single e 1) f)
      (by rw [Frame.outer_mulVec,hf,zero_smul])
    rwa [Frame.outer_mulVec,he,one_smul] at h
  have comb : (∑ j, P.u j • C.val j) = 0 := by
    ext a e
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply]
    simp_rw [fun j => FirstSupport.reciprocity P.nv C.property j a e]
    simpa [dotProduct,mulVec_single] using rowZero a e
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
  have h := congrArg (gammaForm d i.val) comb
  rw [map_sum,map_zero] at h
  simp only [map_smul,smul_eq_mul] at h
  obtain ⟨c,hc⟩ := scalar (P.active i.val i.property)
    ((first_zero d P.v _).mp C.property i.val)
  change (∑ j, P.u j * coord d C.val i.val j) = 0 at h
  have he : c * (P.u ⬝ᵥ point d P.v i.val) = 0 := by
    rw [dotProduct,mul_sum]
    refine Eq.trans (sum_congr rfl fun j _ => ?_) h
    rw [hc j]; ring
  change w i * coord d C.val i.val a = _
  rw [hc a,(mul_eq_zero.mp he).resolve_right (P.generic _ i.property),zero_mul,mul_zero]


/-- The first conductor does not charge any product obtained from a row on s. -/
def gEmbed : ↥P.G →ₗ[K] ↥P.H := Submodule.inclusion P.g_le_h

lemma disjoint (z : Vec 3 K) (hz : s ⬝ᵥ z = 0) :
    (P.phi z).range ≤ P.gEmbed.range.dualAnnihilator := by
  rintro _ ⟨C,rfl⟩
  apply (Submodule.mem_dualAnnihilator _).mpr
  rintro _ ⟨w,rfl⟩
  change (∑ i : P.J, P.factor z i C * w.val i) = 0
  obtain ⟨f,hf⟩ := w.property
  rw [← hf]
  change (∑ i : P.J, P.factor z i C * ∑ a, point d P.v i.val a * (f a).val i) = 0
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro a _
  obtain ⟨x,hx⟩ := (f a).property
  rw [← hx]
  simp_rw [row_apply]
  change (∑ i : P.J, P.factor z i C * (point d P.v i.val a *
    betaForm d i.val (vecMulVec x s))) = _
  rw [P.component z hz,Frame.outer_mulVec,hz,zero_smul,mulVec_zero,dotProduct_zero]

theorem physical :
    Module.finrank K (D d P.v) + Module.finrank K P.G ≤ Module.finrank K P.H := by
  obtain ⟨z,hz,hn⟩ := Internal.perpendicular (a := s) P.nv
  have h := Submodule.finrank_mono (P.disjoint z hz)
  rw [LinearMap.finrank_range_of_inj (P.phi_inj z hz hn)] at h
  have hu := Subspace.finrank_add_finrank_dualAnnihilator_eq P.gEmbed.range
  have hinj : Function.Injective P.gEmbed := Submodule.inclusion_injective _
  rw [LinearMap.finrank_range_of_inj hinj] at hu
  omega


lemma b_supp (L : ↥P.restrict.ker) (z : Vec 3 K) (hz : s ⬝ᵥ z = 0) :
    L.val.val *ᵥ z = 0 := by
  funext a
  have h := P.eval z hz a L.val.val 1
  rw [one_mulVec] at h
  have hl : P.restrict L.val = 0 := L.property
  refine h.symm.trans (sum_eq_zero fun i _ => ?_)
  have hi : betaForm d i.val L.val.val = 0 := congrFun hl i
  rw [hi,mul_zero,zero_mul]

lemma b_large : 6 ≤ Module.finrank K P.B + Module.finrank K P.rows.ker := by
  obtain ⟨j,hj⟩ := nonzero_coord P.ns
  let w : Vec 3 K := (s j)⁻¹ • Pi.single j 1
  have hw : s ⬝ᵥ w = 1 := by
    simp [w,dotProduct_smul,dotProduct_single,hj]
  let f := ((evaluate w).comp (evaluate P.v).ker.subtype).comp P.restrict.ker.subtype
  have eq (L : ↥P.restrict.ker) : L.val.val = vecMulVec (f L) s := by
    apply Matrix.ext_of_mulVec_single
    intro k
    let e : Vec 3 K := Pi.single k 1
    have hz : s ⬝ᵥ (e - (s ⬝ᵥ e) • w) = 0 := by
      rw [dotProduct_sub,dotProduct_smul,hw,smul_eq_mul,mul_one,sub_self]
    have h := P.b_supp L _ hz
    rw [mulVec_sub,mulVec_smul,sub_eq_zero] at h
    rw [Frame.outer_mulVec]
    exact h
  have sub : f.range ≤ P.rows.ker := by
    rintro _ ⟨L,rfl⟩
    change P.rows (f L) = 0
    funext i
    rw [P.row_apply,← eq]
    exact congrFun (show P.restrict L.val = 0 from L.property) i
  have hinj : Function.Injective f := by
    intro L M h
    exact Subtype.ext (Subtype.ext (by rw [eq L,eq M,h]))
  have h := Submodule.finrank_mono sub
  rw [LinearMap.finrank_range_of_inj hinj] at h
  have he := P.restrict.finrank_range_add_finrank_ker
  have hl := free_six P.v
  unfold B
  omega

abbrev Missing := Fin 3 → ↥P.rows.ker

def coeff (j : Fin 3) (i : Fin r) : P.Missing →ₗ[K] K where
  toFun x := ∑ a, U d i a j * ((s ᵥ* V d i) ⬝ᵥ (x a).val)
  map_add' x y := by simp [dotProduct_add,mul_add,sum_add_distrib]
  map_smul' t x := by
    simp only [Pi.smul_apply,Submodule.coe_smul,dotProduct_smul,smul_eq_mul,RingHom.id_apply,
      mul_sum]
    exact sum_congr rfl fun _ _ => by ring

/-- Each row test on the removed labels costs three terms. -/
theorem cost : 3 * Module.finrank K P.rows.ker ≤ P.Jᶜ.card := by
  obtain ⟨j,hj⟩ := nonzero_coord P.ns
  have detect (x : P.Missing) (h : ∀ i ∈ P.Jᶜ, P.coeff j i x = 0) : x = 0 := by
    have zero (i : Fin r) : P.coeff j i x = 0 := by
      by_cases hi : i ∈ P.J
      · change (∑ a, U d i a j * P.rows (x a).val ⟨i,hi⟩) = 0
        exact sum_eq_zero fun a _ => by rw [show P.rows (x a).val = 0 from (x a).property]; simp
      exact h i (mem_compl.mpr hi)
    funext f
    apply Subtype.ext
    funext e
    have he : (x f).val e * s j = 0 := calc
      _ = ∑ a, if a = f then vecMulVec (x a).val s e j else 0 := by simp [vecMulVec_apply]
      _ = ∑ i, P.coeff j i x * W d i e f := by
        simp_rw [← slice_coeff d _ _ _ _ _]
        rw [sum_comm]
        exact sum_congr rfl fun i _ => by
          change _ = (∑ a, U d i a j * ((s ᵥ* V d i) ⬝ᵥ (x a).val)) * W d i e f
          rw [sum_mul]
          exact sum_congr rfl fun a _ => by rw [Frame.eval_row,mul_assoc]
      _ = 0 := sum_eq_zero fun i _ => by rw [zero,zero_mul]
    exact (mul_eq_zero.mp he).resolve_right hj
  obtain ⟨I,hi,hc,_⟩ := exists_eval_basis_in P.Jᶜ (P.coeff j) detect
  have h := card_le_card hi
  rw [hc,Module.finrank_pi_fintype] at h
  simpa using h


theorem estimate (size : r ≤ 21) :
    2 * Module.finrank K P.G + 5 * P.Jᶜ.card ≤ 24 + 3 * Module.finrank K P.rows.ker := by
  have h₁ := P.conductors
  have h₂ := P.shrink
  have h₃ := P.physical
  have h₄ := P.h_dim
  have h₅ := P.b_large
  have h₆ : P.J.card + P.Jᶜ.card = r := by
    simp
  omega

lemma g_rows :
    3 ≤ Module.finrank K P.G + Module.finrank K P.rows.ker := by
  have h := P.growth P.Y
  have he := P.rows.finrank_range_add_finrank_ker
  rw [show Module.finrank K (Vec 3 K) = 3 by simp [Vec]] at he
  exact he.ge.trans (Nat.add_le_add_right h _)

theorem four (size : r ≤ 21) : P.Jᶜ.card ≤ 4 := by
  have h := P.estimate size
  have hg := P.g_rows
  have h₀ := P.cost
  omega

theorem saturated (size : r ≤ 21) (h : 4 ≤ P.Jᶜ.card) :
    r = 21 ∧ P.Jᶜ.card = 4 ∧ Module.finrank K P.rows.ker = 1 ∧
    Module.finrank K P.Y = 2 ∧ Module.finrank K P.G ≤ 3 ∧ 2 ≤ Module.finrank K P.Z := by
  have h₁ := P.conductors
  have h₂ := P.shrink
  have h₃ := P.physical
  have h₄ := P.h_dim
  have h₅ := P.b_large
  have h₆ : P.J.card + P.Jᶜ.card = r := by simp
  have he := P.rows.finrank_range_add_finrank_ker
  rw [show Module.finrank K (Vec 3 K) = 3 by simp [Vec]] at he
  have hg := P.g_rows
  have h₀ := P.cost
  have hc := P.four size
  unfold Y
  omega

theorem seventeen (size : r ≤ 21) (h : P.J.card ≤ 17) :
    P.J.card = 17 ∧ Module.finrank K P.rows.ker = 1 ∧
    Module.finrank K P.Y = 2 ∧ Module.finrank K P.G ≤ 3 ∧ 2 ≤ Module.finrank K P.Z := by
  have h₁ := P.conductors
  have h₂ := P.shrink
  have h₃ := P.physical
  have h₄ := P.h_dim
  have h₅ := P.b_large
  have h₆ : P.J.card + P.Jᶜ.card = r := by simp
  have he := P.rows.finrank_range_add_finrank_ker
  rw [show Module.finrank K (Vec 3 K) = 3 by simp [Vec]] at he
  have hg := P.g_rows
  have h₀ := P.cost
  have hc := P.four size
  unfold Y
  omega

end
end MatrixAlgebras.R017773.Line.Setup

