import MatrixAlgebras.R017773.FirstSupport

/-!
A count for row lines via shortening, without a rectangular rank input.
We write J for the indices surviving projection at a vector v, and B
for the projection of second factors evaluated on matrices killing v.
-/
namespace MatrixAlgebras.R017773.Line
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.External
noncomputable section

variable {K : Type*} [Field K] {r : ℕ}

structure Setup (d : SquareAlgorithm K r) (s : Vec 3 K) where
  ns : s ≠ 0
  v : Vec 3 K
  nv : v ≠ 0
  sv : s ⬝ᵥ v = 0
  J : Support r
  active : ∀ i ∈ J, point d v i ≠ 0
  zero : ∀ i ∉ J, ∀ z, s ⬝ᵥ z = 0 → point d z i = 0
  u : Vec 3 K
  u0 : u 0 ≠ 0
  generic : ∀ i ∈ J, u ⬝ᵥ point d v i ≠ 0

variable {d : SquareAlgorithm K r} {s : Vec 3 K} (P : Setup d s)

namespace Setup
set_option synthInstance.maxSize 256
abbrev X := ↥P.J → K

def restrict : ↥(evaluate P.v).ker →ₗ[K] P.X where
  toFun x i := betaForm d i.val x.val
  map_add' x y := by funext i; simp
  map_smul' a y := by funext i; simp

abbrev B := P.restrict.range

def rows : Vec 3 K →ₗ[K] P.X where
  toFun x i := (s ᵥ* V d i.val) ⬝ᵥ x
  map_add' x y := by funext i; exact dotProduct_add _ _ _
  map_smul' a y := by funext i; exact dotProduct_smul _ _ _

abbrev Y := P.rows.range

lemma row_apply (x : Vec 3 K) (i : P.J) :
    P.rows x i = beta d (vecMulVec x s) i.val := (Frame.eval_row x s i.val).symm

lemma y_le : P.Y ≤ P.B := by
  rintro _ ⟨x,rfl⟩
  refine ⟨⟨vecMulVec x s,?_⟩,?_⟩
  · change vecMulVec x s *ᵥ P.v = 0
    rw [Frame.outer_mulVec,P.sv,zero_smul]
  funext i
  exact (P.row_apply x i).symm

def product (L : Submodule K P.X) : (Fin 3 → ↥L) →ₗ[K] P.X where
  toFun f i := ∑ a, point d P.v i.val a * (f a).val i
  map_add' f g := by funext i; simp [mul_add,sum_add_distrib]
  map_smul' t f := by
    funext i
    simp only [Pi.smul_apply,Submodule.coe_smul,RingHom.id_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

abbrev H := (P.product P.B).range
abbrev G := (P.product P.Y).range

lemma g_le_h : P.G ≤ P.H := by
  rintro _ ⟨f,rfl⟩
  exact ⟨fun a => ⟨_,P.y_le (f a).property⟩,rfl⟩

def scale (L : Submodule K P.X) : ↥L →ₗ[K] ↥(P.product L).range where
  toFun f := ⟨P.product L (fun a => P.u a • f),_,rfl⟩
  map_add' f g := by
    apply Subtype.ext
    change P.product L _ = P.product L _ + P.product L _
    rw [← map_add]
    simp only [smul_add]
    rfl
  map_smul' t f := by
    apply Subtype.ext
    change P.product L _ = t • P.product L _
    rw [← map_smul]
    congr 1
    funext a
    exact smul_comm _ _ _

lemma scale_inj (L : Submodule K P.X) : Function.Injective (P.scale L) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro f hf
  apply Subtype.ext
  funext i
  apply (mul_eq_zero.mp (show (P.u ⬝ᵥ point d P.v i.val) * f.val i = 0 from ?_)).resolve_left
    (P.generic i.val i.property)
  have he := congrFun (congrArg Subtype.val hf) i
  change (∑ a, point d P.v i.val a * (P.u a * f.val i)) = 0 at he
  rw [dotProduct,sum_mul]
  refine Eq.trans ?_ he
  exact sum_congr rfl fun _ _ => by ring

theorem growth (L : Submodule K P.X) :
    Module.finrank K L ≤ Module.finrank K (P.product L).range :=
  LinearMap.finrank_le_finrank_of_injective (P.scale_inj L)

abbrev Columns := ↥P.J → Vec 3 K

def shortPair (C : Triple K) : Module.Dual K (P.Columns) where
  toFun w := ∑ i : P.J, volume (point d P.v i.val) (coord d C i.val) (w i)
  map_add' w w' := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by simp only [volume,Pi.add_apply]; ring
  map_smul' c w := by
    rw [smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => by
      simp only [volume,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

def shortFirst : Triple K →ₗ[K] Module.Dual K (P.Columns) where
  toFun C := P.shortPair C
  map_add' C C' := by
    apply LinearMap.ext
    intro w
    change (∑ i : P.J, volume (point d P.v i.val) (coord d (C + C') i.val) (w i)) =
      (∑ i : P.J, volume (point d P.v i.val) (coord d C i.val) (w i)) +
      (∑ i : P.J, volume (point d P.v i.val) (coord d C' i.val) (w i))
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by simp only [coord,volume,Pi.add_apply,map_add]; ring
  map_smul' t C := by
    apply LinearMap.ext
    intro w
    change (∑ i : P.J, volume (point d P.v i.val) (coord d (t • C) i.val) (w i)) =
      t * (∑ i : P.J, volume (point d P.v i.val) (coord d C i.val) (w i))
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by
      simp only [coord,volume,Pi.smul_apply,map_smul,smul_eq_mul]; ring


theorem first_le : P.shortFirst.ker ≤ D d P.v := by
  intro C hc
  change first d P.v C = 0
  apply LinearMap.ext
  intro w
  have h := congrArg (fun f : Module.Dual K P.Columns => f (fun i => w i.val))
    (show P.shortFirst C = 0 from hc)
  let t := fun i => volume (point d P.v i) (coord d C i) (w i)
  change (∑ i : P.J, t i.val) = 0 at h
  rw [sum_coe_sort P.J t,sum_subset (subset_univ _) (fun i _ hi => ?_)] at h
  · exact h
  simp [t,P.zero i hi P.v P.sv,volume]

abbrev SecondDom := (Fin 3 → ↥P.B) × P.X

def shortSecond : P.SecondDom →ₗ[K] P.Columns where
  toFun w i a := (w.1 a).val i - w.2 i * point d P.v i.val a
  map_add' w w' := by
    funext i a
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,Submodule.coe_add]
    ring
  map_smul' t w := by
    funext i a
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,Submodule.coe_smul,
      smul_eq_mul,RingHom.id_apply]
    ring

abbrev Z := P.shortSecond.ker

lemma shortCancel (a : Fin 3) (f : ↥P.B) (C : Mat K) :
    (∑ i : P.J, point d P.v i.val a * f.val i * gammaForm d i.val C) = 0 := by
  obtain ⟨L,h⟩ := f.property
  let t := fun i => point d P.v i a * betaForm d i L.val * gammaForm d i C
  rw [← h]
  change (∑ i : P.J, t i.val) = 0
  rw [sum_coe_sort P.J t,sum_subset (subset_univ _) (fun i _ hi => ?_)]
  · exact cancel d P.v a L C
  simp [t,P.zero i hi P.v P.sv]

lemma orthogonal (C : Triple K) (w : P.SecondDom) :
    P.shortFirst C (P.shortSecond w) = 0 := by
  have hh (i : P.J) :
      volume (point d P.v i.val) (coord d C i.val) (P.shortSecond w i) =
      volume (point d P.v i.val) (coord d C i.val) (fun a => (w.1 a).val i) := by
    simp only [shortSecond,LinearMap.coe_mk,AddHom.coe_mk,volume]
    ring
  change (∑ i : P.J, volume (point d P.v i.val) (coord d C i.val) (P.shortSecond w i)) = 0
  simp_rw [hh]
  simp only [volume,coord,sum_sub_distrib,sum_add_distrib,shortCancel,add_zero,sub_zero]

theorem conductors :
    27 + 3 * Module.finrank K P.B ≤
      2 * P.J.card + Module.finrank K (D d P.v) + Module.finrank K P.Z := by
  have sub : P.shortFirst.range ≤ P.shortSecond.range.dualAnnihilator := by
    rintro _ ⟨C,rfl⟩
    apply (Submodule.mem_dualAnnihilator _).mpr
    rintro _ ⟨w,rfl⟩
    exact P.orthogonal C w
  have h := Submodule.finrank_mono sub
  have he := Subspace.finrank_add_finrank_dualAnnihilator_eq P.shortSecond.range
  have hdim : Module.finrank K P.Columns = 3*P.J.card := by
    rw [Module.finrank_pi_fintype]; simp [Vec,Nat.mul_comm]
  have h₁ := P.shortFirst.finrank_range_add_finrank_ker
  have h₂ := P.shortSecond.finrank_range_add_finrank_ker
  have h₃ := Submodule.finrank_mono P.first_le
  have one : Module.finrank K (Triple K) = 27 := by
    rw [Module.finrank_pi_fintype]; simp [Mat,Module.finrank_matrix]
  have two : Module.finrank K P.SecondDom = 3 * Module.finrank K P.B + P.J.card := by
    rw [Module.finrank_prod,Module.finrank_pi_fintype]
    simp [X]
  rw [one] at h₁
  rw [two] at h₂
  unfold Z
  omega

lemma z_apply (z : ↥P.Z) (a : Fin 3) (i : P.J) :
    (z.val.1 a).val i = z.val.2 i * point d P.v i.val a :=
  sub_eq_zero.mp (congrFun (congrFun (show P.shortSecond z.val = 0 from z.property) i) a)

lemma z_zero (z : ↥P.Z) (h : ∀ i, z.val.2 i = 0) : z = 0 := by
  apply Subtype.ext
  refine Prod.ext ?_ (funext h)
  funext a
  apply Subtype.ext
  funext i
  rw [P.z_apply z a i,h,zero_mul]
  rfl

def full : ↥P.Z →ₗ[K] ↥P.B where
  toFun z := ∑ a, P.u a • z.val.1 a
  map_add' z w := by simp [smul_add,sum_add_distrib]
  map_smul' c z := by
    simp only [Submodule.coe_smul,Prod.smul_fst,Pi.smul_apply,RingHom.id_apply,smul_sum]
    exact sum_congr rfl fun _ _ => smul_comm _ _ _

lemma full_apply (z : ↥P.Z) (i : P.J) :
    (P.full z).val i = z.val.2 i * (P.u ⬝ᵥ point d P.v i.val) := by
  simp only [full,LinearMap.coe_mk,AddHom.coe_mk,Submodule.coe_sum,Finset.sum_apply,
    Submodule.coe_smul,Pi.smul_apply,smul_eq_mul,P.z_apply,dotProduct,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma full_inj : Function.Injective P.full := by
  intro x y e
  apply sub_eq_zero.mp
  let z := x - y
  have hz : P.full z = 0 := (map_sub P.full x y).trans (sub_eq_zero.mpr e)
  apply P.z_zero
  intro i
  have h := congrFun (congrArg Subtype.val hz) i
  rw [P.full_apply] at h
  exact (mul_eq_zero.mp h).resolve_right (P.generic _ i.property)

def rel : (↥P.Z × ↥P.Z) →ₗ[K] (Fin 3 → ↥P.B) where
  toFun z a := (if a = 1 then P.full z.1 else 0) + (if a = 2 then P.full z.2 else 0) -
    P.u a • (z.1.val.1 1 + z.2.val.1 2)
  map_add' z w := by
    funext a
    simp only [Prod.fst_add,Prod.snd_add,map_add,Submodule.coe_add,Pi.add_apply,smul_add]
    split_ifs <;> abel
  map_smul' c z := by
    funext a
    simp only [Prod.smul_fst,Prod.smul_snd,map_smul,Submodule.coe_smul,Pi.smul_apply,
      RingHom.id_apply,smul_sub,smul_add]
    rw [smul_comm (P.u a) c,smul_comm (P.u a) c]
    split_ifs <;> simp

lemma rel_inj : Function.Injective P.rel := by
  intro x y e
  apply sub_eq_zero.mp
  let z := x - y
  have hz : P.rel z = 0 := (map_sub P.rel x y).trans (sub_eq_zero.mpr e)
  have hh : z.1.val.1 1 + z.2.val.1 2 = 0 := by
    have h := congrFun hz 0
    change (0 : ↥P.B) + 0 - P.u 0 • (z.1.val.1 1 + z.2.val.1 2) = 0 at h
    rw [add_zero,zero_sub,neg_eq_zero] at h
    exact (smul_eq_zero.mp h).resolve_left P.u0
  change z = 0
  apply Prod.ext
  · apply P.full_inj
    change P.full z.1 = P.full 0
    rw [map_zero]
    have h := congrFun hz 1
    change P.full z.1 + 0 - P.u 1 • (z.1.val.1 1 + z.2.val.1 2) = 0 at h
    rwa [hh,smul_zero,sub_zero,add_zero] at h
  · apply P.full_inj
    change P.full z.2 = P.full 0
    rw [map_zero]
    have h := congrFun hz 2
    change 0 + P.full z.2 - P.u 2 • (z.1.val.1 1 + z.2.val.1 2) = 0 at h
    rwa [hh,smul_zero,sub_zero,zero_add] at h

lemma rel_le : P.rel.range ≤ (P.product P.B).ker := by
  rintro _ ⟨z,rfl⟩
  change P.product P.B (P.rel z) = 0
  funext i
  simp only [product,LinearMap.coe_mk,AddHom.coe_mk,Fin.sum_univ_succ,rel,
    Submodule.coe_sub,Submodule.coe_add,Submodule.coe_smul,Pi.sub_apply,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
  simp [P.full_apply,P.z_apply,dotProduct,Fin.sum_univ_succ]
  ring

/-- The two relations from each word of the second conductor are independent. -/
theorem shrink :
    Module.finrank K P.H + 2 * Module.finrank K P.Z ≤ 3 * Module.finrank K P.B := by
  let : Module.Free K ↥P.Z := Module.Free.of_basis (Module.Basis.ofVectorSpace K ↥P.Z)
  have h := Submodule.finrank_mono P.rel_le
  rw [LinearMap.finrank_range_of_inj P.rel_inj,Module.finrank_prod] at h
  have he := (P.product P.B).finrank_range_add_finrank_ker
  rw [Module.finrank_pi_fintype] at he
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at he
  unfold H
  omega

end Setup
end
end MatrixAlgebras.R017773.Line

