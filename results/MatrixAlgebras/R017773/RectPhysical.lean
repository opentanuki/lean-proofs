import MatrixAlgebras.R017773.RectModel

/-!
With two projected coordinates, the first conductor fits into
the space of full physical tests. Each costs two extra dimensions.
-/
namespace MatrixAlgebras.R017773.Rect.Model.Projection
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split
set_option Elab.async false
noncomputable section
variable {K ι T : Type*} [Field K] [Fintype ι] {m : ℕ}
variable [AddCommGroup T] [Module K T]
variable {P : Model K ι T m} (Q : P.Projection)

abbrev Grid (K : Type*) (m : ℕ) := Fin m → M K 2 3

def unit (K : Type*) [Field K] (b : Fin m) (e : Fin 3) : M K 3 m :=
  vecMulVec (Pi.single e 1) (Pi.single b 1)

lemma entry (z : Vec m K) (a : Fin 2) (C : T) (b : Fin m) (e : Fin 3) :
    ∑ i : P.active, (P.U i.val *ᵥ z) a * P.β i.val (unit K b e) * P.γ i.val C =
      z b * P.test C a e := by
  rw [P.reduced,unit,outer,single_dotProduct,one_mul,mulVec_smul,mulVec_single,
    Pi.smul_apply,smul_eq_mul]
  simp

def physical : X P →ₗ[K] Grid K m where
  toFun f b := of fun a e => ∑ i : P.active, Q.p i a * P.β i.val (unit K b e) * f i
  map_add' x y := by funext b; ext a e; simp [mul_add,sum_add_distrib]
  map_smul' t x := by
    funext b
    ext a e
    simp only [of_apply,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

def E : Submodule K T where
  carrier := {C | ∀ w : Vec m K, (fun b => w b • P.test C) ∈ Q.physical.range}
  zero_mem' w := by simp only [map_zero,smul_zero]; exact Submodule.zero_mem _
  add_mem' hx hy w := by
    simp only [map_add,smul_add]
    exact Q.physical.range.add_mem (hx w) (hy w)
  smul_mem' t x hx w := by
    rw [map_smul]
    have h := Q.physical.range.smul_mem t (hx w)
    exact (show (fun b => w b • (t • P.test x)) = t • (fun b => w b • P.test x)
      from funext fun b => smul_comm (w b) t _).symm ▸ h

def mix (u : Vec 2 K) : ↥Q.D →ₗ[K] T where
  toFun C := ∑ a, u a • C.val a
  map_add' C L := by simp [smul_add,sum_add_distrib]
  map_smul' t C := by
    simp only [Submodule.coe_smul,Pi.smul_apply,RingHom.id_apply,smul_sum]
    exact sum_congr rfl fun _ _ => smul_comm _ _ _

def coeff (C : ↥Q.D) (i : P.active) :=
  P.γ i.val (Q.mix Q.u C) / (Q.u ⬝ᵥ Q.p i)

lemma proportional (C : ↥Q.D) (i : P.active) (a b : Fin 2) :
    Q.p i a * P.γ i.val (C.val b) = Q.p i b * P.γ i.val (C.val a) := by
  have h := sub_eq_zero.mp (show Q.p i 0 * P.γ i.val (C.val 1) -
      Q.p i 1 * P.γ i.val (C.val 0) = 0 from congrFun
      (show Q.first C.val = 0 from C.property) i)
  fin_cases a <;> fin_cases b <;> first | rfl | exact h | exact h.symm

lemma coeff_eq (C : ↥Q.D) (i : P.active) (a : Fin 2) :
    Q.p i a * Q.coeff C i = P.γ i.val (C.val a) := by
  have hz : Q.u ⬝ᵥ Q.p i ≠ 0 := Q.clean i
  unfold coeff
  rw [← mul_div_assoc, div_eq_iff hz]
  change Q.p i a * (P.γ i.val (∑ b, Q.u b • C.val b)) = _
  rw [map_sum,mul_sum,dotProduct,mul_sum]
  exact sum_congr rfl fun b _ => by rw [map_smul,smul_eq_mul,mul_left_comm,Q.proportional]; ring

lemma mix_inj [NeZero m] : Function.Injective (Q.mix Q.u) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro C hc
  apply Subtype.ext
  funext a
  apply P.detect
  intro i
  rw [← Q.coeff_eq]
  simp [coeff,hc]

lemma component (C : ↥Q.D) (a : Fin 2) (z : Vec m K) :
    Q.physical (fun i => (P.U i.val *ᵥ z) a * Q.coeff C i) =
      fun b => z b • P.test (C.val a) := by
  funext b
  ext k e
  change (∑ i : P.active, Q.p i k * P.β i.val (unit K b e) *
    ((P.U i.val *ᵥ z) a * Q.coeff C i)) = z b * P.test (C.val a) k e
  have symm : P.test (C.val a) k e = P.test (C.val k) a e := by
    obtain ⟨j,hj⟩ := nonzero_coord Q.hv
    apply mul_left_cancel₀ hj
    rw [← entry,← entry]
    exact sum_congr rfl fun i _ => by
      have h := Q.proportional C i a k
      unfold p at h
      rw [mul_right_comm,← h,mul_right_comm]
  rw [symm,← entry]
  exact sum_congr rfl fun i _ => by rw [← Q.coeff_eq]; unfold p; ring

lemma component_mem (C : ↥Q.D) (a : Fin 2) : C.val a ∈ Q.E :=
  fun z => ⟨_,Q.component C a z⟩

lemma mix_mem (u : Vec 2 K) (C : ↥Q.D) : Q.mix u C ∈ Q.E := by
  change (∑ a, u a • C.val a) ∈ Q.E
  exact Submodule.sum_mem _ (fun a _ => Q.E.smul_mem (u a) (Q.component_mem C a))

variable [Module.Finite K T]
lemma de [NeZero m] : Module.finrank K Q.D ≤ Module.finrank K Q.E := by
  have h := Submodule.finrank_mono (show (Q.mix Q.u).range ≤ Q.E by
    rintro _ ⟨C,rfl⟩
    exact Q.mix_mem Q.u C)
  rwa [LinearMap.finrank_range_of_inj Q.mix_inj] at h

omit [Module.Finite K T] in
lemma projected (C : T) : (fun b => Q.v b • P.test C) ∈ Q.physical.range := by
  refine ⟨fun i => P.γ i.val C,?_⟩
  funext b
  ext a e
  exact entry Q.v a C b e

section
variable {P : Model K ι T 3} (Q : P.Projection)
def three (j k : Fin 3) : (T × ↥Q.E × ↥Q.E) →ₗ[K] Grid K 3 where
  toFun f b := Q.v b • P.test f.1 + (Pi.single j (1 : K) : Vec 3 K) b • P.test f.2.1.val +
    (Pi.single k (1 : K) : Vec 3 K) b • P.test f.2.2.val
  map_add' f g := by
    funext b
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,Submodule.coe_add,map_add,smul_add]
    abel
  map_smul' t f := by
    funext b
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,Submodule.coe_smul,map_smul,smul_add,
      RingHom.id_apply]
    rw [smul_comm (Q.v b),smul_comm ((Pi.single j (1 : K) : Vec 3 K) b),
      smul_comm ((Pi.single k (1 : K) : Vec 3 K) b)]

omit [Module.Finite K T] in
lemma three_mem (j k : Fin 3) (f : T × ↥Q.E × ↥Q.E) :
    Q.three j k f ∈ Q.physical.range :=
  (Q.physical.range).add_mem ((Q.physical.range).add_mem (Q.projected f.1)
    (f.2.1.property (Pi.single j 1))) (f.2.2.property (Pi.single k 1))

theorem floor : Module.finrank K T + 2 * Module.finrank K Q.E ≤ Module.finrank K Q.physical.range := by
  obtain ⟨i,hi⟩ := nonzero_coord Q.hv
  obtain ⟨j,k,hij,hik,hjk⟩ : ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    · exact ⟨1,2,by decide⟩
    · exact ⟨0,2,by decide⟩
    · exact ⟨0,1,by decide⟩
  let F := (Q.three j k).codRestrict (Q.physical.range) (Q.three_mem j k)
  have inj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro f hf
    have zero : Q.three j k f = 0 := congrArg Subtype.val hf
    have h₁ : P.test f.1 = 0 := by
      simpa [three,Pi.single_apply,hij,hik,hi] using congrFun zero i
    have h₂ : P.test f.2.1.val = 0 := by
      simpa [three,Pi.single_apply,h₁,hjk] using congrFun zero j
    have h₃ : P.test f.2.2.val = 0 := by
      simpa [three,Pi.single_apply,h₁,hjk.symm] using congrFun zero k
    exact Prod.ext (P.inj (h₁.trans (map_zero _).symm)) (Prod.ext
      (Subtype.ext (P.inj (h₂.trans (map_zero _).symm))) (Subtype.ext (P.inj (h₃.trans (map_zero _).symm))))
  have h := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_prod,Module.finrank_prod] at h
  rwa [two_mul]

end

omit [Module.Finite K T] in
lemma ceiling : Module.finrank K Q.physical.range ≤ P.active.card := by
  simpa [X] using Q.physical.finrank_range_le


section
variable {P : Model K ι T 2} (Q : P.Projection)
def two (j : Fin 2) : T × ↥Q.E →ₗ[K] Grid K 2 where
  toFun f b := Q.v b • P.test f.1 + (Pi.single j (1 : K) : Vec 2 K) b • P.test f.2.val
  map_add' f g := by
    funext b
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,Submodule.coe_add,map_add,smul_add]
    abel
  map_smul' t f := by
    funext b
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,Submodule.coe_smul,map_smul,smul_add,
      RingHom.id_apply]
    rw [smul_comm (Q.v b),smul_comm ((Pi.single j (1 : K) : Vec 2 K) b)]

omit [Module.Finite K T] in
lemma two_mem (j : Fin 2) (f : T × ↥Q.E) : Q.two j f ∈ Q.physical.range :=
  Q.physical.range.add_mem (Q.projected f.1) (f.2.property (Pi.single j 1))

theorem floor_two : Module.finrank K T + Module.finrank K Q.E ≤ Module.finrank K Q.physical.range := by
  obtain ⟨i,hi⟩ := nonzero_coord Q.hv
  obtain ⟨j,hij⟩ : ∃ j : Fin 2, i ≠ j := exists_ne i |>.imp (fun _ h => Ne.symm h)
  let F := (Q.two j).codRestrict Q.physical.range (Q.two_mem j)
  have inj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro f hf
    have zero : Q.two j f = 0 := congrArg Subtype.val hf
    have h₁ : P.test f.1 = 0 := by
      simpa [two,Pi.single_apply,hij,hi] using congrFun zero i
    have h₂ : P.test f.2.val = 0 := by
      simpa [two,Pi.single_apply,h₁] using congrFun zero j
    exact Prod.ext (P.inj (h₁.trans (map_zero _).symm))
      (Subtype.ext (P.inj (h₂.trans (map_zero _).symm)))
  have h := LinearMap.finrank_le_finrank_of_injective inj
  rwa [Module.finrank_prod] at h

end

end
end MatrixAlgebras.R017773.Rect.Model.Projection
namespace MatrixAlgebras.R017773.Rect.Model
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split
variable {K ι T : Type*} [Field K] [Fintype ι] {m : ℕ}
variable [AddCommGroup T] [Module K T] [Module.Finite K T]

theorem thirteen [Infinite K] (P : Model K ι T 3) (five : 5 ≤ Module.finrank K T) :
    13 ≤ Fintype.card ι := by
  obtain ⟨Q⟩ := P.projection
  have h := Q.first_bound
  have l := Q.de
  have e := Q.floor
  have f := Q.ceiling
  have b := card_le_univ P.active
  omega

end MatrixAlgebras.R017773.Rect.Model
