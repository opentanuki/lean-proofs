import MatrixAlgebras.R017773.External
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
Two-conductor lower bound without normalizing a coordinate of the
projection. At each label use three coordinates for the two image spaces.
The first map takes the exterior product with the projected column.
The second map includes one arbitrary multiple of that column. Their
images annihilate one another under the dual pairing.
-/

namespace MatrixAlgebras.R017773.TwoConductors
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.External
noncomputable section
variable {K : Type*} [Field K] {r : ℕ}

abbrev Triple (K : Type*) := Fin 3 → Mat K
abbrev Words (K : Type*) (r : ℕ) := Fin r → Vec 3 K

def evaluate (v : Vec 3 K) : Mat K →ₗ[K] Vec 3 K where
  toFun B := B *ᵥ v
  map_add' M N := Matrix.add_mulVec M N v
  map_smul' c M := Matrix.smul_mulVec c M v

abbrev SecondDomain (v : Vec 3 K) := (Fin 3 → ↥(evaluate v).ker) × (Fin r → K)

/-- The alternating trilinear form in three coordinates. -/
def volume (p q w : Vec 3 K) :=
  p 0 * w 1 * q 2 + p 1 * w 2 * q 0 + p 2 * w 0 * q 1 -
    p 0 * w 2 * q 1 - p 1 * w 0 * q 2 - p 2 * w 1 * q 0

variable (d : SquareAlgorithm K r) (v : Vec 3 K)

def point (i : Fin r) := U d i *ᵥ v

def coord (d : SquareAlgorithm K r) (C : Triple K) (i : Fin r) : Vec 3 K :=
  fun a => gammaForm d i (C a)

def pair (C : Triple K) : Module.Dual K (Words K r) where
  toFun w := ∑ i, volume (point d v i) (coord d C i) (w i)
  map_add' w w' := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by simp only [volume,Pi.add_apply]; ring
  map_smul' c w := by
    rw [smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => by
      simp only [volume,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

def first : Triple K →ₗ[K] Module.Dual K (Words K r) where
  toFun C := pair d v C
  map_add' C C' := by
    apply LinearMap.ext
    intro w
    change (∑ i, volume (point d v i) (coord d (C + C') i) (w i)) =
      (∑ i, volume (point d v i) (coord d C i) (w i)) +
      (∑ i, volume (point d v i) (coord d C' i) (w i))
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by simp only [coord,volume,Pi.add_apply,map_add]; ring
  map_smul' t C := by
    apply LinearMap.ext
    intro w
    change (∑ i, volume (point d v i) (coord d (t • C) i) (w i)) =
      t * (∑ i, volume (point d v i) (coord d C i) (w i))
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by
      simp only [coord,volume,Pi.smul_apply,map_smul,smul_eq_mul]; ring

def second : SecondDomain (r := r) v →ₗ[K] Words K r where
  toFun w i a := betaForm d i (w.1 a).val - w.2 i * point d v i a
  map_add' w w' := by
    funext i a
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,Submodule.coe_add,map_add]
    ring
  map_smul' t w := by
    funext i a
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,Submodule.coe_smul,
      map_smul,smul_eq_mul,RingHom.id_apply]
    ring

abbrev D := (first d v).ker
abbrev Z := (second d v).ker

lemma cancel (a : Fin 3) (B : ↥(evaluate v).ker) (C : Mat K) :
    (∑ i, point d v i a * betaForm d i B.val * gammaForm d i C) = 0 := by
  let l : Vec 3 K := Pi.single a 1
  have hz : B.val *ᵥ v = 0 := B.property
  have he := evaluated d l v B.val C
  rw [sum_subset (subset_univ _) (fun i _ hi => ?_),hz] at he
  · change (∑ i, (U d i *ᵥ v) a * beta d B.val i * gamma d i C) = 0
    simpa [l,b,single_dotProduct] using he
  · have h : b d l i v = 0 := not_ne_iff.mp (fun hn => hi ((mem_outside d).mpr ⟨v,hn⟩))
    rw [h,zero_mul,zero_mul]

lemma orthogonal (C : Triple K) (B : SecondDomain (r := r) v) :
    first d v C (second d v B) = 0 := by
  have hh (i : Fin r) :
      volume (point d v i) (coord d C i) (second d v B i) =
      volume (point d v i) (coord d C i) (fun a => betaForm d i (B.1 a).val) := by
    simp only [second,LinearMap.coe_mk,AddHom.coe_mk,volume]
    ring
  change (∑ i, volume (point d v i) (coord d C i) (second d v B i)) = 0
  simp_rw [hh]
  simp only [volume,coord,sum_sub_distrib,sum_add_distrib,cancel,add_zero,sub_zero]

lemma dimension :
    Module.finrank K (first d v).range + Module.finrank K (second d v).range ≤ 3*r := by
  have sub : (first d v).range ≤ (second d v).range.dualAnnihilator := by
    rintro _ ⟨C,rfl⟩
    apply (Submodule.mem_dualAnnihilator _).mpr
    rintro _ ⟨B,rfl⟩
    exact orthogonal d v C B
  have h := Submodule.finrank_mono sub
  have he := Subspace.finrank_add_finrank_dualAnnihilator_eq (second d v).range
  have hdim : Module.finrank K (Words K r) = 3*r := by
    rw [Module.finrank_pi_fintype]
    simp [Vec,Nat.mul_comm]
  omega

lemma free_six (v : Vec 3 K) : 6 ≤ Module.finrank K (evaluate v).ker := by
  have h := (evaluate v).finrank_range_add_finrank_ker
  have hu := Submodule.finrank_le (evaluate v).range
  simp only [Vec,Mat,Module.finrank_matrix,Module.finrank_pi,Module.finrank_self,
    Fintype.card_fin] at h hu ⊢
  omega

/-- Ivanov's two-conductor inequality for any projected direction.
When all projected points are nonzero the two kernels give exactly
the spaces of the first and second conductor. -/
theorem bound : 45 ≤ 2*r + Module.finrank K (D d v) + Module.finrank K (Z d v) := by
  have h₁ := (first d v).finrank_range_add_finrank_ker
  have h₂ := (second d v).finrank_range_add_finrank_ker
  have c := dimension d v
  have six := free_six v
  have one : Module.finrank K (Triple K) = 27 := by
    rw [Module.finrank_pi_fintype]
    simp [Mat,Module.finrank_matrix]
  have two : Module.finrank K (SecondDomain (r := r) v) =
      3 * Module.finrank K (evaluate v).ker + r := by
    rw [Module.finrank_prod,Module.finrank_pi_fintype]
    simp
  rw [one] at h₁
  rw [two] at h₂
  unfold D Z
  omega

theorem length_21 (d : SquareAlgorithm K 21) :
    3 ≤ Module.finrank K (D d v) + Module.finrank K (Z d v) := by
  have := bound d v
  omega

theorem length_22 (d : SquareAlgorithm K 22) :
    1 ≤ Module.finrank K (D d v) + Module.finrank K (Z d v) := by
  have := bound d v
  omega

theorem first_zero (C : Triple K) :
    C ∈ D d v ↔ ∀ i : Fin r, ∀ w, volume (point d v i) (coord d C i) w = 0 := by
  constructor
  · intro h i w
    have hh := congrArg (fun f : Module.Dual K (Words K r) => f (Pi.single i w))
      (show first d v C = 0 from h)
    change (∑ j, volume (point d v j) (coord d C j) ((Pi.single i w : Words K r) j)) = 0 at hh
    rw [sum_eq_single_of_mem i (mem_univ _),Pi.single_eq_same] at hh
    · exact hh
    · intro j _ hji
      rw [Pi.single_eq_of_ne hji]
      simp [volume]
  · intro h
    change first d v C = 0
    apply LinearMap.ext
    intro w
    exact sum_eq_zero (s := univ) (fun i _ => h i (w i))

lemma parallel {p q : Vec 3 K} (h : ∀ w, volume p q w = 0) :
    ∀ a b, p a * q b = p b * q a := by
  have h₀ := h ![1,0,0]
  have h₁ := h ![0,1,0]
  have h₂ := h ![0,0,1]
  simp [volume,sub_eq_zero] at h₀ h₁ h₂
  intro a b
  obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  all_goals obtain rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  all_goals first | rfl | assumption | symm; assumption

lemma scalar {p q : Vec 3 K} (hn : p ≠ 0) (h : ∀ w, volume p q w = 0) :
    ∃ c : K, ∀ i, q i = c * p i := by
  obtain ⟨i,hi⟩ := nonzero_coord hn
  refine ⟨q i / p i,fun j => ?_⟩
  rw [div_mul_eq_mul_div,eq_div_iff hi]
  exact (mul_comm _ _).trans ((parallel h i j).trans (mul_comm _ _))

/-- Characterization in unscaled coordinates. -/
theorem first_iff (hp : ∀ i, point d v i ≠ 0) (C : Triple K) :
    C ∈ D d v ↔ ∃ t : Fin r → K, ∀ i a, gamma d i (C a) = t i * point d v i a := by
  rw [first_zero]
  constructor
  · intro h
    choose c hc using fun i => scalar (hp i) (h i)
    exact ⟨c,hc⟩
  · rintro ⟨t,ht⟩ i w
    have h (a) : coord d C i a = t i * point d v i a := ht i a
    simp only [volume,h]
    ring

theorem second_iff (B : SecondDomain (r := r) v) :
    B ∈ Z d v ↔ ∀ i a, beta d (B.1 a).val i = B.2 i * point d v i a := by
  change second d v B = 0 ↔ _
  constructor
  · intro h i a
    exact sub_eq_zero.mp (congrFun (congrFun h i) a)
  · intro h
    funext i a
    exact sub_eq_zero.mpr (h i a)

end
end MatrixAlgebras.R017773.TwoConductors
