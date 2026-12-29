import MatrixAlgebras.R017773.LineGeneric

/-!
The next exterior relation. If the product space of the row code has
dimension three in the four-label case, the kernel of the exterior map
must account for all but at most one dimension of the second conductor.
-/
namespace MatrixAlgebras.R017773.Line.Setup
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.External
noncomputable section
set_option synthInstance.maxSize 512
variable {K : Type*} [Field K] {r : ℕ} {d : SquareAlgorithm K r}
variable {s : Vec 3 K} (P : Setup d s)

abbrev Cubes := Fin 3 → ↥P.Z

def wedge : P.Cubes →ₗ[K] (Fin 3 → ↥P.B) where
  toFun z := ![(z 1).val.1 2 - (z 2).val.1 1,
    (z 2).val.1 0 - (z 0).val.1 2,(z 0).val.1 1 - (z 1).val.1 0]
  map_add' z w := by
    funext a
    obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := (by decide : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2) a
    all_goals simp; abel
  map_smul' c z := by
    funext a
    obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := (by decide : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2) a
    all_goals simp [smul_sub]

abbrev T := P.wedge.ker

lemma wedge_le : P.wedge.range ≤ (P.product P.B).ker := by
  rintro _ ⟨z,rfl⟩
  change P.product P.B (P.wedge z) = 0
  funext i
  simp [product,wedge,Fin.sum_univ_succ,P.z_apply]
  ring

theorem wedge_bound :
    Module.finrank K P.H + 3 * Module.finrank K P.Z ≤
      3 * Module.finrank K P.B + Module.finrank K P.T := by
  let _ : Module.Free K ↥P.Z := Module.Free.of_basis (Module.Basis.ofVectorSpace K ↥P.Z)
  have h := Submodule.finrank_mono P.wedge_le
  have he := (P.product P.B).finrank_range_add_finrank_ker
  have hw := LinearMap.finrank_range_add_finrank_ker (K := K) (V := P.Cubes) (V₂ := Fin 3 → ↥P.B) P.wedge
  have h₁ : Module.finrank K (Fin 3 → ↥P.B) = 3 * Module.finrank K P.B := by
    rw [Module.finrank_pi_fintype]; simp
  have h₂ : Module.finrank K P.Cubes = 3 * Module.finrank K P.Z := by
    rw [Module.finrank_pi_fintype]; simp
  rw [h₁] at he
  rw [h₂] at hw
  unfold H T
  omega

lemma wedge_zero (z : ↥P.T) (a b : Fin 3) :
    (z.val a).val.1 b = (z.val b).val.1 a := by
  have h : P.wedge z.val = 0 := z.property
  have h₀ := sub_eq_zero.mp (show (z.val 1).val.1 2 - (z.val 2).val.1 1 = 0 from congrFun h 0)
  have h₁ := sub_eq_zero.mp (show (z.val 2).val.1 0 - (z.val 0).val.1 2 = 0 from congrFun h 1)
  have h₂ := sub_eq_zero.mp (show (z.val 0).val.1 1 - (z.val 1).val.1 0 = 0 from congrFun h 2)
  obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := (by decide : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2) a
  all_goals obtain rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 := (by decide : ∀ b : Fin 3, b = 0 ∨ b = 1 ∨ b = 2) b
  all_goals first | rfl | assumption | symm; assumption

def combine (l : Vec 3 K) : ↥P.T →ₗ[K] ↥P.Z where
  toFun z := ∑ a, l a • z.val a
  map_add' z w := by simp [smul_add,sum_add_distrib]
  map_smul' c z := by
    simp only [Submodule.coe_smul,Pi.smul_apply,RingHom.id_apply,smul_sum]
    exact sum_congr rfl fun _ _ => smul_comm _ _ _

lemma combine_eq (l : Vec 3 K) (z : ↥P.T) (i : P.J) (a : Fin 3) :
    (P.combine l z).val.2 i * point d P.v i.val a =
    (z.val a).val.2 i * (l ⬝ᵥ point d P.v i.val) := by
  rw [← P.z_apply]
  simp only [combine,LinearMap.coe_mk,AddHom.coe_mk,Submodule.coe_sum,Prod.fst_sum,
    Finset.sum_apply,Submodule.coe_smul,Prod.smul_fst,Pi.smul_apply,smul_eq_mul,
    dotProduct,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [P.wedge_zero z j a,P.z_apply]
  ring


def proj (i : P.J) : ↥P.Z →ₗ[K] K where
  toFun z := z.val.2 i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def read (i : P.J) : ↥P.T →ₗ[K] K := (P.proj i).comp (P.combine P.u)

lemma read_eq (z : ↥P.T) (i : P.J) (a : Fin 3) :
    P.read i z * point d P.v i.val a =
      (z.val a).val.2 i * (P.u ⬝ᵥ point d P.v i.val) :=
  P.combine_eq _ _ _ _

lemma read_zero (z : ↥P.T) (i : P.J) (h : P.read i z = 0) (a : Fin 3) :
    (z.val a).val.2 i = 0 := by
  have he := P.read_eq z i a
  rw [h,zero_mul] at he
  exact (mul_eq_zero.mp he.symm).resolve_right (P.generic i.val i.property)

lemma read_detect (z : ↥P.T) (h : ∀ i ∈ univ, P.read i z = 0) : z = 0 := by
  apply Subtype.ext
  funext a
  exact P.z_zero _ (fun i => P.read_zero z i (h i (mem_univ _)) a)

lemma saturated_wedge (size : r ≤ 21) (h : P.J.card ≤ 17) (hg : 3 ≤ Module.finrank K P.G) :
    2 ≤ Module.finrank K P.T ∧ Module.finrank K P.Z ≤ Module.finrank K P.T + 1 := by
  obtain ⟨hr,he,_,_,_⟩ := P.seventeen size h
  have h₁ := P.conductors
  have h₂ := P.shrink
  have h₃ := P.physical
  have h₄ := P.h_dim
  have h₅ := P.b_large
  have h₆ : P.J.card + P.Jᶜ.card = r := by simp
  have hw := P.wedge_bound
  omega

/-- For a given exterior relation, contract its first index with an arbitrary row. -/
def evaluateRel (z : ↥P.T) : Vec 3 K →ₗ[K] ↥P.Z where
  toFun l := P.combine l z
  map_add' l k := by simp [combine,add_smul,sum_add_distrib]
  map_smul' t l := by simp [combine,smul_sum,mul_smul]

def projectSet (A : Finset ↥P.J) : ↥P.Z →ₗ[K] (↥A → K) :=
  LinearMap.pi fun i : A => P.proj i.val

lemma relation_support (z : ↥P.T) (A : Finset ↥P.J) (h : ∀ i ∈ A, P.read i z = 0) :
    (P.evaluateRel z).range ≤ (P.projectSet A).ker := by
  rintro _ ⟨l,rfl⟩
  change P.projectSet A (P.evaluateRel z l) = 0
  funext i
  change (P.combine l z).val.2 i.val = 0
  obtain ⟨a,ha⟩ := nonzero_coord (P.active _ i.val.property)
  have he := P.combine_eq l z i.val a
  rw [P.read_zero z i.val (h _ i.property) a,zero_mul] at he
  exact (mul_eq_zero.mp he).resolve_right ha

end
end MatrixAlgebras.R017773.Line.Setup

