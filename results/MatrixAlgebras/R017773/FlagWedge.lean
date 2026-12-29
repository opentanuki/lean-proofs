import MatrixAlgebras.R017773.FlagNine
namespace MatrixAlgebras.R017773.Flags
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProductGrowth MatrixAlgebras.R017773.Joint
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {K : Type*} [Field K] {d : SquareAlgorithm K 21}
variable {v f z g : Vec 3 K}

/-- All products of projected first columns and second inputs killing v. -/
def mixed (d : SquareAlgorithm K 21) (v : Vec 3 K) :
    (Fin 3 → ↥(evaluate v).ker) →ₗ[K] (Fin 21 → K) where
  toFun B i := ∑ a, point d v i a * sample d v i (B a)
  map_add' B C := by funext i; simp [mul_add,sum_add_distrib]
  map_smul' t B := by
    funext i
    simp only [Pi.smul_apply,map_smul,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun a _ => mul_left_comm _ _ _

lemma subset (d : SquareAlgorithm K 21) (h : f ⬝ᵥ v = 0) :
    (pair d v f).range ≤ (mixed d v).range := by
  rintro _ ⟨T,rfl⟩
  let B : Fin 3 → ↥(evaluate v).ker := fun a => ⟨vecMulVec (T a) f, by
    change vecMulVec (T a) f *ᵥ v = 0
    rw [Frame.outer_mulVec,h,zero_smul]⟩
  refine ⟨B,?_⟩
  funext i
  change (∑ a, point d v i a * beta d (vecMulVec (T a) f) i) =
      ∑ a, point d v i a * (T a ⬝ᵥ point (rev d) f i)
  exact sum_congr rfl fun a _ => by
    rw [Conductor.eval_outer,dotProduct_comm]
    simp only [point,first_rev,mulVec_transpose]

abbrev Three (d : SquareAlgorithm K 21) (v : Vec 3 K) := Fin 3 → ↥(Z d v)

def wedge (d : SquareAlgorithm K 21) (v : Vec 3 K) :
    Three d v →ₗ[K] (Fin 3 → ↥(evaluate v).ker) where
  toFun B := ![(B 1).val.1 2 - (B 2).val.1 1,(B 2).val.1 0 - (B 0).val.1 2,
    (B 0).val.1 1 - (B 1).val.1 0]
  map_add' B C := by
    funext i
    fin_cases i <;> simp <;> abel
  map_smul' t B := by
    funext i
    fin_cases i <;> simp [smul_sub]

lemma relations : (wedge d v).range ≤ (mixed d v).ker := by
  rintro _ ⟨B,rfl⟩
  have eq (a i j) : sample d v i ((B j).val.1 a) = (B j).val.2 i * point d v i a :=
    (second_iff d v _).mp (B j).property i a
  rw [LinearMap.mem_ker]
  funext i
  simp [mixed,wedge,Fin.sum_univ_succ,eq]
  ring

lemma symmetric {B : Three d v} (h : wedge d v B = 0) (a b : Fin 3) :
    (B a).val.1 b = (B b).val.1 a := by
  have h0 : (B 1).val.1 2 = (B 2).val.1 1 := sub_eq_zero.mp (congrFun h 0)
  have h1 : (B 2).val.1 0 = (B 0).val.1 2 := sub_eq_zero.mp (congrFun h 1)
  have h2 : (B 0).val.1 1 = (B 1).val.1 0 := sub_eq_zero.mp (congrFun h 2)
  fin_cases a <;> fin_cases b <;> simp [h0,h1,h2]

def Asymmetric (d : SquareAlgorithm K 21) (v : Vec 3 K) : Prop :=
  ∀ B : Three d v, (∀ a b, (B a).val.1 b = (B b).val.1 a) → B = 0

lemma pi_rank (K L : Type*) [Field K] [AddCommGroup L] [Module K L] [Module.Finite K L] :
    Module.finrank K (Fin 3 → L) = 3 * Module.finrank K L := by
  rw [Module.finrank_pi_fintype]
  simp

lemma upper (D : Direction d v) (no : Asymmetric d v) :
    Module.finrank K (mixed d v).range ≤ 9 := by
  have empty : (wedge d v).ker = ⊥ :=
    LinearMap.ker_eq_bot'.mpr fun B hb => no B (symmetric hb)
  have eq := LinearMap.finrank_le_finrank_of_injective (show Function.Injective (wedge d v).rangeRestrict from
    fun x y h => (LinearMap.ker_eq_bot.mp empty) (congrArg Subtype.val h))
  have h := (mixed d v).finrank_range_add_finrank_ker
  have le := Submodule.finrank_mono (relations (d := d) (v := v))
  have eq1 := pi_rank K ↥(Z d v)
  have eq2 := pi_rank K ↥(evaluate v).ker
  rw [six v D.nv] at eq2
  unfold Three at eq
  rw [eq1] at eq
  rw [eq2] at h
  have := D.three
  omega

theorem mixed_eq [IsAlgClosed K] (D : Direction d v) (E : Direction (rev d) f)
    (h : f ⬝ᵥ v = 0) (no : Asymmetric d v) :
    (mixed d v).range = (pair d v f).range := by
  obtain ⟨z,g,H⟩ := exists_flag D.nv E.nv h
  exact (Submodule.eq_of_le_of_finrank_le (subset d h)
    ((upper D no).trans (nine D E H).ge)).symm

end
end MatrixAlgebras.R017773.Flags
