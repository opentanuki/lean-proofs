import MatrixAlgebras.R017773.FlagPlane
namespace MatrixAlgebras.R017773.Flags
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProductGrowth MatrixAlgebras.R017773.Joint
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K] {d : SquareAlgorithm K 21}
variable {v f z g : Vec 3 K}

open MatrixAlgebras.R017773.Quadrics MatrixAlgebras.R017773.SecondRelation

omit [CompleteSpace K] [CharZero K] in
lemma live (D : Direction d v) {B : ↥(Z d v)} (hb : B ≠ 0) :
    ∃ i, B.val.2 i ≠ 0 := by
  by_contra! all
  exact hb (second_zero d v D.cov D.nz D.nv B (fun i => by rw [all,zero_mul]))

lemma active (D : Direction d v) (E : Direction (rev d) f) (fv : f ⬝ᵥ v = 0)
    (hs : Stable d v) (i : Fin 21) : ∃ B : ↥(Z d v), B.val.2 i ≠ 0 := by
  by_contra! none
  have large := D.three
  obtain ⟨P,hp,_⟩ := ZThree.vanishing d v ∅ (by simp; omega)
  obtain ⟨j,hj⟩ := live D hp
  obtain ⟨B,hb,z⟩ := ZThree.vanishing d v {j} (by simp; omega)
  obtain ⟨l,hl⟩ := live D hb
  obtain ⟨C,hc,w⟩ := ZThree.vanishing d v {j,l} (by
    have := card_insert_le j ({l} : Finset (Fin 21))
    simp only [card_singleton] at this
    omega)
  have cost := ZThree.pencil d v B C hs D.nz D.cov hc hl (w l (by simp))
  let L := (ZThree.product d v B C).range
  have vanish {k} (b : B.val.2 k = 0) (c : C.val.2 k = 0) :
      L ≤ (sample d v k).ker := by
    rintro _ ⟨⟨x,y⟩,rfl⟩
    change sample d v k (second_product d v x B - second_product d v y C) = 0
    rw [map_sub,second_eval,second_eval,b,c,zero_mul,zero_mul,sub_self]
  have proper : (sample d v i).ker ≠ ⊤ := by
    intro h
    obtain ⟨a,ha⟩ := nonzero_coord (E.nz i)
    let T : ↥(evaluate v).ker := ⟨vecMulVec (Pi.single a 1) f,by
      change vecMulVec (Pi.single a 1) f *ᵥ v = 0
      rw [Frame.outer_mulVec,fv,zero_smul]⟩
    have zero : T ∈ (sample d v i).ker := by rw [h]; exact Submodule.mem_top
    change beta d (vecMulVec (Pi.single a 1) f) i = 0 at zero
    rw [Conductor.eval_outer,dotProduct_single_one] at zero
    apply ha
    simpa only [point,first_rev,mulVec_transpose] using zero
  have small := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr proper)
  rw [finrank_top,six v D.nv] at small
  have eq : L = (sample d v i).ker :=
    Submodule.eq_of_le_of_finrank_le (vanish (none B) (none C)) ((Nat.le_of_lt_succ small).trans cost)
  obtain ⟨a,ha⟩ := nonzero_coord (D.nz j)
  have mem : second_product d v (Pi.single a 1) P ∈ L := by
    rw [eq,LinearMap.mem_ker,second_eval,none,zero_mul]
  have h := LinearMap.mem_ker.mp (vanish (z j (by simp)) (w j (by simp)) mem)
  rw [second_eval,single_dotProduct,one_mul] at h
  exact mul_ne_zero hj ha h

end
end MatrixAlgebras.R017773.Flags
