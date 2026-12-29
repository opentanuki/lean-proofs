import MatrixAlgebras.R017773.ClassMin
import MatrixAlgebras.R017773.Simultaneous

/-! At equality on five labels their third factors have image in a fixed
plane. The eight labels in this plane then have no shared right kernel
on their first factors. -/
namespace MatrixAlgebras.R017773.RayDimension
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedStationary MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProjectedWitness
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] {d : SquareAlgorithm K 21}
variable {X : Support 21} {B : Mat K}
variable (A : AtomData d B X) (P : Setup d A.y) {x : Vec 3 K}

lemma five_flat (hs : IsSupport d B X) (hx : X ∈ parts d 1) (sep : Separated P)
    (nz : P.rows x ≠ 0) (five : (classLabels P x).card = 5) {r : Vec 3 K}
    (rx : r ⬝ᵥ A.x = 0) (rt : r ⬝ᵥ x = 0) :
    X ∪ classLabels P x ⊆ Frame.labels (cycle (cycle d)) r := by
  intro i hi
  apply Frame.mem_labels.mpr
  intro z
  rw [cycle_U,cycle_V]
  rcases mem_union.mp hi with ix | it
  · have he := A.last ⟨i,ix⟩
    apply mul_left_cancel₀ ((hs i).mp ix)
    rw [mul_zero,← smul_eq_mul,← dotProduct_smul,← smul_mulVec]
    rw [show beta d B i • W d i = _ from he,Frame.outer_mulVec,dotProduct_smul,rx,smul_zero]
  have hz : classCode P x (vecMulVec z r) = 0 := by
    by_contra h
    have h₁ := four_of_probe A P hs hx nz rx rt h
    have h₂ := two_relations P x sep nz
    omega
  rw [← gamma_pair]
  exact congrFun hz ⟨i,it⟩

lemma five_kernel (hs : IsSupport d B X) (hx : X ∈ parts d 1) (sep : Separated P)
    (nz : P.rows x ≠ 0) (five : (classLabels P x).card = 5)
    {z : Vec 3 K} (hz : z ≠ 0) (hy : A.y ⬝ᵥ z = 0)
    (h : ∀ i : P.J, P.rows x i ≠ 0 → point d z i.val = 0) : False := by
  obtain ⟨r,hr,rx,rt⟩ := common_kernel (row A.x) (row x)
  rw [Placement.row_apply,dotProduct_comm] at rx rt
  have f := five_flat A P hs hx sep nz five rx rt
  have zero : ∀ i ∈ X ∪ classLabels P x, V (cycle (cycle d)) i *ᵥ z = 0 := by
    intro i hi
    rw [cycle_V,cycle_W]
    rcases mem_union.mp hi with ix | it
    · rw [A.first ⟨i,ix⟩,Frame.outer_mulVec,hy,zero_smul]
    let j : P.J := ⟨i,class_sub _ it⟩
    exact h j ((class_iff x j).mp it)
  have hd : Disjoint X (classLabels P x) := by
    apply disjoint_left.mpr
    intro i hi hj
    have he := class_sub _ hj
    rw [complement A P hx] at he
    exact mem_compl.mp he hi
  have hle := Simultaneous.seven le_rfl hr hz f zero
  rw [card_union_of_disjoint hd,parts_triple d 1 X hx,five] at hle
  omega

end
end MatrixAlgebras.R017773.RayDimension
