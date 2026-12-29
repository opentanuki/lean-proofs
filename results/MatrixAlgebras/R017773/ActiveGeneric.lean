import MatrixAlgebras.R017773.ActiveInterpolation
import MatrixAlgebras.R017773.MovingGeneric

/-! Finite genericity for a row plane determined by the fixed
groups. At two probe labels the balanced sums use only the original
matrices and the finite choices of subsets. -/
namespace MatrixAlgebras.R017773.CubicCode
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
open MatrixAlgebras.R017773.Frontier MatrixAlgebras.R017773.Lifting
set_option Elab.async false
noncomputable section
variable {d : SquareAlgorithm ℂ 21} {v : Vec 3 ℂ}

namespace Pair
variable (F : Pair d v)

open MatrixAlgebras.R017773.Moving

abbrev Label := Fin 21
abbrev Column := Vec 3 ℂ

def pick (M : Submodule ℂ Column) : Column := by
  classical
  exact if h : M ≠ ⊥ then (Submodule.exists_mem_ne_zero_of_ne_bot h).choose else 0

lemma picked {M : Submodule ℂ Column} {x} (hx : x ∈ M) (nx : x ≠ 0) :
    pick M ∈ M ∧ pick M ≠ 0 := by
  have ne : M ≠ ⊥ := by
    intro e
    rw [e,Submodule.mem_bot] at hx
    exact nx hx
  rw [pick,dite_eq_left ne]
  exact (Submodule.exists_mem_ne_zero_of_ne_bot ne).choose_spec

def kLine (d : SquareAlgorithm ℂ 21) (J : Support 21) : Submodule ℂ Column :=
  ⨅ i ∈ J, (U d i).mulVecLin.ker

def vector (d : SquareAlgorithm ℂ 21) (J : Support 21) := pick (kLine d J)

lemma vector_ne {J : Support 21} {k : Column} (nk : k ≠ 0)
    (kill : ∀ i ∈ J, point d k i = 0) :
    vector d J ≠ 0 ∧ ∀ i ∈ J, point d (vector d J) i = 0 := by
  have inside : k ∈ kLine d J := by
    simp only [kLine,Submodule.mem_iInf]
    exact kill
  obtain ⟨h,n⟩ := picked inside nk
  simp only [kLine,Submodule.mem_iInf] at h
  exact ⟨n,h⟩

def canonical (d : SquareAlgorithm ℂ 21) (I J : Support 21) (t : Label) : Mat ℂ :=
  vecMulVec (pick (U d t).mulVecLin.range) (pick (RowSpace d I J (vector d J)))

def ratio (d : SquareAlgorithm ℂ 21) (I J : Support 21) (t i : Label) : ℂ :=
  gamma d i (canonical d I J t) / gamma d t (canonical d I J t)

def balance (d : SquareAlgorithm ℂ 21) (S J : Support 21) (g : Label → Support 21)
    (i : Label) : (Label → Column) →ₗ[ℂ] Column where
  toFun x := ∑ t ∈ S, ratio d (g t) J t i • x t
  map_add' x y := by simp [smul_add,sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply,RingHom.id_apply,smul_sum]
    exact sum_congr rfl fun _ _ => smul_comm _ _ _

def locus (d : SquareAlgorithm ℂ 21) (S J : Support 21) (g : Label → Support 21)
    (i j : Label) : Submodule ℂ Column where
  carrier := {z | ∃ x : Label → Column, (∀ t ∈ S, x t ∈ (U d t).mulVecLin.range) ∧
    balance d S J g i x = 0 ∧ balance d S J g j x = point d z j}
  zero_mem' := ⟨0,fun _ _ => Submodule.zero_mem _,map_zero _,
    by rw [map_zero,point,mulVec_zero]⟩
  add_mem' := by
    rintro z w ⟨x,hx,xi,xj⟩ ⟨y,hy,yi,yj⟩
    refine ⟨x+y,fun t ht => Submodule.add_mem _ (hx t ht) (hy t ht),?_,?_⟩
    · rw [map_add,xi,yi,add_zero]
    · rw [map_add,xj,yj,point,point,point,mulVec_add]
  smul_mem' := by
    rintro c z ⟨x,hx,xi,xj⟩
    refine ⟨c • x,fun t ht => Submodule.smul_mem _ _ (hx t ht),?_,?_⟩
    · rw [map_smul,xi,smul_zero]
    · rw [map_smul,xj,point,point,mulVec_smul]

def Custom (d : SquareAlgorithm ℂ 21) (v : Column) : Prop :=
  ∀ (S J : Support 21) (g : Label → Support 21) (i j : Label),
    v ∈ locus d S J g i j → locus d S J g i j = ⊤

theorem custom_often (d : SquareAlgorithm ℂ 21) : Often (Custom d) := by
  classical
  unfold Custom
  apply often_all
  intro S
  apply often_all
  intro J
  apply often_all
  intro g
  apply often_all
  intro i
  apply often_all
  intro j
  let L := locus d S J g i j
  by_cases h : L = ⊤
  · exact fun O op ne => ⟨O,op,ne,Set.Subset.rfl,fun _ _ _ => h⟩
  exact (often_out L h).mono fun _ hv hl => (hv hl).elim

end Pair

end
end MatrixAlgebras.R017773.CubicCode

