import MatrixAlgebras.R017773.CubicResidual

/-! The row spaces attached to the four fixed groups in rank-two motion. -/
namespace MatrixAlgebras.R017773.CubicCode
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
open MatrixAlgebras.R017773.Frontier MatrixAlgebras.R017773.Lifting
set_option Elab.async false
noncomputable section
variable {d : SquareAlgorithm ℂ 21} {v : Vec 3 ℂ}

namespace Pair
variable (F : Pair d v)

open Classical in
def cluster (i : Fin 21) : Support 21 := F.still.filter (fun j => F.param i = F.param j)

lemma mem_cluster (i j) : j ∈ F.cluster i ↔ j ∈ F.still ∧ F.param i = F.param j := by
  classical
  exact mem_filter

def VS (d : SquareAlgorithm ℂ 21) (I : Support 21) : Submodule ℂ (Mat ℂ) :=
  Submodule.span ℂ (V d '' (I : Set (Fin 21)))

def RowSpace (d : SquareAlgorithm ℂ 21) (I J : Support 21) (k : Vec 3 ℂ) :
    Submodule ℂ (Vec 3 ℂ) where
  carrier := {s | vecMulVec k s ∈ VS d I ∧ ∀ z, vecMulVec z s ∈ VS d I ⊔ VS d J}
  zero_mem' := by simp
  add_mem' := by
    intro s t hs ht
    exact ⟨by rw [vecMulVec_add]; exact Submodule.add_mem _ hs.1 ht.1,
      fun z => by rw [vecMulVec_add]; exact Submodule.add_mem _ (hs.2 z) (ht.2 z)⟩
  smul_mem' := by
    intro c s hs
    exact ⟨by rw [vecMulVec_smul]; exact Submodule.smul_mem _ _ hs.1,
      fun z => by rw [vecMulVec_smul]; exact Submodule.smul_mem _ _ (hs.2 z)⟩

def GoodRow (i : Fin 21) (s : Vec 3 ℂ) : Prop :=
  ∀ z : Vec 3 ℂ, ∃ Y : Mat ℂ, Y ∈ VS d (F.cluster i) ∧
    (fun b => vecMulVec (point d v i) ((vecMulVec z s - Y) b)) ∈ H d v F.moving

end Pair

end
end MatrixAlgebras.R017773.CubicCode

