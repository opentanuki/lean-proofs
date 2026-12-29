import MatrixAlgebras.R017773.Narrow
import MatrixAlgebras.R017773.PairLines
namespace MatrixAlgebras.R017773.ThreeActive
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
open MatrixAlgebras.R017773.Frontier
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {d : SquareAlgorithm ℂ 21} {v : Vec 3 ℂ} {i j : Fin 21}

structure Stage (d : SquareAlgorithm ℂ 21) (v : Vec 3 ℂ) where
  R : Ready d v
  np : Narrow.Nonplanar d v
  three : Module.finrank ℂ (D d v) = 3
  five : Module.finrank ℂ (E d v) = 5
  A : Triple ℂ
  ha : A ∈ D d v
  full : ∀ C ∈ D d v, support d C ⊆ support d A

namespace Stage
variable (P : Stage d v)
abbrev G := support d P.A

theorem many : 15 ≤ P.G.card := by
  obtain ⟨S,hS,test⟩ := detect d v P.G P.R.generic.1
  have aux : Module.finrank ℂ (D d v) ≤ S.card - 2 := by
    let f := fun u i => (External.gammaForm d i).comp (first_product d v u)
    apply growth (point d v) S f
    · intro u i hi C
      exact (Near.eval_zero d v P.R.nonzero C.property u i).mpr (fun _ => hi)
    intro u hu C h
    have zero := test _ (combine_mem P.R.generic.1 P.R.nonzero C.property
      (P.full _ C.property) u) h
    apply Subtype.ext
    change C.val = 0
    by_contra hn
    apply P.np _ C.property hn
    refine ⟨u,hu,fun i hi => ?_⟩
    apply (combine_eval P.R.nonzero C.property u i hi).mp
    simp [zero,gamma]
  have l := local_bound d v P.G
  rw [P.three,hS] at aux
  omega

include P in
lemma pick_two (i j : Fin 21) :
    ∃ B ∈ D d v, B ≠ 0 ∧ i ∉ support d B ∧ j ∉ support d B := by
  obtain ⟨B,hB,nB,h⟩ := Near.pick d v P.R.nonzero {i,j} (by
    rw [P.three]
    have := card_insert_le i ({j} : Finset (Fin 21))
    simp at this
    omega)
  exact ⟨B,hB,nB,h i (by simp),h j (by simp)⟩

def read (d : SquareAlgorithm ℂ 21) (v : Vec 3 ℂ) (i j : Fin 21) :
    ↥(E d v) →ₗ[ℂ] ℂ × ℂ :=
  ((External.gammaForm d i).prod (External.gammaForm d j)).comp (E d v).subtype

lemma read_surj (hi : i ∈ P.G) (hj : j ∈ P.G)
    (dist : point d v j ∉ ℂ ∙ point d v i) :
    Function.Surjective (read d v i j) := by
  have rev : point d v i ∉ ℂ ∙ point d v j :=
    fun h => dist (Extras.reverse_line (P.R.nonzero i) h)
  obtain ⟨u,uj,ui⟩ := Conductor.dual (P.R.nonzero j) rev
  obtain ⟨w,wi,wj⟩ := Conductor.dual (P.R.nonzero i) dist
  let a (t : Vec 3 ℂ) : ↥(E d v) :=
    ⟨_,combine_mem P.R.generic.1 P.R.nonzero P.ha (subset_univ _) t⟩
  let f := read d v i j
  have h (t) : (f (a t)).1 = 0 ↔ t ⬝ᵥ point d v i = 0 := combine_eval P.R.nonzero P.ha t i hi
  have g (t) : (f (a t)).2 = 0 ↔ t ⬝ᵥ point d v j = 0 := combine_eval P.R.nonzero P.ha t j hj
  have nu : (f (a u)).1 ≠ 0 := mt (h u).mp (by simp [ui])
  have nw : (f (a w)).2 ≠ 0 := mt (g w).mp (by simp [wj])
  rintro ⟨x,y⟩
  refine ⟨(x / (f (a u)).1) • a u + (y / (f (a w)).2) • a w,?_⟩
  change f _ = _
  rw [map_add,map_smul,map_smul]
  apply Prod.ext <;> simp [(g u).mpr uj,(h w).mpr wi,nu,nw]

end Stage
end
end MatrixAlgebras.R017773.ThreeActive

