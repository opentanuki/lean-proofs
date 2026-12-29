import MatrixAlgebras.R017773.FlagLocal
namespace MatrixAlgebras.R017773.Flags
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProductGrowth MatrixAlgebras.R017773.Joint
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K] {d : SquareAlgorithm K 21}
variable {v f z g : Vec 3 K}

open MatrixAlgebras.R017773.Quadrics MatrixAlgebras.R017773.SecondRelation

open Filter Topology

omit [CompleteSpace K] [CharZero K] in
lemma second_difference (d : SquareAlgorithm K 21) (w x s : Vec 3 K)
    (T : Mat K) (t : K) :
    pair d (w + (2 * t) • x) ((w + (2 * t) • x) ⨯₃ s) T -
      (2 : K) • pair d (w + t • x) ((w + t • x) ⨯₃ s) T + pair d w (w ⨯₃ s) T =
      (2 * t^2) • pair d x (x ⨯₃ s) T := by
  funext i
  simp only [pair,LinearMap.coe_mk,AddHom.coe_mk,Pi.sub_apply,Pi.smul_apply,
    Pi.add_apply,point,mulVec_add,mulVec_smul,map_add,LinearMap.add_apply,map_smul,
    LinearMap.smul_apply,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
    smul_eq_mul]
  ring

omit [CompleteSpace K] in
lemma extend (d : SquareAlgorithm K 21) {w : Vec 3 K} {L : Submodule K (Fin 21 → K)}
    (h : ∀ᶠ y in 𝓝 w, ∀ f : Vec 3 K, f ⬝ᵥ y = 0 → (pair d y f).range ≤ L)
    (x f : Vec 3 K) (fx : f ⬝ᵥ x = 0) (T : Mat K) :
    pair d x f T ∈ L := by
  by_cases nx : x = 0
  · have z : pair d x f T = 0 := by funext i; simp [pair,point,nx]
    exact z.symm ▸ L.zero_mem
  obtain ⟨s,rfl⟩ := cross_of_orthogonal nx fx
  have ev : ∀ᶠ y in 𝓝 w, pair d y (y ⨯₃ s) T ∈ L :=
    h.mono fun y hy => hy _ ((dotProduct_comm _ _).trans (dot_self_cross _ _)) ⟨T,rfl⟩
  have path (k : K) : ∀ᶠ t in 𝓝 (0 : K),
      pair d (w + (k * t) • x) ((w + (k * t) • x) ⨯₃ s) T ∈ L := by
    have ct : Continuous fun t : K => w + (k * t) • x := by fun_prop
    have hh : Tendsto (fun t : K => w + (k * t) • x) (𝓝 0) (𝓝 w) := by simpa using ct.tendsto 0
    exact hh.eventually ev
  have nz : ∀ᶠ t in 𝓝[≠] (0 : K), t ≠ 0 := self_mem_nhdsWithin
  obtain ⟨t,⟨h₁,h₂⟩,nt⟩ := (((path 1).and (path 2)).filter_mono nhdsWithin_le_nhds |>.and nz).exists
  rw [one_mul] at h₁
  have hm := L.add_mem (L.sub_mem h₂ (L.smul_mem (2 : K) h₁)) ev.self_of_nhds
  rw [second_difference] at hm
  have non : 2 * t^2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ nt)
  exact (L.smul_mem_iff non).mp hm

end
end MatrixAlgebras.R017773.Flags

