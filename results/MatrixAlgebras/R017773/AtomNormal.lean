import MatrixAlgebras.R017773.AtomFrames

/-! Each direction of code rank one supplies a full target atom meeting
the original atom. -/
namespace MatrixAlgebras.R017773.AtomProjection
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedStationary MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProjectedWitness
open MatrixAlgebras.R017773.RayDimension Filter Topology
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] {d : SquareAlgorithm K 21}
variable {s : Vec 3 K} (P Q : Setup d s)
open MatrixAlgebras.R017773.AtomGraph
variable {X : Support 21} {B : Mat K} (A : AtomData d B X)
variable {P Q : Setup d A.y} {a t : Vec 3 K}

lemma full_atom (hx : X ∈ parts d 1) (nt : t ≠ 0)
    (ha : a ∈ rays P) (ht : RayTest P a t)
    (line : ∀ i ∈ cell P a, ∀ w, t ⬝ᵥ w = 0 → V d i *ᵥ w = 0) :
    ∃ F ∈ parts d 2, F \ X = cell P a ∧ IsSupport (cycle d) (vecMulVec a t) F := by
  classical
  let F := univ.filter fun i => gamma d i (vecMulVec a t) ≠ 0
  have supp (i) : i ∈ F ↔ gamma d i (vecMulVec a t) ≠ 0 := by simp [F]
  have hs : IsSupport (cycle d) (vecMulVec a t) F := fun i => supp i
  have eq : F \ X = cell P a := by
    ext i
    by_cases hi : i ∈ X
    · have he : i ∉ cell P a := by
        intro hit
        obtain ⟨j,_,_,rfl⟩ := (cell_iff P _ _).mp hit
        exact mem_compl.mp ((complement A P hx) ▸ j.property : j.val ∈ Xᶜ) hi
      simp [hi,he]
    simp only [Finset.mem_sdiff,supp,and_iff_left hi]
    exact ht ⟨i,by rw [complement A P hx]; exact mem_compl.mpr hi⟩
  have nz : vecMulVec a t ≠ 0 := by
    obtain ⟨i,hi,rfl⟩ := (rays_iff P _).mp ha
    intro h
    exact (ht i).mpr ((cell_iff P _ _).mpr ⟨i,hi,rfl,rfl⟩) (by rw [h,map_zero])
  have le : F.card ≤ 3 := by
    apply Line.capacity d le_rfl t nt
    intro i hi w hw
    by_cases h : i ∈ X
    · let k : X := ⟨i,h⟩
      obtain ⟨z,hz⟩ := RayDimension.unit A.y_ne
      have he := congrArg (fun M : Mat K => M *ᵥ w) (contraction d (A.u k) z a t)
      rw [sum_mulVec,sum_eq_single_of_mem i (mem_univ _)] at he
      · rw [smul_mulVec,smul_mulVec,Frame.outer_mulVec,hw,zero_smul,smul_zero] at he
        have he' : wt d (A.u k) z (vecMulVec a t) i ≠ 0 := by
          rw [wt,dual_entry A k k,ite_eq_left rfl,hz,mul_one,one_mul]
          exact (supp i).mp hi
        exact (smul_eq_zero.mp he).resolve_left he'
      intro j _ ne
      rw [smul_mulVec]
      by_cases hj : j ∈ X
      · rw [wt,dual_entry A k ⟨j,hj⟩,ite_eq_right (show k ≠ (⟨j,hj⟩ : X) from
          fun e => ne (congrArg Subtype.val e.symm)),zero_mul,zero_mul,zero_smul]
      by_cases hit : j ∈ F
      · rw [line j (eq ▸ mem_sdiff.mpr ⟨hit,hj⟩) w hw,smul_zero]
      rw [wt,not_ne_iff.mp (mt (supp j).mpr hit),mul_zero,zero_smul]
    exact line i (eq ▸ mem_sdiff.mpr ⟨hi,h⟩) w hw
  exact ⟨F,(mem_parts d 2 F).mpr ⟨le_antisymm le (slice_weight _ _ _ hs nz),_,hs⟩,eq,hs⟩

lemma ordinary_atom (H : Weak P Q) (hx : X ∈ parts d 1) (hs : IsSupport d B X)
    (clean : Clean P) (ha : a ∈ rays P) (low : rank P a ≤ 1) :
    ∃ F ∈ neighbors X (parts d 2), F \ X = cell P a := by
  obtain ⟨t,nt,ht,seen⟩ := row_of_closed P (H.closed P Q) ha
  obtain ⟨F,hF,eq,supp⟩ := full_atom A hx nt ha ht (ordinary A H hx hs clean ha nt ht seen low)
  obtain ⟨k,hk⟩ := A.detect a (ray_ne ha)
  have inactive : Inactive P a := fun w =>
    ordinary_ker H.transverse (ray_ne ha) nt seen low (read_pure P Q t w)
  have tx : t ⬝ᵥ A.x ≠ 0 := by
    intro h
    obtain ⟨w,hw⟩ := RayDimension.unit nt
    let y := A.y ᵥ* V d k.val
    have nz : y ⬝ᵥ A.x ≠ 0 := by
      have hn := (hs _).mp k.property
      rw [A.test,Frame.eval_row] at hn
      exact hn
    let b := (y ⬝ᵥ w) / (y ⬝ᵥ A.x)
    have hy : y ⬝ᵥ (w - b • A.x) = 0 := by
      rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,show b = _ from rfl,div_mul_cancel₀ _ nz,
        sub_self]
    have he := inactive_row A hx inactive seen k hk _ hy
    simp [dotProduct_sub,dotProduct_smul,hw,h] at he
  have active : gamma d k.val (vecMulVec a t) ≠ 0 :=
    right_ne_zero_of_mul ((scaled_gamma d (A.last k) a t).symm ▸ mul_ne_zero hk tx)
  exact ⟨F,mem_neighbors.mpr ⟨hF,k.val,mem_inter.mpr ⟨k.property,(supp _).mpr active⟩⟩,eq⟩

end
end MatrixAlgebras.R017773.AtomProjection
