import MatrixAlgebras.R017773.ClassRays

/-! In the plane containing the pair, all three stationary rows
would vanish on the same nonzero vector if the pair were off the
intersection. Their restrictions to the five-class output plane
would then be proportional, contradicting their disjoint supports. -/
namespace MatrixAlgebras.R017773.RayDimension
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedStationary MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProjectedWitness
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] {d : SquareAlgorithm K 21}
variable {X : Support 21} {B : Mat K}
variable (A : AtomData d B X) (P : Setup d A.y) {x : Vec 3 K}

lemma parallel {s t r w y v : Vec 3 K} (hr : r ≠ 0) (nw : w ≠ 0)
    (rw : r ⬝ᵥ w = 0) (ry : r ⬝ᵥ y = 0) (rv : r ⬝ᵥ v = 0)
    (sw : s ⬝ᵥ w = 0) (tw : t ⬝ᵥ w = 0)
    (sy : s ⬝ᵥ y ≠ 0) (sv : s ⬝ᵥ v = 0) : t ⬝ᵥ v = 0 := by
  have ne : y ∉ K ∙ w := by
    intro h
    obtain ⟨k,rfl⟩ := Submodule.mem_span_singleton.mp h
    exact sy (by rw [dotProduct_smul,sw,smul_zero])
  obtain ⟨a,b,h⟩ := plane_span hr nw ne rw ry rv
  rw [h,dotProduct_add,dotProduct_smul,dotProduct_smul,sw,smul_zero,zero_add,
    smul_eq_mul] at sv
  rw [h,(mul_eq_zero.mp sv).resolve_right sy,zero_smul,add_zero,dotProduct_smul,tw,smul_zero]

variable {P Q : Setup d A.y} {T : Two P Q} {c : Vec 3 K}

lemma Link.intersection (H : Link T) (hs : IsSupport d B X) (hx : X ∈ parts d 1)
    (sep : Separated P) (full : Full P)
    (ind : LinearIndependent K (fun i : rest P => W d i.val))
    (hc : c ∈ rays P) (size : (cell P c).card = 2)
    (lc : T.l ⬝ᵥ c = 0) (five : (classLabels P T.left.v).card = 5) : T.r ⬝ᵥ c = 0 := by
  by_contra rc
  obtain ⟨i,hi,j,hj,ni,nj,ne⟩ := twice sep ind _ T.left.nz
  let a := direction P i
  let b := direction P j
  have ha : a ∈ rays P := (rays_iff P _).mpr ⟨i,hi,rfl⟩
  have hb : b ∈ rays P := (rays_iff P _).mpr ⟨j,hj,rfl⟩
  obtain ⟨la,ra⟩ := forbidden T.left full hi ni
  obtain ⟨lb,rb⟩ := forbidden T.left full hj nj
  obtain ⟨s,hs'⟩ := ray_row full ha
  obtain ⟨t,ht⟩ := ray_row full hb
  obtain ⟨u,hu⟩ := ray_row full hc
  have ux : u ⬝ᵥ A.x ≠ 0 := by
    intro h
    have le := (ray_cost A P hs hx hc hu h).1
    omega
  have sw := H.kill full ra (fun k => (hs' k).mp)
  have tw := H.kill full rb (fun k => (ht k).mp)
  have uw := H.kill full rc (fun k => (hu k).mp)
  obtain ⟨r,hr,rx,rt⟩ := common_kernel (row A.x) (row T.left.v)
  rw [Placement.row_apply,dotProduct_comm] at rx rt
  have rw' : r ⬝ᵥ H.w = 0 := by
    obtain ⟨k,m,h⟩ := H.in_plane A hs hx sep five
    rw [h,dotProduct_add,dotProduct_smul,dotProduct_smul,rx,rt,smul_zero,smul_zero,add_zero]
  have flat (k : P.J) (hk : P.rows T.left.v k ≠ 0) (v) : r ⬝ᵥ (W d k.val *ᵥ v) = 0 := by
    have mem := five_flat A P hs hx sep T.left.nz five rx rt (mem_union_right X
      ((class_iff _ k).mpr hk))
    simpa only [cycle_U,cycle_V] using (Frame.mem_labels.mp mem) v
  have ia : i.val ∈ cell P a := (cell_iff P _ _).mpr ⟨i,hi,rfl,rfl⟩
  have jb : j.val ∈ cell P b := (cell_iff P _ _).mpr ⟨j,hj,rfl,rfl⟩
  have sa : s ⬝ᵥ (W d i.val *ᵥ a) ≠ 0 := by
    rw [← gamma_pair]
    exact (hs' i).mpr ia
  have tb : t ⬝ᵥ (W d j.val *ᵥ b) ≠ 0 := by
    rw [← gamma_pair]
    exact (ht j).mpr jb
  have ib : t ⬝ᵥ (W d i.val *ᵥ b) = 0 := by
    rw [← gamma_pair]
    exact not_ne_iff.mp (fun h => ne (common P ia ((ht i).mp h)))
  have ic : u ⬝ᵥ (W d i.val *ᵥ c) = 0 := by
    rw [← gamma_pair]
    exact not_ne_iff.mp (fun h => disjoint_left.mp (away_pair A P hx full hc size _)
      ((hu i).mp h) ((class_iff _ i).mpr ni))
  have ua : u ⬝ᵥ (W d i.val *ᵥ a) ≠ 0 :=
    fun h => sa (parallel hr H.nz rw' rx (flat i ni a) uw sw ux h)
  have ub := parallel hr H.nz rw' (flat j nj b) (flat i ni b) tw uw tb ib
  obtain ⟨k,m,h⟩ := plane_span T.nl (ray_ne ha) (ray_diff ha hb ne) la lb lc
  change c = k • a + m • b at h
  rw [h,mulVec_add,mulVec_smul,mulVec_smul,dotProduct_add,dotProduct_smul,dotProduct_smul,
    ub,smul_zero,add_zero,smul_eq_mul] at ic
  rw [(mul_eq_zero.mp ic).resolve_right ua,zero_smul,zero_add] at h
  have bc : b ≠ c := fun e => disjoint_left.mp (away_pair A P hx full hc size _)
    (e ▸ jb) ((class_iff _ j).mpr nj)
  exact ray_diff hb hc bc (Submodule.mem_span_singleton.mpr ⟨m,h.symm⟩)

end
end MatrixAlgebras.R017773.RayDimension
