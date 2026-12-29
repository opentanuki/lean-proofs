import MatrixAlgebras.R017773.ClassLift

/-! A stationary row orthogonal to the original test gives a full test
on its cell. There are at most two such triples. -/
namespace MatrixAlgebras.R017773.RayDimension
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedStationary MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProjectedWitness
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] {d : SquareAlgorithm K 21}
variable {X : Support 21} {B : Mat K}
variable (A : AtomData d B X) (P : Setup d A.y) {x : Vec 3 K}
open MatrixAlgebras.R017773.FiveDirections

def RayTest {s : Vec 3 K} (P : Setup d s) (a t : Vec 3 K) : Prop :=
  ∀ i : P.J, gammaForm d i.val (vecMulVec a t) ≠ 0 ↔ i.val ∈ cell P a

lemma ray_row {s : Vec 3 K} {P : Setup d s} {a : Vec 3 K}
    (full : Full P) (ha : a ∈ rays P) : ∃ t, RayTest P a t := by
  obtain ⟨i,_,rfl⟩ := (rays_iff P _).mp ha
  obtain ⟨C,hc,he⟩ := supported P full ha
  obtain ⟨t,rfl⟩ := shape P (direction_ne P i) hc
  exact ⟨t,he⟩

lemma ray_cost (hs : IsSupport d B X) (hx : X ∈ parts d 1)
    {a t : Vec 3 K} (ha : a ∈ rays P) (ht : RayTest P a t) (hz : t ⬝ᵥ A.x = 0) :
    3 ≤ (cell P a).card ∧ ((cell P a).card = 3 → cell P a ∈ Miss d X) := by
  have outside (i) (hi : i ∈ cell P a) : i ∉ X := by
    obtain ⟨j,_,_,rfl⟩ := (cell_iff P _ _).mp hi
    exact mem_compl.mp ((complement A P hx) ▸ j.property : j.val ∈ Xᶜ)
  have supp : IsSupport (cycle d) (vecMulVec a t) (cell P a) := by
    intro i
    change i ∈ cell P a ↔ gamma d i (vecMulVec a t) ≠ 0
    by_cases hi : i ∈ X
    · have he := A.last ⟨i,hi⟩
      have hn : gamma d i (vecMulVec a t) = 0 := by
        rw [gamma_pair]
        apply mul_left_cancel₀ ((hs i).mp hi)
        rw [mul_zero,← smul_eq_mul,← dotProduct_smul,← smul_mulVec,
          show beta d B i • W d i = _ from he,Frame.outer_mulVec,dotProduct_smul,hz,smul_zero]
      simp [hn,show i ∉ cell P a from fun h => outside _ h hi]
    exact (ht ⟨i,by rw [complement A P hx]; exact mem_compl.mpr hi⟩).symm
  obtain ⟨i,hi⟩ := cell_live P ha
  have nz : vecMulVec a t ≠ 0 := by
    intro h
    exact (supp i).mp hi (by rw [h]; simp [beta])
  refine ⟨slice_weight (cycle d) _ _ supp nz,fun h =>
    mem_sdiff.mpr ⟨(mem_parts d 2 _).mpr ⟨h,_,supp⟩,?_⟩⟩
  intro hit
  obtain ⟨j,hj⟩ := (AtomGraph.mem_neighbors.mp hit).2
  exact outside _ (mem_inter.mp hj).2 (mem_inter.mp hj).1

lemma ray_diff {s : Vec 3 K} {P : Setup d s} {a b : Vec 3 K}
    (ha : a ∈ rays P) (hb : b ∈ rays P) (ne : a ≠ b) : b ∉ K ∙ a := by
  obtain ⟨i,_,rfl⟩ := (rays_iff P _).mp ha
  obtain ⟨j,_,rfl⟩ := (rays_iff P _).mp hb
  obtain ⟨u,hj,hi⟩ := separate ne.symm
  intro h
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp h
  exact hj (by rw [← hc,dotProduct_smul,hi,smul_zero])

lemma ray_ne {s : Vec 3 K} {P : Setup d s} {a : Vec 3 K} (ha : a ∈ rays P) : a ≠ 0 := by
  obtain ⟨i,_,rfl⟩ := (rays_iff P _).mp ha
  exact direction_ne P i

variable {P Q : Setup d A.y} {T : Two P Q} {c : Vec 3 K}

lemma elsewhere (sep : Separated P) (full : Full P)
    (ind : LinearIndependent K (fun i : rest P => W d i.val))
    (hc : c ∈ rays P) (lc : T.l ⬝ᵥ c = 0) (rc : T.r ⬝ᵥ c = 0)
    {a : Vec 3 K} (ha : a ∈ rays P) (ne : c ≠ a) :
    T.l ⬝ᵥ a ≠ 0 ∨ T.r ⬝ᵥ a ≠ 0 := by
  by_contra! h
  obtain ⟨i,hi,_,_,ni,_,_⟩ := twice sep ind _ T.left.nz
  obtain ⟨li,ri⟩ := forbidden T.left full hi ni
  obtain ⟨b,e,he⟩ := plane_span T.nl (ray_ne hc) (ray_diff hc ha ne) lc h.1 li
  exact ri (by rw [he,dotProduct_add,dotProduct_smul,dotProduct_smul,rc,h.2,
    smul_zero,smul_zero,add_zero])

lemma Link.off_line (H : Link T) (hs : IsSupport d B X) (hx : X ∈ parts d 1)
    (sep : Separated P) (full : Full P)
    (ind : LinearIndependent K (fun i : rest P => W d i.val))
    (hc : c ∈ rays P) (size : (cell P c).card = 2)
    (lc : T.l ⬝ᵥ c = 0) (rc : T.r ⬝ᵥ c = 0)
    (many : 5 ≤ (rays P).card) (total : (live P).card ≤ 14) : H.w ∉ K ∙ A.x := by
  classical
  intro h
  obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp h
  have nk : k ≠ 0 := fun h => H.nz (by rw [← show k • A.x = H.D *ᵥ Q.v from hk,h,zero_smul])
  let S := (groups P).erase (cell P c)
  have cg : cell P c ∈ groups P := mem_image_of_mem _ hc
  have bound (g) (hg : g ∈ S) : 4 ≤ g.card + if g ∈ Miss d X then 1 else 0 := by
    obtain ⟨ng,hg'⟩ := mem_erase.mp hg
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hg'
    have ne : c ≠ a := fun h => ng (congrArg _ h.symm)
    obtain ⟨t,ht⟩ := ray_row full ha
    have killed : t ⬝ᵥ H.w = 0 := by
      rcases elsewhere A sep full ind hc lc rc ha ne with la | ra
      · exact H.flip.kill full la (fun i => (ht i).mp)
      exact H.kill full ra (fun i => (ht i).mp)
    rw [← hk,dotProduct_smul,smul_eq_mul] at killed
    obtain ⟨le,eq⟩ := ray_cost A P hs hx ha ht ((mul_eq_zero.mp killed).resolve_left nk)
    split
    · omega
    · rename_i miss
      have := mt eq miss
      omega
  have he := sum_le_sum bound
  rw [sum_const,smul_eq_mul,sum_add_distrib,← card_filter] at he
  have hs' : S.card = (rays P).card - 1 := by
    unfold S
    rw [card_erase_of_mem cg,group_count]
  have ht : (∑ g ∈ S, g.card) + (cell P c).card = (live P).card :=
    (sum_erase_add (s := groups P) (fun g => g.card) cg).trans (group_total P)
  obtain ⟨E⟩ := FrameMap.atoms d
  have h₂ := atMostTwo E A.x_ne (Miss d X) sdiff_subset
    (fun F => (perpendicular A hs E F).mp)
  have h₃ : S.card * 4 ≤ (∑ g ∈ S, g.card) + (Miss d X).card :=
    he.trans (Nat.add_le_add_left (card_le_card fun _ hg => (mem_filter.mp hg).2) _)
  omega

end
end MatrixAlgebras.R017773.RayDimension
