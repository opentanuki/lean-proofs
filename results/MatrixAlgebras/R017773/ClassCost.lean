import MatrixAlgebras.R017773.ClassSpace

/-! A class of seven labels cannot contain two entire stationary
cells with distinct directions. The two cells supply independent
two-dimensional subspaces of relations among their outputs. -/
namespace MatrixAlgebras.R017773.RayDimension
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedStationary MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProjectedWitness
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] {d : SquareAlgorithm K 21} {s : Vec 3 K}
variable {P : Setup d s}

lemma detect {a : Vec 3 K} (full : Full P) (ha : a ∈ rays P)
    {u : Vec 3 K} (hu : u ⬝ᵥ a ≠ 0) {z : Vec 3 K} (hz : s ⬝ᵥ z = 0)
    (h : ∀ i ∈ cell P a, u ⬝ᵥ point d z i = 0) : z = 0 := by
  obtain ⟨i,hi,rfl⟩ := (rays_iff P _).mp ha
  obtain ⟨C,hc,he⟩ := supported P full ha
  obtain ⟨t,rfl⟩ := shape P (direction_ne P i) hc
  have nt : t ≠ 0 := by
    intro ht
    apply (he i).mpr ((cell_iff P _ _).mpr ⟨i,hi,rfl,rfl⟩)
    rw [ht,vecMulVec_zero,map_zero]
  obtain ⟨j,hj⟩ := nonzero_coord nt
  funext k
  let B := vecMulVec (Pi.single j (1 : K)) (Pi.single k 1)
  have hv := Internal.pair (d := d) (I := univ) (C := vecMulVec (direction P i) t)
    (fun l hl => (hl (mem_univ _)).elim) u z B
  rw [sum_eq_zero] at hv
  · unfold B at hv
    rw [Frame.outer_mulVec _ _ z,single_dotProduct,one_mul,mulVec_smul,Frame.outer_mulVec,
      dotProduct_single_one,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul] at hv
    exact (mul_eq_zero.mp hv.symm).resolve_right (mul_ne_zero hj hu)
  intro l _
  by_cases hl : l ∈ P.J
  · by_cases hn : gammaForm d l (vecMulVec (direction P i) t) = 0
    · exact mul_eq_zero_of_right _ hn
    have hh := h _ ((he ⟨l,hl⟩).mp hn)
    change (u ⬝ᵥ point d z l) * _ * _ = 0
    rw [hh,zero_mul,zero_mul]
  change (u ⬝ᵥ point d z l) * _ * _ = 0
  rw [P.zero _ hl _ hz,dotProduct_zero,zero_mul,zero_mul]

lemma detect_join {a x u v : Vec 3 K} (full : Full P) (ha : a ∈ rays P)
    (hu : u ⬝ᵥ a ≠ 0) (hv : v ⬝ᵥ a = 0)
    (sub : cell P a ⊆ classLabels P x) (z w : Source s)
    (h : ∀ i ∈ classLabels P x, u ⬝ᵥ point d z.val i + v ⬝ᵥ point d w.val i = 0) :
    z = 0 := by
  refine Subtype.ext (detect full ha hu z.property ?_)
  intro i hi
  have hh := h i (sub hi)
  obtain ⟨j,hl,rfl,rfl⟩ := (cell_iff P _ _).mp hi
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (fixed_live P full _ hl _ w.property)
  rw [← hc,dotProduct_smul,hv,smul_zero,add_zero] at hh
  exact hh

lemma separate {i j : P.J} (ne : direction P i ≠ direction P j) :
    ∃ u, u ⬝ᵥ direction P i ≠ 0 ∧ u ⬝ᵥ direction P j = 0 := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp ne
  let u := Pi.single k (1 : K) - direction P j k • P.u
  refine ⟨u,?_,?_⟩
  all_goals
    unfold u
    rw [sub_dotProduct,single_dotProduct,one_mul,smul_dotProduct,ProjectedStationary.norm,smul_eq_mul,mul_one]
  · exact sub_ne_zero.mpr hk
  · exact sub_self _

lemma joined_inj {i j : P.J} (full : Full P) (hi : i ∈ live P)
    (hj : j ∈ live P) (ne : direction P i ≠ direction P j) {x : Vec 3 K}
    (ci : cell P (direction P i) ⊆ classLabels P x)
    (cj : cell P (direction P j) ⊆ classLabels P x) :
    ∃ u v, Function.Injective (joined P x u v) := by
  obtain ⟨u,ui,uj⟩ := separate ne
  obtain ⟨v,vj,vi⟩ := separate ne.symm
  refine ⟨u,v,?_⟩
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro z hz
  have h := joined_zero P x u v z hz
  refine Prod.ext (detect_join full ((rays_iff P _).mpr ⟨i,hi,rfl⟩) ui vi ci z.1 z.2 h) ?_
  apply detect_join full ((rays_iff P _).mpr ⟨j,hj,rfl⟩) vj uj cj z.2 z.1
  exact fun i hi => (add_comm _ _).trans (h i hi)

lemma at_least_eight {X : Support 21} {B : Mat K} (A : AtomData d B X)
    (P : Setup d A.y) (hs : IsSupport d B X) (hx : X ∈ parts d 1)
    {i j : P.J} (full : Full P) (hi : i ∈ live P) (hj : j ∈ live P)
    (ne : direction P i ≠ direction P j) {x : Vec 3 K} (nz : P.rows x ≠ 0)
    (ci : cell P (direction P i) ⊆ classLabels P x)
    (cj : cell P (direction P j) ⊆ classLabels P x) (size : 6 ≤ (classLabels P x).card) :
    8 ≤ (classLabels P x).card := by
  obtain ⟨u,v,inj⟩ := joined_inj full hi hj ne ci cj
  exact (Nat.add_le_add_left (four_word A P hs hx nz size) 4).trans (cost_le P x u v inj)

end
end MatrixAlgebras.R017773.RayDimension
