import MatrixAlgebras.R017773.Response

/-! Projecting the V rows of a shortened test costs two dimensions.
This gives the one-row condition on triples and the zero-row condition
on pairs directly from the original multiplication formula. -/

namespace MatrixAlgebras.R017773.StationaryRows
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Small MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Placement

noncomputable section
variable {K : Type*} [Field K] {r : ℕ} {d : SquareAlgorithm K r}
variable {B : Mat K} {X G : Support r} {a s : Vec 3 K} (E : AtomData d B X)

def weights (d : SquareAlgorithm K r) (G : Support r) (u a s : Vec 3 K) :
    Vec 3 K →ₗ[K] (G → K) where
  toFun z i := wt d u z (vecMulVec a s) i.val
  map_add' x y := by
    funext i
    rw [wt,Pi.add_apply,wt,wt,mulVec_add,dotProduct_add,add_mul]
  map_smul' c x := by
    funext i
    rw [wt,Pi.smul_apply,wt,mulVec_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,
      RingHom.id_apply,mul_assoc]

def rows (E : AtomData d B X) (G : Support r) :=
  Fintype.linearCombination K (fun i : G => E.y ᵥ* V d i.val)

theorem source (T : Slice (d := d) X G a s) (u z : Vec 3 K) (hz : E.y ⬝ᵥ z = 0) :
    (∑ i : G, weights d G u a s z i • V d i.val) = (u ⬝ᵥ a) • vecMulVec z s := by
  let t := fun i => wt d u z (vecMulVec a s) i • V d i
  change (∑ i : G, t i.val) = _
  rw [sum_coe_sort G t,sum_subset (subset_univ G) (fun i _ hi => ?_)]
  · exact contraction d u z a s
  dsimp only [t,wt]
  by_cases h : gamma d i (vecMulVec a s) = 0
  · simp [h]
  · have hx := (T.support i h).resolve_left hi
    rw [E.first ⟨i,hx⟩, Frame.outer_mulVec,hz,zero_smul,dotProduct_zero,zero_mul,zero_smul]

theorem row_zero (T : Slice (d := d) X G a s) (u z : Vec 3 K) (hz : E.y ⬝ᵥ z = 0) :
    rows E G (weights d G u a s z) = 0 := by
  have h := congrArg (fun M : Mat K => E.y ᵥ* M) (source E T u z hz)
  rw [rows,Fintype.linearCombination_apply]
  simpa [vecMul_sum,vecMul_smul,vecMul_vecMulVec,hz] using h

theorem weight_inj (T : Slice (d := d) X G a s) (u : Vec 3 K)
    (hu : u ⬝ᵥ a ≠ 0) (hs : s ≠ 0) (z : Vec 3 K) (hz : E.y ⬝ᵥ z = 0)
    (h : weights d G u a s z = 0) : z = 0 := by
  have he := source E T u z hz
  rw [h] at he
  simp only [Pi.zero_apply,zero_smul,sum_const_zero] at he
  have hh := (smul_eq_zero.mp he.symm).resolve_left hu
  obtain ⟨e,he⟩ := nonzero_coord hs
  funext i
  exact (mul_eq_zero.mp (congrArg (fun M : Mat K => M i e) hh)).resolve_right he

theorem budget (T : Slice (d := d) X G a s) (hg : G.Nonempty) :
    Module.finrank K (rows E G).range + 2 ≤ G.card := by
  obtain ⟨i,hi⟩ := hg
  have ha : a ≠ 0 := by
    intro h; exact T.active i hi (by simp [h,gamma,vecMulVec_apply])
  have hs : s ≠ 0 := by
    intro h; exact T.active i hi (by simp [h,gamma,vecMulVec_apply])
  obtain ⟨j,hj⟩ := nonzero_coord ha
  let u : Vec 3 K := Pi.single j 1
  have hu : u ⬝ᵥ a ≠ 0 := by simpa [u, single_dotProduct] using hj
  let f := (weights d G u a s).comp (row E.y).ker.subtype
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    exact Subtype.ext (weight_inj E T u hu hs z.val z.property hz)
  have hsub : f.range ≤ (rows E G).ker := by
    rintro _ ⟨z,rfl⟩
    exact row_zero E T u z.val z.property
  have hdim := Submodule.finrank_mono hsub
  rw [LinearMap.finrank_range_of_inj hinj] at hdim
  have hker := LinearMap.finrank_range_add_finrank_ker (row E.y)
  have hrow := LinearMap.finrank_range_add_finrank_ker (rows E G)
  have hr := Submodule.finrank_le (row E.y).range
  simp only [Vec, Module.finrank_fintype_fun_eq_card,Fintype.card_fin,
    Module.finrank_self,Fintype.card_coe] at hker hrow hr hdim
  omega

theorem in_range {i : Fin r} (hi : i ∈ G) :
    E.y ᵥ* V d i ∈ (rows E G).range := by
  refine ⟨Pi.single (⟨i,hi⟩ : G) 1,?_⟩
  simp [rows,Fintype.linearCombination_apply,Pi.single_apply,ite_smul]

theorem triple (T : Slice (d := d) X G a s) (hg : G.card = 3) :
    ∃ w, ∀ i ∈ G, E.y ᵥ* V d i ∈ K ∙ w := by
  have h := budget E T (card_pos.mp (by omega))
  have he : Module.finrank K (rows E G).range ≤ 1 := by omega
  obtain ⟨w,hw⟩ := finrank_le_one_iff.mp he
  refine ⟨w.val,?_⟩
  intro i hi
  obtain ⟨c,hc⟩ := hw ⟨_,in_range E hi⟩
  exact Submodule.mem_span_singleton.mpr ⟨c,congrArg Subtype.val hc⟩

theorem pair (T : Slice (d := d) X G a s) (hg : G.card = 2) (i : Fin r) (hi : i ∈ G) :
    E.y ᵥ* V d i = 0 := by
  have h := budget E T (card_pos.mp (by omega))
  have he : Module.finrank K (rows E G).range = 0 := by omega
  have hz := Submodule.finrank_eq_zero.mp he
  exact Submodule.mem_bot K |>.mp (hz ▸ in_range E hi)

/-- A single stationary family at an atom. No rank or dimension condition
is imposed on the projected rows of a group. -/
structure Family (d : SquareAlgorithm K r) (X : Support r) where
  groups : AtomGraph.Part (Fin r)
  disjoint : (groups : Set (Support r)).PairwiseDisjoint id
  five : groups.card = 5
  total : ∑ g ∈ groups, g.card = 13
  live : ∀ g ∈ groups, g.Nonempty
  carrier : ∀ g ∈ groups, ∃ a s, Slice (d := d) X g a s
  shorten : ∀ T ∈ parts d 2, T \ X ∈ groups
  extend : ∀ g ∈ groups, g.card = 2 → ∃ T ∈ parts d 2, T \ X = g

def profile (E : AtomData d B X) (H : Family d X) : Stationary X (parts d 2) where
  groups := H.groups
  five := H.five
  total := H.total
  size := by
    intro g hg
    obtain ⟨a,s,T⟩ := H.carrier g hg
    have := budget E T (H.live g hg)
    omega
  shorten := H.shorten
  extend := H.extend

theorem geometry (H : Family d X) : Extras.Geometry E (profile E H) where
  disjoint := H.disjoint
  triple := by
    intro g hg hc
    obtain ⟨a,s,T⟩ := H.carrier g hg
    obtain ⟨w,hw⟩ := triple E T hc
    exact ⟨a,s,w,T,hw⟩

/-- Stationary families at all full atoms in the current order. -/
def Families (d : SquareAlgorithm K r) : Prop :=
  ∀ X ∈ parts d 1, Nonempty (Family d X)

theorem extras (h : Families d) : Extras.Data d := by
  intro X B E _ hx _ _
  obtain ⟨H⟩ := h X hx
  exact ⟨profile E H,geometry E H⟩

section Combined
variable {D : SquareAlgorithm K 21}

/-- The extra two sampled identities are needed only at a degree-two
source facing four targets. -/
def Samples (D : SquareAlgorithm K 21) : Prop :=
  (parts D 2).card = 4 → External.Two (Few.flip D) ∧ FrameMap.Planes D ∧
    ∀ X ∈ Few.two D, ∀ S : Few.Single D X, ∃ Q : Sampling.Pair S.E, Response.Regular Q

structure Data (D : SquareAlgorithm K 21) : Prop where
  families : ∀ a, Families (atPart D a) ∧ Families (Few.flip (atPart D a))
  samples : ∀ a, Samples (atPart D a) ∧ Samples (Few.flip (atPart D a))

theorem oriented (h : Families D) (s : Samples D) : Response.Oriented D := by
  intro hc
  obtain ⟨hf,hp,hs⟩ := s hc
  refine ⟨hf,hp,?_⟩
  intro X hx S
  obtain ⟨H⟩ := h X (mem_filter.mp hx).1
  exact ⟨⟨profile S.E H,geometry S.E H⟩,hs X hx S⟩

theorem response (h : Data D) : Response.Data D := fun a =>
  ⟨oriented (h.families a).1 (h.samples a).1,oriented (h.families a).2 (h.samples a).2⟩

theorem one_orientation (h : Families D) (X : Support 21) (hx : X ∈ parts D 1) :
    Nonempty (Stationary X (parts D 2)) := by
  obtain ⟨H⟩ := h X hx
  obtain ⟨_,_,⟨E⟩⟩ := Frame.b_data hx
  exact ⟨profile E H⟩

theorem projected (h : Data D) : Projected D := by
  intro a b hab X hx
  obtain ⟨hs,ht,hu⟩ := Few.rotated_parts D a
  obtain rfl | rfl : b = a+1 ∨ b = a+1+1 := by omega
  · have hh := one_orientation (h.families a).1 X
    rw [hs,ht] at hh
    exact hh hx
  · have hh := one_orientation (h.families a).2 X
    rw [Few.flip_source,Few.flip_target,hs,hu] at hh
    exact hh hx

theorem three (h : Data D) : Extras.Data D := extras (show Families D from (h.families 1).1)

theorem four (h : Data D) : Sampling.Data D := Response.data (response h)

end Combined

end
end MatrixAlgebras.R017773.StationaryRows
