import MatrixAlgebras.R017773.FrameMap

/-! Normalize two independently sampled nonzero symmetrizers. Their action
on all four target atoms is forced by the sampled equations alone. -/

namespace MatrixAlgebras.R017773.Sampling
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small MatrixAlgebras.R017773.Few
open MatrixAlgebras.R017773.FrameMap
noncomputable section
variable {K : Type*} [Field K] {d : SquareAlgorithm K 21} {B : Mat K} {X : Support 21}
variable {E : AtomData d B X}

def observed (u y : Vec 3 K) (L D : Mat K) : Mat K →ₗ[K] Vec 3 K where
  toFun V := ((u ᵥ* V) ᵥ* L) + ((y ᵥ* V) ᵥ* D)
  map_add' M N := by rw [vecMul_add,vecMul_add,add_vecMul,add_vecMul,add_add_add_comm]
  map_smul' c M := by
    rw [vecMul_smul,vecMul_smul,smul_vecMul,smul_vecMul,smul_add]
    rfl

/-- At the direction v the test row is normalized on the other direction z. -/
structure Sample (E : AtomData d B X) (z v : Vec 3 K) where
  u : Vec 3 K
  inPlane : E.y ⬝ᵥ z = 0
  coord : u ⬝ᵥ z = 1
  L : Mat K
  nonzero : L ≠ 0
  correction : Mat K
  value : ∀ i ∉ X, observed u E.y L correction (V d i) ∈ K ∙ (U d i *ᵥ v)

section Relates
variable {z v : Vec 3 K} (H : Sample E z v) (A : Atoms d)
variable (F : Target d)

private theorem expand :
    (∑ i : F.val, ((A.data F).u i ⬝ᵥ z) • V d i.val) = vecMulVec z (A.row F) := by
  let M := A.data F
  have h (i : F.val) : V d i.val = vecMulVec (M.z i) (A.row F) := M.first i
  have he (a : Fin 3) : ∑ i : F.val, (M.u i ⬝ᵥ z) * M.z i a = z a := by
    calc
      _ = ∑ b, (∑ i : F.val, M.z i a * M.u i b) * z b := by
        simp only [dotProduct,sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ = _ := by simp_rw [M.complete]; simp
  ext a b
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,h,vecMulVec_apply]
  rw [← he a]
  simp only [sum_mul]
  exact sum_congr rfl fun _ _ => by ring

private theorem column (k : F.val) (w : Vec 3 K) :
    beta (cycle d) (A.test F) k.val • (U d k.val *ᵥ w) =
      ((A.data F).u k ⬝ᵥ w) • A.col F := by
  have h := (A.data F).last k
  rw [cycle_W] at h
  rw [← smul_mulVec,h,Frame.outer_mulVec]
  rfl

/-- Every sampled matrix carries the four target rows to their columns.
For a shared label the corresponding coefficient in the dual expansion
vanishes automatically. -/
theorem relates : Relates A.row A.col H.L := by
  intro G
  have he : observed H.u E.y H.L H.correction (vecMulVec z (A.row G)) = A.row G ᵥ* H.L := by
    change ((H.u ᵥ* _) ᵥ* _) + ((E.y ᵥ* _) ᵥ* _) = _
    rw [vecMul_vecMulVec,vecMul_vecMulVec,H.coord,H.inPlane,one_smul,zero_smul,
      zero_vecMul,add_zero]
  rw [← he,← expand A G,map_sum]
  apply Submodule.sum_mem
  intro k _
  rw [map_smul]
  by_cases hk : k.val ∈ X
  · have hh := column A G k z
    rw [E.first ⟨k.val,hk⟩, Frame.outer_mulVec, H.inPlane,zero_smul,smul_zero] at hh
    have hz := (smul_eq_zero.mp hh.symm).resolve_right (A.data G).x_ne
    rw [hz,zero_smul]
    exact Submodule.zero_mem _
  apply Submodule.smul_mem
  refine Submodule.mem_span_singleton_trans (H.value k.val hk) ?_
  have hh := column A G k v
  have hn := (A.support G k.val).mp k.property
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp
    (show _ ∈ K ∙ A.col G from Submodule.mem_span_singleton.mpr
      ⟨_,hh.symm⟩)
  refine Submodule.mem_span_singleton.mpr ⟨(beta (cycle d) (A.test G) k.val)⁻¹ * c,?_⟩
  rw [mul_smul,hc,inv_smul_smul₀ hn]

end Relates

section Normalize

structure Pair (E : AtomData d B X) where
  z : Fin 2 → Vec 3 K
  left : Sample E (z 0) (z 1)
  right : Sample E (z 1) (z 0)

variable (Q : Pair E)

theorem normalize (cap : Planes d) (hc : (parts d 2).card = 4) :
    ∃ P : Conic.Plane d E, P.z = Q.z ∧ Nonempty (Axes.Samples P) := by
  obtain ⟨A⟩ := atoms d
  have ht : Fintype.card (Target d) = 4 := by simp [Target,hc]
  have hv := rows A cap.2
  have hw := columns A cap.1
  have h₀ := relates Q.left A
  have h₁ := relates Q.right A
  have hf := FrameMap.full ht hv hw h₁ Q.right.nonzero
  obtain ⟨c,_,he⟩ := FrameMap.unique ht hv hw h₀ h₁ Q.left.nonzero Q.right.nonzero
  let P : Conic.Plane d E := {
    z := Q.z
    u := ![Q.left.u,Q.right.u]
    coord := by
      intro i
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact Q.left.coord
      · exact Q.right.coord
    inPlane := by
      intro i
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact Q.left.inPlane
      · exact Q.right.inPlane
    L := Q.right.L
    full := hf
    correction := ![c • Q.left.correction,Q.right.correction]
  }
  have left (i : Fin 21) : ∃ a : K, i ∉ X → ∀ j, P.lift i 0 j = -(a * P.restrict i j 1) := by
    by_cases hi : i ∈ X
    · exact ⟨0,fun h => False.elim (h hi)⟩
    obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp (Q.left.value i hi)
    refine ⟨-(c*b),fun _ j => ?_⟩
    change (((Q.left.u ᵥ* V d i) ᵥ* Q.right.L) +
      ((E.y ᵥ* V d i) ᵥ* (c • Q.left.correction))) j =
      -(-(c*b) * (U d i *ᵥ Q.z 1) j)
    rw [he,vecMul_smul,vecMul_smul,← smul_add,neg_mul,neg_neg]
    change (c • observed Q.left.u E.y Q.left.L Q.left.correction (V d i)) j = _
    rw [← hb,smul_smul,Pi.smul_apply,smul_eq_mul]
  have right (i : Fin 21) : ∃ a : K, i ∉ X → ∀ j, P.lift i 1 j = a * P.restrict i j 0 := by
    by_cases hi : i ∈ X
    · exact ⟨0,fun h => False.elim (h hi)⟩
    obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp (Q.right.value i hi)
    exact ⟨b,fun _ j => congrFun hb.symm j⟩
  choose a ha using left
  choose b hb using right
  exact ⟨P,rfl,⟨⟨![b,a],hb,ha⟩⟩⟩

end Normalize

section Directions
variable (P : Conic.Plane d E)

lemma convert_line (a : Vec 3 K) (i : Fin 21)
    (h : ∀ j, U d i *ᵥ P.z j ∈ K ∙ a) :
    ∃ b : Vec 2 K, P.restrict i = vecMulVec a b := by
  have hv (j) := Submodule.mem_span_singleton.mp (h j)
  choose b hb using hv
  refine ⟨b,?_⟩
  ext u j
  change (U d i *ᵥ P.z j) u = a u * b j
  rw [← hb,Pi.smul_apply,smul_eq_mul,mul_comm]

lemma actual (A : Atoms d) (F : Target d) (i : Fin 21) (hi : i ∈ F.val) :
    ∃ b : Vec 2 K, P.restrict i = vecMulVec (A.col F) b := by
  apply convert_line P
  intro j
  have hn := (A.support F i).mp hi
  refine Submodule.mem_span_singleton.mpr
    ⟨(beta (cycle d) (A.test F) i)⁻¹ * ((A.data F).u ⟨i,hi⟩ ⬝ᵥ P.z j),?_⟩
  rw [mul_smul,← column A F ⟨i,hi⟩,inv_smul_smul₀ hn]

theorem directions (cap : External.Two d) (hc : (parts d 2).card = 4) (hx : X ∈ two d)
    (profile : Stationary X (parts d 2)) (geom : Extras.Geometry E profile) :
    ∃ p : Fin 5 → Vec 3 K, Conic.Spanning p ∧
      ∀ g ∈ profile.groups, ∃ j, ∀ i ∈ g, ∃ b : Vec 2 K,
        P.restrict i = vecMulVec (p j) b := by
  obtain ⟨A⟩ := atoms d
  have ht : Fintype.card (Target d) = 4 := by simp [Target,hc]
  let e := Fintype.equivFinOfCardEq ht
  obtain ⟨hX,hd⟩ := mem_filter.mp hx
  have he := Extras.unused_size profile (by decide : (1 : Fin 3) ≠ 2) hX
  rw [hc] at he
  obtain ⟨G,hG⟩ := card_eq_one.mp he
  have hg : G ∈ profile.groups \ Extras.used X (parts d 2) := by simp [hG]
  have hg3 := Extras.unused_three profile (by decide : (1 : Fin 3) ≠ 2) hX (by omega) hd hg
  obtain ⟨a,s,w,T,_⟩ := geom.triple G (mem_sdiff.mp hg).1 hg3
  let p : Fin 5 → Vec 3 K := Fin.cons a (fun i : Fin 4 => A.col (e.symm i))
  have hi (F : Target d) : p (e F).succ = A.col F := by simp [p]
  refine ⟨p,?_,?_⟩
  · intro z hz
    apply FrameMap.detect (columns A cap) (I := univ) (by rw [card_univ,ht]; decide)
    intro F _
    rw [← hi,hz]
  · intro g h
    by_cases hu : g ∈ Extras.used X (parts d 2)
    · obtain ⟨F,hf,rfl⟩ := mem_image.mp hu
      let J : Target d := ⟨F,hf⟩
      refine ⟨(e J).succ,?_⟩
      intro i hif
      rw [hi]
      exact actual P A J i (mem_sdiff.mp hif).1
    · have hm : g ∈ profile.groups \ Extras.used X (parts d 2) := mem_sdiff.mpr ⟨h,hu⟩
      rw [hG,mem_singleton] at hm
      subst g
      refine ⟨0,?_⟩
      intro i hi'
      exact convert_line P a i fun j => Extras.slice_line E T i hi' (P.z j) (P.inPlane j)

end Directions

section Bridge

def Pair.restrict (Q : Pair E) (i : Fin 21) : Restriction K :=
  Matrix.of fun a j => (U d i *ᵥ Q.z j) a

/-- The two samples are independent. There is no invertibility,
symmetry or shared L hypothesis. -/
structure Setup (E : AtomData d B X) where
  profile : Stationary X (parts d 2)
  geom : Extras.Geometry E profile
  pair : Pair E
  nonzero : ∀ i ∉ X, pair.restrict i ≠ 0
  four : ∃ I ⊆ Xᶜ, I.card = 4 ∧ (∀ i ∈ I, 2 ≤ (pair.restrict i).rank) ∧
    LinearIndependent K (fun i : I => W d i.val)

theorem setup (cap : Planes d) (hc : (parts d 2).card = 4) (hx : X ∈ two d)
    (H : Setup E) : Nonempty (Axes.Setup E) := by
  obtain ⟨P,hz,⟨M⟩⟩ := normalize H.pair cap hc
  obtain ⟨p,hp,hg⟩ := directions P cap.1 hc hx H.profile H.geom
  have eq (i) : P.restrict i = H.pair.restrict i := by
    unfold Conic.Plane.restrict Pair.restrict
    rw [hz]
  refine ⟨⟨H.profile,H.geom,P,p,hp,hg,?_,M,?_⟩⟩
  · intro i hi
    rw [eq]
    exact H.nonzero i hi
  · obtain ⟨I,hi,hc',hr,hli⟩ := H.four
    refine ⟨I,?_,hc',hli⟩
    intro i h
    exact mem_filter.mpr ⟨hi h,by rw [eq]; exact hr i h⟩

def Oriented (d : SquareAlgorithm K 21) : Prop :=
  (parts d 2).card = 4 → External.Two (flip d) ∧ Planes d ∧
    ∀ X ∈ two d, ∀ S : Single d X, Nonempty (Setup S.E)

def Data (d : SquareAlgorithm K 21) : Prop :=
  ∀ a, Oriented (atPart d a) ∧ Oriented (flip (atPart d a))

theorem oriented (h : Oriented d) : Axes.Oriented d := by
  intro hc
  obtain ⟨hf,cap,hs⟩ := h hc
  refine ⟨hf,?_⟩
  intro X hx S
  obtain ⟨P⟩ := hs X hx S
  exact setup cap hc hx P

theorem data (h : Data d) : Axes.Data d :=
  fun a => ⟨oriented (h a).1, oriented (h a).2⟩

theorem few [CharZero K] (hp : Projected d) (h : Data d) (a b : Fin 3) (hab : a ≠ b)
    (hc : (parts d b).card = 4) :
    ((parts d a).filter fun X => (AtomGraph.neighbors X (parts d b)).card = 2).card ≤ 2 :=
  Axes.few hp (data h) a b hab hc

end Bridge

end
end MatrixAlgebras.R017773.Sampling
