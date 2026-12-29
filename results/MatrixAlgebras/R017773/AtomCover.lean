import MatrixAlgebras.R017773.AtomNormal
import MatrixAlgebras.R017773.FiveDirections

/-! The target has three full atoms and each meets the original atom.
All but one of the projected directions are accounted for by them. -/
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

structure Cover (P : Setup d A.y) (a : Vec 3 K) : Prop where
  ha : a ∈ rays P
  each : ∀ k : X, ∃ F ∈ parts d 2, k.val ∈ F
  used : ∀ F ∈ parts d 2, ∃ b ∈ rays P, b ≠ a ∧ cell P b = F \ X

lemma Cover.none (H : Cover A P a) {F : Support 21}
    (hF : F ∈ parts d 2) : F \ X ≠ cell P a := by
  intro he
  obtain ⟨b,_,ne,eq⟩ := H.used F hF
  obtain ⟨i,hi⟩ := cell_live P H.ha
  exact ne (common P ((eq.trans he).symm ▸ hi : i ∈ cell P b) hi)

lemma Cover.disj (H : Cover A P a) (hx : X ∈ parts d 1) {F : Support 21}
    (hF : F ∈ parts d 2) : Disjoint F (cell P a) := by
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨b,_,ne,eq⟩ := H.used F hF
  have hn : i ∉ X := by
    obtain ⟨k,_,_,rfl⟩ := (cell_iff P _ _).mp hj
    exact mem_compl.mp ((complement A P hx) ▸ k.property : k.val ∈ Xᶜ)
  exact ne (common P (eq.symm ▸ mem_sdiff.mpr ⟨hi,hn⟩ : i ∈ cell P b) hj)

lemma covering (H : Weak P Q) (hx : X ∈ parts d 1) (hs : IsSupport d B X)
    (clean : Clean P) : ∃ a, Cover A P a := by
  classical
  let L := (rays P).filter fun b => rank P b ≤ 1
  let imageOf (T : AtomGraph.Part (Fin 21)) := T.image fun F => F \ X
  have sub : L.image (cell P) ⊆ imageOf (neighbors X (parts d 2)) := by
    intro F hF
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hF
    obtain ⟨F,hF,eq⟩ := ordinary_atom A H hx hs clean (mem_filter.mp hb).1 (mem_filter.mp hb).2
    exact mem_image.mpr ⟨F,hF,eq⟩
  have eq : (L.image (cell P)).card = L.card := by
    apply card_image_of_injOn
    intro a ha b _ he
    obtain ⟨i,hi⟩ := cell_live P (mem_filter.mp ha).1
    exact common P hi (he ▸ hi)
  have h := (card_le_card sub).trans card_image_le
  rw [eq] at h
  have ge := many A P hx hs H
  have hn := card_le_card (neighbors_sub X (parts d 2))
  have ht := H.few
  obtain ⟨a,ha,na⟩ : ∃ a ∈ rays P, 2 ≤ rank P a := by
    by_contra! all
    have eq : L = rays P := filter_true_of_mem fun b hb => Nat.le_of_lt_succ (all b hb)
    rw [eq] at h
    omega
  have lb : 3 ≤ L.card := by
    have h' := card_le_card (show (rays P).erase a ⊆ L by
      intro b hb
      obtain ⟨ne,hm⟩ := mem_erase.mp hb
      refine mem_filter.mpr ⟨hm,?_⟩
      by_contra! he
      exact ne (H.unique hm ha he na))
    rw [card_erase_of_mem ha] at h'
    omega
  refine ⟨a,ha,?_,?_⟩
  · intro k
    have deg := FiveDirections.upper (b:=2) (by decide) hx
    have hc := parts_triple d _ _ hx
    have hit : X ∩ labels d 2 = X := eq_of_subset_of_card_le inter_subset_left (by omega)
    have hm := (mem_inter.mp (show k.val ∈ X ∩ labels d 2 from hit.symm ▸ k.property)).2
    exact mem_biUnion.mp hm
  intro F hF
  have he : neighbors X (parts d 2) = parts d 2 :=
    eq_of_subset_of_card_le (neighbors_sub _ _) (by omega)
  have he' : L.image (cell P) = imageOf (neighbors X (parts d 2)) :=
    eq_of_subset_of_card_le sub (card_image_le.trans (by omega))
  have hm : F \ X ∈ L.image (cell P) := by
    rw [he',he]
    exact mem_image.mpr ⟨F,hF,rfl⟩
  obtain ⟨b,hb,eq⟩ := mem_image.mp hm
  obtain ⟨hb,hb'⟩ := mem_filter.mp hb
  exact ⟨b,hb,fun e => by subst b; omega,eq⟩

end
end MatrixAlgebras.R017773.AtomProjection
