import MatrixAlgebras.R017773.AtomGraph
import MatrixAlgebras.R017773.Incidence

/-!
Assemble the finite incidence theorem with the contraction obstruction.
The input group conditions encode the conclusions needed from the earlier
geometric projection at an atom. No intersection between the two groups
selected in different projections is assumed.
-/

namespace MatrixAlgebras.R017773.Groups

open Finset Matrix OpenTanuki MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.AtomGraph

noncomputable section

variable {K : Type*} [Field K] {r : ℕ}
abbrev Support (r : ℕ) := Finset (Fin r)
abbrev Row (K : Type*) [Field K] := Vec 3 K →ₗ[K] K

/-- A label of X outside every C atom. -/
def Single (X : Support r) (C : AtomGraph.Part (Fin r)) (i : Fin r) : Prop :=
  i ∈ X ∧ ∀ F ∈ C, i ∉ F

variable (d : Decomposition (Tensor.matMul (R := K) 3 3 3) r)

/-- A group in the shortened test space at B atom X which is disjoint
from the full C atoms. The row form f defines the projection plane. -/
structure Group (X : Support r) (C : AtomGraph.Part (Fin r)) (f : Row K) (G : Support r) : Prop where
  size : G.card = 3
  outside : Disjoint X G
  away : ∀ F ∈ C, Disjoint F G
  direction : OneDirection d G f
  test : ∃ T : Mat K, T ≠ 0 ∧ ∀ i, gamma d i T ≠ 0 → i ∈ G ∨ i ∈ X

/-- Each B atom has one extra group in each incident plane. This follows
from the two disjoint groups on the union of the choices and the bound
on the number of labels in each plane. -/
theorem group_on_plane {X : Support r} {C : AtomGraph.Part (Fin r)} {f : Row K}
    {plane : Support r → Support r}
    (deg : (neighbors X C).card = 2)
    (bounds : ∀ F ∈ C, F.card = 3 ∧ F ⊆ plane F ∧ (plane F).card ≤ 7)
    (groups : ∃ G H, Disjoint G H ∧ Group d X C f G ∧ Group d X C f H ∧
      (∃ F ∈ neighbors X C, G ⊆ plane F) ∧ (∃ F ∈ neighbors X C, H ⊆ plane F))
    {F : Support r} (hit : F ∈ neighbors X C) :
    ∃ G, Group d X C f G ∧ G ⊆ plane F := by
  obtain ⟨G, H, gh, g, h, ⟨Y, y, gy⟩, ⟨Z, z, hz⟩⟩ := groups
  have yz : Y ≠ Z := by
    intro he
    subst Z
    have yc := (mem_neighbors.mp y).1
    obtain ⟨ny, yp, cap⟩ := bounds Y yc
    have sub := card_le_card (union_subset yp (union_subset gy hz))
    rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨g.away Y yc, h.away Y yc⟩),
        card_union_of_disjoint gh, ny, g.size, h.size] at sub
    omega
  have eq : ({Y, Z} : AtomGraph.Part (Fin r)) = neighbors X C := by
    apply eq_of_subset_of_card_le (insert_subset y (singleton_subset_iff.mpr z))
    rw [card_pair yz, deg]
  rw [← eq, mem_insert, mem_singleton] at hit
  rcases hit with rfl | rfl
  · exact ⟨G, g, gy⟩
  · exact ⟨H, h, hz⟩

variable {κ : Type*} {parts : κ → AtomGraph.Part (Fin r)}

/-- Remaining geometric data for the final incidence count. A plane is represented by
its set of labels, indexed by the C atom that it contains. The single-label
data concern only the B atom, independently of its projected groups. -/
structure Projections (B C : AtomGraph.Part (Fin r)) (f : Support r → Row K)
    (plane : Support r → Support r) : Prop where
  cap : ∀ F ∈ C, F ⊆ plane F ∧ (plane F).card ≤ 7
  kills : ∀ X ∈ B, ∀ i ∈ X, ∀ z, f X z = 0 → U d i *ᵥ z = 0
  cross : ∀ X ∈ B, ∀ Y ∈ B, X ≠ Y → ∃ z, f X z = 0 ∧ f Y z ≠ 0
  singles : ∀ X ∈ B, ∀ Y ∈ B, X ≠ Y → ∀ s t, Single Y C s → Single X C t →
    ∃ p q : Vec 3 K, p ≠ 0 ∧ q ∉ K ∙ p ∧
      (∀ z, U d s *ᵥ z = f Y z • p) ∧ (∀ z, U d t *ᵥ z = f X z • q)
  single_mem : ∀ X ∈ B, ∀ F ∈ neighbors X C, ∀ s, Single X C s → s ∈ plane F
  groups : ∀ X ∈ B, C.card = 3 → (neighbors X C).card = 2 →
    ∃ G H, Disjoint G H ∧ Group d X C (f X) G ∧ Group d X C (f X) H ∧
      (∃ F ∈ neighbors X C, G ⊆ plane F) ∧ (∃ F ∈ neighbors X C, H ⊆ plane F)

/-- The incidence rules and the local projections cannot coexist in a
decomposition. The choice of both atoms, both single labels, and the
opposite projected groups is derived inside the proof. -/
theorem exclude {a b c : κ} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (rules : Rules parts) {f : Support r → Row K} {plane : Support r → Support r}
    (proj : Projections d (parts b) (parts c) f plane) : False := by
  obtain ⟨F, hF⟩ := rules.live c
  obtain ⟨X, Y, xy, pair⟩ := card_eq_two.mp (rules.degree_two bc.symm ac.symm ab.symm hF)
  have rev (Z : Support r) (hz : Z ∈ neighbors F (parts b)) :
      Z ∈ parts b ∧ F ∈ neighbors Z (parts c) := by
    obtain ⟨zb, fz⟩ := mem_neighbors.mp hz
    exact ⟨zb, mem_neighbors.mpr ⟨hF, by rw [inter_comm]; exact fz⟩⟩
  obtain ⟨xb, fx⟩ := rev X (by simp [pair])
  obtain ⟨yb, fy⟩ := rev Y (by simp [pair])
  have chooseGroup (Z : Support r) (zb : Z ∈ parts b) (fz : F ∈ neighbors Z (parts c)) :
      ∃ G, Group d Z (parts c) (f Z) G ∧ G ⊆ plane F := by
    have deg := rules.degree_two bc ab.symm ac.symm zb
    exact group_on_plane d deg (fun T ht => ⟨rules.triple c T ht, proj.cap T ht⟩)
      (proj.groups Z zb (rules.part_size ab ac bc) deg) fz
  obtain ⟨G, g, ge⟩ := chooseGroup X xb fx
  obtain ⟨H, h, he⟩ := chooseGroup Y yb fy
  obtain ⟨s, ⟨sy, sc, _⟩, _⟩ := rules.single_label bc ab.symm ac.symm yb
  obtain ⟨t, ⟨tx, tc, _⟩, _⟩ := rules.single_label bc ab.symm ac.symm xb
  have ss : Single Y (parts c) s := ⟨sy, sc⟩
  have ts : Single X (parts c) t := ⟨tx, tc⟩
  obtain ⟨p, q, hp, hq, sfac, tfac⟩ := proj.singles X xb Y yb xy s t ss ts
  obtain ⟨T, ht, sup⟩ := g.test
  have st : s ≠ t := by
    intro e
    subst t
    exact xy (rules.separate b X xb Y yb ⟨s, mem_inter.mpr ⟨tx, sy⟩⟩)
  obtain ⟨fe, cap⟩ := proj.cap F hF
  apply no_paired_groups d ht (proj.cross X xb Y yb xy) (proj.cross Y yb X xb xy.symm)
    hp hq cap (rules.triple c F hF) g.size h.size fe ge he
    (proj.single_mem Y yb F fy s ss) (proj.single_mem X xb F fx t ts)
    (g.away F hF) (h.away F hF) (sc F hF) (tc F hF)
    (disjoint_left.mp h.outside sy) (disjoint_left.mp g.outside tx) st sfac tfac
    g.direction h.direction
  intro i hi
  exact (sup i hi).imp_right (proj.kills X xb i)

end
end MatrixAlgebras.R017773.Groups
