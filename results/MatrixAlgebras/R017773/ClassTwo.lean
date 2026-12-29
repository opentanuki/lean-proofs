import MatrixAlgebras.R017773.ClassCost

/-! Exclude the split into two planes under a nine-label projected
plane bound and a seven-label row support bound. -/
namespace MatrixAlgebras.R017773.RayDimension
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedStationary MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProjectedWitness
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] {d : SquareAlgorithm K 21}
variable {X : Support 21} {B : Mat K}
variable (A : AtomData d B X) (P Q : Setup d A.y)

def Seven : Prop := ∀ x, P.rows x ≠ 0 → 7 ≤ (classLabels P x).card

lemma pair_cell (hx : X ∈ parts d 1) (full : Full P)
    (five : 5 ≤ (rays P).card) (low : (live P).card ≤ 14) :
    ∃ a ∈ rays P, (cell P a).card = 2 := by
  have le := ShortTotal.budget A P hx full
  have hp : 0 < (ShortTotal.pairs A P).card := by omega
  obtain ⟨g,hg⟩ := card_pos.mp hp
  obtain ⟨hg,size⟩ := mem_filter.mp hg
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hg
  exact ⟨a,ha,size⟩

lemma away_pair (hx : X ∈ parts d 1) (full : Full P)
    {a : Vec 3 K} (ha : a ∈ rays P) (size : (cell P a).card = 2) (x : Vec 3 K) :
    Disjoint (cell P a) (classLabels P x) := by
  have hg := mem_image_of_mem (cell P) ha
  obtain ⟨_,b,t,T⟩ := ShortTotal.slices A P hx full hg
  apply disjoint_left.mpr
  intro i hi hj
  have hn := (class_iff x (⟨i,class_sub _ hj⟩ : P.J)).mp hj
  apply hn
  change (A.y ᵥ* V d i) ⬝ᵥ x = 0
  rw [StationaryRows.pair A T size i hi,zero_dotProduct]

lemma saturated (hx : X ∈ parts d 1) (full : Full P)
    {l r a : Vec 3 K} (t : PlaneRow P Q l r)
    (large : 7 ≤ (classLabels P t.v).card) (bound : (inLabels P Q l).card ≤ 9)
    (ha : a ∈ rays P) (size : (cell P a).card = 2) (hz : l ⬝ᵥ a = 0) :
    (classLabels P t.v).card = 7 ∧ cell P a ∪ classLabels P t.v = inLabels P Q l := by
  have sub := union_subset (cell_plane (Q := Q) full hz) t.sub
  have he := card_union_of_disjoint (away_pair A P hx full ha size t.v)
  have h₁ := card_le_card sub
  exact ⟨by omega,eq_of_subset_of_card_le sub (by omega)⟩

lemma impossible_class (hx : X ∈ parts d 1) (hs : IsSupport d B X)
    (full : Full P) (sep : Separated P)
    (hi : LinearIndependent K (fun i : rest P => W d i.val))
    {l r a : Vec 3 K} (t : PlaneRow P Q l r)
    (large : 7 ≤ (classLabels P t.v).card) (bound : (inLabels P Q l).card ≤ 9)
    (ha : a ∈ rays P) (size : (cell P a).card = 2) (hz : l ⬝ᵥ a = 0) : False := by
  obtain ⟨seven,eq⟩ := saturated A P Q hx full t large bound ha size hz
  have sub (i : P.J) (h : i ∈ live P) (hit : P.rows t.v i ≠ 0) :
      cell P (direction P i) ⊆ classLabels P t.v := by
    have incl := cell_plane (Q := Q) full (forbidden t full h hit).1
    rw [← eq] at incl
    have big := live_big A P hx full t.v i h hit
    intro j hj
    refine (mem_union.mp (incl hj)).resolve_left ?_
    intro hj'
    rw [common P hj hj',size] at big
    omega
  obtain ⟨i,h₁,j,h₂,n₁,n₂,diff⟩ := twice sep hi _ t.nz
  have le := at_least_eight A P hs hx full h₁ h₂ diff t.nz (sub _ h₁ n₁) (sub _ h₂ n₂) (by omega)
  omega

end
end MatrixAlgebras.R017773.RayDimension
