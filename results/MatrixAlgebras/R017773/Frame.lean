import MatrixAlgebras.R017773.Placement

/-! Recover the planes and the opposite labels of the final incidence count
from the actual three parts of a matrix multiplication decomposition. -/

namespace MatrixAlgebras.R017773.Frame

open Finset Matrix OpenTanuki MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence
open MatrixAlgebras.R017773.AtomGraph MatrixAlgebras.R017773.Groups MatrixAlgebras.R017773.Placement

noncomputable section
variable {K : Type*} [Field K] {r : ℕ}
variable {d : SquareAlgorithm K r} {R X Y F : Support r} {A B B' C : Mat K}

theorem outer_mulVec (u v z : Vec 3 K) :
    vecMulVec u v *ᵥ z = (v ⬝ᵥ z) • u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  exact sum_congr rfl fun _ _ => by ring

theorem eval_row (x y : Vec 3 K) (i : Fin r) :
    beta d (vecMulVec x y) i = (y ᵥ* V d i) ⬝ᵥ x := by
  rw [← dotProduct_mulVec]
  simp only [beta, vecMulVec_apply, mulVec, dotProduct, Finset.mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private theorem scaled_row {a b x y : Vec 3 K} {t : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (ht : t ≠ 0) (eq : t • vecMulVec a b = vecMulVec x y) :
    ∃ c : K, c ≠ 0 ∧ y = c • b := by
  apply left_factor (y' := x) hb ha ht
  have hh := congrArg Matrix.transpose eq
  simpa using hh

theorem link_row (L : AtomData (cycle (cycle d)) A R)
    (E : AtomData d B X) (hx : IsSupport d B X) (k : X) (hk : k.val ∈ R) :
    ∃ c : K, c ≠ 0 ∧ E.u k = c • L.y := by
  have hl := L.first ⟨k.val, hk⟩
  rw [cycle_U, cycle_V] at hl
  apply scaled_row (x := E.x) (L.z_ne ⟨k.val,hk⟩) L.y_ne ((hx _).mp k.property)
  rw [← hl]
  exact E.last k

theorem adjacent_B (L : AtomData (cycle (cycle d)) A R)
    (E : AtomData d B X) (hr : IsSupport (cycle (cycle d)) A R) (hx : IsSupport d B X) :
    (R ∩ X).Nonempty ↔ E.y ⬝ᵥ L.x ≠ 0 := by
  have adj : ∀ (E' : AtomData (cycle (cycle (cycle d))) B X),
      IsSupport (cycle (cycle (cycle d))) B X →
      ((R ∩ X).Nonempty ↔ E'.y ⬝ᵥ L.x ≠ 0) :=
    fun E' hx' => adjacent_iff L E' hr hx'
  rw [cycle_three] at adj
  exact adj E hx

/-- An A atom defines a column plane. -/
def labels (d : SquareAlgorithm K r) (l : Vec 3 K) : Support r := by
  classical
  exact univ.filter fun i => ∀ z, l ⬝ᵥ (U d i *ᵥ z) = 0

@[simp] theorem mem_labels {i : Fin r} {l : Vec 3 K} :
    i ∈ labels d l ↔ ∀ z, l ⬝ᵥ (U d i *ᵥ z) = 0 := by
  classical
  simp [labels]

/-- The plane at a C atom is the plane of the unique A atom it misses. -/
def plane (d : SquareAlgorithm K r) (F : Support r) : Support r := by
  classical
  exact univ.filter fun i => ∀ R ∈ parts d 0, ¬(F ∩ R).Nonempty →
    ∀ A, IsSupport (cycle (cycle d)) A R →
      ∀ L : AtomData (cycle (cycle d)) A R, i ∈ labels d L.y

theorem mem_plane {i : Fin r} :
    i ∈ plane d F ↔ ∀ R ∈ parts d 0, ¬(F ∩ R).Nonempty →
      ∀ A, IsSupport (cycle (cycle d)) A R →
        ∀ L : AtomData (cycle (cycle d)) A R, i ∈ labels d L.y := by
  classical
  simp [plane]

/-- Capacity used at an A atom. -/
def Seven (d : SquareAlgorithm K r) : Prop :=
  ∀ R ∈ parts d 0, ∀ A, IsSupport (cycle (cycle d)) A R →
    ∀ L : AtomData (cycle (cycle d)) A R, (labels d L.y).card ≤ 7

theorem a_data (h : R ∈ parts d 0) :
    ∃ A, IsSupport (cycle (cycle d)) A R ∧ Nonempty (AtomData (cycle (cycle d)) A R) :=
  by simpa [atPart] using parts_data d h

theorem b_data (h : X ∈ parts d 1) :
    ∃ B, IsSupport d B X ∧ Nonempty (AtomData d B X) :=
  by simpa [atPart] using parts_data d h

theorem c_data (h : F ∈ parts d 2) :
    ∃ C, IsSupport (cycle d) C F ∧ Nonempty (AtomData (cycle d) C F) :=
  by simpa [atPart] using parts_data d h

theorem plane_contains (hf : F ∈ parts d 2) : F ⊆ plane d F := by
  obtain ⟨C, hc, ⟨M⟩⟩ := c_data hf
  intro i hi
  refine mem_plane.mpr fun R _ miss A ha L => mem_labels.mpr fun z => ?_
  have hz : L.y ⬝ᵥ M.x = 0 := not_ne_iff.mp (mt (adjacent_iff M L hc ha).mpr miss)
  have hl := M.last ⟨i, hi⟩
  rw [cycle_W] at hl
  refine (mul_eq_zero.mp ?_).resolve_left ((hc i).mp hi)
  rw [← smul_eq_mul, ← dotProduct_smul, ← smul_mulVec, hl, outer_mulVec, dotProduct_smul, hz,
    smul_zero]

variable (h : Rules (parts d))
include h

theorem plane_cap (cap : Seven d) (hf : F ∈ parts d 2) : (plane d F).card ≤ 7 := by
  obtain ⟨R, ⟨hr, miss⟩, _⟩ := h.missing_one (b := 0) (c := 1)
    (by decide) (by decide) (by decide) hf
  obtain ⟨A, ha, ⟨L⟩⟩ := a_data hr
  refine (card_le_card ?_).trans (cap R hr A ha L)
  exact fun i hi => mem_plane.mp hi R hr miss A ha L

theorem diff_meets {a b c : Fin 3} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    {S T P : Support r} (hs : S ∈ parts d a) (ht : T ∈ parts d a) (hp : P ∈ parts d b)
    (st : S ≠ T) (ps : ¬(P ∩ S).Nonempty) : (P ∩ T).Nonempty := by
  obtain ⟨U, _, uniq⟩ := h.missing_one ab.symm bc ac hp
  by_contra pt
  exact st ((uniq S ⟨hs, ps⟩).trans (uniq T ⟨ht, pt⟩).symm)

theorem cross (hx : X ∈ parts d 1) (hy : Y ∈ parts d 1) (xy : X ≠ Y)
    (E : AtomData d B X) (E' : AtomData d B' Y) (xs : IsSupport d B X) (ys : IsSupport d B' Y) :
    ∃ z, row E.y z = 0 ∧ row E'.y z ≠ 0 := by
  obtain ⟨R, ⟨hr, xr⟩, _⟩ := h.missing_one (b := 0) (c := 2)
    (by decide) (by decide) (by decide) hx
  rw [inter_comm] at xr
  have ry := diff_meets h (c := 2) (by decide) (by decide) (by decide) hx hy hr xy xr
  exact (a_data hr).elim fun _ ⟨ha, ⟨L⟩⟩ =>
    ⟨L.x, not_ne_iff.mp (mt (adjacent_B L E ha xs).mpr xr), (adjacent_B L E' ha ys).mp ry⟩

private theorem single_zero {s : Fin r} (hx : X ∈ parts d 1) (hr : R ∈ parts d 0)
    (xr : (X ∩ R).Nonempty) (E : AtomData d B X) (xs : IsSupport d B X)
    (L : AtomData (cycle (cycle d)) A R) (ss : Single X (parts d 2) s) :
    L.y ⬝ᵥ E.z ⟨s, ss.1⟩ = 0 := by
  obtain ⟨k, hk⟩ := xr
  obtain ⟨kx, kr⟩ := mem_inter.mp hk
  obtain ⟨T, ht, kt⟩ := h.complete_edge (c := 2) (by decide) (by decide) (by decide) hx hr kx kr
  have ks : (⟨k, kx⟩ : X) ≠ ⟨s, ss.1⟩ := fun e =>
    ss.2 T ht ((show k = s from congrArg Subtype.val e) ▸ kt)
  obtain ⟨c, hc, hu⟩ := link_row L E xs ⟨k, kx⟩ kr
  have he : E.u ⟨k,kx⟩ ⬝ᵥ E.z ⟨s, ss.1⟩ = 0 := (E.dual _ _).trans (ite_eq_right ks)
  rw [hu, smul_dotProduct, smul_eq_mul] at he
  exact (mul_eq_zero.mp he).resolve_left hc

theorem single_mem (hx : X ∈ parts d 1) (hf : F ∈ neighbors X (parts d 2))
    (s : Fin r) (ss : Single X (parts d 2) s) : s ∈ plane d F := by
  obtain ⟨fc, xf⟩ := mem_neighbors.mp hf
  obtain ⟨B, xs, ⟨E⟩⟩ := b_data hx
  refine mem_plane.mpr fun R hr fr A _ L => mem_labels.mpr fun z => ?_
  have xr : (X ∩ R).Nonempty := by
    by_contra miss
    exact h.aligned (by decide) (by decide) (by decide) hr hx fc
      (by rw [inter_comm]; exact miss) (by rw [inter_comm]; exact fr) xf
  rw [E.first ⟨s, ss.1⟩, outer_mulVec, dotProduct_smul, single_zero h hx hr xr E xs L ss, smul_zero]

/-- Any group killed by a triangle's dual row belongs to one of the
two incident planes. The corresponding C atom is opposite its A atom. -/
theorem assign {G : Support r}
    (hx : X ∈ parts d 1) (hr : R ∈ parts d 0)
    (E : AtomData d B X) (xs : IsSupport d B X) (k : X) (kr : k.val ∈ R)
    (kills : ∀ i ∈ G, ∀ z, E.u k ⬝ᵥ (U d i *ᵥ z) = 0) :
    ∃ F ∈ neighbors X (parts d 2), G ⊆ plane d F := by
  obtain ⟨F, ⟨hf, rf⟩, _⟩ := h.missing_one (b := 2) (c := 1)
    (by decide) (by decide) (by decide) hr
  have xf : (X ∩ F).Nonempty := by
    by_contra miss
    exact h.aligned (by decide) (by decide) (by decide) hf hx hr
      (by rw [inter_comm]; exact miss) (by rw [inter_comm]; exact rf)
      ⟨k.val, mem_inter.mpr ⟨k.property, kr⟩⟩
  refine ⟨F, mem_neighbors.mpr ⟨hf, xf⟩, fun i hi => mem_plane.mpr ?_⟩
  intro R' hr' fr' A _ L
  have eq : R' = R := by
    obtain ⟨P, _, uniq⟩ := h.missing_one (b := 0) (c := 1)
      (by decide) (by decide) (by decide) hf
    exact (uniq R' ⟨hr',fr'⟩).trans (uniq R ⟨hr, by rw [inter_comm]; exact rf⟩).symm
  subst R'
  obtain ⟨c, hc, hu⟩ := link_row L E xs k kr
  refine mem_labels.mpr fun z => ?_
  have hv := kills i hi z
  rw [hu, smul_dotProduct, smul_eq_mul] at hv
  exact (mul_eq_zero.mp hv).resolve_left hc

omit h in
theorem triangle_row (E : AtomData d B X) (xs : IsSupport d B X)
    (E' : AtomData d B' Y) (ys : IsSupport d B' Y)
    (M : AtomData (cycle d) C F) (fs : IsSupport (cycle d) C F)
    (k : X) (kf : k.val ∈ F) :
    (E.y ᵥ* V d k.val) ⬝ᵥ E'.x ≠ 0 ↔ (Y ∩ F).Nonempty := by
  have hx := (xs k.val).mp k.property
  have vf : V d k.val = vecMulVec (M.z ⟨k.val,kf⟩) M.y := M.first ⟨k.val, kf⟩
  rw [E.test, eval_row, vf, vecMul_vecMulVec, smul_dotProduct, smul_eq_mul] at hx
  rw [vf, vecMul_vecMulVec, smul_dotProduct, smul_eq_mul, adjacent_iff E' M ys fs]
  exact ⟨fun u => right_ne_zero_of_mul u, fun u => mul_ne_zero (left_ne_zero_of_mul hx) u⟩

/-- The opposite B column, attached to the B atom Y missed by the C
atom F of the triangle. The shared A atom R supplies the second label. -/
theorem opposite {G : Support r} (hx : X ∈ parts d 1) (hy : Y ∈ parts d 1)
    (hf : F ∈ parts d 2) (hr : R ∈ parts d 0) (yf : ¬(Y ∩ F).Nonempty)
    (E : AtomData d B X) (xs : IsSupport d B X)
    (E' : AtomData d B' Y) (ys : IsSupport d B' Y)
    (k : X) (kf : k.val ∈ F) (kr : k.val ∈ R) (g : Extra E G) :
    Opposite E G k E'.x := by
  have yr : (Y ∩ R).Nonempty := by
    by_contra miss
    exact h.aligned (by decide) (by decide) (by decide) hy hf hr yf miss
      ⟨k.val, mem_inter.mpr ⟨kf, kr⟩⟩
  obtain ⟨i, hi⟩ := yr
  obtain ⟨iy, ir⟩ := mem_inter.mp hi
  obtain ⟨T, ht, it⟩ := h.complete_edge (c := 2)
    (by decide) (by decide) (by decide) hy hr iy ir
  have ix : i ∉ X := by
    intro ix'
    have yx := h.separate 1 Y hy X hx ⟨i,mem_inter.mpr ⟨iy, ix'⟩⟩
    exact yf ⟨k.val,mem_inter.mpr ⟨yx.symm ▸ k.property,kf⟩⟩
  have outside : i ∉ G ∪ X := fun u =>
    (mem_union.mp u).elim (disjoint_left.mp (g.away T ht) it) ix
  obtain ⟨A, _, ⟨L⟩⟩ := a_data hr
  obtain ⟨c, _, hu⟩ := link_row L E xs k kr
  obtain ⟨b, _, he⟩ := opposite_direction L ys ⟨i,ir⟩ iy E'
  have hw := L.first ⟨i,ir⟩
  rw [cycle_U, cycle_V] at hw
  refine ⟨⟨i, b*c, outside, ?_⟩, ?_⟩
  · rw [hw, he, hu]
    ext u v
    simp only [Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · obtain ⟨C, fs, ⟨M⟩⟩ := c_data hf
    exact not_ne_iff.mp (mt (triangle_row E xs E' ys M fs k kf).mp yf)

theorem placed {G : Support r} (hx : X ∈ parts d 1) (E : AtomData d B X)
    (xs : IsSupport d B X) (g : Extra E G) :
    ∃ F ∈ neighbors X (parts d 2), G ⊆ plane d F := by
  obtain ⟨F, H, fh, pair⟩ := card_eq_two.mp
    (h.degree_two (b := 2) (c := 0) (by decide) (by decide) (by decide) hx)
  have fn' : F ∈ neighbors X (parts d 2) := by simp [pair]
  have hn' : H ∈ neighbors X (parts d 2) := by simp [pair]
  obtain ⟨hf, i, fi⟩ := mem_neighbors.mp fn'
  obtain ⟨hh, j, hj⟩ := mem_neighbors.mp hn'
  obtain ⟨ix, if'⟩ := mem_inter.mp fi
  obtain ⟨jx, jh⟩ := mem_inter.mp hj
  obtain ⟨R, hr, ir⟩ := h.complete_edge (c := 0)
    (by decide) (by decide) (by decide) hx hf ix if'
  obtain ⟨S, hs, js⟩ := h.complete_edge (c := 0)
    (by decide) (by decide) (by decide) hx hh jx jh
  obtain ⟨Y, ⟨hy, fy⟩, _⟩ := h.missing_one (b := 1) (c := 0)
    (by decide) (by decide) (by decide) hf
  obtain ⟨Z, ⟨hz, hz'⟩, _⟩ := h.missing_one (b := 1) (c := 0)
    (by decide) (by decide) (by decide) hh
  rw [inter_comm] at fy hz'
  obtain ⟨_, ys, ⟨E'⟩⟩ := b_data hy
  obtain ⟨_, zs, ⟨E''⟩⟩ := b_data hz
  obtain ⟨_, fs, ⟨M⟩⟩ := c_data hf
  obtain ⟨_, hs', ⟨N⟩⟩ := c_data hh
  have yo := opposite h hx hy hf hr fy E xs E' ys ⟨i,ix⟩ if' ir g
  have zo := opposite h hx hz hh hs hz' E xs E'' zs ⟨j,jx⟩ jh js g
  have yi := (triangle_row E xs E'' zs M fs ⟨i,ix⟩ if').mpr
    (diff_meets h (c := 0) (by decide) (by decide) (by decide) hh hf hz fh.symm hz')
  have zj := (triangle_row E xs E' ys N hs' ⟨j,jx⟩ jh).mpr
    (diff_meets h (c := 0) (by decide) (by decide) (by decide) hf hh hy fh fy)
  obtain ⟨_, _, _, T, hit, rows⟩ := g.data
  rcases choose_plane E T rows hit yo zo yi zj with hi | hj
  · exact assign h hx hr E xs ⟨i,ix⟩ ir (plane_of_zero E xs T ⟨i,ix⟩ hi)
  · exact assign h hx hs E xs ⟨j,jx⟩ js (plane_of_zero E xs T ⟨j,jx⟩ hj)

/-- If another single label lies on both possible planes for X, then
it belongs to both disjoint groups of X. -/
theorem no_common_single (seven : Seven d) (extras : Extras d)
    (hx : X ∈ parts d 1) (hy : Y ∈ parts d 1) (xy : X ≠ Y)
    {s t : Fin r} (ss : Single Y (parts d 2) s) (tt : Single X (parts d 2) t)
    (inside : ∀ F ∈ neighbors X (parts d 2), s ∈ plane d F) : False := by
  have st : s ≠ t := by
    intro eq
    subst t
    exact xy (h.separate 1 X hx Y hy ⟨s, mem_inter.mpr ⟨tt.1, ss.1⟩⟩)
  obtain ⟨_, xs, ⟨E⟩⟩ := b_data hx
  have forced (G : Support r) (g : Extra E G) : s ∈ G := by
    obtain ⟨F, fn', sub⟩ := placed h hx E xs g
    have fc := (mem_neighbors.mp fn').1
    exact seven_labels (plane_cap h seven fc) (h.triple 2 F fc) g.size (plane_contains fc)
      sub (single_mem h hx fn' t tt) (g.away F fc) (tt.2 F fc)
      (disjoint_left.mp g.group.outside tt.1) s (inside F fn') (ss.2 F fc) st
  obtain ⟨G, H, dis, g, u⟩ := extras E xs hx
    (h.part_size (a := 0) (b := 1) (by decide) (by decide) (by decide))
    (h.degree_two (c := 0) (by decide) (by decide) (by decide) hx)
  exact disjoint_left.mp dis (forced G g) (forced H u)

/-- The two projected groups and the seven-label estimate suffice to
recover every hypothesis in the final incidence obstruction. -/
theorem projections_seven (seven : Seven d) (extras : Extras d) :
    ∃ f, Projections d (parts d 1) (parts d 2) f (plane d) := by
  have chooseRow (X : Support r) :
      ∃ f : Row K, X ∈ parts d 1 → ∃ B, IsSupport d B X ∧
        ∃ E : AtomData d B X, f = row E.y := by
    by_cases hx : X ∈ parts d 1
    · obtain ⟨B, xs, ⟨E⟩⟩ := b_data hx
      exact ⟨row E.y, fun _ => ⟨B, xs, E, rfl⟩⟩
    · exact ⟨0, fun h' => (hx h').elim⟩
  choose f hf using chooseRow
  refine ⟨f, ⟨fun _ hc => ⟨plane_contains hc, plane_cap h seven hc⟩, ?_, ?_, ?_,
    fun _ hx _ hn => single_mem h hx hn, ?_⟩⟩
  · intro X hx i hi z hz
    obtain ⟨_, _, E, he⟩ := hf X hx
    rw [he, Placement.row_apply] at hz
    rw [E.first ⟨i,hi⟩, outer_mulVec, hz, zero_smul]
  · intro X hx Y hy xy
    obtain ⟨_, xs, E, he⟩ := hf X hx
    obtain ⟨_, ys, E', he'⟩ := hf Y hy
    rw [he, he']
    exact cross h hx hy xy E E' xs ys
  · intro X hx Y hy xy s t ss tt
    obtain ⟨_, xs, E, he⟩ := hf X hx
    obtain ⟨_, ys, E', he'⟩ := hf Y hy
    rw [he, he']
    refine ⟨E'.z ⟨s,ss.1⟩, E.z ⟨t,tt.1⟩, E'.z_ne _, ?_, ?_, ?_⟩
    · intro in_line
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp in_line
      refine no_common_single h seven extras hy hx xy.symm tt ss fun F _ => mem_plane.mpr ?_
      intro R hr _ A _ L
      have zero : L.y ⬝ᵥ E.z ⟨t,tt.1⟩ = 0 := by
        by_cases xr : (X ∩ R).Nonempty
        · exact single_zero h hx hr xr E xs L tt
        rw [inter_comm] at xr
        have ry := diff_meets h (c := 2) (by decide) (by decide) (by decide) hx hy hr xy xr
        rw [inter_comm] at ry
        rw [← hb, dotProduct_smul, single_zero h hy hr ry E' ys L ss, smul_zero]
      refine mem_labels.mpr fun z => ?_
      rw [E.first ⟨t,tt.1⟩, outer_mulVec, dotProduct_smul, zero, smul_zero]
    · intro z
      rw [E'.first ⟨s,ss.1⟩, outer_mulVec, Placement.row_apply]
    · intro z
      rw [E.first ⟨t,tt.1⟩, outer_mulVec, Placement.row_apply]
  · intro X hx size deg
    obtain ⟨_, xs, E, he⟩ := hf X hx
    obtain ⟨G, H, dis, g, u⟩ := extras E xs hx size deg
    rw [he]
    exact ⟨G, H, dis, g.group, u.group, placed h hx E xs g, placed h hx E xs u⟩

theorem exclude_seven (seven : Seven d) (extras : Extras d) : False := by
  obtain ⟨_, p⟩ := projections_seven h seven extras
  exact Groups.exclude d (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide) h p

end
end MatrixAlgebras.R017773.Frame
