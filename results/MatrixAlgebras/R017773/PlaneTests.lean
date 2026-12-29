import MatrixAlgebras.R017773.External

/-!
An alternative to the seven-label argument. Keep the entire tests,
including the entries on the original B atom. A test missing a paired
label is supported wholly in the corresponding A plane. The dimension
bound for tests in that plane precludes two such tests at a single B
atom. On the other hand, two B atoms meeting a C atom must then yield
two tests that are independent modulo that C atom.
-/

namespace MatrixAlgebras.R017773.PlaneTests

open Finset Matrix OpenTanuki MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Groups
open MatrixAlgebras.R017773.AtomGraph MatrixAlgebras.R017773.Frame MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.External

noncomputable section
variable {K : Type*} [Field K] {r : ℕ}
variable {d : SquareAlgorithm K r}
variable {R S X Y F H G : Support r} {A B C : Mat K} {l : Vec 3 K}

/-- A test wholly supported on a column plane, including all its
entries on the unshortened atom. -/
def Inside (d : SquareAlgorithm K r) (l : Vec 3 K) (M : Mat K) : Prop :=
  ∀ i ∈ outside d l, gamma d i M = 0

private def combine (M N P : Mat K) (v : Vec 3 K) : Mat K :=
  v 0 • M + v 1 • N + v 2 • P

private def coordinates (d : SquareAlgorithm K r) (M N P : Mat K)
    (i : Fin r) : Vec 3 K →ₗ[K] K where
  toFun v := v 0 * gamma d i M + v 1 * gamma d i N + v 2 * gamma d i P
  map_add' v w := by simp only [Pi.add_apply]; ring
  map_smul' c v := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private theorem coordinates_apply (M N P : Mat K) (i : Fin r) (v : Vec 3 K) :
    gamma d i (combine M N P v) =
      v 0 * gamma d i M + v 1 * gamma d i N + v 2 * gamma d i P := by
  change gammaForm d i (combine M N P v) = _
  rw [combine, map_add, map_add, map_smul, map_smul, map_smul]
  rfl

/-- A triangular evaluation pattern on three labels certifies a violation
of the two-dimensional upper bound. -/
theorem triangular (two : Two d) (hl : l ≠ 0) {M N P : Mat K} {i j k : Fin r}
    (m : Inside d l M) (n : Inside d l N) (p : Inside d l P)
    (im : gamma d i M ≠ 0) (in' : gamma d i N = 0) (ip : gamma d i P = 0)
    (jn : gamma d j N ≠ 0) (jp : gamma d j P = 0) (kp : gamma d k P ≠ 0) : False := by
  obtain ⟨I, size, det⟩ := two l hl
  have detects (v : Vec 3 K) (zero : ∀ i ∈ I, coordinates d M N P i v = 0) : v = 0 := by
    have hz : combine M N P v = 0 := by
      apply det
      · intro u hu
        rw [coordinates_apply, m u hu, n u hu, p u hu]
        simp
      · intro u hu
        rw [coordinates_apply]
        exact zero u hu
    have atLabel (u : Fin r) :
        v 0 * gamma d u M + v 1 * gamma d u N + v 2 * gamma d u P = 0 := by
      rw [← coordinates_apply, hz]
      simp [gamma]
    have h0 := atLabel i
    rw [in', ip, mul_zero, mul_zero, add_zero, add_zero] at h0
    have v0 := (mul_eq_zero.mp h0).resolve_right im
    have h1 := atLabel j
    rw [v0, jp, zero_mul, mul_zero, zero_add, add_zero] at h1
    have v1 := (mul_eq_zero.mp h1).resolve_right jn
    have h2 := atLabel k
    rw [v0, v1, zero_mul, zero_mul, zero_add, zero_add] at h2
    have v2 := (mul_eq_zero.mp h2).resolve_right kp
    funext u
    obtain rfl | rfl | rfl : u = 0 ∨ u = 1 ∨ u = 2 := by omega
    · exact v0
    · exact v1
    · exact v2
  obtain ⟨_, sub, card, _⟩ := exists_eval_basis_in I _ detects
  have ge := card_le_card sub
  rw [card] at ge
  simp [Vec, Module.finrank_fintype_fun_eq_card] at ge
  omega

theorem of_atom (hf : F ∈ parts d 2) (miss : ¬(F ∩ R).Nonempty)
    (hr : R ∈ parts d 0) (ha : IsSupport (cycle (cycle d)) A R)
    (L : AtomData (cycle (cycle d)) A R)
    (hc : IsSupport (cycle d) C F) : Inside d L.y C := by
  intro i hi
  have zero : i ∉ F := fun hif =>
    mem_compl.mp hi (mem_plane.mp (plane_contains hf hif) R hr miss A ha L)
  have hn := not_ne_iff.mp (mt (hc i).mpr zero)
  simpa only [gamma, beta, cycle_V] using hn

theorem gamma_mem (hc : IsSupport (cycle d) C F) (i : Fin r) :
    i ∈ F ↔ gamma d i C ≠ 0 := by
  simpa only [gamma, beta, cycle_V] using hc i

/-- Vanishing at a paired label puts the entire test, including the
original B atom contributions, on the plane of its A atom. -/
theorem of_miss (L : AtomData (cycle (cycle d)) A R)
    (E : AtomData d B X) (xs : IsSupport d B X) (k : X) (kr : k.val ∈ R)
    {a s : Vec 3 K} (T : Slice (d := d) X G a s) (hit : s ⬝ᵥ E.x ≠ 0)
    (zero : gamma d k.val (vecMulVec a s) = 0) : Inside d L.y (vecMulVec a s) := by
  have he := scaled_gamma d (E.last k) a s
  rw [zero, mul_zero] at he
  have hz := (mul_eq_zero.mp he.symm).resolve_right hit
  obtain ⟨c, hc, hu⟩ := link_row L E xs k kr
  intro i hi
  by_contra hn
  refine mem_compl.mp hi (mem_labels.mpr fun z => ?_)
  have kills : E.u k ⬝ᵥ (U d i *ᵥ z) = 0 := by
    rcases T.support i hn with ig | ix
    · exact plane_of_zero E xs T k hz i ig z
    · have ne : k ≠ (⟨i,ix⟩ : X) := fun e =>
        hn ((show k.val = i from congrArg Subtype.val e) ▸ zero)
      rw [dual_entry E k ⟨i,ix⟩, ite_eq_right ne, zero_mul]
  rw [hu, smul_dotProduct, smul_eq_mul] at kills
  exact (mul_eq_zero.mp kills).resolve_left hc

variable (rules : Rules (parts d))
include rules

private theorem no_both (two : Two d)
    (hr : R ∈ parts d 0) (ha : IsSupport (cycle (cycle d)) A R)
    (L : AtomData (cycle (cycle d)) A R)
    (E : AtomData d B X) (g : Extra E G) (h : Extra E H) (gh : Disjoint G H)
    {a s a' s' : Vec 3 K} (T : Slice (d := d) X G a s) (U : Slice (d := d) X H a' s')
    (tg : Inside d L.y (vecMulVec a s)) (uh : Inside d L.y (vecMulVec a' s')) : False := by
  obtain ⟨F, ⟨hf, rf⟩, _⟩ := rules.missing_one (b := 2) (c := 1)
    (by decide) (by decide) (by decide) hr
  rw [inter_comm] at rf
  obtain ⟨C, hc, _⟩ := c_data hf
  obtain ⟨i, ig⟩ := card_pos.mp (by rw [g.size]; decide : 0 < G.card)
  obtain ⟨j, jh⟩ := card_pos.mp (by rw [h.size]; decide : 0 < H.card)
  obtain ⟨k, kf⟩ := card_pos.mp (by rw [rules.triple 2 F hf]; decide : 0 < F.card)
  refine triangular two L.y_ne tg uh (of_atom hf rf hr ha L hc)
    (T.active _ ig) ?_ ?_ (U.active _ jh) ?_ ((gamma_mem hc k).mp kf)
  · exact not_ne_iff.mp fun hn => (U.support i hn).elim
      (disjoint_left.mp gh ig) (disjoint_left.mp T.disjoint ig)
  · exact not_ne_iff.mp fun hn =>
      disjoint_left.mp (g.away F hf) ((gamma_mem hc i).mpr hn) ig
  · exact not_ne_iff.mp fun hn =>
      disjoint_left.mp (h.away F hf) ((gamma_mem hc j).mpr hn) jh

private theorem zero_other (hx : X ∈ parts d 1) (hf : F ∈ parts d 2)
    (hs : S ∈ parts d 0) (miss : ¬(F ∩ S).Nonempty)
    (E : AtomData d B X) (xs : IsSupport d B X)
    (k m : X) (kf : k.val ∈ F) (ms : m.val ∈ S) (g : Extra E G)
    {a s w : Vec 3 K} (T : Slice (d := d) X G a s) (hit : s ⬝ᵥ E.x ≠ 0)
    (rows : ∀ i ∈ G, E.y ᵥ* V d i ∈ K ∙ w)
    (hn : gamma d k.val (vecMulVec a s) ≠ 0) : gamma d m.val (vecMulVec a s) = 0 := by
  obtain ⟨R, hr, kr⟩ := rules.complete_edge (c := 0)
    (by decide) (by decide) (by decide) hx hf k.property kf
  obtain ⟨H, hh, mh⟩ := rules.complete_edge (c := 2)
    (by decide) (by decide) (by decide) hx hs m.property ms
  have fh : F ≠ H := fun e => miss ⟨m.val,mem_inter.mpr ⟨e.symm ▸ mh,ms⟩⟩
  obtain ⟨Y, ⟨hy, fy⟩, _⟩ := rules.missing_one (b := 1) (c := 0)
    (by decide) (by decide) (by decide) hf
  obtain ⟨Z, ⟨hz, hz'⟩, _⟩ := rules.missing_one (b := 1) (c := 0)
    (by decide) (by decide) (by decide) hh
  rw [inter_comm] at fy hz'
  obtain ⟨_, ys, ⟨E'⟩⟩ := b_data hy
  obtain ⟨_, zs, ⟨E''⟩⟩ := b_data hz
  obtain ⟨_, fs, ⟨M⟩⟩ := c_data hf
  obtain ⟨_, hs', ⟨N⟩⟩ := c_data hh
  have yo := opposite rules hx hy hf hr fy E xs E' ys k kf kr g
  have zo := opposite rules hx hz hh hs hz' E xs E'' zs m mh ms g
  have yi := (triangle_row E xs E'' zs M fs k kf).mpr
    (diff_meets rules (c := 0) (by decide) (by decide) (by decide) hh hf hz fh.symm hz')
  have zj := (triangle_row E xs E' ys N hs' m mh).mpr
    (diff_meets rules (c := 0) (by decide) (by decide) (by decide) hf hh hy fh fy)
  rcases choose_plane E T rows hit yo zo yi zj with hi | hj
  · have he := scaled_gamma d (E.last k) a s
    rw [hi, zero_mul] at he
    exact (mul_ne_zero ((xs k.val).mp k.property) hn he).elim
  · have he := scaled_gamma d (E.last m) a s
    rw [hj, zero_mul] at he
    exact (mul_eq_zero.mp he).resolve_left ((xs m.val).mp m.property)

/-- For each B atom X meeting the C atom F, there is a test in the
plane of F whose support meets F exactly at the X label. -/
theorem one_label (two : Two d) (extras : Extras d)
    (hx : X ∈ parts d 1) (hf : F ∈ parts d 2) (hs : S ∈ parts d 0)
    (miss : ¬(F ∩ S).Nonempty) (L : AtomData (cycle (cycle d)) A S)
    {i : Fin r} (ix : i ∈ X) (if' : i ∈ F) :
    ∃ P, Inside d L.y P ∧ gamma d i P ≠ 0 ∧ ∀ j ∈ F, j ∉ X → gamma d j P = 0 := by
  have xs : (X ∩ S).Nonempty := by
    by_contra no
    exact rules.aligned (by decide) (by decide) (by decide) hs hx hf
      (by rw [inter_comm]; exact no) (by rw [inter_comm]; exact miss)
      ⟨i, mem_inter.mpr ⟨ix,if'⟩⟩
  obtain ⟨m, hm⟩ := xs
  obtain ⟨mx, ms⟩ := mem_inter.mp hm
  obtain ⟨_, es, ⟨E⟩⟩ := b_data hx
  have select {G : Support r} (g : Extra E G) {a s w : Vec 3 K} (T : Slice (d := d) X G a s)
      (hit : s ⬝ᵥ E.x ≠ 0) (rows : ∀ j ∈ G, E.y ᵥ* V d j ∈ K ∙ w)
      (hn : gamma d i (vecMulVec a s) ≠ 0) :
      ∃ P, Inside d L.y P ∧ gamma d i P ≠ 0 ∧ ∀ j ∈ F, j ∉ X → gamma d j P = 0 := by
    have hm := zero_other rules hx hf hs miss E es ⟨i,ix⟩ ⟨m,mx⟩ if' ms g T hit rows hn
    refine ⟨_, of_miss L E es ⟨m,mx⟩ ms T hit hm, hn, ?_⟩
    intro j jf jx
    exact not_ne_iff.mp fun nz => (T.support j nz).elim (disjoint_left.mp (g.away F hf) jf) jx
  obtain ⟨G, H, dis, g, h⟩ := extras E es hx
    (rules.part_size (a := 0) (b := 1) (by decide) (by decide) (by decide))
    (rules.degree_two (c := 0) (by decide) (by decide) (by decide) hx)
  obtain ⟨a, s, _, T, hit, rows⟩ := g.data
  obtain ⟨a', s', _, U, hit', rows'⟩ := h.data
  by_cases t0 : gamma d i (vecMulVec a s) = 0
  · by_cases u0 : gamma d i (vecMulVec a' s') = 0
    · obtain ⟨R, hr, ir⟩ := rules.complete_edge (c := 0)
        (by decide) (by decide) (by decide) hx hf ix if'
      obtain ⟨_, ha, ⟨N⟩⟩ := a_data hr
      exact (no_both rules two hr ha N E g h dis T U
        (of_miss N E es ⟨i,ix⟩ ir T hit t0) (of_miss N E es ⟨i,ix⟩ ir U hit' u0)).elim
    exact select h U hit' rows' u0
  exact select g T hit rows t0

/-- The full C test, followed by the test from each incident B atom,
gives a triangular matrix of evaluations on the three C labels. -/
theorem exclude (two : Two d) (extras : Extras d) : False := by
  obtain ⟨F, hf⟩ := rules.live 2
  obtain ⟨S, ⟨hs, miss⟩, _⟩ := rules.missing_one (b := 0) (c := 1)
    (by decide) (by decide) (by decide) hf
  obtain ⟨_, ha, ⟨L⟩⟩ := a_data hs
  obtain ⟨_, hc, _⟩ := c_data hf
  obtain ⟨i, ⟨if', out, _⟩, _⟩ := rules.single_label (b := 1) (c := 0)
    (by decide) (by decide) (by decide) hf
  obtain ⟨X,Y,xy,eq⟩ := card_eq_two.mp
    (rules.degree_two (b := 1) (c := 0) (by decide) (by decide) (by decide) hf)
  have xn : X ∈ neighbors F (parts d 1) := by simp [eq]
  have yn : Y ∈ neighbors F (parts d 1) := by simp [eq]
  obtain ⟨hx,j,hj⟩ := mem_neighbors.mp xn
  obtain ⟨hy,k,hk⟩ := mem_neighbors.mp yn
  obtain ⟨jf,jx⟩ := mem_inter.mp hj
  obtain ⟨kf,ky⟩ := mem_inter.mp hk
  have jy : j ∉ Y := fun u => xy (rules.separate 1 X hx Y hy ⟨j, mem_inter.mpr ⟨jx,u⟩⟩)
  obtain ⟨_, n, jn, nx⟩ := one_label rules two extras hx hf hs miss L jx jf
  obtain ⟨_, p, kp, py⟩ := one_label rules two extras hy hf hs miss L ky kf
  exact triangular two L.y_ne (of_atom hf miss hs ha L hc) n p ((gamma_mem hc i).mp if')
    (nx i if' (out X hx)) (py i if' (out Y hy)) jn (py j jf jy) kp

end
end MatrixAlgebras.R017773.PlaneTests
