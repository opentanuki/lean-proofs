import MatrixAlgebras.R017773.Groups

/-!
The local geometric placement step of the final incidence count. The goal is
to put an entire projected group on one of two planes prescribed by the
two triangular labels of a B atom.
-/

namespace MatrixAlgebras.R017773.Placement

open Finset Matrix OpenTanuki MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Groups

noncomputable section

variable {K : Type*} [Field K] {r : ℕ}
variable (d : Decomposition (Tensor.matMul (R := K) 3 3 3) r)

/-- Coefficient at a label in the product of two rank-one tests. -/
def wt (u z : Vec 3 K) (C : Mat K) (i : Fin r) : K :=
  (u ⬝ᵥ (U d i *ᵥ z)) * gamma d i C

theorem contraction (u z a s : Vec 3 K) :
    ∑ i, wt d u z (vecMulVec a s) i • V d i = (u ⬝ᵥ a) • vecMulVec z s := by
  ext c e
  calc
    _ = ∑ b, u b * (∑ i, (U d i *ᵥ z) b * V d i c e * gamma d i (vecMulVec a s)) := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, wt, dotProduct,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => ?_
      ring
    _ = _ := by
      simp_rw [projected_identity]
      simp only [Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, dotProduct, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring

theorem scaled_gamma {i : Fin r} {b : K} {x u : Vec 3 K}
    (fac : b • W d i = vecMulVec x u) (a s : Vec 3 K) :
    b * gamma d i (vecMulVec a s) = (u ⬝ᵥ a) * (s ⬝ᵥ x) := by
  unfold gamma dotProduct
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  refine Finset.sum_congr rfl fun f _ => ?_
  have hw := congrArg (fun M : Mat K => M g f) fac
  change b * W d i g f = x g * u f at hw
  rw [← mul_assoc, hw, vecMulVec_apply]
  ring

variable {d} {B : Mat K} {X G : Support r} (A : AtomData d B X)

/-- The dual basis makes all but one label of the atom disappear. -/
theorem dual_entry (k i : X) (z : Vec 3 K) :
    A.u k ⬝ᵥ (U d i.val *ᵥ z) = (if k = i then 1 else 0) * (A.y ⬝ᵥ z) := by
  rw [A.first, Matrix.dotProduct_mulVec, vecMul_vecMulVec, smul_dotProduct, smul_eq_mul]
  rw [show A.u k ⬝ᵥ A.z i = (if k = i then 1 else 0) from A.dual k i]

structure Slice (X G : Support r) (a s : Vec 3 K) : Prop where
  disjoint : Disjoint G X
  active : ∀ i ∈ G, gamma d i (vecMulVec a s) ≠ 0
  support : ∀ i, gamma d i (vecMulVec a s) ≠ 0 → i ∈ G ∨ i ∈ X
  independent : LinearIndependent K (fun i : G => V d i.val)

variable {a s : Vec 3 K}

theorem residual (T : Slice (d := d) X G a s) (k : X) (z : Vec 3 K) :
    ∑ i ∈ G, wt d (A.u k) z (vecMulVec a s) i • V d i =
      (A.u k ⬝ᵥ a) • vecMulVec z s -
        ((A.y ⬝ᵥ z) * gamma d k.val (vecMulVec a s)) • V d k.val := by
  let term (i : Fin r) := wt d (A.u k) z (vecMulVec a s) i • V d i
  have atom : ∑ i ∈ X, term i =
      ((A.y ⬝ᵥ z) * gamma d k.val (vecMulVec a s)) • V d k.val := by
    rw [← Finset.sum_coe_sort X term, Finset.sum_eq_single k]
    · simp [term, wt, dual_entry A]
    · intro i _ hi
      simp [term, wt, dual_entry A, hi.symm]
    · simp
  rw [eq_sub_iff_add_eq, ← atom]
  change ∑ i ∈ G, term i + ∑ i ∈ X, term i = _
  rw [← Finset.sum_union T.disjoint]
  rw [Finset.sum_subset (Finset.subset_univ (G ∪ X)) (fun i _ hi => by
    have hz := not_ne_iff.mp (mt (T.support i) (mt mem_union.mpr hi))
    simp [term, wt, hz])]
  exact contraction d (A.u k) z a s

/-- A vanishing coordinate of the column forces every Uᵢ in the group
to have image inside the corresponding plane. -/
theorem plane_of_zero (supp : IsSupport d B X) (T : Slice (d := d) X G a s)
    (k : X) (zero : A.u k ⬝ᵥ a = 0) :
    ∀ i ∈ G, ∀ z, A.u k ⬝ᵥ (U d i *ᵥ z) = 0 := by
  have he := scaled_gamma d (A.last k) a s
  rw [zero, zero_mul] at he
  have hg := (mul_eq_zero.mp he).resolve_left ((supp k.val).mp k.property)
  intro i hi z
  have eq : ∑ j : G, wt d (A.u k) z (vecMulVec a s) j.val • V d j.val = 0 := by
    rw [Finset.sum_coe_sort G (fun j => wt d (A.u k) z (vecMulVec a s) j • V d j)]
    rw [residual A T k z, zero, hg]
    simp
  have hp := Fintype.linearIndependent_iff.mp T.independent _ eq ⟨i, hi⟩
  exact (mul_eq_zero.mp hp).resolve_right (T.active i hi)

/-- The projected rows on a group supply the differences with either
paired row after applying the left form of the B atom. -/
theorem projected_difference (T : Slice (d := d) X G a s)
    (k : X) (z : Vec 3 K) {w : Vec 3 K}
    (rows : ∀ i ∈ G, A.y ᵥ* V d i ∈ K ∙ w) :
    (A.u k ⬝ᵥ a) • ((A.y ⬝ᵥ z) • s) -
      ((A.y ⬝ᵥ z) * gamma d k.val (vecMulVec a s)) • (A.y ᵥ* V d k.val) ∈ K ∙ w := by
  have hm := congrArg (fun M : Mat K => A.y ᵥ* M) (residual A T k z)
  simp only [vecMul_sum, vecMul_smul, vecMul_sub, vecMul_vecMulVec] at hm
  rw [← hm]
  exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (rows i hi)

/-- At a triangle label k of X, the other triangle using its first atom
supplies an output x (A.u k) outside X and the projected group. -/
structure Opposite (G : Support r) (k : X) (x : Vec 3 K) : Prop where
  other : ∃ (i : Fin r) (b : K), i ∉ G ∪ X ∧ b • W d i = vecMulVec x (A.u k)
  vanish : (A.y ᵥ* V d k.val) ⬝ᵥ x = 0

theorem row_zero (T : Slice (d := d) X G a s) {k : X} {x : Vec 3 K}
    (op : Opposite A G k x) (hk : A.u k ⬝ᵥ a ≠ 0) : s ⬝ᵥ x = 0 := by
  obtain ⟨i, b, hi, fac⟩ := op.other
  have hz := scaled_gamma d fac a s
  have h0 := not_ne_iff.mp (mt (T.support i) (mt mem_union.mpr hi))
  rw [h0, mul_zero] at hz
  exact (mul_eq_zero.mp hz.symm).resolve_left hk

private theorem row_independent {u v w x y : Vec 3 K} (hu : u ∈ K ∙ w) (hv : v ∈ K ∙ w)
    (ux : u ⬝ᵥ x = 0) (uy : u ⬝ᵥ y ≠ 0) (vx : v ⬝ᵥ x ≠ 0) : False := by
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
  rw [smul_dotProduct, smul_eq_mul] at ux uy vx
  have hb : b ≠ 0 := fun hz => uy (by rw [hz, zero_mul])
  exact vx (by rw [(mul_eq_zero.mp ux).resolve_left hb, mul_zero])

/-- If both paired coordinates were nonzero, two row differences in
the same one-space would be distinguished by two opposite columns. -/
theorem choose_plane (T : Slice (d := d) X G a s)
    {w x y : Vec 3 K} (rows : ∀ i ∈ G, A.y ᵥ* V d i ∈ K ∙ w) (hit : s ⬝ᵥ A.x ≠ 0)
    {k l : X} (opx : Opposite A G k x) (opy : Opposite A G l y)
    (kx : (A.y ᵥ* V d k.val) ⬝ᵥ y ≠ 0) (ly : (A.y ᵥ* V d l.val) ⬝ᵥ x ≠ 0) :
    A.u k ⬝ᵥ a = 0 ∨ A.u l ⬝ᵥ a = 0 := by
  by_contra! bad
  have sx := row_zero A T opx bad.1
  have sy := row_zero A T opy bad.2
  have gn (j : X) (hj : A.u j ⬝ᵥ a ≠ 0) : gamma d j.val (vecMulVec a s) ≠ 0 := by
    intro he
    have key := scaled_gamma d (A.last j) a s
    rw [he, mul_zero] at key
    exact mul_ne_zero hj hit key.symm
  obtain ⟨b, hb⟩ := Function.ne_iff.mp A.y_ne
  let z : Vec 3 K := Pi.single b 1
  have yz : A.y ⬝ᵥ z ≠ 0 := by rw [show z = Pi.single b 1 from rfl, dotProduct_single_one]; exact hb
  refine row_independent (projected_difference A T k z rows)
    (projected_difference A T l z rows) (x := x) (y := y) ?_ ?_ ?_
  · simp [sub_dotProduct, smul_dotProduct, sx, opx.vanish]
  · simp [sub_dotProduct, smul_dotProduct, sy, yz, gn k bad.1, kx]
  · simp [sub_dotProduct, smul_dotProduct, sx, yz, gn l bad.2, ly]

/-- The linear form represented by a row vector. -/
def row (v : Vec 3 K) : Row K where
  toFun z := v ⬝ᵥ z
  map_add' _ _ := dotProduct_add _ _ _
  map_smul' _ _ := dotProduct_smul _ _ _

@[simp] theorem row_apply (v z : Vec 3 K) : row v z = v ⬝ᵥ z := rfl

/-- A stationary triple outside the full C atoms, before choosing a plane. -/
structure Extra (E : AtomData d B X) (G : Support r) : Prop where
  size : G.card = 3
  away : ∀ F ∈ parts d 2, Disjoint F G
  direction : OneDirection d G (row E.y)
  data : ∃ a s w, Slice (d := d) X G a s ∧ s ⬝ᵥ E.x ≠ 0 ∧ ∀ i ∈ G, E.y ᵥ* V d i ∈ K ∙ w

def Extras (d : SquareAlgorithm K r) : Prop :=
  ∀ {X B} (E : AtomData d B X), IsSupport d B X → X ∈ parts d 1 →
    (parts d 2).card = 3 → (AtomGraph.neighbors X (parts d 2)).card = 2 →
    ∃ G H, Disjoint G H ∧ Extra E G ∧ Extra E H

theorem Extra.group {E : AtomData d B X} (h : Extra E G) :
    Group d X (parts d 2) (row E.y) G := by
  obtain ⟨a, s, _, T, _⟩ := h.data
  refine ⟨h.size, T.disjoint.symm, h.away, h.direction, vecMulVec a s, ?_, T.support⟩
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (by rw [h.size]; decide : 0 < G.card)
  intro hz
  exact T.active i hi (by simp [hz, gamma])

end
end MatrixAlgebras.R017773.Placement
