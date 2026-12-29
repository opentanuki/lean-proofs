import OpenTanuki.Catalogue.MatMulCycle
import OpenTanuki.Tensor.IntRank
import OpenTanuki.Tensor.Substitution

/-!
An identity matrix from a rank splitting of one factor of a matrix multiplication algorithm.

The input matrices have shapes m by n and n by p. Coefficients of the output are
stored transposed as W. Thus U, V, W have shapes allowing the cyclic product U V W.
-/

namespace MatrixAlgebras.R017773.Split
open OpenTanuki Matrix

noncomputable section

variable {K : Type*} [Field K]
variable {m n p r : ℕ}
variable (d : Decomposition (Tensor.matMul (R := K) m n p) r)

/-- First input coefficients, reshaped in row-major order. -/
def U (i : Fin r) : Matrix (Fin m) (Fin n) K :=
  Matrix.of fun a b => d.a i (finProdFinEquiv (a,b))

/-- Second input coefficients, reshaped in row-major order. -/
def V (i : Fin r) : Matrix (Fin n) (Fin p) K :=
  Matrix.of fun c e => d.b i (finProdFinEquiv (c,e))

/-- Output coefficients, transposed into cyclic order. -/
def W (i : Fin r) : Matrix (Fin p) (Fin m) K :=
  Matrix.of fun e a => d.c i (finProdFinEquiv (a,e))

/-- An exact splitting of each first factor into as many summands as its rank. -/
structure Factors where
  A : (i : Fin r) → Matrix (Fin m) (Fin (U d i).rank) K
  B : (i : Fin r) → Matrix (Fin (U d i).rank) (Fin n) K
  mul : ∀ i, A i * B i = U d i

theorem exists_factors : Nonempty (Factors d) := by
  choose A B h using fun i => exists_matrix_rank_factorization (U d i)
  exact ⟨⟨A, B, h⟩⟩

abbrev Slots := (i : Fin r) × Fin (U d i).rank
abbrev Grid (m n p : ℕ) := Fin m × Fin n × Fin p

lemma card_slots : Fintype.card (Slots d) = ∑ i, (U d i).rank := by
  simp [Slots, Fintype.card_sigma]

lemma card_grid : Fintype.card (Grid m n p) = m * n * p := by
  simp [Grid, Nat.mul_assoc]

variable {d} (s : Factors d)

/-- Column indexed by the chosen column of A and the full second factor. -/
def left : Matrix (Grid m n p) (Slots d) K :=
  Matrix.of fun x i => s.A i.1 x.1 i.2 * V d i.1 x.2.1 x.2.2

/-- Row indexed by the matching row of B and the full output factor. -/
def right : Matrix (Slots d) (Grid m n p) K :=
  Matrix.of fun i x => s.B i.1 i.2 x.2.1 * W d i.1 x.2.2 x.1

/-- The coefficient equations identify the product of the two split arrays. -/
theorem split_identity : left s * right s = 1 := by
  ext ⟨a,c,e⟩ ⟨f,b,g⟩
  rw [Matrix.mul_apply, Fintype.sum_sigma]
  have h := d.coefficients (finProdFinEquiv (a,b)) (finProdFinEquiv (c,e))
    (finProdFinEquiv (f,g))
  rw [Tensor.matMul_apply] at h
  calc
    _ = ∑ i, U d i a b * V d i c e * W d i g f := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi := congrArg (fun M => M a b) (s.mul i)
      change (s.A i * s.B i) a b = U d i a b at hi
      rw [Matrix.mul_apply] at hi
      rw [← hi, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [left, right, Matrix.of_apply]
      ring
    _ = if a = f ∧ b = c ∧ e = g then 1 else 0 := h.symm
    _ = _ := by simp [Matrix.one_apply, eq_comm]

/-- The reverse product is idempotent. -/
theorem reverse_idempotent :
    (right s * left s) * (right s * left s) = right s * left s := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (left s), split_identity, Matrix.one_mul]

/-- The complement of the reverse product. -/
def defect : Matrix (Slots d) (Slots d) K := 1 - right s * left s

theorem left_defect : left s * defect s = 0 := by
  rw [defect, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, split_identity,
    Matrix.one_mul, sub_self]

theorem defect_right : defect s * right s = 0 := by
  rw [defect, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, split_identity,
    Matrix.mul_one, sub_self]

theorem left_rank : (left s).rank = m * n * p := by
  have h := Matrix.rank_mul_le_left (left s) (right s)
  rw [split_identity, Matrix.rank_one, card_grid] at h
  exact le_antisymm ((left s).rank_le_card_height.trans_eq card_grid) h

theorem right_rank : (right s).rank = m * n * p := by
  have h := Matrix.rank_mul_le_right (left s) (right s)
  rw [split_identity, Matrix.rank_one, card_grid] at h
  exact le_antisymm ((right s).rank_le_card_width.trans_eq card_grid) h

/-- The defect measures the excess of the first rank sum over the volume. -/
theorem defect_rank :
    m * n * p + (defect s).rank = ∑ i, (U d i).rank := by
  have hu := Matrix.rank_add_rank_le_card_of_mul_eq_zero (left_defect s)
  rw [left_rank, card_slots] at hu
  have hl := matrix_rank_add_le (right s * left s) (defect s)
  rw [defect, add_sub_cancel, Matrix.rank_one, card_slots] at hl
  exact le_antisymm hu (hl.trans <| Nat.add_le_add_right
    ((Matrix.rank_mul_le_left _ _).trans_eq (right_rank s)) _)

/-- Every algorithm has first rank sum at least m n p. -/
theorem rank_sum_le (d : Decomposition (Tensor.matMul (R := K) m n p) r) :
    m * n * p ≤ ∑ i, (U d i).rank := by
  obtain ⟨s⟩ := exists_factors d
  exact Nat.le.intro (defect_rank s)

/-- The first rank sum in a three by three algorithm is at least 27. -/
theorem rank_sum_27 (d : Decomposition (Tensor.matMul (R := K) 3 3 3) r) :
    27 ≤ ∑ i, (U d i).rank :=
  rank_sum_le d

/-- A matrix of rank zero has every column equal to zero. -/
lemma eq_zero_of_rank_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    (T : Matrix ι κ K) (ht : T.rank = 0) : T = 0 := by
  rw [Matrix.rank_eq_finrank_span_cols, Submodule.finrank_eq_zero] at ht
  ext i j
  have h : T.col j ∈ Submodule.span K (Set.range T.col) :=
    Submodule.subset_span (Set.mem_range_self j)
  rw [ht, Submodule.mem_bot] at h
  exact congrFun h i

/-- At the minimum first rank sum, the split arrays are inverses in both orders. -/
theorem reverse_identity (h : ∑ i, (U d i).rank = m * n * p) :
    right s * left s = 1 := by
  have hh := defect_rank s
  rw [h] at hh
  have hz : (defect s).rank = 0 := by omega
  exact (sub_eq_zero.mp (eq_zero_of_rank_zero (defect s) hz)).symm

/-- The blocks of the reverse product pair the two chosen splittings. -/
theorem reverse_entry (i j : Fin r) (x : Fin (U d i).rank) (y : Fin (U d j).rank) :
    (right s * left s) ⟨i,x⟩ ⟨j,y⟩ =
      (s.B i * V d j * W d i * s.A j) x y := by
  simp only [Matrix.mul_apply, Grid, Fintype.sum_prod_type, left, right, Matrix.of_apply,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  ring

/-- Under equality every diagonal block is an identity matrix. -/
theorem block_diag (h : ∑ i, (U d i).rank = m * n * p) (i : Fin r) :
    s.B i * V d i * W d i * s.A i = 1 := by
  ext x y
  rw [← reverse_entry, reverse_identity s h]
  simp [Matrix.one_apply]

/-- Under equality every off-diagonal block vanishes. -/
theorem block_off_diag (h : ∑ i, (U d i).rank = m * n * p) {i j : Fin r} (hij : i ≠ j) :
    s.B i * V d j * W d i * s.A j = 0 := by
  ext x y
  rw [← reverse_entry, reverse_identity s h]
  simp [hij]

/-- Both neighbouring ranks and both splitting ranks dominate the first rank. -/
theorem diagonal_ranks (h : ∑ i, (U d i).rank = m * n * p) (i : Fin r) :
    (U d i).rank ≤ (V d i).rank ∧ (U d i).rank ≤ (W d i).rank ∧
    (U d i).rank ≤ (s.A i).rank ∧ (U d i).rank ≤ (s.B i).rank := by
  have hb : (s.B i * V d i * W d i * s.A i).rank = (U d i).rank := by
    rw [block_diag s h, Matrix.rank_one, Fintype.card_fin]
  have h₁ := Matrix.rank_mul_le_left (s.B i * V d i * W d i) (s.A i)
  have h₂ := Matrix.rank_mul_le_right (s.B i * V d i * W d i) (s.A i)
  rw [hb] at h₁ h₂
  have h₃ := h₁.trans (Matrix.rank_mul_le_left _ _)
  exact ⟨h₃.trans (Matrix.rank_mul_le_right _ _), h₁.trans (Matrix.rank_mul_le_right _ _),
    h₂, h₃.trans (Matrix.rank_mul_le_left _ _)⟩

/-- A version of the neighbouring rank inequality independent of the chosen splitting. -/
theorem neighbor_ranks (h : ∑ i, (U d i).rank = m * n * p) (i : Fin r) :
    (U d i).rank ≤ (V d i).rank ∧ (U d i).rank ≤ (W d i).rank := by
  obtain ⟨t⟩ := exists_factors d
  have ht := diagonal_ranks t h i
  exact ⟨ht.1, ht.2.1⟩

/-- In a minimum-rank decomposition of any tensor the products of the first
two vectors are linearly independent. A nonzero dependence would allow one
output vector to be distributed among the other terms. -/
theorem pair_independent {T : Tensor m n p K} (D : Decomposition T r)
    (hmin : tensorRank T = r) :
    LinearIndependent K (fun t => Matrix.vecMulVec (D.a t) (D.b t)) := by
  rw [Fintype.linearIndependent_iff]
  intro w hw i
  by_contra hi
  let v : Fin r → Vec p K := fun t o => D.c t o - w t * ((w i)⁻¹ * D.c i o)
  have hv : ∀ o, v i o = 0 := by
    intro o
    simp [v, ← mul_assoc, hi]
  have he : T = ∑ t ∈ Finset.univ.erase i, Tensor.pure (D.a t) (D.b t) (v t) := by
    funext a b o
    have hz := congrArg (fun M => M a b) hw
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
      Matrix.zero_apply] at hz
    simp only [Finset.sum_apply, Tensor.pure]
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), hv, mul_zero, sub_zero]
    calc
      T a b o = (∑ t, D.a t a * D.b t b * D.c t o) -
          (∑ t, w t * (D.a t a * D.b t b)) * ((w i)⁻¹ * D.c i o) := by
        rw [hz, zero_mul, sub_zero, D.coefficients]
      _ = _ := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        dsimp [v]
        ring
  have hs := tensorRank_le_iff.mpr (hasDecomposition_of_finsetSum _ _ _ _ he)
  rw [hmin, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin] at hs
  have hr := i.isLt
  omega

/-- All three cyclic lists of pair products are independent. -/
theorem cyclic_pair_independent {T : Tensor m n p K} (D : Decomposition T r)
    (hmin : tensorRank T = r) :
    LinearIndependent K (fun t => Matrix.vecMulVec (D.a t) (D.b t)) ∧
    LinearIndependent K (fun t => Matrix.vecMulVec (D.b t) (D.c t)) ∧
    LinearIndependent K (fun t => Matrix.vecMulVec (D.c t) (D.a t)) :=
  ⟨pair_independent D hmin, pair_independent D.cycle (by simpa using hmin),
    pair_independent D.cycle.cycle (by simpa using hmin)⟩

/-- Every vector of every summand of a minimal decomposition is nonzero. -/
theorem nonzero_terms {T : Tensor m n p K} (D : Decomposition T r)
    (hmin : tensorRank T = r) (i : Fin r) :
    D.a i ≠ 0 ∧ D.b i ≠ 0 ∧ D.c i ≠ 0 := by
  obtain ⟨ha,hb,hc⟩ := cyclic_pair_independent D hmin
  refine ⟨fun h => ha.ne_zero i ?_, fun h => hb.ne_zero i ?_, fun h => hc.ne_zero i ?_⟩ <;>
    ext <;> simp [h]

/-- In particular the reshaped first factor has positive rank. -/
theorem first_rank_pos (d : Decomposition (Tensor.matMul (R := K) m n p) r)
    (hmin : tensorRank (Tensor.matMul (R := K) m n p) = r) (i : Fin r) :
    0 < (U d i).rank := by
  by_contra! hle
  have h := eq_zero_of_rank_zero _ (Nat.eq_zero_of_le_zero hle)
  apply (nonzero_terms d hmin i).1
  funext x
  obtain ⟨⟨a,b⟩, rfl⟩ := finProdFinEquiv.surjective x
  exact congrArg (fun M => M a b) h

/-- Off-diagonal vanishing bounds the sum of the ranks at any two different labels. -/
theorem two_first_ranks (h : ∑ i, (U d i).rank = m * n * p) {i j : Fin r} (hij : i ≠ j) :
    2 * ((U d i).rank + (U d j).rank) ≤ m + n + p := by
  obtain ⟨t⟩ := exists_factors d
  obtain ⟨_, hiW, _, hiB⟩ := diagonal_ranks t h i
  obtain ⟨hjV, _, hjA, _⟩ := diagonal_ranks t h j
  have hx := Matrix.rank_mul_ge (t.B i) (V d j)
  have hy := Matrix.rank_mul_ge (t.B i * V d j) (W d i)
  have hz := Matrix.rank_mul_ge (t.B i * V d j * W d i) (t.A j)
  rw [block_off_diag t h hij, Matrix.rank_zero] at hz
  simp only [Fintype.card_fin] at hx hy hz
  omega

section Three
variable (D : Decomposition (Tensor.matMul (R := K) 3 3 3) r)

/-- For length at most 22 and first rank sum 27, no first matrix is invertible.
This conclusion does not require minimality. -/
theorem first_rank_le_two (hr : r ≤ 22) (h : ∑ i, (U D i).rank = 27) (i : Fin r) :
    (U D i).rank ≤ 2 := by
  by_contra! hgt
  have hb : ∀ j, (U D j).rank ≤ 1 + if i = j then 2 else 0 := by
    intro j
    split
    · exact Matrix.rank_le_width (U D j)
    · rename_i hij
      have hh := two_first_ranks (d := D) h hij
      omega
  have hc := Finset.sum_le_sum (s := Finset.univ) fun j _ => hb j
  simp [h, Finset.sum_add_distrib] at hc
  omega

/-- At the minimum first rank sum the number of rank-two first factors is 27
minus the length, provided the algorithm is minimal and has length at most 22. -/
theorem count_rank_two (hr : r ≤ 22) (h : ∑ i, (U D i).rank = 27)
    (hmin : tensorRank (Tensor.matMul (R := K) 3 3 3) = r) :
    r + (Finset.univ.filter fun i => (U D i).rank = 2).card = 27 := by
  have he : ∀ i, (U D i).rank = 1 + if (U D i).rank = 2 then 1 else 0 := by
    intro i
    have hu := first_rank_le_two D hr h i
    have hl := first_rank_pos D hmin i
    split <;> omega
  have hm : (∑ i, (U D i).rank) = ∑ i, (1 + if (U D i).rank = 2 then 1 else 0 : ℕ) :=
    Finset.sum_congr rfl fun i _ => he i
  simpa [h, Finset.sum_add_distrib] using hm.symm

end Three

section Slices
variable (D : Decomposition (Tensor.matMul (R := K) m n p) r)

/-- Evaluation at a second-factor test, in trace coordinates. -/
def beta (B : Matrix (Fin p) (Fin n) K) (i : Fin r) :=
  ∑ c, ∑ g, V D i c g * B g c

/-- Contracting in the second mode gives a scalar identity matrix. -/
theorem slice_coeff (B : Matrix (Fin p) (Fin n) K)
    (a f : Fin m) (e : Fin p) (b : Fin n) :
    ∑ i, U D i a b * (beta D B i * W D i e f) = if a = f then B e b else 0 := by
  calc
    _ = ∑ c : Fin n, ∑ g : Fin p,
        (∑ i, U D i a b * V D i c g * W D i e f) * B g c := by
      simp only [beta, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun i _ => ?_
      ring
    _ = _ := by
      have hh (c : Fin n) (g : Fin p) :
          ∑ i, U D i a b * V D i c g * W D i e f =
          if a = f ∧ b = c ∧ g = e then 1 else 0 := by
        have h := D.coefficients (finProdFinEquiv (a,b)) (finProdFinEquiv (c,g))
          (finProdFinEquiv (f,e))
        rw [Tensor.matMul_apply] at h
        exact h.symm
      simp_rw [hh]
      by_cases h : a = f <;> simp [h, ite_and, ite_mul]

end Slices

section SliceFactorization

/-- Over a field, a rectangular right inverse is also a left inverse when
the two finite index types have equal cardinality. -/
lemma reverse_of_card_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {A : Matrix ι κ K} {B : Matrix κ ι K}
    (hab : A * B = 1) (hc : Fintype.card ι = Fintype.card κ) : B * A = 1 := by
  have hz : A * (1 - B * A) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hab, Matrix.one_mul, sub_self]
  have hm := Matrix.rank_add_rank_le_card_of_mul_eq_zero hz
  have ha := Matrix.rank_mul_le_left A B
  rw [hab, Matrix.rank_one, hc] at ha
  have : (1 - B * A).rank = 0 := by omega
  exact (sub_eq_zero.mp (eq_zero_of_rank_zero _ this)).symm

variable (D : Decomposition (Tensor.matMul (R := K) m n p) r)
variable (B : Matrix (Fin p) (Fin n) K) (S : Finset (Fin r))

/-- The support condition for a test on the second mode. -/
def IsSupport : Prop := ∀ i, i ∈ S ↔ beta D B i ≠ 0

def sliceZ (b : Fin n) : Matrix (Fin m) S K :=
  Matrix.of fun a i => U D i.1 a b

def sliceY (e : Fin p) : Matrix S (Fin m) K :=
  Matrix.of fun i f => beta D B i.1 * W D i.1 e f

/-- A slice of the identity factors through the support of the test. -/
theorem slice_factor (hs : IsSupport D B S) (e : Fin p) (b : Fin n) :
    sliceZ D S b * sliceY D B S e = B e b • (1 : Matrix (Fin m) (Fin m) K) := by
  ext a f
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
  simp only [sliceZ, sliceY, Matrix.of_apply, smul_eq_mul]
  rw [Finset.sum_coe_sort S (fun i => U D i a b * (beta D B i * W D i e f))]
  rw [Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by
    have hβ := not_ne_iff.mp (mt (hs i).mpr hi)
    simp [hβ])]
  rw [slice_coeff]
  split <;> simp

/-- Choose a nonzero entry as pivot and normalize the second array. -/
theorem slice_inverse (hs : IsSupport D B S) {e : Fin p} {b : Fin n}
    (hp : B e b ≠ 0) : sliceZ D S b * ((B e b)⁻¹ • sliceY D B S e) = 1 := by
  rw [Matrix.mul_smul, slice_factor D B S hs, smul_smul, inv_mul_cancel₀ hp, one_smul]

/-- Every nonzero second test has at least m nonzero evaluations. -/
theorem slice_weight (hs : IsSupport D B S) (hB : B ≠ 0) : m ≤ S.card := by
  obtain ⟨e,b,hp⟩ : ∃ e b, B e b ≠ 0 := by
    by_contra! h
    exact hB (Matrix.ext h)
  have h := Matrix.rank_mul_le_left (sliceZ D S b) ((B e b)⁻¹ • sliceY D B S e)
  rw [slice_inverse D B S hs hp, Matrix.rank_one, Fintype.card_fin] at h
  simpa using h.trans (sliceZ D S b).rank_le_card_width
end SliceFactorization

section Atom

variable (D : Decomposition (Tensor.matMul (R := K) m n p) r)
variable (B : Matrix (Fin p) (Fin n) K) (S : Finset (Fin r))

/-- At equality the test and its two neighbours are outer products. The
nonzero scalar of each summand is absorbed into the output factor. -/
structure AtomData where
  x : Fin p → K
  y : Fin n → K
  z : S → Fin m → K
  u : S → Fin m → K
  x_ne : x ≠ 0
  y_ne : y ≠ 0
  test : B = Matrix.vecMulVec x y
  first : ∀ i : S, U D i.1 = Matrix.vecMulVec (z i) y
  last : ∀ i : S, beta D B i.1 • W D i.1 = Matrix.vecMulVec x (u i)
  dual : ∀ i j : S, ∑ a, u i a * z j a = if i = j then 1 else 0
  complete : ∀ a b, ∑ i : S, z i a * u i b = if a = b then 1 else 0

/-- The minimum possible weight of a nonzero test forces dual bases in the
shared dimension, even for rectangular matrix multiplication. -/
theorem atom_of_weight [NeZero m] (hs : IsSupport D B S) (hw : S.card = m) :
    Nonempty (AtomData D B S) := by
  have hn : S.Nonempty := Finset.card_pos.mp (hw ▸ NeZero.pos m)
  obtain ⟨e,b,hp⟩ : ∃ e b, B e b ≠ 0 := by
    by_contra! h
    obtain ⟨i,hi⟩ := hn
    apply (hs i).mp hi
    simp [beta, h]
  let Z := sliceZ D S b
  let Y := (B e b)⁻¹ • sliceY D B S e
  let x := fun d => B d b
  let y := fun c => (B e b)⁻¹ * B e c
  have hZY : Z * Y = 1 := slice_inverse D B S hs hp
  have hYZ : Y * Z = 1 := reverse_of_card_eq hZY (by simp [hw])
  have hz (c : Fin n) : sliceZ D S c = y c • Z := by
    calc
      _ = (sliceZ D S c * Y) * Z := by rw [Matrix.mul_assoc, hYZ, Matrix.mul_one]
      _ = y c • Z := by
        dsimp only [Y, y]
        rw [Matrix.mul_smul, slice_factor D B S hs, smul_smul, Matrix.smul_mul,
          Matrix.one_mul]
  have hy (d : Fin p) : sliceY D B S d = x d • Y := by
    calc
      _ = Y * (Z * sliceY D B S d) := by rw [← Matrix.mul_assoc, hYZ, Matrix.one_mul]
      _ = x d • Y := by
        dsimp only [Z, x]
        rw [slice_factor D B S hs, Matrix.mul_smul, Matrix.mul_one]
  refine ⟨⟨x,y,(fun i a => Z a i),(fun i a => Y i a),?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro hx
    exact hp (congrFun hx e)
  · intro hn
    have ho := congrFun hn b
    simp [y, hp] at ho
  · ext d c
    have ht := slice_factor D B S hs d c
    rw [hz, hy, Matrix.smul_mul, Matrix.mul_smul, hZY, smul_smul] at ht
    have ht' := congrArg (fun M => M (0 : Fin m) (0 : Fin m)) ht
    simpa [Matrix.vecMulVec_apply, mul_comm] using ht'.symm
  · intro i
    ext a c
    have ht := congrArg (fun M => M a i) (hz c)
    simpa [sliceZ, Z, Matrix.vecMulVec_apply, mul_comm] using ht
  · intro i
    ext d a
    have ht := congrArg (fun M => M i a) (hy d)
    simpa [sliceY, Matrix.vecMulVec_apply] using ht
  · intro i j
    rw [← Matrix.mul_apply, hYZ, Matrix.one_apply]
  · intro a c
    rw [← Matrix.mul_apply, hZY, Matrix.one_apply]

end Atom

section Cyclic
variable (D : Decomposition (Tensor.matMul (R := K) m n p) r)

/-- Rotate all three factors, including the transpositions in row-major coordinates. -/
def cycle : Decomposition (Tensor.matMul (R := K) n p m) r where
  a := D.b
  b i := D.c i ∘ Tensor.rowMajorTranspose p m
  c i := D.a i ∘ Tensor.rowMajorTranspose n m
  coefficients x y z := by
    have hv := congrArg (fun T => T x y z) (Tensor.matMul_cycle_reindex (R := K) m n p).symm
    exact hv.trans (D.cycle.coefficients x (Tensor.rowMajorTranspose p m y)
      (Tensor.rowMajorTranspose n m z))

@[simp] theorem cycle_U : U (cycle D) = V D := rfl

@[simp] theorem cycle_V : V (cycle D) = W D := by
  funext i
  ext a b
  simp [cycle, V, W, Tensor.rowMajorTranspose]

@[simp] theorem cycle_W : W (cycle D) = U D := by
  funext i
  ext a b
  simp [cycle, U, W, Tensor.rowMajorTranspose]

/-- All three lists of ranks have the same volume lower bound. -/
theorem cyclic_rank_sums :
    m * n * p ≤ ∑ i, (U D i).rank ∧
    m * n * p ≤ ∑ i, (V D i).rank ∧
    m * n * p ≤ ∑ i, (W D i).rank := by
  refine ⟨rank_sum_le D, ?_, ?_⟩
  · simpa only [cycle_U, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      using rank_sum_le (cycle D)
  · simpa only [cycle_U, cycle_V, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      using rank_sum_le (cycle (cycle D))

end Cyclic

section Incidence
variable {D : Decomposition (Tensor.matMul (R := K) m n p) r}
variable {B : Matrix (Fin p) (Fin n) K} {C : Matrix (Fin m) (Fin p) K}
variable {S T : Finset (Fin r)}

lemma cycle_three : cycle (cycle (cycle D)) = D := by
  have ht (a b : ℕ) (u : Fin (a*b)) :
      Tensor.rowMajorTranspose b a (Tensor.rowMajorTranspose a b u) = u := by
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective u
    simp [Tensor.rowMajorTranspose]
  cases D
  simp [cycle, ht, Function.comp_def]

lemma nonzero_coord {u : Fin n → K} (hu : u ≠ 0) : ∃ i, u i ≠ 0 := by
  by_contra! h
  exact hu (funext h)

/-- A nonzero outer product fixes its first factor projectively. -/
lemma left_factor {x x' : Fin m → K} {y y' : Fin n → K} {t : K}
    (hx : x ≠ 0) (hy : y ≠ 0) (ht : t ≠ 0)
    (h : t • vecMulVec x y = vecMulVec x' y') :
    ∃ c : K, c ≠ 0 ∧ x' = c • x := by
  obtain ⟨i, hi⟩ := nonzero_coord hx
  obtain ⟨j, hj⟩ := nonzero_coord hy
  have he (a : Fin m) : t * (x a * y j) = x' a * y' j :=
    congrArg (fun M => M a j) h
  have hh : x' i * y' j ≠ 0 := (he i) ▸ mul_ne_zero ht (mul_ne_zero hi hj)
  have hj' := right_ne_zero_of_mul hh
  refine ⟨t * y j / y' j, div_ne_zero (mul_ne_zero ht hj) hj', ?_⟩
  funext a
  simp only [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj', ← he]
  ring

lemma AtomData.z_ne (E : AtomData D B S) (i : S) : E.z i ≠ 0 := by
  intro h
  have ht := E.dual i i
  simp [h] at ht

lemma AtomData.u_ne (E : AtomData D B S) (i : S) : E.u i ≠ 0 := by
  intro h
  have ht := E.dual i i
  simp [h] at ht

/-- An adjacent test has column on the corresponding basis direction. -/
theorem link_direction (E : AtomData D B S) (F : AtomData (cycle D) C T)
    (ht : IsSupport (cycle D) C T) (i : S) (hi : i.1 ∈ T) :
    ∃ c : K, c ≠ 0 ∧ F.x = c • E.z i := by
  apply left_factor (y' := F.u ⟨i.1, hi⟩) (E.z_ne i) E.y_ne ((ht _).mp hi)
  have hh := F.last ⟨i.1,hi⟩
  simpa only [cycle_W, E.first i] using hh

lemma test_prod {x : Fin p → K} {y : Fin n → K}
    {a : Fin n → K} {b : Fin p → K} :
    (∑ i, ∑ j, vecMulVec a b i j * vecMulVec x y j i) =
      OpenTanuki.dot b x * OpenTanuki.dot y a := by
  unfold OpenTanuki.dot
  rw [mul_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.vecMulVec_apply]
  ring

/-- Exact evaluation of a neighbouring test on an atom. -/
theorem linked_evaluation (E : AtomData D B S) (F : AtomData (cycle D) C T) (i : S) :
    beta D B i * beta (cycle D) C i =
      OpenTanuki.dot F.y E.x * OpenTanuki.dot (E.u i) F.x := by
  rw [← mul_comm (OpenTanuki.dot (E.u i) F.x), ← test_prod]
  rw [← E.last i, ← F.test]
  unfold beta
  simp only [cycle_V, Finset.mul_sum, Matrix.smul_apply, smul_eq_mul, mul_assoc]

end Incidence

section Edges
variable {D : Decomposition (Tensor.matMul (R := K) m n p) r}
variable {B : Matrix (Fin p) (Fin n) K} {C : Matrix (Fin m) (Fin p) K}
variable {S T : Finset (Fin r)}
variable (E : AtomData D B S) (F : AtomData (cycle D) C T)
variable (hs : IsSupport D B S) (ht : IsSupport (cycle D) C T)

lemma AtomData.detect (v : Fin m → K) (hv : v ≠ 0) (L : AtomData D B S) :
    ∃ i : S, OpenTanuki.dot (L.u i) v ≠ 0 := by
  by_contra! h
  apply hv
  funext a
  calc
    v a = ∑ b, (∑ i : S, L.z i a * L.u i b) * v b := by
      simp_rw [L.complete]
      simp [ite_mul]
    _ = ∑ i : S, L.z i a * OpenTanuki.dot (L.u i) v := by
      simp only [OpenTanuki.dot, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    _ = 0 := by simp [h]

include hs ht in
/-- A shared label requires the row of the next test to detect the current column. -/
theorem adjacent_iff : (S ∩ T).Nonempty ↔ OpenTanuki.dot F.y E.x ≠ 0 := by
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨his,hit⟩ := Finset.mem_inter.mp hi
    have h := mul_ne_zero ((hs i).mp his) ((ht i).mp hit)
    rw [linked_evaluation E F ⟨i,his⟩] at h
    exact left_ne_zero_of_mul h
  · intro hd
    obtain ⟨i,hi⟩ := E.detect F.x F.x_ne
    have h := mul_ne_zero hd hi
    rw [← linked_evaluation E F i] at h
    exact ⟨i.1, Finset.mem_inter.mpr ⟨i.2, (ht i.1).mpr (right_ne_zero_of_mul h)⟩⟩

include E F hs ht in
/-- At most one label is shared between tests from consecutive parts. -/
theorem thin : (S ∩ T).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  obtain ⟨his,hit⟩ := Finset.mem_inter.mp hi
  obtain ⟨hjs,hjt⟩ := Finset.mem_inter.mp hj
  obtain ⟨c,_,hc⟩ := link_direction E F ht ⟨i,his⟩ hit
  have hn := mul_ne_zero ((hs j).mp hjs) ((ht j).mp hjt)
  rw [linked_evaluation E F ⟨j,hjs⟩] at hn
  have hd := right_ne_zero_of_mul hn
  rw [hc] at hd
  by_contra hh
  apply hd
  calc
    _ = c * (∑ a, E.u ⟨j,hjs⟩ a * E.z ⟨i,his⟩ a) := by
      simp only [OpenTanuki.dot, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun a _ => by ring
    _ = 0 := by rw [E.dual]; simp [Ne.symm hh]

/-- When B and A share a label, the A basis column there is along the B column. -/
lemma opposite_direction {A : Matrix (Fin n) (Fin m) K} {R : Finset (Fin r)}
    (L : AtomData (cycle (cycle D)) A R) (hS : IsSupport D B S)
    (i : R) (hi : i.1 ∈ S) (E' : AtomData D B S) :
    ∃ c : K, c ≠ 0 ∧ E'.x = c • L.z i := by
  apply left_factor (y' := E'.u ⟨i.1,hi⟩) (L.z_ne i) L.y_ne ((hS _).mp hi)
  have hh := E'.last ⟨i.1,hi⟩
  have hl := L.first i
  rw [cycle_U, cycle_V] at hl
  rw [← hl]
  exact hh

lemma dot_smul {v w : Fin m → K} (c : K) :
    OpenTanuki.dot v (c • w) = c * OpenTanuki.dot v w := by
  simp only [OpenTanuki.dot, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun a _ => by ring

include E F hs ht in
/-- In a triangle of atomic supports all three edges have a common label. -/
theorem triangle {A : Matrix (Fin n) (Fin m) K} {R : Finset (Fin r)}
    (L : AtomData (cycle (cycle D)) A R) (hr : IsSupport (cycle (cycle D)) A R)
    (st : (S ∩ T).Nonempty) (sr : (S ∩ R).Nonempty) (tr : (T ∩ R).Nonempty) :
    (S ∩ T ∩ R).Nonempty := by
  have hst := (adjacent_iff E F hs ht).mp st
  have htr := (adjacent_iff F L ht hr).mp tr
  obtain ⟨i,hi⟩ := sr
  obtain ⟨his,hir⟩ := Finset.mem_inter.mp hi
  obtain ⟨c,_,hc⟩ := opposite_direction L hs ⟨i,hir⟩ his E
  rw [hc, dot_smul] at hst
  have hz := right_ne_zero_of_mul hst
  have hn : beta (cycle D) C i ≠ 0 := by
    have hl := L.first ⟨i,hir⟩
    rw [cycle_U, cycle_V] at hl
    unfold beta
    rw [cycle_V, hl, F.test, test_prod]
    exact mul_ne_zero htr hz
  exact ⟨i, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨his,(ht i).mpr hn⟩,hir⟩⟩

end Edges

section SamePart
variable {D : Decomposition (Tensor.matMul (R := K) m n p) r}
variable {B B' : Matrix (Fin p) (Fin n) K} {S S' : Finset (Fin r)}
variable (E : AtomData D B S) (F : AtomData D B' S')
variable (hs : IsSupport D B S) (ht : IsSupport D B' S')

include E F hs ht in
/-- Two tests in the same part that share a label are proportional. -/
theorem proportional_of_meet (h : (S ∩ S').Nonempty) :
    ∃ t : K, t ≠ 0 ∧ B' = t • B := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨his,hit⟩ := Finset.mem_inter.mp hi
  have hb := (hs i).mp his
  have hb' := (ht i).mp hit
  have hx : (beta D B' i / beta D B i) • vecMulVec E.x (E.u ⟨i,his⟩) =
      vecMulVec F.x (F.u ⟨i,hit⟩) := by
    rw [← E.last, ← F.last, smul_smul, div_mul_cancel₀ _ hb]
  have hy : (1 : K) • vecMulVec E.y (E.z ⟨i,his⟩) =
      vecMulVec F.y (F.z ⟨i,hit⟩) := by
    have hu := (E.first ⟨i,his⟩).symm.trans (F.first ⟨i,hit⟩)
    rw [one_smul]
    ext a b
    simpa only [Matrix.vecMulVec_apply, mul_comm] using congrArg (fun M => M b a) hu
  obtain ⟨c,hc,hx'⟩ := left_factor E.x_ne (E.u_ne _) (div_ne_zero hb' hb) hx
  obtain ⟨d,hd,hy'⟩ := left_factor E.y_ne (E.z_ne _) one_ne_zero hy
  refine ⟨c * d, mul_ne_zero hc hd, ?_⟩
  rw [F.test, E.test, hx', hy']
  ext a b
  simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  ring

include E F hs ht in
/-- Thus supports in one part are disjoint or equal. -/
theorem separate (h : (S ∩ S').Nonempty) : S = S' := by
  obtain ⟨t,ht',he⟩ := proportional_of_meet E F hs ht h
  ext i
  rw [hs i, ht i, he]
  have hh : beta D (t • B) i = t * beta D B i := by
    simp only [beta, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [hh]
  simp [ht']

end SamePart

section SupportFamilies

abbrev SquareAlgorithm (K : Type*) [Field K] (r : ℕ) :=
  Decomposition (Tensor.matMul (R := K) 3 3 3) r

variable (D : SquareAlgorithm K r)

/-- With 0, 1, 2 denoting A, B, C, rotate the chosen part to the second position. -/
def atPart (a : Fin 3) : SquareAlgorithm K r :=
  if a = 0 then cycle (cycle D) else if a = 1 then D else cycle D

theorem atPart_next (a : Fin 3) : atPart D (a+1) = cycle (atPart D a) := by
  obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  · change atPart D 1 = _
    simpa [atPart] using (cycle_three (D := D)).symm
  · change atPart D 2 = _
    simp [atPart]
  · change atPart D 0 = _
    simp [atPart]

/-- All supports of tests of weight three in the chosen part of an algorithm. -/
def parts (a : Fin 3) : Finset (Finset (Fin r)) := by
  classical
  exact Finset.univ.powerset.filter fun S =>
    S.card = 3 ∧ ∃ B, IsSupport (atPart D a) B S

lemma mem_parts (a : Fin 3) (S : Finset (Fin r)) :
    S ∈ parts D a ↔ S.card = 3 ∧ ∃ B, IsSupport (atPart D a) B S := by
  classical
  simp [parts]

theorem parts_triple (a : Fin 3) (S : Finset (Fin r)) (hs : S ∈ parts D a) : S.card = 3 :=
  ((mem_parts D a S).mp hs).1

lemma parts_data {a : Fin 3} {S : Finset (Fin r)} (hs : S ∈ parts D a) :
    ∃ B, IsSupport (atPart D a) B S ∧ Nonempty (AtomData (atPart D a) B S) := by
  obtain ⟨hw,B,hb⟩ := (mem_parts D a S).mp hs
  exact ⟨B,hb,atom_of_weight _ _ _ hb hw⟩

theorem parts_separate (a : Fin 3) (S : Finset (Fin r)) (hs : S ∈ parts D a)
    (T : Finset (Fin r)) (ht : T ∈ parts D a) (st : (S ∩ T).Nonempty) : S = T := by
  obtain ⟨B,hb,⟨E⟩⟩ := parts_data D hs
  obtain ⟨C,hc,⟨F⟩⟩ := parts_data D ht
  exact separate E F hb hc st

private theorem next_thin {a : Fin 3} {S T : Finset (Fin r)}
    (hs : S ∈ parts D a) (ht : T ∈ parts D (a+1)) : (S ∩ T).card ≤ 1 := by
  obtain ⟨B,hb,⟨E⟩⟩ := parts_data D hs
  have hm := parts_data D ht
  rw [atPart_next] at hm
  obtain ⟨C,hc,⟨F⟩⟩ := hm
  exact thin E F hb hc

theorem parts_thin (a b : Fin 3) (hab : a ≠ b)
    (S : Finset (Fin r)) (hs : S ∈ parts D a)
    (T : Finset (Fin r)) (ht : T ∈ parts D b) : (S ∩ T).card ≤ 1 := by
  obtain rfl | rfl : b = a+1 ∨ a = b+1 := by omega
  · exact next_thin D hs ht
  · rw [Finset.inter_comm]
    exact next_thin D ht hs

private theorem next_triangle {a : Fin 3} {S T R : Finset (Fin r)}
    (hs : S ∈ parts D a) (ht : T ∈ parts D (a+1)) (hr : R ∈ parts D (a+1+1))
    (st : (S ∩ T).Nonempty) (sr : (S ∩ R).Nonempty) (tr : (T ∩ R).Nonempty) :
    (S ∩ T ∩ R).Nonempty := by
  obtain ⟨B,hb,⟨E⟩⟩ := parts_data D hs
  have hm := parts_data D ht
  have hn := parts_data D hr
  rw [atPart_next] at hm
  rw [atPart_next, atPart_next] at hn
  obtain ⟨C,hc,⟨F⟩⟩ := hm
  obtain ⟨A,ha,⟨L⟩⟩ := hn
  exact triangle E F hb hc L ha st sr tr

theorem parts_triangle (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (S : Finset (Fin r)) (hs : S ∈ parts D a) (T : Finset (Fin r)) (ht : T ∈ parts D b)
    (R : Finset (Fin r)) (hr : R ∈ parts D c)
    (st : (S ∩ T).Nonempty) (sr : (S ∩ R).Nonempty) (tr : (T ∩ R).Nonempty) :
    (S ∩ T ∩ R).Nonempty := by
  obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ :
      (b = a+1 ∧ c = a+1+1) ∨ (c = a+1 ∧ b = a+1+1) := by omega
  · exact next_triangle D hs ht hr st sr tr
  · rw [Finset.inter_comm T R] at tr
    rw [Finset.inter_assoc, Finset.inter_comm T R, ← Finset.inter_assoc]
    exact next_triangle D hs hr ht sr st tr

end SupportFamilies

end
end MatrixAlgebras.R017773.Split
