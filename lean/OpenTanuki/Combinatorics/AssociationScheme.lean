import Catalogue.Basic
import Catalogue.Properties.Basic
import OpenTanuki.LinearAlgebra.InverseCertificate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Trace
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.RingTheory.Artinian.Module
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-! Association schemes on `Fin n`: a labeling of the pairs of points by relations `R₀, …, R_d`,
where `R₀` is the diagonal, the transpose of a relation is a relation, and the number of paths
`x → z → y` through relations `i` and `j` depends only on the relation of `(x, y)`. These numbers
are the intersection numbers `p^k_{ij}`, computed at a representative pair found by search. The
Bose–Mesner algebra is the `StructAlg` with the intersection numbers as structure constants; it is
isomorphic to the span of the adjacency matrices, hence associative and unital, and it is
commutative exactly when the scheme is. The orbits of a transitive group on pairs form a scheme,
with one relation for each orbit.

A first eigenmatrix `P` of a commutative scheme has the values of the algebra homomorphisms of
the Bose–Mesner algebra as rows: `A_i = ∑_j P_{ji} E_j` for orthogonal idempotents `E_j`. The
multiplicities `m_j := trace E_j` and the valencies `k_i` satisfy the orthogonality relations
`∑_j m_j P_{ji} P_{jl'} = n k_i δ_{il}` and `∑_i P_{ji} P_{li'} / k_i = (n / m_j) δ_{jl}`, where `l'`
is the transposed relation; the second eigenmatrix is `Q := n P⁻¹`, with
`Q_{ij} = m_j P_{ji'} / k_i`; the multiplicities are positive integers. Two eigenmatrices differ by
a permutation of the rows. Every commutative scheme has an eigenmatrix over `ℂ`: its complex
Bose–Mesner algebra is closed under conjugate transposition, hence reduced, hence a product of
copies of `ℂ`, whose projections give the rows. An eigenmatrix certificate is a matrix with an
inverse whose rows are checked to be homomorphisms. -/

namespace OpenTanuki.Combinatorics

open Finset Matrix Catalogue

section PathCount

variable {n r : ℕ}

/-- The number of points `z` with `(x, z)` in relation `i` and `(z, y)` in relation `j`. -/
def pathCount (rel : Fin n → Fin n → Fin r) (i j : Fin r) (x y : Fin n) : ℕ :=
  (univ.filter fun z => rel x z = i ∧ rel z y = j).card

end PathCount

/-- An association scheme on `Fin n` with relations indexed by `Fin (d + 1)`: the relation `0` is
the diagonal, every relation is nonempty, the transpose of a relation is a relation, and the
number of paths through two given relations between the points of a pair depends only on the
relation of the pair. -/
structure AssocScheme (n : ℕ) where
  /-- The number of nondiagonal relations. -/
  d : ℕ
  /-- The index of the relation containing a pair of points. -/
  rel : Fin n → Fin n → Fin (d + 1)
  rel_eq_zero_iff : ∀ x y, rel x y = 0 ↔ x = y
  exists_rel_eq : ∀ k, ∃ x y, rel x y = k
  rel_swap_eq : ∀ x y x' y', rel x y = rel x' y' → rel y x = rel y' x'
  pathCount_eq : ∀ i j x y x' y', rel x y = rel x' y' →
    pathCount rel i j x y = pathCount rel i j x' y'

namespace AssocScheme

variable {n : ℕ} (s : AssocScheme n)

/-- The pairs of points of `Fin n`, listed row by row. -/
def pairs (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun x => (List.finRange n).map fun y => (x, y)

theorem mem_pairs (p : Fin n × Fin n) : p ∈ pairs n := by
  simp only [pairs, List.mem_flatMap, List.mem_finRange, List.mem_map, true_and]
  exact ⟨p.1, p.2, rfl⟩

section Check

variable {d : ℕ} (rel : Fin n → Fin n → Fin (d + 1))

/-- The first pair, in row-major order, with the given label. -/
def firstPair (k : Fin (d + 1)) : Option (Fin n × Fin n) :=
  (pairs n).find? fun p => decide (rel p.1 p.2 = k)

/-- Check the axioms of an association scheme for a labeling of pairs, comparing every pair
with the first pair of its label. -/
def checkScheme : Bool :=
  decide (∀ x y, rel x y = 0 ↔ x = y) && decide (∀ k, (firstPair rel k).isSome) &&
    decide (∀ x y, ∀ p ∈ firstPair rel (rel x y),
      rel y x = rel p.2 p.1 ∧ ∀ i j, pathCount rel i j x y = pathCount rel i j p.1 p.2)

variable {rel}

private theorem firstPair_rel {k : Fin (d + 1)} {p : Fin n × Fin n} (h : firstPair rel k = some p) :
    rel p.1 p.2 = k := by
  have h' := List.find?_some (p := fun p : Fin n × Fin n => decide (rel p.1 p.2 = k)) h
  exact of_decide_eq_true h'

/-- A labeling accepted by the check is an association scheme. -/
abbrev ofCheck (h : checkScheme rel = true) : AssocScheme n where
  d := d
  rel := rel
  rel_eq_zero_iff := by
    simp only [checkScheme, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1
  exists_rel_eq k := by
    simp only [checkScheme, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (h.1.2 k)
    exact ⟨p.1, p.2, firstPair_rel hp⟩
  rel_swap_eq x y x' y' hxy := by
    simp only [checkScheme, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (h.1.2 (rel x y))
    have h1 := (h.2 x y p hp).1
    rw [hxy] at hp
    exact h1.trans (h.2 x' y' p hp).1.symm
  pathCount_eq i j x y x' y' hxy := by
    simp only [checkScheme, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (h.1.2 (rel x y))
    have h1 := (h.2 x y p hp).2 i j
    rw [hxy] at hp
    exact h1.trans ((h.2 x' y' p hp).2 i j).symm

@[simp] theorem ofCheck_rel (h : checkScheme rel = true) : (ofCheck h).rel = rel := rfl

end Check

private theorem isSome_find (k : Fin (s.d + 1)) :
    ((pairs n).find? fun p => decide (s.rel p.1 p.2 = k)).isSome := by
  obtain ⟨x, y, h⟩ := s.exists_rel_eq k
  exact List.find?_isSome.mpr ⟨(x, y), mem_pairs _, by simpa using h⟩

/-- The first pair, in row-major order, of the relation `k`. -/
def representative (k : Fin (s.d + 1)) : Fin n × Fin n :=
  ((pairs n).find? fun p => decide (s.rel p.1 p.2 = k)).get (s.isSome_find k)

@[simp] theorem rel_representative (k : Fin (s.d + 1)) :
    s.rel (s.representative k).1 (s.representative k).2 = k := by
  have h := List.find?_some (Option.eq_some_of_isSome (s.isSome_find k))
  exact of_decide_eq_true h

/-- The intersection number `p^k_{ij}`: the number of points `z` with `(x, z) ∈ R_i` and
`(z, y) ∈ R_j` for a pair `(x, y) ∈ R_k`. -/
def intersectionNumber (i j k : Fin (s.d + 1)) : ℕ :=
  pathCount s.rel i j (s.representative k).1 (s.representative k).2

/-- The intersection number at the relation of a pair counts the paths between its points. -/
theorem intersectionNumber_rel (i j : Fin (s.d + 1)) (x y : Fin n) :
    s.intersectionNumber i j (s.rel x y) = pathCount s.rel i j x y :=
  s.pathCount_eq i j _ _ x y (s.rel_representative _)

@[simp] theorem rel_self (x : Fin n) : s.rel x x = 0 := (s.rel_eq_zero_iff x x).mpr rfl

/-- The transpose of a relation. -/
def transpose (k : Fin (s.d + 1)) : Fin (s.d + 1) :=
  s.rel (s.representative k).2 (s.representative k).1

theorem rel_swap (x y : Fin n) : s.rel y x = s.transpose (s.rel x y) :=
  s.rel_swap_eq x y _ _ (s.rel_representative _).symm

@[simp] theorem transpose_rel (x y : Fin n) : s.transpose (s.rel x y) = s.rel y x :=
  (s.rel_swap x y).symm

@[simp] theorem transpose_transpose (k : Fin (s.d + 1)) : s.transpose (s.transpose k) = k := by
  obtain ⟨x, y, rfl⟩ := s.exists_rel_eq k
  rw [transpose_rel, transpose_rel]

theorem transpose_injective : Function.Injective s.transpose :=
  Function.LeftInverse.injective s.transpose_transpose

@[simp] theorem transpose_zero : s.transpose 0 = 0 := by
  obtain ⟨x, -, -⟩ := s.exists_rel_eq 0
  rw [← s.rel_self x, transpose_rel]

/-- The transposition of relations as a permutation. -/
def transposePerm : Equiv.Perm (Fin (s.d + 1)) :=
  Function.Involutive.toPerm s.transpose s.transpose_transpose

theorem transpose_eq_iff (i j : Fin (s.d + 1)) : s.transpose i = j ↔ i = s.transpose j := by
  constructor
  · rintro rfl; rw [transpose_transpose]
  · rintro rfl; rw [transpose_transpose]

/-- The valency `k_i`: the number of points in relation `i` with a given point. -/
def valency (i : Fin (s.d + 1)) : ℕ := s.intersectionNumber i (s.transpose i) 0

theorem valency_eq_card (i : Fin (s.d + 1)) (x : Fin n) :
    s.valency i = (univ.filter fun z => s.rel x z = i).card := by
  rw [valency, ← s.rel_self x, intersectionNumber_rel, pathCount]
  congr 1
  refine Finset.filter_congr fun z _ => ?_
  rw [s.rel_swap x z]
  constructor
  · exact fun h => h.1
  · exact fun h => ⟨h, by rw [h]⟩

theorem valency_pos (i : Fin (s.d + 1)) : 0 < s.valency i := by
  obtain ⟨x, y, h⟩ := s.exists_rel_eq i
  rw [s.valency_eq_card i x]
  exact Finset.card_pos.mpr ⟨y, by simp [h]⟩

include s in
theorem card_pos : 0 < n := by
  obtain ⟨x, -, -⟩ := s.exists_rel_eq 0
  exact Fin.pos x

/-- Every relation has as many pairs as its transpose, so their valencies agree. -/
theorem valency_transpose (i : Fin (s.d + 1)) : s.valency (s.transpose i) = s.valency i := by
  have hl : ∑ x : Fin n, s.valency i = ∑ x : Fin n, (univ.filter fun z => s.rel x z = i).card :=
    Finset.sum_congr rfl fun x _ => s.valency_eq_card i x
  have hr : ∑ z : Fin n, s.valency (s.transpose i) =
      ∑ z : Fin n, (univ.filter fun x => s.rel z x = s.transpose i).card :=
    Finset.sum_congr rfl fun z _ => s.valency_eq_card _ z
  have hc : ∑ x : Fin n, (univ.filter fun z => s.rel x z = i).card =
      ∑ z : Fin n, (univ.filter fun x => s.rel z x = s.transpose i).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => ?_
    exact if_congr (by rw [s.rel_swap z x, transpose_eq_iff]) rfl rfl
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hl hr
  exact Nat.eq_of_mul_eq_mul_left s.card_pos (hr.trans (hc.symm.trans hl.symm))

/-- The intersection numbers `p^k_{0j}` are those of the identity. -/
theorem intersectionNumber_zero_left (j k : Fin (s.d + 1)) :
    s.intersectionNumber 0 j k = if j = k then 1 else 0 := by
  obtain ⟨x, y, rfl⟩ := s.exists_rel_eq k
  rw [intersectionNumber_rel, pathCount]
  have hf : (univ.filter fun z => s.rel x z = 0 ∧ s.rel z y = j) =
      if j = s.rel x y then {x} else ∅ := by
    ext z
    simp only [mem_filter, mem_univ, true_and, s.rel_eq_zero_iff]
    split_ifs with h
    · simp only [mem_singleton]
      exact ⟨fun h' => h'.1.symm, fun h' => ⟨h'.symm, h' ▸ h.symm⟩⟩
    · simp only [Finset.notMem_empty, iff_false, not_and]
      rintro rfl h'
      exact h h'.symm
  rw [hf]
  split_ifs <;> simp

/-- The intersection numbers `p^k_{i0}` are those of the identity. -/
theorem intersectionNumber_zero_right (i k : Fin (s.d + 1)) :
    s.intersectionNumber i 0 k = if i = k then 1 else 0 := by
  obtain ⟨x, y, rfl⟩ := s.exists_rel_eq k
  rw [intersectionNumber_rel, pathCount]
  have hf : (univ.filter fun z => s.rel x z = i ∧ s.rel z y = 0) =
      if i = s.rel x y then {y} else ∅ := by
    ext z
    simp only [mem_filter, mem_univ, true_and, s.rel_eq_zero_iff]
    split_ifs with h
    · simp only [mem_singleton]
      exact ⟨fun h' => h'.2, fun h' => ⟨h' ▸ h.symm, h'⟩⟩
    · simp only [Finset.notMem_empty, iff_false, not_and]
      rintro h' rfl
      exact h h'.symm
  rw [hf]
  split_ifs <;> simp

/-- The intersection numbers `p^0_{ij}` are the valencies on transposed pairs. -/
theorem intersectionNumber_at_zero (i j : Fin (s.d + 1)) :
    s.intersectionNumber i j 0 = if j = s.transpose i then s.valency i else 0 := by
  obtain ⟨x, -, -⟩ := s.exists_rel_eq 0
  rw [← s.rel_self x, intersectionNumber_rel, pathCount]
  split_ifs with h
  · rw [s.valency_eq_card i x]
    congr 1
    refine Finset.filter_congr fun z _ => ?_
    rw [s.rel_swap x z, h]
    exact ⟨fun h' => h'.1, fun h' => ⟨h', by rw [h']⟩⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro z - ⟨h1, h2⟩
    rw [s.rel_swap x z, h1] at h2
    exact h h2.symm

section Adjacency

variable (R : Type*) [Semiring R]

/-- The adjacency matrix of a relation. -/
def adjacency (i : Fin (s.d + 1)) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun x y => if s.rel x y = i then 1 else 0

@[simp] theorem adjacency_apply (i : Fin (s.d + 1)) (x y : Fin n) :
    s.adjacency R i x y = if s.rel x y = i then 1 else 0 := rfl

private theorem sum_boole_mul (p q : Fin n → Prop) [DecidablePred p] [DecidablePred q] :
    ∑ z, (if p z then (1 : R) else 0) * (if q z then 1 else 0) =
      ((univ.filter fun z => p z ∧ q z).card : R) := by
  simp only [ite_mul, one_mul, zero_mul, ← ite_and]
  rw [Finset.sum_boole]

/-- Adjacency matrices multiply with the intersection numbers as structure constants. -/
theorem adjacency_mul_adjacency (i j : Fin (s.d + 1)) :
    s.adjacency R i * s.adjacency R j = ∑ k, (s.intersectionNumber i j k : R) • s.adjacency R k := by
  ext x y
  rw [Matrix.mul_apply, Matrix.sum_apply]
  simp only [adjacency_apply]
  rw [sum_boole_mul, ← pathCount, ← intersectionNumber_rel]
  simp only [Matrix.smul_apply, adjacency_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, mem_univ, ↓reduceIte]

/-- The adjacency matrix of the diagonal relation is the identity. -/
theorem adjacency_zero : s.adjacency R 0 = 1 := by
  ext x y
  rw [adjacency_apply, Matrix.one_apply]
  exact if_congr (s.rel_eq_zero_iff x y) rfl rfl

/-- The transpose of an adjacency matrix is the adjacency matrix of the transposed relation. -/
theorem transpose_adjacency (i : Fin (s.d + 1)) :
    (s.adjacency R i)ᵀ = s.adjacency R (s.transpose i) := by
  ext x y
  rw [Matrix.transpose_apply, adjacency_apply, adjacency_apply]
  exact if_congr (by rw [s.rel_swap x y, transpose_eq_iff]) rfl rfl

/-- The adjacency matrices add up to the matrix of ones. -/
theorem sum_adjacency : ∑ i, s.adjacency R i = Matrix.of fun _ _ => 1 := by
  ext x y
  rw [Matrix.sum_apply]
  simp only [adjacency_apply, Finset.sum_ite_eq, mem_univ, ↓reduceIte, Matrix.of_apply]

/-- Only the diagonal relation has nonzero trace, equal to the number of points. -/
theorem trace_adjacency (i : Fin (s.d + 1)) :
    (s.adjacency R i).trace = if i = 0 then (n : R) else 0 := by
  simp only [Matrix.trace, Matrix.diag, adjacency_apply, rel_self]
  by_cases h : i = 0
  · subst h; simp
  · rw [ite_eq_right h, Finset.sum_eq_zero fun x _ => ite_eq_right (Ne.symm h)]

/-- Every row of an adjacency matrix sums to the valency. -/
theorem adjacency_mulVec_one (i : Fin (s.d + 1)) :
    s.adjacency R i *ᵥ (fun _ => 1) = fun _ => (s.valency i : R) := by
  funext x
  simp only [Matrix.mulVec, dotProduct, adjacency_apply, mul_one]
  rw [Finset.sum_boole, s.valency_eq_card i x]

/-- The valencies satisfy the product rule `k_i k_j = ∑_k p^k_{ij} k_k`. -/
theorem valency_mul_valency (i j : Fin (s.d + 1)) :
    (s.valency i : R) * s.valency j = ∑ k, (s.intersectionNumber i j k : R) * s.valency k := by
  obtain ⟨x, -, -⟩ := s.exists_rel_eq 0
  have h := congrFun (congrArg (· *ᵥ (fun _ => (1 : R))) (s.adjacency_mul_adjacency R i j)) x
  simp only [← Matrix.mulVec_mulVec, adjacency_mulVec_one, Matrix.sum_mulVec,
    Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
  rw [← h]
  simp only [Matrix.mulVec, dotProduct, adjacency_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    ← s.valency_eq_card i x]

end Adjacency

/-- A scheme is commutative when `p^k_{ij} = p^k_{ji}` for all relations. -/
def IsCommutative : Prop := ∀ i j k, s.intersectionNumber i j k = s.intersectionNumber j i k

instance : Decidable s.IsCommutative := by
  unfold IsCommutative
  infer_instance

/-- The entry of a product of two adjacency matrices at a pair of relation `k`. -/
theorem adjacency_mul_adjacency_representative (R : Type*) [Semiring R] (i j k : Fin (s.d + 1)) :
    (s.adjacency R i * s.adjacency R j) (s.representative k).1 (s.representative k).2 =
      s.intersectionNumber i j k := by
  rw [adjacency_mul_adjacency, Matrix.sum_apply]
  simp only [Matrix.smul_apply, adjacency_apply, rel_representative, smul_eq_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, mem_univ, ↓reduceIte]

/-- A scheme is commutative exactly when its adjacency matrices commute. -/
theorem isCommutative_iff_commute (R : Type*) [Semiring R] [CharZero R] :
    s.IsCommutative ↔ ∀ i j, s.adjacency R i * s.adjacency R j = s.adjacency R j * s.adjacency R i := by
  constructor
  · intro h i j
    rw [adjacency_mul_adjacency, adjacency_mul_adjacency]
    exact Finset.sum_congr rfl fun k _ => by rw [h i j k]
  · intro h i j k
    have hk := congrArg (fun M => M (s.representative k).1 (s.representative k).2) (h i j)
    simp only [adjacency_mul_adjacency_representative] at hk
    exact_mod_cast hk

section BoseMesner

variable (R : Type*) [CommRing R]

/-- The structure tensor of the Bose–Mesner algebra: the intersection numbers `p^k_{ij}`. -/
def tensor : Tensor (s.d + 1) (s.d + 1) (s.d + 1) R := fun i j k => (s.intersectionNumber i j k : R)

/-- The Bose–Mesner algebra over `R`, with basis the adjacency matrices `A_0, …, A_d` and
product `A_i A_j = ∑_k p^k_{ij} A_k`. -/
abbrev BoseMesner : Type _ := StructAlg R (s.tensor R)

/-- The coordinates of an element of the Bose–Mesner algebra in the basis `A_0, …, A_d`. -/
def coord : s.BoseMesner R ≃ₗ[R] (Fin (s.d + 1) → R) := StructAlg.equivFun

theorem coord_mul (x y : s.BoseMesner R) (k : Fin (s.d + 1)) :
    s.coord R (x * y) k = ∑ i, ∑ j, (s.intersectionNumber i j k : R) * s.coord R x i * s.coord R y j :=
  rfl

theorem coord_basis (i k : Fin (s.d + 1)) :
    s.coord R (StructAlg.basis i) k = if i = k then 1 else 0 :=
  StructAlg.basis_apply i k

/-- The matrix `∑_i x_i A_i` of an element of the Bose–Mesner algebra. -/
def toMatrix : s.BoseMesner R →ₗ[R] Matrix (Fin n) (Fin n) R where
  toFun x := Matrix.of fun u v => s.coord R x (s.rel u v)
  map_add' x y := by ext; simp only [map_add, Pi.add_apply, Matrix.of_apply, Matrix.add_apply]
  map_smul' c x := by
    ext; simp only [map_smul, Pi.smul_apply, Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply]

@[simp] theorem toMatrix_apply (x : s.BoseMesner R) (u v : Fin n) :
    s.toMatrix R x u v = s.coord R x (s.rel u v) := rfl

theorem toMatrix_eq_sum (x : s.BoseMesner R) :
    s.toMatrix R x = ∑ i, s.coord R x i • s.adjacency R i := by
  ext u v
  rw [Matrix.sum_apply]
  simp only [toMatrix_apply, Matrix.smul_apply, adjacency_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, mem_univ, ↓reduceIte]

theorem toMatrix_basis (i : Fin (s.d + 1)) :
    s.toMatrix R (StructAlg.basis i) = s.adjacency R i := by
  ext u v
  rw [toMatrix_apply, adjacency_apply, coord_basis]
  exact if_congr eq_comm rfl rfl

theorem toMatrix_injective : Function.Injective (s.toMatrix R) := by
  intro x y h
  apply (s.coord R).injective
  funext k
  have hk := congrArg (fun M => M (s.representative k).1 (s.representative k).2) h
  simpa only [toMatrix_apply, rel_representative] using hk

/-- The matrix of a product is the product of the matrices. -/
theorem toMatrix_mul (x y : s.BoseMesner R) :
    s.toMatrix R (x * y) = s.toMatrix R x * s.toMatrix R y := by
  ext u v
  rw [toMatrix_apply, coord_mul, Matrix.mul_apply]
  simp only [toMatrix_apply]
  let f : Fin n → Fin (s.d + 1) → Fin (s.d + 1) → R := fun z i j =>
    ((if s.rel u z = i then (1 : R) else 0) * (if s.rel z v = j then 1 else 0)) *
      (s.coord R x i * s.coord R y j)
  have hz (z : Fin n) : s.coord R x (s.rel u z) * s.coord R y (s.rel z v) = ∑ i, ∑ j, f z i j := by
    rw [Finset.sum_eq_single (s.rel u z) (fun b _ hb => by simp [f, Ne.symm hb]) (by simp)]
    rw [Finset.sum_eq_single (s.rel z v) (fun b _ hb => by simp [f, Ne.symm hb]) (by simp)]
    simp [f]
  calc ∑ i, ∑ j, (s.intersectionNumber i j (s.rel u v) : R) * s.coord R x i * s.coord R y j
      = ∑ i, ∑ j, ∑ z, f z i j := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [f]
        rw [← Finset.sum_mul, sum_boole_mul, ← pathCount, ← intersectionNumber_rel, mul_assoc]
    _ = ∑ i, ∑ z, ∑ j, f z i j := Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ z, ∑ i, ∑ j, f z i j := Finset.sum_comm
    _ = ∑ z, s.coord R x (s.rel u z) * s.coord R y (s.rel z v) :=
        Finset.sum_congr rfl fun z _ => (hz z).symm

theorem toMatrix_one_basis : s.toMatrix R (StructAlg.basis 0) = 1 := by
  rw [toMatrix_basis, adjacency_zero]

theorem basis_zero_mul (x : s.BoseMesner R) : StructAlg.basis 0 * x = x :=
  s.toMatrix_injective R (by rw [toMatrix_mul, toMatrix_one_basis, Matrix.one_mul])

theorem mul_basis_zero (x : s.BoseMesner R) : x * StructAlg.basis 0 = x :=
  s.toMatrix_injective R (by rw [toMatrix_mul, toMatrix_one_basis, Matrix.mul_one])

theorem mul_assoc' (x y z : s.BoseMesner R) : x * y * z = x * (y * z) :=
  s.toMatrix_injective R (by simp only [toMatrix_mul, Matrix.mul_assoc])

/-- The Bose–Mesner algebra is a ring with identity `A_0`. -/
noncomputable instance : Ring (s.BoseMesner R) :=
  StructAlg.ring (StructAlg.basis 0) (s.basis_zero_mul R) (s.mul_basis_zero R) (s.mul_assoc' R)

/-- The Bose–Mesner algebra is an algebra over the coefficient ring. -/
noncomputable instance : Algebra R (s.BoseMesner R) := Algebra.ofModule
  (fun r x y => by rw [smul_mul_assoc]) (fun r x y => by rw [mul_smul_comm])

/-- The Bose–Mesner algebra as an algebra of matrices. -/
noncomputable def toMatrixAlgHom : s.BoseMesner R →ₐ[R] Matrix (Fin n) (Fin n) R :=
  AlgHom.ofLinearMap (s.toMatrix R) (s.toMatrix_one_basis R) (s.toMatrix_mul R)

theorem toMatrixAlgHom_injective : Function.Injective (s.toMatrixAlgHom R) :=
  s.toMatrix_injective R

/-- The Bose–Mesner algebra is commutative exactly when the scheme is. -/
theorem isCommutative_boseMesner_iff [CharZero R] :
    Properties.IsCommutative (s.BoseMesner R) ↔ s.IsCommutative := by
  rw [isCommutative_iff_commute s R]
  constructor
  · intro h i j
    have hc := h.is_comm.comm (StructAlg.basis i) (StructAlg.basis j)
    rw [← toMatrix_basis, ← toMatrix_basis, ← toMatrix_mul, ← toMatrix_mul, hc]
  · intro h
    refine ⟨⟨fun x y => s.toMatrix_injective R ?_⟩⟩
    rw [toMatrix_mul, toMatrix_mul, toMatrix_eq_sum, toMatrix_eq_sum, Finset.sum_mul_sum,
      Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_smul_comm, smul_mul_smul_comm, h, mul_comm]

end BoseMesner

section Orbitals

variable {X : Type*} (e : X ≃ Fin n) (d : ℕ) (lab : X → X → Fin (d + 1))
  (H : Subgroup (Equiv.Perm X))

/-- The labels of two pairs agree exactly when a permutation of the group carries one pair to
the other. -/
def IsOrbitalLabeling : Prop :=
  ∀ x y x' y', lab x y = lab x' y' ↔ ∃ h ∈ H, h x = x' ∧ h y = y'

variable {e d lab H}

theorem IsOrbitalLabeling.lab_apply (h : IsOrbitalLabeling d lab H) {g : Equiv.Perm X}
    (hg : g ∈ H) (x y : X) : lab (g x) (g y) = lab x y :=
  ((h x y (g x) (g y)).mpr ⟨g, hg, rfl, rfl⟩).symm

/-- An orbital labeling counts the orbits of the group on pairs. -/
theorem IsOrbitalLabeling.card_orbitRel_quotient (horb : IsOrbitalLabeling d lab H)
    (hsurj : ∀ k, ∃ x y, lab x y = k) :
    Nat.card (MulAction.orbitRel.Quotient H (X × X)) = d + 1 := by
  have hrel (p q : X × X) : MulAction.orbitRel H (X × X) p q ↔ lab q.1 q.2 = lab p.1 p.2 := by
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff, horb]
    constructor
    · rintro ⟨h, hh⟩
      exact ⟨h, h.2, congrArg Prod.fst hh, congrArg Prod.snd hh⟩
    · rintro ⟨g, hg, h1, h2⟩
      exact ⟨⟨g, hg⟩, Prod.ext h1 h2⟩
  let f : MulAction.orbitRel.Quotient H (X × X) → Fin (d + 1) :=
    Quotient.lift (fun p => lab p.1 p.2) fun p q hpq => ((hrel p q).mp hpq).symm
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      obtain ⟨p, rfl⟩ := Quotient.mk_surjective a
      obtain ⟨q, rfl⟩ := Quotient.mk_surjective b
      exact Quotient.sound ((hrel p q).mpr hab.symm)
    · intro k
      obtain ⟨x, y, hxy⟩ := hsurj k
      exact ⟨Quotient.mk _ (x, y), hxy⟩
  rw [Nat.card_congr (Equiv.ofBijective f hf), Nat.card_fin]

/-- A labeling of the orbits of a group on pairs, with the diagonal labeled `0`, is an
association scheme. -/
abbrev ofOrbitals (e : X ≃ Fin n) (d : ℕ) (lab : X → X → Fin (d + 1)) (H : Subgroup (Equiv.Perm X))
    (horb : IsOrbitalLabeling d lab H) (hdiag : ∀ x, lab x x = 0)
    (hsurj : ∀ k, ∃ x y, lab x y = k) : AssocScheme n where
  d := d
  rel u v := lab (e.symm u) (e.symm v)
  rel_eq_zero_iff u v := by
    constructor
    · intro h
      rw [← hdiag (e.symm u)] at h
      obtain ⟨g, -, hu, hv⟩ := (horb _ _ _ _).mp h
      exact e.symm.injective (g.injective (hu.trans hv.symm))
    · rintro rfl
      exact hdiag _
  exists_rel_eq k := by
    obtain ⟨x, y, h⟩ := hsurj k
    exact ⟨e x, e y, by simpa only [Equiv.symm_apply_apply] using h⟩
  rel_swap_eq u v u' v' h := by
    obtain ⟨g, hg, hu, hv⟩ := (horb _ _ _ _).mp h
    exact (horb _ _ _ _).mpr ⟨g, hg, hv, hu⟩
  pathCount_eq i j u v u' v' h := by
    obtain ⟨g, hg, hu, hv⟩ := (horb _ _ _ _).mp h
    unfold pathCount
    refine Finset.card_nbij' (fun w => e (g (e.symm w))) (fun w => e (g.symm (e.symm w)))
      ?_ ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hw ⊢
      rw [Equiv.symm_apply_apply, ← hu, ← hv, horb.lab_apply hg, horb.lab_apply hg]
      exact hw
    · intro w hw
      simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hw ⊢
      rw [Equiv.symm_apply_apply, ← horb.lab_apply hg (e.symm u) (g.symm (e.symm w)),
        ← horb.lab_apply hg (g.symm (e.symm w)) (e.symm v), Equiv.apply_symm_apply, hu, hv]
      exact hw
    · intro w _
      simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    · intro w _
      simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply]

@[simp] theorem ofOrbitals_rel (horb : IsOrbitalLabeling d lab H) (hdiag : ∀ x, lab x x = 0)
    (hsurj : ∀ k, ∃ x y, lab x y = k) (u v : Fin n) :
    (ofOrbitals e d lab H horb hdiag hsurj).rel u v = lab (e.symm u) (e.symm v) := rfl

/-- The adjacency matrices of an orbital scheme are invariant under the group. -/
theorem ofOrbitals_adjacency_apply (R : Type*) [Semiring R] (horb : IsOrbitalLabeling d lab H)
    (hdiag : ∀ x, lab x x = 0) (hsurj : ∀ k, ∃ x y, lab x y = k) {g : Equiv.Perm X} (hg : g ∈ H)
    (i : Fin ((ofOrbitals e d lab H horb hdiag hsurj).d + 1)) (u v : Fin n) :
    (ofOrbitals e d lab H horb hdiag hsurj).adjacency R i (e (g (e.symm u))) (e (g (e.symm v))) =
      (ofOrbitals e d lab H horb hdiag hsurj).adjacency R i u v := by
  simp only [adjacency_apply]
  exact if_congr (by rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, horb.lab_apply hg]) rfl rfl

end Orbitals

section Eigenmatrix

variable {K : Type*} [Field K]

noncomputable section

/-- The linear form `x ↦ ∑_i v_i x_i` on the Bose–Mesner algebra. -/
def form (v : Fin (s.d + 1) → K) : s.BoseMesner K →ₗ[K] K where
  toFun x := ∑ i, v i * s.coord K x i
  map_add' x y := by
    simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [map_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem form_apply (v : Fin (s.d + 1) → K) (x : s.BoseMesner K) :
    s.form v x = ∑ i, v i * s.coord K x i := rfl

theorem form_basis (v : Fin (s.d + 1) → K) (i : Fin (s.d + 1)) :
    s.form v (StructAlg.basis i) = v i := by
  simp only [form_apply, coord_basis, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    mem_univ, ↓reduceIte]

/-- A vector of values satisfying the product rule `v_i v_j = ∑_k p^k_{ij} v_k` defines a
multiplicative linear form on the Bose–Mesner algebra. -/
theorem form_mul {v : Fin (s.d + 1) → K}
    (hv : ∀ i j, v i * v j = ∑ k, (s.intersectionNumber i j k : K) * v k)
    (x y : s.BoseMesner K) : s.form v (x * y) = s.form v x * s.form v y := by
  have hij (i j : Fin (s.d + 1)) :
      ∑ k, v k * ((s.intersectionNumber i j k : K) * s.coord K x i * s.coord K y j) =
        v i * s.coord K x i * (v j * s.coord K y j) := by
    calc ∑ k, v k * ((s.intersectionNumber i j k : K) * s.coord K x i * s.coord K y j)
        = (∑ k, (s.intersectionNumber i j k : K) * v k) * (s.coord K x i * s.coord K y j) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = v i * s.coord K x i * (v j * s.coord K y j) := by rw [← hv]; ring
  calc s.form v (x * y)
      = ∑ k, ∑ i, ∑ j, v k * ((s.intersectionNumber i j k : K) * s.coord K x i * s.coord K y j) := by
        simp only [form_apply, coord_mul, Finset.mul_sum]
    _ = ∑ i, ∑ j, ∑ k, v k * ((s.intersectionNumber i j k : K) * s.coord K x i * s.coord K y j) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i, ∑ j, v i * s.coord K x i * (v j * s.coord K y j) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hij i j
    _ = s.form v x * s.form v y := by rw [form_apply, form_apply, Finset.sum_mul_sum]

/-- The values `(∑_i P_{li} x_i)_l` of the rows of a matrix on an element. -/
def eval (P : Matrix (Fin (s.d + 1)) (Fin (s.d + 1)) K) :
    s.BoseMesner K →ₗ[K] (Fin (s.d + 1) → K) :=
  LinearMap.pi fun l => s.form (P l)

theorem eval_apply (P : Matrix (Fin (s.d + 1)) (Fin (s.d + 1)) K) (x : s.BoseMesner K)
    (l : Fin (s.d + 1)) : s.eval P x l = ∑ i, P l i * s.coord K x i := rfl

theorem eval_eq_mulVec (P : Matrix (Fin (s.d + 1)) (Fin (s.d + 1)) K) (x : s.BoseMesner K) :
    s.eval P x = P *ᵥ s.coord K x := rfl

/-- A first eigenmatrix of the scheme: an invertible matrix whose rows `l` satisfy
`P_{li} P_{lj} = ∑_k p^k_{ij} P_{lk}`, so that each row lists the eigenvalues of the adjacency
matrices on one common eigenspace. -/
structure IsEigenmatrix (P : Matrix (Fin (s.d + 1)) (Fin (s.d + 1)) K) : Prop where
  mul_eq_sum : ∀ l i j, P l i * P l j = ∑ k, (s.intersectionNumber i j k : K) * P l k
  isUnit_det : IsUnit P.det

/-- The second eigenmatrix `Q := n P⁻¹`. -/
noncomputable def secondEigenmatrix (P : Matrix (Fin (s.d + 1)) (Fin (s.d + 1)) K) :
    Matrix (Fin (s.d + 1)) (Fin (s.d + 1)) K :=
  (n : K) • P⁻¹

/-- The multiplicity of the eigenspace of a row of the eigenmatrix: `m_j := Q_{0j}`. -/
noncomputable def multiplicity (P : Matrix (Fin (s.d + 1)) (Fin (s.d + 1)) K)
    (j : Fin (s.d + 1)) : K :=
  s.secondEigenmatrix P 0 j

/-- The coordinates of the primitive idempotent of a row: `E_j := ∑_i (P⁻¹)_{ij} A_i`. -/
noncomputable def idempotent (P : Matrix (Fin (s.d + 1)) (Fin (s.d + 1)) K) (j : Fin (s.d + 1)) :
    s.BoseMesner K :=
  (s.coord K).symm fun i => P⁻¹ i j

theorem coord_idempotent (P : Matrix (Fin (s.d + 1)) (Fin (s.d + 1)) K) (j i : Fin (s.d + 1)) :
    s.coord K (s.idempotent P j) i = P⁻¹ i j := by
  rw [idempotent, LinearEquiv.apply_symm_apply]

variable {s} {P : Matrix (Fin (s.d + 1)) (Fin (s.d + 1)) K}

namespace IsEigenmatrix

theorem eval_mul (hP : s.IsEigenmatrix P) (x y : s.BoseMesner K) :
    s.eval P (x * y) = s.eval P x * s.eval P y :=
  funext fun l => s.form_mul (hP.mul_eq_sum l) x y

theorem mul_inv (hP : s.IsEigenmatrix P) : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP.isUnit_det

theorem inv_mul (hP : s.IsEigenmatrix P) : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP.isUnit_det

theorem eval_injective (hP : s.IsEigenmatrix P) : Function.Injective (s.eval P) := by
  intro x y h
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det P).mpr
    hP.isUnit_det)
  rw [eval_eq_mulVec, eval_eq_mulVec] at h
  exact (s.coord K).injective (hinj h)

theorem eval_idempotent (hP : s.IsEigenmatrix P) (j : Fin (s.d + 1)) :
    s.eval P (s.idempotent P j) = Pi.single j 1 := by
  funext l
  have h := congrFun (congrFun hP.mul_inv l) j
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  rw [eval_apply, Pi.single_apply]
  simp only [coord_idempotent]
  exact h

theorem eval_basis (i : Fin (s.d + 1)) :
    s.eval P (StructAlg.basis i) = fun l => P l i :=
  funext fun l => s.form_basis (P l) i

theorem apply_zero (hP : s.IsEigenmatrix P) (l : Fin (s.d + 1)) : P l 0 = 1 := by
  have hrow : ∃ j, P l j ≠ 0 := by
    by_contra hz
    push Not at hz
    have h := congrFun (congrFun hP.mul_inv l) l
    simp only [Matrix.mul_apply, hz, zero_mul, Finset.sum_const_zero, Matrix.one_apply_eq] at h
    exact zero_ne_one h
  obtain ⟨j, hj⟩ := hrow
  have h := hP.mul_eq_sum l 0 j
  simp only [s.intersectionNumber_zero_left, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ↓reduceIte] at h
  exact mul_right_cancel₀ hj (h.trans (one_mul _).symm)

/-- The idempotents are orthogonal: `E_j E_l = δ_{jl} E_j`. -/
theorem idempotent_mul (hP : s.IsEigenmatrix P) (j l : Fin (s.d + 1)) :
    (s.idempotent P j * s.idempotent P l : s.BoseMesner K) =
      if j = l then s.idempotent P j else 0 := by
  apply hP.eval_injective
  rw [hP.eval_mul, hP.eval_idempotent, hP.eval_idempotent]
  funext t
  rw [Pi.mul_apply]
  by_cases h : j = l
  · subst h
    rw [ite_eq_left rfl, hP.eval_idempotent, Pi.single_apply]
    split_ifs <;> simp
  · rw [ite_eq_right h, map_zero, Pi.zero_apply, Pi.single_apply, Pi.single_apply]
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) h
    · simp
    · simp
    · simp

/-- The idempotents add up to the identity `A_0`. -/
theorem sum_idempotent (hP : s.IsEigenmatrix P) :
    ∑ j, s.idempotent P j = (StructAlg.basis 0 : s.BoseMesner K) := by
  apply hP.eval_injective
  rw [map_sum, eval_basis]
  funext l
  rw [Finset.sum_apply]
  simp only [hP.eval_idempotent, Pi.single_apply, Finset.sum_ite_eq, mem_univ, ↓reduceIte,
    hP.apply_zero]

/-- Each basis element is the combination `A_i = ∑_j P_{ji} E_j` of the idempotents. -/
theorem basis_eq_sum (hP : s.IsEigenmatrix P) (i : Fin (s.d + 1)) :
    (StructAlg.basis i : s.BoseMesner K) = ∑ j, P j i • s.idempotent P j := by
  apply hP.eval_injective
  rw [map_sum, eval_basis]
  funext l
  rw [Finset.sum_apply]
  simp only [map_smul, hP.eval_idempotent, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, mem_univ, ↓reduceIte]

theorem idempotent_ne_zero (hP : s.IsEigenmatrix P) (j : Fin (s.d + 1)) :
    s.idempotent P j ≠ 0 := by
  intro h
  have h' := congrFun (hP.eval_idempotent j) j
  rw [h, map_zero, Pi.single_eq_same] at h'
  exact zero_ne_one h'

/-- The matrix of the idempotent `E_j` has trace `m_j`. -/
theorem trace_toMatrix_idempotent (j : Fin (s.d + 1)) :
    (s.toMatrix K (s.idempotent P j)).trace = s.multiplicity P j := by
  rw [toMatrix_eq_sum, Matrix.trace_sum]
  simp only [Matrix.trace_smul, trace_adjacency, smul_eq_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq', mem_univ, ↓reduceIte, coord_idempotent, multiplicity, secondEigenmatrix,
    Matrix.smul_apply]
  ring

/-- The multiplicities are nonzero in characteristic zero. -/
theorem multiplicity_ne_zero [CharZero K] (hP : s.IsEigenmatrix P) (j : Fin (s.d + 1)) :
    s.multiplicity P j ≠ 0 := by
  rw [← trace_toMatrix_idempotent]
  intro h
  let E := s.toMatrix K (s.idempotent P j)
  have hE : IsIdempotentElem (Matrix.toLin' E) := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, ← toMatrix_mul,
      hP.idempotent_mul, ite_eq_left rfl]
  have h0 := (LinearMap.IsIdempotentElem.trace_eq_zero_iff hE).mp (by
    rw [Matrix.trace_toLin'_eq]; exact h)
  apply hP.idempotent_ne_zero j
  apply s.toMatrix_injective K
  rw [map_zero]
  exact Matrix.toLin'.injective (h0.trans (map_zero _).symm)

/-- The multiplicities are positive integers in characteristic zero: the ranks of the
idempotents. -/
theorem exists_multiplicity_eq_natCast [CharZero K] (hP : s.IsEigenmatrix P) (j : Fin (s.d + 1)) :
    ∃ r : ℕ, 0 < r ∧ s.multiplicity P j = r := by
  let E := s.toMatrix K (s.idempotent P j)
  have hE : IsIdempotentElem (Matrix.toLin' E) := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, ← toMatrix_mul,
      hP.idempotent_mul, ite_eq_left rfl]
  refine ⟨Module.finrank K (LinearMap.range (Matrix.toLin' E)), ?_, ?_⟩
  · rw [Module.finrank_pos_iff, Submodule.nontrivial_iff_ne_bot, Ne, LinearMap.range_eq_bot]
    intro h0
    apply hP.idempotent_ne_zero j
    apply s.toMatrix_injective K
    rw [map_zero]
    exact Matrix.toLin'.injective (h0.trans (map_zero _).symm)
  · rw [← trace_toMatrix_idempotent, ← Matrix.trace_toLin'_eq,
      (LinearMap.IsIdempotentElem.isProj_range _ hE).trace]

/-- The multiplicities weighted by the eigenvalues: `∑_j m_j P_{ji} = n δ_{i0}`. -/
theorem sum_multiplicity_mul (hP : s.IsEigenmatrix P) (i : Fin (s.d + 1)) :
    ∑ j, s.multiplicity P j * P j i = if i = 0 then (n : K) else 0 := by
  have h := congrFun (congrFun hP.inv_mul 0) i
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  simp only [multiplicity, secondEigenmatrix, Matrix.smul_apply, smul_eq_mul, mul_assoc,
    ← Finset.mul_sum, h, mul_ite, mul_one, mul_zero]
  exact if_congr eq_comm rfl rfl

/-- The first orthogonality relation `∑_j m_j P_{ji} P_{jl'} = n k_i δ_{il}`. -/
theorem sum_multiplicity_mul_mul (hP : s.IsEigenmatrix P) (i l : Fin (s.d + 1)) :
    ∑ j, s.multiplicity P j * P j i * P j (s.transpose l) =
      if i = l then (n : K) * s.valency i else 0 := by
  have hj (j : Fin (s.d + 1)) : s.multiplicity P j * P j i * P j (s.transpose l) =
      ∑ k, (s.intersectionNumber i (s.transpose l) k : K) * (s.multiplicity P j * P j k) := by
    rw [mul_assoc, hP.mul_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [hj]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hP.sum_multiplicity_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
    mem_univ, ↓reduceIte, s.intersectionNumber_at_zero, s.transpose_injective.eq_iff]
  by_cases h : i = l
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl, mul_comm]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h, Nat.cast_zero, zero_mul]

/-- The second eigenmatrix in terms of the first: `Q_{ij} = m_j P_{ji'} / k_i`. -/
theorem secondEigenmatrix_apply [CharZero K] (hP : s.IsEigenmatrix P) (i j : Fin (s.d + 1)) :
    s.secondEigenmatrix P i j = s.multiplicity P j * P j (s.transpose i) / s.valency i := by
  let B : Matrix (Fin (s.d + 1)) (Fin (s.d + 1)) K :=
    Matrix.of fun i j => s.multiplicity P j * P j (s.transpose i) / s.valency i
  have hk (i : Fin (s.d + 1)) : (s.valency i : K) ≠ 0 := Nat.cast_ne_zero.mpr (s.valency_pos i).ne'
  have hBP : B * P = (n : K) • 1 := by
    ext i l
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_ite, smul_zero, smul_eq_mul,
      mul_one]
    have h := hP.sum_multiplicity_mul_mul l i
    simp only [B, Matrix.of_apply]
    calc ∑ j, s.multiplicity P j * P j (s.transpose i) / s.valency i * P j l
        = (∑ j, s.multiplicity P j * P j l * P j (s.transpose i)) / s.valency i := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by
          rw [h]
          by_cases hli : l = i
          · subst hli
            rw [ite_eq_left rfl, ite_eq_left rfl, mul_div_assoc, div_self (hk l), mul_one]
          · rw [ite_eq_right hli, ite_eq_right (Ne.symm hli), zero_div]
  have hB : B = s.secondEigenmatrix P := by
    rw [secondEigenmatrix, ← Matrix.mul_one B, ← hP.mul_inv, ← Matrix.mul_assoc, hBP,
      Matrix.smul_mul, Matrix.one_mul]
  rw [← hB]
  rfl

/-- The second orthogonality relation `∑_i P_{ji} P_{li'} / k_i = (n / m_j) δ_{jl}`. -/
theorem sum_mul_mul_div_valency [CharZero K] (hP : s.IsEigenmatrix P) (j l : Fin (s.d + 1)) :
    ∑ i, P j i * P l (s.transpose i) / s.valency i =
      if j = l then (n : K) / s.multiplicity P j else 0 := by
  have hPQ : P * s.secondEigenmatrix P = (n : K) • 1 := by
    rw [secondEigenmatrix, Matrix.mul_smul, hP.mul_inv]
  have h := congrFun (congrFun hPQ j) l
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_ite, smul_zero, smul_eq_mul,
    mul_one] at h
  simp only [hP.secondEigenmatrix_apply] at h
  have hm := hP.multiplicity_ne_zero l
  have hs : ∑ i, P j i * P l (s.transpose i) / s.valency i =
      (∑ i, P j i * (s.multiplicity P l * P l (s.transpose i) / s.valency i)) /
        s.multiplicity P l := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  rw [hs, h]
  by_cases hjl : j = l
  · subst hjl
    rw [ite_eq_left rfl, ite_eq_left rfl]
  · rw [ite_eq_right hjl, ite_eq_right hjl, zero_div]

/-- An eigenmatrix exists only for a commutative scheme. -/
theorem isCommutative [CharZero K] (hP : s.IsEigenmatrix P) : s.IsCommutative := by
  intro i j k
  have h : P *ᵥ (fun k => (s.intersectionNumber i j k : K)) =
      P *ᵥ (fun k => (s.intersectionNumber j i k : K)) := by
    funext l
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_congr rfl fun k _ => mul_comm (P l k) _, ← hP.mul_eq_sum, mul_comm,
      hP.mul_eq_sum]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det P).mpr
    hP.isUnit_det)
  exact_mod_cast congrFun (hinj h) k

/-- Every vector of values satisfying the product rule, with value `1` at the identity, is a row
of the eigenmatrix. -/
theorem exists_row_eq (hP : s.IsEigenmatrix P) {v : Fin (s.d + 1) → K}
    (hv : ∀ i j, v i * v j = ∑ k, (s.intersectionNumber i j k : K) * v k) (h0 : v 0 = 1) :
    ∃ l, v = fun i => P l i := by
  let u : Fin (s.d + 1) → K := fun j => s.form v (s.idempotent P j)
  have hmul (j t : Fin (s.d + 1)) : u j * u t = if j = t then u j else 0 := by
    simp only [u]
    rw [← s.form_mul hv, hP.idempotent_mul]
    split_ifs
    · rfl
    · exact map_zero _
  have hsum : ∑ j, u j = 1 := by
    simp only [u]
    rw [← map_sum, hP.sum_idempotent, form_basis, h0]
  obtain ⟨l, hl⟩ : ∃ l, u l ≠ 0 := by
    by_contra hz
    push Not at hz
    rw [Finset.sum_eq_zero fun j _ => hz j] at hsum
    exact zero_ne_one hsum
  have hl1 : u l = 1 := by
    have h := hmul l l
    rw [ite_eq_left rfl] at h
    exact mul_left_cancel₀ hl (h.trans (mul_one _).symm)
  have hothers (t : Fin (s.d + 1)) (ht : t ≠ l) : u t = 0 := by
    have h := hmul l t
    rw [ite_eq_right (Ne.symm ht), hl1, one_mul] at h
    exact h
  refine ⟨l, funext fun i => ?_⟩
  rw [← s.form_basis v i, hP.basis_eq_sum, map_sum]
  simp only [map_smul, smul_eq_mul]
  rw [Finset.sum_eq_single l]
  · change P l i * u l = P l i
    rw [hl1, mul_one]
  · intro t _ ht
    change P t i * u t = 0
    rw [hothers t ht, mul_zero]
  · exact fun h => absurd (mem_univ l) h

/-- Two eigenmatrices of a scheme differ by a permutation of their rows. -/
theorem exists_perm (hP : s.IsEigenmatrix P) {P' : Matrix (Fin (s.d + 1)) (Fin (s.d + 1)) K}
    (hP' : s.IsEigenmatrix P') : ∃ σ : Equiv.Perm (Fin (s.d + 1)), ∀ l i, P' l i = P (σ l) i := by
  have hrow (l : Fin (s.d + 1)) : ∃ t, (fun i => P' l i) = fun i => P t i :=
    hP.exists_row_eq (hP'.mul_eq_sum l) (hP'.apply_zero l)
  choose σ hσ using hrow
  have hinj : Function.Injective σ := by
    intro l l' h
    by_contra hne
    apply hP'.isUnit_det.ne_zero
    apply Matrix.det_zero_of_row_eq hne
    funext i
    exact (congrFun (hσ l) i).trans ((congrArg (fun t => P t i) h).trans (congrFun (hσ l') i).symm)
  exact ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hinj), fun l i => congrFun (hσ l) i⟩

end IsEigenmatrix

end

end Eigenmatrix

section Inverse

variable {K : Type*} [Field K] {s}

/-- A matrix whose rows obey the product rule, with a matrix `Q` such that `P Q = n I`, is a first
eigenmatrix, and `Q` is its second eigenmatrix. -/
theorem isEigenmatrix_of_mul_eq {P Q : Matrix (Fin (s.d + 1)) (Fin (s.d + 1)) K}
    (hn : (n : K) ≠ 0) (hPQ : P * Q = (n : K) • 1)
    (hrow : ∀ l i j, P l i * P l j = ∑ k, (s.intersectionNumber i j k : K) * P l k) :
    s.IsEigenmatrix P :=
  ⟨hrow, Matrix.isUnit_det_of_right_inverse (B := (n : K)⁻¹ • Q) (by
    rw [Matrix.mul_smul, hPQ, smul_smul, inv_mul_cancel₀ hn, one_smul])⟩

theorem secondEigenmatrix_eq_of_mul_eq {P Q : Matrix (Fin (s.d + 1)) (Fin (s.d + 1)) K}
    (hn : (n : K) ≠ 0) (hPQ : P * Q = (n : K) • 1) : s.secondEigenmatrix P = Q := by
  have hinv : P⁻¹ = (n : K)⁻¹ • Q := Matrix.inv_eq_right_inv (by
    rw [Matrix.mul_smul, hPQ, smul_smul, inv_mul_cancel₀ hn, one_smul])
  rw [secondEigenmatrix, hinv, smul_smul, mul_inv_cancel₀ hn, one_smul]

end Inverse

section Existence

open scoped ComplexOrder

variable {s}

/-- The element with coordinates `x̄_{i'}`, whose matrix is the conjugate transpose. -/
noncomputable def conjTranspose (x : s.BoseMesner ℂ) : s.BoseMesner ℂ :=
  (s.coord ℂ).symm fun i => star (s.coord ℂ x (s.transpose i))

theorem toMatrix_conjTranspose (x : s.BoseMesner ℂ) :
    s.toMatrix ℂ (conjTranspose x) = (s.toMatrix ℂ x)ᴴ := by
  ext u v
  simp only [toMatrix_apply, conjTranspose, LinearEquiv.apply_symm_apply, Matrix.conjTranspose_apply,
    transpose_rel]

/-- The Bose–Mesner algebra of a commutative scheme as a commutative ring. -/
noncomputable abbrev boseMesnerCommRing (hs : s.IsCommutative) : CommRing (s.BoseMesner ℂ) :=
  { (inferInstance : Ring (s.BoseMesner ℂ)) with
    mul_comm := ((s.isCommutative_boseMesner_iff ℂ).mpr hs).is_comm.comm }

/-- The complex Bose–Mesner algebra of a commutative scheme has no nonzero nilpotent elements,
since it is closed under conjugate transposition. -/
theorem boseMesner_isReduced (hs : s.IsCommutative) : IsReduced (s.BoseMesner ℂ) := by
  let _ := boseMesnerCommRing hs
  refine (isReduced_iff_pow_one_lt 2 one_lt_two).mpr fun x hx => ?_
  have hx2 : s.toMatrix ℂ x * s.toMatrix ℂ x = 0 := by
    rw [← toMatrix_mul, ← pow_two, hx, map_zero]
  let y := conjTranspose x * x
  have hy : s.toMatrix ℂ y = (s.toMatrix ℂ x)ᴴ * s.toMatrix ℂ x := by
    rw [toMatrix_mul, toMatrix_conjTranspose]
  have hyy : s.toMatrix ℂ y * s.toMatrix ℂ y = 0 := by
    have hc : y * y = conjTranspose x * conjTranspose x * (x * x) := by
      simp only [y]
      ring
    rw [← toMatrix_mul, hc, toMatrix_mul, ← pow_two x, hx, map_zero, Matrix.mul_zero]
  have hyH : (s.toMatrix ℂ y)ᴴ = s.toMatrix ℂ y := by
    rw [hy, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hy0 : s.toMatrix ℂ y = 0 := by
    rw [← Matrix.conjTranspose_mul_self_eq_zero, hyH]
    exact hyy
  rw [hy, Matrix.conjTranspose_mul_self_eq_zero] at hy0
  exact s.toMatrix_injective ℂ (hy0.trans (map_zero _).symm)

/-- Every commutative association scheme has a first eigenmatrix over `ℂ`: its rows are the
values on the basis of the homomorphisms of the Bose–Mesner algebra to `ℂ`, which form a basis of
the dual since the algebra is reduced, so a product of copies of `ℂ`. -/
theorem exists_isEigenmatrix (hs : s.IsCommutative) :
    ∃ P : Matrix (Fin (s.d + 1)) (Fin (s.d + 1)) ℂ, s.IsEigenmatrix P := by
  let _ := boseMesnerCommRing hs
  have _ := boseMesner_isReduced hs
  let B := s.BoseMesner ℂ
  have : IsArtinianRing B := IsArtinianRing.of_finite ℂ B
  let M := MaximalSpectrum B
  have hfield (I : M) : Function.Bijective (algebraMap ℂ (B ⧸ I.asIdeal)) := by
    have := I.isMaximal
    let := Ideal.Quotient.field I.asIdeal
    have : Module.Finite ℂ (B ⧸ I.asIdeal) := Module.Finite.of_surjective
      (Ideal.Quotient.mkₐ ℂ I.asIdeal).toLinearMap (Ideal.Quotient.mkₐ_surjective ℂ I.asIdeal)
    have : Algebra.IsIntegral ℂ (B ⧸ I.asIdeal) := Algebra.IsIntegral.of_finite ℂ _
    exact IsAlgClosed.algebraMap_bijective_of_isIntegral
  let χ (I : M) : B →ₐ[ℂ] ℂ :=
    (AlgEquiv.ofBijective (Algebra.ofId ℂ (B ⧸ I.asIdeal)) (hfield I)).symm.toAlgHom.comp
      (Ideal.Quotient.mkₐ ℂ I.asIdeal)
  have hχ (I : M) (x : B) : algebraMap ℂ (B ⧸ I.asIdeal) (χ I x) = Ideal.Quotient.mk I.asIdeal x := by
    change Algebra.ofId ℂ (B ⧸ I.asIdeal)
      ((AlgEquiv.ofBijective (Algebra.ofId ℂ (B ⧸ I.asIdeal)) (hfield I)).symm
        (Ideal.Quotient.mkₐ ℂ I.asIdeal x)) = _
    exact (AlgEquiv.ofBijective (Algebra.ofId ℂ (B ⧸ I.asIdeal)) (hfield I)).apply_symm_apply _
  let Φ : B →ₗ[ℂ] (M → ℂ) := LinearMap.pi fun I => (χ I).toLinearMap
  have hΦ : Function.Bijective Φ := by
    constructor
    · intro x y hxy
      apply (IsArtinianRing.equivPi B).injective
      funext I
      have h := congrFun hxy I
      change χ I x = χ I y at h
      change Ideal.Quotient.mk I.asIdeal x = Ideal.Quotient.mk I.asIdeal y
      rw [← hχ, ← hχ, h]
    · intro v
      refine ⟨(IsArtinianRing.equivPi B).symm fun I => algebraMap ℂ _ (v I), funext fun I => ?_⟩
      apply (hfield I).1
      change algebraMap ℂ (B ⧸ I.asIdeal) (χ I _) = _
      rw [hχ]
      exact congrFun ((IsArtinianRing.equivPi B).apply_symm_apply fun I => algebraMap ℂ _ (v I)) I
  have hcard : Nat.card M = s.d + 1 := by
    have : Fintype M := Fintype.ofFinite M
    have h1 := (LinearEquiv.ofBijective Φ hΦ).finrank_eq
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_eq_card_basis StructAlg.basis,
      Fintype.card_fin] at h1
    rw [Nat.card_eq_fintype_card, ← h1]
  obtain ⟨σ⟩ : Nonempty (Fin (s.d + 1) ≃ M) := by
    have : Finite M := inferInstance
    exact ⟨(Finite.equivFinOfCardEq hcard).symm⟩
  refine ⟨Matrix.of fun l i => χ (σ l) (StructAlg.basis i), ⟨fun l i j => ?_, ?_⟩⟩
  · have hb : (StructAlg.basis i * StructAlg.basis j : B) =
        ∑ k, (s.intersectionNumber i j k : ℂ) • StructAlg.basis k := by
      apply (s.coord ℂ).injective
      funext k'
      rw [map_sum]
      simp only [coord_basis, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact StructAlg.basis_mul_basis_apply i j k'
    simp only [Matrix.of_apply]
    rw [← map_mul, hb, map_sum]
    simp only [map_smul, smul_eq_mul]
  · refine (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp ?_)
    intro u w huw
    have hP (u : Fin (s.d + 1) → ℂ) : (Matrix.of fun l i => χ (σ l) (StructAlg.basis i)) *ᵥ u =
        fun l => Φ ((s.coord ℂ).symm u) (σ l) := by
      funext l
      have hx : (s.coord ℂ).symm u = ∑ i, u i • (StructAlg.basis i : B) := by
        apply (s.coord ℂ).injective
        funext k
        rw [LinearEquiv.apply_symm_apply, map_sum]
        simp only [map_smul, Finset.sum_apply, Pi.smul_apply, coord_basis, smul_eq_mul, mul_ite,
          mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      change _ = χ (σ l) ((s.coord ℂ).symm u)
      rw [hx, map_sum]
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, map_smul, smul_eq_mul, mul_comm]
    have h := congrArg (fun f => fun I => f (σ.symm I)) ((hP u).symm.trans (huw.trans (hP w)))
    simp only [Equiv.apply_symm_apply] at h
    exact (s.coord ℂ).symm.injective (hΦ.1 h)

end Existence

section Certificate

variable {K : Type*} [Field K] [DecidableEq K]

/-- A certificate for a first eigenmatrix: the matrix with a proposed inverse, and a table of the
intersection numbers, which the check compares with the scheme once. -/
structure EigenmatrixCert (K : Type*) (r : ℕ) where
  linear : MatrixInverseCert K r r
  intersection : Fin r → Fin r → Fin r → ℕ

/-- Check the inverse, the table of intersection numbers, and the product rule on every row. -/
def EigenmatrixCert.check (c : EigenmatrixCert K (s.d + 1)) : Bool :=
  c.linear.check &&
    decide (∀ i j k, c.intersection i j k = s.intersectionNumber i j k) &&
    decide (∀ l i j, c.linear.forward l i * c.linear.forward l j =
      ∑ k, (c.intersection i j k : K) * c.linear.forward l k)

variable {s}

/-- An accepted certificate gives a first eigenmatrix. -/
theorem EigenmatrixCert.isEigenmatrix {c : EigenmatrixCert K (s.d + 1)} (h : c.check s = true) :
    s.IsEigenmatrix c.linear.forward := by
  simp only [EigenmatrixCert.check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hl, hp⟩, hm⟩ := h
  have hinv := (c.linear.check_iff.mp hl).1
  refine ⟨fun l i j => ?_, ?_⟩
  · rw [hm l i j]
    simp only [hp]
  · exact (Matrix.isUnit_det_of_right_inverse hinv)

/-- The inverse of an accepted eigenmatrix is the proposed inverse. -/
theorem EigenmatrixCert.inv_eq {c : EigenmatrixCert K (s.d + 1)} (h : c.check s = true) :
    c.linear.forward⁻¹ = c.linear.inverse := by
  simp only [EigenmatrixCert.check, Bool.and_eq_true] at h
  exact Matrix.inv_eq_right_inv (c.linear.check_iff.mp h.1.1).1

/-- The multiplicities of an accepted eigenmatrix are read off the proposed inverse. -/
theorem EigenmatrixCert.multiplicity_eq {c : EigenmatrixCert K (s.d + 1)} (h : c.check s = true)
    (j : Fin (s.d + 1)) : s.multiplicity c.linear.forward j = n * c.linear.inverse 0 j := by
  rw [multiplicity, secondEigenmatrix, Matrix.smul_apply, c.inv_eq h, smul_eq_mul]

end Certificate

end AssocScheme

end OpenTanuki.Combinatorics
