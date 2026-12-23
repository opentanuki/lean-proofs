import Catalogue.Support.Combinatorial
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! The incidence algebras of finite preorders and their maps: O000285 (Incidence algebras of finite
preorders), M000535 (Multiplication of the incidence algebras of finite preorders), M000869
(Incidence algebra squaring), M000870 (Incidence algebra commutator), M000871 (Incidence algebra
inverse), and M001004 (Multiplication of the incidence algebras of Boolean lattices).

A preorder `⪯` on `{1, …, N}` is a relation `P` on `Fin N`, where `i : Fin N` stands for `i + 1`,
with proofs that it is reflexive and transitive. The algebra `I(P, F)` is the subalgebra of `Matrix
(Fin N) (Fin N) F` of the matrices that vanish outside the related pairs, which is a ring and an
`F`-algebra. Its basis is the matrix units `E_ij` with `P i j`, in the lexicographic order of the
pairs `(i, j)`, as in the record. For the Boolean lattice of subsets of `{1, …, n}`, the subset `S`
is the element `ν(S) := ∑ s ∈ S, 2^(s-1)` of `Fin (2^n)`, whose bit `s - 1` marks the element `s`,
and `S ⊆ T` when `S ||| T = T`. -/

namespace Catalogue

open OpenTanuki Module

namespace IncidenceAlgebrasPreorders

variable {N : ℕ} {P : Fin N → Fin N → Prop} [DecidableRel P]

/-- The related pairs `(i, j)` with `P i j`, in lexicographic order. -/
def pairs (N : ℕ) (P : Fin N → Fin N → Prop) [DecidableRel P] : List (Fin N × Fin N) :=
  (List.finRange N ×ˢ List.finRange N).filter fun p => P p.1 p.2

/-- The related pairs are listed once each. -/
theorem nodup_pairs : (pairs N P).Nodup :=
  ((List.nodup_finRange N).product (List.nodup_finRange N)).filter _

/-- A pair is listed when it is related. -/
theorem mem_pairs {i j : Fin N} : (i, j) ∈ pairs N P ↔ P i j := by
  simp [pairs, List.mem_product, List.mem_finRange]

/-- The position of a related pair in the list of related pairs. -/
def pairIndex {N : ℕ} {P : Fin N → Fin N → Prop} [DecidableRel P] {i j : Fin N} (h : P i j) :
    Fin (pairs N P).length :=
  ⟨(pairs N P).idxOf (i, j), List.idxOf_lt_length_iff.mpr (mem_pairs.mpr h)⟩

/-- The incidence algebra `I(P, F)` as a subalgebra of the `N × N` matrices: the matrices `x` with
`x i j = 0` whenever `i ⪯ j` fails. Reflexivity puts the identity in it, and transitivity makes it
closed under multiplication. -/
def subalgebra (N : ℕ) (P : Fin N → Fin N → Prop) [DecidableRel P] (hrefl : ∀ i, P i i)
    (htrans : ∀ i j k, P i j → P j k → P i k) (F : Type*) [Field F] :
    Subalgebra F (Matrix (Fin N) (Fin N) F) where
  carrier := {x | ∀ i j, ¬P i j → x i j = 0}
  mul_mem' := by
    intro x y hx hy i j hij
    simp only [Set.mem_ofPred_eq] at hx hy
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hik : P i k
    · rw [hy k j fun hkj => hij (htrans i k j hik hkj), mul_zero]
    · rw [hx i k hik, zero_mul]
  add_mem' := by
    intro x y hx hy i j hij
    simp only [Set.mem_ofPred_eq] at hx hy
    rw [Matrix.add_apply, hx i j hij, hy i j hij, add_zero]
  algebraMap_mem' := by
    intro c i j hij
    have : i ≠ j := fun h => hij (h ▸ hrefl i)
    simp [Algebra.algebraMap_eq_smul_one, this]

end IncidenceAlgebrasPreorders

/-- The incidence algebra `I(P, F)` of a preorder `P` on `{1, …, N}` (with reflexivity `hrefl` and
transitivity `htrans`) over a field `F`: the span of the matrix units `E_ij` with `i ⪯ j` under
matrix multiplication, `E_ij E_kl := δ_jk E_il`. -/
abbrev IncidenceAlgebrasPreorders (N : ℕ) (P : Fin N → Fin N → Prop) [DecidableRel P]
    (hrefl : ∀ i, P i i) (htrans : ∀ i j k, P i j → P j k → P i k) (F : Type*) [Field F] :
    Type _ :=
  IncidenceAlgebrasPreorders.subalgebra N P hrefl htrans F

namespace IncidenceAlgebrasPreorders

variable {N : ℕ} {P : Fin N → Fin N → Prop} [DecidableRel P] {hrefl : ∀ i, P i i}
  {htrans : ∀ i j k, P i j → P j k → P i k} {F : Type*} [Field F]

/-- The coordinates of an element of `I(P, F)`: its entries at the related pairs, in order. -/
def equivFun {N : ℕ} {P : Fin N → Fin N → Prop} [DecidableRel P] {hrefl : ∀ i, P i i}
    {htrans : ∀ i j k, P i j → P j k → P i k} {F : Type*} [Field F] :
    IncidenceAlgebrasPreorders N P hrefl htrans F ≃ₗ[F] (Fin (pairs N P).length → F) where
  toFun x k := (x : Matrix (Fin N) (Fin N) F) ((pairs N P).get k).1 ((pairs N P).get k).2
  map_add' x y := funext fun k => rfl
  map_smul' c x := funext fun k => rfl
  invFun c := ⟨Matrix.of fun i j => if h : P i j then c (pairIndex h) else 0, fun i j hij => by
    simp [hij]⟩
  left_inv x := by
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    by_cases h : P i j
    · simp only [Matrix.of_apply, h, ↓reduceDIte, pairIndex]
      have := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (mem_pairs.mpr h))
      simp only [List.get_eq_getElem]
      rw [this]
    · simp only [Matrix.of_apply, h, ↓reduceDIte]
      exact (x.2 i j h).symm
  right_inv c := by
    funext k
    have hk : P ((pairs N P).get k).1 ((pairs N P).get k).2 :=
      mem_pairs.mp (List.get_mem _ _)
    simp only [Matrix.of_apply, hk, ↓reduceDIte, pairIndex]
    congr 1
    exact Fin.ext (by simpa using List.get_idxOf nodup_pairs k)

end IncidenceAlgebrasPreorders

/-- The basis of `I(P, F)` of the matrix units `E_ij` with `i ⪯ j`, in the lexicographic order of
the pairs `(i, j)`. -/
noncomputable def IncidenceAlgebrasPreorders.basis (N : ℕ) (P : Fin N → Fin N → Prop)
    [DecidableRel P] (hrefl : ∀ i, P i i) (htrans : ∀ i j k, P i j → P j k → P i k) (F : Type*)
    [Field F] :
    Basis (Fin (IncidenceAlgebrasPreorders.pairs N P).length) F
      (IncidenceAlgebrasPreorders N P hrefl htrans F) :=
  Basis.ofEquivFun IncidenceAlgebrasPreorders.equivFun

namespace IncidenceAlgebrasPreorders

variable {N : ℕ} {P : Fin N → Fin N → Prop} [DecidableRel P] {hrefl : ∀ i, P i i}
  {htrans : ∀ i j k, P i j → P j k → P i k} {F : Type*} [Field F]

/-- The basis element with index `k` is the matrix unit `E_ij` of the pair `(i, j)` at position
`k`. -/
theorem basis_apply (k : Fin (pairs N P).length) :
    ((IncidenceAlgebrasPreorders.basis N P hrefl htrans F k : IncidenceAlgebrasPreorders N P hrefl
      htrans F) : Matrix (Fin N) (Fin N) F) =
      Matrix.single ((pairs N P).get k).1 ((pairs N P).get k).2 1 := by
  ext i j
  rw [IncidenceAlgebrasPreorders.basis, Basis.coe_ofEquivFun]
  show (if h : P i j then (Pi.single k 1 : Fin (pairs N P).length → F) (pairIndex h) else 0) = _
  by_cases h : P i j
  · simp only [h, ↓reduceDIte, Matrix.single_apply]
    by_cases hk : pairIndex h = k
    · subst hk
      have := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (mem_pairs.mpr h))
      simp [pairIndex, this]
    · rw [Pi.single_eq_of_ne hk]
      symm
      rw [ite_eq_right_iff]
      rintro ⟨rfl, rfl⟩
      exact absurd (Fin.ext (by simpa [pairIndex] using List.get_idxOf nodup_pairs k)) hk
  · simp only [h, ↓reduceDIte, Matrix.single_apply]
    symm
    rw [ite_eq_right_iff]
    rintro ⟨rfl, rfl⟩
    exact absurd (mem_pairs.mp (List.get_mem _ k)) h

/-- The product of matrix units: `E_ij E_jl = E_il`, for the basis elements at positions `a`, `b`,
and `c` of the pairs `(i, j)`, `(j, l)`, and `(i, l)`. -/
theorem basis_mul_basis {a b c : Fin (pairs N P).length}
    (h₁ : ((pairs N P).get a).2 = ((pairs N P).get b).1)
    (h₂ : (pairs N P).get c = (((pairs N P).get a).1, ((pairs N P).get b).2)) :
    IncidenceAlgebrasPreorders.basis N P hrefl htrans F a *
        IncidenceAlgebrasPreorders.basis N P hrefl htrans F b =
      IncidenceAlgebrasPreorders.basis N P hrefl htrans F c := by
  refine Subtype.ext ?_
  rw [Subalgebra.coe_mul, basis_apply, basis_apply, basis_apply, h₁, Matrix.single_mul_single_same,
    mul_one, h₂]

/-- The product of matrix units: `E_ij E_kl = 0` for `j ≠ k`. -/
theorem basis_mul_basis_eq_zero {a b : Fin (pairs N P).length}
    (h : ((pairs N P).get a).2 ≠ ((pairs N P).get b).1) :
    IncidenceAlgebrasPreorders.basis N P hrefl htrans F a *
        IncidenceAlgebrasPreorders.basis N P hrefl htrans F b = 0 := by
  refine Subtype.ext ?_
  rw [Subalgebra.coe_mul, basis_apply, basis_apply]
  exact Matrix.single_mul_single_of_ne (h := h) ..

end IncidenceAlgebrasPreorders

/-- Multiplication of the incidence algebra, the bilinear map `(x, y) ↦ xy` of `I(P, F)`, the
product of matrices. -/
noncomputable def preorderIncidenceMultiplication (N : ℕ) (P : Fin N → Fin N → Prop)
    [DecidableRel P] (hrefl : ∀ i, P i i) (htrans : ∀ i j k, P i j → P j k → P i k) (F : Type*)
    [Field F] :
    IncidenceAlgebrasPreorders N P hrefl htrans F →ₗ[F]
      IncidenceAlgebrasPreorders N P hrefl htrans F →ₗ[F]
        IncidenceAlgebrasPreorders N P hrefl htrans F :=
  LinearMap.mul F (IncidenceAlgebrasPreorders N P hrefl htrans F)

/-- Squaring in `I(P, F)`, `x ↦ x^2 := xx`: the coordinates of `x^2` in the basis of matrix units
as polynomials in the coordinates of `x`. -/
noncomputable def preorderIncidenceSquaring (N : ℕ) (P : Fin N → Fin N → Prop) [DecidableRel P]
    (hrefl : ∀ i, P i i) (htrans : ∀ i j k, P i j → P j k → P i k) (F : Type*) [Field F] :
    Fin (IncidenceAlgebrasPreorders.pairs N P).length →
      MvPolynomial (Fin (IncidenceAlgebrasPreorders.pairs N P).length) F :=
  diagonalPolynomial (IncidenceAlgebrasPreorders.basis N P hrefl htrans F)
    (IncidenceAlgebrasPreorders.basis N P hrefl htrans F)
    (LinearMap.mul F (IncidenceAlgebrasPreorders N P hrefl htrans F))

/-- The commutator of `I(P, F)`, the bilinear map `(x, y) ↦ xy - yx`. -/
noncomputable def preorderIncidenceCommutator (N : ℕ) (P : Fin N → Fin N → Prop) [DecidableRel P]
    (hrefl : ∀ i, P i i) (htrans : ∀ i j k, P i j → P j k → P i k) (F : Type*) [Field F] :
    IncidenceAlgebrasPreorders N P hrefl htrans F →ₗ[F]
      IncidenceAlgebrasPreorders N P hrefl htrans F →ₗ[F]
        IncidenceAlgebrasPreorders N P hrefl htrans F :=
  LinearMap.mk₂ F (fun x y => x * y - y * x)
    (fun x x' y => by simp only [add_mul, mul_add]; abel)
    (fun c x y => by simp only [smul_mul_assoc, mul_smul_comm, smul_sub])
    (fun x y y' => by simp only [add_mul, mul_add]; abel)
    (fun c x y => by simp only [smul_mul_assoc, mul_smul_comm, smul_sub])

/-- The inverse `x⁻¹ := (det x)⁻¹ adj x` in `I(P, F)`, with `x` regarded as an `N × N` matrix: the
coordinates of `x⁻¹` in the basis of matrix units as rational functions of the coordinates of
`x`, which are the entries of `x` at the related pairs in lexicographic order. The relation `P`
is a preorder, with reflexivity `_hrefl` and transitivity `_htrans`, as the record asks. -/
noncomputable def preorderIncidenceInverse (N : ℕ) (P : Fin N → Fin N → Prop) [DecidableRel P]
    (_hrefl : ∀ i, P i i) (_htrans : ∀ i j k, P i j → P j k → P i k) (F : Type*) [Field F] :
    Fin (IncidenceAlgebrasPreorders.pairs N P).length →
      StraightLine.Division.RatFun (IncidenceAlgebrasPreorders.pairs N P).length F :=
  let X : Matrix (Fin N) (Fin N)
      (StraightLine.Division.RatFun (IncidenceAlgebrasPreorders.pairs N P).length F) :=
    Matrix.of fun i j => if h : P i j then
      StraightLine.Division.vars _ F (IncidenceAlgebrasPreorders.pairIndex h) else 0
  fun k => ((X.det)⁻¹ • X.adjugate) ((IncidenceAlgebrasPreorders.pairs N P).get k).1
    ((IncidenceAlgebrasPreorders.pairs N P).get k).2

namespace IncidenceAlgebrasPreorders

/-- Inclusion of subsets of `{1, …, n}` written as binary numbers: `S ⊆ T` when `S ||| T = T`. -/
def subsetRel (n : ℕ) (S T : Fin (2 ^ n)) : Prop :=
  (S : ℕ) ||| T = T

/-- Inclusion is decidable. -/
instance (n : ℕ) : DecidableRel (subsetRel n) :=
  fun S T => inferInstanceAs (Decidable ((S : ℕ) ||| T = T))

/-- Inclusion is reflexive. -/
theorem subsetRel_refl (n : ℕ) (S : Fin (2 ^ n)) : subsetRel n S S :=
  Nat.or_self _

/-- Inclusion is transitive. -/
theorem subsetRel_trans (n : ℕ) (S T U : Fin (2 ^ n)) (h₁ : subsetRel n S T)
    (h₂ : subsetRel n T U) : subsetRel n S U := by
  unfold subsetRel at *
  rw [← h₂, ← Nat.or_assoc, h₁]

end IncidenceAlgebrasPreorders

/-- Multiplication of the incidence algebra `I(B_n, F)` of the Boolean lattice of subsets of
`{1, …, n}` ordered by inclusion, the bilinear map `(x, y) ↦ xy`, whose basis `e_{S,T}` for `S ⊆ T`
multiplies by `e_{S,T} e_{U,V} = δ_{T,U} e_{S,V}`. The record takes `n ≥ 1`; the definition also
accepts `n = 0`. -/
noncomputable def booleanLatticeIncidenceMultiplication (n : ℕ) (F : Type*) [Field F] :
    IncidenceAlgebrasPreorders (2 ^ n) (IncidenceAlgebrasPreorders.subsetRel n)
        (IncidenceAlgebrasPreorders.subsetRel_refl n) (IncidenceAlgebrasPreorders.subsetRel_trans n)
        F →ₗ[F]
      IncidenceAlgebrasPreorders (2 ^ n) (IncidenceAlgebrasPreorders.subsetRel n)
          (IncidenceAlgebrasPreorders.subsetRel_refl n)
          (IncidenceAlgebrasPreorders.subsetRel_trans n) F →ₗ[F]
        IncidenceAlgebrasPreorders (2 ^ n) (IncidenceAlgebrasPreorders.subsetRel n)
          (IncidenceAlgebrasPreorders.subsetRel_refl n)
          (IncidenceAlgebrasPreorders.subsetRel_trans n) F :=
  LinearMap.mul F
    (IncidenceAlgebrasPreorders (2 ^ n) (IncidenceAlgebrasPreorders.subsetRel n)
      (IncidenceAlgebrasPreorders.subsetRel_refl n) (IncidenceAlgebrasPreorders.subsetRel_trans n)
      F)

end Catalogue
