import OpenTanuki.Coding.MatchingEquations
import OpenTanuki.Algebra.MaximalMinor
import OpenTanuki.Algebra.JacobianCriterion
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! The overlap bound and the rank of the matching equations at explicit nodes.

Let `p` and `G` be natural numbers, and let `ζ_b` (`b ∈ σ`) be nodes in a field `K`. Take pairwise
distinct coefficient vectors `v c ∈ K^p` (`c ∈ κ`, `|κ| ≤ G`), a word `l`, and sets `E c` of
indices `b` at which the polynomial with coefficients `v c` takes the value `l_b` at `ζ_b`. Write
`S = ∑ c, |E c|` and `R = |⋃ c, E c|`. We call the `ζ_b` matching nodes when two statements hold
for all such data. First, the overlap bound `S + 1 ≤ R + (|κ| - 1) p` holds when `|κ| ≥ 2`.
Second, the matching equations `v' c (ζ_b) = v' c' (ζ_b)` for `b ∈ E c ∩ E c'` have rank `S - R`
on families `v'` of coefficient vectors. At the generic points of a field of rational functions,
both statements follow from the list-decoding theorem for generic Reed-Solomon codes.

This module proves that the radix nodes `ζ_b = B^{N^{ι b}}` are matching nodes over every field of
characteristic zero, when `ι` numbers the indices injectively by natural numbers,
`(G - 1)(p - 1) < N` and `(G p)! < B`. The proof compares ranks of integer matrices at the generic
points and at the radix nodes. The matching matrix has one row for each pair `(b, c)` with
`b ∈ E c`, expressing `v' c (ζ_b) = v' c₀(b) (ζ_b)` for one fixed set `E c₀(b)` containing `b`.
Its entries are `0` and `± z_b^g` with `g < p`, so every row involves only one node, and each node
occurs in at most `|κ| - 1` nonzero rows. Hence every minor is an integer polynomial whose degree
in each node is at most `(|κ| - 1)(p - 1) < N`. Its coefficients have absolute values summing to at
most `(|κ| p)! < B`, since the matrix has `|κ| p` columns. By the radix lemma, a minor that is
nonzero as a polynomial stays nonzero at the radix point. A matrix over a field has rank at least
`k` exactly when some `k × k` minor is nonzero. So the matching matrix has the same rank at the
generic points and at the radix nodes, and the same holds after adjoining the rows
`v' c = v' c'` for a pair `c ≠ c'`.

For the overlap bound, suppose that a pattern of sets violates it. At the generic points, every
solution of its matching equations then has two equal polynomials. Otherwise the solution would
give pairwise distinct polynomials with these agreement sets, against the generic overlap bound.
So the solution space is covered by the finitely many subspaces on which two given polynomials
agree. A vector space over an infinite field covered by finitely many subspaces lies in one of
them. Thus all solutions satisfy `v' c = v' c'` for one pair `c ≠ c'`. This containment is the
equality of two ranks, which persists at the radix nodes. There the given distinct vectors solve
the matching equations, which is a contradiction. With the overlap bound on all subfamilies, the
rank formula at the generic points holds, and it persists at the radix nodes. -/

open Module Matrix

namespace OpenTanuki.Coding

/-! ## Determinants of matrices of signed monomials -/

section SignedMonomial

variable {σ : Type*}

/-- The sum of the absolute values of the coefficients is subadditive. This restates
`Radix.l1Norm_add_le`. -/
theorem l1Norm_add_le (f g : MvPolynomial σ ℤ) :
    Radix.l1Norm (f + g) ≤ Radix.l1Norm f + Radix.l1Norm g :=
  Radix.l1Norm_add_le f g

open MvPolynomial in
/-- The sum of the absolute values of the coefficients of the monomial `c z^d` is `|c|`. This
restates `Radix.l1Norm_monomial`. -/
theorem l1Norm_monomial (d : σ →₀ ℕ) (c : ℤ) :
    Radix.l1Norm (monomial d c) = c.natAbs :=
  Radix.l1Norm_monomial d c

open MvPolynomial in
/-- The sum of the absolute values of the coefficients of `∑ x ∈ s, c_x z^{d_x}` is at most
`∑ x ∈ s, |c_x|`. -/
theorem l1Norm_sum_monomial_le {ι : Type*} (s : Finset ι) (d : ι → σ →₀ ℕ) (c : ι → ℤ) :
    Radix.l1Norm (∑ x ∈ s, monomial (d x) (c x)) ≤ ∑ x ∈ s, (c x).natAbs :=
  (Radix.l1Norm_sum_le s _).trans_eq (Finset.sum_congr rfl fun _ _ => Radix.l1Norm_monomial _ _)

open MvPolynomial in
theorem degreeOf_sum_monomial_le {ι : Type*} (s : Finset ι) (d : ι → σ →₀ ℕ) (c : ι → ℤ)
    (v : σ) {N : ℕ} (h : ∀ x ∈ s, d x v ≤ N) :
    degreeOf v (∑ x ∈ s, monomial (d x) (c x)) ≤ N := by
  classical
  refine (degreeOf_sum_le v s _).trans (Finset.sup_le fun x hx => ?_)
  refine degreeOf_le_iff.mpr fun m hm => ?_
  have := support_monomial_subset hm
  rw [Finset.mem_singleton] at this
  rw [this]
  exact h x hx

open MvPolynomial in
/-- The determinant of a square matrix of signed monomials. Let the entry of a `k × k` matrix
in row `i` and column `j` be the monomial with exponent vector `d i j` and coefficient
`ε i j ∈ {-1, 0, 1}`, and suppose that the exponent of the variable `v` in row `i` is at most
`w i v`. Then the determinant has coefficients whose absolute values sum to at most `k!`, and its
degree in `v` is at most `∑ i, w i v`. -/
theorem det_signedMonomial_bounds {n : Type*} [Fintype n] [DecidableEq n]
    (d : n → n → σ →₀ ℕ) (ε : n → n → ℤ) (hε : ∀ i j, |ε i j| ≤ 1) (w : n → σ → ℕ)
    (hw : ∀ i j v, d i j v ≤ w i v) :
    Radix.l1Norm (Matrix.of fun i j => monomial (d i j) (ε i j)).det ≤
        (Fintype.card n).factorial ∧
      ∀ v, degreeOf v (Matrix.of fun i j => monomial (d i j) (ε i j)).det ≤ ∑ i, w i v := by
  classical
  have hdet : (Matrix.of fun i j => monomial (d i j) (ε i j)).det =
      ∑ τ : Equiv.Perm n, monomial (∑ i, d (τ i) i)
        (((Equiv.Perm.sign τ : ℤˣ) : ℤ) * ∏ i, ε (τ i) i) := by
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [Matrix.of_apply]
    rw [← monomial_sum_prod, Units.smul_def, smul_monomial, smul_eq_mul]
  rw [hdet]
  refine ⟨(l1Norm_sum_monomial_le _ _ _).trans ?_, fun v => degreeOf_sum_monomial_le _ _ _ v
    fun τ _ => ?_⟩
  · calc ∑ τ : Equiv.Perm n, (((Equiv.Perm.sign τ : ℤˣ) : ℤ) * ∏ i, ε (τ i) i).natAbs
        ≤ ∑ _τ : Equiv.Perm n, 1 := Finset.sum_le_sum fun τ _ => by
          have h1 : |((Equiv.Perm.sign τ : ℤˣ) : ℤ)| = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
          have h2 : |∏ i, ε (τ i) i| ≤ 1 := by
            rw [Finset.abs_prod]
            exact Finset.prod_le_one₀ (fun i _ => abs_nonneg _) fun i _ => hε (τ i) i
          have h3 : |((Equiv.Perm.sign τ : ℤˣ) : ℤ) * ∏ i, ε (τ i) i| ≤ 1 := by
            rw [abs_mul, h1, one_mul]; exact h2
          rw [Int.abs_eq_natAbs] at h3
          omega
      _ = (Fintype.card n).factorial := by simp [Fintype.card_perm]
  · rw [Finsupp.finsetSum_apply]
    calc ∑ i, d (τ i) i v ≤ ∑ i, w (τ i) v := Finset.sum_le_sum fun i _ => hw _ _ _
      _ = ∑ i, w i v := Equiv.sum_comp τ (fun i => w i v)

end SignedMonomial

/-! ## Ranks through minors -/

section RankMinors

variable {m n : Type*} [Fintype m] [Fintype n]

/-- A matrix over a field has rank at least `k` exactly when it has a nonzero `k × k` minor. -/
theorem le_rank_iff_exists_det_ne_zero {K : Type*} [Field K] (A : Matrix m n K) (k : ℕ) :
    k ≤ A.rank ↔ ∃ (r : Fin k → m) (e : Fin k → n), (A.submatrix r e).det ≠ 0 := by
  refine ⟨fun h => OpenTanuki.exists_submatrix_det_ne_zero_of_le_rank A h, ?_⟩
  rintro ⟨r, e, h⟩
  have h1 := Matrix.rank_of_det_ne_zero h
  have h2 := Matrix.rank_submatrix_le A r e
  rw [Fintype.card_fin] at h1
  omega

/-- Let `A` be a matrix over a commutative ring `R`, and let `φ : R → K` and `ψ : R → L` be ring
homomorphisms to fields. If every square minor of `A` has nonzero image under `φ` exactly when it
has nonzero image under `ψ`, then the images of `A` under `φ` and `ψ` have the same rank. -/
theorem rank_map_eq_of_det_ne_zero_iff {R K L : Type*} [CommRing R] [Field K] [Field L]
    (φ : R →+* K) (ψ : R →+* L) (A : Matrix m n R)
    (h : ∀ k (r : Fin k → m) (e : Fin k → n),
      φ (A.submatrix r e).det ≠ 0 ↔ ψ (A.submatrix r e).det ≠ 0) :
    (A.map φ).rank = (A.map ψ).rank := by
  have key : ∀ k, k ≤ (A.map φ).rank ↔ k ≤ (A.map ψ).rank := fun k => by
    rw [le_rank_iff_exists_det_ne_zero, le_rank_iff_exists_det_ne_zero]
    simp only [Matrix.submatrix_map]
    refine exists_congr fun r => exists_congr fun e => ?_
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det]
    exact h k r e
  exact le_antisymm ((key _).mp le_rfl) ((key _).mpr le_rfl)

/-- Ranks of integer polynomial matrices persist under the radix substitution. Let `A` be a
matrix whose entries are signed monomials in variables `z_v` (`v ∈ σ`): the entry in row `i` and
column `j` is `ε i j z^{d i j}` with `ε i j ∈ {-1, 0, 1}`. Suppose that the exponent of `z_v` in
row `i` is at most `w i v`, that `∑ i, w i v < E` for every `v`, and that `N! < B`, where `N` is
the number of columns. Let `ι` number the variables injectively by natural numbers. Then, over a
field `L` of characteristic zero, the matrix at the point `z_v = B^{E^{ι v}}` has the same rank as
the image of `A` under any injective ring homomorphism `φ`, for instance into the field of
rational functions in the `z_v`. -/
theorem rank_map_radix_eq {σ : Type*} (A : Matrix m n (MvPolynomial σ ℤ))
    (d : m → n → σ →₀ ℕ) (ε : m → n → ℤ)
    (hA : ∀ i j, A i j = MvPolynomial.monomial (d i j) (ε i j)) (hε : ∀ i j, |ε i j| ≤ 1)
    (w : m → σ → ℕ) (hw : ∀ i j v, d i j v ≤ w i v) (ι : σ → ℕ) (hι : Function.Injective ι)
    {E B : ℕ} (hE : ∀ v, ∑ i, w i v < E) (hB : (Fintype.card n).factorial < B)
    {K L : Type*} [Field K] [Field L] [CharZero L] (φ : MvPolynomial σ ℤ →+* K)
    (hφ : Function.Injective φ) :
    (A.map ((Int.castRingHom L).comp
      (MvPolynomial.eval fun v => (B : ℤ) ^ (E ^ ι v)))).rank = (A.map φ).rank := by
  classical
  symm
  refine rank_map_eq_of_det_ne_zero_iff _ _ A fun k r e => ?_
  rw [map_ne_zero_iff φ hφ, RingHom.comp_apply, eq_intCast, Int.cast_ne_zero]
  refine ⟨fun hdet => ?_, fun h h0 => h (by rw [h0, map_zero])⟩
  have hr : Function.Injective r := by
    intro a b hab
    by_contra hne
    exact hdet (Matrix.det_zero_of_row_eq hne (by ext c; simp [hab]))
  have he : Function.Injective e := by
    intro a b hab
    by_contra hne
    exact hdet (Matrix.det_zero_of_column_eq hne (by intro c; simp [hab]))
  have hsub : A.submatrix r e =
      Matrix.of fun i j => MvPolynomial.monomial (d (r i) (e j)) (ε (r i) (e j)) := by
    ext i j
    simp [hA]
  obtain ⟨hnorm, hdeg⟩ := det_signedMonomial_bounds (fun i j => d (r i) (e j))
    (fun i j => ε (r i) (e j)) (fun i j => hε _ _) (fun i v => w (r i) v)
    (fun i j v => hw _ _ v)
  rw [← hsub] at hnorm hdeg
  have hk : k ≤ Fintype.card n := by
    simpa using Fintype.card_le_of_injective e he
  refine Radix.eval_radix_ne_zero ι hι hdet (fun v => ?_) ?_
  · refine (hdeg v).trans_lt (lt_of_le_of_lt ?_ (hE v))
    calc ∑ i, w (r i) v = ∑ i' ∈ Finset.univ.image r, w i' v :=
          (Finset.sum_image (f := fun i' => w i' v) fun a _ b _ h => hr h).symm
      _ ≤ ∑ i', w i' v := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  · refine hnorm.trans_lt (lt_of_le_of_lt ?_ hB)
    rw [Fintype.card_fin]
    exact Nat.factorial_le hk

end RankMinors

/-! ## Matching equations in coefficient form -/

section MatchingMatrix

open Polynomial

variable {σ κ : Type*}

/-- The value `∑ g < p, x_g a_b^g` at the node `a_b` of the polynomial with coefficient vector
`x`, that is, the product of row `b` of the Vandermonde matrix `(a_b^g)` with `x`. -/
def evalVec {R : Type*} [CommSemiring R] (a : σ → R) (b : σ) {p : ℕ} (x : Fin p → R) : R :=
  ∑ g, x g * a b ^ (g : ℕ)

/-- The solutions of the matching equations in coefficient form. Let `a_b` be nodes in a field
`K` and `E c` (`c ∈ κ`) sets of row indices. The solutions are the families of coefficient vectors
`x (c, ·) ∈ K^p` whose polynomials take equal values at `a_b` whenever `b ∈ E c ∩ E c'`. -/
def matchSolVec {K : Type*} [Field K] (a : σ → K) (p : ℕ) (E : κ → Finset σ) :
    Submodule K (κ × Fin p → K) where
  carrier := {x | ∀ b c c', b ∈ E c → b ∈ E c' →
    evalVec a b (fun g => x (c, g)) = evalVec a b (fun g => x (c', g))}
  add_mem' := by
    intro x y hx hy b c c' hc hc'
    have h1 := hx b c c' hc hc'
    have h2 := hy b c c' hc hc'
    simp only [evalVec, Pi.add_apply, add_mul, Finset.sum_add_distrib] at h1 h2 ⊢
    rw [h1, h2]
  zero_mem' := fun _ _ _ _ _ => by simp [evalVec]
  smul_mem' := by
    intro t x hx b c c' hc hc'
    have h1 := hx b c c' hc hc'
    simp only [evalVec, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at h1 ⊢
    rw [h1]

/-- The integer coefficient of the matching matrix: in row `(b, c)` and in the columns of the
polynomial `c'`, it is `[c' = c] - [c' = c₀ b]` when `b ∈ E c ∩ E (c₀ b)`, and `0` otherwise. -/
def matchCoeff [DecidableEq σ] [DecidableEq κ] (E : κ → Finset σ) (c₀ : σ → κ) (b : σ)
    (c c' : κ) : ℤ :=
  if b ∈ E c ∧ b ∈ E (c₀ b) then (if c' = c then 1 else 0) - (if c' = c₀ b then 1 else 0) else 0

/-- The matching matrix. Its row `(b, c)` expresses the equation
`r_c(a_b) - r_{c₀ b}(a_b) = 0` in the coefficients of the polynomials `r_c`, when
`b ∈ E c ∩ E (c₀ b)`, and is zero otherwise. For each `b` the index `c₀ b` is one fixed set
containing `b`, so `b` occurs in at most `|κ| - 1` nonzero rows. -/
def matchMatrix {R : Type*} [CommRing R] [DecidableEq σ] [DecidableEq κ] (a : σ → R) (p : ℕ)
    (E : κ → Finset σ) (c₀ : σ → κ) : Matrix (σ × κ) (κ × Fin p) R :=
  Matrix.of fun i j => (matchCoeff E c₀ i.1 i.2 j.1 : R) * a i.1 ^ (j.2 : ℕ)

/-- The integer coefficient of the pair matrix: `[g' = g] ([c'' = c] - [c'' = c'])`. -/
def pairCoeff [DecidableEq κ] {p : ℕ} (c c' : κ) (g : Fin p) (j : κ × Fin p) : ℤ :=
  if j.2 = g then (if j.1 = c then 1 else 0) - (if j.1 = c' then 1 else 0) else 0

/-- The pair matrix: its row `g` expresses `x (c, g) - x (c', g) = 0`. -/
def pairMatrix {R : Type*} [CommRing R] [DecidableEq κ] (p : ℕ) (c c' : κ) :
    Matrix (Fin p) (κ × Fin p) R :=
  Matrix.of fun g j => (pairCoeff c c' g j : R)

theorem matchMatrix_map {R S : Type*} [CommRing R] [CommRing S] [DecidableEq σ] [DecidableEq κ]
    (f : R →+* S)
    (a : σ → R) (p : ℕ) (E : κ → Finset σ) (c₀ : σ → κ) :
    (matchMatrix a p E c₀).map f = matchMatrix (fun b => f (a b)) p E c₀ := by
  ext i j
  simp [matchMatrix]

theorem pairMatrix_map {R S : Type*} [CommRing R] [CommRing S] [DecidableEq κ] (f : R →+* S)
    (p : ℕ) (c c' : κ) : (pairMatrix p c c' : Matrix _ _ R).map f = pairMatrix p c c' := by
  ext i j
  simp [pairMatrix]

/-- The coefficient vectors of polynomials of degree less than `p`. -/
noncomputable def coeffEquiv (K : Type*) [Field K] (κ : Type*) (p : ℕ) :
    (κ × Fin p → K) ≃ₗ[K] (κ → degreeLT K p) where
  toFun x c := (degreeLTEquiv K p).symm fun g => x (c, g)
  invFun r q := degreeLTEquiv K p (r q.1) q.2
  map_add' x y := by
    funext c
    simp only [Pi.add_apply]
    rw [← map_add]
    rfl
  map_smul' t x := by
    funext c
    simp only [Pi.smul_apply, RingHom.id_apply]
    rw [← map_smul]
    rfl
  left_inv x := by
    funext q
    simp
  right_inv r := by
    funext c
    simp

theorem eval_coeffEquiv {K : Type*} [Field K] {p : ℕ} (x : κ × Fin p → K) (c : κ) (y : K) :
    ((coeffEquiv K κ p x c : degreeLT K p) : K[X]).eval y =
      ∑ g : Fin p, x (c, g) * y ^ (g : ℕ) := by
  change (∑ i : Fin p, Polynomial.monomial (i : ℕ) (x (c, i))).eval y = _
  simp [Polynomial.eval_finsetSum, Polynomial.eval_monomial]

variable [Fintype κ] [DecidableEq κ] [DecidableEq σ]

omit [DecidableEq σ] in
theorem sum_sum_ite_eq {ι R : Type*} [Fintype ι] [AddCommMonoid R] (c : κ) (f : κ → ι → R) :
    ∑ c', ∑ g, (if c' = c then f c' g else 0) = ∑ g, f c g := by
  rw [Finset.sum_eq_single c (fun c' _ h => by simp [h]) (by simp)]
  simp

theorem matchMatrix_mulVec {R : Type*} [CommRing R] (a : σ → R) (p : ℕ) (E : κ → Finset σ)
    (c₀ : σ → κ) (x : κ × Fin p → R) (b : σ) (c : κ) :
    (matchMatrix a p E c₀ *ᵥ x) (b, c) = if b ∈ E c ∧ b ∈ E (c₀ b) then
      evalVec a b (fun g => x (c, g)) - evalVec a b (fun g => x (c₀ b, g)) else 0 := by
  simp only [Matrix.mulVec, dotProduct, matchMatrix, Matrix.of_apply, matchCoeff]
  split_ifs with h
  · rw [Fintype.sum_prod_type]
    have hterm : ∀ (c' : κ) (g : Fin p), ((((if c' = c then 1 else 0) -
        (if c' = c₀ b then 1 else 0) : ℤ) : R) * a b ^ (g : ℕ)) * x (c', g) =
        (if c' = c then a b ^ (g : ℕ) * x (c', g) else 0) -
          (if c' = c₀ b then a b ^ (g : ℕ) * x (c', g) else 0) := by
      intro c' g
      simp only [Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero, sub_mul, ite_mul, one_mul,
        zero_mul]
    simp only [hterm, Finset.sum_sub_distrib, sum_sum_ite_eq, evalVec]
    congr 1 <;> exact Finset.sum_congr rfl fun g _ => mul_comm _ _
  · simp

theorem pairMatrix_mulVec {R : Type*} [CommRing R] (p : ℕ) (c c' : κ) (x : κ × Fin p → R)
    (g : Fin p) : (pairMatrix p c c' *ᵥ x) g = x (c, g) - x (c', g) := by
  simp only [Matrix.mulVec, dotProduct, pairMatrix, Matrix.of_apply, pairCoeff]
  rw [Fintype.sum_prod_type]
  simp only [Int.cast_ite, Int.cast_sub, Int.cast_one, Int.cast_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_mul, one_mul, Finset.sum_sub_distrib]

variable {K : Type*} [Field K]

/-- When `c₀ b` is a set containing `b` for every `b` in some set, the kernel of the matching
matrix is the space of solutions of the matching equations. -/
theorem ker_matchMatrix (a : σ → K) (p : ℕ) (E : κ → Finset σ) (c₀ : σ → κ)
    (hc₀ : ∀ b c, b ∈ E c → b ∈ E (c₀ b)) :
    LinearMap.ker (matchMatrix a p E c₀).mulVecLin = matchSolVec a p E := by
  ext x
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro h b c c' hc hc'
    have h1 := congrFun h (b, c)
    have h2 := congrFun h (b, c')
    simp only [matchMatrix_mulVec, hc, hc₀ b c hc, hc', and_self, ↓reduceIte,
      Pi.zero_apply, sub_eq_zero] at h1 h2
    rw [h1, h2]
  · intro hx
    funext ⟨b, c⟩
    rw [matchMatrix_mulVec, Pi.zero_apply]
    split_ifs with h
    · rw [hx b c (c₀ b) h.1 h.2, sub_self]
    · rfl

/-- The kernel of the pair matrix of `c` and `c'` consists of the families with
`x (c, ·) = x (c', ·)`. -/
theorem mem_ker_pairMatrix {p : ℕ} (c c' : κ) (x : κ × Fin p → K) :
    x ∈ LinearMap.ker (pairMatrix p c c' : Matrix _ _ K).mulVecLin ↔ ∀ g, x (c, g) = x (c', g) := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff]
  simp only [pairMatrix_mulVec, Pi.zero_apply, sub_eq_zero]

/-- The kernel of a matrix stacked from two blocks of rows is the intersection of the kernels. -/
theorem ker_fromRows {m₁ m₂ n : Type*} [Fintype n] (A₁ : Matrix m₁ n K) (A₂ : Matrix m₂ n K) :
    LinearMap.ker (Matrix.fromRows A₁ A₂).mulVecLin =
      LinearMap.ker A₁.mulVecLin ⊓ LinearMap.ker A₂.mulVecLin := by
  ext x
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_inf, Matrix.fromRows_mulVec]
  constructor
  · intro h
    exact ⟨funext fun i => by simpa using congrFun h (Sum.inl i),
      funext fun i => by simpa using congrFun h (Sum.inr i)⟩
  · rintro ⟨h1, h2⟩
    funext i
    rcases i with i | i
    · simpa using congrFun h1 i
    · simpa using congrFun h2 i

/-- Rank-nullity for matrices: the rank plus the dimension of the kernel is the number of
columns. -/
theorem rank_add_finrank_ker {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n K) :
    A.rank + finrank K (LinearMap.ker A.mulVecLin) = Fintype.card n := by
  have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rwa [Module.finrank_fintype_fun_eq_card] at h

omit [Fintype κ] [DecidableEq κ] [DecidableEq σ] in
/-- The polynomial form and the coefficient form of the matching equations have solution spaces
of the same dimension. -/
theorem finrank_matchSolVec (a : σ → K) (p : ℕ) (E : κ → Finset σ) :
    finrank K (matchSolVec a p E) = finrank K (matchSol a p E) := by
  have hmap : (matchSolVec a p E).map (coeffEquiv K κ p : (κ × Fin p → K) →ₗ[K] _) =
      matchSol a p E := by
    ext r
    rw [Submodule.mem_map_equiv]
    have key : ∀ b c, evalVec a b (fun g => (coeffEquiv K κ p).symm r (c, g)) =
        ((r c : degreeLT K p) : K[X]).eval (a b) := by
      intro b c
      have := eval_coeffEquiv ((coeffEquiv K κ p).symm r) c (a b)
      rw [LinearEquiv.apply_symm_apply] at this
      rw [this]
      rfl
    change (∀ b c c', b ∈ E c → b ∈ E c' → _ = _) ↔ (∀ b c c', b ∈ E c → b ∈ E c' → _ = _)
    simp only [key]
  rw [← hmap, LinearEquiv.finrank_map_eq]

omit [Fintype κ] [DecidableEq κ] in
theorem coeff_coeffEquiv {K : Type*} [Field K] {p : ℕ} (x : κ × Fin p → K) (c : κ) (g : Fin p) :
    ((coeffEquiv K κ p x c : degreeLT K p) : K[X]).coeff g = x (c, g) :=
  congrFun ((degreeLTEquiv K p).apply_symm_apply fun g => x (c, g)) g

end MatchingMatrix

/-! ## Overlap and rank at radix nodes -/

section Radix

open Polynomial

universe u

/-- Matching nodes. Nodes `a_b` (`b ∈ σ`) in a field `K` are matching nodes for degree less than
`p` and at most `G` polynomials when the following holds. Let `v c` (`c ∈ κ`, `|κ| ≤ G`) be
pairwise distinct coefficient vectors in `K^p`, let `l` be a word, and let `E c` be sets of
indices `b` with `v c (a_b) = l_b`. Write `S = ∑ c, |E c|` and `R = |⋃ c, E c|`. Then the overlap
bound `S + 1 ≤ R + (|κ| - 1) p` holds when `|κ| ≥ 2`, and the matching equations have rank
`S - R`: their solutions form a space of dimension `R + |κ| p - S`. -/
def MatchingNodes {K : Type u} [Field K] {σ : Type*} [DecidableEq σ] (a : σ → K) (p G : ℕ) :
    Prop :=
  ∀ (κ : Type u) [Fintype κ] [DecidableEq κ], Fintype.card κ ≤ G →
    ∀ (v : κ → Fin p → K), Function.Injective v → ∀ (l : σ → K) (E : κ → Finset σ),
      (∀ c, ∀ b ∈ E c, evalVec a b (v c) = l b) →
      (2 ≤ Fintype.card κ → ∑ c, (E c).card + 1 ≤
        (Finset.univ.biUnion E).card + (Fintype.card κ - 1) * p) ∧
      finrank K (matchSolVec a p E) + ∑ c, (E c).card =
        (Finset.univ.biUnion E).card + Fintype.card κ * p

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The embedding of integer polynomials into the field of rational functions over `ℚ`. -/
noncomputable def intToFrac (σ : Type*) :
    MvPolynomial σ ℤ →+* FractionRing (MvPolynomial σ ℚ) :=
  (algebraMap (MvPolynomial σ ℚ) (FractionRing (MvPolynomial σ ℚ))).comp
    (MvPolynomial.map (Int.castRingHom ℚ))

omit [Fintype σ] [DecidableEq σ] in
theorem intToFrac_injective : Function.Injective (intToFrac σ) := by
  have h1 : Function.Injective (MvPolynomial.map (σ := σ) (Int.castRingHom ℚ)) :=
    MvPolynomial.map_injective _ (by
      simpa using (Int.cast_injective : Function.Injective (Int.cast : ℤ → ℚ)))
  exact (IsFractionRing.injective (MvPolynomial σ ℚ) _).comp h1

omit [Fintype σ] [DecidableEq σ] in
theorem intToFrac_X (b : σ) : intToFrac σ (MvPolynomial.X b) = genericPoint ℚ σ b := by
  simp [intToFrac, genericPoint]

/-- Evaluation of integer polynomials at the radix point `z_v = B^{N^{ι v}}`, followed by the
cast to a field `K`. -/
noncomputable def radixEval (K : Type*) [Field K] (ι : σ → ℕ) (N B : ℕ) :
    MvPolynomial σ ℤ →+* K :=
  (Int.castRingHom K).comp (MvPolynomial.eval fun v => (B : ℤ) ^ (N ^ ι v))

omit [Fintype σ] [DecidableEq σ] in
theorem radixEval_X (K : Type*) [Field K] (ι : σ → ℕ) (N B : ℕ) (b : σ) :
    radixEval K ι N B (MvPolynomial.X b) = ((B ^ (N ^ ι b) : ℕ) : K) := by
  simp [radixEval]

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [Fintype σ] [Fintype κ] in
theorem matchMatrix_X_eq (p : ℕ) (E : κ → Finset σ) (c₀ : σ → κ) (i : σ × κ) (j : κ × Fin p) :
    matchMatrix (MvPolynomial.X : σ → MvPolynomial σ ℤ) p E c₀ i j =
      MvPolynomial.monomial (if matchCoeff E c₀ i.1 i.2 j.1 = 0 then 0 else
        Finsupp.single i.1 (j.2 : ℕ)) (matchCoeff E c₀ i.1 i.2 j.1) := by
  simp only [matchMatrix, Matrix.of_apply]
  split_ifs with h
  · rw [h]; simp
  · rw [MvPolynomial.X_pow_eq_monomial,
      ← eq_intCast (MvPolynomial.C : ℤ →+* MvPolynomial σ ℤ), MvPolynomial.C_mul_monomial, mul_one]

omit [Fintype σ] [Fintype κ] in
theorem abs_matchCoeff_le (E : κ → Finset σ) (c₀ : σ → κ) (b : σ) (c c' : κ) :
    |matchCoeff E c₀ b c c'| ≤ 1 := by
  unfold matchCoeff
  split_ifs <;> simp

omit [Fintype σ] [DecidableEq σ] [Fintype κ] in
theorem abs_pairCoeff_le {p : ℕ} (c c' : κ) (g : Fin p) (j : κ × Fin p) :
    |pairCoeff c c' g j| ≤ 1 := by
  unfold pairCoeff
  split_ifs <;> simp

/-- The row weights of the matching matrix: row `(b, c)` has degree at most `p - 1` in the node
`b` when it is nonzero, and degree `0` in every other node. -/
def matchWeight (p : ℕ) (E : κ → Finset σ) (c₀ : σ → κ) (i : σ × κ) (v : σ) : ℕ :=
  if v = i.1 ∧ i.1 ∈ E i.2 ∧ i.1 ∈ E (c₀ i.1) ∧ i.2 ≠ c₀ i.1 then p - 1 else 0

omit [Fintype σ] [Fintype κ] in
theorem matchExp_le (p : ℕ) (E : κ → Finset σ) (c₀ : σ → κ) (i : σ × κ) (j : κ × Fin p)
    (v : σ) : (if matchCoeff E c₀ i.1 i.2 j.1 = 0 then 0 else
      Finsupp.single i.1 (j.2 : ℕ)) v ≤ matchWeight p E c₀ i v := by
  by_cases h0 : matchCoeff E c₀ i.1 i.2 j.1 = 0
  · simp [h0]
  · have hcond : i.1 ∈ E i.2 ∧ i.1 ∈ E (c₀ i.1) := by
      by_contra hc
      exact h0 (by simp [matchCoeff, hc])
    have hne : i.2 ≠ c₀ i.1 := by
      intro he
      exact h0 (by simp [matchCoeff, hcond, he])
    simp only [h0, ↓reduceIte]
    by_cases hv : v = i.1
    · subst hv
      simp only [matchWeight, hcond, hne, ne_eq, not_false_eq_true, and_self, ↓reduceIte,
        Finsupp.single_eq_same]
      have := j.2.isLt
      omega
    · simp [matchWeight, hv]

theorem sum_matchWeight_le (p : ℕ) (E : κ → Finset σ) (c₀ : σ → κ) (v : σ) :
    ∑ i, matchWeight p E c₀ i v ≤ (Fintype.card κ - 1) * (p - 1) := by
  classical
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single v (fun b _ hb => Finset.sum_eq_zero fun c _ => by
    simp [matchWeight, Ne.symm hb]) (by simp)]
  calc ∑ c, matchWeight p E c₀ (v, c) v
      ≤ ∑ c ∈ Finset.univ.erase (c₀ v), (p - 1) := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (c₀ v))]
        have h0 : matchWeight p E c₀ (v, c₀ v) v = 0 := by simp [matchWeight]
        rw [h0, add_zero]
        exact Finset.sum_le_sum fun c _ => by unfold matchWeight; split_ifs <;> omega
    _ = (Fintype.card κ - 1) * (p - 1) := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          smul_eq_mul]

/-- The ranks of the matching matrix at the radix nodes and at the generic nodes agree. -/
theorem rank_matchMatrix_radix (K : Type*) [Field K] [CharZero K] (ι : σ → ℕ)
    (hι : Function.Injective ι) {p N B : ℕ} (hN : (Fintype.card κ - 1) * (p - 1) < N)
    (hB : (Fintype.card κ * p).factorial < B) (E : κ → Finset σ) (c₀ : σ → κ) :
    (matchMatrix (fun b => ((B ^ (N ^ ι b) : ℕ) : K)) p E c₀).rank =
      (matchMatrix (genericPoint ℚ σ) p E c₀).rank := by
  have h := rank_map_radix_eq (matchMatrix (MvPolynomial.X : σ → MvPolynomial σ ℤ) p E c₀)
    _ _ (matchMatrix_X_eq p E c₀) (fun i j => abs_matchCoeff_le E c₀ i.1 i.2 j.1)
    (matchWeight p E c₀) (fun i j v => matchExp_le p E c₀ i j v) ι hι
    (fun v => (sum_matchWeight_le p E c₀ v).trans_lt hN)
    (by rwa [Fintype.card_prod, Fintype.card_fin]) (L := K) (intToFrac σ) intToFrac_injective
  rw [matchMatrix_map, matchMatrix_map] at h
  simp only [intToFrac_X] at h
  convert h using 3
  funext b
  rw [← radixEval_X K ι N B b]
  rfl

/-- The ranks of the matching matrix stacked with a pair matrix, at the radix nodes and at the
generic nodes, agree. -/
theorem rank_fromRows_pairMatrix_radix (K : Type*) [Field K] [CharZero K] (ι : σ → ℕ)
    (hι : Function.Injective ι) {p N B : ℕ} (hN : (Fintype.card κ - 1) * (p - 1) < N)
    (hB : (Fintype.card κ * p).factorial < B) (E : κ → Finset σ) (c₀ : σ → κ) (c c' : κ) :
    (Matrix.fromRows (matchMatrix (fun b => ((B ^ (N ^ ι b) : ℕ) : K)) p E c₀)
        (pairMatrix p c c')).rank =
      (Matrix.fromRows (matchMatrix (genericPoint ℚ σ) p E c₀) (pairMatrix p c c')).rank := by
  have h := rank_map_radix_eq (Matrix.fromRows
      (matchMatrix (MvPolynomial.X : σ → MvPolynomial σ ℤ) p E c₀) (pairMatrix p c c'))
    (fun i j => Sum.elim (fun i => if matchCoeff E c₀ i.1 i.2 j.1 = 0 then 0 else
        Finsupp.single i.1 (j.2 : ℕ)) (fun _ => 0) i)
    (fun i j => Sum.elim (fun i => matchCoeff E c₀ i.1 i.2 j.1) (fun g => pairCoeff c c' g j) i)
    (fun i j => by
      rcases i with i | g
      · exact matchMatrix_X_eq p E c₀ i j
      · simp [pairMatrix])
    (fun i j => by
      rcases i with i | g
      · exact abs_matchCoeff_le E c₀ i.1 i.2 j.1
      · exact abs_pairCoeff_le c c' g j)
    (fun i v => Sum.elim (fun i => matchWeight p E c₀ i v) (fun _ => 0) i)
    (fun i j v => by
      rcases i with i | g
      · exact matchExp_le p E c₀ i j v
      · simp) ι hι
    (fun v => by
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const_zero, add_zero]
      exact (sum_matchWeight_le p E c₀ v).trans_lt hN)
    (by rwa [Fintype.card_prod, Fintype.card_fin]) (L := K) (intToFrac σ) intToFrac_injective
  rw [Matrix.fromRows_map, Matrix.fromRows_map, matchMatrix_map, matchMatrix_map,
    pairMatrix_map, pairMatrix_map] at h
  simp only [intToFrac_X] at h
  convert h using 4
  funext b
  rw [← radixEval_X K ι N B b]
  rfl

omit [Fintype σ] in
theorem ker_fromRows_matchMatrix {L : Type*} [Field L] (z : σ → L) (p : ℕ) (E : κ → Finset σ)
    (c₀ : σ → κ) (hc₀ : ∀ b c, b ∈ E c → b ∈ E (c₀ b)) (c c' : κ) :
    LinearMap.ker (Matrix.fromRows (matchMatrix z p E c₀) (pairMatrix p c c')).mulVecLin =
      matchSolVec z p E ⊓ LinearMap.ker (pairMatrix p c c' : Matrix _ _ L).mulVecLin := by
  rw [ker_fromRows, ker_matchMatrix z p E c₀ hc₀]

omit [Fintype σ] [DecidableEq σ] in
theorem charZero_genericField : CharZero (FractionRing (MvPolynomial σ ℚ)) :=
  (RingHom.charZero_iff (IsFractionRing.injective (MvPolynomial σ ℚ) _)).mp inferInstance

omit [Fintype σ] [DecidableEq κ] in
/-- A choice of one set containing each covered index. -/
theorem exists_base_choice [Nonempty κ] (E : κ → Finset σ) :
    ∃ c₀ : σ → κ, ∀ b c, b ∈ E c → b ∈ E (c₀ b) := by
  classical
  refine ⟨fun b => if h : ∃ c, b ∈ E c then h.choose else Classical.arbitrary κ, fun b c hb => ?_⟩
  have h : ∃ c, b ∈ E c := ⟨c, hb⟩
  simp only [h, ↓reduceDIte]
  exact h.choose_spec

/-- The overlap bound at radix nodes. Let `ι` number the indices `b ∈ σ` injectively by natural
numbers, and let `N` and `B` satisfy `(G - 1)(p - 1) < N` and `(G p)! < B`. Over a field `K` of
characteristic zero, take the nodes `ζ_b = B^{N^{ι b}}`. Let `v c` (`c ∈ κ`, `2 ≤ |κ| ≤ G`) be
pairwise distinct coefficient vectors in `K^p`, let `l` be a word, and let `E c` be sets of
indices `b` with `v c (ζ_b) = l_b`. Then `∑ c, |E c| + 1 ≤ |⋃ c, E c| + (|κ| - 1) p`. -/
theorem radix_overlap (K : Type*) [Field K] [CharZero K] (ι : σ → ℕ) (hι : Function.Injective ι)
    {p G N B : ℕ} (hN : (G - 1) * (p - 1) < N) (hB : (G * p).factorial < B)
    (hκ2 : 2 ≤ Fintype.card κ) (hκG : Fintype.card κ ≤ G) (v : κ → Fin p → K)
    (hv : Function.Injective v) (l : σ → K) (E : κ → Finset σ)
    (hE : ∀ c, ∀ b ∈ E c, evalVec (fun b => ((B ^ (N ^ ι b) : ℕ) : K)) b (v c) = l b) :
    ∑ c, (E c).card + 1 ≤ (Finset.univ.biUnion E).card + (Fintype.card κ - 1) * p := by
  classical
  by_contra hcon
  push Not at hcon
  have hne : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨c₀, hc₀⟩ := exists_base_choice E
  set Kg := FractionRing (MvPolynomial σ ℚ)
  set a := genericPoint ℚ σ
  set ζ : σ → K := fun b => ((B ^ (N ^ ι b) : ℕ) : K)
  have hN' : (Fintype.card κ - 1) * (p - 1) < N :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hN
  have hB' : (Fintype.card κ * p).factorial < B :=
    lt_of_le_of_lt (Nat.factorial_le (Nat.mul_le_mul_right _ hκG)) hB
  have : CharZero Kg := charZero_genericField
  have : Infinite Kg := Infinite.of_injective (Nat.cast : ℕ → Kg) Nat.cast_injective
  -- at generic nodes, every solution has two equal polynomials
  obtain ⟨c, c', hcc', hle⟩ : ∃ c c', c ≠ c' ∧ matchSolVec a p E ≤
      LinearMap.ker (pairMatrix p c c' : Matrix _ _ Kg).mulVecLin := by
    by_contra hall
    push Not at hall
    let W := matchSolVec a p E
    let fam : {q : κ × κ // q.1 ≠ q.2} → Submodule Kg W := fun q =>
      (LinearMap.ker (pairMatrix p q.1.1 q.1.2 : Matrix _ _ Kg).mulVecLin).comap W.subtype
    have hfam : ∀ q, fam q ≠ ⊤ := by
      intro q htop
      obtain ⟨x, hxW, hx⟩ := Set.not_subset.mp (hall q.1.1 q.1.2 q.2)
      have : (⟨x, hxW⟩ : W) ∈ fam q := htop ▸ Submodule.mem_top
      exact hx this
    obtain ⟨⟨x, hxW⟩, hxq⟩ := Submodule.exists_forall_notMem_of_forall_ne_top fam hfam
    let r : κ → Kg[X] := fun c => ((coeffEquiv Kg κ p x c : degreeLT Kg p) : Kg[X])
    have hr : ∀ c, r c ∈ degreeLT Kg p := fun c => (coeffEquiv Kg κ p x c).2
    have hrinj : Function.Injective r := by
      intro c1 c2 h12
      by_contra hne12
      apply hxq ⟨(c1, c2), hne12⟩
      show x ∈ LinearMap.ker _
      rw [mem_ker_pairMatrix]
      intro g
      have h := congrArg (fun f : Kg[X] => f.coeff g) h12
      simp only [r, coeff_coeffEquiv] at h
      exact h
    let l' : σ → Kg := fun b => evalVec a b (fun g => x (c₀ b, g))
    have hE' : ∀ c, ∀ b ∈ E c, (r c).eval (genericPoint ℚ σ b) = l' b := by
      intro c b hb
      have h1 := eval_coeffEquiv x c (genericPoint ℚ σ b)
      simp only [r]
      rw [h1]
      exact hxW b c (c₀ b) hb (hc₀ b c hb)
    have h := genericRS_overlap (F := ℚ) p hκ2 r hr hrinj l' E hE'
    omega
  -- equal ranks at generic nodes
  have hgen : (Matrix.fromRows (matchMatrix a p E c₀) (pairMatrix p c c')).rank =
      (matchMatrix a p E c₀).rank := by
    have h1 := rank_add_finrank_ker (Matrix.fromRows (matchMatrix a p E c₀) (pairMatrix p c c'))
    have h2 := rank_add_finrank_ker (matchMatrix a p E c₀)
    rw [ker_fromRows_matchMatrix a p E c₀ hc₀, inf_eq_left.mpr hle] at h1
    rw [ker_matchMatrix a p E c₀ hc₀] at h2
    omega
  -- equal ranks at the radix nodes
  have hrad : (Matrix.fromRows (matchMatrix ζ p E c₀) (pairMatrix p c c')).rank =
      (matchMatrix ζ p E c₀).rank := by
    rw [rank_fromRows_pairMatrix_radix K ι hι hN' hB' E c₀ c c',
      rank_matchMatrix_radix K ι hι hN' hB' E c₀]
    exact hgen
  have hkerζ : matchSolVec ζ p E ≤ LinearMap.ker (pairMatrix p c c' : Matrix _ _ K).mulVecLin := by
    have h1 := rank_add_finrank_ker (Matrix.fromRows (matchMatrix ζ p E c₀) (pairMatrix p c c'))
    have h2 := rank_add_finrank_ker (matchMatrix ζ p E c₀)
    rw [ker_fromRows_matchMatrix ζ p E c₀ hc₀] at h1
    rw [ker_matchMatrix ζ p E c₀ hc₀] at h2
    have heq : matchSolVec ζ p E ⊓ LinearMap.ker (pairMatrix p c c' : Matrix _ _ K).mulVecLin =
        matchSolVec ζ p E :=
      Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
    rw [← heq]
    exact inf_le_right
  -- the given vectors solve the matching equations at the radix nodes
  have hy : (fun q : κ × Fin p => v q.1 q.2) ∈ matchSolVec ζ p E := by
    intro b c1 c2 h1 h2
    exact (hE c1 b h1).trans (hE c2 b h2).symm
  have := (mem_ker_pairMatrix c c' _).mp (hkerζ hy)
  exact hcc' (hv (funext this))

/-- The rank of the matching equations at radix nodes. With nodes `ζ_b = B^{N^{ι b}}` as in
`radix_overlap`, let `v c` (`c ∈ κ`, `|κ| ≤ G`) be pairwise distinct coefficient vectors in `K^p`,
let `l` be a word, and let `E c` be sets of indices `b` with `v c (ζ_b) = l_b`. Write
`S = ∑ c, |E c|` and `R = |⋃ c, E c|`. Then the solutions of the matching equations form a
space of dimension `R + |κ| p - S`: the equations have rank `S - R`. -/
theorem radix_rank (K : Type*) [Field K] [CharZero K] (ι : σ → ℕ) (hι : Function.Injective ι)
    {p G N B : ℕ} (hN : (G - 1) * (p - 1) < N) (hB : (G * p).factorial < B)
    (hκG : Fintype.card κ ≤ G) (v : κ → Fin p → K) (hv : Function.Injective v) (l : σ → K)
    (E : κ → Finset σ)
    (hE : ∀ c, ∀ b ∈ E c, evalVec (fun b => ((B ^ (N ^ ι b) : ℕ) : K)) b (v c) = l b) :
    finrank K (matchSolVec (fun b => ((B ^ (N ^ ι b) : ℕ) : K)) p E) + ∑ c, (E c).card =
      (Finset.univ.biUnion E).card + Fintype.card κ * p := by
  classical
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · have h0 : finrank K (matchSolVec (fun b => ((B ^ (N ^ ι b) : ℕ) : K)) p E) = 0 := by
      have := Submodule.finrank_le (matchSolVec (fun b => ((B ^ (N ^ ι b) : ℕ) : K)) p E)
      simpa using this
    simp [h0, Finset.univ_eq_empty]
  obtain ⟨c₀, hc₀⟩ := exists_base_choice E
  have hN' : (Fintype.card κ - 1) * (p - 1) < N :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hN
  have hB' : (Fintype.card κ * p).factorial < B :=
    lt_of_le_of_lt (Nat.factorial_le (Nat.mul_le_mul_right _ hκG)) hB
  have hover : ∀ P : Finset κ, 2 ≤ P.card → (∀ c ∈ P, p ≤ (E c).card) →
      ∑ c ∈ P, (E c).card + 1 ≤ (P.biUnion E).card + (P.card - 1) * p := by
    intro P hP2 _
    have h := radix_overlap K ι hι hN hB (κ := P) (by rwa [Fintype.card_coe])
      (by rw [Fintype.card_coe]; exact (Finset.card_le_univ P).trans hκG)
      (fun c => v c) (hv.comp Subtype.val_injective) l (fun c => E c) (fun c b hb => hE c b hb)
    have h1 : ∑ c : P, (E c).card = ∑ c ∈ P, (E c).card :=
      Finset.sum_coe_sort P (fun c => (E c).card)
    have h2 : (Finset.univ.biUnion fun c : P => E c) = P.biUnion E := by
      ext b
      simp
    rw [h1, h2, Fintype.card_coe] at h
    exact h
  have hgen := genericRS_finrank_matchSol (F := ℚ) p E hover
  rw [← finrank_matchSolVec] at hgen
  have h1 := rank_add_finrank_ker (matchMatrix (fun b => ((B ^ (N ^ ι b) : ℕ) : K)) p E c₀)
  have h2 := rank_add_finrank_ker (matchMatrix (genericPoint ℚ σ) p E c₀)
  rw [ker_matchMatrix _ p E c₀ hc₀] at h1 h2
  rw [rank_matchMatrix_radix K ι hι hN' hB' E c₀] at h1
  rw [Fintype.card_prod, Fintype.card_fin] at h1 h2
  omega

/-- Radix nodes are matching nodes. Let `ι` number the indices `b ∈ σ` injectively by natural
numbers, and let `N` and `B` satisfy `(G - 1)(p - 1) < N` and `(G p)! < B`. Over a field of
characteristic zero, the nodes `ζ_b = B^{N^{ι b}}` are matching nodes for degree less than `p` and
at most `G` polynomials. -/
theorem radix_matchingNodes (K : Type u) [Field K] [CharZero K] (ι : σ → ℕ)
    (hι : Function.Injective ι) {p G N B : ℕ} (hN : (G - 1) * (p - 1) < N)
    (hB : (G * p).factorial < B) :
    MatchingNodes (fun b => ((B ^ (N ^ ι b) : ℕ) : K)) p G := by
  intro κ _ _ hκG v hv l E hE
  exact ⟨fun hκ2 => radix_overlap K ι hι hN hB hκ2 hκG v hv l E hE,
    radix_rank K ι hι hN hB hκG v hv l E hE⟩

end Radix

end OpenTanuki.Coding
