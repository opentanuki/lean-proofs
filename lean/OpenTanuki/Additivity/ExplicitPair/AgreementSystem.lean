import OpenTanuki.Additivity.ExplicitPair.RecoveryGeneric
import OpenTanuki.Additivity.ExplicitPair.Specialize

/-!
# The explicit pair: the column agreement property at the integer parameters

Fix sizes `t`, `p`, `u` and `n`, a bound `ρ`, an integer `t × p` matrix `V` and a `t × u` matrix
`M` over a field `K`. Write `Q` for the `u × n` matrix with entries `Q c d = (c + 1)^d`. For right
vectors `r_c ∈ K^p` and left values `l ∈ K^t`, the leakage matrix `E` has entries
`E_bc = M_bc ((V r_c)_b - l_b)`. The pair `(V, M)` has the column agreement property for `n`
columns and rank `ρ` if every choice of `r` and `l` with `rank [E; Qᵀ] - n ≤ ρ` has `n` columns
`c` with equal vectors `r_c`. This module writes the failure of this property as the
solvability of one of finitely many polynomial systems in which the entries `M_bc` are the
parameters, and transfers the property from generic matrices `M` to the integer matrices `M` of
the explicit pair.

A pattern assigns to each ordered pair of columns `(c, c')` either nothing or a coordinate
`g < p`. It separates `n` columns if every set of at least `n` columns contains a pair with a
coordinate. The system of a pattern has the unknowns `r_c(g)`, `l_b`, the entries of a
`(t + n) × k` matrix `X` and a `k × u` matrix `Y`, where `k = ρ + n`, and one unknown `y_{cc'}`
for each ordered pair of columns. Its equations are `[E; Qᵀ] - X Y = 0`, entry by entry, and
`y_{cc'} (r_c(g) - r_{c'}(g)) - 1 = 0` for each pair `(c, c')` with coordinate `g`. A matrix of
rank at most `k` is a product `X Y` with inner size `k`, and `y_{cc'}` exists exactly when
`r_c(g) ≠ r_{c'}(g)`. Hence the column agreement property fails if and only if the system of some
separating pattern has a common zero (`Agreement.not_columnAgreement_iff`).

Every equation has degree at most `2` in the unknowns and degree at most `1` in each entry of
`M`. If every entry of `V` has absolute value at most `V_max`, the total norm of every equation is
at most `p V_max + u^n + k + 3` (`Agreement.system_bound`). For the explicit pair, `n = 12`,
`ρ = 26` and `k = 38`, and the systems have `9045`, `9045` and `9690` unknowns for the three
attachments, at most `100000`. The norm bound is at most `H_g`, the coefficient bound behind the
matrices `M`. The specialization lemma at `J = 2^{4^{100000}}` therefore moves the column
agreement property from the algebraic closure of `ℚ(M)` to the integer matrices `M`
(`Explicit.columnAgreement_graphMatrix`). With it, assertion 2 holds unconditionally
(`Explicit.assertion₂`), and the main theorem needs only the generic form of assertion 1
(`explicitTensor_main_of_genericAssertion₁`).
-/

namespace OpenTanuki.Additivity.ExplicitPair

open Finset Matrix MvPolynomial OpenTanuki.Specialization

/-! ## Factorization through the rank -/

/-- A matrix of rank at most `k` over a field is a product `X Y` with inner size `k`. -/
theorem exists_mul_eq_of_rank_le {K : Type*} [Field K] {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n K) {k : ℕ} (h : A.rank ≤ k) :
    ∃ (X : Matrix m (Fin k) K) (Y : Matrix (Fin k) n K), X * Y = A := by
  classical
  set W := LinearMap.range A.mulVecLin
  have hW : Module.finrank K W ≤ k := h
  set b := Module.finBasis K W
  have hmem : ∀ c : n, A *ᵥ Pi.single c 1 ∈ W := fun c => LinearMap.mem_range_self _ _
  let X : Matrix m (Fin k) K := fun i j =>
    if hj : (j : ℕ) < Module.finrank K W then (b ⟨j, hj⟩ : m → K) i else 0
  let Y : Matrix (Fin k) n K := fun j c =>
    if hj : (j : ℕ) < Module.finrank K W then b.repr ⟨A *ᵥ Pi.single c 1, hmem c⟩ ⟨j, hj⟩ else 0
  refine ⟨X, Y, ?_⟩
  ext i c
  have hcol : (A *ᵥ Pi.single c 1) i = A i c := by simp
  have hsum := congrArg (fun v : W => (v : m → K) i) (b.sum_repr ⟨A *ᵥ Pi.single c 1, hmem c⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at hsum
  rw [← hcol, ← hsum, Matrix.mul_apply]
  rw [← Finset.sum_subset (Finset.subset_univ (univ.map (Fin.castLEEmb hW))), Finset.sum_map]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hj : ((Fin.castLEEmb hW j : Fin k) : ℕ) < Module.finrank K W := by simp
    simp only [X, Y, hj, ↓reduceDIte]
    rw [mul_comm]
    rfl
  · intro j _ hj
    have hj' : ¬ (j : ℕ) < Module.finrank K W := fun hlt =>
      hj (Finset.mem_map.mpr ⟨⟨j, hlt⟩, mem_univ _, Fin.ext rfl⟩)
    simp [X, hj']

namespace Agreement

variable {t p u : ℕ}

/-! ## The systems -/

/-- The unknowns of the system for `t` rows, `p` coordinates, `u` columns, `n` agreeing columns
and inner size `k`: the coordinates `r_c(g)`, the left values `l_b`, the entries of `X`, the
entries of `Y`, and one unknown `y_{cc'}` for each ordered pair of columns. -/
abbrev Unknown (t p u n k : ℕ) : Type :=
  (Fin u × Fin p) ⊕ Fin t ⊕ ((Fin t ⊕ Fin n) × Fin k) ⊕ (Fin k × Fin u) ⊕ (Fin u × Fin u)

/-- The equations of the system: one for each entry of the `(t + n) × u` matrix `[E; Qᵀ] - X Y`,
and one for each ordered pair of columns. -/
abbrev Equation (t u n : ℕ) : Type := ((Fin t ⊕ Fin n) × Fin u) ⊕ (Fin u × Fin u)

/-- The system has `u p + t + (t + n) k + k u + u²` unknowns. -/
theorem card_unknown (t p u n k : ℕ) :
    Fintype.card (Unknown t p u n k) = u * p + t + (t + n) * k + k * u + u * u := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- A pattern assigns to each ordered pair of columns either nothing or a coordinate. -/
abbrev Pattern (p u : ℕ) : Type := Fin u → Fin u → Option (Fin p)

/-- A pattern separates `n` columns if every set of at least `n` columns contains an ordered
pair of columns with a coordinate. -/
def Separating (P : Pattern p u) (n : ℕ) : Prop :=
  ∀ J : Finset (Fin u), n ≤ J.card → ∃ c ∈ J, ∃ c' ∈ J, (P c c').isSome

section Values

variable {n k : ℕ} {R : Type*}

/-- The right vectors `r_c` of an assignment `w` of the unknowns. -/
def valR (w : Unknown t p u n k → R) (c : Fin u) (g : Fin p) : R := w (Sum.inl (c, g))

/-- The left values `l_b` of an assignment `w` of the unknowns. -/
def valL (w : Unknown t p u n k → R) (b : Fin t) : R := w (Sum.inr (Sum.inl b))

/-- The matrix `X` of an assignment `w` of the unknowns. -/
def valX (w : Unknown t p u n k → R) : Matrix (Fin t ⊕ Fin n) (Fin k) R :=
  Matrix.of fun row j => w (Sum.inr (Sum.inr (Sum.inl (row, j))))

/-- The matrix `Y` of an assignment `w` of the unknowns. -/
def valY (w : Unknown t p u n k → R) : Matrix (Fin k) (Fin u) R :=
  Matrix.of fun j c => w (Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, c)))))

/-- The values `y_{cc'}` of an assignment `w` of the unknowns. -/
def valW (w : Unknown t p u n k → R) (c c' : Fin u) : R :=
  w (Sum.inr (Sum.inr (Sum.inr (Sum.inr (c, c')))))

end Values

section Stack

variable {R : Type*} [CommRing R]

/-- The `(t + n) × u` matrix `[E; Qᵀ]` over a commutative ring: the leakage matrix with entries
`M_bc ((V r_c)_b - l_b)` above the transpose of `Q`. -/
def stack (n : ℕ) (V : Matrix (Fin t) (Fin p) R) (M : Matrix (Fin t) (Fin u) R)
    (r : Fin u → Fin p → R) (l : Fin t → R) : Matrix (Fin t ⊕ Fin n) (Fin u) R :=
  Matrix.fromRows (Matrix.of fun b c => M b c * ((V *ᵥ r c) b - l b))
    (localQ u n : Matrix (Fin u) (Fin n) R)ᵀ

/-- Over a field, the matrix `[E; Qᵀ]` is the leakage matrix stacked over `Qᵀ`. -/
theorem stack_eq {K : Type*} [Field K] (n : ℕ) (V : Matrix (Fin t) (Fin p) K)
    (M : Matrix (Fin t) (Fin u) K) (r : Fin u → Fin p → K) (l : Fin t → K) :
    stack n V M r l =
      Matrix.fromRows (leakageMatrix V M r l) (localQ u n : Matrix (Fin u) (Fin n) K)ᵀ :=
  rfl

end Stack

variable (t p u) in
/-- The ring of the systems: polynomials in the unknowns whose coefficients are polynomials with
integer coefficients in the entries `M_bc`. -/
abbrev PolyRing (n k : ℕ) : Type := MvPolynomial (Unknown t p u n k) (MvPolynomial (Fin t × Fin u) ℤ)

variable (t p u) in
/-- The unknowns as elements of the ring of the systems. -/
noncomputable abbrev polyX (n k : ℕ) : Unknown t p u n k → PolyRing t p u n k := fun j => X j

/-- The system of the pattern `P`. Its equation at an entry `(row, c)` is the entry of
`[E; Qᵀ] - X Y`, with the parameters `M_bc` as constants, the integer entries of `V`, and the
unknowns `r`, `l`, `X`, `Y`. Its equation at a pair `(c, c')` with coordinate `g` is
`y_{cc'} (r_c(g) - r_{c'}(g)) - 1`, and it is `0` at a pair without coordinate. -/
noncomputable def system (n k : ℕ) (V : Matrix (Fin t) (Fin p) ℤ) (P : Pattern p u) :
    Equation t u n → PolyRing t p u n k :=
  Sum.elim
    (fun q => stack n (V.map fun a => C (C a)) (Matrix.of fun b c => C (X (b, c)))
        (valR (polyX t p u n k)) (valL (polyX t p u n k)) q.1 q.2 -
      (valX (polyX t p u n k) * valY (polyX t p u n k)) q.1 q.2)
    fun q => (P q.1 q.2).elim 0 fun g =>
      valW (polyX t p u n k) q.1 q.2 *
        (valR (polyX t p u n k) q.1 g - valR (polyX t p u n k) q.2 g) - 1

/-! ## Evaluation -/

section Evaluation

variable {K : Type*} [CommRing K] (φ : MvPolynomial (Fin t × Fin u) ℤ →+* K)


/-- The value of an entry equation at an assignment `w`: the entry of `[E; Qᵀ] - X Y` with the
cast matrix `V`, the matrix with entries `φ(M_bc)`, and the values of `w`. -/
theorem eval₂_system_inl (n k : ℕ) (V : Matrix (Fin t) (Fin p) ℤ) (P : Pattern p u)
    (w : Unknown t p u n k → K) (row : Fin t ⊕ Fin n) (c : Fin u) :
    eval₂ φ w (system n k V P (Sum.inl (row, c))) =
      stack n (V.map (Int.castRingHom K)) (Matrix.of fun b c => φ (X (b, c))) (valR w) (valL w)
        row c - (valX w * valY w) row c := by
  have hcast : ∀ a : ℤ, eval₂ φ w (a : PolyRing t p u n k) = (a : K) := fun a => by
    rw [← coe_eval₂Hom, map_intCast]
  rw [← coe_eval₂Hom]
  rcases row with b | d
  · simp [system, stack, Matrix.mulVec, dotProduct, Matrix.mul_apply, valR, valL, valX, valY,
      hcast]
  · simp [system, stack, localQ, Matrix.mul_apply, valX, valY]

/-- The value of a pair equation at an assignment `w`. -/
theorem eval₂_system_inr (n k : ℕ) (V : Matrix (Fin t) (Fin p) ℤ) (P : Pattern p u)
    (w : Unknown t p u n k → K) (c c' : Fin u) :
    eval₂ φ w (system n k V P (Sum.inr (c, c'))) =
      (P c c').elim 0 fun g => valW w c c' * (valR w c g - valR w c' g) - 1 := by
  rw [← coe_eval₂Hom]
  cases h : P c c' with
  | none => simp [system, h]
  | some g => simp [system, valR, valW, h]

end Evaluation

/-! ## The column agreement property and the systems -/

/-- The failure of the column agreement property as solvability of the systems. Let `φ` map the
polynomials in the entries `M_bc` to a field `K`, and let `M` be the matrix over `K` with entries
`φ(M_bc)`. Then the cast matrix `V` and `M` fail the column agreement property for `n` columns and
rank `ρ` if and only if, for some pattern separating `n` columns, the system with inner size
`ρ + n` and coefficients mapped by `φ` has a common zero over `K`. -/
theorem not_columnAgreement_iff {K : Type*} [Field K] (φ : MvPolynomial (Fin t × Fin u) ℤ →+* K)
    (V : Matrix (Fin t) (Fin p) ℤ) {M : Matrix (Fin t) (Fin u) K}
    (hM : ∀ b c, M b c = φ (X (b, c))) (n ρ : ℕ) :
    ¬ ColumnAgreement (V.map (Int.castRingHom K)) M n ρ ↔
      ∃ P : Pattern p u, Separating P n ∧
        ∃ w : Unknown t p u n (ρ + n) → K, ∀ e, eval₂ φ w (system n (ρ + n) V P e) = 0 := by
  classical
  have hM' : (Matrix.of fun b c => φ (X (b, c))) = M := by
    ext b c
    exact (hM b c).symm
  constructor
  · intro h
    unfold ColumnAgreement at h
    push Not at h
    obtain ⟨r, l, hrank, hJ⟩ := h
    obtain ⟨X', Y', hXY⟩ := exists_mul_eq_of_rank_le
      (Matrix.fromRows (leakageMatrix (V.map (Int.castRingHom K)) M r l)
        (localQ u n : Matrix (Fin u) (Fin n) K)ᵀ) (k := ρ + n) (by omega)
    let P : Pattern p u := fun c c' =>
      if hne : r c ≠ r c' then some (Function.ne_iff.mp hne).choose else none
    refine ⟨P, fun J hJn => ?_, ?_⟩
    · obtain ⟨c, hc, c', hc', hne⟩ := hJ J hJn
      exact ⟨c, hc, c', hc', by simp [P, hne]⟩
    · let w : Unknown t p u n (ρ + n) → K :=
        Sum.elim (fun q => r q.1 q.2) (Sum.elim l (Sum.elim (fun q => X' q.1 q.2)
          (Sum.elim (fun q => Y' q.1 q.2) fun q =>
            (P q.1 q.2).elim 0 fun g => (r q.1 g - r q.2 g)⁻¹)))
      refine ⟨w, ?_⟩
      rintro (⟨row, c⟩ | ⟨c, c'⟩)
      · rw [eval₂_system_inl, hM']
        have e : stack n (V.map (Int.castRingHom K)) M (valR w) (valL w) = valX w * valY w :=
          hXY.symm
        rw [e, sub_self]
      · rw [eval₂_system_inr]
        by_cases hne : r c ≠ r c'
        · have hg := (Function.ne_iff.mp hne).choose_spec
          have hP : P c c' = some (Function.ne_iff.mp hne).choose := by simp [P, hne]
          rw [hP]
          simp only [Option.elim, valW, valR, w, Sum.elim_inr, Sum.elim_inl, hP]
          rw [inv_mul_cancel₀ (sub_ne_zero.mpr hg), sub_self]
        · have hP : P c c' = none := by simp [P, hne]
          rw [hP]
          rfl
  · rintro ⟨P, hP, w, hw⟩ hCA
    have hstack : Matrix.fromRows (leakageMatrix (V.map (Int.castRingHom K)) M (valR w) (valL w))
        (localQ u n : Matrix (Fin u) (Fin n) K)ᵀ = valX w * valY w := by
      ext row c
      have e := hw (Sum.inl (row, c))
      rw [eval₂_system_inl, hM'] at e
      exact sub_eq_zero.mp e
    have hrank : (Matrix.fromRows (leakageMatrix (V.map (Int.castRingHom K)) M (valR w) (valL w))
        (localQ u n : Matrix (Fin u) (Fin n) K)ᵀ).rank - n ≤ ρ := by
      rw [hstack]
      have h := (rank_mul_le_left (valX w) (valY w)).trans (rank_le_card_width (valX w))
      rw [Fintype.card_fin] at h
      omega
    obtain ⟨J, hJn, hJ⟩ := hCA (valR w) (valL w) hrank
    obtain ⟨c, hc, c', hc', hsome⟩ := hP J hJn
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp hsome
    have e := hw (Sum.inr (c, c'))
    rw [eval₂_system_inr, hg] at e
    have hcc : valR w c g = valR w c' g := congrFun (hJ c hc c' hc') g
    simp only [Option.elim, hcc, sub_self, mul_zero, zero_sub, neg_eq_zero] at e
    exact one_ne_zero e

/-! ## Degrees and heights -/

/-- The bounds of the systems. Suppose every entry of `V` has absolute value at most `V_max`.
Then every equation has degree at most `2` in the unknowns, every coefficient has degree at most
`1` in each entry `M_bc`, and the total norm is at most `p V_max + u^n + k + 3`. -/
theorem system_bound (n k : ℕ) (V : Matrix (Fin t) (Fin p) ℤ) (P : Pattern p u) {Vmax : ℕ}
    (hV : ∀ b g, (V b g).natAbs ≤ Vmax) (e : Equation t u n) :
    SystemBound 2 1 (p * Vmax + u ^ n + k + 3) (system n k V P e) := by
  have hX : ∀ j, SystemBound 1 0 1 (polyX t p u n k j) := fun j => systemBound_X j
  have hprod : ∀ row c, SystemBound 2 0 k
      ((valX (polyX t p u n k) * valY (polyX t p u n k)) row c) := fun row c => by
    have h := systemBound_mul_apply (A := valX (polyX t p u n k)) (B := valY (polyX t p u n k))
      (i := row) (j := c) (fun l => hX (Sum.inr (Sum.inr (Sum.inl (row, l)))))
      (fun l => hX (Sum.inr (Sum.inr (Sum.inr (Sum.inl (l, c))))))
    simpa using h
  rcases e with ⟨b | d, c⟩ | ⟨c, c'⟩
  · have hmv : SystemBound 1 0 (p * Vmax)
        (((V.map fun a => C (C a)) *ᵥ valR (polyX t p u n k) c) b) := by
      have h := systemBound_mulVec (L := V.map fun a => (C (C a) : PolyRing t p u n k))
        (y := valR (polyX t p u n k) c) (α := b)
        (fun g => (systemBound_C_C (V b g)).mono le_rfl le_rfl (hV b g))
        (fun g => hX (Sum.inl (c, g)))
      simpa using h
    have h1 := (systemBound_C_X (τ := Unknown t p u n k) (b, c)).mul
      (hmv.sub (hX (Sum.inr (Sum.inl b))))
    have h2 := (h1.mono (d' := 2) (δ' := 1) (by omega) (by omega) le_rfl).sub
      ((hprod (Sum.inl b) c).mono le_rfl (Nat.zero_le 1) le_rfl)
    refine (h2.mono le_rfl le_rfl ?_)
    generalize p * Vmax = pV
    simp only [one_mul]
    omega
  · have hq : SystemBound 0 0 (u ^ n)
        ((localQ u n : Matrix (Fin u) (Fin n) (PolyRing t p u n k)) c d) := by
      have e : (localQ u n : Matrix (Fin u) (Fin n) (PolyRing t p u n k)) c d =
          ((((c : ℕ) + 1) ^ (d : ℕ) : ℕ) : PolyRing t p u n k) := by
        simp [localQ]
      rw [e]
      refine (systemBound_natCast _).mono le_rfl le_rfl ?_
      exact (Nat.pow_le_pow_left (show (c : ℕ) + 1 ≤ u by omega) (d : ℕ)).trans
        (Nat.pow_le_pow_right (show 0 < u by have := c.2; omega) (show (d : ℕ) ≤ n by omega))
    have h2 := (hq.mono (d' := 2) (δ' := 1) (by omega) (by omega) le_rfl).sub
      ((hprod (Sum.inr d) c).mono le_rfl (Nat.zero_le 1) le_rfl)
    simp only [system, Sum.elim_inl, stack, Matrix.fromRows_apply_inr, Matrix.transpose_apply]
    refine h2.mono le_rfl le_rfl ?_
    omega
  · simp only [system, Sum.elim_inr]
    rcases P c c' with _ | g
    · exact systemBound_zero _ _ _
    · have h1 := (hX (Sum.inr (Sum.inr (Sum.inr (Sum.inr (c, c')))))).mul
        ((hX (Sum.inl (c, g))).sub (hX (Sum.inl (c', g))))
      have hone : SystemBound 0 0 1 (1 : PolyRing t p u n k) := by
        simpa using systemBound_natCast (σ := Fin t × Fin u) (τ := Unknown t p u n k) 1
      have h2 := h1.sub (hone.mono (d' := 1 + 1) (δ' := 0 + 0) (by omega) le_rfl le_rfl)
      refine h2.mono (by omega) (by omega) ?_
      omega

end Agreement

/-! ## The explicit pair -/

namespace Explicit

/-- The entries `(b, c)` of the matrix `M` of attachment `i`. -/
abbrev GraphIndex (i : Fin 3) : Type := Fin (explicitShape.t i) × Fin (width i)

/-- The numbering `b u + c` of the entries of the matrix `M` of attachment `i`. -/
def graphIndex (i : Fin 3) (q : GraphIndex i) : ℕ := q.1 * width i + q.2

/-- The numbering of the entries of `M` is the standard numbering of pairs. -/
theorem graphIndex_eq (i : Fin 3) (q : GraphIndex i) :
    graphIndex i q = (finProdFinEquiv q : ℕ) := by
  rw [finProdFinEquiv_apply_val, graphIndex]
  ring

/-- Distinct entries of `M` get distinct numbers. -/
theorem graphIndex_injective (i : Fin 3) : Function.Injective (graphIndex i) := fun q q' e => by
  rw [graphIndex_eq, graphIndex_eq] at e
  exact finProdFinEquiv.injective (Fin.ext e)

/-- The radix exponent of the matrices `M` is `E_g = J + 1` with `J = 2^{4^{100000}}`. -/
theorem graphE_eq : graphE = radixExp 1 (exponentBound 100000) := radixE_eq_radixExp 1 100000

/-- The radix base of the matrix `M` of attachment `i` is `B_g = 2 (J H_g)^J + 1` with
`J = 2^{4^{100000}}`. -/
theorem graphB_eq (i : Fin 3) : graphB i = radixBase (exponentBound 100000) (graphHeight i) :=
  radixB_eq_radixBase 100000 (graphHeight i)

/-- The radix point of the matrix `M` of attachment `i`, with degree bound `1`, height bound
`H_g` and `100000` unknowns. -/
def graphPoint (i : Fin 3) : GraphIndex i → ℤ :=
  radixPoint (radixExp 1 (exponentBound 100000)) (radixBase (exponentBound 100000) (graphHeight i))
    (graphIndex i)

/-- The integer matrix `M` of attachment `i`, over a commutative ring `K`. -/
def graphMatrix (i : Fin 3) (K : Type*) [CommRing K] :
    Matrix (Fin (explicitShape.t i)) (Fin (width i)) K :=
  Matrix.of fun b c => (graphEntry i b c : K)

/-- The entries of the integer matrix `M` of attachment `i` form its radix point. -/
theorem graphMatrix_eq_radixPoint (i : Fin 3) (b : Fin (explicitShape.t i)) (c : Fin (width i)) :
    graphMatrix i ℂ b c = ((algebraMap ℤ ℂ).comp (eval (graphPoint i))) (X (b, c)) := by
  have e : ((graphEntry i b c : ℕ) : ℤ) = graphPoint i (b, c) := by
    rw [graphEntry, Nat.cast_pow, graphB_eq, graphE_eq]
    rfl
  simp only [graphMatrix, Matrix.of_apply, RingHom.coe_comp, Function.comp_apply, eval_X,
    algebraMap_int_eq, eq_intCast]
  rw [← e, Int.cast_natCast]

/-- The generic matrix `M` of attachment `i` over the algebraic closure of `ℚ(M)`: its entries
are the variables. -/
noncomputable def genericGraphMatrix (i : Fin 3) :
    Matrix (Fin (explicitShape.t i)) (Fin (width i)) (RatFuncClosure ℚ (GraphIndex i)) :=
  Matrix.of fun b c => closureVar ℚ (GraphIndex i) (b, c)

/-- The entries of the generic matrix `M` are the images of the parameters. -/
theorem genericGraphMatrix_eq (i : Fin 3) (b : Fin (explicitShape.t i)) (c : Fin (width i)) :
    genericGraphMatrix i b c = genericEmbedding (GraphIndex i) (X (b, c)) := by
  rw [genericEmbedding_X]
  rfl

/-- The entries of the generic matrix `M` are algebraically independent over `ℚ`. -/
theorem algebraicIndependent_genericGraphMatrix (i : Fin 3) :
    AlgebraicIndependent ℚ fun q : Fin (explicitShape.t i) × Fin (width i) =>
      genericGraphMatrix i q.1 q.2 := by
  convert algebraicIndependent_closureVar ℚ (GraphIndex i) using 1 <;>
    first | rfl | exact Subsingleton.elim _ _

/-- Every signature entry `ζ_b^g` of attachment `i` is at most `V_max = ζ_{t-1}^{p-1}`. -/
theorem natAbs_V_le_sigMax (i : Fin 3) (b : Fin (explicitShape.t i))
    (g : Fin (explicitShape.n i)) : (explicitParams.V i b g).natAbs ≤ sigMax i := by
  have hB : 0 < sigB i := by
    unfold sigB
    omega
  have hE : 0 < sigE i := by
    unfold sigE
    omega
  have hnode : sigNode i b ≤ sigNode i (explicitShape.t i - 1) :=
    Nat.pow_le_pow_right hB (Nat.pow_le_pow_right hE (by omega))
  have hpos : 0 < sigNode i (explicitShape.t i - 1) := Nat.pow_pos hB
  change (((sigNode i b : ℕ) : ℤ) ^ (g : ℕ)).natAbs ≤ _
  rw [Int.natAbs_pow, Int.natAbs_natCast]
  exact (Nat.pow_le_pow_left hnode _).trans (Nat.pow_le_pow_right hpos (by omega))

/-- The inequality behind the norm bound, for arbitrary values `m ≤ 13` of the base width,
`A` of `V_max`, `w` of the local right width and `C` of `A_max`. -/
theorem attachmentHeight_aux (m A w C : ℕ) (hm : m ≤ 13) :
    m * A + w ^ 12 + (26 + 12) + 3 ≤ 100 * 53 * 13 * (1 + w) ^ 13 * (1 + C) ^ 3 * (1 + A) := by
  have hX : 1 ≤ (1 + w) ^ 13 := Nat.one_le_pow _ _ (by omega)
  have hZ : 1 ≤ (1 + C) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hW : w ^ 12 ≤ (1 + w) ^ 13 :=
    (Nat.pow_le_pow_left (by omega) 12).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
  generalize (1 + w) ^ 13 = X at hX hW ⊢
  generalize (1 + C) ^ 3 = Z at hZ ⊢
  generalize w ^ 12 = W at hW ⊢
  have hXZ : 0 < X * Z := Nat.mul_pos (by omega) (by omega)
  have hP : 1 + A ≤ X * Z * (1 + A) := Nat.le_mul_of_pos_left _ hXZ
  have hP2 : X ≤ X * Z * (1 + A) :=
    calc X = X * 1 * 1 := by ring
      _ ≤ X * Z * (1 + A) := Nat.mul_le_mul (Nat.mul_le_mul le_rfl hZ) (by omega)
  have hmA : m * A ≤ 13 * A := Nat.mul_le_mul_right A hm
  have e : 100 * 53 * 13 * X * Z * (1 + A) = 68900 * (X * Z * (1 + A)) := by ring
  rw [e]
  generalize X * Z * (1 + A) = Q at hP hP2 ⊢
  generalize m * A = mA at hmA ⊢
  omega

/-- The norm bound of the systems of attachment `i` is at most `H_g`. -/
theorem attachmentHeight_le (i : Fin 3) :
    explicitShape.n i * sigMax i + width i ^ 12 + (26 + 12) + 3 ≤ graphHeight i :=
  attachmentHeight_aux _ _ _ _ (by fin_cases i <;> decide)

/-- The coefficient bound `H_g` of each attachment is at least `1`. -/
theorem one_le_graphHeight (i : Fin 3) : 1 ≤ graphHeight i :=
  Nat.one_le_iff_ne_zero.mpr (by unfold graphHeight; positivity)

/-- The systems of attachment `i` have at most `100000` unknowns. -/
theorem card_unknown_le (i : Fin 3) :
    Fintype.card (Agreement.Unknown (explicitShape.t i) (explicitShape.n i) (width i) 12
      (26 + 12)) ≤ 100000 := by
  rw [Agreement.card_unknown]
  fin_cases i <;> decide

/-- The column agreement property at the integer parameters. Over `ℂ`, the signature matrix and
the integer matrix `M` of each attachment `i` have the column agreement property for `12`
columns and rank `26`. -/
theorem columnAgreement_graphMatrix (i : Fin 3) :
    ColumnAgreement ((explicitParamsIn ℂ).V i) (graphMatrix i ℂ) 12 26 := by
  by_contra hint
  obtain ⟨P, hP, w, hw⟩ := (Agreement.not_columnAgreement_iff
    ((algebraMap ℤ ℂ).comp (eval (graphPoint i))) (explicitParams.V i)
    (graphMatrix_eq_radixPoint i) 12 26).mp hint
  have hgen : ColumnAgreement ((explicitParamsIn (RatFuncClosure ℚ (GraphIndex i))).V i)
      (genericGraphMatrix i) 12 26 :=
    columnAgreement_of_algebraicIndependent (k := ℚ) i _ (algebraicIndependent_genericGraphMatrix i)
  have hno : ¬ ∃ w : Agreement.Unknown (explicitShape.t i) (explicitShape.n i) (width i) 12
      (26 + 12) → RatFuncClosure ℚ (GraphIndex i), ∀ e,
        eval w (map (genericEmbedding (GraphIndex i))
          (Agreement.system 12 (26 + 12) (explicitParams.V i) P e)) = 0 := by
    rintro ⟨w', hw'⟩
    refine (Agreement.not_columnAgreement_iff (genericEmbedding (GraphIndex i))
      (explicitParams.V i) (genericGraphMatrix_eq i) 12 26).mpr ⟨P, hP, w', fun e => ?_⟩ hgen
    rw [← eval_map]
    exact hw' e
  refine not_exists_common_zero_exponentBound_generic effectiveCertificateBound
    (Agreement.system 12 (26 + 12) (explicitParams.V i) P) (d := 2) (v := 100000) (δ := 1)
    (H := graphHeight i)
    (fun e => (Agreement.system_bound 12 (26 + 12) _ P (natAbs_V_le_sigMax i) e).totalDegree_le)
    (by norm_num)
    (fun e α j =>
      (Agreement.system_bound 12 (26 + 12) _ P (natAbs_V_le_sigMax i) e).degreeOf_coeff_le α j)
    (fun e α =>
      ((Agreement.system_bound 12 (26 + 12) _ P (natAbs_V_le_sigMax i) e).l1Norm_coeff_le
        α).trans (attachmentHeight_le i))
    (one_le_graphHeight i) (card_unknown_le i) (by norm_num) hno (graphIndex i)
    (graphIndex_injective i) ℂ ⟨w, fun e => ?_⟩
  rw [aeval_def, eval₂_map]
  exact hw e

/-- The column agreement property of attachment 0 at the integer parameters. -/
theorem columnAgreement₀ :
    ColumnAgreement ((explicitParamsIn ℂ).V 0) (explicitParamsIn ℂ).M₀ 12 26 := by
  have e : (explicitParamsIn ℂ).M₀ = graphMatrix 0 ℂ := by
    ext b c
    exact (explicitParamsIn_M ℂ).1 b c
  rw [e]
  exact columnAgreement_graphMatrix 0

/-- The column agreement property of attachment 1 at the integer parameters. -/
theorem columnAgreement₁ :
    ColumnAgreement ((explicitParamsIn ℂ).V 1) (explicitParamsIn ℂ).M₁ 12 26 := by
  have e : (explicitParamsIn ℂ).M₁ = graphMatrix 1 ℂ := by
    ext b c
    exact (explicitParamsIn_M ℂ).2.1 b c
  rw [e]
  exact columnAgreement_graphMatrix 1

/-- The column agreement property of attachment 2 at the integer parameters. -/
theorem columnAgreement₂ :
    ColumnAgreement ((explicitParamsIn ℂ).V 2) (explicitParamsIn ℂ).M₂ 12 26 := by
  have e : (explicitParamsIn ℂ).M₂ = graphMatrix 2 ℂ := by
    ext b c
    exact (explicitParamsIn_M ℂ).2.2 b c
  rw [e]
  exact columnAgreement_graphMatrix 2

/-- Assertion 2 at the integer parameters: a residual tensor of either side with complex rank at
most `26` maps by linear maps on its three modes to a modified core of the same side. -/
theorem assertion₂ : Assertion₂ :=
  assertion₂_of_columnAgreement columnAgreement₀ columnAgreement₁ columnAgreement₂

end Explicit

/-- The main theorem, conditional only on the generic form of assertion 1. Suppose that every
modified core with generic core entries has rank at least `27` over the algebraic closure of
`ℚ(z)`. Then over each of `ℚ`, `ℝ` and `ℂ`, each integer tensor `T_s` has rank in
`[2056, 2069]`, their direct sum has rank in `[4085, 4111]`, and
`R(T_0 ⊕ T_1) ≤ 4111 < 4112 ≤ R(T_0) + R(T_1)`. -/
theorem explicitTensor_main_of_genericAssertion₁ (h : Explicit.GenericAssertion₁) :
    (∀ s, 2056 ≤ tensorRank (fun i j o => (explicitTensor s i j o : ℚ)) ∧
        tensorRank (fun i j o => (explicitTensor s i j o : ℚ)) ≤ 2069) ∧
      (∀ s, 2056 ≤ tensorRank (fun i j o => (explicitTensor s i j o : ℝ)) ∧
        tensorRank (fun i j o => (explicitTensor s i j o : ℝ)) ≤ 2069) ∧
      (∀ s, 2056 ≤ tensorRank (fun i j o => (explicitTensor s i j o : ℂ)) ∧
        tensorRank (fun i j o => (explicitTensor s i j o : ℂ)) ≤ 2069) ∧
      (4085 ≤
          tensorRank (fun i j o => ((explicitTensor 0).directSum (explicitTensor 1) i j o : ℚ)) ∧
        tensorRank (fun i j o => ((explicitTensor 0).directSum (explicitTensor 1) i j o : ℚ)) ≤
          4111) ∧
      (4085 ≤
          tensorRank (fun i j o => ((explicitTensor 0).directSum (explicitTensor 1) i j o : ℝ)) ∧
        tensorRank (fun i j o => ((explicitTensor 0).directSum (explicitTensor 1) i j o : ℝ)) ≤
          4111) ∧
      (4085 ≤
          tensorRank (fun i j o => ((explicitTensor 0).directSum (explicitTensor 1) i j o : ℂ)) ∧
        tensorRank (fun i j o => ((explicitTensor 0).directSum (explicitTensor 1) i j o : ℂ)) ≤
          4111) ∧
      (tensorRank (fun i j o => ((explicitTensor 0).directSum (explicitTensor 1) i j o : ℚ)) <
        tensorRank (fun i j o => (explicitTensor 0 i j o : ℚ)) +
          tensorRank (fun i j o => (explicitTensor 1 i j o : ℚ))) ∧
      (tensorRank (fun i j o => ((explicitTensor 0).directSum (explicitTensor 1) i j o : ℝ)) <
        tensorRank (fun i j o => (explicitTensor 0 i j o : ℝ)) +
          tensorRank (fun i j o => (explicitTensor 1 i j o : ℝ))) ∧
      (tensorRank (fun i j o => ((explicitTensor 0).directSum (explicitTensor 1) i j o : ℂ)) <
        tensorRank (fun i j o => (explicitTensor 0 i j o : ℂ)) +
          tensorRank (fun i j o => (explicitTensor 1 i j o : ℂ))) :=
  explicitTensor_main_of_assertions (Explicit.assertion₁_of_generic h) Explicit.assertion₂

end OpenTanuki.Additivity.ExplicitPair
