import OpenTanuki.Algebra.RadixSubstitution
import OpenTanuki.Additivity.ExplicitPair.RingMap
import OpenTanuki.Additivity.ExplicitPair.SummandBound
import OpenTanuki.Tensor.FieldChange

/-!
# The explicit pair: nondegeneracy at the integer parameters

The core factors of the explicit pair are `(x s i h)_d = B_c^{E_c^{a(i, s, d, h)}}`, with
`a(i, s, d, h) = 53 (2 ∑_{l < i} n_l + s n_i + d) + h`. Distinct quadruples `(i, s, d, h)` give
distinct indices `a`. Hence every determinant whose Leibniz terms are products of distinct core
factors is a signed sum of distinct powers of `B_c`. By the radix lemma it is nonzero, because
the number of permutations is far below `B_c`. This module applies this to two kinds of
determinants over the integers and transfers the results to every field of characteristic zero.

- For each mode `i` and side `s`, the first `n_i` factors `x s i h` are linearly independent, so
  the factors of one mode span the base of that mode. In mode 2 this is the input of the bound
  `2069` for each summand, which therefore holds unconditionally for the integer tensors.
- For two distinct modes `j` and `k` and a side `s`, the `53` pure matrices `x s j h ⊗ x s k h` are
  linearly independent.

The module also records the facts about the signatures and the matrices `M` that the
independence of the attachment matrices needs: the signature nodes `ζ_b = B_sig^{E_sig^b}` are
distinct, and every entry of `M` is a positive integer. Finally it states the upper bounds
`R(T_s) ≤ 2069` and `R(T₁ ⊕ T₂) ≤ 4111` over every field of characteristic zero, in particular
over `ℚ`, `ℝ` and `ℂ`.
-/

namespace OpenTanuki.Additivity.ExplicitPair

open Finset Matrix

namespace Explicit

/-! ## The indices of the core entries -/

/-- The offsets `∑_{l < i} n_l` of the three modes are `0`, `12` and `24`. -/
theorem modeOffset_vals : modeOffset 0 = 0 ∧ modeOffset 1 = 12 ∧ modeOffset 2 = 24 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- The index `a(i, s, d, h)` of a core entry determines the mode `i`, the side `s`, the
coordinate `d < n_i` and the term `h < 53`. -/
theorem coreIndex_inj {i i' : Fin 3} {s s' : Fin 2} {d d' h h' : ℕ} (hd : d < explicitShape.n i)
    (hd' : d' < explicitShape.n i') (hh : h < 53) (hh' : h' < 53)
    (e : coreIndex i s d h = coreIndex i' s' d' h') : i = i' ∧ s = s' ∧ d = d' ∧ h = h' := by
  unfold coreIndex at e
  have hq : h = h' := by omega
  have hX : 2 * modeOffset i + (s : ℕ) * explicitShape.n i + d =
      2 * modeOffset i' + (s' : ℕ) * explicitShape.n i' + d' := by omega
  obtain ⟨h0, h1, h2⟩ := modeOffset_vals
  fin_cases i <;> fin_cases i' <;> fin_cases s <;> fin_cases s' <;>
    simp [h0, h1, h2, explicitShape] at hX hd hd' ⊢ <;> omega

/-! ## Size of the radix constants -/

/-- For `v ≥ 2`, the exponent bound `J = 2^{4^v}` is at least `256`. -/
theorem le_radixJ {v : ℕ} (hv : 2 ≤ v) : 256 ≤ radixJ v := by
  unfold radixJ
  have h8 : 8 ≤ 4 ^ v :=
    calc 8 ≤ 4 ^ 2 := by norm_num
      _ ≤ 4 ^ v := Nat.pow_le_pow_right (by norm_num) hv
  calc 256 = 2 ^ 8 := by norm_num
    _ ≤ 2 ^ (4 ^ v) := Nat.pow_le_pow_right (by norm_num) h8

/-- The exponent bound `J = 2^{4^v}` is positive. -/
theorem radixJ_pos (v : ℕ) : 0 < radixJ v := by
  unfold radixJ
  positivity

/-- If `n ≤ J` and `H ≥ 1`, then `n!` is less than the radix base `B = 2 (J H)^J + 1`. -/
theorem factorial_lt_radixB {v H n : ℕ} (hH : 1 ≤ H) (hn : n ≤ radixJ v) :
    n.factorial < radixB v H := by
  unfold radixB
  have hJH : n ≤ radixJ v * H := hn.trans (Nat.le_mul_of_pos_right _ hH)
  have hpos : 0 < radixJ v * H := Nat.mul_pos (radixJ_pos v) hH
  calc n.factorial ≤ n ^ n := Nat.factorial_le_pow n
    _ ≤ (radixJ v * H) ^ n := Nat.pow_le_pow_left hJH n
    _ ≤ (radixJ v * H) ^ radixJ v := Nat.pow_le_pow_right hpos hn
    _ < 2 * (radixJ v * H) ^ radixJ v + 1 := by omega

/-- For `δ ≥ 1`, the radix exponent `E = δ J + 1` is at least `2`. -/
theorem two_le_radixE {δ v : ℕ} (hδ : 1 ≤ δ) : 2 ≤ radixE δ v := by
  unfold radixE
  have := radixJ_pos v
  nlinarith

/-- The coefficient bound `H_c` of the cores is at least `1`. -/
theorem one_le_coreHeight : 1 ≤ coreHeight := by
  show 0 < 100 * 53 * (1 + 46) ^ 13
  positivity

/-- The radix exponent `E_c` of the cores is at least `2`. -/
theorem two_le_coreE : 2 ≤ coreE := two_le_radixE (by norm_num)

/-- For `n ≤ 256`, `n!` is less than the radix base `B_c` of the cores. -/
theorem factorial_lt_coreB {n : ℕ} (hn : n ≤ 256) : n.factorial < coreB :=
  factorial_lt_radixB one_le_coreHeight (hn.trans (le_radixJ (by norm_num)))

/-- Every base width `n_i` is at most the number `53` of terms. -/
theorem n_le_q (i : Fin 3) : explicitShape.n i ≤ explicitShape.q := by
  fin_cases i <;> decide

/-! ## The first factors of each mode -/

/-- The square matrix whose row `h` is the factor `x s i h` of term `h < n_i`, in mode `i` on
side `s`. -/
def headFactors (i : Fin 3) (s : Fin 2) :
    Matrix (Fin (explicitShape.n i)) (Fin (explicitShape.n i)) ℤ :=
  Matrix.of fun h d => explicitParams.x s i (Fin.castLE (n_le_q i) h) d

/-- The matrix of the first `n_i` factors of mode `i` on side `s` has nonzero determinant. -/
theorem headFactors_det_ne_zero (i : Fin 3) (s : Fin 2) : (headFactors i s).det ≠ 0 := by
  have h := Radix.det_radix_ne_zero_single (E := coreE) (B := coreB) two_le_coreE
    (fun (h d : Fin (explicitShape.n i)) => coreIndex i s d (Fin.castLE (n_le_q i) h))
    (fun h h' d d' e => by
      obtain ⟨-, -, hd, hh⟩ := coreIndex_inj d.2 d'.2 (Fin.castLE (n_le_q i) h).2
        (Fin.castLE (n_le_q i) h').2 e
      exact ⟨Fin.ext (by simpa using hh), Fin.ext hd⟩)
    (factorial_lt_coreB (by
      rw [Fintype.card_fin]
      exact (n_le_q i).trans (by decide)))
  exact h

/-- The determinant of the matrix of the first `n_i` factors stays nonzero over every field of
characteristic zero. -/
theorem headFactors_map_det_ne_zero (K : Type*) [Field K] [CharZero K] (i : Fin 3) (s : Fin 2) :
    ((headFactors i s).map (Int.castRingHom K)).det ≠ 0 := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, eq_intCast, Int.cast_ne_zero]
  exact headFactors_det_ne_zero i s

/-- Over a field of characteristic zero, the first `n_i` factors `x s i h` of mode `i` on side `s`
are linearly independent. -/
theorem head_linearIndependent (K : Type*) [Field K] [CharZero K] (i : Fin 3) (s : Fin 2) :
    LinearIndependent K fun h : Fin (explicitShape.n i) =>
      (explicitParamsIn K).x s i (Fin.castLE (n_le_q i) h) :=
  Matrix.linearIndependent_rows_of_det_ne_zero (headFactors_map_det_ne_zero K i s)

/-- Over a field of characteristic zero, the factors `x s i h` of mode `i` on side `s` span the
base of mode `i`: a vector `r` orthogonal to all of them is zero. -/
theorem eq_zero_of_forall_dotProduct (K : Type*) [Field K] [CharZero K] (i : Fin 3) (s : Fin 2)
    (r : Vec (explicitShape.n i) K) (hr : ∀ h, (explicitParamsIn K).x s i h ⬝ᵥ r = 0) : r = 0 := by
  refine Matrix.eq_zero_of_mulVec_eq_zero (headFactors_map_det_ne_zero K i s) ?_
  funext h
  exact hr _

/-! ## The bound `2069` at the integer parameters -/

/-- The thirteen terms `h < 13`, whose factors in mode 2 are linearly independent. -/
def firstThirteen : Finset (Fin explicitShape.q) := univ.map (Fin.castLEEmb (n_le_q 2))

/-- The set of the first thirteen terms has thirteen elements. -/
theorem card_firstThirteen : firstThirteen.card = 13 := by
  simp only [firstThirteen, card_map, card_univ, Fintype.card_fin]
  rfl

/-- Over a field of characteristic zero, the factors `x s 2 h` of the first thirteen terms in
mode 2 are linearly independent. -/
theorem linearIndependent_firstThirteen (K : Type*) [Field K] [CharZero K] (s : Fin 2) :
    LinearIndependent K fun h : firstThirteen => (explicitParamsIn K).x s 2 h := by
  have hmem : ∀ h : Fin (explicitShape.n 2), Fin.castLE (n_le_q 2) h ∈ firstThirteen := fun h =>
    mem_map_of_mem _ (mem_univ h)
  let e : Fin (explicitShape.n 2) ≃ firstThirteen := Equiv.ofBijective
    (fun h => ⟨Fin.castLE (n_le_q 2) h, hmem h⟩)
    ⟨fun h h' hh => Fin.castLE_injective (n_le_q 2) (congrArg Subtype.val hh), fun ⟨x, hx⟩ => by
      obtain ⟨a, -, rfl⟩ := mem_map.mp hx
      exact ⟨a, rfl⟩⟩
  exact (linearIndependent_equiv e).mp (head_linearIndependent K 2 s)

end Explicit

/-- The bound `2069` for each summand of the explicit pair. Let `K` be a field of characteristic
zero, for instance `ℚ`, `ℝ` or `ℂ`. Then the integer tensor of side `s`, viewed over `K`, has rank
at most `53 - 13 + 2029 = 2069`. -/
theorem explicitTensor_tensorRank_le_2069 (K : Type*) [Field K] [CharZero K] (s : Fin 2) :
    tensorRank (fun i j o => (explicitTensor s i j o : K)) ≤ 2069 := by
  rw [explicitTensor_cast]
  refine (tensorRank_smul_le _ _).trans ?_
  exact tensorRank_explicitShape_le_2069 (explicitParamsIn K) s Explicit.firstThirteen
    Explicit.card_firstThirteen (Explicit.linearIndependent_firstThirteen K (opp s))

/-- The upper bounds of the explicit pair over a field `K` of characteristic zero. Each integer
tensor `T_s`, viewed over `K`, has rank at most `2069`, and their direct sum has rank at most
`4111`. -/
theorem explicitTensor_upper_bounds (K : Type*) [Field K] [CharZero K] :
    (∀ s, tensorRank (fun i j o => (explicitTensor s i j o : K)) ≤ 2069) ∧
      tensorRank (fun i j o => ((explicitTensor 0).directSum (explicitTensor 1) i j o : K)) ≤
        4111 :=
  ⟨explicitTensor_tensorRank_le_2069 K, explicitTensor_tensorRank_directSum_le K⟩

/-- The upper bounds of the explicit pair over `ℚ`, `ℝ` and `ℂ`: in each field, each summand has
rank at most `2069` and the direct sum has rank at most `4111`. -/
theorem explicitTensor_upper_bounds_rat_real_complex :
    ((∀ s, tensorRank (fun i j o => (explicitTensor s i j o : ℚ)) ≤ 2069) ∧
      tensorRank (fun i j o => ((explicitTensor 0).directSum (explicitTensor 1) i j o : ℚ)) ≤
        4111) ∧
    ((∀ s, tensorRank (fun i j o => (explicitTensor s i j o : ℝ)) ≤ 2069) ∧
      tensorRank (fun i j o => ((explicitTensor 0).directSum (explicitTensor 1) i j o : ℝ)) ≤
        4111) ∧
    ((∀ s, tensorRank (fun i j o => (explicitTensor s i j o : ℂ)) ≤ 2069) ∧
      tensorRank (fun i j o => ((explicitTensor 0).directSum (explicitTensor 1) i j o : ℂ)) ≤
        4111) :=
  ⟨explicitTensor_upper_bounds ℚ, explicitTensor_upper_bounds ℝ, explicitTensor_upper_bounds ℂ⟩

namespace Explicit

/-! ## Pure matrices of two modes -/

/-- Positions in a matrix of format `n_j × n_k`, one for each of the `53` terms, chosen
injectively. -/
def position (j k : Fin 3) (hle : explicitShape.q ≤ explicitShape.n j * explicitShape.n k)
    (h : Fin explicitShape.q) : Fin (explicitShape.n j) × Fin (explicitShape.n k) :=
  finProdFinEquiv.symm (Fin.castLE hle h)

/-- Distinct terms get distinct positions. -/
theorem position_injective (j k : Fin 3)
    (hle : explicitShape.q ≤ explicitShape.n j * explicitShape.n k) :
    Function.Injective (position j k hle) :=
  finProdFinEquiv.symm.injective.comp (Fin.castLE_injective hle)

/-- The square matrix of size `53` whose entry in row `h'` and column `h` is the entry of the pure
matrix `x s j h ⊗ x s k h` at the position of `h'`. -/
def pureMinor (s : Fin 2) (j k : Fin 3)
    (hle : explicitShape.q ≤ explicitShape.n j * explicitShape.n k) :
    Matrix (Fin explicitShape.q) (Fin explicitShape.q) ℤ :=
  Matrix.of fun h' h => explicitParams.x s j h (position j k hle h').1 *
    explicitParams.x s k h (position j k hle h').2

/-- For distinct modes `j` and `k`, the minor of the pure matrices `x s j h ⊗ x s k h` has nonzero
determinant. -/
theorem pureMinor_det_ne_zero (s : Fin 2) {j k : Fin 3} (hjk : j ≠ k)
    (hle : explicitShape.q ≤ explicitShape.n j * explicitShape.n k) :
    (pureMinor s j k hle).det ≠ 0 := by
  set a : Fin 2 → Fin explicitShape.q → Fin explicitShape.q → ℕ := fun l h' h =>
    ![coreIndex j s (position j k hle h').1 h, coreIndex k s (position j k hle h').2 h] l
  have hrow : ∀ h : Fin explicitShape.q, (h : ℕ) < 53 := fun h => h.2
  have hdet := Radix.det_radix_ne_zero (E := coreE) (B := coreB) two_le_coreE a
    (fun l l' h₁ h₁' h₂ h₂' e => by
      fin_cases l <;> fin_cases l' <;> simp only [a] at e <;>
        simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one,
          Matrix.cons_val_one, Matrix.cons_val_fin_one] at e
      · exact ⟨rfl, Fin.ext (coreIndex_inj (position j k hle h₁).1.2
          (position j k hle h₁').1.2 (hrow h₂) (hrow h₂') e).2.2.2⟩
      · exact absurd (coreIndex_inj (position j k hle h₁).1.2 (position j k hle h₁').2.2
          (hrow h₂) (hrow h₂') e).1 hjk
      · exact absurd (coreIndex_inj (position j k hle h₁).2.2 (position j k hle h₁').1.2
          (hrow h₂) (hrow h₂') e).1 (Ne.symm hjk)
      · exact ⟨rfl, Fin.ext (coreIndex_inj (position j k hle h₁).2.2
          (position j k hle h₁').2.2 (hrow h₂) (hrow h₂') e).2.2.2⟩)
    (fun h h₁ h₂ e => by
      have e₀ := e 0
      have e₁ := e 1
      simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at e₀ e₁
      have i₀ := (coreIndex_inj (position j k hle h₁).1.2 (position j k hle h₂).1.2 (hrow h)
        (hrow h) e₀).2.2.1
      have i₁ := (coreIndex_inj (position j k hle h₁).2.2 (position j k hle h₂).2.2 (hrow h)
        (hrow h) e₁).2.2.1
      exact position_injective j k hle (Prod.ext (Fin.ext i₀) (Fin.ext i₁)))
    (factorial_lt_coreB (by rw [Fintype.card_fin]; decide))
  have e : (Matrix.of fun h' h => (coreB : ℤ) ^ (∑ l, coreE ^ a l h' h)) = pureMinor s j k hle := by
    ext h' h
    simp only [Matrix.of_apply, Fin.sum_univ_two, a, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, pow_add, pureMinor]
    rfl
  rwa [e] at hdet

/-- Over a field of characteristic zero, for distinct modes `j` and `k` and a side `s`, the `53`
pure matrices `x s j h ⊗ x s k h` are linearly independent. -/
theorem pure_linearIndependent (K : Type*) [Field K] [CharZero K] (s : Fin 2) {j k : Fin 3}
    (hjk : j ≠ k) (hle : explicitShape.q ≤ explicitShape.n j * explicitShape.n k) :
    LinearIndependent K fun h : Fin explicitShape.q =>
      (Matrix.of fun β γ => (explicitParamsIn K).x s j h β * (explicitParamsIn K).x s k h γ :
        Matrix (Fin (explicitShape.n j)) (Fin (explicitShape.n k)) K) := by
  have hdet : ((pureMinor s j k hle).map (Int.castRingHom K)).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, eq_intCast, Int.cast_ne_zero]
    exact pureMinor_det_ne_zero s hjk hle
  rw [Fintype.linearIndependent_iff]
  intro c hc
  suffices hz : c = 0 from fun h => congrFun hz h
  refine Matrix.eq_zero_of_mulVec_eq_zero hdet ?_
  funext h'
  have e := congrFun (congrFun hc (position j k hle h').1) (position j k hle h').2
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    Matrix.zero_apply] at e
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, pureMinor, Matrix.of_apply,
    eq_intCast, Int.cast_mul, Pi.zero_apply]
  rw [← e]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp only [explicitParamsIn, Params.map, vmap_apply, eq_intCast]
  ring

/-! ## Signatures and the matrices `M` -/

/-- The signature nodes `ζ_b = B_sig^{E_sig^b}` of each attachment are distinct. -/
theorem sigNode_injective (i : Fin 3) : Function.Injective (sigNode i) := by
  have hB : 2 ≤ sigB i := by
    unfold sigB
    have := Nat.factorial_pos (explicitShape.n i * width i)
    omega
  have hE : 2 ≤ sigE i := by
    unfold sigE
    have : 1 ≤ explicitShape.n i * width i := by fin_cases i <;> decide
    omega
  exact (Nat.pow_right_injective hB).comp (Nat.pow_right_injective hE)

/-- Every entry `M_bc = B_g^{E_g^{b u + c}}` of each attachment is positive. -/
theorem graphEntry_pos (i : Fin 3) (b c : ℕ) : 0 < graphEntry i b c := by
  unfold graphEntry graphB radixB
  positivity

end Explicit

end OpenTanuki.Additivity.ExplicitPair
