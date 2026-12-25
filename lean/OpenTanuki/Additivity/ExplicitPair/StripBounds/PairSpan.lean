import OpenTanuki.Additivity.ExplicitPair.ProfileChecks.PairTests
import OpenTanuki.Additivity.ExplicitPair.ProfileChecks.ClosureBounds
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Strip bounds: spans of pair products

Let `L` be a field. For vectors `v_h ∈ L^a` and `w_h ∈ L^b`, `h < q`, the *pair span* is the
space of `a × b` matrices spanned by the products `v_h w_hᵀ`, and the *pair rank* is its
dimension. The strip comparisons bound ranks of derivatives from below by pair ranks of
projected factors, so pair ranks are the true quantities behind their base tables.

This module proves the linear algebra of pair ranks that does not involve transcendence degree.

* Projecting both factors by matrices `P` and `Q` maps the pair span onto the pair span of the
  images through `M ↦ P M Qᵀ` (`pairSpan_mulVec`), so it does not raise the pair rank
  (`pairRank_mulVec_le`).
* For a set `I` of coordinates of the first factor, let `u(I)` be the pair rank after the
  coordinates outside `I` are replaced by zero (`mask`). Then `u` is monotone
  (`pairRank_mask_mono`) and submodular: `u(I ∪ J) + u(I ∩ J) ≤ u(I) + u(J)`
  (`pairRank_mask_union_add_inter_le`). Write `u(d)` for the rank of the initial segment
  `0, …, d - 1`. If retaining the coordinates `0, …, d - 2` and `d` gives the same rank as
  retaining `0, …, d - 1`, then `u(d + 1) + u(d - 1) ≤ 2 u(d)` (`pairRank_initial_concave`).
  A generic choice of coordinates has this exchange property at every width.
* A table that is nondecreasing and concave along both indices satisfies the closure
  inequalities of `ProfileChecks/Strips.lean`. Hence the closure of every table of lower bounds
  that it dominates stays below it (`closeTable_le_of_concave`).
-/

namespace OpenTanuki.Additivity.ExplicitPair.StripBound

open Matrix Module OpenTanuki.Additivity.ExplicitPair.ProfileCheck

variable {L : Type*} [Field L] {a b : ℕ}

/-- Products with independent left factors are independent. Let `τ_1, …, τ_d ∈ L^a` be linearly
independent and let `β_1, …, β_d ∈ L^b`. If `∑_i τ_i β_iᵀ = 0`, then every `β_i` is zero. -/
theorem eq_zero_of_sum_vecMulVec_eq_zero {d : ℕ} {τ : Fin d → Fin a → L}
    (hτ : LinearIndependent L τ) {β : Fin d → Fin b → L}
    (h : ∑ i, vecMulVec (τ i) (β i) = 0) : ∀ i, β i = 0 := by
  intro i
  funext y
  have hy : ∑ i, β i y • τ i = 0 := by
    funext x
    have := congrFun (congrFun h x) y
    simp only [Matrix.sum_apply, vecMulVec_apply, Matrix.zero_apply] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  exact Fintype.linearIndependent_iff.mp hτ (fun j => β j y) hy i

/-- The product `v 0ᵀ` is the zero matrix. -/
@[simp] theorem vecMulVec_zero_right (v : Fin a → L) : vecMulVec v (0 : Fin b → L) = 0 := by
  ext i j
  simp [vecMulVec_apply]

/-- The linear map `β ↦ v βᵀ` from `L^b` to the `a × b` matrices. -/
def leftMul (v : Fin a → L) : (Fin b → L) →ₗ[L] Matrix (Fin a) (Fin b) L :=
  vecMulVecBilin L L v

@[simp] theorem leftMul_apply (v : Fin a → L) (β : Fin b → L) : leftMul v β = vecMulVec v β := rfl

/-- `⌈x / n⌉ ≤ y` whenever `n > 0` and `x ≤ n y`. -/
theorem ceilDiv_le_of_le_mul {x n y : ℕ} (hn : 0 < n) (h : x ≤ n * y) : ceilDiv x n ≤ y := by
  unfold ceilDiv
  rw [Nat.div_le_iff_le_mul_add_pred hn]
  omega


/-- `⌈(ab - r) / max(a, b)⌉ ≤ a` for all natural numbers `a`, `b` and `r`. -/
theorem ceilDiv_mul_sub_le (a b r : ℕ) : ceilDiv (a * b - r) (max a b) ≤ a := by
  rcases Nat.eq_zero_or_pos (max a b) with h0 | h0
  · simp [ceilDiv, h0]
  · refine ceilDiv_le_of_le_mul h0 ?_
    calc a * b - r ≤ a * b := Nat.sub_le _ _
      _ ≤ max a b * a := by
        rw [mul_comm]
        exact Nat.mul_le_mul_right _ (le_max_right a b)

/-- The pair span of vectors `v_h ∈ L^a` and `w_h ∈ L^b`, `h < q`: the space of `a × b`
matrices spanned by the products `v_h w_hᵀ`. -/
def pairSpan {q : ℕ} (v : Fin q → Fin a → L) (w : Fin q → Fin b → L) :
    Submodule L (Matrix (Fin a) (Fin b) L) :=
  Submodule.span L (Set.range fun h => vecMulVec (v h) (w h))

/-- The pair rank: the dimension of the pair span. -/
noncomputable def pairRank {q : ℕ} (v : Fin q → Fin a → L) (w : Fin q → Fin b → L) : ℕ :=
  finrank L (pairSpan v w)

/-- The set of all coordinates of the vectors `v_h` and `w_h`. -/
def pairCoords {q : ℕ} (v : Fin q → Fin a → L) (w : Fin q → Fin b → L) : Set L :=
  ⋃ h, Set.range (Sum.elim (v h) (w h))

/-- The pair rank is at most the number `q` of pairs. -/
theorem pairRank_le_card {q : ℕ} (v : Fin q → Fin a → L) (w : Fin q → Fin b → L) :
    pairRank v w ≤ q := by
  exact (finrank_range_le_card (R := L) fun h => vecMulVec (v h) (w h)).trans (by simp)

/-- The pair rank is at most the output area `ab`. -/
theorem pairRank_le_mul {q : ℕ} (v : Fin q → Fin a → L) (w : Fin q → Fin b → L) :
    pairRank v w ≤ a * b :=
  (Submodule.finrank_le _).trans (by rw [Module.finrank_matrix]; simp)

/-- Rank-nullity on a subspace. For a linear map `f` and a subspace `S` of a
finite-dimensional space, `dim f(S) + dim (S ∩ ker f) = dim S`. -/
theorem finrank_map_add_finrank_inf_ker {V V' : Type*} [AddCommGroup V] [Module L V]
    [FiniteDimensional L V] [AddCommGroup V'] [Module L V'] (f : V →ₗ[L] V') (S : Submodule L V) :
    finrank L (S.map f) + finrank L ↥(S ⊓ LinearMap.ker f) = finrank L S := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict S)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  have e : (LinearMap.ker f).comap S.subtype = (S ⊓ LinearMap.ker f).comap S.subtype := by
    rw [Submodule.comap_inf, Submodule.comap_subtype_self, top_inf_eq]
  rw [e, (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq] at h
  exact h

/-- The linear map `M ↦ P M Qᵀ` from the `a × b` matrices to the `a' × b'` matrices. -/
def sandwich {a' b' : ℕ} (P : Matrix (Fin a') (Fin a) L) (Q : Matrix (Fin b') (Fin b) L) :
    Matrix (Fin a) (Fin b) L →ₗ[L] Matrix (Fin a') (Fin b') L where
  toFun M := P * M * Qᵀ
  map_add' M N := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c M := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

/-- The map `M ↦ P M Qᵀ` sends `x yᵀ` to `(P x) (Q y)ᵀ`. -/
theorem sandwich_vecMulVec {a' b' : ℕ} (P : Matrix (Fin a') (Fin a) L)
    (Q : Matrix (Fin b') (Fin b) L) (x : Fin a → L) (y : Fin b → L) :
    sandwich P Q (vecMulVec x y) = vecMulVec (P *ᵥ x) (Q *ᵥ y) := by
  change P * vecMulVec x y * Qᵀ = _
  rw [mul_vecMulVec, vecMulVec_mul, Matrix.vecMul_transpose]

/-- The pair span of the images `P v_h` and `Q w_h` is the image of the pair span of the `v_h`
and `w_h` under `M ↦ P M Qᵀ`. -/
theorem pairSpan_mulVec {q a' b' : ℕ} (P : Matrix (Fin a') (Fin a) L)
    (Q : Matrix (Fin b') (Fin b) L)
    (v : Fin q → Fin a → L) (w : Fin q → Fin b → L) :
    pairSpan (fun h => P *ᵥ v h) (fun h => Q *ᵥ w h) = (pairSpan v w).map (sandwich P Q) := by
  rw [pairSpan, pairSpan, Submodule.map_span, ← Set.range_comp]
  congr 2
  funext h
  rw [Function.comp_apply, sandwich_vecMulVec]

/-- Projecting both factors does not raise the pair rank. For matrices `P` and `Q`, the pair
rank of the vectors `P v_h` and `Q w_h` is at most the pair rank of the `v_h` and `w_h`. -/
theorem pairRank_mulVec_le {q a' b' : ℕ} (P : Matrix (Fin a') (Fin a) L)
    (Q : Matrix (Fin b') (Fin b) L) (v : Fin q → Fin a → L) (w : Fin q → Fin b → L) :
    pairRank (fun h => P *ᵥ v h) (fun h => Q *ᵥ w h) ≤ pairRank v w := by
  rw [pairRank, pairSpan_mulVec]
  exact Submodule.finrank_map_le _ _

/-- The vector `x` with its coordinates outside `I` replaced by zero. -/
def mask {n : ℕ} (I : Finset (Fin n)) (x : Fin n → L) : Fin n → L :=
  fun i => if i ∈ I then x i else 0

/-- The set of the first `d` coordinates of `Fin n`, the coordinates `i < d`. -/
def initial (n d : ℕ) : Finset (Fin n) := Finset.univ.filter fun i => (i : ℕ) < d

/-- Masking is multiplication by a diagonal matrix of zeros and ones. -/
theorem mask_eq_mulVec {n : ℕ} (I : Finset (Fin n)) (x : Fin n → L) :
    mask I x = Matrix.diagonal (fun i => if i ∈ I then (1 : L) else 0) *ᵥ x := by
  funext i
  simp [mask, Matrix.mulVec_diagonal]

/-- For `I ⊆ J`, masking by `J` and then by `I` is masking by `I`. -/
theorem mask_mask {n : ℕ} {I J : Finset (Fin n)} (hIJ : I ⊆ J) (x : Fin n → L) :
    mask I (mask J x) = mask I x := by
  funext i
  simp only [mask]
  split_ifs with h1 h2 <;> first | rfl | exact absurd (hIJ h1) h2

/-- Monotonicity in the retained coordinates. For `I ⊆ J`, the pair rank with the coordinates of
the first factor outside `I` replaced by zero is at most the pair rank with those outside `J`
replaced by zero. -/
theorem pairRank_mask_mono {q : ℕ} (v : Fin q → Fin a → L) (w : Fin q → Fin b → L)
    {I J : Finset (Fin a)} (hIJ : I ⊆ J) :
    pairRank (fun h => mask I (v h)) w ≤ pairRank (fun h => mask J (v h)) w := by
  have := pairRank_mulVec_le (Matrix.diagonal fun i => if i ∈ I then (1 : L) else 0)
    (1 : Matrix (Fin b) (Fin b) L) (fun h => mask J (v h)) w
  simp only [Matrix.one_mulVec, ← mask_eq_mulVec, mask_mask hIJ] at this
  exact this

/-- The linear map that replaces the rows of a matrix outside `I` by zero. -/
def rowMask (I : Finset (Fin a)) : Matrix (Fin a) (Fin b) L →ₗ[L] Matrix (Fin a) (Fin b) L :=
  sandwich (Matrix.diagonal fun i => if i ∈ I then (1 : L) else 0) 1

/-- Masking the first factor by `I` maps the pair span by the row mask of `I`. -/
theorem pairSpan_mask {q : ℕ} (I : Finset (Fin a)) (v : Fin q → Fin a → L)
    (w : Fin q → Fin b → L) :
    pairSpan (fun h => mask I (v h)) w = (pairSpan v w).map (rowMask I) := by
  rw [pairSpan, pairSpan, Submodule.map_span, ← Set.range_comp]
  congr 2
  funext h
  rw [Function.comp_apply, rowMask, sandwich_vecMulVec, Matrix.one_mulVec, mask_eq_mulVec]

/-- A matrix lies in the kernel of the row mask of `I` exactly when its rows in `I` vanish. -/
theorem mem_ker_rowMask {I : Finset (Fin a)} {M : Matrix (Fin a) (Fin b) L} :
    M ∈ LinearMap.ker (rowMask I) ↔ ∀ i ∈ I, ∀ j, M i j = 0 := by
  have hM : rowMask I M = Matrix.of fun i j => if i ∈ I then M i j else (0 : L) := by
    change Matrix.diagonal (fun i => if i ∈ I then (1 : L) else 0) * M *
      (1 : Matrix (Fin b) (Fin b) L)ᵀ = _
    ext i j
    rw [Matrix.transpose_one, Matrix.mul_one, Matrix.diagonal_mul, Matrix.of_apply]
    by_cases hi : i ∈ I <;> simp [hi]
  rw [LinearMap.mem_ker, hM]
  constructor
  · intro h i hi j
    have := congrFun (congrFun h i) j
    simpa [hi] using this
  · intro h
    funext i j
    by_cases hi : i ∈ I
    · simp [hi, h i hi j]
    · simp [hi]

/-- Submodularity of the pair rank in the retained coordinates. Write `u(I)` for the pair rank
with the coordinates of the first factor outside `I` replaced by zero. Then
`u(I ∪ J) + u(I ∩ J) ≤ u(I) + u(J)`. Indeed `u(I) = dim S - dim (S ∩ N_I)` for the pair span `S`
and the space `N_I` of matrices whose rows in `I` vanish, and `N_{I ∪ J} = N_I ∩ N_J` while
`N_I + N_J ⊆ N_{I ∩ J}`. -/
theorem pairRank_mask_union_add_inter_le {q : ℕ} (v : Fin q → Fin a → L) (w : Fin q → Fin b → L)
    (I J : Finset (Fin a)) :
    pairRank (fun h => mask (I ∪ J) (v h)) w + pairRank (fun h => mask (I ∩ J) (v h)) w ≤
      pairRank (fun h => mask I (v h)) w + pairRank (fun h => mask J (v h)) w := by
  classical
  set S := pairSpan v w
  set X : Finset (Fin a) → Submodule L (Matrix (Fin a) (Fin b) L) :=
    fun K => S ⊓ LinearMap.ker (rowMask K)
  have hr : ∀ K : Finset (Fin a), pairRank (fun h => mask K (v h)) w +
      finrank L ↥(X K) = finrank L S := by
    intro K
    rw [pairRank, pairSpan_mask]
    exact finrank_map_add_finrank_inf_ker _ _
  have hU : X (I ∪ J) = X I ⊓ X J := by
    ext M
    simp only [X, Submodule.mem_inf, mem_ker_rowMask, Finset.mem_union]
    constructor
    · rintro ⟨hS, h⟩
      exact ⟨⟨hS, fun i hi => h i (Or.inl hi)⟩, ⟨hS, fun i hi => h i (Or.inr hi)⟩⟩
    · rintro ⟨⟨hS, h1⟩, ⟨_, h2⟩⟩
      exact ⟨hS, fun i hi => hi.elim (h1 i) (h2 i)⟩
  have hI : X I ⊔ X J ≤ X (I ∩ J) := by
    refine sup_le (fun M hM => ⟨hM.1, ?_⟩) (fun M hM => ⟨hM.1, ?_⟩)
    · exact mem_ker_rowMask.mpr fun i hi => mem_ker_rowMask.mp hM.2 i (Finset.mem_inter.mp hi).1
    · exact mem_ker_rowMask.mpr fun i hi => mem_ker_rowMask.mp hM.2 i (Finset.mem_inter.mp hi).2
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (X I) (X J)
  have h2 := Submodule.finrank_mono hI
  rw [← hU] at h1
  have := hr (I ∪ J)
  have := hr (I ∩ J)
  have := hr I
  have := hr J
  omega

/-- Concavity from an exchange condition. Let `u(d)` be the pair rank with the first `d`
coordinates of the first factor retained. If retaining the coordinates `0, …, d - 2` and `d`
gives the same rank as retaining `0, …, d - 1`, then `u(d + 1) + u(d - 1) ≤ 2 u(d)`. -/
theorem pairRank_initial_concave {q : ℕ} (v : Fin q → Fin a → L) (w : Fin q → Fin b → L) {d : ℕ}
    (hd : 0 < d) (hda : d < a)
    (hex : pairRank (fun h => mask (insert ⟨d, hda⟩ (initial a (d - 1))) (v h)) w =
      pairRank (fun h => mask (initial a d) (v h)) w) :
    pairRank (fun h => mask (initial a (d + 1)) (v h)) w +
        pairRank (fun h => mask (initial a (d - 1)) (v h)) w ≤
      2 * pairRank (fun h => mask (initial a d) (v h)) w := by
  have hU : initial a d ∪ insert ⟨d, hda⟩ (initial a (d - 1)) = initial a (d + 1) := by
    ext i
    simp only [initial, Finset.mem_union, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
      true_and, Fin.ext_iff]
    omega
  have hI : initial a d ∩ insert ⟨d, hda⟩ (initial a (d - 1)) = initial a (d - 1) := by
    ext i
    simp only [initial, Finset.mem_inter, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
      true_and, Fin.ext_iff]
    omega
  have := pairRank_mask_union_add_inter_le v w (initial a d) (insert ⟨d, hda⟩ (initial a (d - 1)))
  rw [hU, hI, hex] at this
  omega

/-- A nondecreasing concave column satisfies the closure inequality. Let `u` be nondecreasing on
`0, …, r - 1` with `u(i + 1) + u(i - 1) ≤ 2 u(i)` for `0 < i < r - 1`. Then
`u(i - 1) + ⌈(u(k) - u(i - 1)) / (k - i + 1)⌉ ≤ u(i)` for `0 < i ≤ k < r`, because the first
increment is at least the mean of the increments up to `k`. -/
theorem closure_of_concave (u : ℕ → ℕ) (r : ℕ) (hmono : ∀ i, i + 1 < r → u i ≤ u (i + 1))
    (hconc : ∀ i, 0 < i → i + 1 < r → u (i + 1) + u (i - 1) ≤ 2 * u i) :
    ∀ i k, 0 < i → i ≤ k → k < r → u (i - 1) + ceilDiv (u k - u (i - 1)) (k - i + 1) ≤ u i := by
  -- The increments do not increase.
  have hinc : ∀ i j, 0 < i → i ≤ j → j < r → u j - u (j - 1) ≤ u i - u (i - 1) := by
    intro i j hi hij hj
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih =>
      have h1 := hconc j (by omega) hj
      have h2 := hmono (j - 1) (by omega)
      have h3 := hmono j hj
      rw [show j - 1 + 1 = j by omega] at h2
      have := ih (by omega)
      rw [show j + 1 - 1 = j by omega]
      omega
  intro i k hi hik hk
  have hsum : u k - u (i - 1) ≤ (k - i + 1) * (u i - u (i - 1)) := by
    induction k, hik using Nat.le_induction with
    | base => simp
    | succ k hik ih =>
      have h1 := hinc i (k + 1) hi (by omega) hk
      have h2 := ih (by omega)
      rw [show k + 1 - 1 = k by omega] at h1
      have h3 : (k + 1 - i + 1) * (u i - u (i - 1)) =
          (k - i + 1) * (u i - u (i - 1)) + (u i - u (i - 1)) := by
        rw [show k + 1 - i + 1 = (k - i + 1) + 1 by omega, Nat.add_mul, one_mul]
      omega
  have hle : ceilDiv (u k - u (i - 1)) (k - i + 1) ≤ u i - u (i - 1) :=
    ceilDiv_le_of_le_mul (by omega) hsum
  have := hmono (i - 1) (by omega)
  rw [show i - 1 + 1 = i by omega] at this
  omega

/-- The closure stays below concave tables. Let `u` be a table that is nondecreasing and concave
along both indices on `r × c`, and let `t ≤ u` on the table. Then the closure of `t` stays below
`u`. -/
theorem closeTable_le_of_concave {r c : ℕ} {t u : ℕ → ℕ → ℕ}
    (htu : ∀ i < r, ∀ j < c, t i j ≤ u i j)
    (hrm : ∀ i j, i + 1 < r → j < c → u i j ≤ u (i + 1) j)
    (hrc : ∀ i j, 0 < i → i + 1 < r → j < c → u (i + 1) j + u (i - 1) j ≤ 2 * u i j)
    (hcm : ∀ i j, i < r → j + 1 < c → u i j ≤ u i (j + 1))
    (hcc : ∀ i j, i < r → 0 < j → j + 1 < c → u i (j + 1) + u i (j - 1) ≤ 2 * u i j) :
    ∀ i < r, ∀ j < c, closeTable r c t i j ≤ u i j :=
  closeTable_le_of_closed htu
    (fun i j k hi hik hk hj => closure_of_concave (fun x => u x j) r
      (fun x hx => hrm x j hx hj) (fun x hx0 hx => hrc x j hx0 hx hj) i k hi hik hk)
    (fun i j k hj hjk hk hi => closure_of_concave (fun x => u i x) c
      (fun x hx => hcm i x hi hx) (fun x hx0 hx => hcc i x hi hx0 hx) j k hj hjk hk)

end OpenTanuki.Additivity.ExplicitPair.StripBound
