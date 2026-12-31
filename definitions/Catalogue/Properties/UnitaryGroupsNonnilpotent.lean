import Catalogue.Properties.UnitaryGroupsOverFiniteFields
import Catalogue.Properties.ProjectiveSpecialUnitaryGroups
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Data.Nat.Factors

/-! The unitary groups `U_n(q)` for `n ≥ 2` and the projective special unitary groups `PSU_{n+1}(q)`
for `n ≥ 2` are not nilpotent.

A group is not nilpotent when a set `S` with an element other than `1` has every element of the form
`[t, g]` with `t ∈ S`: then `S` lies in every term of the lower central series
(`not_isNilpotentGroup_of_commutator_closed`). The witnesses are:

* in `PSU_{n+1}(q)`, the images of the cycle `P : e_0 ↦ e_1 ↦ e_2 ↦ e_0` and of `Y := -P_{(01)}`,
  which satisfy `[P, Y] = P^2` and `[P^2, Y] = P`;
* in `U_n(q)` with `q + 1` divisible by an odd prime `r`, the matrices `D(v) := diag(v, v⁻¹)` for
  `v^r = 1` and the transposition `s` of the first two coordinates, with `[D(v), s] = D(v^2)`;
* in `U_n(q)` with `q ≡ 3 (mod 4)`, the matrix `X := ½ [[-1 + i, -1 + i], [1 + i, -1 - i]]` of order
  three and `Y := [[0, 1], [i, 0]]`, where `i^2 = -1` and `ī = i^q = -i`, which satisfy
  `[X, Y] = X^2` and `[X^2, Y] = X`.

Every prime power `q` is in one of the last two cases, since `q + 1` is a power of `2` only if
`q ≡ 3 (mod 4)`. -/

namespace Catalogue.Properties.UnitaryGroupsNonnilpotent

open Matrix Catalogue.Properties

open scoped commutatorElement

section General

variable {G : Type*} [Group G]

/-- Let `S` be a subset of a group `G` with an element other than `1`, such that every element of
`S` is a commutator `[t, g]` with `t ∈ S` and `g ∈ G`. Then `S` lies in every term of the lower
central series, so `G` is not nilpotent. -/
theorem not_isNilpotentGroup_of_commutator_closed (S : Set G) (hS : ∃ s ∈ S, s ≠ 1)
    (h : ∀ s ∈ S, ∃ t ∈ S, ∃ g : G, s = ⁅t, g⁆) : ¬ IsNilpotentGroup G := by
  have key : ∀ k, S ⊆ (⊤ : Subgroup G).lowerCentralSeries k := by
    intro k
    induction k with
    | zero => intro s _; simp
    | succ k ih =>
      intro s hs
      obtain ⟨t, ht, g, rfl⟩ := h s hs
      rw [Subgroup.lowerCentralSeries_succ]
      exact Subgroup.commutator_mem_commutator (ih ht) (Subgroup.mem_top g)
  intro hn
  obtain ⟨k, hk⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp hn
  obtain ⟨s, hs, hs1⟩ := hS
  have := key k hs
  rw [hk] at this
  exact hs1 (Subgroup.mem_bot.mp this)

/-- In a group, `ab = cba` gives `[a, b] = c`. -/
theorem commutator_eq_of_mul_eq {a b c : G} (h : a * b = c * b * a) : ⁅a, b⁆ = c := by
  rw [commutatorElement_def, h]; group

/-- Let `x ≠ 1` and `y` satisfy `xy = x^2 y x` and `x^2 y = x y x^2`, that is `[x, y] = x^2` and
`[x^2, y] = x`. Then the group is not nilpotent. -/
theorem not_isNilpotentGroup_of_pair {x y : G} (hx : x ≠ 1) (h1 : x * y = x * x * y * x)
    (h2 : x * x * y = x * y * (x * x)) : ¬ IsNilpotentGroup G :=
  not_isNilpotentGroup_of_commutator_closed {x, x * x} ⟨x, by simp, hx⟩ (by
    rintro s (rfl | rfl)
    · exact ⟨s * s, by simp, y, (commutator_eq_of_mul_eq h2).symm⟩
    · exact ⟨x, by simp, y, (commutator_eq_of_mul_eq h1).symm⟩)

/-- Let `N` be a normal subgroup and let `a, b` satisfy `ab = a^2 b a` and `a^2 b = a b a^2`, with
`a ∉ N`. Then `G/N` is not nilpotent. -/
theorem not_isNilpotentGroup_quotient_of_pair {N : Subgroup G} [N.Normal] {a b : G}
    (ha : (a : G ⧸ N) ≠ 1) (h1 : a * b = a * a * b * a) (h2 : a * a * b = a * b * (a * a)) :
    ¬ IsNilpotentGroup (G ⧸ N) := by
  refine not_isNilpotentGroup_of_pair (y := (b : G ⧸ N)) ha ?_ ?_
  · have := congrArg (QuotientGroup.mk (s := N)) h1
    simpa only [QuotientGroup.mk_mul] using this
  · have := congrArg (QuotientGroup.mk (s := N)) h2
    simpa only [QuotientGroup.mk_mul] using this

end General

/-! ### The groups `PSU_{n+1}(q)` -/

section PSU

open Catalogue.ProjectiveSpecialUnitaryGroups

variable {R : Type*} [CommRing R]

/-- The signed permutation matrix `Y := -P_{(01)}`: `e_0 ↦ -e_1`, `e_1 ↦ -e_0`, `e_2 ↦ -e_2`. -/
def permY : Matrix (Fin 3) (Fin 3) R := !![0, -1, 0; -1, 0, 0; 0, 0, -1]

theorem det_permY : (permY : Matrix (Fin 3) (Fin 3) R).det = 1 := by
  simp [permY, det_fin_three]

theorem permY_transpose_mul : (permY : Matrix (Fin 3) (Fin 3) R)ᵀ * permY = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [permY, Matrix.mul_apply, Fin.sum_univ_three]

set_option linter.unusedSimpArgs false in
/-- `PY = P^2 Y P`, that is `[P, Y] = P^2`. -/
theorem permP_permY : (permP * permY : Matrix (Fin 3) (Fin 3) R) = permP * permP * permY * permP := by
  simp only [permP, permY, Matrix.mul_fin_three, mul_zero, zero_mul, mul_one, one_mul, add_zero,
    zero_add, mul_neg, neg_mul, neg_zero, neg_neg]

set_option linter.unusedSimpArgs false in
/-- `P^2 Y = P Y P^2`, that is `[P^2, Y] = P`. -/
theorem permP_sq_permY :
    (permP * permP * permY : Matrix (Fin 3) (Fin 3) R) = permP * permY * (permP * permP) := by
  simp only [permP, permY, Matrix.mul_fin_three, mul_zero, zero_mul, mul_one, one_mul, add_zero,
    zero_add, mul_neg, neg_mul, neg_zero, neg_neg]

/-- `PH ≠ HP`: their entries `(0, 0)` are `0` and `1`. -/
theorem permP_permH_ne [Nontrivial R] :
    (permP * permH : Matrix (Fin 3) (Fin 3) R) ≠ permH * permP := by
  intro h
  have := congrFun (congrFun h 0) 0
  simp [permP, permH, Matrix.mul_apply, Fin.sum_univ_three] at this

variable {p f : ℕ} [Fact p.Prime]

theorem map_permY : (permY : Matrix (Fin 3) (Fin 3) (GaloisField p (2 * f))).map (· ^ p ^ f) =
    permY := by
  have hq : p ^ f ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [permY, zero_pow hq, neg_one_pow_char_pow (GaloisField p (2 * f)) p f]

/-- The element `Y` of `SU_{m+3}(q)`. -/
noncomputable def elemY (m : ℕ) : ↥(specialUnitary (m + 2) p f) :=
  suElement m permY det_permY (by rw [map_permY, permY_transpose_mul])

/-- Let `n ≥ 2`, let `p` be a prime, and let `q = p^f`. Then `²A_n(q²) = PSU_{n+1}(q)` is not nilpotent:
the images `x` of `P` and `y` of `Y` satisfy `[x, y] = x^2` and `[x^2, y] = x`, and `x ≠ 1` since `P`
does not commute with `H`. -/
theorem not_isNilpotentGroup_PSU (n : ℕ) (hn : 2 ≤ n) :
    ¬ IsNilpotentGroup (ProjectiveSpecialUnitaryGroups n p f) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hval : ∀ a b : ↥(specialUnitary (m + 2) p f), a.1.1 = b.1.1 → a = b :=
    fun a b h => Subtype.ext (Subtype.ext h)
  have hv : ∀ a b : ↥(specialUnitary (m + 2) p f), (a * b).1.1 = a.1.1 * b.1.1 := fun a b => rfl
  have e1 : elemP (p := p) (f := f) m * elemY m = elemP m * elemP m * elemY m * elemP m := by
    apply hval
    simp only [hv, elemP, elemY, coe_suElement]
    rw [← embed3_mul, ← embed3_mul, ← embed3_mul, ← embed3_mul, permP_permY]
  have e2 : elemP (p := p) (f := f) m * elemP m * elemY m =
      elemP m * elemY m * (elemP m * elemP m) := by
    apply hval
    simp only [hv, elemP, elemY, coe_suElement]
    rw [← embed3_mul, ← embed3_mul, ← embed3_mul, ← embed3_mul, permP_sq_permY]
  refine not_isNilpotentGroup_quotient_of_pair (a := elemP m) (b := elemY m) ?_ e1 e2
  intro h1
  have hc : elemP (p := p) (f := f) m ∈ Subgroup.center _ := (QuotientGroup.eq_one_iff _).mp h1
  have hcomm := congrArg (fun x : ↥(specialUnitary (m + 2) p f) => x.1.1)
    (Subgroup.mem_center_iff.mp hc (elemH m))
  simp only [hv, elemP, elemH, coe_suElement] at hcomm
  rw [← embed3_mul, ← embed3_mul] at hcomm
  apply permP_permH_ne (R := GaloisField p (2 * f))
  ext a b
  have := congrFun (congrFun hcomm (finSumFinEquiv (Sum.inr a))) (finSumFinEquiv (Sum.inr b))
  rw [embed3_apply, embed3_apply] at this
  exact this.symm

end PSU

/-! ### The groups `U_n(q)` -/

section TwoByTwo

variable {F : Type*} [Field F]

omit [Field F] in
theorem mat2_ext {a b c d a' b' c' d' : F} (h1 : a = a') (h2 : b = b') (h3 : c = c') (h4 : d = d') :
    !![a, b; c, d] = !![a', b'; c', d'] := by rw [h1, h2, h3, h4]

omit [Field F] in
theorem map2 (g : F → F) (a b c d : F) : (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) F).map g =
    !![g a, g b; g c, g d] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

omit [Field F] in
theorem transpose2 (a b c d : F) : (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) F)ᵀ = !![a, c; b, d] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- The transposition matrix `s` of two coordinates. -/
noncomputable def swap2 : Matrix (Fin 2) (Fin 2) F := !![0, 1; 1, 0]

/-- The diagonal matrix `D(v) := diag(v, v⁻¹)`. -/
noncomputable def diag2 (v : Fˣ) : Matrix (Fin 2) (Fin 2) F := !![(v : F), 0; 0, ((v⁻¹ : Fˣ) : F)]

/-- `D(v) s = D(v^2) s D(v)`, that is `[D(v), s] = D(v^2)`. -/
theorem diag2_swap2 (v : Fˣ) :
    diag2 v * (swap2 : Matrix (Fin 2) (Fin 2) F) = diag2 (v ^ 2) * swap2 * diag2 v := by
  have hv : (v : F) ≠ 0 := Units.ne_zero v
  simp only [diag2, swap2, Matrix.mul_fin_two]
  refine mat2_ext ?_ ?_ ?_ ?_ <;>
    simp only [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val] <;> field_simp <;> ring

theorem diag2_ne_one {v : Fˣ} (hv : v ≠ 1) : diag2 v ≠ 1 := by
  intro h
  have := congrFun (congrFun h 0) 0
  simp only [diag2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.empty_val',
    Matrix.cons_val_fin_one, Matrix.one_apply_eq] at this
  exact hv (Units.ext this)

/-- Let `σ` be a ring endomorphism. Then `s` is unitary for `σ`. -/
theorem swap2_unitary (σ : F →+* F) : ((swap2 : Matrix (Fin 2) (Fin 2) F).map σ)ᵀ * swap2 = 1 := by
  simp only [swap2, map2, transpose2, map_zero, map_one, Matrix.mul_fin_two, Matrix.one_fin_two]
  refine mat2_ext ?_ ?_ ?_ ?_ <;> ring

/-- Let `σ(v) v = 1`. Then `D(v)` is unitary for `σ`. -/
theorem diag2_unitary (σ : F →+* F) (v : Fˣ) (hv : σ (v : F) * v = 1) :
    ((diag2 v).map σ)ᵀ * diag2 v = 1 := by
  have hv0 : (v : F) ≠ 0 := Units.ne_zero v
  have h2 : (σ (v : F))⁻¹ * (v : F)⁻¹ = 1 := by rw [← mul_inv, hv, inv_one]
  simp only [diag2, map2, transpose2, map_zero, Matrix.mul_fin_two, Matrix.one_fin_two,
    Units.val_inv_eq_inv_val, map_inv₀]
  refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [hv, h2]

variable (i c : F)

/-- The matrix `X := [[(-1 + i) c, (-1 + i) c], [(1 + i) c, (-1 - i) c]]`, for `c = 1/2`. -/
noncomputable def quatX : Matrix (Fin 2) (Fin 2) F :=
  !![(-1 + i) * c, (-1 + i) * c; (1 + i) * c, (-1 - i) * c]

/-- The matrix `Y := [[0, 1], [i, 0]]`. -/
noncomputable def quatY : Matrix (Fin 2) (Fin 2) F := !![0, 1; i, 0]

variable {i c}

/-- For `i^2 = -1` and `2c = 1`: `XY = X^2 Y X`, that is `[X, Y] = X^2`. -/
theorem quatX_rel1 (hi : i * i = -1) (hc : 2 * c = 1) :
    quatX i c * quatY i = quatX i c * quatX i c * quatY i * quatX i c := by
  simp only [quatX, quatY, Matrix.mul_fin_two]
  refine mat2_ext ?_ ?_ ?_ ?_
  · linear_combination (-4*c^3 + c) * hi + (2*c^2*i + 2*c^2 + c*i + c) * hc
  · linear_combination (4*c^3*i - 4*c^3) * hi + (-2*c^2*i + 2*c^2 - c*i + c) * hc
  · linear_combination (-2*c^3*i^2 + 6*c^3 - c) * hi + (2*c^2*i - 2*c^2 + c*i - c) * hc
  · linear_combination (-2*c^3*i^2 + 2*c^3) * hi + (-2*c^2*i - 2*c^2 - c*i - c) * hc

/-- For `i^2 = -1` and `2c = 1`: `X^2 Y = X Y X^2`, that is `[X^2, Y] = X`. -/
theorem quatX_rel2 (hi : i * i = -1) (hc : 2 * c = 1) :
    quatX i c * quatX i c * quatY i = quatX i c * quatY i * (quatX i c * quatX i c) := by
  simp only [quatX, quatY, Matrix.mul_fin_two]
  refine mat2_ext ?_ ?_ ?_ ?_
  · linear_combination (-2*c^3*i^2 + 4*c^3*i + 2*c^3 - 2*c^2) * hi + (-2*c^2*i - 2*c^2) * hc
  · linear_combination (-4*c^3 + 2*c^2) * hi + (2*c^2*i + 2*c^2) * hc
  · linear_combination (2*c^3*i^2 - 2*c^3 + 2*c^2*i + 2*c^2) * hi + (2*c^2*i + 2*c^2) * hc
  · linear_combination (-4*c^3*i - 4*c^3) * hi + (2*c^2*i + 2*c^2) * hc

/-- Let `σ(i) = -i` and `σ(c) = c`. Then `X` is unitary for `σ`. -/
theorem quatX_unitary (σ : F →+* F) (hi : i * i = -1) (hc : 2 * c = 1) (hσi : σ i = -i)
    (hσc : σ c = c) : ((quatX i c).map σ)ᵀ * quatX i c = 1 := by
  simp only [quatX, map2, transpose2, map_add, map_sub, map_mul, map_neg, map_one, hσi, hσc,
    Matrix.mul_fin_two, Matrix.one_fin_two]
  refine mat2_ext ?_ ?_ ?_ ?_
  · linear_combination (-2*c^2) * hi + (2*c + 1) * hc
  · ring
  · ring
  · linear_combination (-2*c^2) * hi + (2*c + 1) * hc

/-- Let `σ(i) = -i`. Then `Y` is unitary for `σ`. -/
theorem quatY_unitary (σ : F →+* F) (hi : i * i = -1) (hσi : σ i = -i) :
    ((quatY i).map σ)ᵀ * quatY i = 1 := by
  simp only [quatY, map2, transpose2, map_zero, map_one, hσi, Matrix.mul_fin_two,
    Matrix.one_fin_two]
  refine mat2_ext ?_ ?_ ?_ ?_
  · linear_combination (-1) * hi
  · ring
  · ring
  · ring

/-- For `i^2 = -1`, `2c = 1`, and `2 ≠ 0`: `X ≠ 1`, since its entry `(0, 1)` is `(-1 + i) c ≠ 0`. -/
theorem quatX_ne_one (hi : i * i = -1) (hc : 2 * c = 1) (h2 : (2 : F) ≠ 0) : quatX i c ≠ 1 := by
  intro h
  have := congrFun (congrFun h 0) 1
  simp only [quatX, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide)] at this
  have hc0 : c ≠ 0 := fun h0 => by rw [h0, mul_zero] at hc; exact zero_ne_one hc
  have hi1 : -1 + i = 0 := (mul_eq_zero.mp this).resolve_right hc0
  apply h2
  linear_combination hi - (i + 1) * hi1

end TwoByTwo

section Unitary

variable {R : Type*} [CommRing R] {m : ℕ}

/-- The matrix that acts as the `2 × 2` matrix `M` on the last two coordinates and as the identity on
the others. -/
def embed2 (M : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin (m + 2)) (Fin (m + 2)) R :=
  (fromBlocks 1 0 0 M).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

theorem embed2_mul (M N : Matrix (Fin 2) (Fin 2) R) :
    embed2 (m := m) (M * N) = embed2 M * embed2 N := by
  simp [embed2, submatrix_mul_equiv, fromBlocks_multiply]

theorem embed2_one : embed2 (m := m) (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  simp [embed2, fromBlocks_one, submatrix_one_equiv]

theorem embed2_transpose (M : Matrix (Fin 2) (Fin 2) R) :
    (embed2 (m := m) M)ᵀ = embed2 Mᵀ := by
  simp [embed2, transpose_submatrix, fromBlocks_transpose]

theorem embed2_map (M : Matrix (Fin 2) (Fin 2) R) (g : R → R) (g0 : g 0 = 0) (g1 : g 1 = 1) :
    (embed2 (m := m) M).map g = embed2 (M.map g) := by
  rw [embed2, embed2, ← Matrix.submatrix_map, Matrix.fromBlocks_map, Matrix.map_one g g0 g1,
    Matrix.map_zero g g0, Matrix.map_zero g g0]

theorem embed2_apply (M : Matrix (Fin 2) (Fin 2) R) (a b : Fin 2) :
    embed2 (m := m) M (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inr b)) = M a b := by
  simp [embed2]

theorem embed2_injective : Function.Injective (embed2 (R := R) (m := m)) := by
  intro M N h
  ext a b
  have := congrFun (congrFun h (finSumFinEquiv (Sum.inr a))) (finSumFinEquiv (Sum.inr b))
  rwa [embed2_apply, embed2_apply] at this

variable {p f : ℕ} [Fact p.Prime]

/-- The field `𝔽_{q^2}` for `q ≔ p^f`. -/
local notation "L" => GaloisField p (2 * f)

/-- The automorphism `x ↦ x^q` of `𝔽_{q^2}`. -/
local notation "σ" => iterateFrobenius (GaloisField p (2 * f)) p f

/-- The element of `U_{m+2}(q)` that acts as a `2 × 2` matrix `M` with `(M^{[q]})ᵀ M = 1` on the last
two coordinates and as the identity on the others. -/
noncomputable def uElem (m : ℕ) (M : Matrix (Fin 2) (Fin 2) L) (hM : (M.map σ)ᵀ * M = 1) :
    UnitaryGroupsOverFiniteFields (m + 2) p f :=
  ⟨⟨embed2 M, embed2 (M.map σ)ᵀ,
      by rw [← embed2_mul, mul_eq_one_comm.mp hM, embed2_one],
      by rw [← embed2_mul, hM, embed2_one]⟩, by
    change ((embed2 (m := m) M).map σ)ᵀ * embed2 M = 1
    rw [embed2_map _ _ (map_zero σ) (map_one σ), embed2_transpose, ← embed2_mul, hM, embed2_one]⟩

theorem uElem_val (m : ℕ) (M : Matrix (Fin 2) (Fin 2) L) (hM : (M.map σ)ᵀ * M = 1) :
    (uElem m M hM).1.1 = embed2 M := rfl

/-- A relation `AB = CBA` between `2 × 2` unitary matrices holds between their elements of
`U_{m+2}(q)`. -/
theorem uElem_rel (m : ℕ) {A B C : Matrix (Fin 2) (Fin 2) L} (hA : (A.map σ)ᵀ * A = 1)
    (hB : (B.map σ)ᵀ * B = 1) (hC : (C.map σ)ᵀ * C = 1) (h : A * B = C * B * A) :
    uElem m A hA * uElem m B hB = uElem m C hC * uElem m B hB * uElem m A hA := by
  apply Subtype.ext; apply Units.ext
  simp only [Subgroup.coe_mul, Units.val_mul, uElem_val]
  rw [← embed2_mul, ← embed2_mul, ← embed2_mul, h]

theorem uElem_ne_one (m : ℕ) {M : Matrix (Fin 2) (Fin 2) L} (hM : (M.map σ)ᵀ * M = 1)
    (h : M ≠ 1) : uElem m M hM ≠ 1 := by
  intro e
  apply h
  apply embed2_injective (m := m)
  rw [embed2_one]
  exact congrArg (fun g : UnitaryGroupsOverFiniteFields (m + 2) p f => g.1.1) e

theorem uElem_mul (m : ℕ) {A B : Matrix (Fin 2) (Fin 2) L} (hA : (A.map σ)ᵀ * A = 1)
    (hB : (B.map σ)ᵀ * B = 1) (hAB : ((A * B).map σ)ᵀ * (A * B) = 1) :
    uElem m A hA * uElem m B hB = uElem m (A * B) hAB := by
  apply Subtype.ext; apply Units.ext
  simp only [Subgroup.coe_mul, Units.val_mul, uElem_val, embed2_mul]

theorem uElem_congr (m : ℕ) {M N : Matrix (Fin 2) (Fin 2) L} (hM : (M.map σ)ᵀ * M = 1)
    (hN : (N.map σ)ᵀ * N = 1) (h : M = N) : uElem m M hM = uElem m N hN := by
  subst h; rfl

/-- The product of two unitary matrices is unitary. -/
theorem unitary_mul {A B : Matrix (Fin 2) (Fin 2) L} (hA : (A.map σ)ᵀ * A = 1)
    (hB : (B.map σ)ᵀ * B = 1) : ((A * B).map σ)ᵀ * (A * B) = 1 := by
  rw [Matrix.map_mul, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (A.map σ)ᵀ, hA,
    Matrix.one_mul, hB]

/-- Let `v^{q+1} = 1`. Then `σ(v) v = 1`. -/
theorem norm_eq_one {v : Lˣ} (hv : v ^ (p ^ f + 1) = 1) : σ (v : L) * v = 1 := by
  rw [iterateFrobenius_def, ← pow_succ, ← Units.val_pow_eq_pow_val, hv, Units.val_one]

/-- Let `r` be an odd prime dividing `q + 1`. Then `U_{m+2}(q)` is not nilpotent: the elements `D(v)`
with `v^r = 1` and `v ≠ 1` satisfy `D(w) = [D(v), s]` for `v := w^{(r+1)/2}`. -/
theorem not_isNilpotentGroup_of_odd_prime (m : ℕ) (hf : 1 ≤ f) {r : ℕ} (hr : r.Prime)
    (hrd : r ∣ p ^ f + 1) (hodd : Odd r) :
    ¬ IsNilpotentGroup (UnitaryGroupsOverFiniteFields (m + 2) p f) := by
  have hp := (Fact.out : p.Prime).two_le
  have hq : 2 ≤ p ^ f := le_trans hp (Nat.le_self_pow (by omega) p)
  have hcard : Nat.card Lˣ = (p ^ f + 1) * (p ^ f - 1) := by
    rw [Nat.card_units, GaloisField.card p (2 * f) (by omega), pow_mul']
    zify [Nat.one_le_pow 2 (p ^ f) (by omega), (by omega : 1 ≤ p ^ f)]
    ring
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := Lˣ) r
    (hcard ▸ dvd_mul_of_dvd_left hrd _)
  have hnorm : ∀ v : Lˣ, v ^ r = 1 → σ (v : L) * v = 1 := fun v hv => by
    obtain ⟨k, hk⟩ := hrd
    exact norm_eq_one (by rw [hk, pow_mul, hv, one_pow])
  let D : ∀ v : Lˣ, v ^ r = 1 → UnitaryGroupsOverFiniteFields (m + 2) p f :=
    fun v hv => uElem m (diag2 v) (diag2_unitary σ v (hnorm v hv))
  let s := uElem m (swap2 : Matrix (Fin 2) (Fin 2) L) (swap2_unitary σ)
  refine not_isNilpotentGroup_of_commutator_closed
    {g | ∃ v : Lˣ, ∃ hv : v ^ r = 1, v ≠ 1 ∧ g = D v hv} ?_ ?_
  · have hu1 : u ^ r = 1 := hu ▸ pow_orderOf_eq_one u
    have hu2 : u ≠ 1 := fun h => by rw [h, orderOf_one] at hu; exact hr.one_lt.ne hu
    exact ⟨D u hu1, ⟨u, hu1, hu2, rfl⟩, uElem_ne_one m _ (diag2_ne_one hu2)⟩
  · rintro g ⟨w, hw, hw1, rfl⟩
    obtain ⟨k, hk⟩ := hodd
    have hv : (w ^ (k + 1)) ^ r = 1 := by
      rw [← pow_mul, show (k + 1) * r = r * (k + 1) from Nat.mul_comm _ _, pow_mul, hw, one_pow]
    have hv2 : (w ^ (k + 1)) ^ 2 = w := by
      rw [← pow_mul, show (k + 1) * 2 = r + 1 by omega, pow_succ, hw, one_mul]
    have hv1 : w ^ (k + 1) ≠ 1 := fun h => hw1 (by rw [← hv2, h, one_pow])
    have hv2r : ((w ^ (k + 1)) ^ 2) ^ r = 1 := by rw [hv2]; exact hw
    refine ⟨D _ hv, ⟨_, hv, hv1, rfl⟩, s, (commutator_eq_of_mul_eq ?_).symm⟩
    have := uElem_rel m (diag2_unitary σ _ (hnorm _ hv)) (swap2_unitary σ)
      (diag2_unitary σ _ (hnorm _ hv2r)) (diag2_swap2 (w ^ (k + 1)))
    have e : uElem m (diag2 ((w ^ (k + 1)) ^ 2)) (diag2_unitary σ _ (hnorm _ hv2r)) = D w hw :=
      uElem_congr m _ _ (by rw [hv2])
    rw [e] at this
    exact this

/-- Let `q := p^f ≡ 3 (mod 4)` with `f ≥ 1`. Then `U_{m+2}(q)` is not nilpotent: with `i^2 = -1` in
`𝔽_{q^2}`, the matrices `X` and `Y` give elements `x ≠ 1` and `y` with `[x, y] = x^2` and
`[x^2, y] = x`. -/
theorem not_isNilpotentGroup_of_three_mod_four (m : ℕ) (hf : 1 ≤ f) (hq : p ^ f % 4 = 3) :
    ¬ IsNilpotentGroup (UnitaryGroupsOverFiniteFields (m + 2) p f) := by
  have hp := (Fact.out : p.Prime)
  have hp2 : p ≠ 2 := by
    rintro rfl
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [pow_succ] at hq
    omega
  have h2 : (2 : L) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : L) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff L p] at this
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
  let _ : Fintype L := Fintype.ofFinite L
  have hcard : Fintype.card L % 4 ≠ 3 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p (2 * f) (by omega),
      show 2 * f = f * 2 from Nat.mul_comm _ _, pow_mul, Nat.pow_mod, hq]
    norm_num
  obtain ⟨i, hi⟩ := (FiniteField.isSquare_neg_one_iff (F := L)).mpr hcard
  have hi' : i * i = -1 := hi.symm
  have hσi : σ i = -i := by
    rw [iterateFrobenius_def]
    obtain ⟨t, ht⟩ : ∃ t, p ^ f = 4 * t + 3 := ⟨p ^ f / 4, by omega⟩
    have h4 : i ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, pow_two, hi']; norm_num
    rw [ht, pow_add, pow_mul, h4, one_pow, one_mul, pow_succ, pow_two, hi']
    ring
  set c : L := 2⁻¹ with hcdef
  have hc : 2 * c = 1 := mul_inv_cancel₀ h2
  have hσc : σ c = c := by rw [hcdef, map_inv₀, map_ofNat]
  have hX := quatX_unitary σ hi' hc hσi hσc
  have hY := quatY_unitary σ hi' hσi
  have hXX := unitary_mul hX hX
  have hx2 : uElem m (quatX i c) hX * uElem m (quatX i c) hX = uElem m (quatX i c * quatX i c) hXX :=
    uElem_mul m hX hX hXX
  refine not_isNilpotentGroup_of_pair (x := uElem m (quatX i c) hX) (y := uElem m (quatY i) hY)
    (uElem_ne_one m hX (quatX_ne_one hi' hc h2)) ?_ ?_
  · rw [hx2]; exact uElem_rel m hX hY hXX (quatX_rel1 hi' hc)
  · rw [hx2]; exact uElem_rel m hXX hY hX (quatX_rel2 hi' hc)

/-- Let `n ≥ 2`, `p` a prime, `f ≥ 1`, and `q ≔ p^f`. Then `U_n(q)` is not nilpotent. If an odd prime
`r` divides `q + 1`, the matrices `diag(v, v⁻¹)` with `v^r = 1` and the transposition of two
coordinates give the witnesses; otherwise `q + 1` is a power of `2`, so `q ≡ 3 (mod 4)`, and the
matrices `X` and `Y` built from a square root `i` of `-1` in `𝔽_{q^2}` give them. -/
theorem not_isNilpotentGroup_unitary (n : ℕ) (hn : 2 ≤ n) (hf : 1 ≤ f) :
    ¬ IsNilpotentGroup (UnitaryGroupsOverFiniteFields n p f) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p ^ f + 1) with ⟨k, hk⟩ | ⟨r, hr, hrd, hodd⟩
  · have hp := (Fact.out : p.Prime).two_le
    have hq : 2 ≤ p ^ f := le_trans hp (Nat.le_self_pow (by omega) p)
    have hk2 : 2 ≤ k := by
      by_contra hk2
      interval_cases k <;> simp at hk <;> omega
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have : 2 ^ (j + 2) = 4 * 2 ^ j := by rw [pow_add]; ring
    exact not_isNilpotentGroup_of_three_mod_four m hf (by omega)
  · exact not_isNilpotentGroup_of_odd_prime m hf hr hrd hodd

end Unitary

end Catalogue.Properties.UnitaryGroupsNonnilpotent
