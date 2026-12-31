import Catalogue.NortonAlgebrasJohnsonGraphs
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Rat.Floor
import Catalogue.Properties.Families.JordanAlgebras
import Catalogue.RankHelpers.NonassociativeBounds
import Catalogue.RankHelpers.BilinearQuantities
import Mathlib.Algebra.BigOperators.Field
import OpenTanuki.Tensor.Flattening
import OpenTanuki.Catalogue.BilinearCounts
import OpenTanuki.Complexity.BilinearRank

/-! The Norton product is `f ⋆ g := π(f ∘ g)` on the space `V` of edge weightings of `K_n` with zero
row sums, in coordinates on the coordinate edges. A weighting in `V` is the extension of its
coordinates, every extension lies in `V`, and `π` fixes `V`. For distinct points `a, b, c, d, e`,
the alternating weightings of the `4`-cycles `abcd` and `abce` lie in `V` and their entrywise
product is the indicator of the path `a b c`; three such paths give twice the indicator of an
edge. So every weighting, and hence every coordinate vector, is a combination of products, and
the third flattening of the structure tensor has full rank `n(n-3)/2`. -/

namespace NortonAlgebrasJohnsonGraphs.R004448
open OpenTanuki Catalogue NortonAlgebrasJohnsonGraphs Finset

/-- The row sum `s_a` of a weighting `h` of the edges. -/
def S (n : ℕ) {F : Type*} [Field F] (h : ℕ → ℕ → F) (a : ℕ) : F :=
  ∑ l ∈ range n, if l ≠ a then h (min a l) (max a l) else 0

theorem proj_eq (n : ℕ) {F : Type*} [Field F] (h : ℕ → ℕ → F) (i j : ℕ) :
    proj n h i j = h i j - (S n h i - (∑ a ∈ range n, S n h a) / (2 * n - 2)) / (n - 2) -
      (S n h j - (∑ a ∈ range n, S n h a) / (2 * n - 2)) / (n - 2) := rfl

theorem S_congr (n : ℕ) {F : Type*} [Field F] (h h' : ℕ → ℕ → F)
    (hh : ∀ p q, p < q → q < n → h p q = h' p q) (a : ℕ) (ha : a < n) : S n h a = S n h' a := by
  unfold S
  refine sum_congr rfl fun l hl => ?_
  rw [mem_range] at hl
  split_ifs with hla
  · exact hh _ _ (by omega) (by omega)
  · rfl

/-- The projection reads a weighting only on the edges. -/
theorem proj_congr (n : ℕ) {F : Type*} [Field F] (h h' : ℕ → ℕ → F)
    (hh : ∀ p q, p < q → q < n → h p q = h' p q) (i j : ℕ) (hij : i < j) (hj : j < n) :
    proj n h i j = proj n h' i j := by
  rw [proj_eq, proj_eq, S_congr n h h' hh i (by omega), S_congr n h h' hh j hj,
    sum_congr rfl fun a ha => S_congr n h h' hh a (mem_range.mp ha), hh i j hij hj]

theorem S_lin (n : ℕ) {F : Type*} [Field F] {ι : Type*} (K : Finset ι) (c : ι → F)
    (H : ι → ℕ → ℕ → F) (a : ℕ) :
    S n (fun i j => ∑ k ∈ K, c k * H k i j) a = ∑ k ∈ K, c k * S n (H k) a := by
  unfold S
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun l _ => ?_
  split_ifs <;> simp

/-- The projection is linear. -/
theorem proj_lin (n : ℕ) {F : Type*} [Field F] {ι : Type*} (K : Finset ι) (c : ι → F)
    (H : ι → ℕ → ℕ → F) (i j : ℕ) :
    proj n (fun i j => ∑ k ∈ K, c k * H k i j) i j = ∑ k ∈ K, c k * proj n (H k) i j := by
  simp only [proj_eq, S_lin]
  have key : ∀ k ∈ K, c k * (H k i j - (S n (H k) i -
      (∑ a ∈ range n, S n (H k) a) / (2 * n - 2)) / (n - 2) - (S n (H k) j -
      (∑ a ∈ range n, S n (H k) a) / (2 * n - 2)) / (n - 2)) =
      c k * H k i j - (c k * S n (H k) i - (∑ a ∈ range n, c k * S n (H k) a) /
        (2 * n - 2)) / (n - 2) - (c k * S n (H k) j - (∑ a ∈ range n, c k * S n (H k) a) /
        (2 * n - 2)) / (n - 2) := by
    intro k _
    rw [← Finset.mul_sum]
    ring
  rw [Finset.sum_comm (s := range n), sum_congr rfl key, sum_sub_distrib, sum_sub_distrib,
    ← Finset.sum_div, ← Finset.sum_div, sum_sub_distrib, sum_sub_distrib, ← Finset.sum_div]

/-- A weighting with zero row sums is fixed by the projection. -/
theorem proj_fix (n : ℕ) {F : Type*} [Field F] (h : ℕ → ℕ → F) (hS : ∀ a < n, S n h a = 0)
    (i j : ℕ) (hi : i < n) (hj : j < n) : proj n h i j = h i j := by
  rw [proj_eq, hS i hi, hS j hj, Finset.sum_eq_zero fun a ha => hS a (mem_range.mp ha)]
  simp

theorem ite_add0 {F : Type*} [Field F] (p : Prop) [Decidable p] (a b : F) :
    (if p then a + b else 0) = (if p then a else 0) + (if p then b else 0) := by
  split_ifs <;> simp

theorem ite_mul0 {F : Type*} [Field F] (p : Prop) [Decidable p] (c a : F) :
    (if p then c * a else 0) = c * (if p then a else 0) := by
  split_ifs <;> simp

theorem edgeValue_add (n : ℕ) {F : Type*} [Field F] {d : ℕ} (x y : Fin d → F) (a b : ℕ) :
    edgeValue n (x + y) a b = edgeValue n x a b + edgeValue n y a b := by
  unfold edgeValue coordAt
  split_ifs <;> simp

theorem edgeValue_smul (n : ℕ) {F : Type*} [Field F] {d : ℕ} (c : F) (x : Fin d → F) (a b : ℕ) :
    edgeValue n (c • x) a b = c * edgeValue n x a b := by
  unfold edgeValue coordAt
  split_ifs <;> simp

theorem extend_add (n : ℕ) {F : Type*} [Field F] {d : ℕ} (x y : Fin d → F) (i j : ℕ) :
    extend n (x + y) i j = extend n x i j + extend n y i j := by
  simp only [extend, edgeValue_add, ite_add0, Finset.sum_add_distrib, neg_add]
  split_ifs <;> ring

theorem extend_smul (n : ℕ) {F : Type*} [Field F] {d : ℕ} (c : F) (x : Fin d → F) (i j : ℕ) :
    extend n (c • x) i j = c * extend n x i j := by
  simp only [extend, edgeValue_smul, ite_mul0, ← Finset.mul_sum, ← mul_neg]
  split_ifs <;> ring

theorem extend_finsetSum (n : ℕ) {F : Type*} [Field F] {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Fin d → F) (i j : ℕ) :
    extend n (∑ a ∈ s, f a) i j = ∑ a ∈ s, extend n (f a) i j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := extend_smul n (0 : F) (0 : Fin d → F) i j
    simpa using h
  | insert a s ha ih => rw [Finset.sum_insert ha, extend_add, ih, Finset.sum_insert ha]

/-- The extension is linear in the coordinates. -/
theorem extend_sum (n : ℕ) {F : Type*} [Field F] {d : ℕ} (x : Fin d → F) (i j : ℕ) :
    extend n x i j = ∑ a, x a * extend n (Pi.single a 1) i j := by
  conv_lhs => rw [← Finset.univ_sum_single x]
  rw [extend_finsetSum]
  refine sum_congr rfl fun a _ => ?_
  rw [show (Pi.single a (x a) : Fin d → F) = x a • Pi.single a 1 by
    rw [← Pi.single_smul, smul_eq_mul, mul_one], extend_smul]


open Catalogue.Properties.JordanAlgebras in
/-- The coordinate edges `{p, q}` with `1 ≤ p < q < n` other than `{1, 2}` number `n(n-3)/2`. -/
theorem length_coordEdges (n : ℕ) (hn : 3 ≤ n) : (coordEdges n).length = n * (n - 3) / 2 := by
  have hnd : (coordEdges n).Nodup := (nodup_upperPairs n).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  have h : (coordEdges n).toFinset =
      (((upperPairs (n - 1)).toFinset.image fun e => (e.1 + 1, e.2 + 1))).erase (1, 2) := by
    ext ⟨p, q⟩
    simp only [coordEdges, List.mem_toFinset, List.mem_filter, mem_upperPairs, Finset.mem_erase,
      Finset.mem_image, decide_eq_true_eq, Prod.mk.injEq, ne_eq, Prod.exists]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨h4, p - 1, q - 1, ⟨by omega, by omega⟩, by omega, by omega⟩
    · rintro ⟨h4, a, b, ⟨h1, h2⟩, rfl, rfl⟩
      exact ⟨⟨by omega, by omega⟩, by omega, h4⟩
  rw [h, Finset.card_erase_of_mem, Finset.card_image_of_injective, List.toFinset_card_of_nodup
    (nodup_upperPairs _)]
  · have := length_upperPairs (n - 1)
    have h2 : n * (n - 3) + 2 = (n - 1) * (n - 1 - 1) := by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
      rw [show k + 3 - 3 = k by omega, show k + 3 - 1 - 1 = k + 1 by omega,
        show k + 3 - 1 = k + 2 by omega]
      ring
    omega
  · intro x y hxy
    simp only [Prod.mk.injEq] at hxy
    exact Prod.ext (by omega) (by omega)
  · simp only [Finset.mem_image, List.mem_toFinset, Prod.mk.injEq, Prod.exists]
    exact ⟨0, 1, mem_upperPairs.mpr ⟨by omega, by omega⟩, rfl, rfl⟩

/-- The coordinate edge with index `c`. -/
def edge (n c : ℕ) : ℕ × ℕ := (coordEdges n).getD c (0, 0)

theorem mem_coordEdges {n p q : ℕ} :
    (p, q) ∈ coordEdges n ↔ p < q ∧ q < n ∧ 1 ≤ p ∧ (p, q) ≠ (1, 2) := by
  simp only [coordEdges, List.mem_filter, Catalogue.Properties.JordanAlgebras.mem_upperPairs,
    decide_eq_true_eq]
  tauto

theorem edge_mem {n : ℕ} (hn : 3 ≤ n) (c : Fin (n * (n - 3) / 2)) : edge n c ∈ coordEdges n := by
  have hc : (c : ℕ) < (coordEdges n).length := by
    rw [length_coordEdges n hn]; exact c.isLt
  rw [edge, List.getD_eq_getElem _ _ hc]
  exact List.getElem_mem hc

theorem edge_prop {n : ℕ} (hn : 3 ≤ n) (c : Fin (n * (n - 3) / 2)) :
    (edge n c).1 < (edge n c).2 ∧ (edge n c).2 < n ∧ 1 ≤ (edge n c).1 ∧
      ((edge n c).1, (edge n c).2) ≠ (1, 2) :=
  mem_coordEdges.mp (edge_mem hn c)

/-- The value `x_{\{a,b\}}` read from the coordinates, without the extension. -/
def vv (n : ℕ) {F : Type*} [Field F] {d : ℕ} (x : Fin d → F) (a b : ℕ) : F :=
  edgeValue n x (min a b) (max a b)

def f0 (n : ℕ) {F : Type*} [Field F] {d : ℕ} (x : Fin d → F) (k : ℕ) : F :=
  -∑ l ∈ range n, if l ≠ 0 ∧ l ≠ k then vv n x l k else 0

def AA (n : ℕ) {F : Type*} [Field F] {d : ℕ} (x : Fin d → F) (t : ℕ) : F :=
  ∑ l ∈ range n, if 3 ≤ l then vv n x t l else 0

def PP (n : ℕ) {F : Type*} [Field F] {d : ℕ} (x : Fin d → F) : F :=
  ∑ k ∈ range n, if 3 ≤ k then f0 n x k else 0

def ff (n : ℕ) {F : Type*} [Field F] {d : ℕ} (x : Fin d → F) : F :=
  (PP n x - AA n x 1 - AA n x 2) / 2

theorem E1 (n : ℕ) {F : Type*} [Field F] {d : ℕ} (x : Fin d → F) {i j : ℕ} (h1 : 1 ≤ i)
    (h2 : (i, j) ≠ (1, 2)) : extend n x i j = vv n x i j := by
  unfold extend
  dsimp only
  rw [ite_eq_left ⟨h1, h2⟩]
  rfl

theorem E2 (n : ℕ) {F : Type*} [Field F] {d : ℕ} (x : Fin d → F) {j : ℕ} (hj : 3 ≤ j) :
    extend n x 0 j = f0 n x j := by
  unfold extend
  dsimp only
  rw [ite_eq_right (fun h => absurd h.1 (by omega)), ite_eq_left ⟨rfl, hj⟩]
  rfl

theorem E3 (n : ℕ) {F : Type*} [Field F] {d : ℕ} (x : Fin d → F) :
    extend n x 1 2 = ff n x := by
  unfold extend
  dsimp only
  rw [ite_eq_right (fun h => h.2 rfl), ite_eq_right (fun h => absurd h.1 (by omega)),
    ite_eq_left rfl]
  rfl

theorem E4 (n : ℕ) {F : Type*} [Field F] {d : ℕ} (x : Fin d → F) :
    extend n x 0 1 = -AA n x 1 - ff n x := by
  unfold extend
  dsimp only
  rw [ite_eq_right (fun h => absurd h.1 (by omega)), ite_eq_right (fun h => absurd h.2 (by omega)),
    ite_eq_right (by decide), ite_eq_left rfl]
  rfl

theorem E5 (n : ℕ) {F : Type*} [Field F] {d : ℕ} (x : Fin d → F) :
    extend n x 0 2 = -AA n x 2 - ff n x := by
  unfold extend
  dsimp only
  rw [ite_eq_right (fun h => absurd h.1 (by omega)), ite_eq_right (fun h => absurd h.2 (by omega)),
    ite_eq_right (by decide), ite_eq_right (by decide)]
  rfl

theorem vv_comm (n : ℕ) {F : Type*} [Field F] {d : ℕ} (x : Fin d → F) (a b : ℕ) :
    vv n x a b = vv n x b a := by
  rw [vv, vv, min_comm, max_comm]

theorem vv_minmax (n : ℕ) {F : Type*} [Field F] {d : ℕ} (x : Fin d → F) (a b : ℕ) :
    vv n x (min a b) (max a b) = vv n x a b := by
  rw [vv, vv, min_eq_left (min_le_max), max_eq_right (min_le_max)]

theorem sum_split3 {F : Type*} [Field F] (n : ℕ) (hn : 3 ≤ n) (G : ℕ → F) :
    ∑ l ∈ range n, G l = G 0 + G 1 + G 2 + ∑ l ∈ range n, if 3 ≤ l then G l else 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 3 + k := ⟨n - 3, by omega⟩
  rw [Finset.sum_range_add, Finset.sum_range_add]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  simp

theorem S_zero {F : Type*} [Field F] (n : ℕ) (hn : 3 ≤ n) (h : ℕ → ℕ → F) :
    S n h 0 = h 0 1 + h 0 2 + ∑ l ∈ range n, if 3 ≤ l then h 0 l else 0 := by
  rw [S, sum_split3 n hn]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, one_ne_zero, not_false_eq_true,
    OfNat.ofNat_ne_zero, zero_add]
  congr 1
  refine sum_congr rfl fun l _ => ?_
  split_ifs with h3 h0 <;> first | omega | rfl

theorem S_one {F : Type*} [Field F] (n : ℕ) (hn : 3 ≤ n) (h : ℕ → ℕ → F) :
    S n h 1 = h 0 1 + h 1 2 + ∑ l ∈ range n, if 3 ≤ l then h 1 l else 0 := by
  rw [S, sum_split3 n hn]
  simp only [ne_eq, zero_ne_one, not_false_eq_true, ↓reduceIte, not_true_eq_false,
    OfNat.ofNat_ne_one, add_zero]
  congr 1
  refine sum_congr rfl fun l _ => ?_
  split_ifs with h3 h0 <;> first | omega | rfl | rw [min_eq_left (by omega), max_eq_right (by omega)]

theorem S_two {F : Type*} [Field F] (n : ℕ) (hn : 3 ≤ n) (h : ℕ → ℕ → F) :
    S n h 2 = h 0 2 + h 1 2 + ∑ l ∈ range n, if 3 ≤ l then h 2 l else 0 := by
  rw [S, sum_split3 n hn]
  simp only [ne_eq, OfNat.zero_ne_ofNat, not_false_eq_true, ↓reduceIte, OfNat.one_ne_ofNat,
    not_true_eq_false, add_zero]
  congr 1
  refine sum_congr rfl fun l _ => ?_
  split_ifs with h3 h0 <;> first | omega | rfl | rw [min_eq_left (by omega), max_eq_right (by omega)]

theorem S_big {F : Type*} [Field F] (n : ℕ) (hn : 3 ≤ n) (h : ℕ → ℕ → F) (a : ℕ) (ha : 3 ≤ a) :
    S n h a = h 0 a + ∑ l ∈ range n, if l ≠ 0 ∧ l ≠ a then h (min a l) (max a l) else 0 := by
  rw [S]
  have hp : ∀ l, (if l ≠ a then h (min a l) (max a l) else 0) =
      (if l = 0 then h 0 a else 0) + (if l ≠ 0 ∧ l ≠ a then h (min a l) (max a l) else 0) := by
    intro l
    by_cases h0 : l = 0
    · subst h0
      rw [ite_eq_left (by omega), ite_eq_left rfl, ite_eq_right (by omega), add_zero,
        Nat.min_zero, Nat.max_zero]
    · by_cases hla : l = a
      · rw [ite_eq_right (by omega), ite_eq_right h0, ite_eq_right (by omega), add_zero]
      · rw [ite_eq_left hla, ite_eq_right h0, ite_eq_left ⟨h0, hla⟩, zero_add]
  rw [Finset.sum_congr rfl fun l _ => hp l, Finset.sum_add_distrib, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_range.mpr (by omega))]


/-- The extension reads the coordinate `c` on the coordinate edge with index `c`. -/
theorem extend_edge (n : ℕ) (hn : 3 ≤ n) {F : Type*} [Field F] (x : Fin (n * (n - 3) / 2) → F)
    (c : Fin (n * (n - 3) / 2)) : extend n x (edge n c).1 (edge n c).2 = x c := by
  obtain ⟨h1, -, h3, h4⟩ := edge_prop hn c
  rw [E1 n x h3 h4, vv, min_eq_left h1.le, max_eq_right h1.le, edgeValue, coordAt]
  have hc : (c : ℕ) < (coordEdges n).length := by
    rw [length_coordEdges n hn]; exact c.isLt
  have hidx : (coordEdges n).idxOf ((edge n c).1, (edge n c).2) = c := by
    rw [edge, List.getD_eq_getElem _ _ hc]
    exact ((Catalogue.Properties.JordanAlgebras.nodup_upperPairs n).filter _).idxOf_getElem c hc
  rw [hidx, dite_eq_left c.isLt]

/-- Every extension has zero row sums. -/
theorem extend_rowsum (n : ℕ) (hn : 3 ≤ n) {F : Type*} [Field F] [CharZero F] {d : ℕ}
    (x : Fin d → F) (a : ℕ) : S n (extend n x) a = 0 := by
  have hP : (∑ l ∈ range n, if 3 ≤ l then extend n x 0 l else 0) = PP n x :=
    sum_congr rfl fun l _ => by split_ifs with h <;> [rw [E2 n x h]; rfl]
  have hA : ∀ t, 1 ≤ t → t ≤ 2 →
      (∑ l ∈ range n, if 3 ≤ l then extend n x t l else 0) = AA n x t := fun t ht1 ht2 =>
    sum_congr rfl fun l _ => by
      split_ifs with h <;> [rw [E1 n x ht1 (by intro e; simp only [Prod.mk.injEq] at e; omega)];
        rfl]
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ 3 ≤ a) with rfl | rfl | rfl | ha
  · rw [S_zero n hn, hP, E4, E5, ff]
    field_simp
    ring
  · rw [S_one n hn, hA 1 le_rfl (by omega), E4, E3]
    ring
  · rw [S_two n hn, hA 2 (by omega) le_rfl, E5, E3]
    ring
  · rw [S_big n hn _ a ha, E2 n x ha]
    have hs : (∑ l ∈ range n, if l ≠ 0 ∧ l ≠ a then extend n x (min a l) (max a l) else 0) =
        ∑ l ∈ range n, if l ≠ 0 ∧ l ≠ a then vv n x l a else 0 := by
      refine sum_congr rfl fun l _ => ?_
      split_ifs with h
      · rw [E1 n x (by omega) (by intro e; simp only [Prod.mk.injEq] at e; omega), vv_minmax,
          vv_comm]
      · rfl
    rw [hs, f0]
    ring


section Restrict

variable (n : ℕ) {F : Type*} [Field F]

/-- The coordinates of a weighting: its values on the coordinate edges. -/
def coordsOf (f : ℕ → ℕ → F) : Fin (n * (n - 3) / 2) → F := fun c => f (edge n c).1 (edge n c).2

theorem edgeValue_coordsOf (hn : 3 ≤ n) (f : ℕ → ℕ → F) {p q : ℕ} (h : (p, q) ∈ coordEdges n) :
    edgeValue n (coordsOf n f) p q = f p q := by
  have hi := List.idxOf_lt_length_of_mem h
  have hi' : (coordEdges n).idxOf (p, q) < n * (n - 3) / 2 := by
    rwa [length_coordEdges n hn] at hi
  rw [edgeValue, coordAt, dite_eq_left hi', coordsOf, edge, List.getD_eq_getElem _ _ hi,
    List.getElem_idxOf]

theorem vv_coordsOf (hn : 3 ≤ n) (f : ℕ → ℕ → F) {a b : ℕ} (hab : a ≠ b) (h1 : 1 ≤ min a b)
    (h2 : max a b < n) (h3 : (min a b, max a b) ≠ (1, 2)) :
    vv n (coordsOf n f) a b = f (min a b) (max a b) :=
  edgeValue_coordsOf n hn f (mem_coordEdges.mpr ⟨by omega, h2, h1, h3⟩)

/-- A weighting with zero row sums is the extension of its coordinates. -/
theorem extend_coordsOf (hn : 3 ≤ n) [CharZero F] (f : ℕ → ℕ → F) (hS : ∀ a < n, S n f a = 0)
    (i j : ℕ) (hij : i < j) (hj : j < n) : extend n (coordsOf n f) i j = f i j := by
  have hf0 : ∀ k, 3 ≤ k → k < n → f0 n (coordsOf n f) k = f 0 k := by
    intro k hk hkn
    have h := hS k hkn
    rw [S_big n hn f k hk] at h
    have hs : (∑ l ∈ range n, if l ≠ 0 ∧ l ≠ k then vv n (coordsOf n f) l k else 0) =
        ∑ l ∈ range n, if l ≠ 0 ∧ l ≠ k then f (min k l) (max k l) else 0 := by
      refine sum_congr rfl fun l hl => ?_
      rw [mem_range] at hl
      split_ifs with hl'
      · rw [vv_coordsOf n hn f (by omega) (by omega) (by omega)
          (by intro e; simp only [Prod.mk.injEq] at e; omega), min_comm, max_comm]
      · rfl
    rw [f0, hs]
    linear_combination -h
  have hA : ∀ t, 1 ≤ t → t ≤ 2 →
      AA n (coordsOf n f) t = ∑ l ∈ range n, if 3 ≤ l then f t l else 0 := by
    intro t ht1 ht2
    refine sum_congr rfl fun l hl => ?_
    rw [mem_range] at hl
    split_ifs with h3
    · rw [vv_coordsOf n hn f (by omega) (by omega) (by omega)
        (by intro e; simp only [Prod.mk.injEq] at e; omega), min_eq_left (by omega),
        max_eq_right (by omega)]
    · rfl
  have hP : PP n (coordsOf n f) = ∑ l ∈ range n, if 3 ≤ l then f 0 l else 0 := by
    refine sum_congr rfl fun l hl => ?_
    rw [mem_range] at hl
    split_ifs with h3
    · exact hf0 l h3 hl
    · rfl
  have h0 := hS 0 (by omega)
  have h1 := hS 1 (by omega)
  have h2 := hS 2 (by omega)
  rw [S_zero n hn] at h0
  rw [S_one n hn] at h1
  rw [S_two n hn] at h2
  have hff : ff n (coordsOf n f) = f 1 2 := by
    rw [ff, hP, hA 1 le_rfl (by omega), hA 2 (by omega) le_rfl]
    have h2' : (2 : F) ≠ 0 := two_ne_zero
    rw [div_eq_iff h2']
    linear_combination h0 - h1 - h2
  rcases (by omega : i = 0 ∨ 1 ≤ i) with rfl | hi
  · rcases (by omega : j = 1 ∨ j = 2 ∨ 3 ≤ j) with rfl | rfl | hj3
    · rw [E4, hff, hA 1 le_rfl (by omega)]
      linear_combination -h1
    · rw [E5, hff, hA 2 (by omega) le_rfl]
      linear_combination -h2
    · rw [E2 n _ hj3, hf0 j hj3 hj]
  · by_cases h12 : (i, j) = (1, 2)
    · simp only [Prod.mk.injEq] at h12
      obtain ⟨rfl, rfl⟩ := h12
      rw [E3, hff]
    · rw [E1 n _ hi h12, vv_coordsOf n hn f (by omega) (by omega) (by omega)
        (by rwa [min_eq_left hij.le, max_eq_right hij.le]), min_eq_left hij.le,
        max_eq_right hij.le]

end Restrict

/-- The indicator weighting of the edge `{a, b}`. -/
def ind {F : Type*} [Field F] (a b : ℕ) : ℕ → ℕ → F :=
  fun i j => if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then 1 else 0

theorem ind_minmax {F : Type*} [Field F] (a b l l' : ℕ) :
    (ind a b (min l l') (max l l') : F) = ind a b l l' := by
  rcases le_total l l' with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h]
    unfold ind
    split_ifs <;> first | rfl | (exfalso; omega)

theorem S_ind (n : ℕ) {F : Type*} [Field F] {a b : ℕ} (hab : a ≠ b) (ha : a < n) (hb : b < n)
    (l : ℕ) : S n (ind a b : ℕ → ℕ → F) l = (if l = a then 1 else 0) + (if l = b then 1 else 0) := by
  rw [S]
  have hp : ∀ l', (if l' ≠ l then (ind a b (min l l') (max l l') : F) else 0) =
      (if l = a then (if l' = b then 1 else 0) else 0) +
        (if l = b then (if l' = a then 1 else 0) else 0) := by
    intro l'
    rw [ind_minmax]
    unfold ind
    split_ifs <;> first | omega | norm_num
  rw [Finset.sum_congr rfl fun l' _ => hp l', Finset.sum_add_distrib]
  by_cases hla : l = a
  · subst hla
    simp [hab, Finset.sum_ite_eq', hb]
  · by_cases hlb : l = b
    · subst hlb
      simp [hla, Finset.sum_ite_eq', ha]
    · simp [hla, hlb]

theorem S_add (n : ℕ) {F : Type*} [Field F] (h h' : ℕ → ℕ → F) (a : ℕ) :
    S n (fun i j => h i j + h' i j) a = S n h a + S n h' a := by
  unfold S
  rw [← Finset.sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  split_ifs <;> simp

theorem S_sub (n : ℕ) {F : Type*} [Field F] (h h' : ℕ → ℕ → F) (a : ℕ) :
    S n (fun i j => h i j - h' i j) a = S n h a - S n h' a := by
  unfold S
  rw [← Finset.sum_sub_distrib]
  refine sum_congr rfl fun l _ => ?_
  split_ifs <;> simp

/-- The alternating weighting of the `4`-cycle `a b c d`. -/
def cyc {F : Type*} [Field F] (a b c d : ℕ) : ℕ → ℕ → F :=
  fun i j => ind a b i j - ind b c i j + ind c d i j - ind d a i j

theorem S_cyc (n : ℕ) {F : Type*} [Field F] {a b c d : ℕ} (hab : a ≠ b) (hbc : b ≠ c)
    (hcd : c ≠ d) (hda : d ≠ a) (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n) (l : ℕ) :
    S n (cyc a b c d : ℕ → ℕ → F) l = 0 := by
  have e : (cyc a b c d : ℕ → ℕ → F) =
      fun i j => (fun i j => (fun i j => (ind a b i j : F) - ind b c i j) i j + ind c d i j) i j -
        ind d a i j := rfl
  rw [e, S_sub, S_add, S_sub, S_ind n hab ha hb, S_ind n hbc hb hc, S_ind n hcd hc hd,
    S_ind n hda hd ha]
  ring

theorem ind_mul_ind {F : Type*} [Field F] {a b c d : ℕ}
    (h : ¬((a = c ∧ b = d) ∨ (a = d ∧ b = c))) (i j : ℕ) :
    (ind a b i j : F) * ind c d i j = 0 := by
  unfold ind
  split_ifs <;> first | (exfalso; omega) | simp

theorem ind_sq {F : Type*} [Field F] (a b i j : ℕ) : (ind a b i j : F) * ind a b i j = ind a b i j := by
  unfold ind
  split_ifs <;> simp

theorem cyc_mul {F : Type*} [Field F] {a b c d e : ℕ} (hac : a ≠ c) (had : a ≠ d)
    (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e)
    (hde : d ≠ e) (i j : ℕ) :
    (cyc a b c d i j : F) * cyc a b c e i j = ind a b i j + ind b c i j := by
  unfold cyc
  have h11 := ind_sq (F := F) a b i j
  have h22 := ind_sq (F := F) b c i j
  have h12 := ind_mul_ind (F := F) (a := a) (b := b) (c := b) (d := c) (by omega) i j
  have h15 := ind_mul_ind (F := F) (a := a) (b := b) (c := c) (d := e) (by omega) i j
  have h16 := ind_mul_ind (F := F) (a := a) (b := b) (c := e) (d := a) (by omega) i j
  have h25 := ind_mul_ind (F := F) (a := b) (b := c) (c := c) (d := e) (by omega) i j
  have h26 := ind_mul_ind (F := F) (a := b) (b := c) (c := e) (d := a) (by omega) i j
  have h31 := ind_mul_ind (F := F) (a := c) (b := d) (c := a) (d := b) (by omega) i j
  have h32 := ind_mul_ind (F := F) (a := c) (b := d) (c := b) (d := c) (by omega) i j
  have h35 := ind_mul_ind (F := F) (a := c) (b := d) (c := c) (d := e) (by omega) i j
  have h36 := ind_mul_ind (F := F) (a := c) (b := d) (c := e) (d := a) (by omega) i j
  have h41 := ind_mul_ind (F := F) (a := d) (b := a) (c := a) (d := b) (by omega) i j
  have h42 := ind_mul_ind (F := F) (a := d) (b := a) (c := b) (d := c) (by omega) i j
  have h45 := ind_mul_ind (F := F) (a := d) (b := a) (c := c) (d := e) (by omega) i j
  have h46 := ind_mul_ind (F := F) (a := d) (b := a) (c := e) (d := a) (by omega) i j
  linear_combination h11 + h22 - 2 * h12 + h15 - h16 - h25 + h26 + h31 - h32 + h35 - h36 - h41 +
    h42 - h45 + h46

theorem ind_two {F : Type*} [Field F] {p q c : ℕ} (hpq : p ≠ q) (hpc : p ≠ c) (hqc : q ≠ c)
    (i j : ℕ) : 2 * (ind p q i j : F) = 1 * (ind c p i j + ind p q i j) +
      1 * (ind p q i j + ind q c i j) + (-1) * (ind p c i j + ind c q i j) := by
  unfold ind
  split_ifs <;> first | omega | norm_num


/-- The Norton product in coordinates is the projection of the entrywise product of the
extensions. -/
theorem eval_eq (n : ℕ) {F : Type*} [Field F] [CharZero F] (x y : Fin (n * (n - 3) / 2) → F)
    (c : Fin (n * (n - 3) / 2)) :
    (NortonAlgebrasJohnsonGraphs.tensor n F).eval x y c =
      proj n (fun i j => extend n x i j * extend n y i j) (edge n c).1 (edge n c).2 := by
  have hfun : (fun i j => extend n x i j * extend n y i j) = fun i j =>
      ∑ k ∈ (univ ×ˢ univ : Finset (Fin (n * (n - 3) / 2) × Fin (n * (n - 3) / 2))),
        (x k.1 * y k.2) * (extend n (Pi.single k.1 (1 : F)) i j *
          extend n (Pi.single k.2 (1 : F)) i j) := by
    funext i j
    rw [extend_sum n x, extend_sum n y, Finset.sum_mul_sum, Finset.sum_product]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  rw [hfun, proj_lin, Finset.sum_product]
  simp only [Tensor.eval]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp only [NortonAlgebrasJohnsonGraphs.tensor, edge]
  ring

/-- The rows of the third flattening are linearly independent: a linear form on the coordinates
that vanishes on every product vanishes. -/
theorem rows_independent (n : ℕ) (hn : 5 ≤ n) {F : Type*} [Field F] [CharZero F]
    (g : Fin (n * (n - 3) / 2) → F)
    (hg : ∀ a b, ∑ c, g c * NortonAlgebrasJohnsonGraphs.tensor n F a b c = 0) (k) : g k = 0 := by
  have hn3 : 3 ≤ n := by omega
  let L : (ℕ → ℕ → F) → F := fun h => ∑ c, g c * proj n h (edge n c).1 (edge n c).2
  have hL_congr : ∀ h h' : ℕ → ℕ → F, (∀ p q, p < q → q < n → h p q = h' p q) → L h = L h' := by
    intro h h' hh
    refine sum_congr rfl fun c _ => ?_
    obtain ⟨h1, h2, -, -⟩ := edge_prop hn3 c
    rw [proj_congr n h h' hh _ _ h1 h2]
  have hL_lin : ∀ {ι : Type} (K : Finset ι) (w : ι → F) (H : ι → ℕ → ℕ → F),
      L (fun i j => ∑ t ∈ K, w t * H t i j) = ∑ t ∈ K, w t * L (H t) := by
    intro ι K w H
    simp only [L, proj_lin, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun t _ => sum_congr rfl fun c _ => by ring
  have hEE : ∀ x y : Fin (n * (n - 3) / 2) → F,
      L (fun i j => extend n x i j * extend n y i j) = 0 := by
    intro x y
    simp only [L, ← eval_eq]
    simp only [Tensor.eval, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    have := hg a b
    calc ∑ c, g c * (NortonAlgebrasJohnsonGraphs.tensor n F a b c * x a * y b)
        = (x a * y b) * ∑ c, g c * NortonAlgebrasJohnsonGraphs.tensor n F a b c := by
          rw [Finset.mul_sum]; exact sum_congr rfl fun c _ => by ring
      _ = 0 := by rw [this, mul_zero]
  have hVV : ∀ w₁ w₂ : ℕ → ℕ → F, (∀ a < n, S n w₁ a = 0) → (∀ a < n, S n w₂ a = 0) →
      L (fun i j => w₁ i j * w₂ i j) = 0 := by
    intro w₁ w₂ h₁ h₂
    rw [hL_congr _ (fun i j => extend n (coordsOf n w₁) i j * extend n (coordsOf n w₂) i j)
      (fun p q hpq hq => by
        rw [extend_coordsOf n hn3 w₁ h₁ p q hpq hq, extend_coordsOf n hn3 w₂ h₂ p q hpq hq])]
    exact hEE _ _
  have hpath : ∀ a b c, a < n → b < n → c < n → a ≠ b → a ≠ c → b ≠ c →
      L (fun i j => ind a b i j + ind b c i j) = 0 := by
    intro a b c ha hb hc hab hac hbc
    have hcard : 1 < ((range n) \ {a, b, c}).card := by
      have h1 := Finset.le_card_sdiff {a, b, c} (range n)
      have h2 : ({a, b, c} : Finset ℕ).card ≤ 3 := Finset.card_le_three
      rw [card_range] at h1
      omega
    obtain ⟨d, hd, e, he, hde⟩ := Finset.one_lt_card.mp hcard
    simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton,
      not_or] at hd he
    rw [hL_congr _ (fun i j => cyc a b c d i j * cyc a b c e i j) (fun p q _ _ => by
      rw [cyc_mul (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) hde])]
    exact hVV _ _ (fun l _ => S_cyc n hab hbc (by omega) (by omega) ha hb hc hd.1 l)
      (fun l _ => S_cyc n hab hbc (by omega) (by omega) ha hb hc he.1 l)
  have hind : ∀ p q, p < q → q < n → L (ind p q) = 0 := by
    intro p q hpq hq
    have hcard : 0 < ((range n) \ {p, q}).card := by
      have h1 := Finset.le_card_sdiff {p, q} (range n)
      have h2 : ({p, q} : Finset ℕ).card ≤ 2 := Finset.card_le_two
      rw [card_range] at h1
      omega
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hcard
    simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton,
      not_or] at hc
    have h2 : (2 : F) * L (ind p q) = 0 := by
      have e1 : (2 : F) * L (ind p q) = L (fun i j => ∑ t ∈ ({0} : Finset ℕ), (2 : F) * ind p q i j) := by
        rw [hL_lin {0} (fun _ => (2 : F)) (fun _ => ind p q)]
        simp
      rw [e1]
      rw [hL_congr _ (fun i j => ∑ t : Fin 3, ![(1 : F), 1, -1] t *
          ![fun i j => (ind c p i j : F) + ind p q i j, fun i j => ind p q i j + ind q c i j,
            fun i j => ind p c i j + ind c q i j] t i j) (fun i j _ _ => by
          simp only [Finset.sum_singleton, Fin.sum_univ_three, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          exact ind_two (by omega) (by omega) (by omega) i j)]
      rw [hL_lin, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [hpath c p q (by omega) (by omega) hq (by omega) (by omega) (by omega),
        hpath p q c (by omega) hq (by omega) (by omega) (by omega) (by omega),
        hpath p c q (by omega) (by omega) hq (by omega) (by omega) (by omega)]
      ring
    have h2' : (2 : F) ≠ 0 := two_ne_zero
    exact (mul_eq_zero.mp h2).resolve_left h2'
  have hall : ∀ h : ℕ → ℕ → F, L h = 0 := by
    intro h
    let E := (Catalogue.upperPairs n).toFinset
    rw [hL_congr h (fun i j => ∑ t ∈ E, h t.1 t.2 * ind t.1 t.2 i j) (fun p q hpq hq => by
      rw [Finset.sum_eq_single (p, q)]
      · simp [ind]
      · intro t ht htn
        have ht' := Catalogue.Properties.JordanAlgebras.lt_of_mem_upperPairs
          (List.mem_toFinset.mp ht)
        have hne : ¬((p = t.1 ∧ q = t.2) ∨ (p = t.2 ∧ q = t.1)) := by
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact htn (Prod.ext h1.symm h2.symm)
          · omega
        rw [show (ind t.1 t.2 p q : F) = 0 from by unfold ind; exact ite_eq_right hne, mul_zero]
      · intro hm
        exact absurd (List.mem_toFinset.mpr
          (Catalogue.Properties.JordanAlgebras.mem_upperPairs.mpr ⟨hpq, hq⟩)) hm)]
    rw [hL_lin]
    refine Finset.sum_eq_zero fun t ht => ?_
    have ht' := Catalogue.Properties.JordanAlgebras.lt_of_mem_upperPairs (List.mem_toFinset.mp ht)
    rw [hind t.1 t.2 ht'.1 ht'.2, mul_zero]
  have hk := hall (extend n (Pi.single k (1 : F)))
  simp only [L] at hk
  rw [Finset.sum_eq_single k] at hk
  · obtain ⟨h1, h2, -, -⟩ := edge_prop hn3 k
    rw [proj_fix n _ (fun a _ => extend_rowsum n hn3 _ a) _ _ (by omega) h2, extend_edge n hn3]
      at hk
    simpa using hk
  · intro c _ hck
    obtain ⟨h1, h2, -, -⟩ := edge_prop hn3 c
    rw [proj_fix n _ (fun a _ => extend_rowsum n hn3 _ a) _ _ (by omega) h2, extend_edge n hn3,
      Pi.single_eq_of_ne hck, mul_zero]
  · simp


theorem cast_D (n : ℕ) (hn : 3 ≤ n) :
    ((n * (n - 3) / 2 : ℕ) : ℚ) = (n : ℚ) * ((n : ℚ) - 3) / 2 := by
  have he : Even (n * (n - 3)) := by
    rcases Nat.even_or_odd n with h | h
    · exact h.mul_right _
    · exact (Nat.Odd.sub_odd h (by decide : Odd 3)).mul_left _
  rw [Nat.cast_div he.two_dvd (by norm_num), Nat.cast_mul, Nat.cast_sub hn]
  push_cast
  ring

/-- The `n(n-3)/2` coordinates of the Norton product are linearly independent polynomials. -/
theorem bilin_li (n : ℕ) (hn : 5 ≤ n) (F : Type*) [Field F] [CharZero F] :
    LinearIndependent F fun c : Fin (n * (n - 3) / 2) =>
      (NortonAlgebrasJohnsonGraphs.tensor n F).bilinearPolynomial (id c) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  apply rows_independent n hn g
  intro a b
  have he := congrArg
    (MvPolynomial.aeval (Fin.append (Pi.single a (1 : F)) (Pi.single b (1 : F)))) hg
  simp only [map_sum, map_smul, Tensor.aeval_bilinearPolynomial, map_zero, id] at he
  simpa [Tensor.eval, Pi.single_apply] using he

theorem main (n : ℕ) [CharZero ℂ] (h_n : 5 ≤ n) :
    (((n : ℚ) * ((n : ℚ) - (3 : ℚ))) / (2 : ℚ)) ≤ ((OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomialsIn (Catalogue.NortonAlgebrasJohnsonGraphs.basis n ℂ) (Catalogue.NortonAlgebrasJohnsonGraphs.basis n ℂ) (Catalogue.NortonAlgebrasJohnsonGraphs.basis n ℂ) (Catalogue.nortonJohnsonProduct n ℂ)) : ℕ) : ℚ) := by
  have e : OpenTanuki.coordinatePolynomialsIn (Catalogue.NortonAlgebrasJohnsonGraphs.basis n ℂ) (Catalogue.NortonAlgebrasJohnsonGraphs.basis n ℂ) (Catalogue.NortonAlgebrasJohnsonGraphs.basis n ℂ) (Catalogue.nortonJohnsonProduct n ℂ) =
      (NortonAlgebrasJohnsonGraphs.tensor n ℂ).bilinearPolynomial := by
    rw [← StructAlg.structureTensor_basis (T := NortonAlgebrasJohnsonGraphs.tensor n ℂ)]
    rfl
  rw [e, ← cast_D n (by omega)]
  exact_mod_cast Tensor.le_totalComplexity_of_linearIndependent _ id (bilin_li n h_n ℂ)

end NortonAlgebrasJohnsonGraphs.R004448