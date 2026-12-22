import OpenTanuki.Standard.AsymptoticSum
import OpenTanuki.Border.Transform

/-! An induced matching among the nonzero blocks of a partitioned tensor
gives a restriction to a direct sum. Applying the asymptotic sum inequality
gives an exponent bound when the chosen blocks are matrix multiplications. -/

namespace OpenTanuki

variable {F : Type*} [Field F] {a b c a' b' c' r : ℕ}

theorem BorderRankLE.reindex {T : Tensor a b c F} (h : BorderRankLE T r) (f : Fin a' → Fin a)
    (g : Fin b' → Fin b) (l : Fin c' → Fin c) : BorderRankLE (T.reindex f g l) r := by
  let P : Matrix (Fin a') (Fin a) F := fun i j => if j = f i then 1 else 0
  let Q : Matrix (Fin b') (Fin b) F := fun i j => if j = g i then 1 else 0
  let S : Matrix (Fin c') (Fin c) F := fun i j => if j = l i then 1 else 0
  have he : T.reindex f g l = T.transform P Q S := by
    funext i j o
    change T (f i) (g j) (l o) = ∑ x : Fin a, (if x = f i then 1 else 0) *
      ∑ y : Fin b, (if y = g j then 1 else 0) * ∑ z : Fin c, (if z = l o then 1 else 0) * T x y z
    simp [ite_mul]
  rw [he]
  exact h.transform P Q S

theorem HasPolynomialDegeneration.kronPow {T : Tensor a b c F} (h : HasPolynomialDegeneration T r)
    (N : ℕ) : HasPolynomialDegeneration (T.kronPow N) (r ^ N) := by
  induction N with
  | zero => exact HasPolynomialDegeneration.of_decomposition (Decomposition.unit 1)
  | succ N ih => exact ih.kron h

/-- An induced matching has distinct vertices in each mode, and its vertices induce exactly
the matched triples in the support. -/
def IsInducedMatching {ι X Y Z : Type*} (support : X → Y → Z → Prop)
    (x : ι → X) (y : ι → Y) (z : ι → Z) : Prop :=
  Function.Injective x ∧ Function.Injective y ∧ Function.Injective z ∧
    ∀ i j l, support (x i) (y j) (z l) ↔ j = i ∧ l = i

namespace Tensor

/-- An induced matching of blocks gives a coordinate restriction to their direct sum. -/
theorem reindex_directSumFamily_of_inducedMatching {ι X Y Z : Type*} [Fintype ι]
    {m n k : ι → ℕ} (T : Tensor a b c F) (U : ∀ i, Tensor (m i) (n i) (k i) F)
    (x₀ : Fin a → X) (y₀ : Fin b → Y) (z₀ : Fin c → Z)
    (support : X → Y → Z → Prop)
    (hs : ∀ i j l, T i j l ≠ 0 → support (x₀ i) (y₀ j) (z₀ l))
    (x : ι → X) (y : ι → Y) (z : ι → Z) (hmatch : IsInducedMatching support x y z)
    (f : ∀ i, Fin (m i) → Fin a) (g : ∀ i, Fin (n i) → Fin b) (l : ∀ i, Fin (k i) → Fin c)
    (hf : ∀ i j, x₀ (f i j) = x i) (hg : ∀ i j, y₀ (g i j) = y i) (hl : ∀ i j, z₀ (l i j) = z i)
    (hU : ∀ i, T.reindex (f i) (g i) (l i) = U i) :
    ∃ f' g' l', T.reindex f' g' l' = directSumFamily U := by
  let modeMap {dim : ℕ} (d : ι → ℕ) (g : ∀ i, Fin (d i) → Fin dim) (v : Fin (∑ i, d i)) :=
    let w := (familyIndex d).symm v
    g w.1 w.2
  have hmode {dim : ℕ} (d : ι → ℕ) (g : ∀ i, Fin (d i) → Fin dim)
      (u : ι) (i : Fin (d u)) : modeMap d g (familyIndex d ⟨u, i⟩) = g u i :=
    congrArg (fun w : Σ i, Fin (d i) => g w.1 w.2) ((familyIndex d).symm_apply_apply ⟨u, i⟩)
  refine ⟨modeMap m f, modeMap n g, modeMap k l, ?_⟩
  funext i j o
  obtain ⟨⟨u, i⟩, rfl⟩ := (familyIndex m).surjective i
  obtain ⟨⟨v, j⟩, rfl⟩ := (familyIndex n).surjective j
  obtain ⟨⟨w, o⟩, rfl⟩ := (familyIndex k).surjective o
  simp only [reindex, hmode]
  by_cases h : v = u ∧ w = u
  · obtain ⟨hv, hw⟩ := h
    subst v
    subst w
    rw [directSumFamily_apply]
    exact congrFun (congrFun (congrFun (hU u) i) j) o
  · rw [directSumFamily_apply_eq_zero U _ _ _ h]
    by_contra hn
    have ht := hs _ _ _ hn
    rw [hf, hg, hl] at ht
    exact h ((hmatch.2.2.2 u v w).1 ht)

end Tensor

/-- The laser method bounds the sum of the contributions of the matrix multiplication
blocks picked by an induced matching by the border rank of the ambient tensor. -/
theorem BorderRankLE.laser_of_inducedMatching {ι X Y Z : Type*} [Fintype ι]
    {m n p : ι → ℕ} {T : Tensor a b c F} (h : BorderRankLE T r)
    (hm : ∀ i, 0 < m i) (hn : ∀ i, 0 < n i) (hp : ∀ i, 0 < p i)
    (x₀ : Fin a → X) (y₀ : Fin b → Y) (z₀ : Fin c → Z)
    (support : X → Y → Z → Prop)
    (hs : ∀ i j l, T i j l ≠ 0 → support (x₀ i) (y₀ j) (z₀ l))
    (x : ι → X) (y : ι → Y) (z : ι → Z) (hmatch : IsInducedMatching support x y z)
    (f : ∀ i, Fin (m i * n i) → Fin a) (g : ∀ i, Fin (n i * p i) → Fin b)
    (l : ∀ i, Fin (m i * p i) → Fin c)
    (hf : ∀ i j, x₀ (f i j) = x i) (hg : ∀ i j, y₀ (g i j) = y i) (hl : ∀ i j, z₀ (l i j) = z i)
    (hU : ∀ i, T.reindex (f i) (g i) (l i) = Tensor.matMul (m i) (n i) (p i)) :
    (∑ i, ((m i * n i * p i : ℕ) : ℝ) ^ (matMulExponent F / 3)) ≤ r := by
  obtain ⟨f', g', l', he⟩ := T.reindex_directSumFamily_of_inducedMatching _ x₀ y₀ z₀
    support hs x y z hmatch f g l hf hg hl hU
  have hr := h.reindex f' g' l'
  rw [he] at hr
  exact BorderRankLE.asymptoticSum hm hn hp hr

end OpenTanuki
