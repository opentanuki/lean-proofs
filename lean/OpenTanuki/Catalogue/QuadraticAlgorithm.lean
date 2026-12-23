import OpenTanuki.Catalogue.ProgramBuilder
import OpenTanuki.Complexity.Division

/-! Quadratic algorithms. A quadratic algorithm with `r` products for a family of polynomials
chooses linear forms `a t` and `b t` in the variables for `t < r` and writes every member of the
family as a linear combination of the products `a t * b t`. Linear operations are free, and the
cost is the number of products. A quadratic algorithm gives a division-free program, and hence a
program with divisions, with the same number of products.

Winograd's commutative algorithm multiplies an `m × 2h` matrix by a `2h × p` matrix with
`(m p + m + p) h` products over every commutative ring. Waksman's variant uses
`(m p + m + p - 1) h` products when `2` is invertible. -/

namespace OpenTanuki.StraightLine

open MvPolynomial Finset

variable {F : Type*} [CommRing F] {n d : ℕ}

/-- Some quadratic algorithm with `r` products of linear forms computes `f`. -/
def QuadraticWithin (f : Fin d → MvPolynomial (Fin n) F) (r : ℕ) : Prop :=
  ∃ a b : Fin r → MvPolynomial (Fin n) F, (∀ t, (a t).IsHomogeneous 1) ∧
    (∀ t, (b t).IsHomogeneous 1) ∧
    ∀ k, f k ∈ Submodule.span F (Set.range fun t => a t * b t)

/-- The least number of products in a quadratic algorithm that computes `f`. -/
noncomputable def quadraticComplexity (f : Fin d → MvPolynomial (Fin n) F) : ℕ :=
  sInf {r | QuadraticWithin f r}

/-- A quadratic algorithm may index its products by any finite type with at most `r`
elements. -/
theorem quadraticWithin_of_fintype {ι : Type*} [Fintype ι] {f : Fin d → MvPolynomial (Fin n) F}
    {r : ℕ} (hr : Fintype.card ι ≤ r) (a b : ι → MvPolynomial (Fin n) F)
    (ha : ∀ t, (a t).IsHomogeneous 1) (hb : ∀ t, (b t).IsHomogeneous 1)
    (hf : ∀ k, f k ∈ Submodule.span F (Set.range fun t => a t * b t)) :
    QuadraticWithin f r := by
  classical
  let e := Fintype.equivFin ι
  let a' : Fin r → MvPolynomial (Fin n) F := fun t =>
    if h : (t : ℕ) < Fintype.card ι then a (e.symm ⟨t, h⟩) else 0
  let b' : Fin r → MvPolynomial (Fin n) F := fun t =>
    if h : (t : ℕ) < Fintype.card ι then b (e.symm ⟨t, h⟩) else 0
  refine ⟨a', b', fun t => ?_, fun t => ?_, fun k => ?_⟩
  · simp only [a']
    split_ifs
    exacts [ha _, isHomogeneous_zero _ _ 1]
  · simp only [b']
    split_ifs
    exacts [hb _, isHomogeneous_zero _ _ 1]
  · refine Submodule.span_mono ?_ (hf k)
    rintro _ ⟨t, rfl⟩
    refine ⟨⟨e t, (e t).2.trans_le hr⟩, ?_⟩
    simp [a', b']

theorem quadraticComplexity_le {f : Fin d → MvPolynomial (Fin n) F} {r : ℕ}
    (h : QuadraticWithin f r) : quadraticComplexity f ≤ r :=
  Nat.sInf_le h

/-- A quadratic algorithm with `r` products gives a division-free program with `r`
products. -/
theorem QuadraticWithin.computableWithin {f : Fin d → MvPolynomial (Fin n) F} {r : ℕ}
    (h : QuadraticWithin f r) : ComputableWithin Costs.multiplicative f r := by
  classical
  obtain ⟨a, b, ha, hb, hf⟩ := h
  let P : Program F n n := .input
  have hspan : Submodule.span F (Set.range (X : Fin n → MvPolynomial (Fin n) F)) ≤
      P.valueSpan := le_rfl
  have hlin (g : MvPolynomial (Fin n) F) (hg : g.IsHomogeneous 1) : g ∈ P.valueSpan := by
    apply hspan
    rw [← homogeneousSubmodule_one_eq_span_X]
    exact hg
  obtain ⟨l, Q, hc, -, hprod⟩ := Program.exists_products univ P a b
    (fun t _ => hlin _ (ha t)) (fun t _ => hlin _ (hb t))
  have houtput (k : Fin d) : f k ∈ Q.valueSpan := by
    refine Submodule.span_le.mpr ?_ (hf k)
    rintro _ ⟨t, rfl⟩
    exact hprod t (Finset.mem_univ t)
  obtain ⟨l', S, outs, hS, hcomp⟩ := Q.exists_append_outputs f houtput
  refine ⟨l', Q.append S, outs, hcomp, ?_⟩
  rw [Program.cost_append, hS, Nat.add_zero]
  simpa only [P, Program.cost, Finset.card_univ, Fintype.card_fin, Nat.zero_add] using hc

/-- A quadratic algorithm with `r` products gives a program with divisions with `r` products
and no divisions. -/
theorem QuadraticWithin.divisionComplexity_le {K : Type*} [Field K]
    {f : Fin d → MvPolynomial (Fin n) K} {r : ℕ} (h : QuadraticWithin f r) :
    Division.complexity Division.Costs.multiplicative
      (fun k => algebraMap (MvPolynomial (Fin n) K) (Division.RatFun n K) (f k)) ≤ r := by
  obtain ⟨m, P, outs, hP, hc⟩ := h.computableWithin
  refine (Division.complexity_le_cost (Division.Program.Computes.ofStraightLine hP)).trans ?_
  rw [Division.Program.cost_ofStraightLine]
  exact hc

section MatMul

variable {m h p : ℕ}

/-- The entries of the first matrix of `⟨m, n, p⟩` as variables. -/
private noncomputable abbrev xv (m n p : ℕ) (i : Fin m) (j : Fin n) :
    MvPolynomial (Fin (m * n + n * p)) F :=
  X (Fin.castAdd (n * p) (finProdFinEquiv (i, j)))

/-- The entries of the second matrix of `⟨m, n, p⟩` as variables. -/
private noncomputable abbrev yv (m n p : ℕ) (j : Fin n) (k : Fin p) :
    MvPolynomial (Fin (m * n + n * p)) F :=
  X (Fin.natAdd (m * n) (finProdFinEquiv (j, k)))

private theorem matMul_pairs (i : Fin m) (k : Fin p) :
    (Tensor.matMul m (h * 2) p : Tensor _ _ _ F).bilinearPolynomial (finProdFinEquiv (i, k)) =
      ∑ j : Fin h, (xv m (h * 2) p i (finProdFinEquiv (j, 0)) *
          yv m (h * 2) p (finProdFinEquiv (j, 0)) k +
        xv m (h * 2) p i (finProdFinEquiv (j, 1)) * yv m (h * 2) p (finProdFinEquiv (j, 1)) k) := by
  rw [matMul_bilinearPolynomial, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]

private theorem isHomogeneous_xv (i : Fin m) (j : Fin n) :
    (xv (F := F) m n p i j).IsHomogeneous 1 :=
  isHomogeneous_X F _

private theorem isHomogeneous_yv (j : Fin n) (k : Fin p) :
    (yv (F := F) m n p j k).IsHomogeneous 1 :=
  isHomogeneous_X F _

/-- Winograd's commutative algorithm: `⟨m, 2h, p⟩` has a quadratic algorithm with
`(m p + m + p) h` products over every commutative ring. -/
theorem quadraticWithin_matMul_winograd (m h p : ℕ) :
    QuadraticWithin (Tensor.matMul m (h * 2) p : Tensor _ _ _ F).bilinearPolynomial
      ((m * p + m + p) * h) := by
  classical
  let x := xv (F := F) m (h * 2) p
  let y := yv (F := F) m (h * 2) p
  let u : Fin h → Fin 2 → Fin (h * 2) := fun j e => finProdFinEquiv (j, e)
  let a : (Fin m × Fin p ⊕ Fin m ⊕ Fin p) × Fin h → MvPolynomial _ F := fun q =>
    match q with
    | (.inl (i, k), j) => x i (u j 0) + y (u j 1) k
    | (.inr (.inl i), j) => x i (u j 0)
    | (.inr (.inr k), j) => y (u j 0) k
  let b : (Fin m × Fin p ⊕ Fin m ⊕ Fin p) × Fin h → MvPolynomial _ F := fun q =>
    match q with
    | (.inl (i, k), j) => x i (u j 1) + y (u j 0) k
    | (.inr (.inl i), j) => x i (u j 1)
    | (.inr (.inr k), j) => y (u j 1) k
  refine quadraticWithin_of_fintype (le_of_eq ?_) a b ?_ ?_ ?_
  · simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    ring
  · rintro ⟨(⟨i, k⟩ | i | k), j⟩
    · exact (isHomogeneous_xv _ _).add (isHomogeneous_yv _ _)
    · exact isHomogeneous_xv _ _
    · exact isHomogeneous_yv _ _
  · rintro ⟨(⟨i, k⟩ | i | k), j⟩
    · exact (isHomogeneous_xv _ _).add (isHomogeneous_yv _ _)
    · exact isHomogeneous_xv _ _
    · exact isHomogeneous_yv _ _
  · intro o
    obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective o
    have he : (Tensor.matMul m (h * 2) p : Tensor _ _ _ F).bilinearPolynomial
        (finProdFinEquiv (i, k)) = ∑ j, (a (.inl (i, k), j) * b (.inl (i, k), j) -
          a (.inr (.inl i), j) * b (.inr (.inl i), j) -
          a (.inr (.inr k), j) * b (.inr (.inr k), j)) := by
      rw [matMul_pairs]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [a, b, x, y, u]
      ring
    rw [he]
    exact Submodule.sum_mem _ fun j _ => Submodule.sub_mem _ (Submodule.sub_mem _
      (Submodule.subset_span ⟨(.inl (i, k), j), rfl⟩)
      (Submodule.subset_span ⟨(.inr (.inl i), j), rfl⟩))
      (Submodule.subset_span ⟨(.inr (.inr k), j), rfl⟩)

/-- Waksman's commutative algorithm: when `2` is invertible, `⟨m + 1, 2h, p + 1⟩` has a
quadratic algorithm with `((m + 1) (p + 1) + (p + 1) + m) h` products. -/
theorem quadraticWithin_matMul_waksman [Invertible (2 : F)] (m h p : ℕ) :
    QuadraticWithin (Tensor.matMul (m + 1) (h * 2) (p + 1) : Tensor _ _ _ F).bilinearPolynomial
      (((m + 1) * (p + 1) + (p + 1) + m) * h) := by
  classical
  let x := xv (F := F) (m + 1) (h * 2) (p + 1)
  let y := yv (F := F) (m + 1) (h * 2) (p + 1)
  let u : Fin h → Fin 2 → Fin (h * 2) := fun j e => finProdFinEquiv (j, e)
  let pp : Fin h → Fin (m + 1) → Fin (p + 1) → MvPolynomial _ F := fun j i k =>
    (x i (u j 0) + y (u j 1) k) * (x i (u j 1) + y (u j 0) k)
  let pm : Fin h → Fin (m + 1) → Fin (p + 1) → MvPolynomial _ F := fun j i k =>
    (x i (u j 0) - y (u j 1) k) * (x i (u j 1) - y (u j 0) k)
  let a : (Fin (m + 1) × Fin (p + 1) ⊕ Fin (p + 1) ⊕ Fin m) × Fin h → MvPolynomial _ F :=
    fun q => match q with
    | (.inl (i, k), j) => x i (u j 0) + y (u j 1) k
    | (.inr (.inl k), j) => x 0 (u j 0) - y (u j 1) k
    | (.inr (.inr i), j) => x i.succ (u j 0) - y (u j 1) 0
  let b : (Fin (m + 1) × Fin (p + 1) ⊕ Fin (p + 1) ⊕ Fin m) × Fin h → MvPolynomial _ F :=
    fun q => match q with
    | (.inl (i, k), j) => x i (u j 1) + y (u j 0) k
    | (.inr (.inl k), j) => x 0 (u j 1) - y (u j 0) k
    | (.inr (.inr i), j) => x i.succ (u j 1) - y (u j 0) 0
  let V := Submodule.span F (Set.range fun t => a t * b t)
  have hpp (j : Fin h) (i : Fin (m + 1)) (k : Fin (p + 1)) : pp j i k ∈ V :=
    Submodule.subset_span ⟨(.inl (i, k), j), rfl⟩
  have hpm0 (j : Fin h) (k : Fin (p + 1)) : pm j 0 k ∈ V :=
    Submodule.subset_span ⟨(.inr (.inl k), j), rfl⟩
  have hpm1 (j : Fin h) (i : Fin (m + 1)) : pm j i 0 ∈ V := by
    induction i using Fin.cases with
    | zero => exact hpm0 j 0
    | succ i => exact Submodule.subset_span ⟨(.inr (.inr i), j), rfl⟩
  have h2 : (C (⅟2 : F) : MvPolynomial (Fin ((m + 1) * (h * 2) + h * 2 * (p + 1))) F) * 2 = 1 := by
    rw [← map_ofNat C 2, ← C_mul, invOf_mul_self, C_1]
  refine quadraticWithin_of_fintype (le_of_eq ?_) a b ?_ ?_ ?_
  · simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    ring
  · rintro ⟨(⟨i, k⟩ | k | i), j⟩
    · exact (isHomogeneous_xv _ _).add (isHomogeneous_yv _ _)
    · exact (isHomogeneous_xv _ _).sub (isHomogeneous_yv _ _)
    · exact (isHomogeneous_xv _ _).sub (isHomogeneous_yv _ _)
  · rintro ⟨(⟨i, k⟩ | k | i), j⟩
    · exact (isHomogeneous_xv _ _).add (isHomogeneous_yv _ _)
    · exact (isHomogeneous_xv _ _).sub (isHomogeneous_yv _ _)
    · exact (isHomogeneous_xv _ _).sub (isHomogeneous_yv _ _)
  · intro o
    obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective o
    have he : (Tensor.matMul (m + 1) (h * 2) (p + 1) : Tensor _ _ _ F).bilinearPolynomial
        (finProdFinEquiv (i, k)) = ∑ j, (pp j i k - (⅟2 : F) • (pp j i 0 + pm j i 0) -
          (⅟2 : F) • (pp j 0 k + pm j 0 k) + (⅟2 : F) • (pp j 0 0 + pm j 0 0)) := by
      rw [matMul_pairs]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [smul_eq_C_mul, pp, pm, x, y, u]
      linear_combination (xv (F := F) (m + 1) (h * 2) (p + 1) i (finProdFinEquiv (j, 0)) *
          xv (F := F) (m + 1) (h * 2) (p + 1) i (finProdFinEquiv (j, 1)) +
        yv (F := F) (m + 1) (h * 2) (p + 1) (finProdFinEquiv (j, 0)) k *
          yv (F := F) (m + 1) (h * 2) (p + 1) (finProdFinEquiv (j, 1)) k) * h2
    rw [he]
    exact Submodule.sum_mem _ fun j _ => Submodule.add_mem _
      (Submodule.sub_mem _ (Submodule.sub_mem _ (hpp j i k)
        (Submodule.smul_mem _ _ (Submodule.add_mem _ (hpp j i 0) (hpm1 j i))))
        (Submodule.smul_mem _ _ (Submodule.add_mem _ (hpp j 0 k) (hpm0 j k))))
      (Submodule.smul_mem _ _ (Submodule.add_mem _ (hpp j 0 0) (hpm0 j 0)))

/-- Winograd's bound: over every commutative ring, `⟨m, n, p⟩` with `n` even has a quadratic
algorithm with `(m p + m + p) n / 2` products. -/
theorem quadraticComplexity_matMul_winograd_le (F : Type*) [CommRing F] (m n p c : ℕ)
    (hn : n % 2 = 0) (hc : (m * p + m + p) * (n / 2) ≤ c) :
    quadraticComplexity (Tensor.matMul m n p : Tensor _ _ _ F).bilinearPolynomial ≤ c := by
  obtain ⟨h, rfl⟩ : ∃ h, n = h * 2 := ⟨n / 2, by omega⟩
  rw [Nat.mul_div_cancel h two_pos] at hc
  exact (quadraticComplexity_le (quadraticWithin_matMul_winograd m h p)).trans hc

/-- Waksman's bound: when `2` is invertible, `⟨m, n, p⟩` with `n` even and `m, p ≥ 1` has a
quadratic algorithm with `(m p + m + p - 1) n / 2` products. -/
theorem quadraticComplexity_matMul_waksman_le (F : Type*) [CommRing F] [Invertible (2 : F)]
    (m n p c : ℕ) (hm : 0 < m) (hp : 0 < p) (hn : n % 2 = 0)
    (hc : (m * p + m + p - 1) * (n / 2) ≤ c) :
    quadraticComplexity (Tensor.matMul m n p : Tensor _ _ _ F).bilinearPolynomial ≤ c := by
  obtain ⟨h, rfl⟩ : ∃ h, n = h * 2 := ⟨n / 2, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨p, rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  rw [Nat.mul_div_cancel h two_pos] at hc
  have he : (m + 1) * (p + 1) + (m + 1) + (p + 1) - 1 = (m + 1) * (p + 1) + (p + 1) + m := by
    generalize (m + 1) * (p + 1) = t
    omega
  rw [he] at hc
  exact (quadraticComplexity_le (quadraticWithin_matMul_waksman m h p)).trans hc

/-- Over every field, Winograd's algorithm gives a program with divisions for `⟨m, n, p⟩` with `n`
even and `(m p + m + p) n / 2` products and no divisions. -/
theorem divisionComplexity_matMul_winograd_le (K : Type*) [Field K] (m n p c : ℕ)
    (hn : n % 2 = 0) (hc : (m * p + m + p) * (n / 2) ≤ c) :
    Division.complexity Division.Costs.multiplicative
      (fun k => algebraMap (MvPolynomial (Fin (m * n + n * p)) K) (Division.RatFun (m * n + n * p) K)
        ((Tensor.matMul m n p : Tensor _ _ _ K).bilinearPolynomial k)) ≤ c := by
  obtain ⟨h, rfl⟩ : ∃ h, n = h * 2 := ⟨n / 2, by omega⟩
  rw [Nat.mul_div_cancel h two_pos] at hc
  exact (quadraticWithin_matMul_winograd m h p).divisionComplexity_le.trans hc

/-- When `2 ≠ 0`, Waksman's algorithm gives a program with divisions for `⟨m, n, p⟩` with `n`
even and `m, p ≥ 1` and `(m p + m + p - 1) n / 2` products and no divisions. -/
theorem divisionComplexity_matMul_waksman_le (K : Type*) [Field K] (h2 : (2 : K) ≠ 0)
    (m n p c : ℕ) (hm : 0 < m) (hp : 0 < p) (hn : n % 2 = 0)
    (hc : (m * p + m + p - 1) * (n / 2) ≤ c) :
    Division.complexity Division.Costs.multiplicative
      (fun k => algebraMap (MvPolynomial (Fin (m * n + n * p)) K) (Division.RatFun (m * n + n * p) K)
        ((Tensor.matMul m n p : Tensor _ _ _ K).bilinearPolynomial k)) ≤ c := by
  let _ : Invertible (2 : K) := invertibleOfNonzero h2
  obtain ⟨h, rfl⟩ : ∃ h, n = h * 2 := ⟨n / 2, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨p, rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  rw [Nat.mul_div_cancel h two_pos] at hc
  have he : (m + 1) * (p + 1) + (m + 1) + (p + 1) - 1 = (m + 1) * (p + 1) + (p + 1) + m := by
    generalize (m + 1) * (p + 1) = t
    omega
  rw [he] at hc
  exact (quadraticWithin_matMul_waksman m h p).divisionComplexity_le.trans hc

end MatMul

end OpenTanuki.StraightLine
