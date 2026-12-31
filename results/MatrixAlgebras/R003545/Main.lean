import Catalogue.MatrixAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount
import OpenTanuki.Catalogue.BilinearCounts
import OpenTanuki.Algebra.QuadraticAlderStrassen

namespace MatrixAlgebras.R003545
open OpenTanuki Catalogue

/-- Every straight-line program for homogeneous quadratic polynomials yields a quadratic
algorithm with no more products than its operations. -/
theorem quad_le_tc {F : Type} [Field F] {d n : ℕ} (f : Fin d → MvPolynomial (Fin n) F)
    (hhom : ∀ k, (f k).IsHomogeneous 2)
    (hne : ∃ c, StraightLine.ComputableWithin StraightLine.Costs.total f c) :
    StraightLine.quadraticComplexity f ≤ StraightLine.totalComplexity f := by
  obtain ⟨m, P, outs, hP, hcost⟩ := (Nat.sInf_mem hne :
    StraightLine.ComputableWithin StraightLine.Costs.total f (StraightLine.totalComplexity f))
  obtain ⟨a, b, ha, hb, hspan⟩ := P.exists_quadraticProducts
  have hq : StraightLine.QuadraticWithin f (P.cost StraightLine.Costs.multiplicative) :=
    ⟨a, b, ha, hb, fun k => by
      have h := hspan (outs k)
      rwa [hP k, MvPolynomial.homogeneousComponent_eq_self (hhom k)] at h⟩
  have hm : P.cost StraightLine.Costs.multiplicative ≤ P.cost StraightLine.Costs.total :=
    StraightLine.Program.cost_mono (w := StraightLine.Costs.multiplicative)
      (w' := StraightLine.Costs.total) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) le_rfl P
  exact (StraightLine.quadraticComplexity_le hq).trans (hm.trans hcost)

theorem instr_cost_split {F : Type} [Field F] {m : ℕ} (ins : StraightLine.Instr F m) :
    ins.cost StraightLine.Costs.multiplicative + ins.cost StraightLine.Costs.additive ≤
      ins.cost StraightLine.Costs.total := by
  cases ins <;> simp [StraightLine.Instr.cost, StraightLine.Costs.multiplicative,
    StraightLine.Costs.additive, StraightLine.Costs.total]

/-- Additions and subtractions together with products bound the total cost. -/
theorem cost_split {F : Type} [Field F] {n : ℕ} : ∀ {m : ℕ} (P : StraightLine.Program F n m),
    P.cost StraightLine.Costs.multiplicative + P.cost StraightLine.Costs.additive ≤
      P.cost StraightLine.Costs.total
  | _, .input => by simp [StraightLine.Program.cost]
  | _, .step prev ins => by
    have ih := cost_split prev
    have hi := instr_cost_split ins
    simp only [StraightLine.Program.cost]
    omega

/-- A program without additions computes only scalar multiples of monomials. -/
theorem mono_of_noadd {F : Type} [Field F] {n : ℕ} : ∀ {m : ℕ} (P : StraightLine.Program F n m),
    P.cost StraightLine.Costs.additive = 0 →
      ∀ i, ∃ (e : Fin n →₀ ℕ) (c : F), P.run (MvPolynomial.X) i = MvPolynomial.monomial e c
  | _, .input => fun _ i => ⟨Finsupp.single i 1, 1, rfl⟩
  | _, .step prev ins => by
    intro h i
    simp only [StraightLine.Program.cost] at h
    have hp : prev.cost StraightLine.Costs.additive = 0 := by omega
    have hi : ins.cost StraightLine.Costs.additive = 0 := by omega
    have ih := mono_of_noadd prev hp
    induction i using Fin.lastCases with
    | last =>
      simp only [StraightLine.Program.run, Fin.snoc_last]
      cases ins with
      | const c =>
        refine ⟨0, c, ?_⟩
        simp only [StraightLine.Instr.eval, MvPolynomial.algebraMap_eq]
        exact MvPolynomial.C_apply
      | add a b => simp [StraightLine.Instr.cost, StraightLine.Costs.additive] at hi
      | sub a b => simp [StraightLine.Instr.cost, StraightLine.Costs.additive] at hi
      | smul a j =>
        obtain ⟨e, c, hc⟩ := ih j
        exact ⟨e, a * c, by simp [StraightLine.Instr.eval, hc, MvPolynomial.smul_monomial]⟩
      | mul a b =>
        obtain ⟨e, c, hc⟩ := ih a
        obtain ⟨e', c', hc'⟩ := ih b
        exact ⟨e + e', c * c', by simp [StraightLine.Instr.eval, hc, hc']⟩
    | cast j =>
      simp only [StraightLine.Program.run, Fin.snoc_castSucc]
      exact ih j

/-- When some output is not a monomial, a program also needs an addition besides its products. -/
theorem quad_succ_le_tc {F : Type} [Field F] {d n : ℕ} (f : Fin d → MvPolynomial (Fin n) F)
    (hhom : ∀ k, (f k).IsHomogeneous 2)
    (hne : ∃ c, StraightLine.ComputableWithin StraightLine.Costs.total f c) (o : Fin d)
    (hno : ∀ (e : Fin n →₀ ℕ) (c : F), f o ≠ MvPolynomial.monomial e c) :
    StraightLine.quadraticComplexity f + 1 ≤ StraightLine.totalComplexity f := by
  obtain ⟨m, P, outs, hP, hcost⟩ := (Nat.sInf_mem hne :
    StraightLine.ComputableWithin StraightLine.Costs.total f (StraightLine.totalComplexity f))
  obtain ⟨a, b, ha, hb, hspan⟩ := P.exists_quadraticProducts
  have hq : StraightLine.QuadraticWithin f (P.cost StraightLine.Costs.multiplicative) :=
    ⟨a, b, ha, hb, fun k => by
      have h := hspan (outs k)
      rwa [hP k, MvPolynomial.homogeneousComponent_eq_self (hhom k)] at h⟩
  have hadd : 1 ≤ P.cost StraightLine.Costs.additive := by
    by_contra h0
    obtain ⟨e, c, hc⟩ := mono_of_noadd P (by omega) (outs o)
    exact hno e c (by rw [← hP o, hc])
  have := cost_split P
  have := StraightLine.quadraticComplexity_le hq
  change P.cost StraightLine.Costs.total ≤ StraightLine.totalComplexity f at hcost
  omega

/-- A polynomial with two distinct monomials is not a monomial. -/
theorem ne_monomial_of_coeff {F : Type} [Field F] {N : ℕ} (p : MvPolynomial (Fin N) F)
    (m₁ m₂ : Fin N →₀ ℕ) (hm : m₁ ≠ m₂) (h₁ : p.coeff m₁ ≠ 0) (h₂ : p.coeff m₂ ≠ 0) :
    ∀ (e : Fin N →₀ ℕ) (c : F), p ≠ MvPolynomial.monomial e c := by
  classical
  intro e c h
  subst h
  rw [MvPolynomial.coeff_monomial] at h₁ h₂
  have ha : e = m₁ := by
    by_contra ha
    exact h₁ (by simp [ha])
  have hb : e = m₂ := by
    by_contra hb
    exact h₂ (by simp [hb])
  exact hm (ha.symm.trans hb)

/-- Total operations of a tensor's coordinate polynomials: one more than the products of a
quadratic algorithm, when one output has two nonzero coefficients with different first
indices. -/
theorem tensor_tc_succ {F : Type} [Field F] {a b c : ℕ} (T : Tensor a b c F) (o : Fin c)
    (i i' : Fin a) (j j' : Fin b) (hi : i ≠ i') (h₁ : T i j o ≠ 0) (h₂ : T i' j' o ≠ 0) :
    StraightLine.quadraticComplexity T.bilinearPolynomial + 1 ≤
      StraightLine.totalComplexity T.bilinearPolynomial := by
  classical
  refine quad_succ_le_tc _ (fun k => Tensor.bilinearPolynomial_isHomogeneous _ k)
    (Tensor.exists_computableWithin_bilinearPolynomial _ _) o
    (ne_monomial_of_coeff _
      (Finsupp.single (Fin.castAdd b i) 1 + Finsupp.single (Fin.natAdd a j) 1)
      (Finsupp.single (Fin.castAdd b i') 1 + Finsupp.single (Fin.natAdd a j') 1) ?_
      (by rwa [Tensor.coeff_bilinearPolynomial]) (by rwa [Tensor.coeff_bilinearPolynomial]))
  intro h
  have h' := DFunLike.congr_fun h (Fin.castAdd b i)
  have hj : (Fin.natAdd a j : Fin (a + b)) ≠ Fin.castAdd b i := by
    intro hh
    have := congrArg Fin.val hh
    simp only [Fin.val_natAdd, Fin.val_castAdd] at this
    omega
  have hj' : (Fin.natAdd a j' : Fin (a + b)) ≠ Fin.castAdd b i := by
    intro hh
    have := congrArg Fin.val hh
    simp only [Fin.val_natAdd, Fin.val_castAdd] at this
    omega
  have hii : (Fin.castAdd b i' : Fin (a + b)) ≠ Fin.castAdd b i := by
    intro hh
    exact hi (Fin.castAdd_inj.mp hh).symm
  simp [hj, hj', hii] at h'

/-- Total operations of a tensor's coordinate polynomials bound the products of a quadratic
algorithm. -/
theorem tensor_quad_le_tc {F : Type} [Field F] {a b c : ℕ} (T : Tensor a b c F) :
    StraightLine.quadraticComplexity T.bilinearPolynomial ≤
      StraightLine.totalComplexity T.bilinearPolynomial :=
  quad_le_tc _ (fun k => Tensor.bilinearPolynomial_isHomogeneous _ k)
    (Tensor.exists_computableWithin_bilinearPolynomial _ _)

/-- The structure tensor of `M_n(R)` gives the same number of products as its multiplication:
the Alder–Strassen bound `2 n² - 1` for the simple algebra `M_n(R)`. -/
theorem quad_matMul (R : Type) [Field R] (n : ℕ) [NeZero n] :
    2 * (n * n) - 1 ≤
      StraightLine.quadraticComplexity (Tensor.matMul n n n : Tensor _ _ _ R).bilinearPolynomial := by
  have h : 2 * Module.finrank R (Matrix (Fin n) (Fin n) R) - 1 ≤
      StraightLine.quadraticComplexity
        (bilinearPolynomials (LinearMap.mul R (Matrix (Fin n) (Fin n) R))) :=
    quadraticComplexity_alderStrassen_simple R _
  have hd : Module.finrank R (Matrix (Fin n) (Fin n) R) = n * n := by
    simp [Module.finrank_matrix]
  have he : StraightLine.quadraticComplexity
        (bilinearPolynomials (LinearMap.mul R (Matrix (Fin n) (Fin n) R))) =
      StraightLine.quadraticComplexity (Tensor.matMul n n n : Tensor _ _ _ R).bilinearPolynomial := by
    rw [quadraticComplexity_bilinearPolynomials (MatrixAlgebras.basis n R)
      (MatrixAlgebras.basis n R) (MatrixAlgebras.basis n R), ← MatrixAlgebras.structureTensor_basis n R]
    rfl
  omega

/-- For `n ≥ 2`, a program for `⟨n, n, n⟩` performs at least `2 n²` operations: one more than the
products of a quadratic algorithm, since `z₁₁ = x₁₁ y₁₁ + x₁₂ y₂₁ + ⋯` is not a monomial. -/
theorem tc_matMul (R : Type) [Field R] (n : ℕ) (hn : 2 ≤ n) :
    2 * (n * n) ≤
      StraightLine.totalComplexity (Tensor.matMul n n n : Tensor _ _ _ R).bilinearPolynomial := by
  have : NeZero n := ⟨by omega⟩
  let z : Fin n := ⟨0, by omega⟩
  let u : Fin n := ⟨1, by omega⟩
  have hzu : z ≠ u := by simp [z, u, Fin.ext_iff]
  have h := tensor_tc_succ (Tensor.matMul n n n : Tensor _ _ _ R) (finProdFinEquiv (z, z))
    (finProdFinEquiv (z, z)) (finProdFinEquiv (z, u)) (finProdFinEquiv (z, z))
    (finProdFinEquiv (u, z))
    (fun hh => hzu (congrArg Prod.snd (finProdFinEquiv.injective hh)))
    (by simp) (by simp)
  have hq := quad_matMul R n
  have hpos : 1 ≤ n * n := Nat.one_le_iff_ne_zero.mpr (by positivity)
  omega

theorem main (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 2) :
    31 ≤ OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomials (Catalogue.matrixMultiplication R 4 4 4)) := by
  have _ := hcard
  rw [coordinatePolynomials_of_eval _ _ fun _ _ => rfl]
  have h := tc_matMul R 4 (by norm_num)
  omega

end MatrixAlgebras.R003545