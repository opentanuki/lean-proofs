import Catalogue.MatrixAlgebrasOverTruncatedPolynomialRings
import Catalogue.Properties.MatrixAlgebrasOverTruncatedPolynomialRings
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount
import OpenTanuki.Catalogue.BilinearCounts
import OpenTanuki.Algebra.QuadraticAlderStrassen
import Mathlib.LinearAlgebra.Matrix.Ideal
import Mathlib.Basic.Complex.Basic

namespace MatrixAlgebrasOverTruncatedPolynomialRings.R003647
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

/-- Matrix rings over `S` have as many maximal two-sided ideals as `S`. -/
theorem natCard_maximalTwoSidedIdeal_matrix (S : Type) [Ring S] (n : ℕ) [Nonempty (Fin n)] :
    Nat.card (MaximalTwoSidedIdeal (Matrix (Fin n) (Fin n) S)) =
      Nat.card (MaximalTwoSidedIdeal S) := by
  classical
  exact (Nat.card_congr (TwoSidedIdeal.orderIsoMatrix.toEquiv.subtypeEquiv
    (fun I => (TwoSidedIdeal.orderIsoMatrix.isCoatom_iff I).symm))).symm

/-- `M_n(ℂ[t]/(t^d))` with `n ≥ 2` and `d ≥ 1` needs at least `2 n² d` operations: it has one
maximal two-sided ideal, so the Alder–Strassen bound gives `2 n² d - 1` products, and the output
`z₁₁` is not a monomial. -/
theorem tc_trunc (n d : ℕ) (hn : 2 ≤ n) (hd : 1 ≤ d) :
    2 * (d * (n * n)) ≤ OpenTanuki.StraightLine.totalComplexity
      (OpenTanuki.coordinatePolynomialsIn (Catalogue.MatrixAlgebrasOverTruncatedPolynomialRings.basis n d ℂ)
        (Catalogue.MatrixAlgebrasOverTruncatedPolynomialRings.basis n d ℂ)
        (Catalogue.MatrixAlgebrasOverTruncatedPolynomialRings.basis n d ℂ)
        (Catalogue.matrixMultiplicationOverTruncatedPolynomials n d ℂ)) := by
  set b := Catalogue.MatrixAlgebrasOverTruncatedPolynomialRings.basis n d ℂ with hbdef
  have hT : OpenTanuki.coordinatePolynomialsIn b b b
      (Catalogue.matrixMultiplicationOverTruncatedPolynomials n d ℂ) =
      (structureTensor b).bilinearPolynomial := rfl
  rw [hT]
  let k0 : Fin d := ⟨0, by omega⟩
  let z : Fin n := ⟨0, by omega⟩
  let u : Fin n := ⟨1, by omega⟩
  have hzu : z ≠ u := by simp [z, u, Fin.ext_iff]
  have hb (k : Fin d) (i j : Fin n) : b (finProdFinEquiv (k, finProdFinEquiv (i, j))) =
      Matrix.single i j (AdjoinRoot.root (Polynomial.X ^ d : Polynomial ℂ) ^ (k : ℕ)) := by
    rw [hbdef, Catalogue.MatrixAlgebrasOverTruncatedPolynomialRings.basis, matrixBasisOver_apply,
      Catalogue.TruncatedCoefficients.basis, monicQuotientBasis_apply]
  have hk0 : ((k0 : Fin d) : ℕ) = 0 := rfl
  have p1 : b (finProdFinEquiv (k0, finProdFinEquiv (z, z))) *
      b (finProdFinEquiv (k0, finProdFinEquiv (z, z))) =
      b (finProdFinEquiv (k0, finProdFinEquiv (z, z))) := by
    rw [hb, hk0, Matrix.single_mul_single_same, pow_zero, mul_one]
  have p2 : b (finProdFinEquiv (k0, finProdFinEquiv (z, u))) *
      b (finProdFinEquiv (k0, finProdFinEquiv (u, z))) =
      b (finProdFinEquiv (k0, finProdFinEquiv (z, z))) := by
    rw [hb, hb, hb, hk0, Matrix.single_mul_single_same, pow_zero, mul_one]
  have h := tensor_tc_succ (structureTensor b) (finProdFinEquiv (k0, finProdFinEquiv (z, z)))
    (finProdFinEquiv (k0, finProdFinEquiv (z, z))) (finProdFinEquiv (k0, finProdFinEquiv (z, u)))
    (finProdFinEquiv (k0, finProdFinEquiv (z, z))) (finProdFinEquiv (k0, finProdFinEquiv (u, z)))
    (fun hh => hzu (congrArg Prod.snd
      (finProdFinEquiv.injective (congrArg Prod.snd (finProdFinEquiv.injective hh)))))
    (by rw [structureTensor_apply, p1, Module.Basis.repr_self, Finsupp.single_eq_same]
        exact one_ne_zero)
    (by rw [structureTensor_apply, p2, Module.Basis.repr_self, Finsupp.single_eq_same]
        exact one_ne_zero)
  have : Module.Finite ℂ (Catalogue.MatrixAlgebrasOverTruncatedPolynomialRings n d ℂ) :=
    Module.Finite.of_basis b
  have : IsLocalRing (Catalogue.TruncatedCoefficients d ℂ) :=
    Catalogue.MatrixAlgebrasOverTruncatedPolynomialRings.isLocalRing_coefficients (by omega) ℂ
  have : Nonempty (Fin n) := ⟨z⟩
  have hcard : Nat.card (MaximalTwoSidedIdeal
      (Catalogue.MatrixAlgebrasOverTruncatedPolynomialRings n d ℂ)) = 1 := by
    exact (natCard_maximalTwoSidedIdeal_matrix (Catalogue.TruncatedCoefficients d ℂ) n).trans
      (natCard_maximalTwoSidedIdeal_of_isLocalRing _)
  have h1 : 2 * Module.finrank ℂ (Catalogue.MatrixAlgebrasOverTruncatedPolynomialRings n d ℂ) - 1 ≤
      StraightLine.quadraticComplexity (bilinearPolynomials
        (LinearMap.mul ℂ (Catalogue.MatrixAlgebrasOverTruncatedPolynomialRings n d ℂ))) :=
    quadraticComplexity_alderStrassen_of_natCard_eq_one ℂ _ hcard
  have hdim : Module.finrank ℂ (Catalogue.MatrixAlgebrasOverTruncatedPolynomialRings n d ℂ) =
      d * (n * n) := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have he : StraightLine.quadraticComplexity (bilinearPolynomials
        (LinearMap.mul ℂ (Catalogue.MatrixAlgebrasOverTruncatedPolynomialRings n d ℂ))) =
      StraightLine.quadraticComplexity (structureTensor b).bilinearPolynomial := by
    rw [quadraticComplexity_bilinearPolynomials b b b]
    rfl
  have hpos : 1 ≤ d * (n * n) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  omega

theorem main (n d : ℕ) (h_n : 2 ≤ n) (h_d : 2 ≤ d) :
    (2 * n ^ 2 * d) ≤ OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomialsIn (Catalogue.MatrixAlgebrasOverTruncatedPolynomialRings.basis n d ℂ) (Catalogue.MatrixAlgebrasOverTruncatedPolynomialRings.basis n d ℂ) (Catalogue.MatrixAlgebrasOverTruncatedPolynomialRings.basis n d ℂ) (Catalogue.matrixMultiplicationOverTruncatedPolynomials n d ℂ)) := by
  have h := tc_trunc n d h_n (by omega)
  have e : 2 * n ^ 2 * d = 2 * (d * (n * n)) := by ring
  rw [e]
  exact h

end MatrixAlgebrasOverTruncatedPolynomialRings.R003647