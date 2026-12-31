import Catalogue.TwoBlockUpperTriangularMatrixAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount
import OpenTanuki.Catalogue.BilinearCounts
import OpenTanuki.Algebra.QuadraticAlderStrassen

namespace TwoBlockUpperTriangularMatrixAlgebras.R003765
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

/-- The lower left block of a two-block upper triangular matrix vanishes. -/
theorem low_zero (a b : ℕ) (R : Type) [Field R] (x : TwoBlockUpperTriangularMatrixAlgebras a b R)
    (i : Fin b) (j : Fin a) : x.1 (Fin.natAdd a i) (Fin.castAdd b j) = 0 :=
  x.2 (show decide (a ≤ ((Fin.castAdd b j : Fin (a + b)) : ℕ)) <
      decide (a ≤ ((Fin.natAdd a i : Fin (a + b)) : ℕ)) by simp [Nat.not_le.mpr j.isLt])

theorem fin_not_le {a : ℕ} (k : Fin a) : ¬a ≤ (k : ℕ) := Nat.not_le.mpr k.isLt

/-- The two diagonal blocks of a two-block upper triangular matrix. -/
def blocks (a b : ℕ) (R : Type) [Field R] :
    TwoBlockUpperTriangularMatrixAlgebras a b R →ₐ[R]
      Matrix (Fin a) (Fin a) R × Matrix (Fin b) (Fin b) R where
  toFun x := (Matrix.of fun i j => x.1 (Fin.castAdd b i) (Fin.castAdd b j),
    Matrix.of fun i j => x.1 (Fin.natAdd a i) (Fin.natAdd a j))
  map_one' := by
    ext i j
    · simp [Matrix.one_apply]
    · simp [Matrix.one_apply]
  map_mul' x y := by
    ext i j
    · simp [Matrix.mul_apply, Fin.sum_univ_add, low_zero a b R y]
    · simp [Matrix.mul_apply, Fin.sum_univ_add, low_zero a b R x]
  map_zero' := by
    ext i j <;> simp
  map_add' x y := by
    ext i j <;> simp
  commutes' r := by
    simp only [Algebra.algebraMap_eq_smul_one]
    ext i j
    · simp [Matrix.one_apply]
    · simp [Matrix.one_apply]

theorem blocks_apply (a b : ℕ) (R : Type) [Field R] (x : TwoBlockUpperTriangularMatrixAlgebras a b R) :
    blocks a b R x = (Matrix.of fun i j => x.1 (Fin.castAdd b i) (Fin.castAdd b j),
      Matrix.of fun i j => x.1 (Fin.natAdd a i) (Fin.natAdd a j)) := rfl

theorem blocks_surjective (a b : ℕ) (R : Type) [Field R] : Function.Surjective (blocks a b R) := by
  intro p
  let M : Matrix (Fin (a + b)) (Fin (a + b)) R :=
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks p.1 0 0 p.2)
  refine ⟨⟨M, ?_⟩, ?_⟩
  · intro i j hij
    revert hij
    refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i <;>
      refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j <;>
      intro hij <;> simp_all [M, fin_not_le]
  · rw [blocks_apply]
    ext i j <;> simp [M]

theorem ker_sq (a b : ℕ) (R : Type) [Field R] :
    RingHom.ker (blocks a b R) * RingHom.ker (blocks a b R) = ⊥ := by
  refine le_bot_iff.mp (Ideal.mul_le.mpr fun x hx y hy => ?_)
  rw [RingHom.mem_ker] at hx hy
  have hx' : blocks a b R x = 0 := hx
  have hy' : blocks a b R y = 0 := hy
  rw [blocks_apply, Prod.mk_eq_zero] at hx' hy'
  have hA (i j : Fin a) : x.1 (Fin.castAdd b i) (Fin.castAdd b j) = 0 :=
    congrFun (congrFun hx'.1 i) j
  have hC (i j : Fin b) : y.1 (Fin.natAdd a i) (Fin.natAdd a j) = 0 :=
    congrFun (congrFun hy'.2 i) j
  have hC' (i j : Fin b) : x.1 (Fin.natAdd a i) (Fin.natAdd a j) = 0 :=
    congrFun (congrFun hx'.2 i) j
  rw [Ideal.mem_bot]
  apply Subtype.ext
  ext i j
  simp only [Subalgebra.coe_mul, Matrix.mul_apply, Fin.sum_univ_add, ZeroMemClass.coe_zero,
    Matrix.zero_apply]
  refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i <;>
    refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j <;>
    simp [hA, hC, hC', low_zero a b R x, low_zero a b R y]

/-- For `a, b ≥ 1`, a quadratic algorithm for `T_{a,b}` needs `2 (a² + ab + b²) - 2` products:
the off-diagonal block is a nilpotent ideal of dimension `ab`, and the quotient is
`M_a × M_b`. -/
theorem quad_twoBlock (a b : ℕ) (R : Type) [Field R] [NeZero a] [NeZero b] :
    2 * (a * a) - 1 + (2 * (b * b) - 1) + 2 * (a * b) ≤
      StraightLine.quadraticComplexity
        (bilinearPolynomials (LinearMap.mul R (TwoBlockUpperTriangularMatrixAlgebras a b R))) := by
  have : Module.Finite R (TwoBlockUpperTriangularMatrixAlgebras a b R) :=
    Module.Finite.of_basis (TwoBlockUpperTriangularMatrixAlgebras.basis a b R)
  let I := RingHom.ker (blocks a b R)
  have hnil : IsNilpotent I := ⟨2, by
    have h2 : I ^ 2 = I * I := by
      rw [Submodule.pow_succ, Submodule.pow_one]
    rw [h2]
    exact ker_sq a b R⟩
  have h1 := quadraticComplexity_quotient_add_two_finrank_le
    (F := R) (A := TwoBlockUpperTriangularMatrixAlgebras a b R) I hnil
  let e := Ideal.quotientKerAlgEquivOfSurjective (blocks_surjective a b R)
  have h2 : StraightLine.quadraticComplexity (bilinearPolynomials
        (LinearMap.mul R (Matrix (Fin a) (Fin a) R × Matrix (Fin b) (Fin b) R))) ≤
      StraightLine.quadraticComplexity (bilinearPolynomials
        (LinearMap.mul R (TwoBlockUpperTriangularMatrixAlgebras a b R ⧸ I))) :=
    le_quadraticComplexity_of_forall _ fun r hr =>
      quadraticComplexity_bilinearPolynomials_le_of_quadraticAlgorithmWithin _ (hr.congr_mul e)
  have h3 := quadraticComplexity_prod_simple_add_le R (Matrix (Fin b) (Fin b) R)
    (A := Matrix (Fin a) (Fin a) R)
  have h4 : 2 * Module.finrank R (Matrix (Fin b) (Fin b) R) - 1 ≤
      StraightLine.quadraticComplexity
        (bilinearPolynomials (LinearMap.mul R (Matrix (Fin b) (Fin b) R))) :=
    quadraticComplexity_alderStrassen_simple R _
  have hdA : Module.finrank R (Matrix (Fin a) (Fin a) R) = a * a := by
    simp [Module.finrank_matrix]
  have hdB : Module.finrank R (Matrix (Fin b) (Fin b) R) = b * b := by
    simp [Module.finrank_matrix]
  have hdim : Module.finrank R (TwoBlockUpperTriangularMatrixAlgebras a b R) =
      a ^ 2 + a * b + b ^ 2 := by
    rw [Module.finrank_eq_card_basis (TwoBlockUpperTriangularMatrixAlgebras.basis a b R),
      Fintype.card_fin]
  have hI : Module.finrank R (I.restrictScalars R) = a * b := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (blocks a b R).toLinearMap
    have hr : LinearMap.range (blocks a b R).toLinearMap = ⊤ :=
      LinearMap.range_eq_top.mpr (blocks_surjective a b R)
    have hk : LinearMap.ker (blocks a b R).toLinearMap = I.restrictScalars R := by
      ext x
      simp [I, RingHom.mem_ker]
    rw [hr, finrank_top, hk, hdim, Module.finrank_prod, hdA, hdB] at hrn
    have : a ^ 2 + a * b + b ^ 2 = a * a + b * b + a * b := by ring
    omega
  rw [hdA] at h3
  omega

theorem main (a b : ℕ) (R : Type) [Field R] (h_a : 2 ≤ a) (h_b : 2 ≤ b) :
    (2 * (a ^ 2 + b ^ 2 + a * b) - 1) ≤ OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomialsIn (Catalogue.TwoBlockUpperTriangularMatrixAlgebras.basis a b R) (Catalogue.TwoBlockUpperTriangularMatrixAlgebras.basis a b R) (Catalogue.TwoBlockUpperTriangularMatrixAlgebras.basis a b R) (Catalogue.twoBlockUpperTriangularMatrixMultiplication a b R)) := by
  have : NeZero a := ⟨by omega⟩
  have : NeZero b := ⟨by omega⟩
  set B := Catalogue.TwoBlockUpperTriangularMatrixAlgebras.basis a b R with hB
  have hT : OpenTanuki.coordinatePolynomialsIn B B B
      (Catalogue.twoBlockUpperTriangularMatrixMultiplication a b R) =
      (structureTensor B).bilinearPolynomial := rfl
  rw [hT]
  let z : Fin (a + b) := ⟨0, by omega⟩
  let u : Fin (a + b) := ⟨1, by omega⟩
  have hz0 : (z : ℕ) < a := by simp [z]; omega
  have hu0 : (u : ℕ) < a := by simp [u]; omega
  have hzu : z ≠ u := by simp [z, u, Fin.ext_iff]
  have p1 : B (twoBlockCoord a b z z (Or.inl hz0)) * B (twoBlockCoord a b z z (Or.inl hz0)) =
      B (twoBlockCoord a b z z (Or.inl hz0)) := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, hB, TwoBlockUpperTriangularMatrixAlgebras.basis_apply,
      Matrix.single_mul_single_same, mul_one]
  have p2 : B (twoBlockCoord a b z u (Or.inl hz0)) * B (twoBlockCoord a b u z (Or.inl hu0)) =
      B (twoBlockCoord a b z z (Or.inl hz0)) := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, hB, TwoBlockUpperTriangularMatrixAlgebras.basis_apply,
      TwoBlockUpperTriangularMatrixAlgebras.basis_apply,
      TwoBlockUpperTriangularMatrixAlgebras.basis_apply, Matrix.single_mul_single_same, mul_one]
  have hne : twoBlockCoord a b z z (Or.inl hz0) ≠ twoBlockCoord a b z u (Or.inl hz0) := by
    intro hh
    have h1 := congrArg (fun k => ((B k : TwoBlockUpperTriangularMatrixAlgebras a b R) :
      Matrix (Fin (a + b)) (Fin (a + b)) R) z z) hh
    simp only [hB, TwoBlockUpperTriangularMatrixAlgebras.basis_apply, Matrix.single_apply] at h1
    simp at h1
    exact hzu h1.symm
  have h := tensor_tc_succ (structureTensor B) (twoBlockCoord a b z z (Or.inl hz0))
    (twoBlockCoord a b z z (Or.inl hz0)) (twoBlockCoord a b z u (Or.inl hz0)) (twoBlockCoord a b z z (Or.inl hz0))
    (twoBlockCoord a b u z (Or.inl hu0)) hne
    (by rw [structureTensor_apply, p1, Module.Basis.repr_self, Finsupp.single_eq_same]
        exact one_ne_zero)
    (by rw [structureTensor_apply, p2, Module.Basis.repr_self, Finsupp.single_eq_same]
        exact one_ne_zero)
  have hq := quad_twoBlock a b R
  have he : StraightLine.quadraticComplexity (bilinearPolynomials
        (LinearMap.mul R (TwoBlockUpperTriangularMatrixAlgebras a b R))) =
      StraightLine.quadraticComplexity (structureTensor B).bilinearPolynomial := by
    rw [quadraticComplexity_bilinearPolynomials B B B]
    rfl
  have ha2 : 1 ≤ a * a := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hb2 : 1 ≤ b * b := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hsq : a ^ 2 + b ^ 2 + a * b = a * a + b * b + a * b := by ring
  rw [hsq]
  omega

end TwoBlockUpperTriangularMatrixAlgebras.R003765