import OpenTanuki.Complexity.BilinearRank
import OpenTanuki.Standard.MatrixMultiplication

/-! Lower bounds on the number of products and on the total number of operations of a
straight-line program for a bilinear map. The total cost of a program is at least its number
of products. When the quadratic parts of the outputs are linearly independent, every program
uses at least one product per output, and half of a lower bound on the tensor rank, rounded up,
bounds the number of products from below. The outputs of `⟨m, n, p⟩` with `n ≥ 1` are linearly
independent. -/

namespace OpenTanuki

open Finset MvPolynomial

namespace StraightLine

section CommRing

variable {F : Type*} [CommRing F] {n d : ℕ}

omit [CommRing F] in
/-- Raising every weight does not decrease the cost of a program. -/
theorem Program.cost_mono {w w' : Costs} (hc : w.const ≤ w'.const) (ha : w.add ≤ w'.add)
    (hs : w.smul ≤ w'.smul) (hm : w.mul ≤ w'.mul) :
    ∀ {m : ℕ} (P : Program F n m), P.cost w ≤ P.cost w'
  | _, .input => le_rfl
  | _, .step prev ins => by
    have ih := Program.cost_mono hc ha hs hm prev
    have hi : ins.cost w ≤ ins.cost w' := by
      cases ins <;> simpa only [Instr.cost]
    simp only [Program.cost]
    omega

/-- A family computed within some cost under one weighting is computed within some cost under
every weighting. -/
theorem ComputableWithin.exists_costs {w : Costs} {f : Fin d → MvPolynomial (Fin n) F} {c : ℕ}
    (h : ComputableWithin w f c) (w' : Costs) : ∃ c', ComputableWithin w' f c' := by
  obtain ⟨m, P, outs, hP, -⟩ := h
  exact ⟨P.cost w', m, P, outs, hP, le_rfl⟩

/-- The multiplicative complexity is at most the complexity under any weights that charge at
least one for each product. -/
theorem multiplicativeComplexity_le_complexity {f : Fin d → MvPolynomial (Fin n) F} {w : Costs}
    (hw : 1 ≤ w.mul) (hne : ∃ c, ComputableWithin w f c) :
    multiplicativeComplexity f ≤ complexity w f := by
  obtain ⟨m, P, outs, hP, hcost⟩ := (Nat.sInf_mem hne : ComputableWithin w f (complexity w f))
  exact (complexity_le_cost hP).trans
    ((Program.cost_mono (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) hw P).trans hcost)

/-- The multiplicative complexity is at most the total complexity. -/
theorem multiplicativeComplexity_le_totalComplexity {f : Fin d → MvPolynomial (Fin n) F}
    (hne : ∃ c, ComputableWithin Costs.total f c) :
    multiplicativeComplexity f ≤ totalComplexity f :=
  multiplicativeComplexity_le_complexity le_rfl hne

end CommRing

section Field

variable {F : Type*} [Field F] {n d : ℕ}

/-- If the quadratic parts of the polynomials at `d'` selected positions are linearly independent,
every program computing all the polynomials uses at least `d'` products. -/
theorem le_multiplicativeComplexity_of_linearIndependent {f : Fin d → MvPolynomial (Fin n) F}
    (hne : ∃ c, ComputableWithin Costs.multiplicative f c) {d' : ℕ} (s : Fin d' → Fin d)
    (hli : LinearIndependent F fun a => homogeneousComponent 2 (f (s a))) :
    d' ≤ multiplicativeComplexity f := by
  classical
  apply le_complexity hne
  intro m P outs hP
  obtain ⟨a, b, -, -, hspan⟩ := P.exists_quadraticProducts
  have hle : Set.range (fun k => homogeneousComponent 2 (f (s k))) ≤
      Submodule.span F (Set.range fun t => a t * b t) := by
    rintro _ ⟨k, rfl⟩
    show homogeneousComponent 2 (f (s k)) ∈ _
    rw [← hP (s k)]
    exact hspan (outs (s k))
  have h := linearIndependent_le_span_aux' _ hli _ hle
  rw [Fintype.card_fin] at h
  exact h.trans ((Fintype.card_range_le _).trans (Fintype.card_fin _).le)

end Field

end StraightLine

namespace Tensor

open StraightLine

variable {R : Type*} [CommRing R] {m n k : ℕ}

/-- Some program computes the formal bilinear map of a tensor. -/
theorem exists_computableWithin_bilinearPolynomial (T : Tensor m n k R) (w : Costs) :
    ∃ c, ComputableWithin w T.bilinearPolynomial c :=
  (computableWithin_of_decomposition (Decomposition.canonical T)).exists_costs w

/-- The multiplicative complexity of a bilinear map is at most its total complexity. -/
theorem multiplicativeComplexity_le_totalComplexity (T : Tensor m n k R) :
    multiplicativeComplexity T.bilinearPolynomial ≤ totalComplexity T.bilinearPolynomial :=
  StraightLine.multiplicativeComplexity_le_totalComplexity
    (T.exists_computableWithin_bilinearPolynomial _)

/-- Half of a lower bound on the tensor rank, rounded up, bounds the multiplicative complexity
from below. -/
theorem le_multiplicativeComplexity_of_le_tensorRank (T : Tensor m n k R) {r : ℕ}
    (h : r ≤ tensorRank T) : (r + 1) / 2 ≤ multiplicativeComplexity T.bilinearPolynomial := by
  have h2 := tensorRank_le_twice_multiplicativeComplexity T
  omega

/-- Half of a lower bound on the tensor rank, rounded up, bounds the total complexity from
below. -/
theorem le_totalComplexity_of_le_tensorRank (T : Tensor m n k R) {r : ℕ}
    (h : r ≤ tensorRank T) : (r + 1) / 2 ≤ totalComplexity T.bilinearPolynomial :=
  (T.le_multiplicativeComplexity_of_le_tensorRank h).trans T.multiplicativeComplexity_le_totalComplexity

/-- Selected formal outputs of a tensor are linearly independent when each of them has a pair
of input coordinates whose coefficient is nonzero in that output and zero in the other selected
outputs. -/
theorem linearIndependent_bilinearPolynomial {F : Type*} [Field F] (T : Tensor m n k F)
    {d : ℕ} (s : Fin d → Fin k) (i : Fin d → Fin m) (j : Fin d → Fin n)
    (hz : ∀ a b, a ≠ b → T (i a) (j a) (s b) = 0) (hnz : ∀ a, T (i a) (j a) (s a) ≠ 0) :
    LinearIndependent F fun a => T.bilinearPolynomial (s a) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg a
  have he := congrArg (aeval (Fin.append (Pi.single (i a) (1 : F)) (Pi.single (j a) (1 : F))))
    hg
  simp only [map_sum, map_smul, aeval_bilinearPolynomial, map_zero] at he
  have hs (b : Fin d) : g b • Tensor.eval (fun x y o => algebraMap F F (T x y o))
      (Pi.single (i a) 1) (Pi.single (j a) 1) (s b) = if b = a then g a * T (i a) (j a) (s a)
        else 0 := by
    by_cases hb : b = a
    · subst hb
      simp [Tensor.eval, Pi.single_apply]
    · simp [Tensor.eval, Pi.single_apply, hz a b (Ne.symm hb), hb]
  simp only [hs, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at he
  exact (mul_eq_zero.mp he).resolve_right (hnz a)

/-- If selected formal outputs of a tensor are linearly independent, every program computing
the outputs uses at least one product per selected output. -/
theorem le_multiplicativeComplexity_of_linearIndependent {F : Type*} [Field F]
    (T : Tensor m n k F) {d : ℕ} (s : Fin d → Fin k)
    (hli : LinearIndependent F fun a => T.bilinearPolynomial (s a)) :
    d ≤ multiplicativeComplexity T.bilinearPolynomial := by
  apply StraightLine.le_multiplicativeComplexity_of_linearIndependent
    (T.exists_computableWithin_bilinearPolynomial _) s
  convert hli using 2 with a
  exact homogeneousComponent_eq_self (T.bilinearPolynomial_isHomogeneous (s a))

/-- If selected formal outputs of a tensor are linearly independent, every program computing
the outputs uses at least one operation per selected output. -/
theorem le_totalComplexity_of_linearIndependent {F : Type*} [Field F]
    (T : Tensor m n k F) {d : ℕ} (s : Fin d → Fin k)
    (hli : LinearIndependent F fun a => T.bilinearPolynomial (s a)) :
    d ≤ totalComplexity T.bilinearPolynomial :=
  (T.le_multiplicativeComplexity_of_linearIndependent s hli).trans
    T.multiplicativeComplexity_le_totalComplexity

/-- The `mp` formal outputs of `⟨m, n, p⟩` are linearly independent when `n ≥ 1`. -/
theorem linearIndependent_bilinearPolynomial_matMul (F : Type*) [Field F] (m n p : ℕ)
    (hn : 1 ≤ n) :
    LinearIndependent F fun o => (matMul m n p : Tensor _ _ _ F).bilinearPolynomial (id o) := by
  let b : Fin n := ⟨0, hn⟩
  refine linearIndependent_bilinearPolynomial _ id
    (fun o => finProdFinEquiv ((finProdFinEquiv.symm o).1, b))
    (fun o => finProdFinEquiv (b, (finProdFinEquiv.symm o).2)) (fun o o' h => ?_) fun o => ?_
  · obtain ⟨⟨a, c⟩, rfl⟩ := finProdFinEquiv.surjective o
    obtain ⟨⟨a', c'⟩, rfl⟩ := finProdFinEquiv.surjective o'
    have h' : ¬(a = a' ∧ c = c') := fun ⟨ha, hc⟩ => h (by rw [ha, hc])
    simp only [id, Equiv.symm_apply_apply, matMul_apply]
    simp [h']
  · obtain ⟨⟨a, c⟩, rfl⟩ := finProdFinEquiv.surjective o
    simp [matMul_apply]

/-- Every program for `⟨m, n, p⟩` with `n ≥ 1` uses at least `mp` products. -/
theorem le_multiplicativeComplexity_matMul (F : Type*) [Field F] (m n p : ℕ) (hn : 1 ≤ n) :
    m * p ≤ multiplicativeComplexity (matMul m n p : Tensor _ _ _ F).bilinearPolynomial :=
  le_multiplicativeComplexity_of_linearIndependent _ id
    (linearIndependent_bilinearPolynomial_matMul F m n p hn)

/-- Every program for `⟨m, n, p⟩` with `n ≥ 1` uses at least `mp` operations. -/
theorem le_totalComplexity_matMul (F : Type*) [Field F] (m n p : ℕ) (hn : 1 ≤ n) :
    m * p ≤ totalComplexity (matMul m n p : Tensor _ _ _ F).bilinearPolynomial :=
  le_totalComplexity_of_linearIndependent _ id
    (linearIndependent_bilinearPolynomial_matMul F m n p hn)

end Tensor

end OpenTanuki
