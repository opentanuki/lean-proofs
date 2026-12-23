import OpenTanuki.Catalogue.BilinearCounts

/-! Evaluation of a bilinear map term by term. When every coefficient of a tensor is `0` or `1`,
each output is the sum of the products `x_i y_j` over its nonzero coefficients, and a
straight-line program computes an output with `t ≥ 1` such terms with `t` products and `t - 1`
additions. The total complexity is therefore at most the sum over the outputs of `2t - 1`, where
an output without terms costs nothing. -/

namespace OpenTanuki

open Finset MvPolynomial

namespace StraightLine

namespace Program

variable {F : Type*} [CommRing F] {m : ℕ}

/-- A sum of `t ≥ 1` products of pairs of wires takes `t` products and `t - 1` additions, and
an empty sum takes one free constant. -/
theorem exists_sumProducts {A : Type*} [CommRing A] [Algebra F A] (x : Fin m → A)
    (s : Finset (Fin m × Fin m)) :
    ∃ (l : ℕ) (Q : Program F m l) (o : Fin l), Q.cost Costs.total = 2 * s.card - 1 ∧
      Q.run x o = ∑ ij ∈ s, x ij.1 * x ij.2 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨m + 1, .step .input (.const 0), Fin.last m, rfl, ?_⟩
    simp [run, Instr.eval]
  | insert ij s hij ih =>
    by_cases hs : s = ∅
    · subst hs
      refine ⟨m + 1, .step .input (.mul ij.1 ij.2), Fin.last m, rfl, ?_⟩
      simp [run, Instr.eval]
    · obtain ⟨l, Q, o, hc, ho⟩ := ih
      have hpos : 1 ≤ s.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
      let Q' := Q.step (.mul (Fin.castLE Q.inputs_le ij.1) (Fin.castLE Q.inputs_le ij.2))
      let Q'' := Q'.step (.add (Fin.last l) (Fin.castSucc o))
      refine ⟨l + 1 + 1, Q'', Fin.last (l + 1), ?_, ?_⟩
      · change Q.cost Costs.total + 1 + 1 = _
        rw [hc, Finset.card_insert_of_notMem hij]
        omega
      · simp [Q'', Q', run, Instr.eval, run_castLE, Finset.sum_insert hij, ho]

/-- Sums of products of pairs of input variables, one sum for each output, are computed together
with total cost at most the sum of `2t - 1` over the outputs, where `t` is the number of terms. -/
theorem exists_sumsProducts {n : ℕ} :
    ∀ {d m : ℕ} (P : Program F n m) (s : Fin d → Finset (Fin n × Fin n)),
    ∃ (l : ℕ) (Q : Program F m l) (outs : Fin d → Fin l),
      Q.cost Costs.total = ∑ k, (2 * (s k).card - 1) ∧
      ∀ k, (P.append Q).run (X : Fin n → MvPolynomial (Fin n) F) (outs k) =
        ∑ ij ∈ s k, X ij.1 * X ij.2
  | 0, m, _, _ => ⟨m, .input, Fin.elim0, rfl, fun k => k.elim0⟩
  | d + 1, m, P, s => by
    classical
    let e : Fin n × Fin n ↪ Fin m × Fin m :=
      ⟨fun ij => (Fin.castLE P.inputs_le ij.1, Fin.castLE P.inputs_le ij.2), fun a b h => by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Fin.castLE_injective _ h.1) (Fin.castLE_injective _ h.2)⟩
    obtain ⟨l, Q, o, hc, ho⟩ := exists_sumProducts (F := F)
      (P.run (X : Fin n → MvPolynomial (Fin n) F)) ((s (Fin.last d)).map e)
    obtain ⟨t, S, outs, hc', houts⟩ := exists_sumsProducts (P.append Q) (s ∘ Fin.castSucc)
    refine ⟨t, Q.append S, Fin.snoc outs (Fin.castLE S.inputs_le o), ?_, ?_⟩
    · rw [cost_append, hc, hc', Fin.sum_univ_castSucc, Finset.card_map]
      simp only [Function.comp_apply]
      omega
    · intro k
      rw [← append_assoc]
      refine Fin.lastCases ?_ (fun j => ?_) k
      · rw [Fin.snoc_last, run_append_old, run_append, ho, Finset.sum_map]
        refine Finset.sum_congr rfl fun ij _ => ?_
        exact congrArg₂ (· * ·) (run_castLE P X ij.1) (run_castLE P X ij.2)
      · simpa only [Fin.snoc_castSucc, Function.comp_apply] using houts j

end Program

end StraightLine

namespace Tensor

open StraightLine

variable {R : Type*} [CommRing R] {m n k : ℕ}

/-- If a tensor over `R` is the image of an integer tensor with coefficients `0` and `1`, then
its bilinear map is computed with total cost at most the sum over the outputs of `2t - 1`, where
`t` is the number of coefficients `1` of the output. -/
theorem totalComplexity_le_schoolbook (Tz : Tensor m n k ℤ) (T : Tensor m n k R)
    (hT : ∀ i j o, T i j o = (Tz i j o : R)) (h01 : ∀ i j o, Tz i j o = 0 ∨ Tz i j o = 1) :
    totalComplexity T.bilinearPolynomial ≤
      ∑ o, (2 * (univ.filter fun ij : Fin m × Fin n => Tz ij.1 ij.2 o = 1).card - 1) := by
  classical
  let S (o : Fin k) := univ.filter fun ij : Fin m × Fin n => Tz ij.1 ij.2 o = 1
  let e : Fin m × Fin n ↪ Fin (m + n) × Fin (m + n) :=
    ⟨fun ij => (Fin.castAdd n ij.1, Fin.natAdd m ij.2), fun a b h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Fin.castAdd_injective m n h.1)
        (Fin.ext (by simpa using congrArg Fin.val h.2))⟩
  obtain ⟨l, Q, outs, hc, hQ⟩ :=
    Program.exists_sumsProducts (F := R) (Program.input : Program R (m + n) (m + n))
      fun o => (S o).map e
  have hcomp : (Program.input.append Q).Computes outs T.bilinearPolynomial := by
    intro o
    rw [hQ o, Finset.sum_map, bilinearPolynomial_eq_sum, ← Finset.sum_product']
    simp only [S, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ij _ => ?_
    rw [hT]
    rcases h01 ij.1 ij.2 o with h | h
    · simp [h]
    · simp only [h, Int.cast_one, one_smul, ite_true]
      rfl
  refine (complexity_le_cost hcomp).trans (le_of_eq ?_)
  rw [Program.cost_append, hc]
  simp only [Program.cost, Nat.zero_add, Finset.card_map, S]

/-- The matrix multiplication tensor over `R` is the image of the integer one. -/
theorem matMul_eq_cast (m n p : ℕ) (i j o) :
    (matMul m n p : Tensor _ _ _ R) i j o = ((matMul m n p : Tensor _ _ _ ℤ) i j o : R) := by
  simp only [matMul, apply_ite (Int.cast : ℤ → R), Int.cast_one, Int.cast_zero]

theorem matMul_zero_or_one (m n p : ℕ) (i j o) :
    (matMul m n p : Tensor _ _ _ ℤ) i j o = 0 ∨ (matMul m n p : Tensor _ _ _ ℤ) i j o = 1 := by
  simp only [matMul]
  split_ifs <;> simp

end Tensor

end OpenTanuki
