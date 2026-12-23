import OpenTanuki.Catalogue.IntTables
import OpenTanuki.Catalogue.StructuredProducts

/-! Term-by-term evaluation of a bilinear map whose coefficients are `0`, `1`, or `-1`. Each term
`±x_i y_j` costs one product and one addition, subtraction, or change of sign, so the total
complexity is at most twice the number of nonzero coefficients. The file also defines the
multiplication of strictly upper triangular matrices and bilinear maps given by a list of
products of basis vectors. -/

namespace OpenTanuki

open Finset MvPolynomial

namespace StraightLine

namespace Program

variable {F : Type*} [CommRing F] {m : ℕ}

/-- A signed sum of `t` products of pairs of wires takes at most `2t` operations. -/
theorem exists_signedSumProducts {A : Type*} [CommRing A] [Algebra F A] (x : Fin m → A)
    (ε : Fin m × Fin m → Bool) (s : Finset (Fin m × Fin m)) :
    ∃ (l : ℕ) (Q : Program F m l) (o : Fin l), Q.cost Costs.total ≤ 2 * s.card ∧
      Q.run x o = ∑ ij ∈ s, (if ε ij then -1 else 1) * (x ij.1 * x ij.2) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨m + 1, .step .input (.const 0), Fin.last m, Nat.zero_le _, ?_⟩
    simp [run, Instr.eval]
  | insert ij s hij ih =>
    obtain ⟨l, Q, o, hc, ho⟩ := ih
    let Q' := Q.step (.mul (Fin.castLE Q.inputs_le ij.1) (Fin.castLE Q.inputs_le ij.2))
    let ins : Instr F (l + 1) :=
      if ε ij then .sub (Fin.castSucc o) (Fin.last l) else .add (Fin.last l) (Fin.castSucc o)
    refine ⟨l + 1 + 1, Q'.step ins, Fin.last (l + 1), ?_, ?_⟩
    · have hi : ins.cost Costs.total = 1 := by
        simp only [ins]
        split_ifs <;> rfl
      change Q.cost Costs.total + 1 + ins.cost Costs.total ≤ _
      rw [hi, Finset.card_insert_of_notMem hij]
      omega
    · rw [Finset.sum_insert hij, ← ho]
      simp only [ins]
      split_ifs with h
      · simp [Q', run, Instr.eval, run_castLE]
        ring
      · simp [Q', run, Instr.eval, run_castLE]

/-- Signed sums of products of pairs of input variables, one for each output, are computed
together with at most twice the total number of terms. -/
theorem exists_signedSumsProducts {n : ℕ} :
    ∀ {d m : ℕ} (P : Program F n m) (ε : Fin d → Fin n × Fin n → Bool)
      (s : Fin d → Finset (Fin n × Fin n)),
    ∃ (l : ℕ) (Q : Program F m l) (outs : Fin d → Fin l),
      Q.cost Costs.total ≤ ∑ k, 2 * (s k).card ∧
      ∀ k, (P.append Q).run (X : Fin n → MvPolynomial (Fin n) F) (outs k) =
        ∑ ij ∈ s k, (if ε k ij then -1 else 1) * (X ij.1 * X ij.2)
  | 0, m, _, _, _ => ⟨m, .input, Fin.elim0, Nat.zero_le _, fun k => k.elim0⟩
  | d + 1, m, P, ε, s => by
    classical
    let e : Fin n × Fin n ↪ Fin m × Fin m :=
      ⟨fun ij => (Fin.castLE P.inputs_le ij.1, Fin.castLE P.inputs_le ij.2), fun a b h => by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Fin.castLE_injective _ h.1) (Fin.castLE_injective _ h.2)⟩
    let ε' : Fin m × Fin m → Bool := fun uv =>
      if h : ∃ ij, e ij = uv then ε (Fin.last d) h.choose else false
    have hε (ij : Fin n × Fin n) : ε' (e ij) = ε (Fin.last d) ij := by
      have h : ∃ ij', e ij' = e ij := ⟨ij, rfl⟩
      simp only [ε', h, dite_true]
      rw [e.injective h.choose_spec]
    obtain ⟨l, Q, o, hc, ho⟩ := exists_signedSumProducts (F := F)
      (P.run (X : Fin n → MvPolynomial (Fin n) F)) ε' ((s (Fin.last d)).map e)
    obtain ⟨t, S, outs, hc', houts⟩ :=
      exists_signedSumsProducts (P.append Q) (ε ∘ Fin.castSucc) (s ∘ Fin.castSucc)
    refine ⟨t, Q.append S, Fin.snoc outs (Fin.castLE S.inputs_le o), ?_, ?_⟩
    · rw [cost_append, Fin.sum_univ_castSucc, Finset.card_map] at *
      simp only [Function.comp_apply] at hc'
      omega
    · intro k
      rw [← append_assoc]
      refine Fin.lastCases ?_ (fun j => ?_) k
      · rw [Fin.snoc_last, run_append_old, run_append, ho, Finset.sum_map]
        refine Finset.sum_congr rfl fun ij _ => ?_
        rw [hε]
        exact congrArg₂ (· * ·) rfl
          (congrArg₂ (· * ·) (run_castLE P X ij.1) (run_castLE P X ij.2))
      · simpa only [Fin.snoc_castSucc, Function.comp_apply] using houts j

end Program

end StraightLine

namespace Tensor

open StraightLine

variable {R : Type*} [CommRing R] {m n k : ℕ}

/-- If a tensor over `R` is the image of an integer tensor with coefficients `0`, `1`, and `-1`,
then its total complexity is at most twice the number of nonzero coefficients. -/
theorem totalComplexity_le_signedSchoolbook (Tz : Tensor m n k ℤ) (T : Tensor m n k R)
    (hT : ∀ i j o, T i j o = (Tz i j o : R))
    (hpm : ∀ i j o, Tz i j o = 0 ∨ Tz i j o = 1 ∨ Tz i j o = -1) :
    totalComplexity T.bilinearPolynomial ≤
      ∑ o, 2 * (univ.filter fun ij : Fin m × Fin n => Tz ij.1 ij.2 o ≠ 0).card := by
  classical
  let S (o : Fin k) := univ.filter fun ij : Fin m × Fin n => Tz ij.1 ij.2 o ≠ 0
  let e : Fin m × Fin n ↪ Fin (m + n) × Fin (m + n) :=
    ⟨fun ij => (Fin.castAdd n ij.1, Fin.natAdd m ij.2), fun a b h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Fin.castAdd_injective m n h.1)
        (Fin.ext (by simpa using congrArg Fin.val h.2))⟩
  let ε (o : Fin k) : Fin (m + n) × Fin (m + n) → Bool := fun uv =>
    if h : ∃ ij, e ij = uv then decide (Tz h.choose.1 h.choose.2 o = -1) else false
  have hε (o : Fin k) (ij : Fin m × Fin n) : ε o (e ij) = decide (Tz ij.1 ij.2 o = -1) := by
    have h : ∃ ij', e ij' = e ij := ⟨ij, rfl⟩
    simp only [ε, h, dite_true]
    rw [e.injective h.choose_spec]
  obtain ⟨l, Q, outs, hc, hQ⟩ :=
    Program.exists_signedSumsProducts (F := R) (Program.input : Program R (m + n) (m + n)) ε
      fun o => (S o).map e
  have hcomp : (Program.input.append Q).Computes outs T.bilinearPolynomial := by
    intro o
    rw [hQ o, Finset.sum_map, bilinearPolynomial_eq_sum, ← Finset.sum_product']
    simp only [S, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ij _ => ?_
    rw [hε, hT]
    rcases hpm ij.1 ij.2 o with h | h | h
    · simp [h]
    · simp only [h, ne_eq, one_ne_zero, not_false_eq_true, ite_true, Int.cast_one, one_smul]
      simp
      rfl
    · simp only [h, ne_eq, Int.cast_neg, Int.cast_one, neg_smul, one_smul]
      simp
      rfl
  refine (complexity_le_cost hcomp).trans ?_
  rw [Program.cost_append]
  simpa only [Program.cost, Nat.zero_add, Finset.card_map, S] using hc

/-- The multiplication of strictly upper triangular `n × n` matrices, with the product given by
its entries above the diagonal. -/
abbrev strictUpperTimesStrictUpper (R : Type*) [CommRing R] (n : ℕ) :=
  Structured.productTensor R (Structured.strictUpperPositions n) 0
    (Structured.strictUpperPositions n) 0 (Structured.strictUpperPositions n)

/-- The bilinear map of the algebra on `e_1, …, e_d` whose products of basis vectors are
`e_i e_j = e_k` for the triples `((i, j), k)` in `L` and zero otherwise. -/
def ofProducts (R : Type*) [CommRing R] (d : ℕ) (L : List ((Fin d × Fin d) × Fin d)) :
    Tensor d d d R := fun i j o => if ((i, j), o) ∈ L then 1 else 0

theorem ofProducts_eq_cast (R : Type*) [CommRing R] (d : ℕ) (L : List ((Fin d × Fin d) × Fin d))
    (i j o) : ofProducts R d L i j o = (ofProducts ℤ d L i j o : R) := by
  simp only [ofProducts, apply_ite (Int.cast : ℤ → R), Int.cast_one, Int.cast_zero]

theorem ofProducts_zero_or_one (d : ℕ) (L : List ((Fin d × Fin d) × Fin d)) (i j o) :
    ofProducts ℤ d L i j o = 0 ∨ ofProducts ℤ d L i j o = 1 := by
  simp only [ofProducts]
  split_ifs <;> simp

end Tensor

end OpenTanuki
