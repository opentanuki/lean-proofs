import OpenTanuki.Complexity.Construction
import OpenTanuki.Complexity.Division

/-! Concatenation of programs with divisions and extensions of their wire spans.
Linear combinations are free. A product or a quotient with nonzero denominator uses
one nonscalar instruction. -/

namespace OpenTanuki.StraightLine.Division.Program

open MvPolynomial

variable {F : Type*} {n m l : ℕ}

/-- Run a suffix using all the final wires of the prefix as its inputs. -/
def append (P : Program F n m) : {l : ℕ} → Program F m l → Program F n l
  | _, .input => P
  | _, .step Q ins => .step (P.append Q) ins

theorem append_assoc {t : ℕ} (P : Program F n m) (Q : Program F m l) (S : Program F l t) :
    (P.append Q).append S = P.append (Q.append S) := by
  induction S with
  | input => rfl
  | step _ _ ih => simp only [append, ih]

theorem inputs_le (P : Program F n m) : n ≤ m := by
  induction P with
  | input => exact le_rfl
  | step _ _ ih => exact ih.trans (Nat.le_succ _)

theorem cost_append (P : Program F n m) (Q : Program F m l) (w : Costs) :
    (P.append Q).cost w = P.cost w + Q.cost w := by
  induction Q with
  | input => simp only [append, cost, Nat.add_zero]
  | step _ _ ih => simp only [append, cost, ih, Nat.add_assoc]

variable [Field F]

section Run

variable {K : Type*} [Field K] [Algebra F K]

theorem run_append (P : Program F n m) (Q : Program F m l) (x : Fin n → K) :
    (P.append Q).run x = Q.run (P.run x) := by
  induction Q with
  | input => rfl
  | step _ _ ih => simp only [append, run, ih]

theorem defined_append (P : Program F n m) (Q : Program F m l) (x : Fin n → K) :
    (P.append Q).Defined x ↔ P.Defined x ∧ Q.Defined (P.run x) := by
  induction Q with
  | input => simp [append, Defined]
  | step _ _ ih => simp only [append, Defined, ih, run_append, and_assoc]

theorem run_castLE (P : Program F n m) (x : Fin n → K) (i : Fin n) :
    P.run x (Fin.castLE P.inputs_le i) = x i := by
  induction P with
  | input => rfl
  | step P ins ih =>
    have he : Fin.castLE (P.step ins).inputs_le i = (Fin.castLE P.inputs_le i).castSucc := rfl
    rw [he]
    simpa only [run, Fin.snoc_castSucc] using ih

theorem run_append_old (P : Program F n m) (Q : Program F m l) (x : Fin n → K) (i : Fin m) :
    (P.append Q).run x (Fin.castLE Q.inputs_le i) = P.run x i := by
  rw [run_append, run_castLE]

end Run

/-- The span of the formal rational functions on the wires of the program. -/
noncomputable def valueSpan (P : Program F n m) : Submodule F (RatFun n F) :=
  Submodule.span F (Set.range (P.run (vars n F)))

theorem valueSpan_mono_append (P : Program F n m) (Q : Program F m l) : P.valueSpan ≤ (P.append Q).valueSpan :=
  Submodule.span_mono fun _ ⟨i, hi⟩ => ⟨Fin.castLE Q.inputs_le i, (P.run_append_old Q _ i).trans hi⟩

theorem valueSpan_mono_step (P : Program F n m) (ins : Instr F m) : P.valueSpan ≤ (P.step ins).valueSpan :=
  Submodule.span_mono fun _ ⟨i, hi⟩ => ⟨i.castSucc, by simpa only [run, Fin.snoc_castSucc] using hi⟩

/-- An element of the current span can be appended at zero nonscalar cost. -/
theorem exists_append_linear (P : Program F n m) {f : RatFun n F} (hf : f ∈ P.valueSpan) :
    ∃ (l : ℕ) (Q : Program F m l) (o : Fin l), Q.cost Costs.multiplicative = 0 ∧
      Q.Defined (P.run (vars n F)) ∧ (P.append Q).run (vars n F) o = f := by
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hf
  obtain ⟨l, Q, o, hc, ho⟩ := StraightLine.Program.exists_linearCombination a Finset.univ (P.run (vars n F))
  refine ⟨l, .ofStraightLine Q, o, ?_, defined_ofStraightLine _ Q, ?_⟩
  · exact (cost_ofStraightLine Costs.multiplicative Q).trans hc
  · rw [run_append, run_ofStraightLine, ho, ha]

private theorem exists_binop (P : Program F n m) (hP : P.Defined (vars n F))
    {f g : RatFun n F} (hf : f ∈ P.valueSpan) (hg : g ∈ P.valueSpan)
    (divide : Bool) (hd : divide = true → g ≠ 0) :
    ∃ (l : ℕ) (Q : Program F n l), Q.Defined (vars n F) ∧
      Q.cost Costs.multiplicative = P.cost Costs.multiplicative + 1 ∧
      P.valueSpan ≤ Q.valueSpan ∧ (if divide then f / g else f * g) ∈ Q.valueSpan := by
  obtain ⟨l, Qf, i, hcf, hdf, hif⟩ := P.exists_append_linear hf
  let P' := P.append Qf
  obtain ⟨t, Qg, j, hcg, hdg, hjg⟩ := P'.exists_append_linear (P.valueSpan_mono_append Qf hg)
  let P'' := P'.append Qg
  let i' := Fin.castLE Qg.inputs_le i
  let ins : Instr F t := if divide then .div i' j else .base (.mul i' j)
  have hf' : P''.run (vars n F) i' = f := (P'.run_append_old Qg _ i).trans hif
  have hg' : P''.run (vars n F) j = g := hjg
  have hd' : P''.Defined (vars n F) :=
    (P'.defined_append Qg _).mpr ⟨(P.defined_append Qf _).mpr ⟨hP, hdf⟩, hdg⟩
  refine ⟨t + 1, P''.step ins, ⟨hd', ?_⟩, ?_, ?_, ?_⟩
  · cases h : divide <;> simp [ins, h, Instr.Defined, hg', hd]
  · have hc : ins.cost Costs.multiplicative = 1 := by
      cases h : divide <;> simp [ins, h, Instr.cost, Costs.multiplicative, StraightLine.Instr.cost,
        StraightLine.Costs.multiplicative]
    rw [cost, hc]
    simp only [P'', P', cost_append, hcg, hcf, Nat.add_zero]
  · exact (P.valueSpan_mono_append Qf).trans ((P'.valueSpan_mono_append Qg).trans (P''.valueSpan_mono_step ins))
  · apply Submodule.subset_span
    refine ⟨Fin.last t, ?_⟩
    rw [run, Fin.snoc_last]
    cases h : divide <;> simp [ins, h, Instr.eval, StraightLine.Instr.eval, hf', hg']

/-- Extend a defined program with a product of two rational functions in its span. -/
theorem exists_product (P : Program F n m) (hP : P.Defined (vars n F)) {f g : RatFun n F}
    (hf : f ∈ P.valueSpan) (hg : g ∈ P.valueSpan) :
    ∃ (l : ℕ) (Q : Program F n l), Q.Defined (vars n F) ∧
      Q.cost Costs.multiplicative = P.cost Costs.multiplicative + 1 ∧ P.valueSpan ≤ Q.valueSpan ∧
      f * g ∈ Q.valueSpan :=
  exists_binop P hP hf hg false (by simp)

/-- Extend a defined program with a quotient of two rational functions in its span. -/
theorem exists_quotient (P : Program F n m) (hP : P.Defined (vars n F)) {f g : RatFun n F}
    (hf : f ∈ P.valueSpan) (hg : g ∈ P.valueSpan) (hg0 : g ≠ 0) :
    ∃ (l : ℕ) (Q : Program F n l), Q.Defined (vars n F) ∧
      Q.cost Costs.multiplicative = P.cost Costs.multiplicative + 1 ∧ P.valueSpan ≤ Q.valueSpan ∧
      f / g ∈ Q.valueSpan :=
  exists_binop P hP hf hg true (fun _ => hg0)

/-- Make a finite family in the wire span into outputs at zero extra nonscalar cost. -/
theorem exists_append_outputs {d : ℕ} (P : Program F n m) (f : Fin d → RatFun n F)
    (hf : ∀ i, f i ∈ P.valueSpan) :
    ∃ (l : ℕ) (Q : Program F m l) (outs : Fin d → Fin l), Q.Defined (P.run (vars n F)) ∧
      Q.cost Costs.multiplicative = 0 ∧ ∀ i, (P.append Q).run (vars n F) (outs i) = f i := by
  induction d generalizing m with
  | zero => exact ⟨m, .input, Fin.elim0, trivial, rfl, fun i => i.elim0⟩
  | succ d ih =>
    obtain ⟨l, Q, o, hc, hd, ho⟩ := P.exists_append_linear (hf (Fin.last d))
    obtain ⟨t, S, outs, hs, hc', houts⟩ := ih (P.append Q) (f ∘ Fin.castSucc)
      (fun i => P.valueSpan_mono_append Q (hf i.castSucc))
    refine ⟨t, Q.append S, Fin.snoc outs (Fin.castLE S.inputs_le o), ?_, ?_, fun i => ?_⟩
    · exact (Q.defined_append S _).mpr ⟨hd, by rwa [← P.run_append]⟩
    · simp only [cost_append, hc, hc', Nat.add_zero]
    · rw [← append_assoc]
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [Fin.snoc_last, run_append_old] using ho
      · simpa only [Fin.snoc_castSucc, Function.comp_apply] using houts j

end OpenTanuki.StraightLine.Division.Program
