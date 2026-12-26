import OpenTanuki.FloatingPoint.Basic

/-! # Straight-line programs in floating-point arithmetic

A straight-line program reads its inputs as wires `0, ..., n - 1`, and its `i`-th instruction
defines wire `n + i` from earlier wires: a rational constant, a negation, a sum, a difference, a
product, a quotient, or a multiply-add `x * y + w`. The program is evaluated in three ways:

* `Instr.exact` computes every wire exactly in the real numbers;
* `Instr.float` rounds the result of every operation once to the nearest representable number of a
  format, as IEEE 754 arithmetic does. A constant becomes its rounded value, a negation is exact,
  and a multiply-add rounds once when `fused` holds and rounds its product first otherwise;
* `Instr.ieee` follows IEEE 754 exactly while every result is finite: it returns `none` once an
  operation overflows or divides by zero, and the evaluation stops there.

This is the arithmetic of a kernel that evaluates the program in a binary format with every
operation rounded once, as a C compiler produces it with `-ffp-contract=off`, which forbids the
compiler to contract a product and a sum into a fused multiply-add. The correctness of the compiler
and those build flags are assumptions about the kernel, outside the scope of these definitions.

The theorem `runIEEE_eq_some` shows that when no operation overflows and no divisor is zero, the
IEEE evaluation finishes and agrees with `Instr.float` on every wire.
-/

namespace OpenTanuki.FloatingPoint

/-- One instruction of a straight-line program. Each argument is the number of an earlier wire. -/
inductive Instr where
  /-- A rational constant. -/
  | const (c : ℚ)
  /-- The negation `-a`. -/
  | neg (a : ℕ)
  /-- The sum `a + b`. -/
  | add (a b : ℕ)
  /-- The difference `a - b`. -/
  | sub (a b : ℕ)
  /-- The product `a * b`. -/
  | mul (a b : ℕ)
  /-- The quotient `a / b`. -/
  | div (a b : ℕ)
  /-- The multiply-add `a * b + c`. -/
  | muladd (a b c : ℕ)
  deriving DecidableEq, Repr

namespace Instr

/-- The exact value of an instruction, from the values `v` of the earlier wires. -/
noncomputable def exact (v : List ℝ) : Instr → ℝ
  | const c => c
  | neg a => -v.getD a 0
  | add a b => v.getD a 0 + v.getD b 0
  | sub a b => v.getD a 0 - v.getD b 0
  | mul a b => v.getD a 0 * v.getD b 0
  | div a b => v.getD a 0 / v.getD b 0
  | muladd a b c => v.getD a 0 * v.getD b 0 + v.getD c 0

/-- The value of an instruction in the format `f`, from the computed values `v` of the earlier
wires: the exact result of the operation on `v`, rounded once. A multiply-add rounds once when
`fused` holds, and rounds its product first otherwise. -/
noncomputable def float (f : Format) (fused : Bool) (v : List ℝ) : Instr → ℝ
  | const c => f.round c
  | neg a => -v.getD a 0
  | add a b => f.round (v.getD a 0 + v.getD b 0)
  | sub a b => f.round (v.getD a 0 - v.getD b 0)
  | mul a b => f.round (v.getD a 0 * v.getD b 0)
  | div a b => f.round (v.getD a 0 / v.getD b 0)
  | muladd a b c =>
    if fused then f.round (v.getD a 0 * v.getD b 0 + v.getD c 0)
    else f.round (f.round (v.getD a 0 * v.getD b 0) + v.getD c 0)

/-- The IEEE 754 value of an instruction while every result is finite, and `none` when an
operation overflows or divides by zero. -/
noncomputable def ieee (f : Format) (fused : Bool) (v : List ℝ) : Instr → Option ℝ
  | const c => f.ieee c
  | neg a => some (-v.getD a 0)
  | add a b => f.ieee (v.getD a 0 + v.getD b 0)
  | sub a b => f.ieee (v.getD a 0 - v.getD b 0)
  | mul a b => f.ieee (v.getD a 0 * v.getD b 0)
  | div a b => if v.getD b 0 = 0 then none else f.ieee (v.getD a 0 / v.getD b 0)
  | muladd a b c =>
    if fused then f.ieee (v.getD a 0 * v.getD b 0 + v.getD c 0)
    else (f.ieee (v.getD a 0 * v.getD b 0)).bind fun p => f.ieee (p + v.getD c 0)

/-- The arguments of every rounding of an instruction are at most the largest finite number in
magnitude, and the divisor of a quotient is nonzero: the instruction raises no exception. -/
def Safe (f : Format) (fused : Bool) (v : List ℝ) : Instr → Prop
  | const c => |(c : ℝ)| ≤ f.maxFinite
  | neg _ => True
  | add a b => |v.getD a 0 + v.getD b 0| ≤ f.maxFinite
  | sub a b => |v.getD a 0 - v.getD b 0| ≤ f.maxFinite
  | mul a b => |v.getD a 0 * v.getD b 0| ≤ f.maxFinite
  | div a b => v.getD b 0 ≠ 0 ∧ |v.getD a 0 / v.getD b 0| ≤ f.maxFinite
  | muladd a b c =>
    if fused then |v.getD a 0 * v.getD b 0 + v.getD c 0| ≤ f.maxFinite
    else |v.getD a 0 * v.getD b 0| ≤ f.maxFinite ∧
      |f.round (v.getD a 0 * v.getD b 0) + v.getD c 0| ≤ f.maxFinite

theorem ieee_eq_some {f : Format} {fused : Bool} {v : List ℝ} {i : Instr} (h : i.Safe f fused v) :
    i.ieee f fused v = some (i.float f fused v) := by
  cases i with
  | const c => exact f.ieee_eq_some h
  | neg a => rfl
  | add a b => exact f.ieee_eq_some h
  | sub a b => exact f.ieee_eq_some h
  | mul a b => exact f.ieee_eq_some h
  | div a b =>
    obtain ⟨h0, h1⟩ := h
    simp only [ieee, float, h0, ↓reduceIte]
    exact f.ieee_eq_some h1
  | muladd a b c =>
    cases fused with
    | true => exact f.ieee_eq_some h
    | false =>
      obtain ⟨h1, h2⟩ := h
      simp only [ieee, float, Bool.false_eq_true, ite_false, f.ieee_eq_some h1, Option.bind_some]
      exact f.ieee_eq_some h2

end Instr

/-- Evaluate a list of instructions after the wires `v`, appending the value of each instruction
to the list of values. -/
noncomputable def run (step : List ℝ → Instr → ℝ) : List Instr → List ℝ → List ℝ
  | [], v => v
  | i :: is, v => run step is (v ++ [step v i])

/-- The IEEE 754 evaluation of a list of instructions, `none` once an operation overflows or
divides by zero. -/
noncomputable def runIEEE (f : Format) (fused : Bool) : List Instr → List ℝ → Option (List ℝ)
  | [], v => some v
  | i :: is, v => (i.ieee f fused v).bind fun y => runIEEE f fused is (v ++ [y])

/-- Every instruction of a list raises no exception in the floating-point evaluation. -/
def AllSafe (f : Format) (fused : Bool) : List Instr → List ℝ → Prop
  | [], _ => True
  | i :: is, v => i.Safe f fused v ∧ AllSafe f fused is (v ++ [i.float f fused v])

theorem length_run (step : List ℝ → Instr → ℝ) (is : List Instr) (v : List ℝ) :
    (run step is v).length = v.length + is.length := by
  induction is generalizing v with
  | nil => simp [run]
  | cons i is ih => simp [run, ih]; omega

/-- Evaluating more instructions keeps the values of the earlier wires. -/
theorem getD_run_of_lt (step : List ℝ → Instr → ℝ) (is : List Instr) (v : List ℝ) {k : ℕ}
    (hk : k < v.length) : (run step is v).getD k 0 = v.getD k 0 := by
  induction is generalizing v with
  | nil => rfl
  | cons i is ih =>
    simp only [run]
    rw [ih _ (by simp; omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

/-- The wire defined by an instruction holds the value of the instruction at the values before
it. -/
theorem getD_run_cons (step : List ℝ → Instr → ℝ) (i : Instr) (is : List Instr) (v : List ℝ) :
    (run step (i :: is) v).getD v.length 0 = step v i := by
  simp only [run]
  rw [getD_run_of_lt _ _ _ (by simp)]
  simp [List.getD_eq_getElem?_getD]

/-- When no instruction raises an exception, the IEEE 754 evaluation finishes and agrees with the
floating-point evaluation. -/
theorem runIEEE_eq_some {f : Format} {fused : Bool} {is : List Instr} {v : List ℝ}
    (h : AllSafe f fused is v) : runIEEE f fused is v = some (run (Instr.float f fused) is v) := by
  induction is generalizing v with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨h1, h2⟩ := h
    simp only [runIEEE, run, Instr.ieee_eq_some h1, Option.bind_some]
    exact ih h2

end OpenTanuki.FloatingPoint
