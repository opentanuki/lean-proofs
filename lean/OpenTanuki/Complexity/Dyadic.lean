import OpenTanuki.Tensor.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fin.Tuple.Basic

/-! Unit-cost dyadic circuits. A gate adds two earlier wires, each multiplied by one of
`±1`, `±2`, or `±1/2`, and costs one operation. New wires are prepended, so a wire index
is always bounded by the number of wires before the gate. A sign can be absorbed into the
next gate or into a signed output port. A separated bilinear circuit computes linear forms
of each input, multiplies them in pairs, and combines the products linearly. A general
program may multiply any two earlier wires. -/

namespace OpenTanuki

namespace Dyadic

/-- The weights a dyadic gate may apply to an input wire. -/
inductive Weight where
  | pos | neg | twice | negTwice | half | negHalf
  deriving DecidableEq

variable {a b d m n p g l r o : ℕ} {F : Type*} [Field F]

/-- The action of a weight on a value. -/
def Weight.act (w : Weight) (x : F) : F :=
  match w with
  | .pos => x
  | .neg => -x
  | .twice => 2 * x
  | .negTwice => -(2 * x)
  | .half => x / 2
  | .negHalf => -(x / 2)

/-- Negate a value when the flag is set. -/
def signed (negative : Bool) (x : F) : F := if negative then -x else x

/-- A sequence of linear gates on `n` inputs, ending with `m` wires. -/
inductive Stage (n : ℕ) : ℕ → Type where
  | axes : Stage n n
  | gate {m : ℕ} (prev : Stage n m) (a : Weight) (i : Fin m) (b : Weight) (j : Fin m) :
      Stage n (m + 1)

/-- The values of all wires of a stage. -/
def Stage.run (x : Vec n F) : {m : ℕ} → Stage n m → Vec m F
  | _, .axes => x
  | _, .gate prev a i b j =>
    let v := Stage.run x prev
    Fin.cons (a.act (v i) + b.act (v j)) v

theorem Stage.double (s : Stage n m) (x : Vec n F) (i : Fin m) :
    (s.gate .pos i .pos i).run x 0 = 2 * s.run x i := by
  simp [Stage.run, Weight.act, two_mul]

theorem Stage.halve [CharZero F] (s : Stage n m) (x : Vec n F) (i : Fin m) :
    (s.gate .pos i .negHalf i).run x 0 = s.run x i / 2 := by
  simp only [Stage.run, Fin.cons_zero, Weight.act]
  ring

/-- A separated bilinear circuit with `l` left gates, `r` right gates, `p` products, and `o`
output gates. -/
structure Circuit (a b d l r p o : ℕ) where
  left : Stage a (a + l)
  right : Stage b (b + r)
  products : Fin p → Fin (a + l) × Fin (b + r)
  output : Stage p (p + o)
  ports : Fin d → Bool × Fin (p + o)

/-- The number of linear gates. -/
def Circuit.gates (_ : Circuit a b d l r p o) : ℕ := l + r + o

/-- The number of operations: products and linear gates. -/
def Circuit.cost (c : Circuit a b d l r p o) : ℕ := p + c.gates

/-- The outputs as functions of the products. -/
def Circuit.expand (c : Circuit a b d l r p o) (t : Vec p F) (k : Fin d) : F :=
  signed (c.ports k).1 (c.output.run t (c.ports k).2)

/-- The outputs as functions of the two inputs. -/
def Circuit.run (c : Circuit a b d l r p o) (x : Vec a F) (y : Vec b F) : Vec d F :=
  let u := c.left.run x
  let v := c.right.run y
  c.expand fun i => u (c.products i).1 * v (c.products i).2

/-- A division-free straight-line program with dyadic linear gates. The indices are the current
width, the number of products, and the number of linear gates. -/
inductive Net (n : ℕ) : ℕ → ℕ → ℕ → Type where
  | start : Net n n 0 0
  | gate {m p g : ℕ} (prev : Net n m p g) (a : Weight) (i : Fin m) (b : Weight) (j : Fin m) :
      Net n (m + 1) p (g + 1)
  | mul {m p g : ℕ} (prev : Net n m p g) (i j : Fin m) : Net n (m + 1) (p + 1) g

/-- The values of all wires of a program. -/
def Net.run (x : Vec n F) : {m p g : ℕ} → Net n m p g → Vec m F
  | _, _, _, .start => x
  | _, _, _, .gate prev a i b j =>
    let v := Net.run x prev
    Fin.cons (a.act (v i) + b.act (v j)) v
  | _, _, _, .mul prev i j =>
    let v := Net.run x prev
    Fin.cons (v i * v j) v

/-- A program with `p` products, `g` linear gates, and `d` signed output ports. -/
structure Program (n d p g : ℕ) where
  steps : Net n (n + p + g) p g
  ports : Fin d → Bool × Fin (n + p + g)

/-- The outputs of a program. -/
def Program.run (c : Program n d p g) (x : Vec n F) (k : Fin d) : F :=
  signed (c.ports k).1 (c.steps.run x (c.ports k).2)

/-- The number of operations of a program. -/
def Program.cost (_ : Program n d p g) : ℕ := p + g

/-- A separated bilinear circuit computes `f` with exactly `p` products and `g` linear gates. -/
def BilinearAt (f : Vec a F → Vec b F → Vec d F) (p g : ℕ) : Prop :=
  ∃ l r o, ∃ c : Circuit a b d l r p o, c.gates = g ∧ ∀ x y, c.run x y = f x y

/-- A program computes `f` with exactly `p` products and `g` linear gates. -/
def GeneralAt (f : Vec n F → Vec d F) (p g : ℕ) : Prop :=
  ∃ c : Program n d p g, ∀ x, c.run x = f x

end Dyadic

end OpenTanuki
