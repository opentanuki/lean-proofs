import OpenTanuki.FloatingPoint.Program

/-! # Scaling a homogeneous program by a power of two

Multiplying a real by a power of two commutes with rounding while the real stays normal
(`Format.round_two_zpow_mul`). This module lifts the fact to programs. Give each wire a degree, an
integer, such that the operands of a sum, a difference, or a multiply-add have the degree of the
result, a product adds degrees, a quotient subtracts them, and a constant has degree `0`. Multiply
every input of degree `d` by `2 ^ (j * d)`. If, at the original inputs, the argument of every
rounding is zero or stays normal after multiplication by `2 ^ (j * d)` for the degree `d` of its
result, then every computed wire of degree `d` is multiplied by `2 ^ (j * d)` exactly
(`run_float_scale`).

The hypothesis concerns every intermediate value, so it fails at inputs whose coordinates differ
greatly in size, where some products are subnormal. The error bounds of
`OpenTanuki.FloatingPoint.Analysis` hold on whole intervals of scales without this hypothesis.
-/

namespace OpenTanuki.FloatingPoint

namespace Instr

/-- The degree of the wire defined by an instruction, from the degrees `D` of the earlier wires. -/
def deg (D : List ℤ) : Instr → ℤ
  | const _ => 0
  | neg a => D.getD a 0
  | add a _ => D.getD a 0
  | sub a _ => D.getD a 0
  | mul a b => D.getD a 0 + D.getD b 0
  | div a b => D.getD a 0 - D.getD b 0
  | muladd _ _ c => D.getD c 0

/-- The operands of a sum, a difference, or a multiply-add have the degree of the result. -/
def Homog (D : List ℤ) : Instr → Prop
  | add a b => D.getD a 0 = D.getD b 0
  | sub a b => D.getD a 0 = D.getD b 0
  | muladd a b c => D.getD a 0 + D.getD b 0 = D.getD c 0
  | _ => True

end Instr

/-- A real that is zero, or that stays normal after multiplication by `2 ^ e`. -/
def Keeps (f : Format) (e : ℤ) (t : ℝ) : Prop :=
  t = 0 ∨ ((f.minNormal : ℝ) ≤ |t| ∧ (f.minNormal : ℝ) ≤ |(2 : ℝ) ^ e * t|)

theorem round_scale_of_keeps {f : Format} {e : ℤ} {t : ℝ} (h : Keeps f e t) :
    f.round ((2 : ℝ) ^ e * t) = (2 : ℝ) ^ e * f.round t := by
  rcases h with rfl | ⟨h1, h2⟩
  · simp [Format.round_zero]
  · exact f.round_two_zpow_mul e h1 h2

namespace Instr

/-- Every rounding of the instruction keeps its argument normal under scaling by `2 ^ j` per unit of
degree, at the computed values `v` of the earlier wires. -/
def KeepsNormal (f : Format) (fused : Bool) (j : ℤ) (D : List ℤ) (v : List ℝ) : Instr → Prop
  | const _ => True
  | neg _ => True
  | add a b => Keeps f (j * D.getD a 0) (v.getD a 0 + v.getD b 0)
  | sub a b => Keeps f (j * D.getD a 0) (v.getD a 0 - v.getD b 0)
  | mul a b => Keeps f (j * (D.getD a 0 + D.getD b 0)) (v.getD a 0 * v.getD b 0)
  | div a b => Keeps f (j * (D.getD a 0 - D.getD b 0)) (v.getD a 0 / v.getD b 0)
  | muladd a b c =>
    if fused then Keeps f (j * D.getD c 0) (v.getD a 0 * v.getD b 0 + v.getD c 0)
    else Keeps f (j * D.getD c 0) (v.getD a 0 * v.getD b 0) ∧
      Keeps f (j * D.getD c 0) (f.round (v.getD a 0 * v.getD b 0) + v.getD c 0)

theorem float_scale {f : Format} {fused : Bool} {j : ℤ} {D : List ℤ} {v w : List ℝ} {i : Instr}
    (hw : ∀ k, w.getD k 0 = (2 : ℝ) ^ (j * D.getD k 0) * v.getD k 0) (hh : i.Homog D)
    (hk : i.KeepsNormal f fused j D v) :
    i.float f fused w = (2 : ℝ) ^ (j * i.deg D) * i.float f fused v := by
  cases i with
  | const c =>
    simp [float, deg]
  | neg a =>
    simp only [float, deg, hw a]; ring
  | add a b =>
    simp only [Homog] at hh
    simp only [float, deg, KeepsNormal] at hk ⊢
    rw [hw a, hw b, hh, ← mul_add, round_scale_of_keeps (by rw [← hh]; exact hk)]
  | sub a b =>
    simp only [Homog] at hh
    simp only [float, deg, KeepsNormal] at hk ⊢
    rw [hw a, hw b, hh, ← mul_sub, round_scale_of_keeps (by rw [← hh]; exact hk)]
  | mul a b =>
    simp only [float, deg, KeepsNormal] at hk ⊢
    rw [hw a, hw b, ← round_scale_of_keeps hk, mul_add, zpow_add₀ two_ne_zero]
    ring_nf
  | div a b =>
    simp only [float, deg, KeepsNormal] at hk ⊢
    rw [hw a, hw b, ← round_scale_of_keeps hk, mul_sub, zpow_sub₀ two_ne_zero]
    field_simp
  | muladd a b c =>
    simp only [Homog] at hh
    have hab : (2 : ℝ) ^ (j * D.getD a 0) * v.getD a 0 * ((2 : ℝ) ^ (j * D.getD b 0) * v.getD b 0) =
        (2 : ℝ) ^ (j * D.getD c 0) * (v.getD a 0 * v.getD b 0) := by
      rw [← hh, mul_add, zpow_add₀ two_ne_zero]; ring
    cases fused with
    | true =>
      simp only [float, deg, KeepsNormal, ite_true] at hk ⊢
      rw [hw a, hw b, hw c, hab, ← mul_add, round_scale_of_keeps hk]
    | false =>
      simp only [float, deg, KeepsNormal, Bool.false_eq_true, ite_false] at hk ⊢
      rw [hw a, hw b, hw c, hab, round_scale_of_keeps hk.1, ← mul_add, round_scale_of_keeps hk.2]

end Instr

/-- The degrees of all wires after a list of instructions, from the degrees `D` of the inputs. -/
def runDeg : List Instr → List ℤ → List ℤ
  | [], D => D
  | i :: is, D => runDeg is (D ++ [i.deg D])

/-- Every instruction is homogeneous and keeps its roundings normal under scaling, along the
computed values. -/
def AllKeep (f : Format) (fused : Bool) (j : ℤ) : List Instr → List ℤ → List ℝ → Prop
  | [], _, _ => True
  | i :: is, D, v => i.Homog D ∧ i.KeepsNormal f fused j D v ∧
      AllKeep f fused j is (D ++ [i.deg D]) (v ++ [i.float f fused v])

theorem getD_append_singleton {α : Type*} (l : List α) (a d : α) (k : ℕ) :
    (l ++ [a]).getD k d = if k < l.length then l.getD k d else if k = l.length then a else d := by
  simp only [List.getD_eq_getElem?_getD]
  split_ifs with h1 h2
  · rw [List.getElem?_append_left h1]
  · subst h2; simp
  · rw [List.getElem?_eq_none (by simp; omega)]; rfl

/-- Scaling the inputs of a homogeneous program by powers of two scales every computed wire by the
power of two of its degree, while no rounding leaves the normal range. -/
theorem run_float_scale {f : Format} {fused : Bool} {j : ℤ} :
    ∀ (is : List Instr) (D : List ℤ) (v w : List ℝ), D.length = v.length → w.length = v.length →
      (∀ k, w.getD k 0 = (2 : ℝ) ^ (j * D.getD k 0) * v.getD k 0) → AllKeep f fused j is D v →
      ∀ k, (run (Instr.float f fused) is w).getD k 0 =
        (2 : ℝ) ^ (j * (runDeg is D).getD k 0) * (run (Instr.float f fused) is v).getD k 0
  | [], D, v, w, _, _, hw, _ => hw
  | i :: is, D, v, w, hlen, hlw, hw, ⟨hh, hk, hrest⟩ => by
    have hi := Instr.float_scale hw hh hk
    have hw' : ∀ k, (w ++ [i.float f fused w]).getD k 0 =
        (2 : ℝ) ^ (j * (D ++ [i.deg D]).getD k 0) * (v ++ [i.float f fused v]).getD k 0 := by
      intro k
      rw [getD_append_singleton, getD_append_singleton, getD_append_singleton, hlw, hlen]
      split_ifs
      · exact hw k
      · exact hi
      · simp
    exact run_float_scale is _ _ _ (by simp [hlen]) (by simp [hlw]) hw' hrest

end OpenTanuki.FloatingPoint
