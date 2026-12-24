import Catalogue.FreeLoopAlgebras
import Catalogue.FreeQuasigroupAlgebras
import Catalogue.FreeCommutativeMoufangLoopAlgebrasExponent3
import Catalogue.AffineQuasigroups
import OpenTanuki.Structures.TableChecks
import Mathlib.Data.ZMod.Basic

/-! Checks of the definitions of the free quasigroups, the free loops, and the free commutative
Moufang loops of exponent three against the records O000616, O000618, and O000610. Elements are
separated by homomorphisms to small structures computed outside Lean: the quasigroup `x · y = 2x + y`
on `ℤ/3`, a loop of order five that is not power-associative, and the group `(ℤ/3)²`. The defining
identities of the free commutative Moufang loops of exponent three hold for the generators. -/

namespace Catalogue.Tests.FreeLoops

open Catalogue OpenTanuki Structures

/-- The unit `2` of `ℤ/3`. -/
def two : (ZMod 3)ˣ := ⟨2, 2, by decide, by decide⟩

/-- The quasigroup `x · y = 2x + y` on `ℤ/3`. -/
abbrev Q3 : Type := AffineQuasigroups (ZMod 3) two 1 0

/-- The homomorphism from the free quasigroup on one generator to `Q3` sending the generator to `1`. -/
def toQ3 : FreeQuasigroups 1 →ₙ* Q3 :=
  PresentedQuasigroup.lift (fun _ => AffineQuasigroups.mk two 1 0 1) fun _ _ h => h.elim

/-! In the free quasigroup, `(xx)x ≠ x(xx)` and `xx ≠ x`, since in `Q3` the generator `1` gives
`(1 · 1) · 1 = 1`, `1 · (1 · 1) = 2`, and `1 · 1 = 0`. -/

example : (FreeQuasigroups.gen 0 * FreeQuasigroups.gen 0) * FreeQuasigroups.gen (0 : Fin 1) ≠
    FreeQuasigroups.gen 0 * (FreeQuasigroups.gen 0 * FreeQuasigroups.gen 0) :=
  fun h => absurd (congrArg toQ3 h) (by decide)

example : FreeQuasigroups.gen 0 * FreeQuasigroups.gen 0 ≠ FreeQuasigroups.gen (0 : Fin 1) :=
  fun h => absurd (congrArg toQ3 h) (by decide)

/-- A loop of order five with identity `0` in which `(2 · 2) · 2 = 0` and `2 · (2 · 2) = 1`. -/
def loop5 : OpTable 5 :=
  OpTable.ofFn (![![0, 1, 2, 3, 4], ![1, 0, 3, 4, 2], ![2, 3, 4, 0, 1], ![3, 4, 1, 2, 0], ![4, 2, 0, 1, 3]] :
    Fin 5 → Fin 5 → Fin 5)

/-- The loop structure of `loop5`. -/
instance : Loop loop5.Carrier := OpTable.loop loop5 (by decide) (0 : Fin 5) (by decide)

/-- The homomorphism from the free loop on one generator to `loop5` sending the generator to `2`. -/
def toLoop5 : FreeLoops 1 →ₙ* loop5.Carrier :=
  PresentedLoop.lift (fun _ => (2 : Fin 5)) fun _ _ h => h.elim

/-! In the free loop, `(xx)x ≠ x(xx)` and the generator is not the identity. -/

example : (FreeLoops.gen 0 * FreeLoops.gen 0) * FreeLoops.gen (0 : Fin 1) ≠
    FreeLoops.gen 0 * (FreeLoops.gen 0 * FreeLoops.gen 0) :=
  fun h => absurd (congrArg toLoop5 h) (by decide)

example : FreeLoops.gen (0 : Fin 1) ≠ 1 :=
  fun h => absurd (congrArg toLoop5 h) (by decide)

/-! The free commutative Moufang loop of exponent three: the generators commute and cube to the
identity, and the two generators of `F_2` are separated by the homomorphism to `(ℤ/3)²` sending them to
`(1, 0)` and `(0, 1)`. -/

example : FreeCommutativeMoufangLoopsExponent3.gen (0 : Fin 2) * FreeCommutativeMoufangLoopsExponent3.gen 1 =
    FreeCommutativeMoufangLoopsExponent3.gen 1 * FreeCommutativeMoufangLoopsExponent3.gen 0 :=
  Quotient.sound (QuasigroupTerm.Rel.of (Or.inr (Or.inl ⟨_, _, rfl, rfl⟩)))

example : FreeCommutativeMoufangLoopsExponent3.gen (0 : Fin 2) *
    (FreeCommutativeMoufangLoopsExponent3.gen 0 * FreeCommutativeMoufangLoopsExponent3.gen 0) = 1 :=
  Quotient.sound (QuasigroupTerm.Rel.of (Or.inr (Or.inr (Or.inr ⟨_, rfl, rfl⟩))))

/-- The group `(ℤ/3)²`, written multiplicatively. -/
abbrev C3sq : Type := Multiplicative (ZMod 3 × ZMod 3)

private theorem cube (x : C3sq) : x * (x * x) = 1 := by
  revert x; decide

/-- The homomorphism from `F_2` to `(ℤ/3)²` sending the generators to `(1, 0)` and `(0, 1)`. -/
def toC3sq : FreeCommutativeMoufangLoopsExponent3 2 →ₙ* C3sq :=
  PresentedLoop.lift (fun i => if i = 0 then Multiplicative.ofAdd (1, 0) else Multiplicative.ofAdd (0, 1))
    fun s t h => by
      rcases h with ⟨a, b, rfl, rfl⟩ | ⟨a, b, c, rfl, rfl⟩ | ⟨a, rfl, rfl⟩
      · exact mul_comm _ _
      · change (QuasigroupTerm.eval _ a * QuasigroupTerm.eval _ b) * (QuasigroupTerm.eval _ c * QuasigroupTerm.eval _ a) =
          QuasigroupTerm.eval _ a * ((QuasigroupTerm.eval _ b * QuasigroupTerm.eval _ c) * QuasigroupTerm.eval _ a)
        ac_rfl
      · exact cube _

example : FreeCommutativeMoufangLoopsExponent3.gen (0 : Fin 2) ≠ FreeCommutativeMoufangLoopsExponent3.gen 1 :=
  fun h => absurd (congrArg toC3sq h) (by decide)

end Catalogue.Tests.FreeLoops
