import OpenTanuki.Structures.LoopAutomorphic
import OpenTanuki.Structures.LoopConstructions

/-! The catalogue's loop varieties and the simplicity predicate for loops. -/

namespace Catalogue.Properties

open OpenTanuki.Structures

export OpenTanuki.Structures (IsMoufangLoop IsLeftBolLoop IsRightBolLoop IsBruckLoop
  IsIPLoop IsCLoop IsCCLoop IsALoop IsDiassociative)

/-- A simple loop is nontrivial and has only the identity subloop and the whole loop as normal
subloops. -/
def IsSimpleLoop (L : Type*) [Loop L] : Prop :=
  Nontrivial L ∧ ∀ S : Subloop L, S.Normal → ((S : Set L) = {1} ∨ (S : Set L) = Set.univ)

end Catalogue.Properties
