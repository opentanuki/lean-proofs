import Catalogue.MonsterGroup

/-! Checks of the definition of O000544 (Monster group) against the diagram `Y_{555}` of the record:
the diagram has fifteen edges, `a` is joined to `b_1`, `b_2`, `b_3` and to nothing else, the arms
are paths, and the joined pairs are the fifteen edges listed from the description. -/

namespace Catalogue.Tests.MonsterGroup

open Catalogue.MonsterGroup

/-- The diagram `Y_{555}` has sixteen nodes and fifteen edges, so it is a tree. -/
example : ((List.finRange 16).flatMap fun x =>
    (List.finRange 16).filter fun y => decide (x < y) && joined x y).length = 15 := by
  decide

/-- The node `a` is joined exactly to `b_1`, `b_2`, and `b_3` (nodes `1`, `6`, `11`). -/
example : (List.finRange 16).filter (joined 0) = [1, 6, 11] := by decide

/-- The first arm is the path `b_1 - c_1 - d_1 - e_1 - f_1`, whose end `f_1` is not joined to
`b_2`. -/
example : joined 1 2 ∧ joined 2 3 ∧ joined 3 4 ∧ joined 4 5 ∧ !joined 5 6 ∧ !joined 1 3 := by
  decide

/-- The pairs of nodes that the diagram joins, those whose product has order 3 in the Coxeter
group, are the fifteen edges of `Y_{555}` listed from the record's description; the other 105 pairs
of distinct nodes have products of order 2. -/
example : ((List.finRange 16).flatMap fun x =>
    ((List.finRange 16).filter fun y => decide (x < y) && joined x y).map fun y => (x.val, y.val)) =
    [(0, 1), (0, 6), (0, 11), (1, 2), (2, 3), (3, 4), (4, 5), (6, 7), (7, 8), (8, 9), (9, 10), (11, 12), (12, 13), (13, 14), (14, 15)] := by
  decide

/-- The number of pairs of distinct nodes that the diagram does not join is `120 - 15 = 105`. -/
example : ((List.finRange 16).flatMap fun x =>
    (List.finRange 16).filter fun y => decide (x < y) && !joined x y).length = 105 := by
  decide

end Catalogue.Tests.MonsterGroup
