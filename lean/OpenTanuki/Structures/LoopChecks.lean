import OpenTanuki.Structures.TableChecks
import OpenTanuki.Structures.LoopAutomorphic
import OpenTanuki.Structures.FiniteSubloop

/-! Checks of the defining equations of the loop varieties on a checked finite loop table. -/

namespace OpenTanuki.Structures.OpTable

variable {n : ℕ} (t : OpTable n) (hl : t.checkLatin = true)
  (e : t.Carrier) (he : t.checkIdentity e = true)

open Loop

private def allCarrier (t : OpTable n) (p : t.Carrier → Bool) : Bool := all p

private theorem allCarrier_eq_true (t : OpTable n) {p : t.Carrier → Bool} :
    allCarrier t p = true ↔ ∀ a : t.Carrier, p a = true :=
  all_eq_true (p := p)

/-- Test the middle Moufang identity at every triple. -/
def checkMoufang : Bool :=
  let _ : Loop t.Carrier := t.loop hl e he
  allCarrier t fun (x : t.Carrier) => allCarrier t fun (y : t.Carrier) => allCarrier t fun (z : t.Carrier) =>
    decide ((x * y) * (z * x) = x * ((y * z) * x))

/-- The table passes the check exactly when its loop satisfies the middle Moufang identity. -/
theorem checkMoufang_iff :
    let _ : Loop t.Carrier := t.loop hl e he
    t.checkMoufang hl e he = true ↔ IsMoufangLoop t.Carrier := by
  let _ : Loop t.Carrier := t.loop hl e he
  dsimp only
  simp only [checkMoufang, allCarrier_eq_true, decide_eq_true_eq]
  exact ⟨fun h => ⟨h⟩, fun h => h.moufang⟩

/-- Test the left Bol identity at every triple. -/
def checkLeftBol : Bool :=
  let _ : Loop t.Carrier := t.loop hl e he
  allCarrier t fun (x : t.Carrier) => allCarrier t fun (y : t.Carrier) => allCarrier t fun (z : t.Carrier) =>
    decide (x * (y * (x * z)) = (x * (y * x)) * z)

/-- The table passes the check exactly when its loop satisfies the left Bol identity. -/
theorem checkLeftBol_iff :
    let _ : Loop t.Carrier := t.loop hl e he
    t.checkLeftBol hl e he = true ↔ IsLeftBolLoop t.Carrier := by
  let _ : Loop t.Carrier := t.loop hl e he
  dsimp only
  simp only [checkLeftBol, allCarrier_eq_true, decide_eq_true_eq]
  exact ⟨fun h => ⟨h⟩, fun h => h.left_bol⟩

/-- Test the right Bol identity at every triple. -/
def checkRightBol : Bool :=
  let _ : Loop t.Carrier := t.loop hl e he
  allCarrier t fun (x : t.Carrier) => allCarrier t fun (y : t.Carrier) => allCarrier t fun (z : t.Carrier) =>
    decide (((z * x) * y) * x = z * ((x * y) * x))

/-- The table passes the check exactly when its loop satisfies the right Bol identity. -/
theorem checkRightBol_iff :
    let _ : Loop t.Carrier := t.loop hl e he
    t.checkRightBol hl e he = true ↔ IsRightBolLoop t.Carrier := by
  let _ : Loop t.Carrier := t.loop hl e he
  dsimp only
  simp only [checkRightBol, allCarrier_eq_true, decide_eq_true_eq]
  exact ⟨fun h => ⟨h⟩, fun h => h.right_bol⟩

/-- Test the central loop identity at every triple. -/
def checkC : Bool :=
  let _ : Loop t.Carrier := t.loop hl e he
  allCarrier t fun (x : t.Carrier) => allCarrier t fun (y : t.Carrier) => allCarrier t fun (z : t.Carrier) =>
    decide (x * (y * (y * z)) = ((x * y) * y) * z)

/-- The table passes the check exactly when its loop satisfies the central loop identity. -/
theorem checkC_iff :
    let _ : Loop t.Carrier := t.loop hl e he
    t.checkC hl e he = true ↔ IsCLoop t.Carrier := by
  let _ : Loop t.Carrier := t.loop hl e he
  dsimp only
  simp only [checkC, allCarrier_eq_true, decide_eq_true_eq]
  exact ⟨fun h => ⟨h⟩, fun h => h.c_identity⟩

/-- Test both inverse property equations on all pairs. -/
def checkIP : Bool :=
  let _ : Loop t.Carrier := t.loop hl e he
  allCarrier t fun (x : t.Carrier) => allCarrier t fun (y : t.Carrier) =>
    decide (leftInv x * (x * y) = y ∧ (y * x) * rightInv x = y)

/-- The inverse property check is sound and complete. -/
theorem checkIP_iff :
    let _ : Loop t.Carrier := t.loop hl e he
    t.checkIP hl e he = true ↔ IsIPLoop t.Carrier := by
  let _ : Loop t.Carrier := t.loop hl e he
  dsimp only
  simp only [checkIP, allCarrier_eq_true, decide_eq_true_eq]
  exact ⟨fun h => ⟨fun x y => (h x y).1, fun x y => (h x y).2⟩,
    fun h x y => ⟨h.left_inverse x y, h.right_inverse x y⟩⟩

/-- Test the two conjugacy closure equations on all triples. -/
def checkCC : Bool :=
  let _ : Loop t.Carrier := t.loop hl e he
  allCarrier t fun (x : t.Carrier) => allCarrier t fun (y : t.Carrier) => allCarrier t fun (z : t.Carrier) =>
    decide (x * (y * (x ∖ₗ z)) = (x * (y * rightInv x)) * z ∧
      ((z /ᵣ x) * y) * x = z * ((leftInv x * y) * x))

/-- The conjugacy closure check is sound and complete. -/
theorem checkCC_iff :
    let _ : Loop t.Carrier := t.loop hl e he
    t.checkCC hl e he = true ↔ IsCCLoop t.Carrier := by
  let _ : Loop t.Carrier := t.loop hl e he
  dsimp only
  simp only [checkCC, allCarrier_eq_true, decide_eq_true_eq]
  exact ⟨fun h => ⟨fun x y z => (h x y z).1, fun x y z => (h x y z).2⟩,
    fun h x y z => ⟨h.left_cc x y z, h.right_cc x y z⟩⟩

/-- Test the left Bol identity and the automorphic inverse property. -/
def checkBruck : Bool :=
  let _ : Loop t.Carrier := t.loop hl e he
  t.checkLeftBol hl e he &&
    allCarrier t fun (x : t.Carrier) => allCarrier t fun (y : t.Carrier) =>
      decide (rightInv (x * y) = rightInv x * rightInv y)

/-- The Bruck loop check is sound and complete. -/
theorem checkBruck_iff :
    let _ : Loop t.Carrier := t.loop hl e he
    t.checkBruck hl e he = true ↔ IsBruckLoop t.Carrier := by
  let _ : Loop t.Carrier := t.loop hl e he
  dsimp only
  simp only [checkBruck, Bool.and_eq_true, allCarrier_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h, hi⟩
    let _ := (t.checkLeftBol_iff hl e he).mp h
    exact isBruckLoop_of_isLeftBolLoop hi
  · intro h
    exact ⟨(t.checkLeftBol_iff hl e he).mpr h.toIsLeftBolLoop, h.automorphic_inverse⟩

/-- Check the normalized translations for the automorphic loop property. -/
def checkA : Bool :=
  let _ : Loop t.Carrier := t.loop hl e he
  allCarrier t fun a => allCarrier t fun b => allCarrier t fun x => allCarrier t fun y =>
    let l := normalizeTranslation (Quasigroup.mulLeft a) b
    let r := normalizeTranslation (Quasigroup.mulRight a) b
    decide (l (x * y) = l x * l y ∧ r (x * y) = r x * r y)

/-- The normalized-translation checker is sound and complete for automorphic loops. -/
theorem checkA_iff :
    let _ : Loop t.Carrier := t.loop hl e he
    t.checkA hl e he = true ↔ IsALoop t.Carrier := by
  let _ : Loop t.Carrier := t.loop hl e he
  dsimp only
  simp only [checkA, allCarrier_eq_true, decide_eq_true_eq, isALoop_iff_normalized_translations]

/-- Test associativity on the subloop generated by each pair of elements. -/
def checkDiassociative : Bool :=
  let _ : Loop t.Carrier := t.loop hl e he
  allCarrier t fun a => allCarrier t fun b =>
    let members := Subloop.finiteClosure ({a, b} : Finset t.Carrier)
    allCarrier t fun x => allCarrier t fun y => allCarrier t fun z =>
      decide (x ∈ members → y ∈ members → z ∈ members → (x * y) * z = x * (y * z))

/-- The generated-subloop test is equivalent to diassociativity. -/
theorem checkDiassociative_iff :
    let _ : Loop t.Carrier := t.loop hl e he
    t.checkDiassociative hl e he = true ↔ IsDiassociative t.Carrier := by
  let _ : Loop t.Carrier := t.loop hl e he
  dsimp only
  simp only [checkDiassociative, allCarrier_eq_true, decide_eq_true_eq,
    Subloop.mem_finiteClosure, Finset.coe_insert, Finset.coe_singleton]
  constructor
  · intro h
    exact ⟨fun a b => ⟨fun x y z => Subtype.ext (h a b x.val y.val z.val x.prop y.prop z.prop)⟩⟩
  · intro h a b x y z hx hy hz
    exact congrArg Subtype.val ((h.associative a b).assoc ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩)

end OpenTanuki.Structures.OpTable
