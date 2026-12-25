import OpenTanuki.Additivity.ExplicitPair.ProfileChecks.Recurrences

/-!
# Profile checks: certificates for the strip comparisons

Evaluating the strip recurrences in full is expensive, since each one ranges over every state of a
box and closes every pair table. A lower bound needs much less: one path of steps through the
states, and for each step one entry of a closed table, derived from a few base entries by the
closure inequalities. This module checks such certificates and proves the checks sound.

**Facts.** A fact `(d, x, y, v)` about a strip system `S` asserts that `v` is at most the entry
`(x, y)` of the closed table of direction `d` (`StripSystem.FactOK`). A list of closure steps is
checked in order (`checkFacts`), and each step derives a new fact from earlier ones.

* A base step gives the base pair bound at `(x, y)`, which is at most the closed entry.
* A row step from facts `v₁` at `(x - 1, y)` and `v₂` at `(k, y)`, with `x ≤ k`, gives
  `v₁ + ⌈(v₂ - v₁) / (k - x + 1)⌉`, by the closure inequality and monotonicity. A previous-row step
  gives `v₁` itself. Column steps are the transposes.

**Paths.** A path starts at a state `c` with a bound `v₀` on its rank bound and walks through
states by steps in single modes (`walkPath`). A step in mode `d` uses a fact of direction `d` at
the indices of the two other modes and adds the width step times the fact. If the path ends at the
last state, the final sum is at most the value of the system (`checkStrip_sound`).

**Profiles.** A profile certificate is a list of rows of natural numbers. The first row holds the
profile, the retained mode, and the kind of the starting bound of the image recurrence: zero, the
projected tangent bound, a bottom value at the start, or the bottom value of an extra start. The
other rows hold the image path and, where needed, a bottom path. `checkProfile` evaluates the
certificate with the Jacobian bounds `1851`, `2200` and `2116`, and `checkProfile_sound` shows that
an accepted certificate proves the strip comparison of its profile for all larger Jacobian bounds.
-/

namespace OpenTanuki.Additivity.ExplicitPair.ProfileCheck

/-- A fact `(d, x, y, v)`: a lower bound `v` for the entry `(x, y)` of the closed table of
direction `d`. -/
abbrev Fact : Type := ℕ × ℕ × ℕ × ℕ

namespace StripSystem

/-- The fact `(d, x, y, v)` is valid for `S`: the indices lie in the table of direction `d`, and `v`
is at most the closed entry. -/
def FactOK (S : StripSystem) (e : Fact) : Prop :=
  e.2.1 < S.size (otherFst e.1) ∧ e.2.2.1 < S.size (otherSnd e.1) ∧
    e.2.2.2 ≤ S.table e.1 e.2.1 e.2.2.1

end StripSystem

/-! ## Closure steps -/

/-- The fields of an encoded closure step: the kind (`0` base, `1` row, `2` previous row, `3`
column, `4` previous column), the direction `d`, the indices `x, y`, the far index `k`, and the
positions `a, b` of the facts it uses. -/
structure StepCode where
  /-- The kind of the step. -/
  kind : ℕ
  /-- The direction. -/
  d : ℕ
  /-- The first index. -/
  x : ℕ
  /-- The second index. -/
  y : ℕ
  /-- The far index. -/
  k : ℕ
  /-- The position of the first fact used. -/
  a : ℕ
  /-- The position of the second fact used. -/
  b : ℕ

/-- Decodes `kind + 8 (d + 4 (x + 16 (y + 16 (k + 16 (a + 65536 b)))))`. -/
def StepCode.decode (code : ℕ) : StepCode :=
  ⟨code % 8, code / 8 % 4, code / 32 % 16, code / 512 % 16, code / 8192 % 16,
    code / 131072 % 65536, code / 8589934592⟩

/-- The new fact of a row step from `e₁` at `(x - 1, y)` and `e₂` at `(k, y)` in direction `d`. -/
def rowFact (rows d x y k : ℕ) (e₁ e₂ : Fact) : Option Fact :=
  if e₁.1 = d ∧ e₁.2.1 + 1 = x ∧ e₁.2.2.1 = y ∧ e₂.1 = d ∧ e₂.2.1 = k ∧ e₂.2.2.1 = y ∧ x ≤ k ∧
      k < rows then
    some (d, x, y, e₁.2.2.2 + ceilDiv (e₂.2.2.2 - e₁.2.2.2) (k - x + 1))
  else none

/-- The new fact of a column step from `e₁` at `(x, y - 1)` and `e₂` at `(x, k)` in direction
`d`. -/
def colFact (cols d x y k : ℕ) (e₁ e₂ : Fact) : Option Fact :=
  if e₁.1 = d ∧ e₁.2.1 = x ∧ e₁.2.2.1 + 1 = y ∧ e₂.1 = d ∧ e₂.2.1 = x ∧ e₂.2.2.1 = k ∧ y ≤ k ∧
      k < cols then
    some (d, x, y, e₁.2.2.2 + ceilDiv (e₂.2.2.2 - e₁.2.2.2) (k - y + 1))
  else none

/-- The new fact of a previous-row step from `e₁` at `(x - 1, y)`. -/
def rowPrevFact (d x y : ℕ) (e₁ : Fact) : Option Fact :=
  if e₁.1 = d ∧ e₁.2.1 + 1 = x ∧ e₁.2.2.1 = y then some (d, x, y, e₁.2.2.2) else none

/-- The new fact of a previous-column step from `e₁` at `(x, y - 1)`. -/
def colPrevFact (d x y : ℕ) (e₁ : Fact) : Option Fact :=
  if e₁.1 = d ∧ e₁.2.1 = x ∧ e₁.2.2.1 + 1 = y then some (d, x, y, e₁.2.2.2) else none

/-- Applies one closure step to a list of facts, for the strip system with the given nodes and
pair bounds. -/
def stepFact (nodes : ℕ → List ℕ) (pair : ℕ → ℕ → ℕ → ℕ → ℕ) (facts : List Fact) (s : StepCode) :
    Option Fact :=
  let rows := (nodes (otherFst s.d)).length
  let cols := (nodes (otherSnd s.d)).length
  if s.x < rows ∧ s.y < cols then
    if s.kind = 0 then
      some (s.d, s.x, s.y, pair (otherFst s.d) (otherSnd s.d) ((nodes (otherFst s.d)).getD s.x 0)
        ((nodes (otherSnd s.d)).getD s.y 0))
    else if s.kind = 1 then
      match facts[s.a]?, facts[s.b]? with
      | some e₁, some e₂ => rowFact rows s.d s.x s.y s.k e₁ e₂
      | _, _ => none
    else if s.kind = 2 then
      match facts[s.a]? with
      | some e₁ => rowPrevFact s.d s.x s.y e₁
      | none => none
    else if s.kind = 3 then
      match facts[s.a]?, facts[s.b]? with
      | some e₁, some e₂ => colFact cols s.d s.x s.y s.k e₁ e₂
      | _, _ => none
    else if s.kind = 4 then
      match facts[s.a]? with
      | some e₁ => colPrevFact s.d s.x s.y e₁
      | none => none
    else none
  else none

/-- Applies a list of encoded closure steps in order, appending each new fact. -/
def checkFacts (nodes : ℕ → List ℕ) (pair : ℕ → ℕ → ℕ → ℕ → ℕ) :
    List Fact → List ℕ → Option (List Fact)
  | facts, [] => some facts
  | facts, code :: rest =>
    match stepFact nodes pair facts (StepCode.decode code) with
    | some e => checkFacts nodes pair (facts ++ [e]) rest
    | none => none

namespace StripSystem

variable (S : StripSystem)

theorem rowFact_ok {facts : List Fact} (hf : ∀ e ∈ facts, S.FactOK e) {d x y k : ℕ}
    {e₁ e₂ e : Fact} (h₁ : e₁ ∈ facts) (h₂ : e₂ ∈ facts) (hy : y < S.size (otherSnd d))
    (h : rowFact (S.size (otherFst d)) d x y k e₁ e₂ = some e) : S.FactOK e := by
  unfold rowFact at h
  split_ifs at h with hc
  obtain ⟨hd₁, hx, hy₁, hd₂, hk₂, hy₂, hxk, hk⟩ := hc
  cases h
  obtain ⟨-, -, hv₁⟩ := hf e₁ h₁
  obtain ⟨-, -, hv₂⟩ := hf e₂ h₂
  rw [hd₁, hy₁] at hv₁
  rw [hd₂, hk₂, hy₂] at hv₂
  refine ⟨show x < S.size (otherFst d) by omega, hy, ?_⟩
  show e₁.2.2.2 + ceilDiv (e₂.2.2.2 - e₁.2.2.2) (k - x + 1) ≤ S.table d x y
  have hrow := closeTable_row (S.base d) (i := x) (j := y) (k := k) (by omega) hxk hk hy
  rw [show x - 1 = e₁.2.1 by omega] at hrow
  exact le_trans (add_ceilDiv_sub_mono hv₁ hv₂ (by omega)) hrow

theorem colFact_ok {facts : List Fact} (hf : ∀ e ∈ facts, S.FactOK e) {d x y k : ℕ}
    {e₁ e₂ e : Fact} (h₁ : e₁ ∈ facts) (h₂ : e₂ ∈ facts) (hx : x < S.size (otherFst d))
    (h : colFact (S.size (otherSnd d)) d x y k e₁ e₂ = some e) : S.FactOK e := by
  unfold colFact at h
  split_ifs at h with hc
  obtain ⟨hd₁, hx₁, hy, hd₂, hx₂, hk₂, hyk, hk⟩ := hc
  cases h
  obtain ⟨-, -, hv₁⟩ := hf e₁ h₁
  obtain ⟨-, -, hv₂⟩ := hf e₂ h₂
  rw [hd₁, hx₁] at hv₁
  rw [hd₂, hx₂, hk₂] at hv₂
  refine ⟨hx, show y < S.size (otherSnd d) by omega, ?_⟩
  show e₁.2.2.2 + ceilDiv (e₂.2.2.2 - e₁.2.2.2) (k - y + 1) ≤ S.table d x y
  have hcol := closeTable_col (S.base d) (i := x) (j := y) (k := k) (by omega) hyk hk hx
  rw [show y - 1 = e₁.2.2.1 by omega] at hcol
  exact le_trans (add_ceilDiv_sub_mono hv₁ hv₂ (by omega)) hcol

theorem rowPrevFact_ok {facts : List Fact} (hf : ∀ e ∈ facts, S.FactOK e) {d x y : ℕ}
    {e₁ e : Fact} (h₁ : e₁ ∈ facts) (hx : x < S.size (otherFst d)) (hy : y < S.size (otherSnd d))
    (h : rowPrevFact d x y e₁ = some e) : S.FactOK e := by
  unfold rowPrevFact at h
  split_ifs at h with hc
  obtain ⟨hd₁, hx₁, hy₁⟩ := hc
  cases h
  obtain ⟨-, -, hv₁⟩ := hf e₁ h₁
  rw [hd₁, hy₁] at hv₁
  refine ⟨hx, hy, ?_⟩
  show e₁.2.2.2 ≤ S.table d x y
  have := closeTable_row_mono (S.base d) (i := x) (j := y) (by omega) hx hy
  rw [show x - 1 = e₁.2.1 by omega] at this
  exact le_trans hv₁ this

theorem colPrevFact_ok {facts : List Fact} (hf : ∀ e ∈ facts, S.FactOK e) {d x y : ℕ}
    {e₁ e : Fact} (h₁ : e₁ ∈ facts) (hx : x < S.size (otherFst d)) (hy : y < S.size (otherSnd d))
    (h : colPrevFact d x y e₁ = some e) : S.FactOK e := by
  unfold colPrevFact at h
  split_ifs at h with hc
  obtain ⟨hd₁, hx₁, hy₁⟩ := hc
  cases h
  obtain ⟨-, -, hv₁⟩ := hf e₁ h₁
  rw [hd₁, hx₁] at hv₁
  refine ⟨hx, hy, ?_⟩
  show e₁.2.2.2 ≤ S.table d x y
  have := closeTable_col_mono (S.base d) (i := x) (j := y) (by omega) hy hx
  rw [show y - 1 = e₁.2.2.1 by omega] at this
  exact le_trans hv₁ this

/-- Every closure step derives a valid fact from valid facts. -/
theorem stepFact_ok {facts : List Fact} (hf : ∀ e ∈ facts, S.FactOK e) {s : StepCode} {e : Fact}
    (h : stepFact S.nodes S.pair facts s = some e) : S.FactOK e := by
  unfold stepFact at h
  simp only at h
  split_ifs at h with hxy h0 h1 h2 h3 h4
  · cases h
    exact ⟨hxy.1, hxy.2, closeTable_ge (S.base s.d) hxy.1 hxy.2⟩
  · split at h
    · exact S.rowFact_ok hf (List.mem_of_getElem? ‹_›) (List.mem_of_getElem? ‹_›) hxy.2 h
    · cases h
  · split at h
    · exact S.rowPrevFact_ok hf (List.mem_of_getElem? ‹_›) hxy.1 hxy.2 h
    · cases h
  · split at h
    · exact S.colFact_ok hf (List.mem_of_getElem? ‹_›) (List.mem_of_getElem? ‹_›) hxy.1 h
    · cases h
  · split at h
    · exact S.colPrevFact_ok hf (List.mem_of_getElem? ‹_›) hxy.1 hxy.2 h
    · cases h

/-- Checking a list of closure steps from valid facts gives valid facts. -/
theorem checkFacts_ok : ∀ (codes : List ℕ) {facts facts' : List Fact},
    (∀ e ∈ facts, S.FactOK e) → checkFacts S.nodes S.pair facts codes = some facts' →
    ∀ e ∈ facts', S.FactOK e := by
  intro codes
  induction codes with
  | nil =>
    intro facts facts' hf h
    cases h
    exact hf
  | cons code rest ih =>
    intro facts facts' hf h
    unfold checkFacts at h
    split at h
    · rename_i e he
      refine ih (fun e' he' => ?_) h
      rcases List.mem_append.1 he' with he' | he'
      · exact hf e' he'
      · rw [List.mem_singleton.1 he']
        exact S.stepFact_ok hf he
    · cases h

end StripSystem

/-! ## Paths -/

/-- The step from node `x - 1` to node `x` of mode `i`, for the given nodes. -/
def nodeStep (nodes : ℕ → List ℕ) (i x : ℕ) : ℕ := (nodes i).getD x 0 - (nodes i).getD (x - 1) 0

/-- One step of a path from the state `c` with bound `v`: the code `d + 4 a` uses the fact at
position `a`, which must be of direction `d` at the indices of the two other modes. -/
def walkStep (nodes : ℕ → List ℕ) (facts : List Fact) (c : ℕ × ℕ × ℕ) (v code : ℕ) :
    Option ((ℕ × ℕ × ℕ) × ℕ) :=
  match facts[code / 4]? with
  | none => none
  | some e =>
    if e.1 = 0 ∧ code % 4 = 0 ∧ e.2.1 = c.2.1 ∧ e.2.2.1 = c.2.2 then
      some ((c.1 + 1, c.2.1, c.2.2), v + nodeStep nodes 0 (c.1 + 1) * e.2.2.2)
    else if e.1 = 1 ∧ code % 4 = 1 ∧ e.2.1 = c.1 ∧ e.2.2.1 = c.2.2 then
      some ((c.1, c.2.1 + 1, c.2.2), v + nodeStep nodes 1 (c.2.1 + 1) * e.2.2.2)
    else if e.1 = 2 ∧ code % 4 = 2 ∧ e.2.1 = c.1 ∧ e.2.2.1 = c.2.1 then
      some ((c.1, c.2.1, c.2.2 + 1), v + nodeStep nodes 2 (c.2.2 + 1) * e.2.2.2)
    else none

/-- A path of steps from the state `c` with bound `v`. -/
def walkPath (nodes : ℕ → List ℕ) (facts : List Fact) :
    ℕ × ℕ × ℕ → ℕ → List ℕ → Option ((ℕ × ℕ × ℕ) × ℕ)
  | c, v, [] => some (c, v)
  | c, v, code :: rest =>
    match walkStep nodes facts c v code with
    | some cv => walkPath nodes facts cv.1 cv.2 rest
    | none => none

/-- Decodes the state `c₀ + 16 (c₁ + 16 c₂)`. -/
def decodeState (s : ℕ) : ℕ × ℕ × ℕ := (s % 16, s / 16 % 16, s / 256)

/-- Checks the closure steps and the path of a certificate of a strip system, from the start
`start` with bound `v₀`, and returns the final bound if the path ends at the last state. -/
def checkStrip (nodes : ℕ → List ℕ) (pair : ℕ → ℕ → ℕ → ℕ → ℕ) (start : ℕ)
    (factCodes stepCodes : List ℕ) (v₀ : ℕ) : Option ℕ :=
  match checkFacts nodes pair [] factCodes with
  | none => none
  | some facts =>
    match walkPath nodes facts (decodeState start) v₀ stepCodes with
    | none => none
    | some cv =>
      if cv.1 = ((nodes 0).length - 1, (nodes 1).length - 1, (nodes 2).length - 1) then some cv.2
      else none

namespace StripSystem

variable (S : StripSystem)

theorem walkStep_sound {facts : List Fact} (hf : ∀ e ∈ facts, S.FactOK e) {c c' : ℕ × ℕ × ℕ}
    {v v' code : ℕ} (hv : v ≤ S.rank c.1 c.2.1 c.2.2)
    (h : walkStep S.nodes facts c v code = some (c', v')) : v' ≤ S.rank c'.1 c'.2.1 c'.2.2 := by
  unfold walkStep at h
  split at h
  · cases h
  · rename_i e he
    obtain ⟨-, -, hw⟩ := hf e (List.mem_of_getElem? he)
    split_ifs at h with h0 h1 h2
    · cases h
      have := S.rank_step₀ c.1 c.2.1 c.2.2
      rw [h0.1, h0.2.2.1, h0.2.2.2] at hw
      exact le_trans (Nat.add_le_add hv (Nat.mul_le_mul_left _ hw)) this
    · cases h
      have := S.rank_step₁ c.1 c.2.1 c.2.2
      rw [h1.1, h1.2.2.1, h1.2.2.2] at hw
      exact le_trans (Nat.add_le_add hv (Nat.mul_le_mul_left _ hw)) this
    · cases h
      have := S.rank_step₂ c.1 c.2.1 c.2.2
      rw [h2.1, h2.2.2.1, h2.2.2.2] at hw
      exact le_trans (Nat.add_le_add hv (Nat.mul_le_mul_left _ hw)) this

theorem walkPath_sound {facts : List Fact} (hf : ∀ e ∈ facts, S.FactOK e) :
    ∀ (codes : List ℕ) {c c' : ℕ × ℕ × ℕ} {v v' : ℕ}, v ≤ S.rank c.1 c.2.1 c.2.2 →
    walkPath S.nodes facts c v codes = some (c', v') → v' ≤ S.rank c'.1 c'.2.1 c'.2.2 := by
  intro codes
  induction codes with
  | nil =>
    intro c c' v v' hv h
    cases h
    exact hv
  | cons code rest ih =>
    intro c c' v v' hv h
    unfold walkPath at h
    split at h
    · rename_i cv hcv
      exact ih (S.walkStep_sound hf hv hcv) h
    · cases h

/-- Soundness of a strip certificate: if the start bound `v₀` is at most the rank bound at the
start state and the certificate is accepted with final bound `v`, then `v` is at most the value of
the system. -/
theorem checkStrip_sound {start : ℕ} {factCodes stepCodes : List ℕ} {v₀ v : ℕ}
    (hv₀ : v₀ ≤ S.rank (decodeState start).1 (decodeState start).2.1 (decodeState start).2.2)
    (h : checkStrip S.nodes S.pair start factCodes stepCodes v₀ = some v) : v ≤ S.value := by
  unfold checkStrip at h
  split at h
  · cases h
  · rename_i facts hfacts
    have hf := S.checkFacts_ok factCodes (fun e he => by simp at he) hfacts
    split at h
    · cases h
    · rename_i cv hcv
      split_ifs at h with htop
      cases h
      have := S.walkPath_sound hf stepCodes hv₀ (c' := cv.1) (v' := cv.2) (by rw [hcv])
      rw [htop] at this
      exact this

/-- Soundness of a strip certificate checked with explicit nodes and pair bounds equal to those of
`S`. -/
theorem checkStrip_sound' {nodes : ℕ → List ℕ} {pair : ℕ → ℕ → ℕ → ℕ → ℕ} (hn : S.nodes = nodes)
    (hp : S.pair = pair) {start : ℕ} {factCodes stepCodes : List ℕ} {v₀ v : ℕ}
    (hv₀ : v₀ ≤ S.rank (decodeState start).1 (decodeState start).2.1 (decodeState start).2.2)
    (h : checkStrip nodes pair start factCodes stepCodes v₀ = some v) : v ≤ S.value := by
  subst hn hp
  exact S.checkStrip_sound hv₀ h

end StripSystem

/-! ## Bottom and profile certificates -/

/-- The nodes `0, 1, …, w_i` of the quotient boxes. -/
def bottomNodes (w : Profile) : ℕ → List ℕ := fun i => List.range (w.get i + 1)

/-- The nodes `0, 1, …, p_i` of the image recurrence, or only `p_i` for the retained mode. -/
def imageNodes (p : Profile) (keep : Option ℕ) : ℕ → List ℕ :=
  fun i => if keep = some i then [p.get i] else List.range (p.get i + 1)

theorem bottomSystem_nodes (J₁ J₂ : ℕ) (p w : Profile) (keep : Option ℕ) (source : ℕ) :
    (bottomSystem J₁ J₂ p w keep source).nodes = bottomNodes w := rfl

theorem bottomSystem_pair (J₁ J₂ : ℕ) (p w : Profile) (keep : Option ℕ) (source : ℕ) :
    (bottomSystem J₁ J₂ p w keep source).pair = bottomPair p keep source := rfl

theorem bottomSystem_seed_node (J₁ J₂ : ℕ) (p w : Profile) (keep : Option ℕ) (source : ℕ)
    (c₀ c₁ c₂ : ℕ) :
    (bottomSystem J₁ J₂ p w keep source).seed ((bottomSystem J₁ J₂ p w keep source).node 0 c₀)
        ((bottomSystem J₁ J₂ p w keep source).node 1 c₁)
        ((bottomSystem J₁ J₂ p w keep source).node 2 c₂) =
      bottomSeed J₁ J₂ p keep source ((bottomNodes w 0).getD c₀ 0) ((bottomNodes w 1).getD c₁ 0)
        ((bottomNodes w 2).getD c₂ 0) := rfl

theorem imageSystem_nodes (J₁ J₂ : ℕ) (p : Profile) (keep : Option ℕ) (initial : ℕ) :
    (imageSystem J₁ J₂ p keep initial).nodes = imageNodes p keep := rfl

theorem imageSystem_pair (J₁ J₂ : ℕ) (p : Profile) (keep : Option ℕ) (initial : ℕ) :
    (imageSystem J₁ J₂ p keep initial).pair = imagePair p := rfl

/-- Checks a certificate of the recurrence in quotient boxes, with the seed at its start state
evaluated directly. -/
def checkBottom (J₁ J₂ : ℕ) (p w : Profile) (keep : Option ℕ) (source start : ℕ)
    (factCodes stepCodes : List ℕ) : Option ℕ :=
  let c := decodeState start
  checkStrip (bottomNodes w) (bottomPair p keep source) start factCodes stepCodes
    (bottomSeed J₁ J₂ p keep source ((bottomNodes w 0).getD c.1 0) ((bottomNodes w 1).getD c.2.1 0)
      ((bottomNodes w 2).getD c.2.2 0))

theorem bottomSeed_mono {J₁ J₂ J₁' J₂' : ℕ} (h₁ : J₁ ≤ J₁') (h₂ : J₂ ≤ J₂') (p : Profile)
    (keep : Option ℕ) (source a b c : ℕ) :
    bottomSeed J₁ J₂ p keep source a b c ≤ bottomSeed J₁' J₂' p keep source a b c := by
  unfold bottomSeed
  simp only
  split_ifs <;> omega

/-- Soundness of a bottom certificate: its bound is at most the bottom value for all larger
Jacobian bounds. -/
theorem checkBottom_sound {J₁ J₂ J₁' J₂' : ℕ} (h₁ : J₁ ≤ J₁') (h₂ : J₂ ≤ J₂') {p w : Profile}
    {keep : Option ℕ} {source start : ℕ} {factCodes stepCodes : List ℕ} {v : ℕ}
    (h : checkBottom J₁ J₂ p w keep source start factCodes stepCodes = some v) :
    v ≤ bottom J₁' J₂' p w keep source := by
  unfold checkBottom at h
  refine (bottomSystem J₁' J₂' p w keep source).checkStrip_sound'
    (bottomSystem_nodes J₁' J₂' p w keep source) (bottomSystem_pair J₁' J₂' p w keep source) ?_ h
  refine le_trans (bottomSeed_mono h₁ h₂ p keep source _ _ _) ?_
  rw [← bottomSystem_seed_node J₁' J₂' p w keep source]
  exact (bottomSystem J₁' J₂' p w keep source).seed_le_rank _ _ _

/-- The profile of a certificate. -/
def certProfile (cert : List (List ℕ)) : Profile :=
  let h := cert.getD 0 []
  (h.getD 0 0, h.getD 1 0, h.getD 2 0)

/-- The starting bound of the image recurrence without a retained mode, by the kind `kind` of the
certificate: `0` zero; `1` the projected tangent bound with `J(n, q) = 1851` at the start; `2` a
bottom value at the start; `3` the bottom value of the extra start number `arg`. -/
def imageStart (p : Profile) (kind arg : ℕ) (c : ℕ × ℕ × ℕ) (bStart : ℕ)
    (bFacts bSteps : List ℕ) : Option ℕ :=
  if kind = 0 then some 0
  else if kind = 1 then
    if c = (0, 0, 0) then some (1851 + prod3 (corank p) - prod3 width) else none
  else if kind = 2 then
    if c = (0, 0, 0) then checkBottom 2200 2116 p (stripWidths p none) none 0 bStart bFacts bSteps
    else none
  else if kind = 3 then
    match (extraSeeds p)[arg]? with
    | some e =>
      if c = e.state ∧ e.state.1 ≤ p.1 ∧ e.state.2.1 ≤ p.2.1 ∧ e.state.2.2 ≤ p.2.2 then
        checkBottom 2200 2116 e.caps e.widths (some e.mode) e.source bStart bFacts bSteps
      else none
    | none => none
  else none

/-- Checks a profile certificate with the Jacobian bounds `1851`, `2200` and `2116`. -/
def checkProfile (cert : List (List ℕ)) : Bool :=
  let h := cert.getD 0 []
  let p := certProfile cert
  let keepCode := h.getD 3 0
  let imgStart := (cert.getD 1 []).getD 0 0
  let imgFacts := cert.getD 2 []
  let imgSteps := cert.getD 3 []
  let bStart := (cert.getD 4 []).getD 0 0
  let bFacts := cert.getD 5 []
  let bSteps := cert.getD 6 []
  if keepCode = 0 then
    match imageStart p (h.getD 4 0) (h.getD 5 0) (decodeState imgStart) bStart bFacts bSteps with
    | some v₀ =>
      match checkStrip (imageNodes p none) (imagePair p) imgStart imgFacts imgSteps v₀ with
      | some v => decide (threshold p < v)
      | none => false
    | none => false
  else if keepCode ≤ 3 then
    let keep := some (keepCode - 1)
    match checkBottom 2200 2116 p (stripWidths p keep) keep (stripSource keep) bStart bFacts bSteps
      with
    | some inside =>
      match checkStrip (imageNodes p keep) (imagePair p) imgStart imgFacts imgSteps 0 with
      | some v => decide (threshold p < inside + v)
      | none => false
    | none => false
  else false

/-! ## Soundness of profile certificates -/

theorem le_imageSeed {J₁ J₂ : ℕ} {p : Profile} {keep : Option ℕ} {initial : ℕ} {w : Profile}
    {v : ℕ} (h : (w, v) ∈ (mk3 fun i => if keep = some i then p.get i else 0, initial) ::
      (if keep = none then (extraSeeds p).map fun e =>
        (e.state, bottom J₁ J₂ e.caps e.widths (some e.mode) e.source) else [])) :
    v ≤ imageSeed J₁ J₂ p keep initial w := by
  unfold imageSeed
  refine le_maxList_of_mem (List.mem_filterMap.2 ⟨(w, v), h, ?_⟩)
  simp

/-- Without a retained mode, the seed of the image recurrence at the start is at least the initial
bound. -/
theorem initial_le_imageSeed (J₁ J₂ : ℕ) (p : Profile) (initial : ℕ) :
    initial ≤ imageSeed J₁ J₂ p none initial (0, 0, 0) := by
  refine le_imageSeed (List.mem_cons.2 (Or.inl ?_))
  simp [mk3]

/-- Without a retained mode, the seed of the image recurrence at the state of an extra start is at
least the bottom value of that start. -/
theorem bottom_le_imageSeed (J₁ J₂ : ℕ) (p : Profile) (initial : ℕ) {e : ExtraSeed}
    (he : e ∈ extraSeeds p) :
    bottom J₁ J₂ e.caps e.widths (some e.mode) e.source ≤ imageSeed J₁ J₂ p none initial e.state := by
  refine le_imageSeed (List.mem_cons_of_mem _ ?_)
  simp only
  exact List.mem_map.2 ⟨e, he, rfl⟩

theorem imageSystem_node {J₁ J₂ : ℕ} {p : Profile} {initial : ℕ} {i x : ℕ}
    (hx : x ≤ p.get i) : (imageSystem J₁ J₂ p none initial).node i x = x := by
  simp [StripSystem.node, imageSystem, List.getD_eq_getElem?_getD, Nat.lt_succ_of_le hx]

/-- The rank bound of the image recurrence without a retained mode, at a state `c ≤ p`, is at least
its seed at the box `c`. -/
theorem imageSeed_le_rank (J₁ J₂ : ℕ) (p : Profile) (initial : ℕ) {c : ℕ × ℕ × ℕ}
    (h₀ : c.1 ≤ p.1) (h₁ : c.2.1 ≤ p.2.1) (h₂ : c.2.2 ≤ p.2.2) :
    imageSeed J₁ J₂ p none initial c ≤ (imageSystem J₁ J₂ p none initial).rank c.1 c.2.1 c.2.2 := by
  have := (imageSystem J₁ J₂ p none initial).seed_le_rank c.1 c.2.1 c.2.2
  rwa [imageSystem_node (i := 0) h₀, imageSystem_node (i := 1) h₁,
    imageSystem_node (i := 2) h₂] at this

/-- Soundness of the starting bound of the image recurrence without a retained mode. -/
theorem imageStart_sound {J₀ J₁ J₂ : ℕ} (h₀ : 1851 ≤ J₀) (h₁ : 2200 ≤ J₁) (h₂ : 2116 ≤ J₂)
    {p : Profile} {kind arg : ℕ} {c : ℕ × ℕ × ℕ} {bStart : ℕ} {bFacts bSteps : List ℕ} {v₀ : ℕ}
    (h : imageStart p kind arg c bStart bFacts bSteps = some v₀) :
    v₀ ≤ (imageSystem J₁ J₂ p none (stripInside J₀ J₁ J₂ p none)).rank c.1 c.2.1 c.2.2 := by
  have hinit : stripInside J₀ J₁ J₂ p none ≤
      (imageSystem J₁ J₂ p none (stripInside J₀ J₁ J₂ p none)).rank 0 0 0 :=
    le_trans (initial_le_imageSeed J₁ J₂ p _)
      (imageSeed_le_rank J₁ J₂ p _ (c := (0, 0, 0)) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
  have hinside : stripInside J₀ J₁ J₂ p none =
      max (bottom J₁ J₂ p (stripWidths p none) none 0) (J₀ + prod3 (corank p) - prod3 width) := by
    simp [stripInside, stripSource]
  unfold imageStart at h
  split_ifs at h with hk0 hk1 hc1 hk2 hc2 hk3
  · cases h
    exact Nat.zero_le _
  · have hv := Option.some.inj h
    subst hv hc1
    refine le_trans ?_ hinit
    rw [hinside]
    exact le_trans (by omega) (le_max_right _ _)
  · subst hc2
    refine le_trans ?_ hinit
    rw [hinside]
    exact le_trans (checkBottom_sound h₁ h₂ h) (le_max_left _ _)
  · split at h
    · rename_i e he
      split_ifs at h with hc
      obtain ⟨hc, hs₀, hs₁, hs₂⟩ := hc
      subst hc
      exact le_trans (checkBottom_sound h₁ h₂ h) (le_trans
        (bottom_le_imageSeed J₁ J₂ p _ (List.mem_of_getElem? he)) (imageSeed_le_rank J₁ J₂ p _ hs₀ hs₁ hs₂))
    · cases h

/-- Soundness of profile certificates: if `checkProfile` accepts a certificate, then its profile
passes the strip comparison for all Jacobian bounds `J₀ ≥ 1851`, `J₁ ≥ 2200` and `J₂ ≥ 2116`. -/
theorem checkProfile_sound {cert : List (List ℕ)} (h : checkProfile cert = true) {J₀ J₁ J₂ : ℕ}
    (h₀ : 1851 ≤ J₀) (h₁ : 2200 ≤ J₁) (h₂ : 2116 ≤ J₂) :
    StripComparison J₀ J₁ J₂ (certProfile cert) := by
  unfold checkProfile at h
  simp only at h
  generalize certProfile cert = p at h ⊢
  split_ifs at h with hk0 hk3
  · -- no retained mode
    split at h
    · rename_i v₀ hv₀
      split at h
      · rename_i v hv
        refine ⟨none, List.mem_cons_self .., Or.inl ?_⟩
        have hval := (imageSystem J₁ J₂ p none (stripInside J₀ J₁ J₂ p none)).checkStrip_sound'
          (imageSystem_nodes ..) (imageSystem_pair ..) (imageStart_sound h₀ h₁ h₂ hv₀) hv
        have hdim : stripDimension J₀ J₁ J₂ p none =
            (imageSystem J₁ J₂ p none (stripInside J₀ J₁ J₂ p none)).value := rfl
        rw [hdim]
        exact lt_of_lt_of_le (of_decide_eq_true h) hval
      · cases h
    · cases h
  · -- a retained mode
    split at h
    · rename_i inside hin
      split at h
      · rename_i v hv
        generalize hkc : (cert.getD 0 []).getD 3 0 = kc at hk0 hk3 hin hv
        have hmem : some (kc - 1) ∈ [none, some 0, some 1, some 2] := by
          simp only [List.mem_cons, Option.some.injEq, reduceCtorEq, false_or, List.not_mem_nil,
            or_false]
          omega
        refine ⟨some (kc - 1), hmem, Or.inl ?_⟩
        have hval := (imageSystem J₁ J₂ p (some (kc - 1)) 0).checkStrip_sound'
          (imageSystem_nodes ..) (imageSystem_pair ..) (Nat.zero_le _) hv
        have hin' : inside ≤ stripInside J₀ J₁ J₂ p (some (kc - 1)) := checkBottom_sound h₁ h₂ hin
        have hdim : stripDimension J₀ J₁ J₂ p (some (kc - 1)) =
            stripInside J₀ J₁ J₂ p (some (kc - 1)) +
              (imageSystem J₁ J₂ p (some (kc - 1)) 0).value := rfl
        rw [hdim]
        exact lt_of_lt_of_le (of_decide_eq_true h) (Nat.add_le_add hin' hval)
      · cases h
    · cases h

end OpenTanuki.Additivity.ExplicitPair.ProfileCheck
