import Catalogue.Basic
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.List.Sort

/-! The Temperley-Lieb algebras and their maps: O000257 (Temperley-Lieb algebras), M000507
(Temperley-Lieb multiplication), and M000800 (Temperley-Lieb squaring).

A Temperley-Lieb diagram on `n` strands is a noncrossing perfect matching of `n` top and `n`
bottom points. Reading the points around the boundary of the rectangle, the top points from left
to right and then the bottom points from right to left, and writing `U` at the first point of
each pair and `D` at the second, turns a diagram into a Dyck word of semilength `n`, and every
Dyck word arises from exactly one diagram. The basis of `TL_n(δ)` is the diagrams in the
lexicographic order of their Dyck words with `U` before `D`, so that the identity diagram comes
first; there are `catalan n` of them. A diagram is stored as the list whose entry `x` is the
point matched with point `x`, where the points `0, …, n - 1` are the top points from left to
right and `n, …, 2n - 1` the bottom points from left to right. The product stacks two diagrams,
follows each strand from an outer point to the other end, and counts the closed loops formed in
the middle. No ring or algebra instance is given, since the associativity of this product is not
proved for all `n`; the tests check the products for `n = 2` and `n = 3`. -/

namespace Catalogue

open OpenTanuki Module

namespace TemperleyLiebAlgebras

/-- The Dyck words of semilength `n`, written with `true` for `U` and `false` for `D`, computed
with `f ≥ n` steps of the first-return decomposition `U w₁ D w₂`. -/
def dyckWordsAux : ℕ → ℕ → List (List Bool)
  | _, 0 => [[]]
  | 0, _ + 1 => []
  | f + 1, n + 1 =>
    (List.range (n + 1)).flatMap fun i =>
      (dyckWordsAux f (n - i)).flatMap fun w₁ =>
        (dyckWordsAux f i).map fun w₂ => true :: w₁ ++ false :: w₂

/-- The lexicographic order of words in `U` (`true`) and `D` (`false`) with `U` before `D`:
`wordLE u v` holds when `u` comes before `v` or equals it. -/
def wordLE : List Bool → List Bool → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: u, b :: v => if a = b then wordLE u v else a

/-- The Dyck words of semilength `n` in lexicographic order with `U` (`true`) before `D`
(`false`). -/
def dyckWords (n : ℕ) : List (List Bool) :=
  (dyckWordsAux n n).insertionSort fun u v => wordLE u v

/-- The pairs `(i, j)` of positions of a Dyck word `w` at which a `U` at `i` is matched with
the `D` at `j`, read from position `i₀` with the unmatched positions `s` of earlier letters
`U`. -/
def arcsAux : List Bool → ℕ → List ℕ → List (ℕ × ℕ)
  | [], _, _ => []
  | true :: w, i, s => arcsAux w (i + 1) (i :: s)
  | false :: w, i, o :: s => (o, i) :: arcsAux w (i + 1) s
  | false :: w, i, [] => arcsAux w (i + 1) []

/-- The matched pairs of positions of a Dyck word. -/
def arcs (w : List Bool) : List (ℕ × ℕ) :=
  arcsAux w 0 []

/-- The position around the boundary of the point `x`: the top point `x < n` is at position `x`,
and the bottom point `n + j` is at position `2n - 1 - j`. The map is its own inverse. -/
def boundary (n x : ℕ) : ℕ :=
  if x < n then x else 3 * n - 1 - x

/-- The diagram of a Dyck word `w` of semilength `n`: the list whose entry `x` is the point
matched with the point `x`. -/
def diagramOfWord (n : ℕ) (w : List Bool) : List ℕ :=
  (List.range (2 * n)).map fun x =>
    match (arcs w).find? (fun a => decide (a.1 = boundary n x ∨ a.2 = boundary n x)) with
    | some a => boundary n (if a.1 = boundary n x then a.2 else a.1)
    | none => x

/-- The basis diagram with index `a` of `TL_n(δ)`. -/
def diagram (n a : ℕ) : List ℕ :=
  diagramOfWord n ((dyckWords n).getD a [])

/-- The end of the strand through the diagram `d₁` placed above `d₂`, entered at the point `x`
of `d₁` (when `upper` holds) or of `d₂`, followed for at most `f` crossings of the middle row.
The bottom points of `d₁` are the top points of `d₂`; the strand ends at a top point of `d₁` or
at a bottom point of `d₂`. -/
def follow (n : ℕ) (d₁ d₂ : List ℕ) : ℕ → Bool → ℕ → ℕ
  | 0, _, x => x
  | f + 1, true, x =>
    let y := d₁.getD x 0
    if y < n then y else follow n d₁ d₂ f false (y - n)
  | f + 1, false, x =>
    let z := d₂.getD x 0
    if n ≤ z then z else follow n d₁ d₂ f true (n + z)

/-- The diagram `d₁ ∘ d₂` obtained by placing `d₁` above `d₂`: the matching of the top points of
`d₁` and the bottom points of `d₂` by the strands of the stacked diagrams. -/
def stack (n : ℕ) (d₁ d₂ : List ℕ) : List ℕ :=
  (List.range (2 * n)).map fun x => follow n d₁ d₂ (2 * n + 1) (decide (x < n)) x

/-- Walking around the middle row of `d₁` placed above `d₂` from the middle point `j`, alternately
through `d₁` (when `upper` holds) and `d₂`, for `f` steps: the least middle point met, or `none`
when the walk reaches an outer point. -/
def loopMin (n : ℕ) (d₁ d₂ : List ℕ) : ℕ → Bool → ℕ → ℕ → Option ℕ
  | 0, _, _, m => some m
  | f + 1, true, j, m =>
    let y := d₁.getD (n + j) 0
    if y < n then none else loopMin n d₁ d₂ f false (y - n) (min m (y - n))
  | f + 1, false, j, m =>
    let z := d₂.getD j 0
    if n ≤ z then none else loopMin n d₁ d₂ f true z (min m z)

/-- The number `κ(d₁, d₂)` of closed loops formed in the middle when `d₁` is placed above `d₂`:
the number of middle points that are the least point of their loop. -/
def loops (n : ℕ) (d₁ d₂ : List ℕ) : ℕ :=
  ((List.range n).filter fun j => loopMin n d₁ d₂ (2 * n) true j j = some j).length

/-- The structure constants of `TL_n(δ)` in the basis of diagrams: `d_a d_b := δ^κ(d_a, d_b) d_c`,
where `d_c := d_a ∘ d_b` is the diagram obtained by stacking `d_a` above `d_b`. -/
def tensor (n : ℕ) (F : Type*) [Field F] (δ : F) : Tensor (catalan n) (catalan n) (catalan n) F :=
  fun a b c =>
    if stack n (diagram n a) (diagram n b) = diagram n c then
      δ ^ loops n (diagram n a) (diagram n b)
    else 0

end TemperleyLiebAlgebras

/-- The Temperley-Lieb algebra `TL_n(δ)` over a field `F` with loop parameter `δ`: the algebra
with the basis of Temperley-Lieb diagrams on `n` strands, in which `d₁ d₂ := δ^κ(d₁, d₂) d₁ ∘ d₂`
for the diagram `d₁ ∘ d₂` obtained by stacking `d₁` above `d₂` and the number `κ(d₁, d₂)` of
closed loops formed. -/
abbrev TemperleyLiebAlgebras (n : ℕ) (F : Type*) [Field F] (δ : F) : Type _ :=
  StructAlg F (TemperleyLiebAlgebras.tensor n F δ)

/-- The basis of diagrams of `TL_n(δ)`, in the lexicographic order of their Dyck words. -/
noncomputable def TemperleyLiebAlgebras.basis (n : ℕ) (F : Type*) [Field F] (δ : F) :
    Basis (Fin (catalan n)) F (TemperleyLiebAlgebras n F δ) :=
  StructAlg.basis

namespace TemperleyLiebAlgebras

private theorem sum_map_range (g : ℕ → ℕ) (m : ℕ) :
    ((List.range m).map g).sum = ∑ i ∈ Finset.range m, g i := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-- The first-return decomposition gives `catalan n` Dyck words of semilength `n`. -/
theorem length_dyckWordsAux {f n : ℕ} (h : n ≤ f) : (dyckWordsAux f n).length = catalan n := by
  induction f generalizing n with
  | zero =>
    obtain rfl : n = 0 := Nat.le_zero.mp h
    simp [dyckWordsAux]
  | succ f ih =>
    cases n with
    | zero => simp [dyckWordsAux]
    | succ n =>
      simp only [dyckWordsAux, List.length_flatMap, List.length_map, List.map_const',
        List.sum_replicate, smul_eq_mul]
      rw [catalan_succ, ← Finset.sum_range (fun i => catalan i * catalan (n - i)), sum_map_range]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [ih (by omega), ih (by omega), mul_comm]

/-- There are `catalan n` Dyck words of semilength `n`, the dimension of `TL_n(δ)`. -/
theorem length_dyckWords (n : ℕ) : (dyckWords n).length = catalan n := by
  rw [dyckWords, List.length_insertionSort, length_dyckWordsAux le_rfl]

/-- The index `a` of a basis diagram of `TL_n(δ)`, given as a natural number below the number of
Dyck words of semilength `n`, which for small `n` is checked by `decide`. -/
def index (n a : ℕ) (h : a < (dyckWords n).length := by decide) : Fin (catalan n) :=
  ⟨a, length_dyckWords n ▸ h⟩

/-- The product of two basis diagrams `d_a d_b` is `δ^κ d_c` when stacking `d_a` above `d_b`
gives `d_c` with `κ` closed loops. For small `n` every hypothesis is checked by `decide`. -/
theorem basis_mul_basis {n : ℕ} {F : Type*} [Field F] (δ : F) {a b c κ : ℕ}
    (ha : a < (dyckWords n).length) (hb : b < (dyckWords n).length)
    (hc : c < (dyckWords n).length)
    (hstack : stack n (diagram n a) (diagram n b) = diagram n c)
    (hκ : loops n (diagram n a) (diagram n b) = κ)
    (hinj : ∀ k < (dyckWords n).length, diagram n k = diagram n c → k = c) :
    TemperleyLiebAlgebras.basis n F δ (index n a ha) * TemperleyLiebAlgebras.basis n F δ (index n b hb) =
      δ ^ κ • TemperleyLiebAlgebras.basis n F δ (index n c hc) := by
  refine StructAlg.ext fun k => ?_
  rw [TemperleyLiebAlgebras.basis, StructAlg.basis_mul_basis_apply, StructAlg.smul_apply,
    StructAlg.basis_apply]
  by_cases hk : index n c hc = k
  · subst hk
    simp [tensor, index, hstack, hκ]
  · have hk' : (k : ℕ) ≠ c := fun h => hk (Fin.ext h.symm)
    have : stack n (diagram n a) (diagram n b) ≠ diagram n k := fun h =>
      hk' (hinj k (by rw [length_dyckWords]; exact k.2) (h.symm.trans hstack))
    simp [tensor, index, this, Fin.ext_iff, Ne.symm hk']

end TemperleyLiebAlgebras

/-- Temperley-Lieb multiplication, the bilinear map `(x, y) ↦ xy` of `TL_n(δ)`. -/
noncomputable def temperleyLiebMultiplication (n : ℕ) (F : Type*) [Field F] (δ : F) :
    TemperleyLiebAlgebras n F δ →ₗ[F] TemperleyLiebAlgebras n F δ →ₗ[F] TemperleyLiebAlgebras n F δ :=
  LinearMap.mul F (TemperleyLiebAlgebras n F δ)

/-- Temperley-Lieb squaring `x ↦ x^2 := xx`: the coordinates of `x^2` in the basis of diagrams as
polynomials in the coordinates of `x`. -/
noncomputable def temperleyLiebSquaring (n : ℕ) (F : Type*) [Field F] (δ : F) :
    Fin (catalan n) → MvPolynomial (Fin (catalan n)) F :=
  diagonalPolynomial (TemperleyLiebAlgebras.basis n F δ) (TemperleyLiebAlgebras.basis n F δ)
    (LinearMap.mul F (TemperleyLiebAlgebras n F δ))

end Catalogue
