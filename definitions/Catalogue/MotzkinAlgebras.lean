import Catalogue.Maps.TemperleyLiebAntiInvolution

/-! The Motzkin algebras and their maps: O000258 (Motzkin algebras), M000508 (Motzkin
multiplication), M000802 (Motzkin algebra squaring), M000803 (Motzkin algebra commutator), and
M000901 (Motzkin algebra anti-involution).

A Motzkin diagram on `n` strands is a planar matching of some of the `n` top and `n` bottom points.
As for the Temperley-Lieb algebras of `Catalogue.TemperleyLiebAlgebras`, a diagram is stored as the
list whose entry `x` is the point matched with `x`, or `x` itself when `x` lies on no edge, where
the points `0, …, n - 1` are the top points and `n, …, 2n - 1` the bottom points, both from left to
right. Reading the points around the boundary, the top points from left to right and then the bottom
points from right to left, and writing `U` at the first point of each edge, `D` at the second, and
`F` at a point on no edge, turns a diagram into a Motzkin word of length `2n`. The basis is defined
from the words: `diagramOfWord` turns each Motzkin word into a diagram. That this lists every
Motzkin diagram exactly once is the standard bijection, not proved here; the tests check it for
`n = 2` against an enumeration of the planar partial matchings. As in the record, the diagrams are
ordered by their words, lexicographically with `U` before `F` before `D`, so that the identity comes
first, and the number of words is proved to be `motzkinNumber (2n)` (`length_words`). The letters
`U`, `F`, `D` are written `0`, `1`, `2`. The product stacks two diagrams, follows each strand from
an outer point until it reaches another outer point or ends at a middle point on a single edge, and
counts the closed loops formed in the middle; paths that end inside the middle row are deleted with
the factor `1`. No ring or algebra instance is given, since the associativity of this product is not
proved; the tests check selected products for `n = 2` and `n = 3`. -/

namespace Catalogue

open OpenTanuki Module

/-- The Motzkin numbers, `M_0 := 1` and `M_{k+1} := M_k + ∑_{i < k} M_{k-1-i} M_i`, the numbers of
Motzkin words of length `k`. -/
def motzkinNumber : ℕ → ℕ
  | 0 => 1
  | k + 1 => motzkinNumber k + ∑ i : Fin k,
      have := i.2
      motzkinNumber (k - 1 - i) * motzkinNumber i

namespace MotzkinAlgebras

/-- The Motzkin words of length `k` in the letters `U = 0`, `F = 1`, `D = 2`, computed with
`f ≥ k` steps of the first-letter decomposition `F w` or `U w₁ D w₂`. -/
def wordsAux : ℕ → ℕ → List (List ℕ)
  | _, 0 => [[]]
  | 0, _ + 1 => []
  | f + 1, k + 1 =>
    (wordsAux f k).map (1 :: ·) ++
      (List.range k).flatMap fun i =>
        (wordsAux f (k - 1 - i)).flatMap fun w₁ =>
          (wordsAux f i).map fun w₂ => 0 :: w₁ ++ 2 :: w₂

/-- The lexicographic order of words of natural numbers: `wordLE u v` holds when `u` comes before
`v` or equals it. -/
def wordLE : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: u, b :: v => if a = b then wordLE u v else decide (a < b)

/-- The Motzkin words of length `k` in lexicographic order with `U = 0` before `F = 1` before
`D = 2`. -/
def words (k : ℕ) : List (List ℕ) :=
  (wordsAux k k).insertionSort fun u v => wordLE u v

/-- The pairs `(i, j)` of positions of a Motzkin word `w` at which a `U` at `i` is matched with
the `D` at `j`, read from position `i` with the unmatched positions `s` of earlier letters `U`. -/
def arcsAux : List ℕ → ℕ → List ℕ → List (ℕ × ℕ)
  | [], _, _ => []
  | 0 :: w, i, s => arcsAux w (i + 1) (i :: s)
  | 2 :: w, i, o :: s => (o, i) :: arcsAux w (i + 1) s
  | _ :: w, i, s => arcsAux w (i + 1) s

/-- The diagram of a Motzkin word `w` of length `2n`: the list whose entry `x` is the point
matched with the point `x`, or `x` when the letter at the position of `x` around the boundary is
`F`. -/
def diagramOfWord (n : ℕ) (w : List ℕ) : List ℕ :=
  (List.range (2 * n)).map fun x =>
    let p := TemperleyLiebAlgebras.boundary n x
    match (arcsAux w 0 []).find? (fun a => decide (a.1 = p ∨ a.2 = p)) with
    | some a => TemperleyLiebAlgebras.boundary n (if a.1 = p then a.2 else a.1)
    | none => x

/-- The basis diagram with index `a` of `M_n(x)`. -/
def diagram (n a : ℕ) : List ℕ :=
  diagramOfWord n ((words (2 * n)).getD a [])

/-- The end of the strand through the diagram `d₁` placed above `d₂`, entered at the point `x`
of `d₁` (when `upper` holds) or of `d₂`, followed for at most `f` crossings of the middle row:
`some y` for the outer point `y` it reaches, a top point of `d₁` or a bottom point of `d₂`, and
`none` when it ends at a point on no further edge. The bottom points of `d₁` are the top points of
`d₂`. -/
def follow (n : ℕ) (d₁ d₂ : List ℕ) : ℕ → Bool → ℕ → Option ℕ
  | 0, _, _ => none
  | f + 1, true, x =>
    let y := d₁.getD x 0
    if y = x then none else if y < n then some y else follow n d₁ d₂ f false (y - n)
  | f + 1, false, x =>
    let z := d₂.getD x 0
    if z = x then none else if n ≤ z then some z else follow n d₁ d₂ f true (n + z)

/-- The diagram `d₃` obtained by placing `d₁` above `d₂`: two outer points are joined when a path
through the middle row connects them, and an outer point whose path ends in the middle row lies on
no edge. -/
def stack (n : ℕ) (d₁ d₂ : List ℕ) : List ℕ :=
  (List.range (2 * n)).map fun x => (follow n d₁ d₂ (2 * n + 1) (decide (x < n)) x).getD x

/-- Walking around the middle row of `d₁` placed above `d₂` from the middle point `j`, alternately
through `d₁` (when `upper` holds) and `d₂`, for `f` steps: the least middle point met, or `none`
when the walk reaches an outer point or a point on no further edge. -/
def loopMin (n : ℕ) (d₁ d₂ : List ℕ) : ℕ → Bool → ℕ → ℕ → Option ℕ
  | 0, _, _, m => some m
  | f + 1, true, j, m =>
    let y := d₁.getD (n + j) 0
    if y = n + j ∨ y < n then none else loopMin n d₁ d₂ f false (y - n) (min m (y - n))
  | f + 1, false, j, m =>
    let z := d₂.getD j 0
    if z = j ∨ n ≤ z then none else loopMin n d₁ d₂ f true z (min m z)

/-- The number `κ(d₁, d₂)` of closed loops formed in the middle row when `d₁` is placed above
`d₂`: the number of middle points that are the least point of their loop. -/
def loops (n : ℕ) (d₁ d₂ : List ℕ) : ℕ :=
  ((List.range n).filter fun j => loopMin n d₁ d₂ (2 * n) true j j = some j).length

/-- The structure constants of `M_n(x)` in the basis of diagrams: `d_a d_b := x^κ(d_a, d_b) d_c`,
where `d_c` is the diagram obtained by stacking `d_a` above `d_b` and `κ(d_a, d_b)` is the number
of closed loops formed in the middle row. -/
def tensor (n : ℕ) (F : Type*) [Field F] (x : F) :
    Tensor (motzkinNumber (2 * n)) (motzkinNumber (2 * n)) (motzkinNumber (2 * n)) F :=
  fun a b c =>
    if stack n (diagram n a) (diagram n b) = diagram n c then
      x ^ loops n (diagram n a) (diagram n b)
    else 0

end MotzkinAlgebras

/-- The Motzkin algebra `M_n(x)` over a field `F` with loop parameter `x`: the algebra with the
basis of Motzkin diagrams on `n` strands, in which `d₁ d₂ := x^κ(d₁, d₂) d₃` for the diagram `d₃`
obtained by stacking `d₁` above `d₂` and deleting the middle row, and the number `κ(d₁, d₂)` of
closed loops formed. The record takes `n ≥ 1`; the definition also accepts `n = 0`. -/
abbrev MotzkinAlgebras (n : ℕ) (F : Type*) [Field F] (x : F) : Type _ :=
  StructAlg F (MotzkinAlgebras.tensor n F x)

/-- The basis of diagrams of `M_n(x)`, in the lexicographic order of their Motzkin words. -/
noncomputable def MotzkinAlgebras.basis (n : ℕ) (F : Type*) [Field F] (x : F) :
    Basis (Fin (motzkinNumber (2 * n))) F (MotzkinAlgebras n F x) :=
  StructAlg.basis

namespace MotzkinAlgebras

private theorem sum_map_range (g : ℕ → ℕ) (m : ℕ) :
    ((List.range m).map g).sum = ∑ i ∈ Finset.range m, g i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- The first-letter decomposition gives `motzkinNumber k` Motzkin words of length `k`. -/
theorem length_wordsAux {f k : ℕ} (h : k ≤ f) : (wordsAux f k).length = motzkinNumber k := by
  induction f generalizing k with
  | zero =>
    obtain rfl : k = 0 := Nat.le_zero.mp h
    simp [wordsAux, motzkinNumber]
  | succ f ih =>
    cases k with
    | zero => simp [wordsAux, motzkinNumber]
    | succ k =>
      simp only [wordsAux, List.length_append, List.length_map, List.length_flatMap,
        List.map_const', List.sum_replicate, smul_eq_mul, motzkinNumber]
      rw [ih (by omega), ← Finset.sum_range (fun i => motzkinNumber (k - 1 - i) * motzkinNumber i),
        sum_map_range]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi : i < k := Finset.mem_range.mp hi
      rw [ih (by omega), ih (by omega)]

/-- There are `motzkinNumber k` Motzkin words of length `k`; for `k = 2n` this is the dimension of
`M_n(x)`. -/
theorem length_words (k : ℕ) : (words k).length = motzkinNumber k := by
  rw [words, List.length_insertionSort, length_wordsAux le_rfl]

/-- The index `a` of a basis diagram of `M_n(x)`, given as a natural number below the number of
Motzkin words of length `2n`, which for small `n` is checked by `decide`. -/
def index (n a : ℕ) (h : a < (words (2 * n)).length := by decide) : Fin (motzkinNumber (2 * n)) :=
  ⟨a, length_words (2 * n) ▸ h⟩

/-- The product of two basis diagrams `d_a d_b` is `x^κ d_c` when stacking `d_a` above `d_b`
gives `d_c` with `κ` closed loops. For small `n` every hypothesis is checked by `decide`. -/
theorem basis_mul_basis {n : ℕ} {F : Type*} [Field F] (x : F) {a b c κ : ℕ}
    (ha : a < (words (2 * n)).length) (hb : b < (words (2 * n)).length)
    (hc : c < (words (2 * n)).length)
    (hstack : stack n (diagram n a) (diagram n b) = diagram n c)
    (hκ : loops n (diagram n a) (diagram n b) = κ)
    (hinj : ∀ k < (words (2 * n)).length, diagram n k = diagram n c → k = c) :
    MotzkinAlgebras.basis n F x (index n a ha) * MotzkinAlgebras.basis n F x (index n b hb) =
      x ^ κ • MotzkinAlgebras.basis n F x (index n c hc) := by
  refine StructAlg.ext fun k => ?_
  rw [MotzkinAlgebras.basis, StructAlg.basis_mul_basis_apply, StructAlg.smul_apply,
    StructAlg.basis_apply]
  by_cases hk : index n c hc = k
  · subst hk
    simp [tensor, index, hstack, hκ]
  · have hk' : (k : ℕ) ≠ c := fun h => hk (Fin.ext h.symm)
    have : stack n (diagram n a) (diagram n b) ≠ diagram n k := fun h =>
      hk' (hinj k (by rw [length_words]; exact k.2) (h.symm.trans hstack))
    simp [tensor, index, this, Fin.ext_iff, Ne.symm hk']

end MotzkinAlgebras

/-- Motzkin multiplication, the bilinear map `(u, v) ↦ uv` of `M_n(x)`. The record takes `n ≥ 1`;
the definition also accepts `n = 0`. -/
noncomputable def motzkinMultiplication (n : ℕ) (F : Type*) [Field F] (x : F) :
    MotzkinAlgebras n F x →ₗ[F] MotzkinAlgebras n F x →ₗ[F] MotzkinAlgebras n F x :=
  LinearMap.mul F (MotzkinAlgebras n F x)

/-- Motzkin algebra squaring `u ↦ u^2 := uu`: the coordinates of `u^2` in the basis of diagrams as
polynomials in the coordinates of `u`. The record takes `n ≥ 1`; the definition also accepts
`n = 0`. -/
noncomputable def motzkinSquaring (n : ℕ) (F : Type*) [Field F] (x : F) :
    Fin (motzkinNumber (2 * n)) → MvPolynomial (Fin (motzkinNumber (2 * n))) F :=
  diagonalPolynomial (MotzkinAlgebras.basis n F x) (MotzkinAlgebras.basis n F x)
    (LinearMap.mul F (MotzkinAlgebras n F x))

/-- The commutator of `M_n(x)`, the bilinear map `(u, v) ↦ uv - vu`. The record takes `n ≥ 1`; the
definition also accepts `n = 0`. -/
noncomputable def motzkinCommutator (n : ℕ) (F : Type*) [Field F] (x : F) :
    MotzkinAlgebras n F x →ₗ[F] MotzkinAlgebras n F x →ₗ[F] MotzkinAlgebras n F x :=
  LinearMap.mul F (MotzkinAlgebras n F x) - (LinearMap.mul F (MotzkinAlgebras n F x)).flip

/-- The anti-involution `u* := ∑_d u_d d*` of `M_n(x)`: the linear map that sends each basis diagram
`d` to the sum of the basis diagrams equal to `d*`, which exchanges the vertices of the top and
bottom rows and keeps the edges. The record takes `n ≥ 1`; the definition also accepts `n = 0`. -/
noncomputable def motzkinAntiInvolution (n : ℕ) (F : Type*) [Field F] (x : F) :
    MotzkinAlgebras n F x →ₗ[F] MotzkinAlgebras n F x :=
  basisRelabel (MotzkinAlgebras.basis n F x) fun a c =>
    TemperleyLiebAlgebras.mirror n (MotzkinAlgebras.diagram n a) == MotzkinAlgebras.diagram n c

namespace MotzkinAlgebras

/-- The anti-involution sends the basis diagram `d_a` to `d_c` when `d_a* = d_c`. For small `n`
every hypothesis is checked by `decide`. -/
theorem antiInvolution_basis {n : ℕ} {F : Type*} [Field F] (x : F) {a c : ℕ}
    (ha : a < (words (2 * n)).length) (hc : c < (words (2 * n)).length)
    (h : TemperleyLiebAlgebras.mirror n (diagram n a) = diagram n c)
    (hinj : ∀ k < (words (2 * n)).length, diagram n k = diagram n c → k = c) :
    motzkinAntiInvolution n F x (MotzkinAlgebras.basis n F x (index n a ha)) =
      MotzkinAlgebras.basis n F x (index n c hc) := by
  refine basisRelabel_basis _ _ (by simpa [index] using h) fun c' hc' => ?_
  have hk := hinj c' (by rw [length_words]; exact c'.2) ((beq_iff_eq.mp hc').symm.trans h)
  exact Fin.ext (by simpa [index] using hk)

end MotzkinAlgebras

end Catalogue
