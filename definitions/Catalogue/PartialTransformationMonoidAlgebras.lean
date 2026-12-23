import Catalogue.Support.Combinatorial

/-! The partial transformation monoid algebras and their maps: O000295 (Partial transformation
monoid algebras), M000545 (Multiplication of the partial transformation monoid algebras), M000889
(Partial transformation monoid algebra squaring), and M000890 (Partial transformation monoid
algebra commutator).

A partial map `f : D → {1, …, n}` with `D ⊆ {1, …, n}` is written as the word `f(1) ⋯ f(n)` with
the entry `0` at the points outside `D`, and the monoid `PT_n`, or `PO_n` when `ordered` holds, is
a `ListMonoid` of these words under composition `pmul`. The algebra `F[PT_n]` is Mathlib's
`MonoidAlgebra` of this monoid, with the basis `e_f` in the lexicographic order of the words
`(f(1), …, f(n))`, where an undefined value `0` comes before `1, …, n`. The dimension `(n + 1)^n`
of `F[PT_n]` is proved (`length_elems_false`); that of `F[PO_n]` is by definition the number of
order-preserving partial maps. -/

namespace Catalogue

open OpenTanuki Module

namespace PartialTransformationMonoidAlgebras

/-- The condition on a partial map written as a word: none when `ordered` is false, and when
`ordered` is true that `f(x) ≤ f(y)` whenever `x < y` in the domain, that is, the nonzero entries
increase weakly from left to right. -/
def Admissible (ordered : Bool) (f : List ℕ) : Bool :=
  !ordered || decide ((f.filter (· ≠ 0)).Pairwise (· ≤ ·))

/-- Composites of admissible partial maps are admissible. -/
theorem admissible_pmul {n : ℕ} (ordered : Bool) (f g : List ℕ) (_ : f.length = n)
    (_ : ∀ v ∈ f, v ≤ n) (_ : g.length = n) (_ : ∀ v ∈ g, v ≤ n)
    (hf : Admissible ordered f = true) (hg : Admissible ordered g = true) :
    Admissible ordered (pmul f g) = true := by
  cases ordered
  · rfl
  simp only [Admissible, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hf hg ⊢
  refine pairwise_pmul hg fun u v _ _ huv hfu hfv => ?_
  rcases Nat.lt_or_eq_of_le huv with h | h
  · exact getD_rel_of_pairwise hf (by omega) hfu hfv
  · rw [h]

/-- The identity is admissible. -/
theorem admissible_pid (ordered : Bool) (n : ℕ) : Admissible ordered (pid n) = true := by
  simp only [Admissible, filter_pid, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  exact Or.inr ((pid_pairwise_lt n).imp Nat.le_of_lt)

/-- The monoid `PT_n` of the partial maps of `{1, …, n}` under composition,
`(g f)(x) := g(f(x))` on the `x` with `f(x)` in the domain of `g`, or its submonoid `PO_n` of the
order-preserving partial maps when `ordered` holds: its elements are the admissible words of
length `n` over `0, 1, …, n` in lexicographic order. -/
def monoid (n : ℕ) (ordered : Bool) : ListMonoid (List ℕ) :=
  ListMonoid.partialMaps n (Admissible ordered) (admissible_pid ordered n)
    (admissible_pmul ordered)

/-- The monoid `PT_n` has `(n + 1)^n` elements. -/
theorem length_elems_false (n : ℕ) : (monoid n false).elems.length = (n + 1) ^ n := by
  show ((words (List.range (n + 1)) n).filter (Admissible false)).length = (n + 1) ^ n
  rw [(List.filter_eq_self (p := Admissible false)).mpr fun _ _ => rfl, length_words,
    List.length_range]

end PartialTransformationMonoidAlgebras

/-- The partial transformation monoid algebra `F[PT_n]` over a field `F`, or `F[PO_n]` when
`ordered` holds: the algebra with basis `e_f` for the maps `f` of the monoid and product
`e_g e_f := e_{gf}`. The record takes `n ≥ 1`; the definition also accepts `n = 0`. -/
abbrev PartialTransformationMonoidAlgebras (n : ℕ) (ordered : Bool) (F : Type*) [Field F] :
    Type _ :=
  MonoidAlgebra F (PartialTransformationMonoidAlgebras.monoid n ordered).Carrier

/-- The basis `e_f` of `F[PT_n]` or `F[PO_n]`, in the lexicographic order of the words
`(f(1), …, f(n))` with `0` for an undefined value. -/
noncomputable def PartialTransformationMonoidAlgebras.basis (n : ℕ) (ordered : Bool) (F : Type*)
    [Field F] :
    Basis (Fin (PartialTransformationMonoidAlgebras.monoid n ordered).elems.length) F
      (PartialTransformationMonoidAlgebras n ordered F) :=
  (PartialTransformationMonoidAlgebras.monoid n ordered).basis F

/-- Multiplication of the partial transformation monoid algebra, the bilinear map `(x, y) ↦ xy` of
`F[PT_n]` or `F[PO_n]`, whose coordinates are `z_h := ∑_{g f = h} x_g y_f`. The record takes `n ≥
1`; the definition also accepts `n = 0`. -/
noncomputable def partialTransformationMonoidMultiplication (n : ℕ) (ordered : Bool) (F : Type*)
    [Field F] :
    PartialTransformationMonoidAlgebras n ordered F →ₗ[F]
      PartialTransformationMonoidAlgebras n ordered F →ₗ[F]
        PartialTransformationMonoidAlgebras n ordered F :=
  LinearMap.mul F (PartialTransformationMonoidAlgebras n ordered F)

/-- Squaring in `F[PT_n]` or `F[PO_n]`, `x ↦ x^2 := xx`: the coordinates of `x^2` in the basis `e_f`
as polynomials in the coordinates of `x`. The record takes `n ≥ 1`; the definition also accepts
`n = 0`. -/
noncomputable def partialTransformationMonoidSquaring (n : ℕ) (ordered : Bool) (F : Type*)
    [Field F] :
    Fin (PartialTransformationMonoidAlgebras.monoid n ordered).elems.length →
      MvPolynomial (Fin (PartialTransformationMonoidAlgebras.monoid n ordered).elems.length) F :=
  diagonalPolynomial (PartialTransformationMonoidAlgebras.basis n ordered F)
    (PartialTransformationMonoidAlgebras.basis n ordered F)
    (LinearMap.mul F (PartialTransformationMonoidAlgebras n ordered F))

/-- The commutator of `F[PT_n]` or `F[PO_n]`, the bilinear map `(x, y) ↦ xy - yx`. The record takes
`n ≥ 1`; the definition also accepts `n = 0`. -/
noncomputable def partialTransformationMonoidCommutator (n : ℕ) (ordered : Bool) (F : Type*)
    [Field F] :
    PartialTransformationMonoidAlgebras n ordered F →ₗ[F]
      PartialTransformationMonoidAlgebras n ordered F →ₗ[F]
        PartialTransformationMonoidAlgebras n ordered F :=
  LinearMap.mul F (PartialTransformationMonoidAlgebras n ordered F) -
    (LinearMap.mul F (PartialTransformationMonoidAlgebras n ordered F)).flip

end Catalogue
