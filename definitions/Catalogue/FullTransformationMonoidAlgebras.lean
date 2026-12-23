import Catalogue.Support.Combinatorial

/-! The full transformation monoid algebras and their maps: O000296 (Full transformation monoid
algebras), M000546 (Multiplication of the full transformation monoid algebras), M000891 (Full
transformation monoid algebra squaring), and M000892 (Full transformation monoid algebra
commutator).

A map `f : {1, …, n} → {1, …, n}` is written as the word `f(1) f(2) ⋯ f(n)`, and the monoid
`T_n` is the monoid of these words under composition `pmul`, a `ListMonoid` whose elements are
listed in lexicographic order. The algebra `F[T_n]` is Mathlib's `MonoidAlgebra` of this monoid,
with the basis `e_f` in the lexicographic order of `(f(1), …, f(n))`, as in the record. -/

namespace Catalogue

open OpenTanuki Module

namespace FullTransformationMonoidAlgebras

/-- The condition that a word is a total map: no entry is `0`. -/
def IsTotal (f : List ℕ) : Bool :=
  f.all fun v => v ≠ 0

/-- Composites of total maps are total. -/
theorem isTotal_pmul {n : ℕ} (f g : List ℕ) (hf : f.length = n) (_ : ∀ v ∈ f, v ≤ n)
    (_ : g.length = n) (hg : ∀ v ∈ g, v ≤ n) (hft : IsTotal f = true) (hgt : IsTotal g = true) :
    IsTotal (pmul f g) = true := by
  simp only [IsTotal, List.all_eq_true, decide_eq_true_eq] at hft hgt ⊢
  exact all_ne_zero_pmul hf hft fun v hv => ⟨hgt v hv, hg v hv⟩

/-- The identity is total. -/
theorem isTotal_pid (n : ℕ) : IsTotal (pid n) = true := by
  simp only [IsTotal, List.all_eq_true, decide_eq_true_eq]
  exact fun v hv => pid_ne_zero hv

/-- The full transformation monoid `T_n` of the maps `f : {1, …, n} → {1, …, n}` under
composition, `(g ∘ f)(x) := g(f(x))`, with `f` written as the word `f(1) ⋯ f(n)`: its elements
are the words of length `n` over `1, …, n` in lexicographic order. -/
def monoid (n : ℕ) : ListMonoid (List ℕ) :=
  ListMonoid.partialMaps n IsTotal (isTotal_pid n) isTotal_pmul

/-- The monoid `T_n` has `n^n` elements. -/
theorem length_elems (n : ℕ) : (monoid n).elems.length = n ^ n := by
  have h : List.range (n + 1) = 0 :: pid n := by simp [pid, List.range_succ_eq_map]
  have h0 : 0 ∉ pid n := fun h => pid_ne_zero h rfl
  show ((words (List.range (n + 1)) n).filter IsTotal).length = n ^ n
  rw [h, show IsTotal = fun w => w.all fun v => v ≠ 0 from rfl, filter_words_ne_zero h0,
    length_words]
  simp [pid]

end FullTransformationMonoidAlgebras

/-- The full transformation monoid algebra `F[T_n]` over a field `F`: the algebra with basis `e_f`
for the maps `f : {1, …, n} → {1, …, n}` and product `e_g e_f := e_{g ∘ f}`. The record takes `n ≥
1`; the definition also accepts `n = 0`. -/
abbrev FullTransformationMonoidAlgebras (n : ℕ) (F : Type*) [Field F] : Type _ :=
  MonoidAlgebra F (FullTransformationMonoidAlgebras.monoid n).Carrier

/-- The basis `e_f` of `F[T_n]`, in the lexicographic order of `(f(1), …, f(n))`. -/
noncomputable def FullTransformationMonoidAlgebras.basis (n : ℕ) (F : Type*) [Field F] :
    Basis (Fin (n ^ n)) F (FullTransformationMonoidAlgebras n F) :=
  (FullTransformationMonoidAlgebras.monoid n).basisOfLength F
    (FullTransformationMonoidAlgebras.length_elems n)

/-- Multiplication of the full transformation monoid algebra, the bilinear map `(x, y) ↦ xy` of
`F[T_n]`, whose coordinates are `z_h := ∑_{g ∘ f = h} x_g y_f`. The record takes `n ≥ 1`; the
definition also accepts `n = 0`. -/
noncomputable def fullTransformationMonoidMultiplication (n : ℕ) (F : Type*) [Field F] :
    FullTransformationMonoidAlgebras n F →ₗ[F] FullTransformationMonoidAlgebras n F →ₗ[F]
      FullTransformationMonoidAlgebras n F :=
  LinearMap.mul F (FullTransformationMonoidAlgebras n F)

/-- Squaring in `F[T_n]`, `x ↦ x^2 := xx`: the coordinates of `x^2` in the basis `e_f` as
polynomials in the coordinates of `x`. The record takes `n ≥ 1`; the definition also accepts
`n = 0`. -/
noncomputable def fullTransformationMonoidSquaring (n : ℕ) (F : Type*) [Field F] :
    Fin (n ^ n) → MvPolynomial (Fin (n ^ n)) F :=
  diagonalPolynomial (FullTransformationMonoidAlgebras.basis n F)
    (FullTransformationMonoidAlgebras.basis n F)
    (LinearMap.mul F (FullTransformationMonoidAlgebras n F))

/-- The commutator of `F[T_n]`, the bilinear map `(x, y) ↦ xy - yx`. The record takes `n ≥ 1`; the
definition also accepts `n = 0`. -/
noncomputable def fullTransformationMonoidCommutator (n : ℕ) (F : Type*) [Field F] :
    FullTransformationMonoidAlgebras n F →ₗ[F] FullTransformationMonoidAlgebras n F →ₗ[F]
      FullTransformationMonoidAlgebras n F :=
  LinearMap.mul F (FullTransformationMonoidAlgebras n F) -
    (LinearMap.mul F (FullTransformationMonoidAlgebras n F)).flip

end Catalogue
