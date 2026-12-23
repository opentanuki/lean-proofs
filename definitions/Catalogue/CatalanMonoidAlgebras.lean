import Catalogue.Support.Combinatorial
import Mathlib.Combinatorics.Enumerative.Catalan.Basic

/-! The Catalan monoid algebras and their maps: O000287 (Catalan monoid algebras), M000537
(Multiplication of the Catalan monoid algebras), M000873 (Catalan monoid algebra squaring), and
M000874 (Catalan monoid algebra commutator).

A map `f : {1, …, n} → {1, …, n}` is written as the word `f(1) ⋯ f(n)`, and the Catalan monoid `C_n`
is the `ListMonoid` of the words of the order-preserving and extensive maps under composition
`pmul`. The algebra `F[C_n]` is Mathlib's `MonoidAlgebra` of this monoid, with the basis `e_f` in
the lexicographic order of `(f(1), …, f(n))`, as in the record. The number of elements is proved to
be the Catalan number for `n ≤ 4` (`length_elems`), not in general. -/

namespace Catalogue

open OpenTanuki Module

namespace CatalanMonoidAlgebras

/-- The condition that a word `f(1) ⋯ f(n)` is an element of the Catalan monoid: every `f(i)` is
defined, `f(i) ≤ f(j)` for `i ≤ j`, and `i ≤ f(i)` for all `i`. -/
def IsCatalan (n : ℕ) (f : List ℕ) : Bool :=
  (f.all fun v => v ≠ 0) && decide (f.Pairwise (· ≤ ·)) &&
    (List.range n).all fun i => decide (i + 1 ≤ f.getD i 0)

/-- Composites of order-preserving extensive maps are order-preserving and extensive. -/
theorem isCatalan_pmul {n : ℕ} (f g : List ℕ) (hf : f.length = n) (_ : ∀ v ∈ f, v ≤ n)
    (_ : g.length = n) (hgn : ∀ v ∈ g, v ≤ n) (hfc : IsCatalan n f = true)
    (hgc : IsCatalan n g = true) : IsCatalan n (pmul f g) = true := by
  simp only [IsCatalan, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.mem_range] at hfc hgc ⊢
  obtain ⟨⟨hf0, hfm⟩, hfe⟩ := hfc
  obtain ⟨⟨hg0, hgm⟩, hge⟩ := hgc
  have hf' : (f.filter (· ≠ 0)).Pairwise (· ≤ ·) := by
    rwa [List.filter_eq_self.mpr fun v hv => by simpa using hf0 v hv]
  refine ⟨⟨all_ne_zero_pmul hf hf0 fun v hv => ⟨hg0 v hv, hgn v hv⟩, ?_⟩, fun i hi => ?_⟩
  · rw [pmul, List.pairwise_map]
    refine hgm.imp_of_mem fun {a b} ha hb hab => ?_
    simp only [hg0 a ha, hg0 b hb, ↓reduceIte]
    have hfa : f.getD (a - 1) 0 ≠ 0 := by
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by have := hgn a ha; have := hg0 a ha; omega)]
      exact hf0 _ (List.getElem_mem _)
    have hfb : f.getD (b - 1) 0 ≠ 0 := by
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by have := hgn b hb; have := hg0 b hb; omega)]
      exact hf0 _ (List.getElem_mem _)
    rcases Nat.lt_or_eq_of_le hab with h | h
    · exact getD_rel_of_pairwise hf' (by have := hg0 a ha; omega) hfa hfb
    · rw [h]
  · rw [getD_pmul]
    have hgi := hge i hi
    have hg0i : g.getD i 0 ≠ 0 := by omega
    have hgin : g.getD i 0 ≤ n := by
      rw [List.getD_eq_getElem?_getD] at hgi ⊢
      cases h : g[i]? with
      | none => simp [h] at hgi
      | some v => simpa using hgn v (List.mem_of_getElem? h)
    simp only [hg0i, ↓reduceIte]
    have := hfe (g.getD i 0 - 1) (by omega)
    omega

/-- The identity is order-preserving and extensive. -/
theorem isCatalan_pid (n : ℕ) : IsCatalan n (pid n) = true := by
  simp only [IsCatalan, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range]
  exact ⟨⟨fun v hv => pid_ne_zero hv, (pid_pairwise_lt n).imp Nat.le_of_lt⟩,
    fun i hi => by rw [getD_pid hi]⟩

/-- The Catalan monoid `C_n` of the maps `f : {1, …, n} → {1, …, n}` with `f(i) ≤ f(j)` for
`i ≤ j` and `i ≤ f(i)` for all `i`, under composition `(f ∘ g)(x) := f(g(x))`, with `f` written
as the word `f(1) ⋯ f(n)`: its elements are these words in lexicographic order. -/
def monoid (n : ℕ) : ListMonoid (List ℕ) :=
  ListMonoid.partialMaps n (IsCatalan n) (isCatalan_pid n) isCatalan_pmul

/-- For `n ≤ 4` the Catalan monoid has `catalan n` elements: `1, 1, 2, 5, 14`. -/
theorem length_elems : ∀ n < 5, (monoid n).elems.length = catalan n := by
  intro n hn
  rw [catalan_eq_centralBinom_div]
  interval_cases n <;> decide

end CatalanMonoidAlgebras

/-- The Catalan monoid algebra `F[C_n]` over a field `F`: the algebra with basis `e_f` for the maps
`f ∈ C_n` and product `e_f e_g := e_{f ∘ g}`. The record takes `n ≥ 1`; the definition also accepts
`n = 0`. -/
abbrev CatalanMonoidAlgebras (n : ℕ) (F : Type*) [Field F] : Type _ :=
  MonoidAlgebra F (CatalanMonoidAlgebras.monoid n).Carrier

/-- The basis `e_f` of `F[C_n]`, in the lexicographic order of `(f(1), …, f(n))`. -/
noncomputable def CatalanMonoidAlgebras.basis (n : ℕ) (F : Type*) [Field F] :
    Basis (Fin (CatalanMonoidAlgebras.monoid n).elems.length) F (CatalanMonoidAlgebras n F) :=
  (CatalanMonoidAlgebras.monoid n).basis F

/-- Multiplication of the Catalan monoid algebra, the bilinear map `(x, y) ↦ xy` of `F[C_n]`, whose
coordinates are `z_h := ∑_{f ∘ g = h} x_f y_g`. The record takes `n ≥ 1`; the definition also
accepts `n = 0`. -/
noncomputable def catalanMonoidMultiplication (n : ℕ) (F : Type*) [Field F] :
    CatalanMonoidAlgebras n F →ₗ[F] CatalanMonoidAlgebras n F →ₗ[F] CatalanMonoidAlgebras n F :=
  LinearMap.mul F (CatalanMonoidAlgebras n F)

/-- Squaring in `F[C_n]`, `x ↦ x^2 := xx`: the coordinates of `x^2` in the basis `e_f` as
polynomials in the coordinates of `x`. The record takes `n ≥ 1`; the definition also accepts
`n = 0`. -/
noncomputable def catalanMonoidSquaring (n : ℕ) (F : Type*) [Field F] :
    Fin (CatalanMonoidAlgebras.monoid n).elems.length →
      MvPolynomial (Fin (CatalanMonoidAlgebras.monoid n).elems.length) F :=
  diagonalPolynomial (CatalanMonoidAlgebras.basis n F) (CatalanMonoidAlgebras.basis n F)
    (LinearMap.mul F (CatalanMonoidAlgebras n F))

/-- The commutator of `F[C_n]`, the bilinear map `(x, y) ↦ xy - yx`. The record takes `n ≥ 1`; the
definition also accepts `n = 0`. -/
noncomputable def catalanMonoidCommutator (n : ℕ) (F : Type*) [Field F] :
    CatalanMonoidAlgebras n F →ₗ[F] CatalanMonoidAlgebras n F →ₗ[F] CatalanMonoidAlgebras n F :=
  LinearMap.mul F (CatalanMonoidAlgebras n F) - (LinearMap.mul F (CatalanMonoidAlgebras n F)).flip

end Catalogue
