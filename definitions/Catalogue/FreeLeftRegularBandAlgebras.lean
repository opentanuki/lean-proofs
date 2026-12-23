import Catalogue.Support.Combinatorial

/-! The free left regular band algebras and their maps: O000294 (Free left regular band algebras),
M000544 (Multiplication of the free left regular band algebras), M000887 (Free left regular band
algebra squaring), and M000888 (Free left regular band algebra commutator).

The monoid `𝓕_n` is the `ListMonoid` of the words in the letters `1, …, n` without a repeated
letter, under the product `u · v := u v'` where `v'` is `v` with the letters of `u` deleted. The
algebra `F[𝓕_n]` is Mathlib's `MonoidAlgebra` of this monoid. As in the record, the words are
ordered by length and words of equal length lexicographically, so that the empty word comes first.
Their number is proved to be `∑_{j ≤ n} n!/(n - j)!` for `n ≤ 3` (`length_elems`), not in general. -/

namespace Catalogue

open OpenTanuki Module

namespace FreeLeftRegularBandAlgebras

/-- The product `u · v` of the free left regular band: the concatenation `uv` with every letter
of `v` that already occurs in `u` deleted. -/
def mul (u v : List ℕ) : List ℕ :=
  u ++ v.filter fun a => !u.contains a

/-- The words in the letters `1, …, n` without a repeated letter, by length and then
lexicographically. -/
def elems (n : ℕ) : List (List ℕ) :=
  (List.range (n + 1)).flatMap fun j => (words (pid n) j).filter fun w => decide w.Nodup

/-- A word lies in `elems n` when it has no repeated letter and its letters are among
`1, …, n`. -/
theorem mem_elems {n : ℕ} {w : List ℕ} : w ∈ elems n ↔ w.Nodup ∧ ∀ a ∈ w, a ∈ pid n := by
  simp only [elems, List.mem_flatMap, List.mem_range, List.mem_filter, mem_words,
    decide_eq_true_eq]
  constructor
  · rintro ⟨j, -, ⟨-, hw⟩, hn⟩
    exact ⟨hn, hw⟩
  · rintro ⟨hn, hw⟩
    refine ⟨w.length, ?_, ⟨rfl, hw⟩, hn⟩
    have := (hn.subperm fun a ha => hw a ha).length_le
    rw [pid, List.length_map, List.length_range] at this
    omega

/-- The words of `elems n` are listed once each. -/
theorem nodup_elems (n : ℕ) : (elems n).Nodup := by
  rw [elems, List.nodup_flatMap]
  refine ⟨fun j _ => ((nodup_words ((List.nodup_range).map fun _ _ h => by omega) j).filter _),
    ?_⟩
  refine List.nodup_range.imp fun {j j'} hjj' => ?_
  simp only [Function.onFun, List.disjoint_iff_ne, List.mem_filter, mem_words]
  rintro u ⟨⟨hu, -⟩, -⟩ v ⟨⟨hv, -⟩, -⟩ rfl
  exact hjj' (hu.symm.trans hv)

/-- The product of the free left regular band is associative: both bracketings list the letters
of `uvw` in the order of their first occurrence. -/
theorem mul_assoc (u v w : List ℕ) : mul (mul u v) w = mul u (mul v w) := by
  simp only [mul, List.append_assoc, List.filter_append, List.filter_filter]
  congr 2
  refine List.filter_congr fun a _ => ?_
  by_cases hu : a ∈ u <;> by_cases hv : a ∈ v <;> simp [hu, hv]

/-- For `n ≤ 3` there are `∑_{j ≤ n} n!/(n - j)!` words without a repeated letter: `1, 2, 5, 16`. -/
theorem length_elems : ∀ n < 4,
    (elems n).length = ∑ j ∈ Finset.range (n + 1), n.factorial / (n - j).factorial := by
  decide

end FreeLeftRegularBandAlgebras

/-- The free left regular band monoid `𝓕_n`: the words in the letters `1, …, n` with no repeated
letter, including the empty word, under the product `u · v` that concatenates `u` and `v` and
deletes every letter that already occurred. -/
def FreeLeftRegularBandAlgebras.monoid (n : ℕ) : ListMonoid (List ℕ) where
  elems := FreeLeftRegularBandAlgebras.elems n
  mul := FreeLeftRegularBandAlgebras.mul
  one := []
  nodup := FreeLeftRegularBandAlgebras.nodup_elems n
  one_mem := FreeLeftRegularBandAlgebras.mem_elems.mpr ⟨List.nodup_nil, by simp⟩
  mul_mem := by
    intro u hu v hv
    rw [FreeLeftRegularBandAlgebras.mem_elems] at hu hv ⊢
    refine ⟨hu.1.append (hv.1.filter _) ?_, fun a ha => ?_⟩
    · rw [List.disjoint_iff_ne]
      intro a ha b hb hab
      subst hab
      simp only [List.mem_filter] at hb
      simp_all
    · rcases List.mem_append.mp ha with h | h
      · exact hu.2 a h
      · exact hv.2 a (List.mem_of_mem_filter h)
  one_mul := fun v _ => by simp [FreeLeftRegularBandAlgebras.mul]
  mul_one := fun u _ => by simp [FreeLeftRegularBandAlgebras.mul]
  mul_assoc := fun u _ v _ w _ => FreeLeftRegularBandAlgebras.mul_assoc u v w

/-- The free left regular band algebra `F[𝓕_n]` over a field `F`: the algebra with basis `e_u` for
the words `u ∈ 𝓕_n` and product `e_u e_v := e_{u · v}`. The record takes `n ≥ 1`; the definition
also accepts `n = 0`. -/
abbrev FreeLeftRegularBandAlgebras (n : ℕ) (F : Type*) [Field F] : Type _ :=
  MonoidAlgebra F (FreeLeftRegularBandAlgebras.monoid n).Carrier

/-- The basis `e_u` of `F[𝓕_n]`, the words ordered by length and then lexicographically. -/
noncomputable def FreeLeftRegularBandAlgebras.basis (n : ℕ) (F : Type*) [Field F] :
    Basis (Fin (FreeLeftRegularBandAlgebras.monoid n).elems.length) F
      (FreeLeftRegularBandAlgebras n F) :=
  (FreeLeftRegularBandAlgebras.monoid n).basis F

/-- Multiplication of the free left regular band algebra, the bilinear map `(x, y) ↦ xy` of
`F[𝓕_n]`, whose coordinates are `z_w := ∑_{u · v = w} x_u y_v`. The record takes `n ≥ 1`; the
definition also accepts `n = 0`. -/
noncomputable def freeLeftRegularBandMultiplication (n : ℕ) (F : Type*) [Field F] :
    FreeLeftRegularBandAlgebras n F →ₗ[F] FreeLeftRegularBandAlgebras n F →ₗ[F]
      FreeLeftRegularBandAlgebras n F :=
  LinearMap.mul F (FreeLeftRegularBandAlgebras n F)

/-- Squaring in `F[𝓕_n]`, `x ↦ x^2 := xx`: the coordinates of `x^2` in the basis `e_u` as
polynomials in the coordinates of `x`. The record takes `n ≥ 1`; the definition also accepts
`n = 0`. -/
noncomputable def freeLeftRegularBandSquaring (n : ℕ) (F : Type*) [Field F] :
    Fin (FreeLeftRegularBandAlgebras.monoid n).elems.length →
      MvPolynomial (Fin (FreeLeftRegularBandAlgebras.monoid n).elems.length) F :=
  diagonalPolynomial (FreeLeftRegularBandAlgebras.basis n F) (FreeLeftRegularBandAlgebras.basis n F)
    (LinearMap.mul F (FreeLeftRegularBandAlgebras n F))

/-- The commutator of `F[𝓕_n]`, the bilinear map `(x, y) ↦ xy - yx`. The record takes `n ≥ 1`; the
definition also accepts `n = 0`. -/
noncomputable def freeLeftRegularBandCommutator (n : ℕ) (F : Type*) [Field F] :
    FreeLeftRegularBandAlgebras n F →ₗ[F] FreeLeftRegularBandAlgebras n F →ₗ[F]
      FreeLeftRegularBandAlgebras n F :=
  LinearMap.mul F (FreeLeftRegularBandAlgebras n F) -
    (LinearMap.mul F (FreeLeftRegularBandAlgebras n F)).flip

end Catalogue
