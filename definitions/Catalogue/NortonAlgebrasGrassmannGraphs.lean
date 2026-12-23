import Catalogue.Support.JordanNonassociative

/-! The Norton algebras of the Grassmann graphs and their maps: O000225 (Norton algebras of the
Grassmann graphs), M000475 (Norton product of the Grassmann graphs), M000712 (Grassmann graph
Norton algebra squaring), and M000713 (Grassmann graph Norton algebra associator).

Here the field `𝔽_q` with `q` elements is a field `K` given with a listing `σ : Fin q ≃ K` of its
elements. A one-dimensional subspace `P` of `K^n`, a point, is represented by its spanning vector
whose first nonzero coordinate is `1`, and the points are ordered by the lexicographic order of
these vectors, an entry `σ a` coming before `σ b` when `a < b`: the list `points n q σ` of
`m := (q^n - 1)/(q - 1)` points. Let `X` be the set of `k`-dimensional subspaces, `χ_P` the
indicator of the subspaces that contain `P`, and `c_P := χ_P - α`, with `α := λ_1 / |X|`,
`λ_1 := [n-1, k-1]_q` the number of subspaces in `X` through a point and `|X| = [n, k]_q`, where
`[a, b]_q` is the Gaussian binomial coefficient. The record fixes no basis of `V_1`; the basis used
here is `c_P` for all points `P` but the last. The structure constants below come from the
following derivation, which is not proved in Lean and was checked numerically against the
orthogonal projection computed from the record's definition, for all products when
`(n, k, q) = (4, 2, 2)`, `(5, 2, 2)`, and `(4, 2, 3)`, and for four products when
`(n, k, q) = (6, 3, 2)`. The `c_P` lie in `V_1`, they span it, and their only relation is
`∑_P c_P = 0`. For `P ≠ Q`, `χ_P ∘ χ_Q` is the indicator of the subspaces containing the line `PQ`,
and its projection onto `V_1` is `β ∑_{R ∈ PQ} c_R` with `β := (λ_2 - μ_3)/(λ_1 - λ_2)`,
`λ_2 := [n-2, k-2]_q` the number of subspaces in `X` through a line and `μ_3 := [n-3, k-3]_q`
(`0` for `k < 3`) the number through a plane. The Norton product is therefore
`c_P ⋆ c_P = (1 - 2α) c_P` and `c_P ⋆ c_Q = β ∑_{R ∈ PQ} c_R - α (c_P + c_Q)` for `P ≠ Q`, and the
structure constants follow by writing the last `c_P` as minus the sum of the others. The record
takes `2 ≤ k ≤ n/2` and a field `F` of characteristic zero, here `[CharZero F]`; the definitions
are stated for all `n` and `k` and agree with the record for `2 ≤ k ≤ n/2`. The squaring map takes
as variables the coordinates of its input in this basis. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module

namespace NortonAlgebrasGrassmannGraphs

/-- The lists of length `l` of elements of `K`, in lexicographic order for the listing `σ`. -/
def entryLists {q : ℕ} {K : Type*} (σ : Fin q ≃ K) : ℕ → List (List K)
  | 0 => [[]]
  | l + 1 => (List.finRange q).flatMap fun a => (entryLists σ l).map (σ a :: ·)

/-- The points of the projective space of `K^n`: the vectors whose first nonzero coordinate is `1`,
in lexicographic order for the listing `σ`. -/
def points (n q : ℕ) {K : Type*} [Field K] [DecidableEq K] (σ : Fin q ≃ K) : List (List K) :=
  (entryLists σ n).filter fun v => v.find? (· ≠ 0) = some 1

/-- The point `R` lies on the line through the points `P` and `Q`: `R = a P + b Q` for some
`a, b ∈ K`. -/
def OnLine {q : ℕ} {K : Type*} [Field K] (σ : Fin q ≃ K) (P Q R : List K) : Prop :=
  ∃ a b : Fin q, R = List.zipWith (fun s t => σ a * s + σ b * t) P Q

instance {q : ℕ} {K : Type*} [Field K] [DecidableEq K] (σ : Fin q ≃ K) (P Q R : List K) :
    Decidable (OnLine σ P Q R) :=
  inferInstanceAs (Decidable (∃ a b : Fin q, R = List.zipWith (fun s t => σ a * s + σ b * t) P Q))

/-- The Gaussian binomial coefficient `[n, k]_q`, the number of `k`-dimensional subspaces of an
`n`-dimensional space over the field with `q` elements, by the recurrence
`[n+1, k+1]_q = [n, k]_q + q^(k+1) [n, k+1]_q`. -/
def gaussBinom (q : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => gaussBinom q n k + q ^ (k + 1) * gaussBinom q n (k + 1)

/-- The coefficient `α := [n-1, k-1]_q / [n, k]_q` of the constant part of `χ_P`. -/
def alpha (n k q : ℕ) (F : Type*) [Field F] [CharZero F] : F :=
  (gaussBinom q (n - 1) (k - 1) : F) / gaussBinom q n k

/-- The coefficient `β := ([n-2, k-2]_q - μ_3) / ([n-1, k-1]_q - [n-2, k-2]_q)` of the projection of
the indicator of a line, with `μ_3 := [n-3, k-3]_q` for `k ≥ 3` and `0` otherwise. -/
def beta (n k q : ℕ) (F : Type*) [Field F] [CharZero F] : F :=
  ((gaussBinom q (n - 2) (k - 2) : F) - (if 3 ≤ k then (gaussBinom q (n - 3) (k - 3) : F) else 0)) /
    ((gaussBinom q (n - 1) (k - 1) : F) - gaussBinom q (n - 2) (k - 2))

/-- The coefficient of `c_{P_r}` in the product `c_{P_a} ⋆ c_{P_b}` written with all the `c_P`:
`(1 - 2α) [r = a]` for `a = b`, and `β [P_r ∈ P_a P_b] - α ([r = a] + [r = b])` for `a ≠ b`. -/
def spanCoeff (n k q : ℕ) {K : Type*} [Field K] [DecidableEq K] (σ : Fin q ≃ K) (F : Type*)
    [Field F] [CharZero F] (a b r : ℕ) : F :=
  if a = b then (if r = a then 1 - 2 * alpha n k q F else 0)
  else (if OnLine σ ((points n q σ).getD a []) ((points n q σ).getD b []) ((points n q σ).getD r [])
      then beta n k q F else 0) -
    alpha n k q F * ((if r = a then 1 else 0) + (if r = b then 1 else 0))

/-- The structure constants of the Norton algebra in the basis `c_P`, `P` not the last point: the
coefficient of `c_{P_c}` in `c_{P_a} ⋆ c_{P_b}`, after writing the last `c_P` as minus the sum of
the others. -/
def tensor (n k q : ℕ) (K : Type*) [Field K] [DecidableEq K] (σ : Fin q ≃ K) (F : Type*)
    [Field F] [CharZero F] :
    Tensor ((q ^ n - 1) / (q - 1) - 1) ((q ^ n - 1) / (q - 1) - 1) ((q ^ n - 1) / (q - 1) - 1) F :=
  fun a b c => spanCoeff n k q σ F a b c - spanCoeff n k q σ F a b ((q ^ n - 1) / (q - 1) - 1)

end NortonAlgebrasGrassmannGraphs

/-- The Norton algebra `N(J_q(n, k), V_1)` of the eigenspace `V_1` of the Grassmann graph
`J_q(n, k)` over a field `F`, with `𝔽_q` given as the field `K` with the listing `σ`: the space
`V_1` with the Norton product `f ⋆ g := π(f ∘ g)`, in the basis `c_P := χ_P - α` for all points `P`
but the last. -/
abbrev NortonAlgebrasGrassmannGraphs (n k q : ℕ) (K : Type*) [Field K] [DecidableEq K]
    (σ : Fin q ≃ K) (F : Type*) [Field F] [CharZero F] : Type _ :=
  StructAlg F (NortonAlgebrasGrassmannGraphs.tensor n k q K σ F)

/-- The basis `c_P` of `N(J_q(n, k), V_1)`, for the points `P` in their order but the last. -/
noncomputable def NortonAlgebrasGrassmannGraphs.basis (n k q : ℕ) (K : Type*) [Field K]
    [DecidableEq K] (σ : Fin q ≃ K) (F : Type*) [Field F] [CharZero F] :
    Basis (Fin ((q ^ n - 1) / (q - 1) - 1)) F (NortonAlgebrasGrassmannGraphs n k q K σ F) :=
  StructAlg.basis

/-- The Norton product of `N(J_q(n, k), V_1)`, the bilinear map `(x, y) ↦ x ⋆ y`. -/
noncomputable def nortonGrassmannProduct (n k q : ℕ) (K : Type*) [Field K] [DecidableEq K]
    (σ : Fin q ≃ K) (F : Type*) [Field F] [CharZero F] :
    NortonAlgebrasGrassmannGraphs n k q K σ F →ₗ[F] NortonAlgebrasGrassmannGraphs n k q K σ F →ₗ[F]
      NortonAlgebrasGrassmannGraphs n k q K σ F :=
  LinearMap.mul F (NortonAlgebrasGrassmannGraphs n k q K σ F)

/-- Squaring in `N(J_q(n, k), V_1)`, `x ↦ x^2 := x ⋆ x = π(x ∘ x)`: the coordinates of `x^2` as
polynomials in the coordinates of `x`. -/
noncomputable def nortonGrassmannSquaring (n k q : ℕ) (K : Type*) [Field K] [DecidableEq K]
    (σ : Fin q ≃ K) (F : Type*) [Field F] [CharZero F] :
    Fin ((q ^ n - 1) / (q - 1) - 1) → MvPolynomial (Fin ((q ^ n - 1) / (q - 1) - 1)) F :=
  diagonalPolynomial (NortonAlgebrasGrassmannGraphs.basis n k q K σ F)
    (NortonAlgebrasGrassmannGraphs.basis n k q K σ F)
    (LinearMap.mul F (NortonAlgebrasGrassmannGraphs n k q K σ F))

/-- The associator `(x, y, z) := (x ⋆ y) ⋆ z - x ⋆ (y ⋆ z)` of `N(J_q(n, k), V_1)`, a trilinear
map. -/
noncomputable def nortonGrassmannAssociator (n k q : ℕ) (K : Type*) [Field K] [DecidableEq K]
    (σ : Fin q ≃ K) (F : Type*) [Field F] [CharZero F] :
    NortonAlgebrasGrassmannGraphs n k q K σ F →ₗ[F] NortonAlgebrasGrassmannGraphs n k q K σ F →ₗ[F]
      NortonAlgebrasGrassmannGraphs n k q K σ F →ₗ[F] NortonAlgebrasGrassmannGraphs n k q K σ F :=
  associatorMap F (NortonAlgebrasGrassmannGraphs n k q K σ F)

end Catalogue
