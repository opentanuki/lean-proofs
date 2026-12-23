import Catalogue.Support.HopfQuiverLocal
import Mathlib.Algebra.BigOperators.Fin

/-! The preprojective algebras of type `A` and their maps: O000266 (Preprojective algebras of type
A), M000516 (Multiplication of the preprojective algebras of type A), M000818 (Type A preprojective
algebra squaring), and M000819 (Type A preprojective algebra commutator).

The algebra `Π(A_n)` over a field `F` is the path algebra of the doubled quiver of `A_n` modulo
`a_1 a_1^* = 0`, `a_{i-1}^* a_{i-1} = a_i a_i^*`, and `a_{n-1}^* a_{n-1} = 0`. With the vertices
numbered `0, …, n - 1` (the record's `1, …, n`), its basis consists of one class of paths from `i`
to `j` of each length `|i - j| + 2t` with `t ≤ i, j ≤ n - 1 - t`, all paths from `i` to `j` of that
length being equal. As in the record, the class `(t, i, j)` (the record's `k = t`) is ordered by
`t`, then by `i`, then by `j`, the classes with a given `t` forming a square of side `n - 2t`
(`indexEquiv`), so the dimension is `∑_t (n - 2t)^2 = n(n+1)(n+2)/6` (`dim_eq`). The product of
`(t, i, j)` and `(t', j, l)` is the class `(t + t' + (|i - j| + |j - l| - |i - l|)/2, i, l)` when
that class exists, and zero otherwise; other products of basis elements vanish. This rule was
checked outside Lean against the quotient of the path space by the relations for `n ≤ 4`. No
`Ring` instance is given: associativity is not proved here. -/

namespace Catalogue

open OpenTanuki Finset MvPolynomial Module HopfQuiverLocal

namespace PreprojectiveAlgebrasTypeA

/-- The classes of paths: `⟨t, (i', j')⟩` is the class of the paths from `i' + t` to `j' + t` of
length `|i' - j'| + 2t`. -/
abbrev Index (n : ℕ) : Type := Σ t : Fin ((n + 1) / 2), Fin (n - 2 * t) × Fin (n - 2 * t)

/-- The dimension `∑_t (n - 2t)^2` is `n(n+1)(n+2)/6`. -/
theorem dim_eq (n : ℕ) : ∑ t : Fin ((n + 1) / 2), (n - 2 * t) * (n - 2 * t) = n * (n + 1) * (n + 2) / 6 := by
  rw [Fin.sum_univ_eq_sum_range (fun t => (n - 2 * t) * (n - 2 * t)) ((n + 1) / 2)]
  have key : ∀ n, 6 * ∑ t ∈ range ((n + 1) / 2), (n - 2 * t) * (n - 2 * t) = n * (n + 1) * (n + 2) := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => simp
    | one => simp
    | more n ih _ =>
      have h : (n + 2 + 1) / 2 = (n + 1) / 2 + 1 := by omega
      rw [h, sum_range_succ', mul_add, mul_sum]
      have h2 : ∀ t ∈ range ((n + 1) / 2), 6 * ((n + 2 - 2 * (t + 1)) * (n + 2 - 2 * (t + 1))) =
          6 * ((n - 2 * t) * (n - 2 * t)) := fun t _ => by
        rw [show n + 2 - 2 * (t + 1) = n - 2 * t by omega]
      rw [sum_congr rfl h2, ← mul_sum, ih]
      simp only [mul_zero, Nat.sub_zero]
      ring
  have := key n
  omega

/-- The numbering of the basis: the classes ordered by `t`, then by the start, then by the end. -/
def indexEquiv (n : ℕ) : Fin (n * (n + 1) * (n + 2) / 6) ≃ Index n :=
  (finCongr (dim_eq n).symm).trans (finSigmaFinEquiv.symm.trans
    (Equiv.sigmaCongrRight fun _ => finProdFinEquiv.symm))

/-- The start vertex `i' + t` of the class `⟨t, (i', j')⟩`. -/
def start {n : ℕ} (x : Index n) : ℕ := (x.2.1 : ℕ) + x.1

/-- The end vertex `j' + t` of the class `⟨t, (i', j')⟩`. -/
def finish {n : ℕ} (x : Index n) : ℕ := (x.2.2 : ℕ) + x.1

/-- The distance `|a - b|` of two vertices. -/
def dist (a b : ℕ) : ℕ := max a b - min a b

/-- The relation `IsProduct x y z` that the product of the classes `x` and `y` is `z`: `y` starts
where `x` ends, `z` goes from the start of `x` to the end of `y`, and the length of `z` is the sum
of the lengths of `x` and `y`. -/
def IsProduct {n : ℕ} (x y z : Index n) : Prop :=
  finish x = start y ∧ start z = start x ∧ finish z = finish y ∧
    2 * (z.1 : ℕ) + dist (start x) (finish y) =
      2 * (x.1 : ℕ) + dist (start x) (finish x) + 2 * y.1 + dist (start y) (finish y)

/-- Whether a class is the product of two others is decidable. -/
instance IsProduct.decidable {n : ℕ} (x y z : Index n) : Decidable (IsProduct x y z) := by
  unfold IsProduct; infer_instance

/-- The structure constants of `Π(A_n)` in the basis of classes of paths: the product of two
classes is `1` times their product when `IsProduct` holds, and `0` otherwise. -/
def tensor (n : ℕ) (F : Type*) [Field F] :
    Tensor (n * (n + 1) * (n + 2) / 6) (n * (n + 1) * (n + 2) / 6) (n * (n + 1) * (n + 2) / 6) F :=
  numbered (indexEquiv n) (relTensor IsProduct fun _ _ => 1)

end PreprojectiveAlgebrasTypeA

/-- The preprojective algebra `Π(A_n)` over a field `F`: the path algebra of the doubled quiver of
`A_n` modulo `a_1 a_1^* = 0`, `a_{i-1}^* a_{i-1} = a_i a_i^*` for `2 ≤ i ≤ n - 1`, and
`a_{n-1}^* a_{n-1} = 0`, with the basis of classes of paths. The record takes `n ≥ 2`. -/
abbrev PreprojectiveAlgebrasTypeA (n : ℕ) (F : Type*) [Field F] : Type _ :=
  StructAlg F (PreprojectiveAlgebrasTypeA.tensor n F)

/-- The basis of classes of paths of `Π(A_n)`, numbered by `PreprojectiveAlgebrasTypeA.indexEquiv`. -/
noncomputable def PreprojectiveAlgebrasTypeA.basis (n : ℕ) (F : Type*) [Field F] :
    Basis (Fin (n * (n + 1) * (n + 2) / 6)) F (PreprojectiveAlgebrasTypeA n F) :=
  StructAlg.basis

/-- The multiplication `(x, y) ↦ xy` of `Π(A_n)`. -/
noncomputable def preprojectiveTypeAMultiplication (n : ℕ) (F : Type*) [Field F] :
    PreprojectiveAlgebrasTypeA n F →ₗ[F] PreprojectiveAlgebrasTypeA n F →ₗ[F] PreprojectiveAlgebrasTypeA n F :=
  LinearMap.mul F (PreprojectiveAlgebrasTypeA n F)

/-- Squaring `x ↦ xx` in `Π(A_n)`: the coordinates of the square in the basis of classes of paths,
as polynomials in the coordinates of `x`. -/
noncomputable def preprojectiveTypeASquaring (n : ℕ) (F : Type*) [Field F] :
    Fin (n * (n + 1) * (n + 2) / 6) → MvPolynomial (Fin (n * (n + 1) * (n + 2) / 6)) F :=
  diagonalPolynomial (PreprojectiveAlgebrasTypeA.basis n F) (PreprojectiveAlgebrasTypeA.basis n F)
    (LinearMap.mul F (PreprojectiveAlgebrasTypeA n F))

/-- The commutator `(x, y) ↦ xy - yx` of `Π(A_n)`. -/
noncomputable def preprojectiveTypeACommutator (n : ℕ) (F : Type*) [Field F] :
    PreprojectiveAlgebrasTypeA n F →ₗ[F] PreprojectiveAlgebrasTypeA n F →ₗ[F] PreprojectiveAlgebrasTypeA n F :=
  LinearMap.mul F (PreprojectiveAlgebrasTypeA n F) - (LinearMap.mul F (PreprojectiveAlgebrasTypeA n F)).flip

end Catalogue
