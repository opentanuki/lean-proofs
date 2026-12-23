import Catalogue.Support.LeibnizNilpotent
import OpenTanuki.Catalogue.AlmostAbelian

/-! The almost-abelian Lie algebras and their bracket: O000206 (Almost-abelian Lie algebras) and
M000456 (Almost-abelian Lie bracket).

For a `(d - 1) × (d - 1)` matrix `D = (D_{ij})` with rows and columns indexed by `1, …, d - 1`,
here at the indices `0, …, d - 2`, the Lie algebra `F ⋉_D F^{d-1}` is given by its structure
constants in the basis `e_0, e_1, …, e_{d-1}`, at the indices `0, …, d - 1`, and its product is
its bracket. For `d = d' + 1` the constants agree with the library's tensor
`Tensor.almostAbelian D`. The definitions make sense for every `d`, and the record takes `d ≥ 2`. -/

namespace Catalogue

open OpenTanuki Module

/-- The structure constants of `F ⋉_D F^{d-1}`: `[e_0, e_j] := ∑_{i=1}^{d-1} D_{ij} e_i` and
`[e_j, e_0] := -[e_0, e_j]` for `1 ≤ j ≤ d - 1`, and `[e_i, e_j] := 0` for `i, j ≥ 1`, with `D_{ij}`
the entry of `D` at the indices `i - 1` and `j - 1`. -/
def AlmostAbelianLieAlgebras.tensor (d : ℕ) {R : Type*} [CommRing R]
    (D : Matrix (Fin (d - 1)) (Fin (d - 1)) R) : Tensor d d d R :=
  fun a b c =>
    if h : (a : ℕ) = 0 ∧ 1 ≤ (b : ℕ) ∧ 1 ≤ (c : ℕ) then
      D ⟨c - 1, by omega⟩ ⟨b - 1, by omega⟩
    else if h' : 1 ≤ (a : ℕ) ∧ (b : ℕ) = 0 ∧ 1 ≤ (c : ℕ) then
      -D ⟨c - 1, by omega⟩ ⟨a - 1, by omega⟩
    else 0

/-- The almost-abelian Lie algebra `F ⋉_D F^{d-1}` over a field `F`, for a `(d - 1) × (d - 1)`
matrix `D` over `F`: the Lie algebra with basis `e_0, e_1, …, e_{d-1}` whose nonzero brackets of
basis elements are `[e_0, e_j] := ∑_{i=1}^{d-1} D_{ij} e_i =: -[e_j, e_0]` for `1 ≤ j ≤ d - 1`,
the product of this type. -/
abbrev AlmostAbelianLieAlgebras (d : ℕ) (F : Type*) [Field F]
    (D : Matrix (Fin (d - 1)) (Fin (d - 1)) F) : Type _ :=
  StructAlg F (AlmostAbelianLieAlgebras.tensor d D)

/-- The basis `e_0, e_1, …, e_{d-1}` of `F ⋉_D F^{d-1}`. -/
noncomputable def AlmostAbelianLieAlgebras.basis (d : ℕ) (F : Type*) [Field F]
    (D : Matrix (Fin (d - 1)) (Fin (d - 1)) F) :
    Basis (Fin d) F (AlmostAbelianLieAlgebras d F D) :=
  StructAlg.basis

namespace AlmostAbelianLieAlgebras

/-- For `d = d' + 1`, the structure constants are the library's tensor `Tensor.almostAbelian`. -/
theorem tensor_eq_almostAbelian (d : ℕ) {R : Type*} [CommRing R]
    (D : Matrix (Fin d) (Fin d) R) : tensor (d + 1) D = Tensor.almostAbelian D := by
  funext a b c
  cases a using Fin.cases <;> cases b using Fin.cases <;> cases c using Fin.cases <;>
    simp [tensor]

/-- The structure constants are alternating. -/
theorem tensor_swap (d : ℕ) {R : Type*} [CommRing R] (D : Matrix (Fin (d - 1)) (Fin (d - 1)) R)
    (a b c : Fin d) : tensor d D b a c = -tensor d D a b c := by
  simp only [tensor]
  split_ifs <;> first | (exfalso; omega) | simp

/-- The bracket of a basis element with itself is zero. -/
theorem tensor_self (d : ℕ) {R : Type*} [CommRing R] (D : Matrix (Fin (d - 1)) (Fin (d - 1)) R)
    (a c : Fin d) : tensor d D a a c = 0 := by
  simp only [tensor]
  split_ifs <;> first | (exfalso; omega) | rfl

/-- The bracket of `F ⋉_D F^{d-1}` is alternating. -/
theorem mul_self (d : ℕ) (F : Type*) [Field F] (D : Matrix (Fin (d - 1)) (Fin (d - 1)) F)
    (x : AlmostAbelianLieAlgebras d F D) : x * x = 0 :=
  StructAlg.mul_self_of_tensor (tensor_swap d D) (tensor_self d D) x

/-- The bracket of `F ⋉_D F^{d-1}` satisfies the Jacobi identity in Leibniz form. -/
theorem leibniz (d : ℕ) (F : Type*) [Field F] (D : Matrix (Fin (d - 1)) (Fin (d - 1)) F)
    (x y z : AlmostAbelianLieAlgebras d F D) : x * (y * z) = x * y * z + y * (x * z) := by
  rcases d with _ | d
  · exact StructAlg.ext fun k => k.elim0
  · refine StructAlg.leibniz_of_tensor (fun i j k l => ?_) x y z
    rw [tensor_eq_almostAbelian]
    cases i using Fin.cases <;> cases j using Fin.cases <;> cases k using Fin.cases <;>
      cases l using Fin.cases <;> simp [Fin.sum_univ_succ, mul_comm]

end AlmostAbelianLieAlgebras

/-- `F ⋉_D F^{d-1}` is a Lie ring whose bracket is its product. -/
instance AlmostAbelianLieAlgebras.instLieRing (d : ℕ) (F : Type*) [Field F]
    (D : Matrix (Fin (d - 1)) (Fin (d - 1)) F) : LieRing (AlmostAbelianLieAlgebras d F D) :=
  StructAlg.lieRing (AlmostAbelianLieAlgebras.mul_self d F D)
    (AlmostAbelianLieAlgebras.leibniz d F D)

/-- `F ⋉_D F^{d-1}` is a Lie algebra over `F`. -/
instance AlmostAbelianLieAlgebras.instLieAlgebra (d : ℕ) (F : Type*) [Field F]
    (D : Matrix (Fin (d - 1)) (Fin (d - 1)) F) : LieAlgebra F (AlmostAbelianLieAlgebras d F D) :=
  StructAlg.lieAlgebra (AlmostAbelianLieAlgebras.mul_self d F D)
    (AlmostAbelianLieAlgebras.leibniz d F D)

/-- The bracket of `F ⋉_D F^{d-1}`, the bilinear map `(x, y) ↦ [x, y]`. -/
noncomputable def almostAbelianLieBracket (d : ℕ) (F : Type*) [Field F]
    (D : Matrix (Fin (d - 1)) (Fin (d - 1)) F) :
    AlmostAbelianLieAlgebras d F D →ₗ[F] AlmostAbelianLieAlgebras d F D →ₗ[F]
      AlmostAbelianLieAlgebras d F D :=
  LinearMap.mul F (AlmostAbelianLieAlgebras d F D)

/-- The bracket map of `F ⋉_D F^{d-1}` is the Lie bracket. -/
theorem almostAbelianLieBracket_apply (d : ℕ) (F : Type*) [Field F]
    (D : Matrix (Fin (d - 1)) (Fin (d - 1)) F) (x y : AlmostAbelianLieAlgebras d F D) :
    almostAbelianLieBracket d F D x y = ⁅x, y⁆ :=
  rfl

end Catalogue
