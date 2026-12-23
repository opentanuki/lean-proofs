import Catalogue.Support.LeibnizNilpotent

/-! The Zassenhaus algebras and their bracket: O000216 (Zassenhaus algebras) and M000466 (Bracket of
the Zassenhaus algebras).

For a prime `p`, the field `𝔽_q` with `q := p^r` elements is any field `K` given with a listing
`e : K ≃ Fin (p^r)` of its elements, which the record makes part of the data, and a field `F`
containing it is an `F` with an algebra structure over `K`. The record's condition that `F` have
characteristic `p` is not imposed separately; it holds for every such `F`, a fact not proved here.
The algebra `W(1; r)` is given by its structure constants in the basis `e_α` for `α ∈ 𝔽_q`, where
`e_α` has the index `e α`, and its product is its bracket. The bracket is graded by the additive
group of `𝔽_q`, which reduces the Jacobi identity to an identity in `𝔽_q`. -/

namespace Catalogue

open OpenTanuki Module

/-- The structure constants of `W(1; r)`: with `e_α` at the index `e α`,
`[e_α, e_β] := (β - α) e_{α+β}`. -/
def ZassenhausAlgebras.tensor {K : Type*} [Field K] [DecidableEq K] {N : ℕ} (e : K ≃ Fin N)
    (R : Type*) [CommRing R] [Algebra K R] : Tensor N N N R :=
  fun a b c => if e.symm c = e.symm a + e.symm b then algebraMap K R (e.symm b - e.symm a) else 0

/-- The Zassenhaus algebra `W(1; r)` over a field `F` containing the field `K = 𝔽_q` with `q = p^r`
elements, listed by `e`: the Lie algebra with basis `e_α` for `α ∈ 𝔽_q` and bracket
`[e_α, e_β] := (β - α) e_{α+β}`, the product of this type. -/
abbrev ZassenhausAlgebras (p r : ℕ) [Fact p.Prime] {K : Type*} [Field K] [DecidableEq K]
    (e : K ≃ Fin (p ^ r)) (F : Type*) [Field F] [Algebra K F] : Type _ :=
  StructAlg F (ZassenhausAlgebras.tensor e F)

/-- The basis `e_α`, `α ∈ 𝔽_q`, of `W(1; r)`, with `e_α` at the index `e α`. -/
noncomputable def ZassenhausAlgebras.basis (p r : ℕ) [Fact p.Prime] {K : Type*} [Field K]
    [DecidableEq K] (e : K ≃ Fin (p ^ r)) (F : Type*) [Field F] [Algebra K F] :
    Basis (Fin (p ^ r)) F (ZassenhausAlgebras p r e F) :=
  StructAlg.basis

namespace ZassenhausAlgebras

variable {K : Type*} [Field K] [DecidableEq K] {N : ℕ} (e : K ≃ Fin N)

/-- The structure constants in graded form: the bracket of `e_α` and `e_β` is a multiple of
`e_{α+β}`. -/
theorem tensor_eq (R : Type*) [CommRing R] [Algebra K R] (a b c : Fin N) :
    tensor e R a b c =
      if c = e (e.symm a + e.symm b) then algebraMap K R (e.symm b - e.symm a) else 0 := by
  simp only [tensor, Equiv.symm_apply_eq]

/-- The bracket of `W(1; r)` is alternating. -/
theorem mul_self (F : Type*) [Field F] [Algebra K F] (x : StructAlg F (tensor e F)) :
    x * x = 0 :=
  StructAlg.mul_self_of_tensor
    (fun a b c => by
      simp only [tensor, add_comm (e.symm b)]
      split_ifs
      · rw [← map_neg, neg_sub]
      · rw [neg_zero])
    (fun a c => by simp [tensor]) x

/-- The bracket of `W(1; r)` satisfies the Jacobi identity in Leibniz form. -/
theorem leibniz (F : Type*) [Field F] [Algebra K F] (x y z : StructAlg F (tensor e F)) :
    x * (y * z) = x * y * z + y * (x * z) :=
  StructAlg.leibniz_of_graded (fun a b => e (e.symm a + e.symm b))
    (fun a b => algebraMap K F (e.symm b - e.symm a)) (tensor_eq e F)
    (fun i j k => by simp only [Equiv.symm_apply_apply, add_assoc])
    (fun i j k => by simp only [Equiv.symm_apply_apply, add_left_comm])
    (fun i j k => by
      simp only [Equiv.symm_apply_apply, ← map_mul, ← map_add]
      congr 1
      ring) x y z

end ZassenhausAlgebras

/-- `W(1; r)` is a Lie ring whose bracket is its product. -/
instance ZassenhausAlgebras.instLieRing (p r : ℕ) [Fact p.Prime] {K : Type*} [Field K]
    [DecidableEq K] (e : K ≃ Fin (p ^ r)) (F : Type*) [Field F] [Algebra K F] :
    LieRing (ZassenhausAlgebras p r e F) :=
  StructAlg.lieRing (ZassenhausAlgebras.mul_self e F) (ZassenhausAlgebras.leibniz e F)

/-- `W(1; r)` is a Lie algebra over `F`. -/
instance ZassenhausAlgebras.instLieAlgebra (p r : ℕ) [Fact p.Prime] {K : Type*} [Field K]
    [DecidableEq K] (e : K ≃ Fin (p ^ r)) (F : Type*) [Field F] [Algebra K F] :
    LieAlgebra F (ZassenhausAlgebras p r e F) :=
  StructAlg.lieAlgebra (ZassenhausAlgebras.mul_self e F) (ZassenhausAlgebras.leibniz e F)

/-- The bracket of `W(1; r)`, the bilinear map `(x, y) ↦ [x, y]`. -/
noncomputable def zassenhausBracket (p r : ℕ) [Fact p.Prime] {K : Type*} [Field K]
    [DecidableEq K] (e : K ≃ Fin (p ^ r)) (F : Type*) [Field F] [Algebra K F] :
    ZassenhausAlgebras p r e F →ₗ[F] ZassenhausAlgebras p r e F →ₗ[F] ZassenhausAlgebras p r e F :=
  LinearMap.mul F (ZassenhausAlgebras p r e F)

/-- The bracket map of `W(1; r)` is the Lie bracket. -/
theorem zassenhausBracket_apply (p r : ℕ) [Fact p.Prime] {K : Type*} [Field K] [DecidableEq K]
    (e : K ≃ Fin (p ^ r)) (F : Type*) [Field F] [Algebra K F] (x y : ZassenhausAlgebras p r e F) :
    zassenhausBracket p r e F x y = ⁅x, y⁆ :=
  rfl

end Catalogue
