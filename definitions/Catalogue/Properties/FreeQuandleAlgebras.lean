import Catalogue.FreeQuandleAlgebras
import Catalogue.Properties.FreeQuandles

/-! The properties of the free quandle algebras `R[FQ_k]` that the record O000655 asserts, for
`k ≥ 2` and a nonzero ring `R`: neither associativity nor commutativity, since the free quandle
has neither, by the transfer theorems `MagmaAlgebra.isAssociative_iff` and
`MagmaAlgebra.isCommutative_iff`. For `k = 1` the algebra is associative, commutative, and unital
(`isAssociative_one`, `isCommutative_one`, `isUnital_one`), since `FQ_1` has one element; for
`k ≥ 2` it is not unital (`not_isUnital`), since right multiplication in `FQ_k` is injective. -/

namespace Catalogue.FreeQuandleAlgebras

open OpenTanuki Structures Properties

/-- For `k ≥ 2` and a nonzero ring `R`, the free quandle algebra `R[FQ_k]` is not associative:
`([x_1][x_2])[x_2] = [x_2⁻² x_1 x_2²]` and `[x_1]([x_2][x_2]) = [x_2⁻¹ x_1 x_2]`. -/
theorem not_isAssociative {k : ℕ} (hk : 2 ≤ k) (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsAssociative (FreeQuandleAlgebras k R) := fun h =>
  FreeQuandles.not_isAssociative hk ((MagmaAlgebra.isAssociative_iff R).1 h)

/-- For `k ≥ 2` and a nonzero ring `R`, the free quandle algebra `R[FQ_k]` is not commutative:
`[x_1][x_2] = [x_2⁻¹ x_1 x_2]` and `[x_2][x_1] = [x_1⁻¹ x_2 x_1]`. -/
theorem not_isCommutative {k : ℕ} (hk : 2 ≤ k) (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsCommutative (FreeQuandleAlgebras k R) := fun h =>
  FreeQuandles.not_isCommutative hk ((MagmaAlgebra.isCommutative_iff R).1 h)

/-- The free quandle algebra `R[FQ_1]` on one generator is associative, since `FQ_1` has one
element. -/
theorem isAssociative_one (R : Type*) [CommRing R] : IsAssociative (FreeQuandleAlgebras 1 R) :=
  MagmaAlgebra.isAssociative R FreeQuandles.isAssociative_one

/-- The free quandle algebra `R[FQ_1]` on one generator is commutative, since `FQ_1` has one
element. -/
theorem isCommutative_one (R : Type*) [CommRing R] : IsCommutative (FreeQuandleAlgebras 1 R) :=
  MagmaAlgebra.isCommutative R FreeQuandles.isCommutative_one

/-- The free quandle algebra `R[FQ_1]` on one generator is unital, with identity `[x_1]`. -/
theorem isUnital_one (R : Type*) [CommRing R] : Properties.IsUnital (FreeQuandleAlgebras 1 R) :=
  MagmaAlgebra.isUnital R FreeQuandles.isUnital_one

open FreeQuandles in
/-- For `k ≥ 2` and a nonzero ring `R`, the free quandle algebra `R[FQ_k]` is not unital: a left
identity `u` would have the coefficient `1` at `[x_1]`, since the coefficient of `[x_1]` in
`u[x_1]` is that of `[x_1]` in `u`, and then `u[x_2]` would have the coefficient `1` at
`[x_1 ▷ x_2]`, which differs from `[x_2]`. -/
theorem not_isUnital {k : ℕ} (hk : 2 ≤ k) (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ Properties.IsUnital (FreeQuandleAlgebras k R) := by
  rintro ⟨u, hu⟩
  set a : FreeQuandles k := gen ⟨0, by omega⟩
  set b : FreeQuandles k := gen ⟨1, hk⟩
  have hcoeff : ∀ x y : FreeQuandles k,
      (u * MonoidAlgebra.single y 1).coeff (x * y) = u.coeff x := fun x y => by
    rw [MonoidAlgebra.coeff_mul_single_eq_coeff_mul x, mul_one]
    exact fun m _ => (mul_right_injective y).eq_iff
  have h1 := hcoeff a a
  rw [(hu _).1, isIdempotent k a, MonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h1
  have h2 := hcoeff a b
  have hne : a * b ≠ b := fun h => by
    have := congrArg (fun u : FreeQuandles k => FreeGroupWitness.rep k (val u) 0) h
    simp only [a, b, gen, val_mul, val_conj, inv_one, mul_one, one_mul, _root_.map_mul,
      Equiv.Perm.mul_apply, FreeGroupWitness.rep_x1 hk, FreeGroupWitness.rep_x2,
      FreeGroupWitness.rep_x2_inv] at this
    omega
  rw [(hu _).1, MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne, ← h1] at h2
  exact one_ne_zero h2.symm

end Catalogue.FreeQuandleAlgebras
