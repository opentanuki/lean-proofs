import Catalogue.Basic
import Mathlib.FieldTheory.Finite.Basic

/-! The algebras of linearized polynomials and their maps: O000385 (Algebras of linearized
polynomials), M001388 (Linearized polynomial composition), M001389 (Linearized polynomial
evaluation), and M001390 (Gabidulin encoding).

Let `q` be the number of elements of the finite field `K` and `L := K[y]/(g)`, Mathlib's
`AdjoinRoot g`. The algebra is given by its structure constants in the basis `y^a z^{q^b}`,
`a, b < m`, ordered first by `b` and then by `a` (index `m b + a`):
`(y^a z^{q^i}) ∘ (y^c z^{q^j}) := y^{a + c q^i} z^{q^{(i+j) mod m}}`, with `y^{a + c q^i}` reduced
modulo `g`, which is the record's `α σ^i(β) z^{q^{(i+j) mod m}}` for `α = y^a` and `β = y^c`. The
record asks `g` to be monic and irreducible of degree `m`; the algebra and the evaluation take `g`
without these conditions and agree with the record under them, and the encoding, whose output is
written in the basis `1, y, …, y^(m-1)` of `L`, takes `g` monic of degree `m` (`hdeg`, `hcoeff`).
The record says that the algebra is associative and unital; the ring structure is missing here,
since the associativity of these structure constants, which rests on the Frobenius map `σ` being a
ring homomorphism of `L` with `σ^m = 1`, true when `g` is irreducible of degree `m`, is not proved.
The powers `β^{q^i}` are written as the powers of the Frobenius map `x ↦ x^q` of `L` over `K`,
Mathlib's `FiniteField.frobeniusAlgHom`, and `frobenius_pow_apply` identifies them. -/

namespace Catalogue

open OpenTanuki Finset Module Polynomial

/-- The structure constants of the algebra of linearized polynomials in the basis `y^a z^{q^b}`
(index `m b + a`): `(y^a z^{q^i}) ∘ (y^c z^{q^j})` has the coefficient of `y^e` in
`y^{a + c q^i} mod g` at `y^e z^{q^{(i+j) mod m}}`, and zero elsewhere. -/
noncomputable def LinearizedPolynomialAlgebras.tensor (m : ℕ) (K : Type*) [Field K] [Fintype K]
    (g : K[X]) : Tensor (m * m) (m * m) (m * m) K :=
  fun x y z =>
    let i := (finProdFinEquiv.symm x).1
    let a := (finProdFinEquiv.symm x).2
    let j := (finProdFinEquiv.symm y).1
    let c := (finProdFinEquiv.symm y).2
    if ((finProdFinEquiv.symm z).1 : ℕ) = ((i : ℕ) + j) % m then
      ((X ^ ((a : ℕ) + c * Fintype.card K ^ (i : ℕ))) %ₘ g).coeff (finProdFinEquiv.symm z).2
    else 0

/-- The algebra `L[x; σ]/(x^m - 1)` of linearized polynomials `∑_{i<m} a_i z^{q^i}` over
`L = K[y]/(g)`, taken modulo `z^{q^m} - z` and multiplied by composition, as an algebra over the
finite field `K`. -/
abbrev LinearizedPolynomialAlgebras (m : ℕ) (K : Type*) [Field K] [Fintype K] (g : K[X]) :
    Type _ :=
  StructAlg K (LinearizedPolynomialAlgebras.tensor m K g)

/-- The basis `y^a z^{q^b}` of the algebra of linearized polynomials, ordered first by `b` and then
by `a`: the element with index `m b + a` is `y^a z^{q^b}`. -/
noncomputable def LinearizedPolynomialAlgebras.basis (m : ℕ) (K : Type*) [Field K] [Fintype K]
    (g : K[X]) : Basis (Fin (m * m)) K (LinearizedPolynomialAlgebras m K g) :=
  StructAlg.basis

/-- The composition `A ∘ B` of linearized polynomials modulo `z^{q^m} - z`, the bilinear map of the
algebra, with `c_k = ∑ i, a_i σ^i(b_{(k-i) mod m})`. -/
noncomputable def linearizedPolynomialComposition (m : ℕ) (K : Type*) [Field K] [Fintype K]
    (g : K[X]) :
    LinearizedPolynomialAlgebras m K g →ₗ[K] LinearizedPolynomialAlgebras m K g →ₗ[K]
      LinearizedPolynomialAlgebras m K g :=
  LinearMap.mul K (LinearizedPolynomialAlgebras m K g)

/-- The `i`-th power of the Frobenius map of `L` over `K` sends `β` to `β^{q^i}`. -/
theorem frobenius_pow_apply (K : Type*) [Field K] [Fintype K] (g : K[X]) (i : ℕ)
    (β : AdjoinRoot g) :
    ((FiniteField.frobeniusAlgHom K (AdjoinRoot g)).toLinearMap ^ i) β =
      β ^ (Fintype.card K ^ i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply, ih, AlgHom.toLinearMap_apply,
      FiniteField.frobeniusAlgHom_apply, ← pow_mul, pow_succ]

/-- The coefficient `a_i = ∑_a A_{m i + a} y^a ∈ L` of `z^{q^i}` in the linearized polynomial with
the coordinates `A`. -/
noncomputable def LinearizedPolynomialAlgebras.coeff (m : ℕ) (K : Type*) [Field K] [Fintype K]
    (g : K[X]) (i : Fin m) : LinearizedPolynomialAlgebras m K g →ₗ[K] AdjoinRoot g where
  toFun A := ∑ a : Fin m, A (finProdFinEquiv (i, a)) • AdjoinRoot.root g ^ (a : ℕ)
  map_add' A B := by
    simp only [StructAlg.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c A := by
    simp only [StructAlg.smul_apply, Finset.smul_sum, mul_smul, RingHom.id_apply]

/-- The evaluation `A(β) := ∑_{i<m} a_i β^{q^i}` of a linearized polynomial `A` at `β ∈ L`, bilinear
over `K`, with `β^{q^i}` written as the `i`-th power of the Frobenius map. -/
noncomputable def linearizedPolynomialEvaluation (m : ℕ) (K : Type*) [Field K] [Fintype K]
    (g : K[X]) : LinearizedPolynomialAlgebras m K g →ₗ[K] AdjoinRoot g →ₗ[K] AdjoinRoot g :=
  ∑ i : Fin m, (LinearMap.mul K (AdjoinRoot g)).compl₁₂ (LinearizedPolynomialAlgebras.coeff m K g i)
    ((FiniteField.frobeniusAlgHom K (AdjoinRoot g)).toLinearMap ^ (i : ℕ))

/-- The encoding `c_j := f(β_j) = ∑_{i<k} f_i β_j^{q^i}` of the message `f = ∑_{i<k} f_i z^{q^i}`
of a Gabidulin code with the evaluation points `β_1, …, β_n ∈ L`, where `β_j^{q^i}` is the image of
`β_j` under the `i`-th power of the Frobenius automorphism `σ(a) := a^q` of `L`: the coordinates of
`f_i` in the basis `1, y, …, y^(m-1)` have the indices `m i + a`, and those of `c_j` the indices
`m j + e`. The record asks `n ≤ m`, `k ≤ n`, and points linearly independent over `K`; the
definition does not use these conditions. -/
noncomputable def gabidulinEncoding (m n k : ℕ) (K : Type*) [Field K] [Fintype K] (g : K[X])
    (hdeg : g.degree ≤ m) (hcoeff : g.coeff m = 1) (points : Fin n → AdjoinRoot g) :
    (Fin (k * m) → K) →ₗ[K] (Fin (n * m) → K) :=
  LinearMap.pi fun o : Fin (n * m) =>
    (LinearMap.proj (finProdFinEquiv.symm o).2 ∘ₗ
      (monicQuotientBasis g m hdeg hcoeff).equivFun.toLinearMap) ∘ₗ
    ∑ i : Fin k, (LinearMap.mulRight K
        (((FiniteField.frobeniusAlgHom K (AdjoinRoot g)).toLinearMap ^ (i : ℕ))
          (points (finProdFinEquiv.symm o).1))) ∘ₗ
      { toFun := fun f => ∑ a : Fin m, f (finProdFinEquiv (i, a)) • AdjoinRoot.root g ^ (a : ℕ)
        map_add' := fun f f' => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c f => by
          simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul, RingHom.id_apply] }

end Catalogue
