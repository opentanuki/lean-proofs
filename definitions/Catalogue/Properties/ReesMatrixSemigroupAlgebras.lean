import Catalogue.ReesMatrixSemigroupAlgebras
import Catalogue.Properties.ReesMatrixSemigroups
import Mathlib.Data.Matrix.Basis

/-! The properties of the Rees matrix semigroup algebras `R[𝓜[G; I, Λ; P]]` that the record
O000642 asserts: associativity, since the semigroup is associative, and noncommutativity for
`m ≥ 2` and `n ≥ 1` over a nonzero ring, by the transfer theorem
`MagmaAlgebra.isCommutative_iff`.

The Munn identification of the record's construction is proved over every commutative ring: the
linear map `munn` with `[(i, g, λ)] ↦ E_{iλ}(g)` to the `m × n` matrices over `R[G]` turns the
product into the sandwich product `(A, B) ↦ APB` with `P` read in `R[G]` (`munn_mul`), and it is a
bijection (`munn_bijective`), since the entries of the image record the coefficients
(`munn_coeff`). -/

namespace Catalogue.ReesMatrixSemigroupAlgebras

open OpenTanuki Structures Properties

variable {G : Type*} [Group G] [Fintype G] {m n : ℕ}

/-- The Rees matrix semigroup algebra `R[𝓜[G; I, Λ; P]]` is associative, since the Rees matrix
semigroup is. -/
theorem isAssociative (P : Matrix (Fin n) (Fin m) G) (R : Type*) [CommRing R] :
    IsAssociative (ReesMatrixSemigroupAlgebras G m n P R) :=
  MagmaAlgebra.isAssociative R (ReesMatrixSemigroups.isAssociative P)

/-- For `m ≥ 2`, `n ≥ 1`, and a nonzero ring `R`, the Rees matrix semigroup algebra
`R[𝓜[G; I, Λ; P]]` is not commutative, since the Rees matrix semigroup is not and its elements
are independent basis elements. -/
theorem not_isCommutative (hm : 2 ≤ m) (hn : 0 < n) (P : Matrix (Fin n) (Fin m) G) (R : Type*)
    [CommRing R] [Nontrivial R] : ¬ IsCommutative (ReesMatrixSemigroupAlgebras G m n P R) :=
  fun h => ReesMatrixSemigroups.not_isCommutative hm hn P ((MagmaAlgebra.isCommutative_iff R).1 h)

open MonoidAlgebra

/-- The sandwich matrix `P` with its entries read in the group algebra `R[G]`. -/
noncomputable def sandwich (P : Matrix (Fin n) (Fin m) G) (R : Type*) [CommRing R] :
    Matrix (Fin n) (Fin m) (MonoidAlgebra R G) :=
  P.map fun g => single g 1

/-- The Munn map `R[𝓜[G; I, Λ; P]] → M_{m × n}(R[G])`, the linear map that sends `[(i, g, λ)]` to
the `m × n` matrix `E_{iλ}(g)` with the single entry `g` at `(i, λ)`. -/
noncomputable def munn (P : Matrix (Fin n) (Fin m) G) (R : Type*) [CommRing R] :
    ReesMatrixSemigroupAlgebras G m n P R →ₗ[R] Matrix (Fin m) (Fin n) (MonoidAlgebra R G) :=
  (MonoidAlgebra.basis (ReesMatrixSemigroups G m n P) R).constr R fun x =>
    Matrix.single x.i x.l (single x.g 1)

/-- The Munn map on `r[(i, g, λ)]` is `E_{iλ}(rg)`. -/
theorem munn_single (P : Matrix (Fin n) (Fin m) G) (R : Type*) [CommRing R]
    (x : ReesMatrixSemigroups G m n P) (r : R) :
    munn P R (single x r) = Matrix.single x.i x.l (single x.g r) := by
  have : (single x r : ReesMatrixSemigroupAlgebras G m n P R) =
      r • MonoidAlgebra.basis (ReesMatrixSemigroups G m n P) R x := by
    rw [MonoidAlgebra.basis_apply, smul_single', mul_one]
  rw [this, map_smul, munn, Module.Basis.constr_basis, Matrix.smul_single, smul_single', mul_one]

/-- The Munn map turns the product of `R[𝓜]` into the sandwich product: `Ψ(ab) = Ψ(a) P Ψ(b)`. -/
theorem munn_mul (P : Matrix (Fin n) (Fin m) G) (R : Type*) [CommRing R]
    (a b : ReesMatrixSemigroupAlgebras G m n P R) :
    munn P R (a * b) = munn P R a * sandwich P R * munn P R b := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a a' ha ha' => rw [add_mul, map_add, ha, ha', map_add, Matrix.add_mul, Matrix.add_mul]
  | single x r =>
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp
    | add b b' hb hb' => rw [mul_add, map_add, hb, hb', map_add, Matrix.mul_add]
    | single y s =>
      rw [single_mul_single, munn_single, munn_single, munn_single, Matrix.single_mul_mul_single]
      congr 1
      simp only [sandwich, Matrix.map_apply, single_mul_single, mul_one, ReesMatrixSemigroups.mul_def]

/-- The coefficient of `g` in the entry `(i, λ)` of the Munn image of `a` is the coefficient of
`[(i, g, λ)]` in `a`. -/
theorem munn_coeff (P : Matrix (Fin n) (Fin m) G) (R : Type*) [CommRing R]
    (a : ReesMatrixSemigroupAlgebras G m n P R) (i : Fin m) (l : Fin n) (g : G) :
    (munn P R a i l).coeff g = a.coeff ⟨i, g, l⟩ := by
  classical
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, Matrix.add_apply, coeff_add, Finsupp.add_apply, ha, hb]
  | single x r =>
    rw [munn_single]
    obtain ⟨i', g', l'⟩ := x
    by_cases h1 : i' = i <;> by_cases h2 : l' = l <;> by_cases h3 : g' = g <;>
      simp [coeff_single, Matrix.single, h1, h2, h3]

/-- The Munn map is injective: the entries of the image record all coefficients. -/
theorem munn_injective (P : Matrix (Fin n) (Fin m) G) (R : Type*) [CommRing R] :
    Function.Injective (munn P R) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  ext x
  obtain ⟨i, g, l⟩ := x
  rw [← munn_coeff, ha]
  rfl

/-- The Munn map is surjective: `E_{iλ}(c)` is the image of a combination of the elements
`[(i, g, λ)]`, and every matrix is a sum of such matrices. -/
theorem munn_surjective (P : Matrix (Fin n) (Fin m) G) (R : Type*) [CommRing R] :
    Function.Surjective (munn P R) := by
  have h : ∀ (i : Fin m) (l : Fin n) (c : MonoidAlgebra R G),
      Matrix.single i l c ∈ LinearMap.range (munn P R) := by
    intro i l c
    induction c using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, by rw [map_zero, Matrix.single_zero]⟩
    | add a b ha hb =>
      rw [Matrix.single_add]
      exact add_mem ha hb
    | single g r => exact ⟨single ⟨i, g, l⟩ r, munn_single P R _ r⟩
  intro M
  have : M ∈ LinearMap.range (munn P R) := by
    rw [Matrix.matrix_eq_sum_single M]
    exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun l _ => h i l _
  obtain ⟨a, ha⟩ := this
  exact ⟨a, ha⟩

/-- The Munn identification: the linear map `Ψ : R[𝓜[G; I, Λ; P]] → M_{m × n}(R[G])` with
`Ψ([(i, g, λ)]) := E_{iλ}(g)` is a bijection that carries the product to the sandwich product
`(A, B) ↦ APB`, so that `R[𝓜]` is the Munn algebra of these matrices. -/
theorem munn_bijective (P : Matrix (Fin n) (Fin m) G) (R : Type*) [CommRing R] :
    Function.Bijective (munn P R) :=
  ⟨munn_injective P R, munn_surjective P R⟩

end Catalogue.ReesMatrixSemigroupAlgebras
