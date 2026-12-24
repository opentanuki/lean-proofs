import Catalogue.NaturalMaps.AdditionsGroupsTransforms

/-! Checks of the addition maps of the group algebras against their records: the
polynomials, evaluated at the coordinates of two elements in the basis of the algebra, give the
coordinates of the sum, which is the definition in the records. -/

namespace Catalogue.Tests.AdditionsGroupsTransforms

open Catalogue OpenTanuki MvPolynomial Module Polynomial Finset

/-- The addition polynomials of M003423 give the coordinates of the sum in the basis of O000009. -/
example (n : ℕ) (R : Type*) [CommRing R] (x₀ y₀ : (ElementaryAbelian2GroupAlgebras n R)) (i₀ : Fin (2 ^ n)) :
    MvPolynomial.eval (Fin.append ((ElementaryAbelian2GroupAlgebras.basis n R).repr x₀) ((ElementaryAbelian2GroupAlgebras.basis n R).repr y₀))
      (elementaryAbelian2GroupAlgebraAddition n R i₀) = (ElementaryAbelian2GroupAlgebras.basis n R).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 5`, for dimension 4 from the formula of O000009. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (elementaryAbelian2GroupAlgebraAddition 2 ℚ ⟨1, by decide⟩) = 6 := by
  simp [elementaryAbelian2GroupAlgebraAddition, basisAddition]
  norm_num

/-- The addition polynomials of M003452 give the coordinates of the sum in the basis of O000124. -/
example (G : Type*) [Group G] [Fintype G] (R : Type*) [CommRing R] {N : ℕ} (e : G ≃ Fin N) (x₀ y₀ : (GroupAlgebras G R)) (i₀ : Fin N) :
    MvPolynomial.eval (Fin.append ((GroupAlgebras.basis G R e).repr x₀) ((GroupAlgebras.basis G R e).repr y₀))
      (groupAlgebraAddition G R e i₀) = (GroupAlgebras.basis G R e).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003453 give the coordinates of the sum in the basis of O000125. -/
example (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] (x₀ y₀ : (GreenAlgebrasCyclicPrimeOrder p R)) (i₀ : Fin p) :
    MvPolynomial.eval (Fin.append ((GreenAlgebrasCyclicPrimeOrder.basis p R).repr x₀) ((GreenAlgebrasCyclicPrimeOrder.basis p R).repr y₀))
      (greenAlgebraAdditionForCyclicGroupsOfPrimeOrder p R i₀) = (GreenAlgebrasCyclicPrimeOrder.basis p R).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003588 give the coordinates of the sum in the basis of O000356. -/
example (d : ℕ) (n : Fin d → ℕ) [∀ i, NeZero (n i)] (R : Type*) [CommRing R] (x₀ y₀ : (FiniteAbelianGroupAlgebras d n R)) (i₀ : Fin (∏ i, n i)) :
    MvPolynomial.eval (Fin.append ((FiniteAbelianGroupAlgebras.basis d n R).repr x₀) ((FiniteAbelianGroupAlgebras.basis d n R).repr y₀))
      (finiteAbelianGroupAlgebraAddition d n R i₀) = (FiniteAbelianGroupAlgebras.basis d n R).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003589 give the coordinates of the sum in the basis of O000357. -/
example (n : ℕ) (R : Type*) [CommRing R] (x₀ y₀ : (SymmetricGroupAlgebras n R)) (i₀ : Fin n.factorial) :
    MvPolynomial.eval (Fin.append ((SymmetricGroupAlgebras.basis n R).repr x₀) ((SymmetricGroupAlgebras.basis n R).repr y₀))
      (groupAlgebraAdditionForTheSymmetricGroups n R i₀) = (SymmetricGroupAlgebras.basis n R).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003590 give the coordinates of the sum in the basis of O000358. -/
example (N : ℕ) [NeZero N] (R : Type*) [CommRing R] (x₀ y₀ : (DihedralGroupAlgebras N R)) (i₀ : Fin (2 * N)) :
    MvPolynomial.eval (Fin.append ((DihedralGroupAlgebras.basis N R).repr x₀) ((DihedralGroupAlgebras.basis N R).repr y₀))
      (groupAlgebraAdditionForTheDihedralGroups N R i₀) = (DihedralGroupAlgebras.basis N R).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003591 give the coordinates of the sum in the basis of O000359. -/
example (R : Type*) [CommRing R] (x₀ y₀ : (QuaternionGroupAlgebra R)) (i₀ : Fin 8) :
    MvPolynomial.eval (Fin.append ((QuaternionGroupAlgebra.basis R).repr x₀) ((QuaternionGroupAlgebra.basis R).repr y₀))
      (groupAlgebraAdditionForTheQuaternionGroup R i₀) = (QuaternionGroupAlgebra.basis R).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 9`, for dimension 8 from the formula of O000359. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (groupAlgebraAdditionForTheQuaternionGroup ℚ ⟨1, by decide⟩) = 10 := by
  simp [groupAlgebraAdditionForTheQuaternionGroup, basisAddition]
  norm_num

/-- The addition polynomials of M003592 give the coordinates of the sum in the basis of O000360. -/
example (G : Type*) [Group G] [Fintype G] (n : ℕ) (R : Type*) [CommRing R] {m : ℕ} (e : G ≃ Fin m) (x₀ y₀ : (WreathProductGroupAlgebras G n R)) (i₀ : Fin (m ^ n * n.factorial)) :
    MvPolynomial.eval (Fin.append ((WreathProductGroupAlgebras.basis G n R e).repr x₀) ((WreathProductGroupAlgebras.basis G n R e).repr y₀))
      (groupAlgebraAdditionForWreathProducts G n R e i₀) = (WreathProductGroupAlgebras.basis G n R e).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

end Catalogue.Tests.AdditionsGroupsTransforms
