import Catalogue.NaturalMaps.AdditionsHopfQuiverLocal

/-! Checks of the addition maps of the local, quiver, Nichols, and Hopf algebras against their records: the
polynomials, evaluated at the coordinates of two elements in the basis of the algebra, give the
coordinates of the sum, which is the definition in the records. -/

namespace Catalogue.Tests.AdditionsHopfQuiverLocal

open Catalogue OpenTanuki MvPolynomial Module Polynomial Finset

/-- The addition polynomials of M003443 give the coordinates of the sum in the basis of O000115. -/
example (n : ℕ) (R : Type*) [CommRing R] (x₀ y₀ : (TruncatedDirichletConvolutionAlgebras n R)) (i₀ : Fin n) :
    MvPolynomial.eval (Fin.append ((TruncatedDirichletConvolutionAlgebras.basis n R).repr x₀) ((TruncatedDirichletConvolutionAlgebras.basis n R).repr y₀))
      (truncatedDirichletConvolutionAddition n R i₀) = (TruncatedDirichletConvolutionAlgebras.basis n R).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 3`, for dimension 2 from the formula of O000115. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (truncatedDirichletConvolutionAddition 2 ℚ ⟨1, by decide⟩) = 4 := by
  simp [truncatedDirichletConvolutionAddition, basisAddition]
  norm_num

/-- The addition polynomials of M003444 give the coordinates of the sum in the basis of O000116. -/
example (n : ℕ) (R : Type*) [CommRing R] (x₀ y₀ : (TruncatedUnitaryConvolutionAlgebras n R)) (i₀ : Fin n) :
    MvPolynomial.eval (Fin.append ((TruncatedUnitaryConvolutionAlgebras.basis n R).repr x₀) ((TruncatedUnitaryConvolutionAlgebras.basis n R).repr y₀))
      (truncatedUnitaryConvolutionAddition n R i₀) = (TruncatedUnitaryConvolutionAlgebras.basis n R).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 3`, for dimension 2 from the formula of O000116. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (truncatedUnitaryConvolutionAddition 2 ℚ ⟨1, by decide⟩) = 4 := by
  simp [truncatedUnitaryConvolutionAddition, basisAddition]
  norm_num

/-- The addition polynomials of M003445 give the coordinates of the sum in the basis of O000117. -/
example (r d : ℕ) (R : Type*) [CommRing R] (x₀ y₀ : (TruncatedFreeAssociativeAlgebras r d R)) (i₀ : Fin (∑ l : Fin (d + 1), r ^ (l : ℕ))) :
    MvPolynomial.eval (Fin.append ((TruncatedFreeAssociativeAlgebras.basis r d R).repr x₀) ((TruncatedFreeAssociativeAlgebras.basis r d R).repr y₀))
      (truncatedFreeAssociativeAddition r d R i₀) = (TruncatedFreeAssociativeAlgebras.basis r d R).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003448 give the coordinates of the sum in the basis of O000120. -/
example (r : ℕ) (K : Type*) [Field K] [DecidableEq K] (F : MvPolynomial (Fin r) K) (x₀ y₀ : (ApolarAlgebras r K F)) (i₀ : Fin (ApolarAlgebras.dim r K F)) :
    MvPolynomial.eval (Fin.append ((ApolarAlgebras.basis r K F).repr x₀) ((ApolarAlgebras.basis r K F).repr y₀))
      (apolarAlgebraAddition r K F i₀) = (ApolarAlgebras.basis r K F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003449 give the coordinates of the sum in the basis of O000121. -/
example (k n : ℕ) (R : Type*) [CommRing R] (x₀ y₀ : (GrassmannianCohomologyAlgebras k n R)) (i₀ : Fin (n.choose k)) :
    MvPolynomial.eval (Fin.append ((GrassmannianCohomologyAlgebras.basis k n R).repr x₀) ((GrassmannianCohomologyAlgebras.basis k n R).repr y₀))
      (grassmannianCohomologyAddition k n R i₀) = (GrassmannianCohomologyAlgebras.basis k n R).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003450 give the coordinates of the sum in the basis of O000122. -/
example (n : ℕ) (K : Type*) [Field K] (q : K) (x₀ y₀ : (QuantumCompleteIntersections n K q)) (i₀ : Fin (n * n)) :
    MvPolynomial.eval (Fin.append ((QuantumCompleteIntersections.basis n K q).repr x₀) ((QuantumCompleteIntersections.basis n K q).repr y₀))
      (quantumCompleteIntersectionAddition n K q i₀) = (QuantumCompleteIntersections.basis n K q).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003451 give the coordinates of the sum in the basis of O000123. -/
example (m n : ℕ) (K : Type*) [Field K] [Fintype K] (g : K[X]) (hg : g.Monic) (hdeg : g.natDegree = m) (x₀ y₀ : (TruncatedSkewPolynomialAlgebras m n K g hg hdeg)) (i₀ : Fin (m * n)) :
    MvPolynomial.eval (Fin.append ((TruncatedSkewPolynomialAlgebras.basis m n K g hg hdeg).repr x₀) ((TruncatedSkewPolynomialAlgebras.basis m n K g hg hdeg).repr y₀))
      (truncatedSkewPolynomialAddition m n K g hg hdeg i₀) = (TruncatedSkewPolynomialAlgebras.basis m n K g hg hdeg).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003523 give the coordinates of the sum in the basis of O000265. -/
example (v a : ℕ) (s t : Fin a → Fin v) (F : Type*) [Field F] (x₀ y₀ : (RadicalSquareZeroPathAlgebras v a s t F)) (i₀ : Fin (v + a)) :
    MvPolynomial.eval (Fin.append ((RadicalSquareZeroPathAlgebras.basis v a s t F).repr x₀) ((RadicalSquareZeroPathAlgebras.basis v a s t F).repr y₀))
      (radicalSquareZeroPathAddition v a s t F i₀) = (RadicalSquareZeroPathAlgebras.basis v a s t F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003524 give the coordinates of the sum in the basis of O000266. -/
example (n : ℕ) (F : Type*) [Field F] (x₀ y₀ : (PreprojectiveAlgebrasTypeA n F)) (i₀ : Fin (n * (n + 1) * (n + 2) / 6)) :
    MvPolynomial.eval (Fin.append ((PreprojectiveAlgebrasTypeA.basis n F).repr x₀) ((PreprojectiveAlgebrasTypeA.basis n F).repr y₀))
      (preprojectiveTypeAAddition n F i₀) = (PreprojectiveAlgebrasTypeA.basis n F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003525 give the coordinates of the sum in the basis of O000267. -/
example (ℓ m : ℕ) (F : Type*) [Field F] (x₀ y₀ : (BeilinsonAlgebras ℓ m F)) (i₀ : Fin (∑ k ∈ range (ℓ + 1), (ℓ + 1 - k) * (m + k - 1).choose k)) :
    MvPolynomial.eval (Fin.append ((BeilinsonAlgebras.basis ℓ m F).repr x₀) ((BeilinsonAlgebras.basis ℓ m F).repr y₀))
      (beilinsonAddition ℓ m F i₀) = (BeilinsonAlgebras.basis ℓ m F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003526 give the coordinates of the sum in the basis of O000268. -/
example (r m : ℕ) (F : Type*) [Field F] (x₀ y₀ : (SymmetricNakayamaAlgebras r m F)) (i₀ : Fin (r * (m * r + 1))) :
    MvPolynomial.eval (Fin.append ((SymmetricNakayamaAlgebras.basis r m F).repr x₀) ((SymmetricNakayamaAlgebras.basis r m F).repr y₀))
      (symmetricNakayamaAddition r m F i₀) = (SymmetricNakayamaAlgebras.basis r m F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 11`, for dimension 10 from the formula of O000268. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (symmetricNakayamaAddition 2 2 ℚ ⟨1, by decide⟩) = 12 := by
  simp [symmetricNakayamaAddition, basisAddition]
  norm_num

/-- The addition polynomials of M003527 give the coordinates of the sum in the basis of O000269. -/
example {v : ℕ} (Γ : SimpleGraph (Fin v)) [DecidableRel Γ.Adj] (F : Type*) [Field F] (x₀ y₀ : (ZigzagAlgebras Γ F)) (i₀ : Fin (2 * v + 2 * #Γ.edgeFinset)) :
    MvPolynomial.eval (Fin.append ((ZigzagAlgebras.basis Γ F).repr x₀) ((ZigzagAlgebras.basis Γ F).repr y₀))
      (zigzagAddition Γ F i₀) = (ZigzagAlgebras.basis Γ F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003528 give the coordinates of the sum in the basis of O000270. -/
example (F : Type*) [Field F] (x₀ y₀ : (ErdmannSchrollAlgebra F)) (i₀ : Fin 11) :
    MvPolynomial.eval (Fin.append ((ErdmannSchrollAlgebra.basis F).repr x₀) ((ErdmannSchrollAlgebra.basis F).repr y₀))
      (erdmannSchrollAddition F i₀) = (ErdmannSchrollAlgebra.basis F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 12`, for dimension 11 from the formula of O000270. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (erdmannSchrollAddition ℚ ⟨1, by decide⟩) = 13 := by
  simp [erdmannSchrollAddition, basisAddition]
  norm_num

/-- The addition polynomials of M003529 give the coordinates of the sum in the basis of O000271. -/
example (r s : ℕ) (S : Fin s ↪ Fin r × Fin r) (unital : Bool) (F : Type*) [Field F] (x₀ y₀ : (MonomialAlgebrasRadicalCubeZero r s S unital F)) (i₀ : Fin ((if unital then 1 else 0) + r + s)) :
    MvPolynomial.eval (Fin.append ((MonomialAlgebrasRadicalCubeZero.basis r s S unital F).repr x₀) ((MonomialAlgebrasRadicalCubeZero.basis r s S unital F).repr y₀))
      (monomialRadicalCubeZeroAddition r s S unital F i₀) = (MonomialAlgebrasRadicalCubeZero.basis r s S unital F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003530 give the coordinates of the sum in the basis of O000272. -/
example (t : ℕ) (b : Fin t → ℕ) (M : Fin t → Fin t → ℕ) (F : Type*) [Field F] (x₀ y₀ : (RadicalSquareZeroAlgebrasMatrixFactors t b M F)) (i₀ : Fin (∑ i, b i ^ 2 + ∑ i, ∑ j, M i j * b i * b j)) :
    MvPolynomial.eval (Fin.append ((RadicalSquareZeroAlgebrasMatrixFactors.basis t b M F).repr x₀) ((RadicalSquareZeroAlgebrasMatrixFactors.basis t b M F).repr y₀))
      (radicalSquareZeroMatrixFactorAddition t b M F i₀) = (RadicalSquareZeroAlgebrasMatrixFactors.basis t b M F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003531 give the coordinates of the sum in the basis of O000273. -/
example (F : Type*) [Field F] (x₀ y₀ : (FominKirillovAlgebras F)) (i₀ : Fin 12) :
    MvPolynomial.eval (Fin.append ((FominKirillovAlgebras.basis F).repr x₀) ((FominKirillovAlgebras.basis F).repr y₀))
      (fominKirillovAddition F i₀) = (FominKirillovAlgebras.basis F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003532 give the coordinates of the sum in the basis of O000274. -/
example (F : Type*) [Field F] (α₁ α₂ : F) (x₀ y₀ : (FominKirillovE3Deformations F α₁ α₂)) (i₀ : Fin 12) :
    MvPolynomial.eval (Fin.append ((FominKirillovE3Deformations.basis F α₁ α₂).repr x₀) ((FominKirillovE3Deformations.basis F α₁ α₂).repr y₀))
      (fominKirillovE3DeformationAddition F α₁ α₂ i₀) = (FominKirillovE3Deformations.basis F α₁ α₂).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003533 give the coordinates of the sum in the basis of O000275. -/
example (F : Type*) [Field F] (x₀ y₀ : (TetrahedralNicholsAlgebra F)) (i₀ : Fin 72) :
    MvPolynomial.eval (Fin.append ((TetrahedralNicholsAlgebra.basis F).repr x₀) ((TetrahedralNicholsAlgebra.basis F).repr y₀))
      (tetrahedralNicholsAddition F i₀) = (TetrahedralNicholsAlgebra.basis F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 73`, for dimension 72 from the formula of O000275. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (tetrahedralNicholsAddition ℚ ⟨1, by decide⟩) = 74 := by
  simp [tetrahedralNicholsAddition, basisAddition]
  norm_num

/-- The addition polynomials of M003534 give the coordinates of the sum in the basis of O000276. -/
example (G : Type*) [Group G] [DecidableEq G] (N : ℕ) (e : Fin N ≃ G) (F : Type*) [Field F] (ω : G → G → G → Fˣ) (x₀ y₀ : (TwistedDrinfeldDoubles G N e F ω)) (i₀ : Fin (N * N)) :
    MvPolynomial.eval (Fin.append ((TwistedDrinfeldDoubles.basis G N e F ω).repr x₀) ((TwistedDrinfeldDoubles.basis G N e F ω).repr y₀))
      (twistedDrinfeldDoubleAddition G N e F ω i₀) = (TwistedDrinfeldDoubles.basis G N e F ω).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003535 give the coordinates of the sum in the basis of O000277. -/
example (n : ℕ) (F : Type*) [Field F] (x₀ y₀ : (ExteriorBosonizationHopfAlgebras n F)) (i₀ : Fin (2 ^ (n + 1))) :
    MvPolynomial.eval (Fin.append ((ExteriorBosonizationHopfAlgebras.basis n F).repr x₀) ((ExteriorBosonizationHopfAlgebras.basis n F).repr y₀))
      (exteriorBosonizationAddition n F i₀) = (ExteriorBosonizationHopfAlgebras.basis n F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 9`, for dimension 8 from the formula of O000277. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (exteriorBosonizationAddition 2 ℚ ⟨1, by decide⟩) = 10 := by
  simp [exteriorBosonizationAddition, basisAddition]
  norm_num

/-- The addition polynomials of M003536 give the coordinates of the sum in the basis of O000278. -/
example (n : ℕ) (F : Type*) [Field F] (ζ : F) (hζ : IsPrimitiveRoot ζ n) (x₀ y₀ : (TaftAlgebras n F ζ hζ)) (i₀ : Fin (n * n)) :
    MvPolynomial.eval (Fin.append ((TaftAlgebras.basis n F ζ hζ).repr x₀) ((TaftAlgebras.basis n F ζ hζ).repr y₀))
      (taftAddition n F ζ hζ i₀) = (TaftAlgebras.basis n F ζ hζ).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003537 give the coordinates of the sum in the basis of O000279. -/
example (m p : ℕ) (F : Type*) [Field F] [CharP F p] (x₀ y₀ : (RestrictedEnvelopingAlgebrasHeisenberg m p F)) (i₀ : Fin (p ^ (2 * m + 1))) :
    MvPolynomial.eval (Fin.append ((RestrictedEnvelopingAlgebrasHeisenberg.basis m p F).repr x₀) ((RestrictedEnvelopingAlgebrasHeisenberg.basis m p F).repr y₀))
      (restrictedHeisenbergEnvelopingAddition m p F i₀) = (RestrictedEnvelopingAlgebrasHeisenberg.basis m p F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003538 give the coordinates of the sum in the basis of O000280. -/
example (p : ℕ) (F : Type*) [Field F] [CharP F p] (x₀ y₀ : (RestrictedEnvelopingAlgebrasSl2 p F)) (i₀ : Fin (p ^ 3)) :
    MvPolynomial.eval (Fin.append ((RestrictedEnvelopingAlgebrasSl2.basis p F).repr x₀) ((RestrictedEnvelopingAlgebrasSl2.basis p F).repr y₀))
      (restrictedSl2EnvelopingAddition p F i₀) = (RestrictedEnvelopingAlgebrasSl2.basis p F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003557 give the coordinates of the sum in the basis of O000299. -/
example (k : ℕ) (F : Type*) [Field F] (x₀ y₀ : (VerlindeFusionAlgebrasA1 k F)) (i₀ : Fin (k + 1)) :
    MvPolynomial.eval (Fin.append ((VerlindeFusionAlgebrasA1.basis k F).repr x₀) ((VerlindeFusionAlgebrasA1.basis k F).repr y₀))
      (verlindeA1FusionAddition k F i₀) = (VerlindeFusionAlgebrasA1.basis k F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 4`, for dimension 3 from the formula of O000299. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (verlindeA1FusionAddition 2 ℚ ⟨1, by decide⟩) = 5 := by
  simp [verlindeA1FusionAddition, basisAddition]
  norm_num

end Catalogue.Tests.AdditionsHopfQuiverLocal
