import Catalogue.NaturalMaps.AdditionsHypercomplex

/-! Checks of the addition maps of the Cayley-Dickson and other hypercomplex algebras against their records: the
polynomials, evaluated at the coordinates of two elements in the basis of the algebra, give the
coordinates of the sum, which is the definition in the records. -/

namespace Catalogue.Tests.AdditionsHypercomplex

open Catalogue OpenTanuki MvPolynomial Module Polynomial Finset

/-- The addition polynomials of M003420 give the coordinates of the sum in the basis of O000005. -/
example (F : Type*) [Field F] [CharP F 2] (x₀ y₀ : (OctonionsCharacteristic2 F)) (i₀ : Fin 8) :
    MvPolynomial.eval (Fin.append ((OctonionsCharacteristic2.basis F).repr x₀) ((OctonionsCharacteristic2.basis F).repr y₀))
      (octonionAdditionInCharacteristic2 F i₀) = (OctonionsCharacteristic2.basis F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003421 give the coordinates of the sum in the basis of O000006. -/
example (n : ℕ) (R : Type*) [CommRing R] (x₀ y₀ : (CayleyDicksonAlgebras n R)) (i₀ : Fin (2 ^ n)) :
    MvPolynomial.eval (Fin.append ((CayleyDicksonAlgebras.basis n R).repr x₀) ((CayleyDicksonAlgebras.basis n R).repr y₀))
      (cayleyDicksonAddition n R i₀) = (CayleyDicksonAlgebras.basis n R).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 5`, for dimension 4 from the formula of O000006. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (cayleyDicksonAddition 2 ℚ ⟨1, by decide⟩) = 6 := by
  simp [cayleyDicksonAddition, basisAddition]
  norm_num

/-- The addition polynomials of M003422 give the coordinates of the sum in the basis of O000008. -/
example (n : ℕ) (R : Type*) [CommRing R] (x₀ y₀ : (CayleyDicksonLoopAlgebras n R)) (i₀ : Fin (2 ^ (n + 1))) :
    MvPolynomial.eval (Fin.append ((CayleyDicksonLoopAlgebras.basis n R).repr x₀) ((CayleyDicksonLoopAlgebras.basis n R).repr y₀))
      (cayleyDicksonLoopAlgebraAddition n R i₀) = (CayleyDicksonLoopAlgebras.basis n R).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 9`, for dimension 8 from the formula of O000008. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (cayleyDicksonLoopAlgebraAddition 2 ℚ ⟨1, by decide⟩) = 10 := by
  simp [cayleyDicksonLoopAlgebraAddition, basisAddition]
  norm_num

/-- The addition polynomials of M003424 give the coordinates of the sum in the basis of O000010. -/
example (R : Type*) [CommRing R] (x₀ y₀ : (Octonions R)) (i₀ : Fin 8) :
    MvPolynomial.eval (Fin.append ((Octonions.basis R).repr x₀) ((Octonions.basis R).repr y₀))
      (octonionAddition R i₀) = (Octonions.basis R).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 9`, for dimension 8 from the formula of O000010. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (octonionAddition ℚ ⟨1, by decide⟩) = 10 := by
  simp [octonionAddition, basisAddition]
  norm_num

/-- The addition polynomials of M003425 give the coordinates of the sum in the basis of O000011. -/
example (R : Type*) [CommRing R] (x₀ y₀ : (Sedenions R)) (i₀ : Fin 16) :
    MvPolynomial.eval (Fin.append ((Sedenions.basis R).repr x₀) ((Sedenions.basis R).repr y₀))
      (sedenionAddition R i₀) = (Sedenions.basis R).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 17`, for dimension 16 from the formula of O000011. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (sedenionAddition ℚ ⟨1, by decide⟩) = 18 := by
  simp [sedenionAddition, basisAddition]
  norm_num

/-- The addition polynomials of M003426 give the coordinates of the sum in the basis of O000012. -/
example (R : Type*) [CommRing R] (x₀ y₀ : (Trigintaduonions R)) (i₀ : Fin 32) :
    MvPolynomial.eval (Fin.append ((Trigintaduonions.basis R).repr x₀) ((Trigintaduonions.basis R).repr y₀))
      (trigintaduonionAddition R i₀) = (Trigintaduonions.basis R).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 33`, for dimension 32 from the formula of O000012. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (trigintaduonionAddition ℚ ⟨1, by decide⟩) = 34 := by
  simp [trigintaduonionAddition, basisAddition]
  norm_num

/-- The addition polynomials of M003427 give the coordinates of the sum in the basis of O000013. -/
example (R : Type*) [CommRing R] (x₀ y₀ : (Pentarnions R)) (i₀ : Fin 5) :
    MvPolynomial.eval (Fin.append ((Pentarnions.basis R).repr x₀) ((Pentarnions.basis R).repr y₀))
      (pentarnionAddition R i₀) = (Pentarnions.basis R).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 6`, for dimension 5 from the formula of O000013. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (pentarnionAddition ℚ ⟨1, by decide⟩) = 7 := by
  simp [pentarnionAddition, basisAddition]
  norm_num

/-- The addition polynomials of M003428 give the coordinates of the sum in the basis of O000014. -/
example (R : Type*) [CommRing R] (x₀ y₀ : (Trionions R)) (i₀ : Fin 3) :
    MvPolynomial.eval (Fin.append ((Trionions.basis R).repr x₀) ((Trionions.basis R).repr y₀))
      (trionionAddition R i₀) = (Trionions.basis R).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 4`, for dimension 3 from the formula of O000014. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (trionionAddition ℚ ⟨1, by decide⟩) = 5 := by
  simp [trionionAddition, basisAddition]
  norm_num

/-- The addition polynomials of M003561 give the coordinates of the sum in the basis of O000303. -/
example (R : Type*) [CommRing R] (x₀ y₀ : (SplitOctonions R)) (i₀ : Fin 8) :
    MvPolynomial.eval (Fin.append ((SplitOctonions.basis R).repr x₀) ((SplitOctonions.basis R).repr y₀))
      (splitOctonionAddition R i₀) = (SplitOctonions.basis R).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 9`, for dimension 8 from the formula of O000303. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (splitOctonionAddition ℚ ⟨1, by decide⟩) = 10 := by
  simp [splitOctonionAddition, basisAddition]
  norm_num

/-- The addition polynomials of M003563 give the coordinates of the sum in the basis of O000305. -/
example (R : Type*) [CommRing R] (x₀ y₀ : (DualNumbers R)) (i₀ : Fin 2) :
    MvPolynomial.eval (Fin.append ((DualNumbers.basis R).repr x₀) ((DualNumbers.basis R).repr y₀))
      (dualNumberAddition R i₀) = (DualNumbers.basis R).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 3`, for dimension 2 from the formula of O000305. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (dualNumberAddition ℚ ⟨1, by decide⟩) = 4 := by
  simp [dualNumberAddition, basisAddition]
  norm_num

/-- The addition polynomials of M003564 give the coordinates of the sum in the basis of O000306. -/
example (R : Type*) [CommRing R] (x₀ y₀ : (SplitComplexNumbers R)) (i₀ : Fin 2) :
    MvPolynomial.eval (Fin.append ((SplitComplexNumbers.basis R).repr x₀) ((SplitComplexNumbers.basis R).repr y₀))
      (splitComplexAddition R i₀) = (SplitComplexNumbers.basis R).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 3`, for dimension 2 from the formula of O000306. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (splitComplexAddition ℚ ⟨1, by decide⟩) = 4 := by
  simp [splitComplexAddition, basisAddition]
  norm_num

/-- The addition polynomials of M003565 give the coordinates of the sum in the basis of O000307. -/
example (R : Type*) [CommRing R] (x₀ y₀ : (BicomplexNumbers R)) (i₀ : Fin 4) :
    MvPolynomial.eval (Fin.append ((BicomplexNumbers.basis R).repr x₀) ((BicomplexNumbers.basis R).repr y₀))
      (bicomplexAddition R i₀) = (BicomplexNumbers.basis R).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 5`, for dimension 4 from the formula of O000307. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (bicomplexAddition ℚ ⟨1, by decide⟩) = 6 := by
  simp [bicomplexAddition, basisAddition]
  norm_num

/-- The addition polynomials of M003566 give the coordinates of the sum in the basis of O000308. -/
example (n : ℕ) (R : Type*) [CommRing R] (x₀ y₀ : (MulticomplexNumbers n R)) (i₀ : Fin (2 ^ n)) :
    MvPolynomial.eval (Fin.append ((MulticomplexNumbers.basis n R).repr x₀) ((MulticomplexNumbers.basis n R).repr y₀))
      (multicomplexAddition n R i₀) = (MulticomplexNumbers.basis n R).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 5`, for dimension 4 from the formula of O000308. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (multicomplexAddition 2 ℚ ⟨1, by decide⟩) = 6 := by
  simp [multicomplexAddition, basisAddition]
  norm_num

/-- The addition polynomials of M003567 give the coordinates of the sum in the basis of O000309. -/
example (R : Type*) [CommRing R] (x₀ y₀ : (HyperDualNumbers R)) (i₀ : Fin 4) :
    MvPolynomial.eval (Fin.append ((HyperDualNumbers.basis R).repr x₀) ((HyperDualNumbers.basis R).repr y₀))
      (hyperDualAddition R i₀) = (HyperDualNumbers.basis R).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 5`, for dimension 4 from the formula of O000309. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (hyperDualAddition ℚ ⟨1, by decide⟩) = 6 := by
  simp [hyperDualAddition, basisAddition]
  norm_num

/-- The addition polynomials of M003568 give the coordinates of the sum in the basis of O000310. -/
example (R : Type*) [CommRing R] (x₀ y₀ : (SplitQuaternions R)) (i₀ : Fin 4) :
    MvPolynomial.eval (Fin.append ((SplitQuaternions.basis R).repr x₀) ((SplitQuaternions.basis R).repr y₀))
      (splitQuaternionAddition R i₀) = (SplitQuaternions.basis R).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 5`, for dimension 4 from the formula of O000310. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (splitQuaternionAddition ℚ ⟨1, by decide⟩) = 6 := by
  simp [splitQuaternionAddition, basisAddition]
  norm_num

/-- The addition polynomials of M003569 give the coordinates of the sum in the basis of O000311. -/
example (R : Type*) [CommRing R] (x₀ y₀ : (Biquaternions R)) (i₀ : Fin 8) :
    MvPolynomial.eval (Fin.append ((Biquaternions.basis R).repr x₀) ((Biquaternions.basis R).repr y₀))
      (biquaternionAddition R i₀) = (Biquaternions.basis R).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 9`, for dimension 8 from the formula of O000311. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (biquaternionAddition ℚ ⟨1, by decide⟩) = 10 := by
  simp [biquaternionAddition, basisAddition]
  norm_num

/-- The addition polynomials of M003570 give the coordinates of the sum in the basis of O000312. -/
example (R : Type*) [CommRing R] (x₀ y₀ : (DualQuaternions R)) (i₀ : Fin 8) :
    MvPolynomial.eval (Fin.append ((DualQuaternions.basis R).repr x₀) ((DualQuaternions.basis R).repr y₀))
      (dualQuaternionAddition R i₀) = (DualQuaternions.basis R).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 9`, for dimension 8 from the formula of O000312. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (dualQuaternionAddition ℚ ⟨1, by decide⟩) = 10 := by
  simp [dualQuaternionAddition, basisAddition]
  norm_num

/-- The addition polynomials of M003571 give the coordinates of the sum in the basis of O000313. -/
example (R : Type*) [CommRing R] (x₀ y₀ : (HyperbolicQuaternions R)) (i₀ : Fin 4) :
    MvPolynomial.eval (Fin.append ((HyperbolicQuaternions.basis R).repr x₀) ((HyperbolicQuaternions.basis R).repr y₀))
      (hyperbolicQuaternionAddition R i₀) = (HyperbolicQuaternions.basis R).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 5`, for dimension 4 from the formula of O000313. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (hyperbolicQuaternionAddition ℚ ⟨1, by decide⟩) = 6 := by
  simp [hyperbolicQuaternionAddition, basisAddition]
  norm_num

end Catalogue.Tests.AdditionsHypercomplex
