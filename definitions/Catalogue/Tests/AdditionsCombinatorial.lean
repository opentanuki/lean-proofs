import Catalogue.NaturalMaps.AdditionsCombinatorial

/-! Checks of the addition maps of the diagram, Hecke, Schur, association scheme, and semigroup algebras against their records: the
polynomials, evaluated at the coordinates of two elements in the basis of the algebra, give the
coordinates of the sum, which is the definition in the records. -/

namespace Catalogue.Tests.AdditionsCombinatorial

open Catalogue OpenTanuki MvPolynomial Module Polynomial Finset

/-- The addition polynomials of M003516 give the coordinates of the sum in the basis of O000258. -/
example (n : ℕ) (F : Type*) [Field F] (x : F) (x₀ y₀ : (MotzkinAlgebras n F x)) (i₀ : Fin (motzkinNumber (2 * n))) :
    MvPolynomial.eval (Fin.append ((MotzkinAlgebras.basis n F x).repr x₀) ((MotzkinAlgebras.basis n F x).repr y₀))
      (motzkinAddition n F x i₀) = (MotzkinAlgebras.basis n F x).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003517 give the coordinates of the sum in the basis of O000259. -/
example (n : ℕ) (F : Type*) [Field F] (δ : F) (x₀ y₀ : (BrauerAlgebras n F δ)) (i₀ : Fin (Nat.doubleFactorial (2 * n - 1))) :
    MvPolynomial.eval (Fin.append ((BrauerAlgebras.basis n F δ).repr x₀) ((BrauerAlgebras.basis n F δ).repr y₀))
      (brauerAddition n F δ i₀) = (BrauerAlgebras.basis n F δ).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003518 give the coordinates of the sum in the basis of O000260. -/
example (n : ℕ) (F : Type*) [Field F] (δ : F) (x₀ y₀ : (PartitionAlgebras n F δ)) (i₀ : Fin ((PartitionAlgebras.diagrams n).length)) :
    MvPolynomial.eval (Fin.append ((PartitionAlgebras.basis n F δ).repr x₀) ((PartitionAlgebras.basis n F δ).repr y₀))
      (partitionAlgebraAddition n F δ i₀) = (PartitionAlgebras.basis n F δ).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003519 give the coordinates of the sum in the basis of O000261. -/
example {B : Type*} {M : CoxeterMatrix B} {W : Type*} [Group W] [DecidableEq W] (cs : CoxeterSystem M W) {d : ℕ} (e : Fin d ≃ W) (F : Type*) [Field F] (q : F) (x₀ y₀ : (IwahoriHeckeAlgebras cs e F q)) (i₀ : Fin d) :
    MvPolynomial.eval (Fin.append ((IwahoriHeckeAlgebras.basis cs e F q).repr x₀) ((IwahoriHeckeAlgebras.basis cs e F q).repr y₀))
      (iwahoriHeckeAddition cs e F q i₀) = (IwahoriHeckeAlgebras.basis cs e F q).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003520 give the coordinates of the sum in the basis of O000262. -/
example {B : Type*} {M : CoxeterMatrix B} {W : Type*} [Group W] [DecidableEq W] (cs : CoxeterSystem M W) {d : ℕ} (e : Fin d ≃ W) (F : Type*) [Field F] (x₀ y₀ : (NilcoxeterAlgebras cs e F)) (i₀ : Fin d) :
    MvPolynomial.eval (Fin.append ((NilcoxeterAlgebras.basis cs e F).repr x₀) ((NilcoxeterAlgebras.basis cs e F).repr y₀))
      (nilcoxeterAddition cs e F i₀) = (NilcoxeterAlgebras.basis cs e F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003521 give the coordinates of the sum in the basis of O000263. -/
example (n r : ℕ) (F : Type*) [Field F] (x₀ y₀ : (SchurAlgebras n r F)) (i₀ : Fin ((SchurAlgebras.matrices n r).length)) :
    MvPolynomial.eval (Fin.append ((SchurAlgebras.basis n r F).repr x₀) ((SchurAlgebras.basis n r F).repr y₀))
      (schurAlgebraAddition n r F i₀) = (SchurAlgebras.basis n r F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003522 give the coordinates of the sum in the basis of O000264. -/
example (n r : ℕ) (F : Type*) [Field F] (x₀ y₀ : (ZeroSchurAlgebras n r F)) (i₀ : Fin ((SchurAlgebras.matrices n r).length)) :
    MvPolynomial.eval (Fin.append ((ZeroSchurAlgebras.basis n r F).repr x₀) ((ZeroSchurAlgebras.basis n r F).repr y₀))
      (zeroSchurAddition n r F i₀) = (ZeroSchurAlgebras.basis n r F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003541 give the coordinates of the sum in the basis of O000283. -/
example (n q : ℕ) (hq : 2 ≤ q) (F : Type*) [Field F] (x₀ y₀ : (HammingSchemeBoseMesnerAlgebras n q hq F)) (i₀ : Fin (n + 1)) :
    MvPolynomial.eval (Fin.append ((HammingSchemeBoseMesnerAlgebras.basis n q hq F).repr x₀) ((HammingSchemeBoseMesnerAlgebras.basis n q hq F).repr y₀))
      (hammingBoseMesnerAddition n q hq F i₀) = (HammingSchemeBoseMesnerAlgebras.basis n q hq F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003542 give the coordinates of the sum in the basis of O000284. -/
example (n q : ℕ) (hq : 2 ≤ q) (F : Type*) [Field F] (x₀ y₀ : (HammingTerwilligerAlgebras n q hq F)) (i₀ : Fin ((HammingTerwilligerAlgebras.quads n q).length)) :
    MvPolynomial.eval (Fin.append ((HammingTerwilligerAlgebras.basis n q hq F).repr x₀) ((HammingTerwilligerAlgebras.basis n q hq F).repr y₀))
      (hammingTerwilligerAddition n q hq F i₀) = (HammingTerwilligerAlgebras.basis n q hq F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003543 give the coordinates of the sum in the basis of O000285. -/
example (N : ℕ) (P : Fin N → Fin N → Prop) [DecidableRel P] (hrefl : ∀ i, P i i) (htrans : ∀ i j k, P i j → P j k → P i k) (F : Type*) [Field F] (x₀ y₀ : (IncidenceAlgebrasPreorders N P hrefl htrans F)) (i₀ : Fin ((IncidenceAlgebrasPreorders.pairs N P).length)) :
    MvPolynomial.eval (Fin.append ((IncidenceAlgebrasPreorders.basis N P hrefl htrans F).repr x₀) ((IncidenceAlgebrasPreorders.basis N P hrefl htrans F).repr y₀))
      (preorderIncidenceAddition N P hrefl htrans F i₀) = (IncidenceAlgebrasPreorders.basis N P hrefl htrans F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003544 give the coordinates of the sum in the basis of O000286. -/
example (n : ℕ) (F : Type*) [Field F] (x₀ y₀ : (BooleanUnionSemilatticeAlgebras n F)) (i₀ : Fin (2 ^ n)) :
    MvPolynomial.eval (Fin.append ((BooleanUnionSemilatticeAlgebras.basis n F).repr x₀) ((BooleanUnionSemilatticeAlgebras.basis n F).repr y₀))
      (booleanSemilatticeAddition n F i₀) = (BooleanUnionSemilatticeAlgebras.basis n F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 5`, for dimension 4 from the formula of O000286. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (booleanSemilatticeAddition 2 ℚ ⟨1, by decide⟩) = 6 := by
  simp [booleanSemilatticeAddition, basisAddition]
  norm_num

/-- The addition polynomials of M003545 give the coordinates of the sum in the basis of O000287. -/
example (n : ℕ) (F : Type*) [Field F] (x₀ y₀ : (CatalanMonoidAlgebras n F)) (i₀ : Fin ((CatalanMonoidAlgebras.monoid n).elems.length)) :
    MvPolynomial.eval (Fin.append ((CatalanMonoidAlgebras.basis n F).repr x₀) ((CatalanMonoidAlgebras.basis n F).repr y₀))
      (catalanMonoidAddition n F i₀) = (CatalanMonoidAlgebras.basis n F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003546 give the coordinates of the sum in the basis of O000288. -/
example (n : ℕ) (F : Type*) [Field F] (x₀ y₀ : (RookMonoidAlgebras n F)) (i₀ : Fin ((RookMonoidAlgebras.monoid n).elems.length)) :
    MvPolynomial.eval (Fin.append ((RookMonoidAlgebras.basis n F).repr x₀) ((RookMonoidAlgebras.basis n F).repr y₀))
      (rookMonoidAddition n F i₀) = (RookMonoidAlgebras.basis n F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003547 give the coordinates of the sum in the basis of O000289. -/
example (n : ℕ) (F : Type*) [Field F] (x₀ y₀ : (PlanarRookMonoidAlgebras n F)) (i₀ : Fin ((PlanarRookMonoidAlgebras.monoid n).elems.length)) :
    MvPolynomial.eval (Fin.append ((PlanarRookMonoidAlgebras.basis n F).repr x₀) ((PlanarRookMonoidAlgebras.basis n F).repr y₀))
      (planarRookMonoidAddition n F i₀) = (PlanarRookMonoidAlgebras.basis n F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003548 give the coordinates of the sum in the basis of O000290. -/
example (n : ℕ) [NeZero n] (F : Type*) [Field F] (x₀ y₀ : (PartialRotationMonoidAlgebras n F)) (i₀ : Fin ((PartialRotationMonoidAlgebras.monoid n).elems.length)) :
    MvPolynomial.eval (Fin.append ((PartialRotationMonoidAlgebras.basis n F).repr x₀) ((PartialRotationMonoidAlgebras.basis n F).repr y₀))
      (partialRotationMonoidAddition n F i₀) = (PartialRotationMonoidAlgebras.basis n F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003549 give the coordinates of the sum in the basis of O000291. -/
example (n : ℕ) (F : Type*) [Field F] (x₀ y₀ : (PartialCyclicShiftMonoidAlgebras n F)) (i₀ : Fin ((PartialCyclicShiftMonoidAlgebras.elems n).length)) :
    MvPolynomial.eval (Fin.append ((PartialCyclicShiftMonoidAlgebras.basis n F).repr x₀) ((PartialCyclicShiftMonoidAlgebras.basis n F).repr y₀))
      (partialCyclicShiftMonoidAddition n F i₀) = (PartialCyclicShiftMonoidAlgebras.basis n F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003550 give the coordinates of the sum in the basis of O000292. -/
example {G : Type*} [Group G] [DecidableEq G] (n : ℕ) {m : ℕ} (eG : Fin m ≃ G) (F : Type*) [Field F] (x₀ y₀ : (WreathRookMonoidAlgebras n eG F)) (i₀ : Fin ((WreathRookMonoidAlgebras.monoid n eG).elems.length)) :
    MvPolynomial.eval (Fin.append ((WreathRookMonoidAlgebras.basis n eG F).repr x₀) ((WreathRookMonoidAlgebras.basis n eG F).repr y₀))
      (wreathRookMonoidAddition n eG F i₀) = (WreathRookMonoidAlgebras.basis n eG F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003551 give the coordinates of the sum in the basis of O000293. -/
example (c : ℕ) (hc : 2 ≤ c) (F : Type*) [Field F] (x₀ y₀ : (FaceSemigroupAlgebrasLineArrangements c hc F)) (i₀ : Fin ((FaceSemigroupAlgebrasLineArrangements.faces c).length)) :
    MvPolynomial.eval (Fin.append ((FaceSemigroupAlgebrasLineArrangements.basis c hc F).repr x₀) ((FaceSemigroupAlgebrasLineArrangements.basis c hc F).repr y₀))
      (lineArrangementFaceAddition c hc F i₀) = (FaceSemigroupAlgebrasLineArrangements.basis c hc F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003552 give the coordinates of the sum in the basis of O000294. -/
example (n : ℕ) (F : Type*) [Field F] (x₀ y₀ : (FreeLeftRegularBandAlgebras n F)) (i₀ : Fin ((FreeLeftRegularBandAlgebras.monoid n).elems.length)) :
    MvPolynomial.eval (Fin.append ((FreeLeftRegularBandAlgebras.basis n F).repr x₀) ((FreeLeftRegularBandAlgebras.basis n F).repr y₀))
      (freeLeftRegularBandAddition n F i₀) = (FreeLeftRegularBandAlgebras.basis n F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003553 give the coordinates of the sum in the basis of O000295. -/
example (n : ℕ) (ordered : Bool) (F : Type*) [Field F] (x₀ y₀ : (PartialTransformationMonoidAlgebras n ordered F)) (i₀ : Fin ((PartialTransformationMonoidAlgebras.monoid n ordered).elems.length)) :
    MvPolynomial.eval (Fin.append ((PartialTransformationMonoidAlgebras.basis n ordered F).repr x₀) ((PartialTransformationMonoidAlgebras.basis n ordered F).repr y₀))
      (partialTransformationMonoidAddition n ordered F i₀) = (PartialTransformationMonoidAlgebras.basis n ordered F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003554 give the coordinates of the sum in the basis of O000296. -/
example (n : ℕ) (F : Type*) [Field F] (x₀ y₀ : (FullTransformationMonoidAlgebras n F)) (i₀ : Fin (n ^ n)) :
    MvPolynomial.eval (Fin.append ((FullTransformationMonoidAlgebras.basis n F).repr x₀) ((FullTransformationMonoidAlgebras.basis n F).repr y₀))
      (fullTransformationMonoidAddition n F i₀) = (FullTransformationMonoidAlgebras.basis n F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 5`, for dimension 4 from the formula of O000296. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (fullTransformationMonoidAddition 2 ℚ ⟨1, by decide⟩) = 6 := by
  simp [fullTransformationMonoidAddition, basisAddition]
  norm_num

/-- The addition polynomials of M003555 give the coordinates of the sum in the basis of O000297. -/
example (n : ℕ) (F : Type*) [Field F] (x₀ y₀ : (KiselmanMonoidAlgebras n F)) (i₀ : Fin ((KiselmanMonoidAlgebras.elems n).length)) :
    MvPolynomial.eval (Fin.append ((KiselmanMonoidAlgebras.basis n F).repr x₀) ((KiselmanMonoidAlgebras.basis n F).repr y₀))
      (kiselmanMonoidAddition n F i₀) = (KiselmanMonoidAlgebras.basis n F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003556 give the coordinates of the sum in the basis of O000298. -/
example (n : ℕ) (F : Type*) [Field F] (x₀ y₀ : (SolomonTitsAlgebras n F)) (i₀ : Fin ((SolomonTitsAlgebras.elems n).length)) :
    MvPolynomial.eval (Fin.append ((SolomonTitsAlgebras.basis n F).repr x₀) ((SolomonTitsAlgebras.basis n F).repr y₀))
      (solomonTitsAddition n F i₀) = (SolomonTitsAlgebras.basis n F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

end Catalogue.Tests.AdditionsCombinatorial
