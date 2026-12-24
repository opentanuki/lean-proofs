import Catalogue.Support.NaturalMaps
import Catalogue.BooleanUnionSemilatticeAlgebras
import Catalogue.BrauerAlgebras
import Catalogue.CatalanMonoidAlgebras
import Catalogue.FaceSemigroupAlgebrasLineArrangements
import Catalogue.FreeLeftRegularBandAlgebras
import Catalogue.FullTransformationMonoidAlgebras
import Catalogue.HammingSchemeBoseMesnerAlgebras
import Catalogue.HammingTerwilligerAlgebras
import Catalogue.IncidenceAlgebrasPreorders
import Catalogue.IwahoriHeckeAlgebras
import Catalogue.KiselmanMonoidAlgebras
import Catalogue.MotzkinAlgebras
import Catalogue.NilcoxeterAlgebras
import Catalogue.PartialCyclicShiftMonoidAlgebras
import Catalogue.PartialRotationMonoidAlgebras
import Catalogue.PartialTransformationMonoidAlgebras
import Catalogue.PartitionAlgebras
import Catalogue.PlanarRookMonoidAlgebras
import Catalogue.RookMonoidAlgebras
import Catalogue.SchurAlgebras
import Catalogue.SolomonTitsAlgebras
import Catalogue.WreathRookMonoidAlgebras
import Catalogue.ZeroSchurAlgebras

/-! Lean definitions of the addition maps of the diagram, Hecke, Schur, association scheme, and semigroup algebras: M003516 (Motzkin algebra addition), M003517 (Brauer algebra addition), M003518 (Partition algebra addition), M003519 (Iwahori-Hecke algebra addition), M003520 (NilCoxeter algebra addition), M003521 (Schur algebra addition), M003522 (0-Schur algebra addition), M003541 (Hamming Bose-Mesner algebra addition), M003542 (Hamming Terwilliger algebra addition), M003543 (Incidence algebra addition), M003544 (Boolean union semilattice algebra addition), M003545 (Catalan monoid algebra addition), M003546 (Rook monoid algebra addition), M003547 (Planar rook monoid algebra addition), M003548 (Partial rotation monoid algebra addition), M003549 (Partial cyclic shift monoid algebra addition), M003550 (Wreath rook monoid algebra addition), M003551 (Line-arrangement face semigroup algebra addition), M003552 (Free left regular band algebra addition), M003553 (Partial transformation monoid algebra addition), M003554 (Full transformation monoid algebra addition), M003555 (Kiselman monoid algebra addition), M003556 (Solomon-Tits algebra addition). Each map is the polynomial
map `(x, y) ↦ x + y` in the coordinates of the basis of its algebra. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module Polynomial Finset

/-- Motzkin algebra addition (M003516), `(x, y) ↦ x + y` in the Motzkin algebras (O000258):
output coordinate `k` is `x_k + y_k` in the basis `MotzkinAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def motzkinAddition (n : ℕ) (F : Type*) [Field F] (x : F) :
    Fin (motzkinNumber (2 * n)) → MvPolynomial (Fin ((motzkinNumber (2 * n)) + (motzkinNumber (2 * n)))) F :=
  basisAddition (MotzkinAlgebras.basis n F x)

/-- Brauer algebra addition (M003517), `(x, y) ↦ x + y` in the Brauer algebras (O000259):
output coordinate `k` is `x_k + y_k` in the basis `BrauerAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def brauerAddition (n : ℕ) (F : Type*) [Field F] (δ : F) :
    Fin (Nat.doubleFactorial (2 * n - 1)) → MvPolynomial (Fin ((Nat.doubleFactorial (2 * n - 1)) + (Nat.doubleFactorial (2 * n - 1)))) F :=
  basisAddition (BrauerAlgebras.basis n F δ)

/-- Partition algebra addition (M003518), `(x, y) ↦ x + y` in the partition algebras (O000260):
output coordinate `k` is `x_k + y_k` in the basis `PartitionAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def partitionAlgebraAddition (n : ℕ) (F : Type*) [Field F] (δ : F) :
    Fin ((PartitionAlgebras.diagrams n).length) → MvPolynomial (Fin (((PartitionAlgebras.diagrams n).length) + ((PartitionAlgebras.diagrams n).length))) F :=
  basisAddition (PartitionAlgebras.basis n F δ)

/-- Iwahori-Hecke algebra addition (M003519), `(x, y) ↦ x + y` in the Iwahori-Hecke algebras of finite Coxeter groups (O000261):
output coordinate `k` is `x_k + y_k` in the basis `IwahoriHeckeAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def iwahoriHeckeAddition {B : Type*} {M : CoxeterMatrix B} {W : Type*} [Group W] [DecidableEq W] (cs : CoxeterSystem M W) {d : ℕ} (e : Fin d ≃ W) (F : Type*) [Field F] (q : F) :
    Fin d → MvPolynomial (Fin (d + d)) F :=
  basisAddition (IwahoriHeckeAlgebras.basis cs e F q)

/-- NilCoxeter algebra addition (M003520), `(x, y) ↦ x + y` in the NilCoxeter algebras of finite Coxeter groups (O000262):
output coordinate `k` is `x_k + y_k` in the basis `NilcoxeterAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def nilcoxeterAddition {B : Type*} {M : CoxeterMatrix B} {W : Type*} [Group W] [DecidableEq W] (cs : CoxeterSystem M W) {d : ℕ} (e : Fin d ≃ W) (F : Type*) [Field F] :
    Fin d → MvPolynomial (Fin (d + d)) F :=
  basisAddition (NilcoxeterAlgebras.basis cs e F)

/-- Schur algebra addition (M003521), `(x, y) ↦ x + y` in the Schur algebras (O000263):
output coordinate `k` is `x_k + y_k` in the basis `SchurAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def schurAlgebraAddition (n r : ℕ) (F : Type*) [Field F] :
    Fin ((SchurAlgebras.matrices n r).length) → MvPolynomial (Fin (((SchurAlgebras.matrices n r).length) + ((SchurAlgebras.matrices n r).length))) F :=
  basisAddition (SchurAlgebras.basis n r F)

/-- 0-Schur algebra addition (M003522), `(x, y) ↦ x + y` in the 0-Schur algebras (O000264):
output coordinate `k` is `x_k + y_k` in the basis `ZeroSchurAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def zeroSchurAddition (n r : ℕ) (F : Type*) [Field F] :
    Fin ((SchurAlgebras.matrices n r).length) → MvPolynomial (Fin (((SchurAlgebras.matrices n r).length) + ((SchurAlgebras.matrices n r).length))) F :=
  basisAddition (ZeroSchurAlgebras.basis n r F)

/-- Hamming Bose-Mesner algebra addition (M003541), `(x, y) ↦ x + y` in the Bose-Mesner algebras of the Hamming schemes (O000283):
output coordinate `k` is `x_k + y_k` in the basis `HammingSchemeBoseMesnerAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def hammingBoseMesnerAddition (n q : ℕ) (hq : 2 ≤ q) (F : Type*) [Field F] :
    Fin (n + 1) → MvPolynomial (Fin ((n + 1) + (n + 1))) F :=
  basisAddition (HammingSchemeBoseMesnerAlgebras.basis n q hq F)

/-- Hamming Terwilliger algebra addition (M003542), `(x, y) ↦ x + y` in the Terwilliger algebras of the Hamming schemes (O000284):
output coordinate `k` is `x_k + y_k` in the basis `HammingTerwilligerAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def hammingTerwilligerAddition (n q : ℕ) (hq : 2 ≤ q) (F : Type*) [Field F] :
    Fin ((HammingTerwilligerAlgebras.quads n q).length) → MvPolynomial (Fin (((HammingTerwilligerAlgebras.quads n q).length) + ((HammingTerwilligerAlgebras.quads n q).length))) F :=
  basisAddition (HammingTerwilligerAlgebras.basis n q hq F)

/-- Incidence algebra addition (M003543), `(x, y) ↦ x + y` in the incidence algebras of finite preorders (O000285):
output coordinate `k` is `x_k + y_k` in the basis `IncidenceAlgebrasPreorders.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def preorderIncidenceAddition (N : ℕ) (P : Fin N → Fin N → Prop) [DecidableRel P] (hrefl : ∀ i, P i i) (htrans : ∀ i j k, P i j → P j k → P i k) (F : Type*) [Field F] :
    Fin ((IncidenceAlgebrasPreorders.pairs N P).length) → MvPolynomial (Fin (((IncidenceAlgebrasPreorders.pairs N P).length) + ((IncidenceAlgebrasPreorders.pairs N P).length))) F :=
  basisAddition (IncidenceAlgebrasPreorders.basis N P hrefl htrans F)

/-- Boolean union semilattice algebra addition (M003544), `(x, y) ↦ x + y` in the boolean union semilattice algebras (O000286):
output coordinate `k` is `x_k + y_k` in the basis `BooleanUnionSemilatticeAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def booleanSemilatticeAddition (n : ℕ) (F : Type*) [Field F] :
    Fin (2 ^ n) → MvPolynomial (Fin ((2 ^ n) + (2 ^ n))) F :=
  basisAddition (BooleanUnionSemilatticeAlgebras.basis n F)

/-- Catalan monoid algebra addition (M003545), `(x, y) ↦ x + y` in the Catalan monoid algebras (O000287):
output coordinate `k` is `x_k + y_k` in the basis `CatalanMonoidAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def catalanMonoidAddition (n : ℕ) (F : Type*) [Field F] :
    Fin ((CatalanMonoidAlgebras.monoid n).elems.length) → MvPolynomial (Fin (((CatalanMonoidAlgebras.monoid n).elems.length) + ((CatalanMonoidAlgebras.monoid n).elems.length))) F :=
  basisAddition (CatalanMonoidAlgebras.basis n F)

/-- Rook monoid algebra addition (M003546), `(x, y) ↦ x + y` in the rook monoid algebras (O000288):
output coordinate `k` is `x_k + y_k` in the basis `RookMonoidAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def rookMonoidAddition (n : ℕ) (F : Type*) [Field F] :
    Fin ((RookMonoidAlgebras.monoid n).elems.length) → MvPolynomial (Fin (((RookMonoidAlgebras.monoid n).elems.length) + ((RookMonoidAlgebras.monoid n).elems.length))) F :=
  basisAddition (RookMonoidAlgebras.basis n F)

/-- Planar rook monoid algebra addition (M003547), `(x, y) ↦ x + y` in the planar rook monoid algebras (O000289):
output coordinate `k` is `x_k + y_k` in the basis `PlanarRookMonoidAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def planarRookMonoidAddition (n : ℕ) (F : Type*) [Field F] :
    Fin ((PlanarRookMonoidAlgebras.monoid n).elems.length) → MvPolynomial (Fin (((PlanarRookMonoidAlgebras.monoid n).elems.length) + ((PlanarRookMonoidAlgebras.monoid n).elems.length))) F :=
  basisAddition (PlanarRookMonoidAlgebras.basis n F)

/-- Partial rotation monoid algebra addition (M003548), `(x, y) ↦ x + y` in the partial rotation monoid algebras (O000290):
output coordinate `k` is `x_k + y_k` in the basis `PartialRotationMonoidAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def partialRotationMonoidAddition (n : ℕ) [NeZero n] (F : Type*) [Field F] :
    Fin ((PartialRotationMonoidAlgebras.monoid n).elems.length) → MvPolynomial (Fin (((PartialRotationMonoidAlgebras.monoid n).elems.length) + ((PartialRotationMonoidAlgebras.monoid n).elems.length))) F :=
  basisAddition (PartialRotationMonoidAlgebras.basis n F)

/-- Partial cyclic shift monoid algebra addition (M003549), `(x, y) ↦ x + y` in the partial cyclic shift monoid algebras (O000291):
output coordinate `k` is `x_k + y_k` in the basis `PartialCyclicShiftMonoidAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def partialCyclicShiftMonoidAddition (n : ℕ) (F : Type*) [Field F] :
    Fin ((PartialCyclicShiftMonoidAlgebras.elems n).length) → MvPolynomial (Fin (((PartialCyclicShiftMonoidAlgebras.elems n).length) + ((PartialCyclicShiftMonoidAlgebras.elems n).length))) F :=
  basisAddition (PartialCyclicShiftMonoidAlgebras.basis n F)

/-- Wreath rook monoid algebra addition (M003550), `(x, y) ↦ x + y` in the wreath rook monoid algebras (O000292):
output coordinate `k` is `x_k + y_k` in the basis `WreathRookMonoidAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def wreathRookMonoidAddition {G : Type*} [Group G] [DecidableEq G] (n : ℕ) {m : ℕ} (eG : Fin m ≃ G) (F : Type*) [Field F] :
    Fin ((WreathRookMonoidAlgebras.monoid n eG).elems.length) → MvPolynomial (Fin (((WreathRookMonoidAlgebras.monoid n eG).elems.length) + ((WreathRookMonoidAlgebras.monoid n eG).elems.length))) F :=
  basisAddition (WreathRookMonoidAlgebras.basis n eG F)

/-- Line-arrangement face semigroup algebra addition (M003551), `(x, y) ↦ x + y` in the face semigroup algebras of central line arrangements (O000293):
output coordinate `k` is `x_k + y_k` in the basis `FaceSemigroupAlgebrasLineArrangements.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def lineArrangementFaceAddition (c : ℕ) (hc : 2 ≤ c) (F : Type*) [Field F] :
    Fin ((FaceSemigroupAlgebrasLineArrangements.faces c).length) → MvPolynomial (Fin (((FaceSemigroupAlgebrasLineArrangements.faces c).length) + ((FaceSemigroupAlgebrasLineArrangements.faces c).length))) F :=
  basisAddition (FaceSemigroupAlgebrasLineArrangements.basis c hc F)

/-- Free left regular band algebra addition (M003552), `(x, y) ↦ x + y` in the free left regular band algebras (O000294):
output coordinate `k` is `x_k + y_k` in the basis `FreeLeftRegularBandAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def freeLeftRegularBandAddition (n : ℕ) (F : Type*) [Field F] :
    Fin ((FreeLeftRegularBandAlgebras.monoid n).elems.length) → MvPolynomial (Fin (((FreeLeftRegularBandAlgebras.monoid n).elems.length) + ((FreeLeftRegularBandAlgebras.monoid n).elems.length))) F :=
  basisAddition (FreeLeftRegularBandAlgebras.basis n F)

/-- Partial transformation monoid algebra addition (M003553), `(x, y) ↦ x + y` in the partial transformation monoid algebras (O000295):
output coordinate `k` is `x_k + y_k` in the basis `PartialTransformationMonoidAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def partialTransformationMonoidAddition (n : ℕ) (ordered : Bool) (F : Type*) [Field F] :
    Fin ((PartialTransformationMonoidAlgebras.monoid n ordered).elems.length) → MvPolynomial (Fin (((PartialTransformationMonoidAlgebras.monoid n ordered).elems.length) + ((PartialTransformationMonoidAlgebras.monoid n ordered).elems.length))) F :=
  basisAddition (PartialTransformationMonoidAlgebras.basis n ordered F)

/-- Full transformation monoid algebra addition (M003554), `(x, y) ↦ x + y` in the full transformation monoid algebras (O000296):
output coordinate `k` is `x_k + y_k` in the basis `FullTransformationMonoidAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def fullTransformationMonoidAddition (n : ℕ) (F : Type*) [Field F] :
    Fin (n ^ n) → MvPolynomial (Fin ((n ^ n) + (n ^ n))) F :=
  basisAddition (FullTransformationMonoidAlgebras.basis n F)

/-- Kiselman monoid algebra addition (M003555), `(x, y) ↦ x + y` in the Kiselman monoid algebras (O000297):
output coordinate `k` is `x_k + y_k` in the basis `KiselmanMonoidAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def kiselmanMonoidAddition (n : ℕ) (F : Type*) [Field F] :
    Fin ((KiselmanMonoidAlgebras.elems n).length) → MvPolynomial (Fin (((KiselmanMonoidAlgebras.elems n).length) + ((KiselmanMonoidAlgebras.elems n).length))) F :=
  basisAddition (KiselmanMonoidAlgebras.basis n F)

/-- Solomon-Tits algebra addition (M003556), `(x, y) ↦ x + y` in the Solomon-Tits algebras of type A (O000298):
output coordinate `k` is `x_k + y_k` in the basis `SolomonTitsAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def solomonTitsAddition (n : ℕ) (F : Type*) [Field F] :
    Fin ((SolomonTitsAlgebras.elems n).length) → MvPolynomial (Fin (((SolomonTitsAlgebras.elems n).length) + ((SolomonTitsAlgebras.elems n).length))) F :=
  basisAddition (SolomonTitsAlgebras.basis n F)

end Catalogue
