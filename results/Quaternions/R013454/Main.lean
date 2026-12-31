import Catalogue.Quaternions
import Catalogue.CayleyDicksonAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Catalogue.SignedPattern
import OpenTanuki.Bilinear.Coordinates

/-! Every coordinate of the product of two quaternions is a signed sum of four products of one
coordinate of each factor, one of them with sign `1`, so a straight-line program computes the
product with sixteen products and twelve additions or subtractions. -/

namespace Quaternions.R013454
open OpenTanuki Catalogue

/-- The Cayley-Dickson tensor over a commutative ring is the cast of the integer one. -/
theorem cd_cast (R : Type) [CommRing R] (n : ℕ) :
    Tensor.cayleyDickson R n = fun i j o => ((Tensor.cayleyDickson ℤ n i j o : ℤ) : R) := by
  funext i j o
  simp only [Tensor.cayleyDickson]
  split_ifs <;> simp

/-- A sign tensor over a commutative ring is the cast of the integer one. -/
theorem ofSigns_cast {a b c : ℕ} (R : Type) [CommRing R] (P : Fin a → Fin b → Fin c → Option Bool) :
    (Tensor.ofSigns P : Tensor a b c R) = fun i j o => ((Tensor.ofSigns P i j o : ℤ) : R) := by
  funext i j o
  simp only [Tensor.ofSigns]
  split <;> simp

/-- The sign pattern of the Cayley-Dickson tensor after two doublings. -/
def cdSigns (i j o : Fin 4) : Option Bool :=
  if i.val ^^^ j.val = o.val then (if cdSign 2 i.val j.val = 1 then some false else some true)
  else none

/-- The integer Cayley-Dickson tensor after two doublings is its sign tensor. -/
theorem cd_eq_ofSigns_int : ∀ i j o, Tensor.cayleyDickson ℤ 2 i j o = Tensor.ofSigns cdSigns i j o := by
  decide +kernel

/-- The Cayley-Dickson tensor after two doublings is its sign tensor over every commutative ring. -/
theorem cd_eq_ofSigns (R : Type) [CommRing R] :
    Tensor.cayleyDickson R 2 = Tensor.ofSigns cdSigns := by
  rw [cd_cast, ofSigns_cast]
  funext i j o
  rw [cd_eq_ofSigns_int]

theorem main (R : Type) [CommRing R] :
    OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomialsIn (Catalogue.Quaternions.basis R) (Catalogue.Quaternions.basis R) (Catalogue.Quaternions.basis R) (Catalogue.quaternionMultiplication R)) ≤ 28 := by
  change StraightLine.totalComplexity
    (structureTensor (Quaternions.basis R)).bilinearPolynomial ≤ 28
  rw [CayleyDicksonAlgebras.structureTensor_quaternions, cd_eq_ofSigns]
  exact totalComplexity_ofSigns_le _ (by decide) _ (by decide)

end Quaternions.R013454