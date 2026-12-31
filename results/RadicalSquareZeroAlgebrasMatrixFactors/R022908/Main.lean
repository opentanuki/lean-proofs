import Catalogue.RadicalSquareZeroAlgebrasMatrixFactors
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import Mathlib.Data.Complex.Basic
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Catalogue.StructureConstants
import OpenTanuki.Catalogue.KoszulCertificate
import OpenTanuki.Catalogue.Hessian
import OpenTanuki.Catalogue.IntTables

namespace RadicalSquareZeroAlgebrasMatrixFactors.R022908
open OpenTanuki Catalogue HopfQuiverLocal

section Bridges

variable {F : Type*} [Field F] {m d : ℕ}

/-- The integer structure constants `Tz` read through the identification `Fin d = Fin m`. -/
def castTable (Tz : Tensor m m m ℤ) (h : d = m) : Fin d → Fin d → Fin d → ℤ :=
  fun i j k => Tz (Fin.cast h i) (Fin.cast h j) (Fin.cast h k)

theorem rank_bridge (T : Tensor m m m F) (Tz : Tensor m m m ℤ)
    (hT : ∀ a b c, T a b c = (Tz a b c : F)) (h : d = m) :
    bilinearRank (LinearMap.mul F (StructAlg F T)) =
      tensorRank (Tensor.structureConstants (R := F) (castTable Tz h)) := by
  subst h
  have e : T = Tensor.structureConstants (R := F) (castTable Tz rfl) := by
    funext a b c
    simp [Tensor.structureConstants, castTable, hT]
  rw [e]
  exact Phase1.algebraRank_structAlg _

theorem border_bridge (T : Tensor m m m F) (Tz : Tensor m m m ℤ)
    (hT : ∀ a b c, T a b c = (Tz a b c : F)) (h : d = m) :
    bilinearBorderRank (LinearMap.mul F (StructAlg F T)) =
      borderRank (Tensor.structureConstants (R := F) (castTable Tz h)) := by
  subst h
  have e : T = Tensor.structureConstants (R := F) (castTable Tz rfl) := by
    funext a b c
    simp [Tensor.structureConstants, castTable, hT]
  rw [e]
  exact Phase1.bilinearBorderRank_structAlg _

theorem quad_bridge (T : Tensor m m m F) (Tz : Tensor m m m ℤ)
    (hT : ∀ a b c, T a b c = (Tz a b c : F)) (h : d = m) :
    StraightLine.quadraticComplexity (bilinearPolynomials (LinearMap.mul F (StructAlg F T))) =
      StraightLine.quadraticComplexity
        (Tensor.structureConstants (R := F) (castTable Tz h)).bilinearPolynomial := by
  subst h
  have e : T = Tensor.structureConstants (R := F) (castTable Tz rfl) := by
    funext a b c
    simp [Tensor.structureConstants, castTable, hT]
  rw [e]
  exact Phase1.quadraticComplexity_bilinearPolynomials_structAlg _

theorem mult_bridge (T : Tensor m m m F) (Tz : Tensor m m m ℤ)
    (hT : ∀ a b c, T a b c = (Tz a b c : F)) (h : d = m) :
    StraightLine.multiplicativeComplexity (bilinearPolynomials (LinearMap.mul F (StructAlg F T))) =
      StraightLine.multiplicativeComplexity
        (Tensor.structureConstants (R := F) (castTable Tz h)).bilinearPolynomial := by
  subst h
  have e : T = Tensor.structureConstants (R := F) (castTable Tz rfl) := by
    funext a b c
    simp [Tensor.structureConstants, castTable, hT]
  rw [e]
  exact Phase1.multiplicativeComplexity_bilinearPolynomials_structAlg _

end Bridges
section BasisBridges

variable {F : Type*} [Field F] {A : Type*} [NonUnitalNonAssocRing A] [Module F A]
  [SMulCommClass F A A] [IsScalarTower F A A] [Module.Finite F A] {d : ℕ}

theorem rank_bridge_basis (b : Module.Basis (Fin d) F A) (c : Fin d → Fin d → Fin d → ℤ)
    (h : ∀ i j k, structureTensor b i j k = (c i j k : F)) :
    bilinearRank (LinearMap.mul F A) = tensorRank (Tensor.structureConstants (R := F) c) := by
  have e : structureTensor b = Tensor.structureConstants (R := F) c := by
    funext i j k
    exact h i j k
  rw [← e]
  exact algebraRank_eq b

theorem border_bridge_basis (b : Module.Basis (Fin d) F A) (c : Fin d → Fin d → Fin d → ℤ)
    (h : ∀ i j k, structureTensor b i j k = (c i j k : F)) :
    bilinearBorderRank (LinearMap.mul F A) = borderRank (Tensor.structureConstants (R := F) c) := by
  have e : structureTensor b = Tensor.structureConstants (R := F) c := by
    funext i j k
    exact h i j k
  rw [← e]
  exact bilinearBorderRank_mul_eq b

theorem quad_bridge_basis (b : Module.Basis (Fin d) F A) (c : Fin d → Fin d → Fin d → ℤ)
    (h : ∀ i j k, structureTensor b i j k = (c i j k : F)) :
    StraightLine.quadraticComplexity (bilinearPolynomials (LinearMap.mul F A)) =
      StraightLine.quadraticComplexity (Tensor.structureConstants (R := F) c).bilinearPolynomial := by
  have e : structureTensor b = Tensor.structureConstants (R := F) c := by
    funext i j k
    exact h i j k
  rw [← e]
  exact quadraticComplexity_bilinearPolynomials_mul b

theorem mult_bridge_basis (b : Module.Basis (Fin d) F A) (c : Fin d → Fin d → Fin d → ℤ)
    (h : ∀ i j k, structureTensor b i j k = (c i j k : F)) :
    StraightLine.multiplicativeComplexity (bilinearPolynomials (LinearMap.mul F A)) =
      StraightLine.multiplicativeComplexity (Tensor.structureConstants (R := F) c).bilinearPolynomial := by
  have e : structureTensor b = Tensor.structureConstants (R := F) c := by
    funext i j k
    exact h i j k
  rw [← e]
  exact multiplicativeComplexity_bilinearPolynomials_mul b

end BasisBridges

section RingBridges

variable {R : Type*} [CommRing R] [StrongRankCondition R] {A : Type*} [NonUnitalNonAssocRing A]
  [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] [Module.Free R A] [Module.Finite R A]
  {d : ℕ}

theorem rank_bridge_basis_ring (b : Module.Basis (Fin d) R A) (c : Fin d → Fin d → Fin d → ℤ)
    (h : ∀ i j k, structureTensor b i j k = (c i j k : R)) :
    bilinearRank (LinearMap.mul R A) = tensorRank (Tensor.structureConstants (R := R) c) := by
  have e : structureTensor b = Tensor.structureConstants (R := R) c := by
    funext i j k
    exact h i j k
  rw [← e]
  exact algebraRank_eq b

end RingBridges

theorem hcast (F : Type*) [Field F] (i j k) :
    RadicalSquareZeroAlgebrasMatrixFactors.tensor 1 (![2]) (![![1]]) F i j k = ((numbered (RadicalSquareZeroAlgebrasMatrixFactors.indexEquiv 1 (![2]) (![![1]])) (relTensor (RadicalSquareZeroAlgebrasMatrixFactors.IsProduct (t := 1) (b := ![2]) (M := ![![1]])) fun _ _ => (1 : ℤ)) i j k : ℤ) : F) := by
  unfold RadicalSquareZeroAlgebrasMatrixFactors.tensor numbered relTensor
  split_ifs <;> simp

theorem hdim : (8 : ℕ) = ∑ i, (![2] : Fin 1 → ℕ) i ^ 2 + ∑ i, ∑ j, (![![1]] : Fin 1 → Fin 1 → ℕ) i j * (![2] : Fin 1 → ℕ) i * (![2] : Fin 1 → ℕ) j := by decide

/-- The integer structure constants. -/
abbrev cT : Fin 8 → Fin 8 → Fin 8 → ℤ := castTable (numbered (RadicalSquareZeroAlgebrasMatrixFactors.indexEquiv 1 (![2]) (![![1]])) (relTensor (RadicalSquareZeroAlgebrasMatrixFactors.IsProduct (t := 1) (b := ![2]) (M := ![![1]])) fun _ _ => (1 : ℤ))) hdim

theorem lower (F : Type) [Field F] [CharZero F] :
    12 ≤ borderRank (Tensor.structureConstants (R := F) cT) := by
  have h := le_borderRank_of_int_koszul F cT (![![0, 1, -1, 0, 0, 0, -1, 0], ![-1, -1, -1, -1, 1, -1, 0, 0], ![0, -1, 0, 0, 0, -1, 0, 0]] : Fin 3 → Fin 8 → ℤ) (![(1, 6), (0, 0), (2, 1), (0, 7), (0, 6), (1, 3), (2, 6), (2, 5), (1, 2), (0, 4), (0, 2), (2, 4), (0, 3), (2, 3), (0, 5), (2, 2), (1, 1), (2, 7), (1, 7), (2, 0), (1, 0), (0, 1), (1, 5)] : Fin 23 → Fin 3 × Fin 8)
    (![((0, 1), 4), ((0, 1), 0), ((0, 2), 3), ((0, 1), 5), ((0, 1), 6), ((0, 1), 1), ((0, 2), 4), ((0, 2), 7), ((0, 1), 2), ((1, 2), 4), ((0, 2), 0), ((0, 2), 6), ((0, 1), 3), ((0, 2), 1), ((0, 2), 5), ((1, 2), 0), ((1, 2), 3), ((1, 2), 5), ((0, 1), 7), ((0, 2), 2), ((1, 2), 2), ((1, 2), 1), ((1, 2), 7)] : Fin 23 → (Fin 3 × Fin 3) × Fin 8) (fun x y => (!![-1, 0, 0, 0, 1, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0; 0, 0, 1, -2, 0, 0, 0, -1, 0, 0, 0, 0, 1, -1, 2, 0, 0, 1, -2, 0, 0, -1, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, -1; 1, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, 0, 0, -1, 0; 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0; -1, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, -1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 2, 1, 0, 0, -1, 0, 2, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, -1, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1; 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 2; 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 1, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, -1, 0, 0, 0, 0, 0, 2; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 1; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1; -2, -1, 0, 0, -2, 0, 1, 0, 0, 2, 1, -1, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0; 2, 0, 0, 0, -1, 0, 2, 0, 1, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0; 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, -1; 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, -1] : Matrix (Fin 23) (Fin 23) ℤ) x y) (1) (by decide +kernel) (by norm_num)
  change 23 ≤ (3 - 1) * borderRank (Tensor.structureConstants (R := F) cT) at h
  omega

theorem main  :
    12 ≤ OpenTanuki.bilinearBorderRank (Catalogue.radicalSquareZeroMatrixFactorMultiplication 1 (![2]) (![![1]]) ℂ) := by
  unfold Catalogue.radicalSquareZeroMatrixFactorMultiplication
  rw [border_bridge _ _ (hcast ℂ) hdim]
  exact lower ℂ


end RadicalSquareZeroAlgebrasMatrixFactors.R022908