import Catalogue.RadicalSquareZeroAlgebrasMatrixFactors
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Catalogue.StructureConstants
import OpenTanuki.Catalogue.KoszulCertificate
import OpenTanuki.Catalogue.Hessian
import OpenTanuki.Catalogue.IntTables
import OpenTanuki.Border.Degeneration
import OpenTanuki.Border.Approximation
import Mathlib.RingTheory.Localization.FractionRing

namespace RadicalSquareZeroAlgebrasMatrixFactors.R022909
open OpenTanuki Catalogue HopfQuiverLocal Polynomial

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

/-- The structure constants as an explicit integer table. -/
def cTl : Fin 8 → Fin 8 → Fin 8 → ℤ := ![![![1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0]], ![![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1]], ![![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]]]

/-- The products of the bimodule part, `m m'`, as an integer table. -/
def eTl : Fin 8 → Fin 8 → Fin 8 → ℤ := ![![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0]], ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1]]]

theorem htab : cT = cTl := by
  have h : ∀ a b c, cT a b c = cTl a b c := by decide
  funext a b c
  exact h a b c

/-- Integer families `a₀ + Polynomial.X a₁`, `b₀ + Polynomial.X b₁`, `c₀ + Polynomial.X c₁` of `r` terms whose sum is `Polynomial.X T + X² E` give a
polynomial approximation of order one of `T` with `r` terms. -/
theorem approx_of_int {F : Type*} [Field F] {m n k r : ℕ}
    (a₀ a₁ : Fin r → Fin m → ℤ) (b₀ b₁ : Fin r → Fin n → ℤ) (c₀ c₁ : Fin r → Fin k → ℤ)
    (T E : Fin m → Fin n → Fin k → ℤ)
    (h0 : ∀ i j o, ∑ t, a₀ t i * b₀ t j * c₀ t o = 0)
    (h1 : ∀ i j o, ∑ t, (a₁ t i * b₀ t j * c₀ t o + a₀ t i * b₁ t j * c₀ t o +
      a₀ t i * b₀ t j * c₁ t o) = T i j o)
    (h2 : ∀ i j o, ∑ t, (a₁ t i * b₁ t j * c₀ t o + a₁ t i * b₀ t j * c₁ t o +
      a₀ t i * b₁ t j * c₁ t o) = E i j o)
    (h3 : ∀ i j o, ∑ t, a₁ t i * b₁ t j * c₁ t o = 0) :
    HasPolynomialApproximation (fun i j o => ((T i j o : ℤ) : F)) r 1 := by
  refine ⟨fun i j o => Polynomial.C ((T i j o : ℤ) : F) + Polynomial.X * Polynomial.C ((E i j o : ℤ) : F), ?_, ⟨⟨
    fun t i => Polynomial.C ((a₀ t i : ℤ) : F) + Polynomial.X * Polynomial.C ((a₁ t i : ℤ) : F),
    fun t j => Polynomial.C ((b₀ t j : ℤ) : F) + Polynomial.X * Polynomial.C ((b₁ t j : ℤ) : F),
    fun t o => Polynomial.C ((c₀ t o : ℤ) : F) + Polynomial.X * Polynomial.C ((c₁ t o : ℤ) : F), fun i j o => ?_⟩⟩⟩
  · funext i j o
    simp [Tensor.polynomialCoeff]
  · have hs : Polynomial.X ^ 1 * (Polynomial.C ((T i j o : ℤ) : F) + Polynomial.X * Polynomial.C ((E i j o : ℤ) : F)) =
        Polynomial.C (((∑ t, a₀ t i * b₀ t j * c₀ t o : ℤ)) : F) +
        Polynomial.X * Polynomial.C (((∑ t, (a₁ t i * b₀ t j * c₀ t o + a₀ t i * b₁ t j * c₀ t o +
          a₀ t i * b₀ t j * c₁ t o) : ℤ)) : F) +
        Polynomial.X ^ 2 * Polynomial.C (((∑ t, (a₁ t i * b₁ t j * c₀ t o + a₁ t i * b₀ t j * c₁ t o +
          a₀ t i * b₁ t j * c₁ t o) : ℤ)) : F) +
        Polynomial.X ^ 3 * Polynomial.C (((∑ t, a₁ t i * b₁ t j * c₁ t o : ℤ)) : F) := by
      rw [h0 i j o, h1 i j o, h2 i j o, h3 i j o]
      simp only [Int.cast_zero, map_zero]
      ring
    rw [hs]
    simp only [Int.cast_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Int.cast_mul, Int.cast_add, map_mul, map_add]
    ring

/-- The constant parts of the first factors. -/
def a₀L : List (List ℤ) := [
    [1, 0, 0, 1, 0, 0, 0, 0],
    [0, 0, 1, 1, 0, 0, 0, 0],
    [1, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 1, 0, 0, 0, 0],
    [1, 1, 0, 0, 0, 0, 0, 0],
    [-1, 0, 1, 0, 0, 0, 0, 0],
    [0, 1, 0, -1, 0, 0, 0, 0],
    [1, 0, 0, 1, 0, 0, 0, 0],
    [0, 0, 1, 1, 0, 0, 0, 0],
    [1, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 1, 0, 0, 0, 0],
    [1, 1, 0, 0, 0, 0, 0, 0],
    [-1, 0, 1, 0, 0, 0, 0, 0],
    [0, 1, 0, -1, 0, 0, 0, 0]]

/-- The constant parts of the first factors. -/
def a₀ (t : Fin 14) (i : Fin 8) : ℤ := (a₀L.getD t.val []).getD i.val 0

/-- The linear parts of the first factors. -/
def a₁L : List (List ℤ) := [
    [0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, 0, 0, 1],
    [0, 0, 0, 0, 0, 0, 1, 1],
    [0, 0, 0, 0, 1, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 1],
    [0, 0, 0, 0, 1, 1, 0, 0],
    [0, 0, 0, 0, -1, 0, 1, 0],
    [0, 0, 0, 0, 0, 1, 0, -1]]

/-- The linear parts of the first factors. -/
def a₁ (t : Fin 14) (i : Fin 8) : ℤ := (a₁L.getD t.val []).getD i.val 0

/-- The constant parts of the second factors. -/
def b₀L : List (List ℤ) := [
    [1, 0, 0, 1, 0, 0, 0, 0],
    [1, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, 0, -1, 0, 0, 0, 0],
    [-1, 0, 1, 0, 0, 0, 0, 0],
    [0, 0, 0, 1, 0, 0, 0, 0],
    [1, 1, 0, 0, 0, 0, 0, 0],
    [0, 0, 1, 1, 0, 0, 0, 0],
    [1, 0, 0, 1, 0, 0, 0, 0],
    [1, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, 0, -1, 0, 0, 0, 0],
    [-1, 0, 1, 0, 0, 0, 0, 0],
    [0, 0, 0, 1, 0, 0, 0, 0],
    [1, 1, 0, 0, 0, 0, 0, 0],
    [0, 0, 1, 1, 0, 0, 0, 0]]

/-- The constant parts of the second factors. -/
def b₀ (t : Fin 14) (i : Fin 8) : ℤ := (b₀L.getD t.val []).getD i.val 0

/-- The linear parts of the second factors. -/
def b₁L : List (List ℤ) := [
    [0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, 0, 0, 1],
    [0, 0, 0, 0, 1, 0, 0, 0],
    [0, 0, 0, 0, 0, 1, 0, -1],
    [0, 0, 0, 0, -1, 0, 1, 0],
    [0, 0, 0, 0, 0, 0, 0, 1],
    [0, 0, 0, 0, 1, 1, 0, 0],
    [0, 0, 0, 0, 0, 0, 1, 1]]

/-- The linear parts of the second factors. -/
def b₁ (t : Fin 14) (i : Fin 8) : ℤ := (b₁L.getD t.val []).getD i.val 0

/-- The constant parts of the output vectors. -/
def c₀L : List (List ℤ) := [
    [0, 0, 0, 0, -1, 0, 0, -1],
    [0, 0, 0, 0, 0, 0, -1, 1],
    [0, 0, 0, 0, 0, -1, 0, -1],
    [0, 0, 0, 0, -1, 0, -1, 0],
    [0, 0, 0, 0, 1, -1, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, -1],
    [0, 0, 0, 0, -1, 0, 0, 0],
    [0, 0, 0, 0, 1, 0, 0, 1],
    [0, 0, 0, 0, 0, 0, 1, -1],
    [0, 0, 0, 0, 0, 1, 0, 1],
    [0, 0, 0, 0, 1, 0, 1, 0],
    [0, 0, 0, 0, -1, 1, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 1],
    [0, 0, 0, 0, 1, 0, 0, 0]]

/-- The constant parts of the output vectors. -/
def c₀ (t : Fin 14) (i : Fin 8) : ℤ := (c₀L.getD t.val []).getD i.val 0

/-- The linear parts of the output vectors. -/
def c₁L : List (List ℤ) := [
    [1, 0, 0, 1, 0, 0, 0, 0],
    [0, 0, 1, -1, 0, 0, 0, 0],
    [0, 1, 0, 1, 0, 0, 0, 0],
    [1, 0, 1, 0, 0, 0, 0, 0],
    [-1, 1, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 1, 0, 0, 0, 0],
    [1, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0]]

/-- The linear parts of the output vectors. -/
def c₁ (t : Fin 14) (i : Fin 8) : ℤ := (c₁L.getD t.val []).getD i.val 0

theorem h0 : ∀ i j o : Fin 8, ∑ t, a₀ t i * b₀ t j * c₀ t o = 0 := by
  decide +kernel

theorem h1 : ∀ i j o : Fin 8, ∑ t, (a₁ t i * b₀ t j * c₀ t o + a₀ t i * b₁ t j * c₀ t o +
    a₀ t i * b₀ t j * c₁ t o) = cTl i j o := by
  decide +kernel

theorem h2 : ∀ i j o : Fin 8, ∑ t, (a₁ t i * b₁ t j * c₀ t o + a₁ t i * b₀ t j * c₁ t o +
    a₀ t i * b₁ t j * c₁ t o) = eTl i j o := by
  decide +kernel

theorem h3 : ∀ i j o : Fin 8, ∑ t, a₁ t i * b₁ t j * c₁ t o = 0 := by
  decide +kernel

theorem main (F : Type) [Field F] :
    OpenTanuki.bilinearBorderRank (Catalogue.radicalSquareZeroMatrixFactorMultiplication 1 (![2]) (![![1]]) F) ≤ 14 := by
  unfold Catalogue.radicalSquareZeroMatrixFactorMultiplication
  rw [border_bridge _ _ (hcast F) hdim]
  have h := (approx_of_int (F := F) a₀ a₁ b₀ b₁ c₀ c₁ cTl eTl h0 h1 h2 h3).hasPolynomialDegeneration.borderRank_le
  rw [← htab] at h
  exact h

end RadicalSquareZeroAlgebrasMatrixFactors.R022909