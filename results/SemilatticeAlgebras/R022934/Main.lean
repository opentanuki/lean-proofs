import Catalogue.Maps.SemigroupAlgebraProducts
import Catalogue.RankHelpers.FiniteInstances
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Catalogue.StructureConstants
import OpenTanuki.Catalogue.KoszulCertificate
import OpenTanuki.Catalogue.Hessian
import OpenTanuki.Catalogue.IntTables
import OpenTanuki.Structures.MagmaAlgebra

namespace SemilatticeAlgebras.R022934
open OpenTanuki Catalogue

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

/-- The listing of the chain by `Fin 3`. -/
def eQ : Semilattices (Fin 3) ≃ Fin 3 := SemilatticeAlgebras.equiv (Equiv.refl (Fin 3))

/-- The integer operation table. -/
abbrev cT : Fin 3 → Fin 3 → Fin 3 → ℤ := Structures.tableTensor ℤ eQ

theorem hcast (F : Type*) [CommRing F] (i j k : Fin 3) :
    structureTensor (Structures.MagmaAlgebra.basis F (Semilattices (Fin 3)) eQ) i j k = (cT i j k : F) := by
  rw [Structures.structureTensor_magmaAlgebra_basis]
  simp only [Structures.tableTensor, cT]
  split_ifs <;> simp

def terms : List (SparseDecomposition.Term 3 3 3 ℤ) := [
  ⟨[(0, 1), (1, 1), (2, 1)], [(0, 1), (1, 1), (2, 1)], [(0, 1)]⟩,
  ⟨[(1, 1), (2, 1)], [(1, 1), (2, 1)], [(0, -1), (1, 1)]⟩,
  ⟨[(2, 1)], [(2, 1)], [(1, -1), (2, 1)]⟩
]

theorem upper (R : Type) [CommRing R] [StrongRankCondition R] :
    tensorRank (Tensor.structureConstants (R := R) cT) ≤ 3 :=
  (Tensor.tensorRank_structureConstants_le_of_check cT (1) terms (by decide +kernel) R (by simp)).trans
    (by decide)
theorem lower (F : Type) [Field F] :
    3 ≤ borderRank (Tensor.structureConstants (R := F) cT) := by
  have h := Tensor.le_borderRank_structureConstants (F := F) cT NaturalFlattening.flatFirst (![0, 2, 1] : Fin 3 → Fin 3)
    (![(0, 0), (1, 0), (2, 1)] : Fin 3 → Fin 3 × Fin 3) !![0, -1, 0; -1, 1, 0; 0, 1, -1] (-1) (by decide +kernel) (by norm_num)
  omega
theorem lower_ring (R : Type) [CommRing R] [StrongRankCondition R] :
    3 ≤ tensorRank (Tensor.structureConstants (R := R) cT) := by
  obtain ⟨I, hI⟩ := Ideal.exists_maximal R
  let _ := Ideal.Quotient.field I
  refine (((lower (R ⧸ I)).trans (borderRank_le_tensorRank _))).trans
    (le_of_eq_of_le ?_ (tensorRank_map_le (Ideal.Quotient.mk I) (Tensor.structureConstants (R := R) cT)))
  congr 1

theorem main (R : Type) [CommRing R] [StrongRankCondition R] :
    OpenTanuki.bilinearRank (Catalogue.semilatticeAlgebraMultiplication (Fin 3) R) = 3 := by
  unfold Catalogue.semilatticeAlgebraMultiplication
  rw [rank_bridge_basis_ring (Structures.MagmaAlgebra.basis R _ eQ) cT (hcast R)]
  exact le_antisymm (upper R) (lower_ring R)


end SemilatticeAlgebras.R022934