import Catalogue.Maps.SemigroupAlgebraProducts
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import Catalogue.RookMonoidAlgebras
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Catalogue.StructureConstants
import OpenTanuki.Catalogue.KoszulCertificate
import OpenTanuki.Catalogue.Hessian
import OpenTanuki.Catalogue.IntTables
import OpenTanuki.Structures.MagmaAlgebra

namespace InverseSemigroupAlgebras.R022948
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

/-- The numbering of the rook monoid by the positions in its list of elements. -/
def eC : ((Catalogue.RookMonoidAlgebras.monoid 2).Carrier) ≃ Fin 7 :=
  (RookMonoidAlgebras.monoid 2).equivFin.trans (finCongr (by decide))

/-- The integer operation table. -/
abbrev cT : Fin 7 → Fin 7 → Fin 7 → ℤ := Structures.tableTensor ℤ eC

theorem hcast [Finite ((Catalogue.RookMonoidAlgebras.monoid 2).Carrier)] (h : IsInverseSemigroup ((Catalogue.RookMonoidAlgebras.monoid 2).Carrier)) (F : Type*) [CommRing F] (i j k : Fin 7) :
    structureTensor (Structures.MagmaAlgebra.basis F (InverseSemigroups ((Catalogue.RookMonoidAlgebras.monoid 2).Carrier) h) eC) i j k = (cT i j k : F) := by
  rw [Structures.structureTensor_magmaAlgebra_basis]
  simp only [Structures.tableTensor, cT]
  split_ifs <;> simp

def terms : List (SparseDecomposition.Term 7 7 7 ℤ) := [
  ⟨[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1)], [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1)], [(0, 2)]⟩,
  ⟨[(2, 1), (3, 1), (4, 2)], [(2, 1), (3, 1), (4, 2)], [(0, -4), (2, 2), (3, 2)]⟩,
  ⟨[(2, 1), (4, 1), (5, 1), (6, 1)], [(3, 1), (4, 1)], [(2, -2), (5, 2)]⟩,
  ⟨[(3, 1), (4, 1)], [(1, 1), (2, -1), (4, -1), (6, 1)], [(0, -4), (1, 2), (2, 2)]⟩,
  ⟨[(2, 1), (4, 1)], [(3, -1), (4, -1), (5, 1), (6, 1)], [(0, -4), (3, 2), (5, 2)]⟩,
  ⟨[(1, 1), (3, 1), (4, 1), (6, 1)], [(2, 1), (4, 1)], [(1, 2), (3, -2)]⟩,
  ⟨[(3, -1), (4, -1), (5, 1), (6, 1)], [(1, 1), (3, 1), (4, 1), (6, 1)], [(0, -2), (2, 2)]⟩,
  ⟨[(1, 1), (2, -1), (4, -1), (6, 1)], [(2, 1), (4, 1), (5, 1), (6, 1)], [(0, -2), (3, 2)]⟩,
  ⟨[(4, 1), (6, 1)], [(4, 1), (6, 1)], [(0, 2), (1, -1), (2, -1), (3, -1), (4, 1), (5, -1), (6, 1)]⟩,
  ⟨[(4, 1), (6, -1)], [(4, 1), (6, -1)], [(1, 1), (2, -1), (3, -1), (4, 1), (5, 1), (6, -1)]⟩
]

theorem upper (R : Type) [Field R] (hchar2 : (2 : R) ≠ 0) :
    tensorRank (Tensor.structureConstants (R := R) cT) ≤ 10 :=
  (Tensor.tensorRank_structureConstants_le_of_check cT (2) terms (by decide +kernel) R (by simpa using hchar2.isUnit)).trans
    (by decide)

theorem main [Finite ((Catalogue.RookMonoidAlgebras.monoid 2).Carrier)] (h : IsInverseSemigroup ((Catalogue.RookMonoidAlgebras.monoid 2).Carrier)) (R : Type) [Field R] (hchar2 : (2 : R) ≠ 0) :
    OpenTanuki.bilinearBorderRank (Catalogue.inverseSemigroupAlgebraMultiplication ((Catalogue.RookMonoidAlgebras.monoid 2).Carrier) h R) ≤ 10 := by
  unfold Catalogue.inverseSemigroupAlgebraMultiplication
  rw [border_bridge_basis (Structures.MagmaAlgebra.basis R _ eC) cT (hcast h R)]
  exact (borderRank_le_tensorRank _).trans (upper R hchar2)


end InverseSemigroupAlgebras.R022948