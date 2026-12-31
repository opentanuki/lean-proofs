import Catalogue.CheinLoopAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import Catalogue.SymmetricGroups
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Catalogue.StructureConstants
import OpenTanuki.Catalogue.KoszulCertificate
import OpenTanuki.Catalogue.Hessian
import OpenTanuki.Catalogue.IntTables
import OpenTanuki.Structures.MagmaAlgebra

namespace CheinLoopAlgebras.R022966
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

/-- The elements of `S_3` in a fixed order. -/
def ofIdx : Fin 6 → Equiv.Perm (Fin 3) :=
  ![1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 1 2,
    Equiv.swap 1 2 * Equiv.swap 0 1]

/-- The position of an element of `S_3` in that order. -/
def toIdx (g : Equiv.Perm (Fin 3)) : Fin 6 :=
  if g = ofIdx 0 then 0 else if g = ofIdx 1 then 1 else if g = ofIdx 2 then 2 else
    if g = ofIdx 3 then 3 else if g = ofIdx 4 then 4 else 5

/-- A numbering of `S_3`. -/
def eS3 : Equiv.Perm (Fin 3) ≃ Fin 6 where
  toFun := toIdx
  invFun := ofIdx
  left_inv := by
    show ∀ g, ofIdx (toIdx g) = g
    decide
  right_inv := by
    show ∀ i, toIdx (ofIdx i) = i
    decide

/-- The numbering of the Chein loop. -/
def eQ : CheinLoops (Equiv.Perm (Fin 3)) ≃ Fin 12 := CheinLoops.equiv eS3

/-- The integer operation table. -/
abbrev cT : Fin 12 → Fin 12 → Fin 12 → ℤ := Structures.tableTensor ℤ eQ

theorem hcast (F : Type*) [CommRing F] (i j k : Fin 12) :
    structureTensor (Structures.MagmaAlgebra.basis F (CheinLoops (Equiv.Perm (Fin 3))) eQ) i j k = (cT i j k : F) := by
  rw [Structures.structureTensor_magmaAlgebra_basis]
  simp only [Structures.tableTensor, cT]
  split_ifs <;> simp

def terms : List (SparseDecomposition.Term 12 12 12 ℤ) := [
  ⟨[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)], [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)], [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)]⟩,
  ⟨[(6, 1), (7, 1), (8, 1), (9, 1), (10, 1), (11, 1)], [(6, 1), (7, 1), (8, 1), (9, 1), (10, 1), (11, 1)], [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)]⟩,
  ⟨[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)], [(6, 1), (7, 1), (8, 1), (9, 1), (10, 1), (11, 1)], [(6, 1), (7, 1), (8, 1), (9, 1), (10, 1), (11, 1)]⟩,
  ⟨[(6, 1), (7, 1), (8, 1), (9, 1), (10, 1), (11, 1)], [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)], [(6, 1), (7, 1), (8, 1), (9, 1), (10, 1), (11, 1)]⟩,
  ⟨[(0, 1), (1, -1), (2, -1), (3, -1), (4, 1), (5, 1)], [(0, 1), (1, -1), (2, -1), (3, -1), (4, 1), (5, 1)], [(0, 1), (1, -1), (2, -1), (3, -1), (4, 1), (5, 1)]⟩,
  ⟨[(6, 1), (7, -1), (8, -1), (9, -1), (10, 1), (11, 1)], [(6, 1), (7, -1), (8, -1), (9, -1), (10, 1), (11, 1)], [(0, 1), (1, -1), (2, -1), (3, -1), (4, 1), (5, 1)]⟩,
  ⟨[(0, 1), (1, -1), (2, -1), (3, -1), (4, 1), (5, 1)], [(6, 1), (7, -1), (8, -1), (9, -1), (10, 1), (11, 1)], [(6, 1), (7, -1), (8, -1), (9, -1), (10, 1), (11, 1)]⟩,
  ⟨[(6, 1), (7, -1), (8, -1), (9, -1), (10, 1), (11, 1)], [(0, 1), (1, -1), (2, -1), (3, -1), (4, 1), (5, 1)], [(6, 1), (7, -1), (8, -1), (9, -1), (10, 1), (11, 1)]⟩,
  ⟨[(0, 2), (4, -1), (5, -1)], [(0, 2), (4, -1), (5, -1)], [(0, 4), (4, -2), (5, -2)]⟩,
  ⟨[(6, 2), (10, -1), (11, -1)], [(6, 2), (10, -1), (11, -1)], [(0, 4), (4, -2), (5, -2)]⟩,
  ⟨[(0, 2), (4, -1), (5, -1)], [(6, 2), (10, -1), (11, -1)], [(6, 4), (10, -2), (11, -2)]⟩,
  ⟨[(6, 2), (10, -1), (11, -1)], [(0, 2), (4, -1), (5, -1)], [(6, 4), (10, -2), (11, -2)]⟩,
  ⟨[(0, 1), (1, 1), (2, -1), (5, -1)], [(0, 1), (1, -1), (3, 1), (5, -1)], [(0, -2), (2, -2), (3, 2), (4, 2)]⟩,
  ⟨[(6, 1), (7, -1), (9, 1), (11, -1)], [(6, 1), (7, 1), (8, -1), (10, -1)], [(0, -2), (2, -2), (3, 2), (4, 2)]⟩,
  ⟨[(0, 1), (1, -1), (3, 1), (5, -1)], [(6, 1), (7, 1), (8, -1), (11, -1)], [(6, -2), (8, -2), (9, 2), (10, 2)]⟩,
  ⟨[(6, 1), (7, 1), (8, -1), (11, -1)], [(0, 1), (1, -1), (3, 1), (4, -1)], [(6, -2), (8, -2), (9, 2), (10, 2)]⟩,
  ⟨[(0, 1), (1, -1), (3, 1), (5, -1)], [(0, -1), (2, -1), (3, 1), (5, 1)], [(0, 2), (1, 2), (2, -2), (4, -2)]⟩,
  ⟨[(6, -1), (8, -1), (9, 1), (11, 1)], [(6, 1), (7, -1), (9, 1), (10, -1)], [(0, 2), (1, 2), (2, -2), (4, -2)]⟩,
  ⟨[(0, -1), (2, -1), (3, 1), (5, 1)], [(6, 1), (7, -1), (9, 1), (11, -1)], [(6, 2), (7, 2), (8, -2), (10, -2)]⟩,
  ⟨[(6, 1), (7, -1), (9, 1), (11, -1)], [(0, -1), (2, -1), (3, 1), (4, 1)], [(6, 2), (7, 2), (8, -2), (10, -2)]⟩,
  ⟨[(0, 1), (1, 1), (3, -1), (4, -1)], [(0, -1), (1, 1), (2, -1), (4, 1)], [(0, 2), (2, -2), (3, 2), (5, -2)]⟩,
  ⟨[(6, -1), (7, 1), (8, -1), (10, 1)], [(6, 1), (7, 1), (9, -1), (11, -1)], [(0, 2), (2, -2), (3, 2), (5, -2)]⟩,
  ⟨[(0, -1), (1, 1), (2, -1), (4, 1)], [(6, 1), (7, 1), (9, -1), (10, -1)], [(6, 2), (8, -2), (9, 2), (11, -2)]⟩,
  ⟨[(6, 1), (7, 1), (9, -1), (10, -1)], [(0, -1), (1, 1), (2, -1), (5, 1)], [(6, 2), (8, -2), (9, 2), (11, -2)]⟩,
  ⟨[(0, 1), (2, -1), (3, 1), (4, -1)], [(0, 1), (1, 1), (3, -1), (4, -1)], [(0, -2), (1, 2), (2, -2), (5, 2)]⟩,
  ⟨[(6, 1), (7, 1), (9, -1), (10, -1)], [(6, 1), (8, -1), (9, 1), (11, -1)], [(0, -2), (1, 2), (2, -2), (5, 2)]⟩,
  ⟨[(0, 1), (1, 1), (3, -1), (4, -1)], [(6, 1), (8, -1), (9, 1), (10, -1)], [(6, -2), (7, 2), (8, -2), (11, 2)]⟩,
  ⟨[(6, 1), (8, -1), (9, 1), (10, -1)], [(0, 1), (1, 1), (3, -1), (5, -1)], [(6, -2), (7, 2), (8, -2), (11, 2)]⟩,
  ⟨[(0, -1), (1, 1), (2, -1), (4, 1)], [(0, 1), (2, -1), (3, 1), (4, -1)], [(0, 2), (1, 2), (3, -2), (5, -2)]⟩,
  ⟨[(6, 1), (8, -1), (9, 1), (10, -1)], [(6, -1), (7, 1), (8, -1), (11, 1)], [(0, 2), (1, 2), (3, -2), (5, -2)]⟩,
  ⟨[(0, 1), (2, -1), (3, 1), (4, -1)], [(6, -1), (7, 1), (8, -1), (10, 1)], [(6, 2), (7, 2), (9, -2), (11, -2)]⟩,
  ⟨[(6, -1), (7, 1), (8, -1), (10, 1)], [(0, 1), (2, -1), (3, 1), (5, -1)], [(6, 2), (7, 2), (9, -2), (11, -2)]⟩,
  ⟨[(0, -1), (2, -1), (3, 1), (5, 1)], [(0, 1), (1, 1), (2, -1), (5, -1)], [(0, 2), (1, -2), (3, 2), (4, -2)]⟩,
  ⟨[(6, 1), (7, 1), (8, -1), (11, -1)], [(6, -1), (8, -1), (9, 1), (10, 1)], [(0, 2), (1, -2), (3, 2), (4, -2)]⟩,
  ⟨[(0, 1), (1, 1), (2, -1), (5, -1)], [(6, -1), (8, -1), (9, 1), (11, 1)], [(6, 2), (7, -2), (9, 2), (10, -2)]⟩,
  ⟨[(6, -1), (8, -1), (9, 1), (11, 1)], [(0, 1), (1, 1), (2, -1), (4, -1)], [(6, 2), (7, -2), (9, 2), (10, -2)]⟩
]

theorem upper (R : Type) [Field R] [Invertible (6 : R)] :
    tensorRank (Tensor.structureConstants (R := R) cT) ≤ 36 :=
  (Tensor.tensorRank_structureConstants_le_of_check cT (6) terms (by decide +kernel) R (by simpa using isUnit_of_invertible (6 : R))).trans
    (by decide)

theorem main (R : Type) [Field R] [Invertible (6 : R)] :
    OpenTanuki.StraightLine.quadraticComplexity (OpenTanuki.bilinearPolynomials (Catalogue.cheinLoopAlgebraMultiplication (Catalogue.SymmetricGroups 3) R)) ≤ 36 := by
  unfold Catalogue.cheinLoopAlgebraMultiplication
  rw [quad_bridge_basis (Structures.MagmaAlgebra.basis R _ eQ) cT (hcast R)]
  exact (Tensor.quadraticComplexity_le_tensorRank _).trans (upper R)


end CheinLoopAlgebras.R022966