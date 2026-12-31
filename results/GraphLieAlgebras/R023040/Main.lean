import Catalogue.GraphLieAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Catalogue.StructureConstants
import OpenTanuki.Catalogue.KoszulCertificate
import OpenTanuki.Catalogue.Hessian
import OpenTanuki.Catalogue.IntTables

namespace GraphLieAlgebras.R023040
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

/-- The structure constants of the graph Lie algebra are the casts of their integer values. -/
theorem hcast (F : Type*) [Field F] {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a b c) :
    GraphLieAlgebras.tensor G F a b c = (GraphLieAlgebras.tensor G ℤ a b c : F) := by
  unfold GraphLieAlgebras.tensor GraphLieAlgebras.edgeSign
  split_ifs <;> simp

theorem hdim : 6 = 3 + (GraphLieAlgebras.edges (⊤ : SimpleGraph (Fin 3))).length := by decide

/-- The integer structure constants in the basis `v_1, …, z_e`. -/
abbrev cT : Fin 6 → Fin 6 → Fin 6 → ℤ := castTable (GraphLieAlgebras.tensor (⊤ : SimpleGraph (Fin 3)) ℤ) hdim

def terms : List (SparseDecomposition.Term 6 6 6 ℤ) := [
  ⟨[(0, 1), (1, -1), (2, -1)], [(0, 1), (1, 1)], [(3, 1), (4, -1), (5, 1)]⟩,
  ⟨[(0, 1), (1, 1), (2, -1)], [(1, 1), (2, 1)], [(3, -1), (4, -1), (5, 3)]⟩,
  ⟨[(0, 1), (1, 1), (2, 1)], [(0, 1), (2, -1)], [(3, 1), (4, -1), (5, -1)]⟩,
  ⟨[(0, 1), (2, -1)], [(0, 1), (1, 1), (2, 1)], [(4, 2), (5, -2)]⟩,
  ⟨[(0, 1), (1, 1)], [(0, 1), (1, -1), (2, -1)], [(3, -2), (5, 2)]⟩
]

theorem upper (F : Type) [Field F] [CharZero F] :
    tensorRank (Tensor.structureConstants (R := F) cT) ≤ 5 :=
  (Tensor.tensorRank_structureConstants_le_of_check cT (2) terms (by decide +kernel) F ((by exact (Ne.isUnit (by exact_mod_cast (show (2 : ℤ) ≠ 0 by norm_num)))))).trans
    (by decide)
theorem lower (F : Type) [Field F] [CharZero F] :
    5 ≤ borderRank (Tensor.structureConstants (R := F) cT) := by
  have h := le_borderRank_of_int_koszul F cT (![![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0]] : Fin 3 → Fin 6 → ℤ) (![(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)] : Fin 9 → Fin 3 × Fin 6)
    (![((0, 1), 3), ((0, 1), 4), ((0, 1), 5), ((0, 2), 3), ((0, 2), 4), ((0, 2), 5), ((1, 2), 3), ((1, 2), 4), ((1, 2), 5)] : Fin 9 → (Fin 3 × Fin 3) × Fin 6) (fun x y => (!![-1, 0, 0, 0, -1, 0, 0, 0, 1; 0, 0, 0, 0, 0, -2, 0, 0, 0; 0, 0, 2, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, -2, 0; -1, 0, 0, 0, 1, 0, 0, 0, -1; 0, -2, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 2, 0, 0; 0, 0, 0, -2, 0, 0, 0, 0, 0; 1, 0, 0, 0, -1, 0, 0, 0, -1] : Matrix (Fin 9) (Fin 9) ℤ) x y) (2) (by decide +kernel) ((by exact_mod_cast (show (2 : ℤ) ≠ 0 by norm_num)))
  change 9 ≤ (3 - 1) * borderRank (Tensor.structureConstants (R := F) cT) at h
  omega

theorem main (F : Type) [Field F] [CharZero F] :
    OpenTanuki.bilinearBorderRank (Catalogue.graphLieBracket ((⊤ : SimpleGraph (Fin 3))) F) = 5 := by
  unfold Catalogue.graphLieBracket
  rw [border_bridge _ _ (hcast F _) hdim]
  exact le_antisymm ((borderRank_le_tensorRank _).trans (upper F)) (lower F)


end GraphLieAlgebras.R023040