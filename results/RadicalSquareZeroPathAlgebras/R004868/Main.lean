import Catalogue.RadicalSquareZeroPathAlgebras
import Catalogue.RankHelpers.FiniteInstances
import Mathlib.Data.Complex.Basic
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Catalogue.StructureConstants
import OpenTanuki.Catalogue.KoszulCertificate
import OpenTanuki.Catalogue.Hessian
import OpenTanuki.Catalogue.IntTables
import OpenTanuki.Bilinear.Coordinates
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import OpenTanuki.Algebra.AlderStrassen
import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import OpenTanuki.Algebra.LocalRank
import OpenTanuki.Bilinear.Quantities
import Mathlib.Tactic.NoncommRing
import OpenTanuki.Standard.GroupAlgebra
import OpenTanuki.Standard.MonoidAlgebraBounds
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace RadicalSquareZeroPathAlgebras.R004868
open OpenTanuki Catalogue HopfQuiverLocal Module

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

universe u

/-- Let `A` be a finite-dimensional algebra over an algebraically closed field `K`, and let `W` be a
subspace on which the trace of every matrix representation of `A` vanishes. If `A` is spanned by
`W` and finitely many elements `s_i`, then `A` has at most as many maximal two-sided ideals as
there are elements `s_i`. -/
theorem card_maximalTwoSidedIdeal_le_of_trace (K : Type*) [Field K] [IsAlgClosed K]
    (A : Type u) [Ring A] [Algebra K A] [FiniteDimensional K A] {ι : Type*} [Fintype ι]
    (s : ι → A) (W : Submodule K A)
    (hW : ∀ (d : ℕ) (φ : A →ₐ[K] Matrix (Fin d) (Fin d) K), ∀ w ∈ W, Matrix.trace (φ w) = 0)
    (hs : Submodule.span K (Set.range s) ⊔ W = ⊤) :
    Nat.card (MaximalTwoSidedIdeal A) ≤ Fintype.card ι := by
  classical
  have : IsArtinianRing A := isArtinian_of_tower K (inferInstance : IsArtinian K A)
  let I := Ring.jacobson A
  have hI : IsNilpotent I := IsSemiprimaryRing.isNilpotent
  obtain ⟨n, d, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed K (A ⧸ I)
  have hn : Nat.card (MaximalTwoSidedIdeal A) = n := by
    let E := e.toRingEquiv.mapTwoSidedIdeal
    let eq := E.toEquiv.subtypeEquiv (fun J => (E.isCoatom_iff J).symm)
    let equiv := (maximalTwoSidedIdealPiEquiv
      (fun i => Matrix (Fin (d i)) (Fin (d i)) K)).trans eq.symm
    rw [← Nat.card_congr (maximalTwoSidedIdealQuotientEquiv I hI), ← Nat.card_congr equiv,
      Nat.card_fin]
  let π : A →ₐ[K] (∀ i, Matrix (Fin (d i)) (Fin (d i)) K) :=
    e.toAlgHom.comp (Ideal.Quotient.mkₐ K I)
  have hπ : Function.Surjective π := e.surjective.comp (Ideal.Quotient.mkₐ_surjective K I)
  let L : A →ₗ[K] (Fin n → K) := LinearMap.pi fun i =>
    (Matrix.traceLinearMap (Fin (d i)) K K) ∘ₗ (LinearMap.proj i) ∘ₗ π.toLinearMap
  have hL : ∀ a i, L a i = Matrix.trace (π a i) := fun _ _ => rfl
  have hWL : W ≤ LinearMap.ker L := by
    intro w hw
    rw [LinearMap.mem_ker]
    funext i
    rw [hL]
    exact hW (d i) ((Pi.evalAlgHom K (fun i => Matrix (Fin (d i)) (Fin (d i)) K) i).comp π) w hw
  have hsurj : Function.Surjective L := by
    intro v
    obtain ⟨a, ha⟩ := hπ (fun i => Matrix.single (⟨0, Nat.pos_of_ne_zero (hd i).out⟩ : Fin (d i))
      (⟨0, Nat.pos_of_ne_zero (hd i).out⟩ : Fin (d i)) (v i))
    refine ⟨a, funext fun i => ?_⟩
    rw [hL, ha, Matrix.trace_single_eq_same]
  have htop : (⊤ : Submodule K (Fin n → K)) ≤ Submodule.span K (Set.range (L ∘ s)) := by
    intro v _
    obtain ⟨a, rfl⟩ := hsurj v
    have ha : a ∈ Submodule.span K (Set.range s) ⊔ W := by
      rw [hs]; exact Submodule.mem_top
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp ha
    rw [map_add, LinearMap.mem_ker.mp (hWL hy), add_zero]
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hx
    rw [map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hfin := Submodule.finrank_mono htop
  rw [finrank_top, Module.finrank_fin_fun] at hfin
  rw [hn]
  exact hfin.trans (finrank_range_le_card (R := K) (L ∘ s))


/-- An algebra over an algebraically closed field spanned by `v` elements and square-zero elements
has at most `v` maximal two-sided ideals: square-zero elements have trace zero in every matrix
representation. -/
theorem card_max_le_of_sqzero (K : Type*) [Field K] [IsAlgClosed K] (A : Type u) [Ring A]
    [Algebra K A] [FiniteDimensional K A] {v a : ℕ} (sv : Fin v → A) (arr : Fin a → A)
    (hnil : ∀ j, arr j * arr j = 0)
    (hspan : Submodule.span K (Set.range sv) ⊔ Submodule.span K (Set.range arr) = ⊤) :
    Nat.card (MaximalTwoSidedIdeal A) ≤ v := by
  have h := card_maximalTwoSidedIdeal_le_of_trace K A sv (Submodule.span K (Set.range arr)) ?_ hspan
  · simpa using h
  · intro d φ w hw
    have hlin : Submodule.span K (Set.range arr) ≤
        LinearMap.ker ((Matrix.traceLinearMap (Fin d) K K) ∘ₗ φ.toLinearMap) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
        AlgHom.toLinearMap_apply, Matrix.traceLinearMap_apply]
      rcases Nat.eq_zero_or_pos d with hd | hd
      · subst hd; simp [Matrix.trace]
      · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
        have hn : IsNilpotent (φ (arr j)) := ⟨2, by rw [pow_two, ← map_mul, hnil, map_zero]⟩
        exact (Matrix.isNilpotent_trace_of_isNilpotent hn).eq_zero
    exact LinearMap.mem_ker.mp (hlin hw)

theorem hcast (F : Type*) [Field F] (i j k : Fin 7) :
    RadicalSquareZeroPathAlgebras.tensor 4 3 (![0, 0, 0]) (![1, 2, 3]) F i j k =
      ((numbered finSumFinEquiv.symm (relTensor (RadicalSquareZeroPathAlgebras.IsProduct (![0, 0, 0] : Fin 3 → Fin 4) ![1, 2, 3])
        fun _ _ => (1 : ℤ)) i j k : ℤ) : F) := by
  unfold RadicalSquareZeroPathAlgebras.tensor numbered relTensor
  split_ifs <;> simp

/-- The integer structure constants. -/
abbrev cT : Fin 7 → Fin 7 → Fin 7 → ℤ :=
  castTable (numbered finSumFinEquiv.symm (relTensor (RadicalSquareZeroPathAlgebras.IsProduct (![0, 0, 0] : Fin 3 → Fin 4) ![1, 2, 3])
    fun _ _ => (1 : ℤ))) rfl

theorem tcount : Nat.card (MaximalTwoSidedIdeal (RadicalSquareZeroPathAlgebras 4 3 (![0, 0, 0]) (![1, 2, 3]) ℂ)) ≤ 4 := by
  have hz : ∀ j : Fin 3, ∀ k, cT (Fin.natAdd 4 j) (Fin.natAdd 4 j) k = 0 := by decide
  refine card_max_le_of_sqzero ℂ (RadicalSquareZeroPathAlgebras 4 3 (![0, 0, 0]) (![1, 2, 3]) ℂ) (fun i => StructAlg.basis (Fin.castAdd 3 i))
    (fun j => StructAlg.basis (Fin.natAdd 4 j)) (fun j => ?_) ?_
  · refine StructAlg.ext fun k => ?_
    have h1 := StructAlg.basis_mul_basis_apply (R := ℂ)
      (T := RadicalSquareZeroPathAlgebras.tensor 4 3 (![0, 0, 0]) (![1, 2, 3]) ℂ) (Fin.natAdd 4 j) (Fin.natAdd 4 j) k
    rw [hcast] at h1
    have h2 := hz j k
    simp only [cT, castTable, Fin.cast_eq_self] at h2
    rw [h2, Int.cast_zero] at h1
    exact h1
  · rw [eq_top_iff, ← (StructAlg.basis : Module.Basis (Fin 7) ℂ (RadicalSquareZeroPathAlgebras 4 3 (![0, 0, 0]) (![1, 2, 3]) ℂ)).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have key : ∀ x : Fin (4 + 3), (StructAlg.basis x : RadicalSquareZeroPathAlgebras 4 3 (![0, 0, 0]) (![1, 2, 3]) ℂ) ∈
        Submodule.span ℂ (Set.range fun i : Fin 4 => (StructAlg.basis (Fin.castAdd 3 i) : RadicalSquareZeroPathAlgebras 4 3 (![0, 0, 0]) (![1, 2, 3]) ℂ)) ⊔
          Submodule.span ℂ (Set.range fun j : Fin 3 => (StructAlg.basis (Fin.natAdd 4 j) : RadicalSquareZeroPathAlgebras 4 3 (![0, 0, 0]) (![1, 2, 3]) ℂ)) :=
      fun x => Fin.addCases (fun i => Submodule.mem_sup_left (Submodule.subset_span ⟨i, rfl⟩))
        (fun j => Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩)) x
    exact key i

theorem hdim : Module.finrank ℂ (RadicalSquareZeroPathAlgebras 4 3 (![0, 0, 0]) (![1, 2, 3]) ℂ) = 7 := by
  rw [Module.finrank_eq_card_basis (StructAlg.basis : Module.Basis (Fin 7) ℂ (RadicalSquareZeroPathAlgebras 4 3 (![0, 0, 0]) (![1, 2, 3]) ℂ)), Fintype.card_fin]


def terms : List (SparseDecomposition.Term 7 7 7 ℤ) := [
  ⟨[(0, 1)], [(0, 1)], [(0, 1)]⟩,
  ⟨[(0, 1)], [(4, 1)], [(4, 1)]⟩,
  ⟨[(0, 1)], [(5, 1)], [(5, 1)]⟩,
  ⟨[(0, 1)], [(6, 1)], [(6, 1)]⟩,
  ⟨[(1, 1)], [(1, 1)], [(1, 1)]⟩,
  ⟨[(2, 1)], [(2, 1)], [(2, 1)]⟩,
  ⟨[(3, 1)], [(3, 1)], [(3, 1)]⟩,
  ⟨[(4, 1)], [(1, 1)], [(4, 1)]⟩,
  ⟨[(5, 1)], [(2, 1)], [(5, 1)]⟩,
  ⟨[(6, 1)], [(3, 1)], [(6, 1)]⟩
]

theorem upper (F : Type) [Field F] :
    tensorRank (Tensor.structureConstants (R := F) cT) ≤ 10 :=
  (Tensor.tensorRank_structureConstants_le_of_check cT (1) terms (by decide +kernel) F (by simp)).trans
    (by decide)

theorem rank_up : bilinearRank (LinearMap.mul ℂ (RadicalSquareZeroPathAlgebras 4 3 (![0, 0, 0]) (![1, 2, 3]) ℂ)) ≤ 10 := by
  rw [rank_bridge _ _ (hcast ℂ) rfl]
  exact upper ℂ

theorem main  :
    OpenTanuki.bilinearRank (Catalogue.radicalSquareZeroPathMultiplication 4 3 (![0, 0, 0]) (![1, 2, 3]) ℂ) = 10 := by
  have h1 := algebraRank_alderStrassen ℂ (RadicalSquareZeroPathAlgebras 4 3 (![0, 0, 0]) (![1, 2, 3]) ℂ)
  have h2 := tcount
  have h3 := hdim
  have h4 := rank_up
  show algebraRank ℂ (RadicalSquareZeroPathAlgebras 4 3 (![0, 0, 0]) (![1, 2, 3]) ℂ) = 10
  unfold algebraRank at h1 ⊢
  omega


end RadicalSquareZeroPathAlgebras.R004868