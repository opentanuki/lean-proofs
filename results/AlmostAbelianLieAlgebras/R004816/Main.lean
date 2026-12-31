import Catalogue.AlmostAbelianLieAlgebras
import Catalogue.RankHelpers.FiniteInstances
import Mathlib.Data.Complex.Basic
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Catalogue.StructureConstants
import OpenTanuki.Catalogue.KoszulCertificate
import OpenTanuki.Catalogue.Hessian
import OpenTanuki.Catalogue.IntTables
import OpenTanuki.Bilinear.UniformSubstitution
import Catalogue.RankHelpers.ExplicitMaps

namespace AlmostAbelianLieAlgebras.R004816
open OpenTanuki Catalogue Module Finset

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

section Generic
variable {F : Type*} [Field F]
variable {M N P : Type*} [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
  [AddCommGroup P] [Module F P] [Module.Finite F M] [Module.Finite F N] [Module.Finite F P]
/-- Substitution in the first argument: if `f` is concise on the image of `ι`, then some linear
correction `p` into the domain of `ι` removes `dim V` terms. -/
theorem subst_first (f : M →ₗ[F] N →ₗ[F] P) {V : Type*} [AddCommGroup V] [Module F V]
    [Module.Finite F V] (ι : V →ₗ[F] M) (hι : ∀ v, f (ι v) = 0 → v = 0) :
    ∃ p : M →ₗ[F] V,
      bilinearRank (f ∘ₗ (LinearMap.id - ι ∘ₗ p)) + finrank F V ≤ bilinearRank f := by
  classical
  obtain ⟨a, b, c, h⟩ := exists_bilinearRank_sum f
  have hker : ∀ v, (∀ i ∈ (univ : Finset (Fin (bilinearRank f))), (a i ∘ₗ ι) v = 0) →
      v = 0 := by
    intro v hv
    apply hι
    ext y
    rw [h, LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun i _ => by
      rw [show (a i) (ι v) = 0 from hv i (mem_univ i), zero_mul, zero_smul]
  obtain ⟨s, -, hcard, e, he⟩ := exists_eval_basis_in univ (fun i => a i ∘ₗ ι) hker
  let p : M →ₗ[F] V := e.symm.toLinearMap ∘ₗ LinearMap.pi (fun i : s => a i)
  have hp : ∀ x, ∀ i ∈ s, a i (x - ι (p x)) = 0 := by
    intro x i hi
    have h1 := he (p x) ⟨i, hi⟩
    simp only [p, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, LinearMap.pi_apply] at h1
    rw [map_sub, sub_eq_zero]
    exact h1
  have hsum : ∀ x y, (f ∘ₗ (LinearMap.id - ι ∘ₗ p)) x y =
      ∑ i ∈ univ \ s, ((a i ∘ₗ (LinearMap.id - ι ∘ₗ p)) x * b i y) • c i := by
    intro x y
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
    rw [h, ← Finset.sum_sdiff (subset_univ s)]
    rw [Finset.sum_eq_zero (s := s) (fun i hi => by rw [hp x i hi, zero_mul, zero_smul]),
      add_zero]
  have hle := bilinearRank_le_of_sum (univ \ s) _ b c hsum
  have hs : s.card ≤ bilinearRank f := (card_le_univ s).trans (by simp)
  rw [card_sdiff_of_subset (subset_univ s), card_univ, Fintype.card_fin] at hle
  exact ⟨p, by omega⟩

end Generic

section Almost

variable {F : Type*} [Field F]

/-- Integer vectors with an integer right inverse on selected coordinates are linearly
independent over every field. -/
theorem linIndep_of_int_minor {r d : ℕ} (vz : Fin r → Fin d → ℤ) (K : Fin r → Fin d)
    (Bz : Fin r → Fin r → ℤ) (h : ∀ a c, ∑ b, vz a (K b) * Bz b c = if a = c then 1 else 0) :
    LinearIndependent F fun a => fun k => (vz a k : F) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg c
  have h1 : ∀ b, ∑ a, g a * (vz a (K b) : F) = 0 := by
    intro b
    have := congrFun hg (K b)
    simpa [Finset.sum_apply] using this
  have h3 : ∑ a, g a * ((∑ b, vz a (K b) * Bz b c : ℤ) : F) = g c := by
    simp only [h]
    simp
  have h4 : ∑ a, g a * ((∑ b, vz a (K b) * Bz b c : ℤ) : F) =
      ∑ b, (∑ a, g a * (vz a (K b) : F)) * (Bz b c : F) := by
    simp only [Int.cast_sum, Int.cast_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [← h3, h4]
  simp [h1]

/-- The rank of `T` is at least `2r` when the first-mode directions `J` are concise against `i0`,
bracket to zero among themselves, and pair with `i0` in the second mode to `r` independent
values: substitute for the directions `J` and read off the values at `i0`. -/
theorem two_mul_le_tensorRank {d r : ℕ} (T : Tensor d d d F) (i0 : Fin d) (J : Fin r → Fin d)
    (hB : ∀ a b k, T (J a) (J b) k = 0)
    (hA : LinearIndependent F fun a => fun k => T (J a) i0 k)
    (hC : LinearIndependent F fun b => fun k => T i0 (J b) k) :
    2 * r ≤ tensorRank T := by
  classical
  let f := tensorBilin T
  let ι : (Fin r → F) →ₗ[F] (Fin d → F) :=
    Fintype.linearCombination F (fun a => (Pi.single (J a) 1 : Fin d → F))
  have hsingle : ∀ i j, f (Pi.single i 1) (Pi.single j 1) = fun o => T i j o := by
    intro i j
    funext o
    simp [f, tensorBilin_apply, Tensor.eval, Pi.single_apply]
  have hfι : ∀ v y, f (ι v) y = ∑ a, v a • f (Pi.single (J a) 1) y := by
    intro v y
    simp [ι, Fintype.linearCombination_apply, map_sum, map_smul]
  have hι : ∀ v, f (ι v) = 0 → v = 0 := by
    intro v hv
    have h0 : f (ι v) (Pi.single i0 1) = 0 := by rw [hv]; rfl
    rw [hfι] at h0
    simp only [hsingle] at h0
    funext a
    exact Fintype.linearIndependent_iff.mp hA v h0 a
  obtain ⟨p, hp⟩ := subst_first f ι hι
  have hval : ∀ b, (f ∘ₗ (LinearMap.id - ι ∘ₗ p)) (Pi.single i0 1) (Pi.single (J b) 1) =
      fun k => T i0 (J b) k := by
    intro b
    have hz : ∀ a, f (Pi.single (J a) 1) (Pi.single (J b) 1) = 0 := fun a => by
      rw [hsingle]
      funext k
      exact hB a b k
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sub,
      LinearMap.sub_apply, hfι, hz, smul_zero, Finset.sum_const_zero, sub_zero, hsingle]
  have hg : r ≤ bilinearRank (f ∘ₗ (LinearMap.id - ι ∘ₗ p)) := by
    refine le_trans ?_ (finrank_span_values_le_bilinearRank _)
    have hsub : Submodule.span F (Set.range fun b => fun k => T i0 (J b) k) ≤
        Submodule.span F (Set.range fun q : (Fin d → F) × (Fin d → F) =>
          (f ∘ₗ (LinearMap.id - ι ∘ₗ p)) q.1 q.2) := by
      apply Submodule.span_mono
      rintro _ ⟨b, rfl⟩
      exact ⟨(Pi.single i0 1, Pi.single (J b) 1), hval b⟩
    calc r = finrank F (Submodule.span F (Set.range fun b => fun k => T i0 (J b) k)) := by
          rw [finrank_span_eq_card hC, Fintype.card_fin]
      _ ≤ _ := Submodule.finrank_mono hsub
  have hT : bilinearRank f = tensorRank T := Phase1.bilinearRank_tensorBilin T
  rw [Module.finrank_fin_fun] at hp
  omega

end Almost

/-- The matrix with integer entries. -/
def Dz : Matrix (Fin (6 - 1)) (Fin (6 - 1)) ℤ := Matrix.of fun i j => if (i : ℕ) = (j : ℕ) + 1 then 1 else 0

theorem hD (F : Type*) [Field F] (i j : Fin (6 - 1)) :
    (Matrix.of fun i j => if (i : ℕ) = (j : ℕ) + 1 then 1 else 0 : Matrix (Fin (6 - 1)) (Fin (6 - 1)) F) i j = (Dz i j : F) := by
  fin_cases i <;> fin_cases j <;> simp [Dz]

theorem hcast (F : Type*) [Field F] (a b c : Fin 6) :
    AlmostAbelianLieAlgebras.tensor 6 (Matrix.of fun i j => if (i : ℕ) = (j : ℕ) + 1 then 1 else 0 : Matrix (Fin (6 - 1)) (Fin (6 - 1)) F) a b c =
      ((AlmostAbelianLieAlgebras.tensor 6 Dz a b c : ℤ) : F) := by
  unfold AlmostAbelianLieAlgebras.tensor
  split_ifs <;> simp only [hD F, Int.cast_neg, Int.cast_zero]

/-- The integer structure constants. -/
abbrev cT : Fin 6 → Fin 6 → Fin 6 → ℤ := castTable (AlmostAbelianLieAlgebras.tensor 6 Dz) rfl

/-- The basis indices of the independent columns of the matrix. -/
def J : Fin 4 → Fin 6 := (![1, 2, 3, 4] : Fin 4 → Fin 6)

theorem lower (F : Type) [Field F] : 8 ≤ tensorRank (Tensor.structureConstants (R := F) cT) := by
  have hz : ∀ a b k, cT (J a) (J b) k = 0 := by decide
  refine two_mul_le_tensorRank (Tensor.structureConstants (R := F) cT) 0 J (fun a b k => ?_)
    (linIndep_of_int_minor (fun a k => cT (J a) 0 k) (![2, 3, 4, 5] : Fin 4 → Fin 6)
      (fun x y => (!![-1, 0, 0, 0; 0, -1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1] : Matrix (Fin 4) (Fin 4) ℤ) x y) (by decide))
    (linIndep_of_int_minor (fun b k => cT 0 (J b) k) (![2, 3, 4, 5] : Fin 4 → Fin 6)
      (fun x y => (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℤ) x y) (by decide))
  show ((cT (J a) (J b) k : ℤ) : F) = 0
  rw [hz]
  simp

def terms : List (SparseDecomposition.Term 6 6 6 ℤ) := [
  ⟨[(0, 1)], [(1, 1)], [(2, 1)]⟩,
  ⟨[(0, 1)], [(2, 1)], [(3, 1)]⟩,
  ⟨[(0, 1)], [(3, 1)], [(4, 1)]⟩,
  ⟨[(0, 1)], [(4, 1)], [(5, 1)]⟩,
  ⟨[(1, 1)], [(0, 1)], [(2, -1)]⟩,
  ⟨[(2, 1)], [(0, 1)], [(3, -1)]⟩,
  ⟨[(3, 1)], [(0, 1)], [(4, -1)]⟩,
  ⟨[(4, 1)], [(0, 1)], [(5, -1)]⟩
]

theorem upper (F : Type) [Field F] :
    tensorRank (Tensor.structureConstants (R := F) cT) ≤ 8 :=
  (Tensor.tensorRank_structureConstants_le_of_check cT (1) terms (by decide +kernel) F (by simp)).trans
    (by decide)

theorem main  :
    OpenTanuki.bilinearRank (Catalogue.almostAbelianLieBracket 6 ℂ (Matrix.of fun i j => if (i : ℕ) = (j : ℕ) + 1 then 1 else 0)) = 8 := by
  unfold Catalogue.almostAbelianLieBracket
  rw [rank_bridge _ _ (hcast ℂ) rfl]
  exact le_antisymm (upper ℂ) (lower ℂ)


end AlmostAbelianLieAlgebras.R004816