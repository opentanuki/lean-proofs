import Catalogue.MotzkinAlgebras
import Catalogue.RankHelpers.FiniteInstances
import Mathlib.Data.Complex.Basic
import OpenTanuki.Algebra.AlderStrassen
import OpenTanuki.Standard.GroupAlgebra
import OpenTanuki.Standard.MonoidAlgebraBounds
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Catalogue.RankHelpers.NonassociativeBounds
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Algebra.QuadraticAlderStrassen
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Multiplication in the Motzkin algebra `M_2(1)` needs at least `15` products in a straight-line program. With loop
parameter `1` the algebra is the monoid algebra of the Motzkin monoid on two strands, which has
nine elements. The relation `xy ~ yx` has three classes on this monoid, so over `ℂ` the elements
of three classes and the commutators span the algebra, which therefore has at most three maximal
two-sided ideals, and the Alder-Strassen theorem gives `2 · 9 - 3`. The monoid is realized by its
left translations of the multiplication table. -/

namespace MotzkinAlgebras.R004262
open OpenTanuki Catalogue Module

universe u

/-- Let `A` be a finite-dimensional algebra over an algebraically closed field `K`, spanned by
finitely many elements `s_i` together with the commutators `xy - yx`. Then `A` has at most as many
maximal two-sided ideals as there are elements `s_i`: the traces of the matrix blocks of
`A / J(A)` are independent linear forms that vanish on commutators. -/
theorem card_maximalTwoSidedIdeal_le (K : Type*) [Field K] [IsAlgClosed K] (A : Type u) [Ring A]
    [Algebra K A] [FiniteDimensional K A] {ι : Type*} [Fintype ι] (s : ι → A)
    (hs : Submodule.span K (Set.range s) ⊔
      Submodule.span K {z : A | ∃ x y : A, z = x * y - y * x} = ⊤) :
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
  have hcomm : Submodule.span K {z : A | ∃ x y : A, z = x * y - y * x} ≤ LinearMap.ker L := by
    rw [Submodule.span_le]
    rintro z ⟨x, y, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker]
    funext i
    rw [hL, map_sub, map_mul, map_mul, Pi.sub_apply, Pi.mul_apply, Pi.mul_apply, Matrix.trace_sub,
      Matrix.trace_mul_comm, sub_self, Pi.zero_apply]
  have hsurj : Function.Surjective L := by
    intro v
    obtain ⟨a, ha⟩ := hπ (fun i => Matrix.single (⟨0, Nat.pos_of_ne_zero (hd i).out⟩ : Fin (d i))
      (⟨0, Nat.pos_of_ne_zero (hd i).out⟩ : Fin (d i)) (v i))
    refine ⟨a, funext fun i => ?_⟩
    rw [hL, ha, Matrix.trace_single_eq_same]
  have htop : (⊤ : Submodule K (Fin n → K)) ≤ Submodule.span K (Set.range (L ∘ s)) := by
    intro v _
    obtain ⟨a, rfl⟩ := hsurj v
    have ha : a ∈ Submodule.span K (Set.range s) ⊔
        Submodule.span K {z : A | ∃ x y : A, z = x * y - y * x} := by
      rw [hs]; exact Submodule.mem_top
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp ha
    rw [map_add, LinearMap.mem_ker.mp (hcomm hy), add_zero]
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hx
    rw [map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hfin := Submodule.finrank_mono htop
  rw [finrank_top, Module.finrank_fin_fun] at hfin
  rw [hn]
  exact hfin.trans (finrank_range_le_card (R := K) (L ∘ s))


theorem h9 : motzkinNumber (2 * 2) = 9 := by decide +kernel

/-- The basis index `i < 9` of `M_2(1)`. -/
def ix (i : ℕ) (h : i < 9 := by decide) : Fin (motzkinNumber (2 * 2)) :=
  ⟨i, h9 ▸ h⟩

/-- The structure constants of `M_2(1)` as an integer table: with loop parameter `1`, the product
of two diagrams is the stacked diagram. -/
def Tz : Tensor (motzkinNumber (2 * 2)) (motzkinNumber (2 * 2))
    (motzkinNumber (2 * 2)) ℤ := fun a b c =>
  if MotzkinAlgebras.stack 2 (MotzkinAlgebras.diagram 2 a) (MotzkinAlgebras.diagram 2 b) =
    MotzkinAlgebras.diagram 2 c then 1 else 0


theorem tensor_cast : MotzkinAlgebras.tensor 2 ℂ (1 : ℂ) = fun a b c => (Tz a b c : ℂ) := by
  funext a b c
  simp only [MotzkinAlgebras.tensor, Tz, one_pow]
  split_ifs <;> simp

/-- The multiplication table of the Motzkin monoid on two strands in the basis order. -/
def tab : Fin 9 → Fin 9 → Fin 9 := fun a b => (![![0, 1, 2, 3, 4, 5, 6, 7, 8], ![1, 1, 2, 7, 8, 8, 8, 7, 8], ![2, 8, 8, 7, 8, 1, 2, 7, 8], ![3, 4, 4, 3, 4, 4, 4, 3, 4], ![4, 4, 4, 3, 4, 4, 4, 3, 4], ![5, 5, 6, 7, 8, 8, 8, 7, 8], ![6, 8, 8, 7, 8, 5, 6, 7, 8], ![7, 8, 8, 7, 8, 8, 8, 7, 8], ![8, 8, 8, 7, 8, 8, 8, 7, 8]] : Fin 9 → Fin 9 → Fin 9) a b

theorem tab_assoc : ∀ a b c, tab (tab a b) c = tab a (tab b c) := by decide

theorem tab_one : ∀ b, tab 0 b = b := by decide

theorem tab_one_right : ∀ a, tab a 0 = a := by decide

theorem Tz_tab : ∀ i j k, Tz i j k =
    if tab (Fin.cast h9 i) (Fin.cast h9 j) = Fin.cast h9 k then 1 else 0 := by
  decide +kernel

/-- The left translations. -/
def Lt (a : Fin 9) : Function.End (Fin 9) := fun b => tab a b

/-- The monoid of left translations, a copy of the Motzkin monoid. -/
def Smon : Submonoid (Function.End (Fin 9)) where
  carrier := Set.range Lt
  one_mem' := ⟨0, funext fun b => tab_one b⟩
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨tab a b, funext fun c => tab_assoc a b c⟩

/-- The element of `Smon` for the index `a`. -/
def φ (a : Fin 9) : Smon := ⟨Lt a, a, rfl⟩

theorem φ_mul (a b : Fin 9) : φ a * φ b = φ (tab a b) :=
  Subtype.ext (funext fun c => (tab_assoc a b c).symm)

theorem φ_inj : Function.Injective φ := by
  intro a b h
  have := congrArg (fun f : Smon => f.1 0) h
  simpa [φ, Lt, tab_one_right] using this

theorem φ_surj : Function.Surjective φ := by
  rintro ⟨f, a, rfl⟩
  exact ⟨a, rfl⟩

theorem multiplicativeComplexity_cast {N : ℕ} (h : N = 9) (T : Tensor N N N ℂ)
    (T' : Tensor 9 9 9 ℂ)
    (hT : ∀ i j k, T i j k = T' (Fin.cast h i) (Fin.cast h j) (Fin.cast h k)) :
    OpenTanuki.StraightLine.multiplicativeComplexity T.bilinearPolynomial =
      OpenTanuki.StraightLine.multiplicativeComplexity T'.bilinearPolynomial := by
  subst h
  have hTT : T = T' := by
    funext i j k
    simpa using hT i j k
  rw [hTT]

theorem main  :
    15 ≤ OpenTanuki.StraightLine.multiplicativeComplexity (OpenTanuki.bilinearPolynomials (Catalogue.motzkinMultiplication 2 ℂ (1 : ℂ))) := by
  classical
  have : Finite Smon := Finite.of_surjective φ φ_surj
  let e : Smon ≃ Fin 9 := (Equiv.ofBijective φ ⟨φ_inj, φ_surj⟩).symm
  have hG : Nat.card Smon = 9 := by
    rw [← Nat.card_eq_of_bijective φ ⟨φ_inj, φ_surj⟩, Nat.card_eq_fintype_card, Fintype.card_fin]
  -- the product count of the monoid algebra is that of the Motzkin algebra
  have hmul : OpenTanuki.StraightLine.multiplicativeComplexity
      (OpenTanuki.bilinearPolynomials (LinearMap.mul ℂ (MonoidAlgebra ℂ Smon))) =
      OpenTanuki.StraightLine.multiplicativeComplexity
        (OpenTanuki.bilinearPolynomials (Catalogue.motzkinMultiplication 2 ℂ (1 : ℂ))) := by
    rw [multiplicativeComplexity_bilinearPolynomials_mul ((MonoidAlgebra.basis Smon ℂ).reindex e),
      structureTensor_monoidAlgebra]
    refine Eq.trans ?_ (Phase1.multiplicativeComplexity_bilinearPolynomials_structAlg _).symm
    rw [tensor_cast]
    refine (multiplicativeComplexity_cast h9 _ _ fun i j k => ?_).symm
    rw [Tz_tab]
    have hofb : ∀ x, (Equiv.ofBijective φ ⟨φ_inj, φ_surj⟩) x = φ x := fun x => rfl
    simp only [Tensor.groupAlgebra, Tensor.twistedGroup, e, Equiv.symm_symm, hofb, φ_mul,
      φ_inj.eq_iff]
    split_ifs <;> simp
  -- at most three maximal two-sided ideals
  let reps : Fin 3 → Fin 9 := ![0, 1, 2]
  let s : Fin 3 → MonoidAlgebra ℂ Smon := fun i => MonoidAlgebra.single (φ (reps i)) 1
  let W : Submodule ℂ (MonoidAlgebra ℂ Smon) := Submodule.span ℂ (Set.range s) ⊔
    Submodule.span ℂ {z : MonoidAlgebra ℂ Smon | ∃ x y : MonoidAlgebra ℂ Smon, z = x * y - y * x}
  have hrep : ∀ m : Fin 9, (∃ i, reps i = m) → MonoidAlgebra.single (φ m) (1 : ℂ) ∈ W := by
    rintro m ⟨i, rfl⟩
    exact Submodule.mem_sup_left (Submodule.subset_span ⟨i, rfl⟩)
  have step : ∀ x y : Fin 9, MonoidAlgebra.single (φ (tab x y)) (1 : ℂ) ∈ W →
      MonoidAlgebra.single (φ (tab y x)) (1 : ℂ) ∈ W := by
    intro x y hxy
    have hdec : MonoidAlgebra.single (φ (tab y x)) (1 : ℂ) = MonoidAlgebra.single (φ (tab x y)) 1 +
        (MonoidAlgebra.single (φ y) 1 * MonoidAlgebra.single (φ x) 1 -
          MonoidAlgebra.single (φ x) 1 * MonoidAlgebra.single (φ y) 1) := by
      simp only [MonoidAlgebra.single_mul_single, mul_one, φ_mul]
      abel
    rw [hdec]
    exact W.add_mem hxy (Submodule.mem_sup_right (Submodule.subset_span ⟨_, _, rfl⟩))
  have hs : W = ⊤ := by
    rw [eq_top_iff, ← (MonoidAlgebra.basis Smon ℂ).span_eq, Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    rw [MonoidAlgebra.basis_apply]
    obtain ⟨m, rfl⟩ := φ_surj g
    have h0 : MonoidAlgebra.single (φ 0) (1 : ℂ) ∈ W := hrep 0 (by decide)
    have h1 : MonoidAlgebra.single (φ 1) (1 : ℂ) ∈ W := hrep 1 (by decide)
    have h2 : MonoidAlgebra.single (φ 2) (1 : ℂ) ∈ W := hrep 2 (by decide)
    have h8 : MonoidAlgebra.single (φ 8) (1 : ℂ) ∈ W := step 1 2 h2
    have h4 : MonoidAlgebra.single (φ 4) (1 : ℂ) ∈ W := step 1 4 h8
    have h5 : MonoidAlgebra.single (φ 5) (1 : ℂ) ∈ W := step 1 5 h8
    have h7 : MonoidAlgebra.single (φ 7) (1 : ℂ) ∈ W := step 7 1 h8
    have h6 : MonoidAlgebra.single (φ 6) (1 : ℂ) ∈ W := step 2 5 h1
    have h3 : MonoidAlgebra.single (φ 3) (1 : ℂ) ∈ W := step 3 4 h4
    fin_cases m
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
    · exact h8
  have hmax := card_maximalTwoSidedIdeal_le ℂ (MonoidAlgebra ℂ Smon) s hs
  have hAS : 2 * finrank ℂ (MonoidAlgebra ℂ Smon) -
      Nat.card (MaximalTwoSidedIdeal (MonoidAlgebra ℂ Smon)) ≤
      OpenTanuki.StraightLine.multiplicativeComplexity
        (OpenTanuki.bilinearPolynomials (LinearMap.mul ℂ (MonoidAlgebra ℂ Smon))) :=
    multiplicativeComplexity_alderStrassen ℂ _
  have hfin : finrank ℂ (MonoidAlgebra ℂ Smon) = 9 := by
    rw [finrank_monoidAlgebra, hG]
  simp only [Fintype.card_fin] at hmax
  omega

end MotzkinAlgebras.R004262