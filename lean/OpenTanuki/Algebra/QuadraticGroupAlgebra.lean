import OpenTanuki.Algebra.QuadraticAlderStrassen
import OpenTanuki.Standard.GroupAlgebra
import OpenTanuki.Standard.MonoidAlgebraBounds
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.SimpleModule.IsAlgClosed

/-! Applying a ring homomorphism to the coefficients of a tensor does not raise the number of
products of quadratic algorithms or of straight-line programs for its coordinate polynomials, so
a field extension does not raise them.

Over an algebraically closed field the traces of the matrix blocks of `A / J(A)` are independent
linear forms that vanish on commutators, so an algebra spanned by `s` elements together with the
commutators `x y - y x` has at most `s` maximal two-sided ideals. In the group algebra of a finite
group `G` the difference `e_g - e_{h g h⁻¹}` is a commutator, so it has at most `k(G)` maximal
two-sided ideals, where `k(G)` is the number of conjugacy classes. With the Alder–Strassen bound
over an algebraic closure, over every field the multiplication of the group algebra of `G` needs
at least `2 |G| - k(G)` products. -/

namespace OpenTanuki

open Finset Module MvPolynomial StraightLine

universe u

/-! ### Changing the coefficients -/

section Map

variable {R S : Type*} [CommRing R] [CommRing S] {m n k r : ℕ}

/-- The coordinate polynomials of a tensor with mapped coefficients are the mapped coordinate
polynomials. -/
theorem Tensor.bilinearPolynomial_map (φ : R →+* S) (T : Tensor m n k R) (o : Fin k) :
    Tensor.bilinearPolynomial (fun i j o => φ (T i j o) : Tensor m n k S) o =
      MvPolynomial.map φ (T.bilinearPolynomial o) := by
  simp only [Tensor.bilinearPolynomial_eq_sum, map_sum, map_mul, smul_eq_C_mul, map_C, map_X]

/-- A quadratic algorithm stays a quadratic algorithm after mapping its coefficients. -/
theorem Tensor.quadraticWithin_map (φ : R →+* S) {T : Tensor m n k R}
    (h : QuadraticWithin T.bilinearPolynomial r) :
    QuadraticWithin (Tensor.bilinearPolynomial (fun i j o => φ (T i j o) : Tensor m n k S)) r := by
  obtain ⟨a, b, ha, hb, hspan⟩ := h
  refine ⟨fun t => MvPolynomial.map φ (a t), fun t => MvPolynomial.map φ (b t),
    fun t => (ha t).map φ, fun t => (hb t).map φ, fun o => ?_⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp (hspan o)
  rw [Tensor.bilinearPolynomial_map, ← hc, map_sum]
  refine Submodule.sum_mem _ fun t _ => ?_
  rw [smul_eq_C_mul, map_mul, map_mul, map_C, ← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)

/-- Mapping the coefficients does not raise the number of products of a quadratic algorithm. -/
theorem Tensor.quadraticComplexity_map_le (φ : R →+* S) (T : Tensor m n k R) :
    quadraticComplexity (Tensor.bilinearPolynomial (fun i j o => φ (T i j o) : Tensor m n k S)) ≤
      quadraticComplexity T.bilinearPolynomial :=
  quadraticComplexity_le
    (Tensor.quadraticWithin_map φ (Nat.sInf_mem T.exists_quadraticWithin_bilinearPolynomial))

/-- Mapping the coefficients does not raise the number of products of a straight-line program. -/
theorem Tensor.multiplicativeComplexity_map_le (φ : R →+* S) (T : Tensor m n k R) :
    multiplicativeComplexity
        (Tensor.bilinearPolynomial (fun i j o => φ (T i j o) : Tensor m n k S)) ≤
      multiplicativeComplexity T.bilinearPolynomial := by
  rw [Tensor.multiplicativeComplexity_eq_quadraticComplexity,
    Tensor.multiplicativeComplexity_eq_quadraticComplexity]
  exact Tensor.quadraticComplexity_map_le φ T

end Map

/-! ### Maximal two-sided ideals and commutators -/

section Ideals

/-- Over an algebraically closed field `K`, a finite-dimensional algebra spanned by finitely many
elements `s i` together with the commutators has at most as many maximal two-sided ideals as
there are elements `s i`. -/
theorem card_maximalTwoSidedIdeal_le_of_span (K : Type*) [Field K] [IsAlgClosed K] (A : Type u)
    [Ring A] [Algebra K A] [FiniteDimensional K A] {ι : Type*} [Fintype ι] (s : ι → A)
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

/-- Over an algebraically closed field, the group algebra of a finite group `G` has at most
`k(G)` maximal two-sided ideals. -/
theorem card_maximalTwoSidedIdeal_monoidAlgebra_le (K : Type*) [Field K] [IsAlgClosed K]
    (G : Type*) [Group G] [Fintype G] :
    Nat.card (MaximalTwoSidedIdeal (MonoidAlgebra K G)) ≤ Nat.card (ConjClasses G) := by
  classical
  let r : ConjClasses G → G := fun c => (ConjClasses.mk_surjective c).choose
  have hr : ∀ c, ConjClasses.mk (r c) = c := fun c => (ConjClasses.mk_surjective c).choose_spec
  let s : ConjClasses G → MonoidAlgebra K G := fun c => MonoidAlgebra.single (r c) 1
  refine (card_maximalTwoSidedIdeal_le_of_span K (MonoidAlgebra K G) s ?_).trans_eq
    Nat.card_eq_fintype_card.symm
  refine top_unique ?_
  rw [← (MonoidAlgebra.basis G K).span_eq, Submodule.span_le]
  rintro _ ⟨g, rfl⟩
  rw [MonoidAlgebra.basis_apply]
  have hc : IsConj (r (ConjClasses.mk g)) g :=
    ConjClasses.mk_eq_mk_iff_isConj.mp (hr (ConjClasses.mk g))
  obtain ⟨h, hh⟩ := isConj_iff.mp hc
  have hdec : MonoidAlgebra.single g (1 : K) = s (ConjClasses.mk g) +
      (MonoidAlgebra.single (h * r (ConjClasses.mk g)) 1 * MonoidAlgebra.single h⁻¹ 1 -
        MonoidAlgebra.single h⁻¹ 1 * MonoidAlgebra.single (h * r (ConjClasses.mk g)) 1) := by
    simp only [s, MonoidAlgebra.single_mul_single, mul_one, inv_mul_cancel_left, hh]
    abel
  rw [SetLike.mem_coe, hdec]
  exact Submodule.add_mem_sup (Submodule.subset_span ⟨_, rfl⟩) (Submodule.subset_span ⟨_, _, rfl⟩)

end Ideals

/-! ### Group algebras over every field -/

section GroupAlgebra

variable (F K : Type*) [Field F] [Field K] [Algebra F K] (G : Type*) [Group G] [Fintype G]

/-- A field extension does not raise the number of products of a quadratic algorithm for the
multiplication of a group algebra. -/
theorem quadraticComplexity_monoidAlgebra_map_le :
    quadraticComplexity (bilinearPolynomials (LinearMap.mul K (MonoidAlgebra K G))) ≤
      quadraticComplexity (bilinearPolynomials (LinearMap.mul F (MonoidAlgebra F G))) := by
  classical
  let e := Fintype.equivFin G
  rw [quadraticComplexity_bilinearPolynomials_mul ((MonoidAlgebra.basis G K).reindex e),
    quadraticComplexity_bilinearPolynomials_mul ((MonoidAlgebra.basis G F).reindex e),
    structureTensor_monoidAlgebra, structureTensor_monoidAlgebra]
  have h := Tensor.quadraticComplexity_map_le (algebraMap F K)
    (Tensor.groupAlgebra e : Tensor _ _ _ F)
  convert h using 3
  funext i j o
  simp only [Tensor.groupAlgebra, Tensor.twistedGroup]
  split_ifs <;> simp

/-- Over every field, a quadratic algorithm for the multiplication of the group algebra of a
finite group `G` needs at least `2 |G| - k(G)` products. -/
theorem two_mul_card_sub_le_quadraticComplexity_monoidAlgebra :
    2 * Nat.card G - Nat.card (ConjClasses G) ≤
      quadraticComplexity (bilinearPolynomials (LinearMap.mul F (MonoidAlgebra F G))) := by
  have h1 := quadraticComplexity_alderStrassen (AlgebraicClosure F)
    (MonoidAlgebra (AlgebraicClosure F) G)
  have h2 := card_maximalTwoSidedIdeal_monoidAlgebra_le (AlgebraicClosure F) G
  have h3 := quadraticComplexity_monoidAlgebra_map_le F (AlgebraicClosure F) G
  have h4 := finrank_monoidAlgebra (AlgebraicClosure F) G
  omega

/-- Over every field, a straight-line program for the multiplication of the group algebra of a
finite group `G` needs at least `2 |G| - k(G)` products. -/
theorem two_mul_card_sub_le_multiplicativeComplexity_monoidAlgebra :
    2 * Nat.card G - Nat.card (ConjClasses G) ≤
      multiplicativeComplexity (bilinearPolynomials (LinearMap.mul F (MonoidAlgebra F G))) := by
  rw [multiplicativeComplexity_bilinearPolynomials_eq_quadraticComplexity]
  exact two_mul_card_sub_le_quadraticComplexity_monoidAlgebra F G

end GroupAlgebra

end OpenTanuki
