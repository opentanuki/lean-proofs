import Catalogue.Properties.Support.UnprovedFoundations
import Mathlib.RingTheory.Localization.Away.Basic

/-! Integral domains from charts, and the integral coordinate rings of affine extensions.

* `isDomain_of_charts`: a commutative ring `A` is an integral domain when elements `f_k` generating
  the unit ideal come with homomorphisms `φ_k` to integral domains whose kernels consist of
  elements killed by powers of `f_k`, and the relation "`f_l^N f_k ≠ 0` for every `N`" connects
  every index to a fixed one. Geometrically, the basic open sets `D(f_k)` cover the spectrum,
  each is irreducible, and they are linked by nonempty overlaps.
* `exists_pow_mul_eq_zero_of_localRetraction`: for an affine matrix group `G`, a point `g` over an
  algebra `B` and a homomorphism `ψ` from `B` to the localization `R[G]_f` that sends `g` to the
  universal point give the kernel condition of a chart: every element of `R[G]` vanishing at `g` is
  killed by a power of `f`.
* `isDomain_affine`: the coordinate ring of the affine extension `G ⋉ Rⁿ` of a matrix group `G`
  with an integral coordinate ring is an integral domain, a polynomial ring over `R[G]`. -/

namespace Catalogue.Properties.DomainOfCharts

open OpenTanuki.AlgebraicGroups Matrix MvPolynomial

universe u

/-! ### Gluing integral charts -/

section Glue

variable {A : Type*} [CommRing A] {ι : Type*}

/-- Let `A` be a commutative ring, let `a ∈ A`, and let `f_k`, `k ∈ ι`, generate the unit ideal of
`A`. If every `f_k` has a power that kills `a`, then `a = 0`. -/
theorem eq_zero_of_forall_pow_mul_eq_zero (f : ι → A) (hspan : Ideal.span (Set.range f) = ⊤)
    {a : A} (h : ∀ k, ∃ N : ℕ, f k ^ N * a = 0) : a = 0 := by
  let I : Ideal A := (Submodule.span A {a}).annihilator
  have hle : Ideal.span (Set.range f) ≤ I.radical := by
    rw [Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    obtain ⟨N, hN⟩ := h k
    exact ⟨N, (Submodule.mem_annihilator_span_singleton _ _).mpr hN⟩
  rw [hspan, top_le_iff, Ideal.radical_eq_top] at hle
  have h1 : (1 : A) ∈ I := hle ▸ Submodule.mem_top
  simpa using (Submodule.mem_annihilator_span_singleton _ _).mp h1

/-- Let `A` be a commutative ring and let `f_k`, `k ∈ ι`, generate the unit ideal of `A`. For each
`k`, let `φ_k : A → B_k` be a homomorphism to an integral domain such that every element of its
kernel is killed by a power of `f_k`. Let `k₀ ∈ ι`, and suppose that every set `K` of indices that
contains `k₀`, and contains `l` whenever it contains an index `k` with `f_l^N f_k ≠ 0` for every
`N`, is all of `ι`. Then `A` is an integral domain. -/
theorem isDomain_of_charts (f : ι → A) (hspan : Ideal.span (Set.range f) = ⊤)
    (B : ι → Type*) [∀ k, CommRing (B k)] [∀ k, IsDomain (B k)] (φ : ∀ k, A →+* B k)
    (hker : ∀ k a, φ k a = 0 → ∃ N : ℕ, f k ^ N * a = 0) (k₀ : ι)
    (hconn : ∀ K : Set ι, k₀ ∈ K →
      (∀ k l, (∀ N : ℕ, f l ^ N * f k ≠ 0) → k ∈ K → l ∈ K) → ∀ l, l ∈ K) :
    IsDomain A := by
  have : Nontrivial A := (φ k₀).domain_nontrivial
  have key : ∀ a, φ k₀ a = 0 → a = 0 := by
    intro a ha
    have hall := hconn {k | φ k a = 0} ha (by
      intro k l hkl hk
      obtain ⟨N, hN⟩ := hker k a hk
      have hfk : φ l (f k) ≠ 0 := fun h0 => by
        obtain ⟨M, hM⟩ := hker l (f k) h0
        exact hkl M hM
      have h0 := congrArg (φ l) hN
      rw [map_mul, map_pow, map_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero N hfk))
    exact eq_zero_of_forall_pow_mul_eq_zero f hspan fun k => hker k a (hall k)
  have : NoZeroDivisors A := ⟨fun {a b} hab => by
    have h := congrArg (φ k₀) hab
    rw [map_mul, map_zero] at h
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl (key a h)
    · exact Or.inr (key b h)⟩
  exact NoZeroDivisors.to_isDomain A

end Glue

/-! ### Charts of matrix groups -/

section Charts

variable {R : Type u} [CommRing R] {n : ℕ}

/-- Let `G` be an affine matrix group over `R`, let `f` be an element of its coordinate ring, let
`g` be a point of `G` over an `R`-algebra `B`, and let `ψ : B → R[G]_f` be a homomorphism of
`R`-algebras that sends the entries of `g` to the images of the entries of the universal point. Then
every element of `R[G]` that vanishes at `g` is killed by a power of `f`, since `ψ` composed with
the evaluation at `g` is the localization map. -/
theorem exists_pow_mul_eq_zero_of_localRetraction (G : MatrixAlgGroup.{u, u} R n)
    (f : G.coordinateRing) {B : Type u} [CommRing B] [Algebra R B] (g : G.points B)
    (ψ : B →ₐ[R] Localization.Away f)
    (hψ : ψ.toRingHom.mapMatrix (g : GL (Fin n) B).val =
      (algebraMap G.coordinateRing (Localization.Away f)).mapMatrix (universalMatrix G))
    (a : G.coordinateRing) (ha : G.evalPoint g a = 0) : ∃ N : ℕ, f ^ N * a = 0 := by
  set L := Localization.Away f
  have hdet : ψ (g : GL (Fin n) B).val.det =
      algebraMap G.coordinateRing L (universalMatrix G).det := by
    rw [RingHom.map_det, ← hψ, ← RingHom.map_det]
    rfl
  have hcomp : ψ.comp (G.evalPoint g) = IsScalarTower.toAlgHom R G.coordinateRing L := by
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro k
    change ψ (G.evalPoint g (algGroupCoord G k)) = algebraMap G.coordinateRing L (algGroupCoord G k)
    rw [evalPoint_algGroupCoord]
    refine Fin.lastCases ?_ (fun l => ?_) k
    · rw [MatrixAlgGroup.coordinates_last]
      have h1 : ψ (↑((g : GL (Fin n) B).det⁻¹) : B) * ψ (g : GL (Fin n) B).val.det = 1 := by
        rw [← map_mul, ← GeneralLinearGroup.val_det_apply, ← Units.val_mul, inv_mul_cancel,
          Units.val_one, map_one]
      rw [hdet] at h1
      have h2 : algebraMap G.coordinateRing L (universalMatrix G).det *
          algebraMap G.coordinateRing L (algGroupCoord G (Fin.last (n * n))) = 1 := by
        rw [← map_mul, det_universalMatrix_mul_coord_last, map_one]
      calc ψ (↑((g : GL (Fin n) B).det⁻¹) : B)
          = ψ (↑((g : GL (Fin n) B).det⁻¹) : B) *
              (algebraMap G.coordinateRing L (universalMatrix G).det *
                algebraMap G.coordinateRing L (algGroupCoord G (Fin.last (n * n)))) := by
            rw [h2, mul_one]
        _ = algebraMap G.coordinateRing L (algGroupCoord G (Fin.last (n * n))) := by
            rw [← mul_assoc, h1, one_mul]
    · rw [MatrixAlgGroup.coordinates_castSucc]
      have := congrFun (congrFun hψ (finProdFinEquiv.symm l).1) (finProdFinEquiv.symm l).2
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, universalMatrix, Matrix.of_apply, Prod.mk.eta,
        Equiv.apply_symm_apply] at this
      exact this
  have hloc : algebraMap G.coordinateRing L a = 0 := by
    have := AlgHom.congr_fun hcomp a
    rw [AlgHom.comp_apply, ha, map_zero, IsScalarTower.coe_toAlgHom'] at this
    exact this.symm
  obtain ⟨⟨m, N, rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers f) L a).mp hloc
  exact ⟨N, hm⟩

end Charts

/-! ### Affine extensions -/

section Affine

variable {R : Type u} [CommRing R] {n : ℕ}

/-- Let `G` be an affine matrix group over `R` whose coordinate ring is an integral domain. Then the
coordinate ring of its affine extension, whose points are the matrices `[[A, v], [0, 1]]` with `A`
a point of `G`, is an integral domain: it is the polynomial ring over `R[G]` in the entries of
`v`. -/
theorem isDomain_affine (G : MatrixAlgGroup.{u, u} R n) [IsDomain G.coordinateRing] :
    IsDomain G.affine.coordinateRing := by
  let h : G.points (MvPolynomial (Fin n) G.coordinateRing) :=
    G.pointMap (IsScalarTower.toAlgHom R G.coordinateRing (MvPolynomial (Fin n) G.coordinateRing))
      (universalPoint G)
  have hg : affineGL (h : GL (Fin n) (MvPolynomial (Fin n) G.coordinateRing)) (fun i => X i) ∈
      G.affine.points (MvPolynomial (Fin n) G.coordinateRing) :=
    affineGL_mem G h.property _
  have hU : ((universalPoint G.affine : G.affine.points G.affine.coordinateRing) :
      GL (Fin (n + 1)) G.affine.coordinateRing) ∈
        MatrixAlgGroup.affineSubgroup (G.points G.affine.coordinateRing) := by
    rw [← MatrixAlgGroup.points_affine]
    exact (universalPoint G.affine).property
  obtain ⟨h', hh', v', hv'⟩ := hU
  simp only [universalPoint_val] at hv'
  let φ : G.coordinateRing →ₐ[R] G.affine.coordinateRing := G.evalPoint ⟨h', hh'⟩
  let ψ : MvPolynomial (Fin n) G.coordinateRing →ₐ[R] G.affine.coordinateRing :=
    { MvPolynomial.eval₂Hom φ.toRingHom v' with
      commutes' := fun r => by
        show eval₂ φ.toRingHom v' (C (algebraMap R G.coordinateRing r)) = _
        rw [eval₂_C]
        exact φ.commutes r }
  have hψC : ∀ x : G.coordinateRing, ψ (MvPolynomial.C x) = φ x := fun x =>
    MvPolynomial.eval₂_C _ _ _
  have hψX : ∀ i, ψ (X i) = v' i := fun i => MvPolynomial.eval₂_X _ _ _
  refine isDomain_of_retraction G.affine ⟨_, hg⟩ ψ ?_
  ext i j
  change ψ (MatrixAlgGroup.affineMatrix (h : GL (Fin n) (MvPolynomial (Fin n) G.coordinateRing)).val
    (fun i => X i) i j) = _
  rw [hv']
  induction i using Fin.lastCases with
  | last => induction j using Fin.lastCases <;> simp
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      simp only [MatrixAlgGroup.affineMatrix_castSucc_last]
      exact hψX i
    | cast j =>
      simp only [MatrixAlgGroup.affineMatrix_castSucc_castSucc]
      change ψ (C (universalMatrix G i j)) = _
      rw [hψC]
      exact congrFun (congrFun
        (evalPoint_universalMatrix G (S := G.affine.coordinateRing) ⟨h', hh'⟩) i) j

end Affine

end Catalogue.Properties.DomainOfCharts
