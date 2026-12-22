import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Hilbert functions of homogeneous polynomial quotients. Cutting by a homogeneous
nonzerodivisor subtracts a shifted Hilbert function. A constant eventual Hilbert function then
gives the dimension of the quotient by such a cut. -/

namespace OpenTanuki

open MvPolynomial Finset

variable {F σ : Type*} [Field F]

local notation "P" => MvPolynomial σ F
local notation "H" => homogeneousSubmodule σ F

attribute [local instance] MvPolynomial.gradedAlgebra

theorem homogeneousComponent_mul_of_isHomogeneous {p q : P} {d k : ℕ}
    (hp : p.IsHomogeneous k) :
    homogeneousComponent d (p * q) = if k ≤ d then p * homogeneousComponent (d - k) q else 0 := by
  simpa only [DirectSum.decompose, Equiv.coe_fn_mk, decomposition.decompose'_apply] using
    DirectSum.coe_decompose_mul_of_left_mem H (b := q) d hp

/-- The image of the degree-`k` polynomials in a polynomial quotient. -/
noncomputable def quotientDegreePiece (I : Ideal P) (k : ℕ) : Submodule F (P ⧸ I) :=
  (H k).map (Ideal.Quotient.mkₐ F I).toLinearMap

/-- The dimension of the degree-`k` piece of a polynomial quotient. -/
noncomputable def hilbertFunction (I : Ideal P) (k : ℕ) : ℕ :=
  Module.finrank F (quotientDegreePiece I k)

theorem mem_quotientDegreePiece_iff {I : Ideal P} {k : ℕ} {x : P ⧸ I} :
    x ∈ quotientDegreePiece I k ↔
      ∃ p : P, p.IsHomogeneous k ∧ Ideal.Quotient.mk I p = x :=
  Submodule.mem_map

instance [Finite σ] (k : ℕ) : Module.Finite F (H k) :=
  Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg σ F k)

instance [Finite σ] (I : Ideal P) (k : ℕ) : Module.Finite F (quotientDegreePiece I k) :=
  Module.Finite.map _ _

private noncomputable def quotientProjection {I J : Ideal P} (h : I ≤ J) :
    P ⧸ I →ₐ[F] P ⧸ J :=
  Ideal.quotientMapₐ J (AlgHom.id F P) h

private theorem quotientProjection_mk {I J : Ideal P} (h : I ≤ J) (p : P) :
    quotientProjection h (Ideal.Quotient.mk I p) = Ideal.Quotient.mk J p :=
  rfl

/-- A further quotient of a finite-dimensional algebra has no greater dimension. -/
theorem finrank_idealQuotient_le {I J : Ideal P} [Module.Finite F (P ⧸ I)] (h : I ≤ J) :
    Module.finrank F (P ⧸ J) ≤ Module.finrank F (P ⧸ I) :=
  LinearMap.finrank_le_finrank_of_surjective (f := (quotientProjection h).toLinearMap) fun x => by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨Ideal.Quotient.mk I p, quotientProjection_mk h p⟩

private noncomputable def quotientPieceProjection {I J : Ideal P} (h : I ≤ J) (k : ℕ) :
    quotientDegreePiece I k →ₗ[F] quotientDegreePiece J k :=
  ((quotientProjection h).toLinearMap.domRestrict _).codRestrict _ fun x => by
    obtain ⟨p, hp, hpx⟩ := mem_quotientDegreePiece_iff.mp x.property
    exact mem_quotientDegreePiece_iff.mpr ⟨p, hp, by
      rw [LinearMap.domRestrict_apply, AlgHom.toLinearMap_apply, ← hpx, quotientProjection_mk]⟩

private theorem quotientPieceProjection_surjective {I J : Ideal P} (h : I ≤ J) (k : ℕ) :
    Function.Surjective (quotientPieceProjection h k) := by
  intro y
  obtain ⟨p, hp, hpy⟩ := mem_quotientDegreePiece_iff.mp y.property
  refine ⟨⟨Ideal.Quotient.mk I p, mem_quotientDegreePiece_iff.mpr ⟨p, hp, rfl⟩⟩, ?_⟩
  apply Subtype.ext
  exact (quotientProjection_mk h p).trans hpy

private noncomputable def quotientPieceMul (I : Ideal P) {g : P} {d k : ℕ}
    (hg : g.IsHomogeneous d) :
    quotientDegreePiece I k →ₗ[F] quotientDegreePiece I (d + k) :=
  ((LinearMap.mulLeft F (Ideal.Quotient.mk I g)).domRestrict _).codRestrict _ fun x => by
    obtain ⟨p, hp, hpx⟩ := mem_quotientDegreePiece_iff.mp x.property
    exact mem_quotientDegreePiece_iff.mpr ⟨g * p, hg.mul hp, by
      rw [LinearMap.domRestrict_apply, LinearMap.mulLeft_apply, ← hpx, map_mul]⟩

private theorem quotientPieceMul_val (I : Ideal P) {g : P} {d k : ℕ} (hg : g.IsHomogeneous d)
    (x : quotientDegreePiece I k) :
    (quotientPieceMul I hg x : P ⧸ I) = Ideal.Quotient.mk I g * (x : P ⧸ I) := rfl

private theorem ker_quotientPieceProjection_cut {I : Ideal P} (hI : I.IsHomogeneous H)
    {g : P} {d k : ℕ} (hg : g.IsHomogeneous d) :
    (quotientPieceProjection (I := I) (J := Ideal.span {g} ⊔ I) le_sup_right
      (d + k)).ker = (quotientPieceMul I (k := k) hg).range := by
  ext x
  obtain ⟨p, hp, hpx⟩ := mem_quotientDegreePiece_iff.mp x.property
  have hx : (quotientPieceProjection (I := I) (J := Ideal.span {g} ⊔ I) le_sup_right
      (d + k) x : P ⧸ (Ideal.span {g} ⊔ I)) = Ideal.Quotient.mk _ p := by
    change quotientProjection le_sup_right (x : P ⧸ I) = _
    rw [← hpx, quotientProjection_mk]
  rw [LinearMap.mem_ker, ← Subtype.coe_inj, hx]
  change Ideal.Quotient.mk (Ideal.span {g} ⊔ I) p = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton_sup, LinearMap.mem_range]
  constructor
  · rintro ⟨a, b, hb, hab⟩
    have heq := congrArg (fun z : P => homogeneousComponent (d + k) z) hab
    have hd : d ≤ d + k := Nat.le_add_right _ _
    rw [map_add, mul_comm a g, homogeneousComponent_mul_of_isHomogeneous hg,
      homogeneousComponent_eq_self hp] at heq
    simp only [hd, ↓reduceIte, Nat.add_sub_cancel_left] at heq
    refine ⟨⟨Ideal.Quotient.mk I (homogeneousComponent k a), mem_quotientDegreePiece_iff.mpr
      ⟨_, homogeneousComponent_isHomogeneous _ _, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    rw [quotientPieceMul_val, ← hpx, ← heq, map_add, map_mul,
      Ideal.Quotient.eq_zero_iff_mem.mpr (homogeneousComponent_mem_of_mem hI hb _), add_zero]
  · rintro ⟨y, hy⟩
    obtain ⟨a, _, hay⟩ := mem_quotientDegreePiece_iff.mp y.property
    have heq : Ideal.Quotient.mk I (a * g) = Ideal.Quotient.mk I p := by
      rw [mul_comm a g, map_mul, hay, ← quotientPieceMul_val I hg, hy, hpx]
    have hsub : p - a * g ∈ I := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_sub, heq, sub_self]
    exact ⟨a, p - a * g, hsub, by ring⟩

variable [Finite σ]

/-- In degree at least `d`, a regular hypersurface of degree `d` removes the contribution of
the degree shifted down by `d`. -/
theorem hilbertFunction_cut_add {I : Ideal P} (hI : I.IsHomogeneous H)
    {g : P} {d : ℕ} (hg : g.IsHomogeneous d)
    (hreg : IsLeftRegular (Ideal.Quotient.mk I g)) (k : ℕ) :
    hilbertFunction (Ideal.span {g} ⊔ I) (d + k) + hilbertFunction I k =
      hilbertFunction I (d + k) := by
  let φ := quotientPieceProjection (I := I) (J := Ideal.span {g} ⊔ I) le_sup_right (d + k)
  have hφ := φ.finrank_range_add_finrank_ker
  have hr : LinearMap.range φ = ⊤ :=
    LinearMap.range_eq_top.mpr (quotientPieceProjection_surjective _ _)
  have hker : LinearMap.ker φ = (quotientPieceMul I hg).range :=
    ker_quotientPieceProjection_cut hI hg
  have hinj : Function.Injective (quotientPieceMul I (k := k) hg) := by
    intro x y hxy
    apply Subtype.ext
    exact hreg (congrArg Subtype.val hxy)
  rw [hr, finrank_top, hker, ← (LinearEquiv.ofInjective _ hinj).finrank_eq] at hφ
  exact hφ

omit [Finite σ] in
/-- A hypersurface cut does not change pieces of smaller degree. -/
theorem hilbertFunction_cut_of_lt {I : Ideal P} (hI : I.IsHomogeneous H)
    {g : P} {d k : ℕ} (hg : g.IsHomogeneous d) (hk : k < d) :
    hilbertFunction (Ideal.span {g} ⊔ I) k = hilbertFunction I k := by
  let φ := quotientPieceProjection (I := I) (J := Ideal.span {g} ⊔ I) le_sup_right k
  have hker : LinearMap.ker φ = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    obtain ⟨p, hp, hpx⟩ := mem_quotientDegreePiece_iff.mp x.property
    have hφ : (φ x : P ⧸ (Ideal.span {g} ⊔ I)) = Ideal.Quotient.mk _ p := by
      change quotientProjection le_sup_right (x : P ⧸ I) = _
      rw [← hpx, quotientProjection_mk]
    have heq : Ideal.Quotient.mk (Ideal.span {g} ⊔ I) p = 0 := by
      rw [← hφ, LinearMap.mem_ker.mp hx]
      rfl
    obtain ⟨a, b, hb, hab⟩ := Ideal.mem_span_singleton_sup.mp
      (Ideal.Quotient.eq_zero_iff_mem.mp heq)
    have heq := congrArg (fun z : P => homogeneousComponent k z) hab
    rw [map_add, mul_comm a g, homogeneousComponent_mul_of_isHomogeneous hg,
      homogeneousComponent_eq_self hp] at heq
    simp only [not_le.mpr hk, ↓reduceIte, zero_add] at heq
    have hpI : p ∈ I := heq ▸ homogeneousComponent_mem_of_mem hI hb k
    apply (Submodule.mem_bot F).mpr
    apply Subtype.ext
    rw [← hpx, Ideal.Quotient.eq_zero_iff_mem.mpr hpI]
    rfl
  exact (LinearEquiv.ofBijective φ ⟨LinearMap.ker_eq_bot.mp hker,
    quotientPieceProjection_surjective _ _⟩).finrank_eq.symm

private noncomputable def quotientPiecesEquiv {I : Ideal P} (hI : I.IsHomogeneous H)
    (N : ℕ) (hN : ∀ k ≥ N, hilbertFunction I k = 0) :
    (∀ i : Fin N, quotientDegreePiece I i.val) ≃ₗ[F] P ⧸ I := by
  classical
  let B := fun i : Fin N => (quotientDegreePiece I i.val : Type _)
  let sumPieces : (∀ i : Fin N, B i) →ₗ[F] P ⧸ I :=
    LinearMap.lsum F B F fun i => (quotientDegreePiece I i.val).subtype
  have hs (x : ∀ i : Fin N, B i) : sumPieces x = ∑ i : Fin N, ((x i : B i) : P ⧸ I) := by
    simp only [sumPieces, LinearMap.lsum_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply]
    rfl
  refine LinearEquiv.ofBijective sumPieces ⟨(LinearMap.ker_eq_bot).mp ?_, ?_⟩
  · apply le_antisymm _ bot_le
    intro x hx
    change sumPieces x = 0 at hx
    choose p hp hpx using fun i : Fin N => mem_quotientDegreePiece_iff.mp (x i).property
    have hpI : ∑ i : Fin N, p i ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by
      rw [hs] at hx
      rw [map_sum]
      exact (sum_congr rfl fun i _ => hpx i).trans hx)
    apply (Submodule.mem_bot F).mpr
    funext i
    have hi : homogeneousComponent i.val (∑ j : Fin N, p j) = p i := by
      rw [map_sum, sum_eq_single i]
      · exact homogeneousComponent_eq_self (hp i)
      · intro j _ hji
        rw [homogeneousComponent_of_mem (hp j)]
        simp only [show (i : ℕ) ≠ (j : ℕ) from fun h => hji (Fin.ext h).symm, ↓reduceIte]
      · exact fun hi => (hi (mem_univ i)).elim
    have hpi : p i ∈ I := hi ▸ homogeneousComponent_mem_of_mem hI hpI i.val
    apply Subtype.ext
    rw [← hpx i, Ideal.Quotient.eq_zero_iff_mem.mpr hpi]
    rfl
  · intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    let x : ∀ i : Fin N, B i := fun i =>
      ⟨Ideal.Quotient.mk I (homogeneousComponent i.val p),
        mem_quotientDegreePiece_iff.mpr ⟨_, homogeneousComponent_isHomogeneous _ _, rfl⟩⟩
    refine ⟨x, ?_⟩
    rw [hs]
    change (∑ i : Fin N, Ideal.Quotient.mk I (homogeneousComponent i.val p)) = _
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => Ideal.Quotient.mk I (homogeneousComponent i p))]
    let M := max N (p.totalDegree + 1)
    have hsmall : range N ⊆ range M := range_mono (le_max_left _ _)
    have hlarge : range (p.totalDegree + 1) ⊆ range M := range_mono (le_max_right _ _)
    calc
      _ = ∑ i ∈ range M, Ideal.Quotient.mk I (homogeneousComponent i p) := by
        apply sum_subset hsmall
        intro i _ hi
        have hbot := Submodule.finrank_eq_zero.mp (hN i (Nat.le_of_not_gt (fun h => hi (mem_range.mpr h))))
        have hm : Ideal.Quotient.mk I (homogeneousComponent i p) ∈ quotientDegreePiece I i :=
          mem_quotientDegreePiece_iff.mpr ⟨_, homogeneousComponent_isHomogeneous _ _, rfl⟩
        rwa [hbot, Submodule.mem_bot] at hm
      _ = ∑ i ∈ range (p.totalDegree + 1), Ideal.Quotient.mk I (homogeneousComponent i p) := by
        symm
        apply sum_subset hlarge
        intro i _ hi
        rw [homogeneousComponent_eq_zero i p (by
          exact Nat.lt_of_succ_le (Nat.le_of_not_gt (fun h => hi (mem_range.mpr h)))), map_zero]
      _ = _ := by rw [← map_sum, sum_homogeneousComponent]

/-- A homogeneous quotient with eventually zero Hilbert function is finite-dimensional. -/
theorem finite_quotient_of_hilbertFunction_zero {I : Ideal P} (hI : I.IsHomogeneous H)
    (N : ℕ) (hN : ∀ k ≥ N, hilbertFunction I k = 0) :
    Module.Finite F (P ⧸ I) :=
  Module.Finite.of_surjective (quotientPiecesEquiv hI N hN).toLinearMap
    (quotientPiecesEquiv hI N hN).surjective

/-- The dimension of a homogeneous quotient is the sum of its nonzero graded dimensions when its
Hilbert function vanishes from degree `N` onward. -/
theorem finrank_quotient_eq_sum_hilbertFunction {I : Ideal P} (hI : I.IsHomogeneous H)
    (N : ℕ) (hN : ∀ k ≥ N, hilbertFunction I k = 0) :
    Module.finrank F (P ⧸ I) = ∑ k ∈ range N, hilbertFunction I k := by
  rw [← (quotientPiecesEquiv hI N hN).finrank_eq, Module.finrank_pi_fintype]
  exact Fin.sum_univ_eq_sum_range (fun k : ℕ => hilbertFunction I k) _

/-- A finite projective scheme of length `s` cut by a regular homogeneous element of degree
`d` has quotient of dimension `d * s`. -/
theorem finrank_quotient_cut {I : Ideal P} (hI : I.IsHomogeneous H)
    {g : P} {d s N : ℕ} (hg : g.IsHomogeneous d)
    (hreg : IsLeftRegular (Ideal.Quotient.mk I g)) (hN : ∀ k ≥ N, hilbertFunction I k = s) :
    Module.Finite F (P ⧸ (Ideal.span {g} ⊔ I)) ∧
      Module.finrank F (P ⧸ (Ideal.span {g} ⊔ I)) = d * s := by
  let J := Ideal.span {g} ⊔ I
  have hJ : J.IsHomogeneous H := by
    exact (Ideal.homogeneous_span _ _ (by simpa using ⟨d, hg⟩ : ∀ x ∈ ({g} : Set P),
      SetLike.IsHomogeneousElem H x)).sup hI
  have hzero : ∀ k ≥ d + N, hilbertFunction J k = 0 := by
    intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = d + j := ⟨k - d, by omega⟩
    have h := hilbertFunction_cut_add hI hg hreg j
    change hilbertFunction J (d + j) + hilbertFunction I j = _ at h
    rw [hN j (by omega), hN (d + j) (by omega)] at h
    omega
  refine ⟨finite_quotient_of_hilbertFunction_zero hJ _ hzero, ?_⟩
  rw [finrank_quotient_eq_sum_hilbertFunction hJ _ hzero]
  have h₁ : (∑ k ∈ range (d + N), hilbertFunction J k) +
      (∑ k ∈ range N, hilbertFunction I k) =
      ∑ k ∈ range (d + N), hilbertFunction I k := by
    have hlo : (∑ k ∈ range d, hilbertFunction J k) = ∑ k ∈ range d, hilbertFunction I k :=
      sum_congr rfl fun _ hk => hilbertFunction_cut_of_lt hI hg (mem_range.mp hk)
    have hhi : (∑ k ∈ range N, (hilbertFunction J (d + k) + hilbertFunction I k)) =
        ∑ k ∈ range N, hilbertFunction I (d + k) :=
      sum_congr rfl fun k _ => hilbertFunction_cut_add hI hg hreg k
    rw [sum_range_add, sum_range_add, hlo, add_assoc, ← sum_add_distrib, hhi]
  have h₂ : (∑ k ∈ range (d + N), hilbertFunction I k) =
      (∑ k ∈ range N, hilbertFunction I k) + d * s := by
    rw [add_comm d N, sum_range_add]
    congr 1
    simp only [hN _ (Nat.le_add_right N _), sum_const, card_range, Nat.nsmul_eq_mul]
  omega

end OpenTanuki
