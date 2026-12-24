import OpenTanuki.RepresentationTheory.CondonShortley
import OpenTanuki.RepresentationTheory.SO3Decomposition
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RepresentationTheory.Irreducible

/-! Helpers for the properties of the representations of SO(3) and SU(2) (records O001050 and
O001051).

* `isIrreducible_of_lie`: a representation of a group on a module that is irreducible for a Lie
  algebra is irreducible when every subspace invariant under the group is invariant under the Lie
  algebra.
* `SO3Rep.isIrreducible_of_charZero`: the harmonic polynomials of degree `l` form an irreducible
  so(3) module over every field `K` of characteristic zero. The framework proves this when `K`
  contains a square root of `-1`; here the coefficients are mapped into the algebraic closure `L`
  of `K` (`SO3Rep.mapRep`), the `L`-span of the image of a nonzero invariant subspace `N` is
  invariant over `L`, hence everything, and its dimension over `L` is at most that of `N`
  over `K`.
* `SO3Rep.bijective_cgSum_of_charZero`: the Clebsch-Gordan tensors give the decomposition
  `V_l ⊗ V_m ≅ ⊕ V_k` over every field of characteristic zero, by the same base change.
* `SU2Rep.lie_mem_of_forall_slRepresentation_mem`: a subspace of binary forms invariant under
  `SL(2, K)` is an sl₂ submodule, through the curves `1 + tE` and `1 + tF` of unipotent matrices.
-/

namespace Catalogue.Properties.Representations

open OpenTanuki OpenTanuki.RepresentationTheory MvPolynomial Module LieAlgebra.Orthogonal
open LieAlgebra.SpecialLinear
open scoped Matrix TensorProduct DirectSum

attribute [local instance 100] LieRing.ofAssociativeRing

section Irreducible

variable {k G L V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V] [LieRing L]
  [LieAlgebra k L] [LieRingModule L V] [LieModule k L V]

omit [LieAlgebra k L] [LieModule k L V] in
/-- A representation `ρ` of a monoid `G` on `V` is irreducible when `V` is an irreducible module of
a Lie algebra `L` and every subspace invariant under `ρ` is invariant under `L`. -/
theorem isIrreducible_of_lie (ρ : Representation k G V) [LieModule.IsIrreducible k L V]
    (h : ∀ W : Submodule k V, (∀ g : G, ∀ v ∈ W, ρ g v ∈ W) → ∀ (x : L), ∀ v ∈ W, ⁅x, v⁆ ∈ W) :
    Representation.IsIrreducible ρ := by
  have hnt : Nontrivial V := LieModule.nontrivial_of_isIrreducible k L V
  refine { exists_pair_ne := ⟨⊥, ⊤, fun h0 => ?_⟩, eq_bot_or_eq_top := fun W => ?_ }
  · have h1 := congrArg Subrepresentation.toSubmodule h0
    exact bot_ne_top h1
  · let N : LieSubmodule k L V :=
      { W.toSubmodule with
        lie_mem := fun {x v} hv => h W.toSubmodule (fun g v hv => W.apply_mem_toSubmodule g hv) x v hv }
    rcases IsSimpleOrder.eq_bot_or_eq_top N with hN | hN
    · left
      apply Subrepresentation.ext
      have h1 := congrArg LieSubmodule.toSubmodule hN
      exact h1
    · right
      apply Subrepresentation.ext
      have h1 := congrArg LieSubmodule.toSubmodule hN
      exact h1

end Irreducible

namespace So3

section BaseChange

variable {K L : Type*} [Field K] [Field L] (f : K →+* L)

/-- Mapping the coefficients along a ring homomorphism commutes with the Laplacian. -/
theorem laplacian_map (p : MvPolynomial (Fin 3) K) :
    laplacian (map f p) = map f (laplacian p) := by
  simp only [laplacian_apply, pderiv_map, map_sum]

/-- Mapping the coefficients along a ring homomorphism sends harmonic polynomials of degree `l`
to harmonic polynomials of degree `l`. -/
theorem map_mem_harmonicSubmodule {l : ℕ} {p : MvPolynomial (Fin 3) K}
    (hp : p ∈ harmonicSubmodule K l) : map f p ∈ harmonicSubmodule L l :=
  ⟨hp.1.map f, by
    change laplacian (map f p) = 0
    rw [laplacian_map, (show laplacian p = 0 from hp.2), map_zero]⟩

/-- The harmonic polynomial with the coefficients of `p` mapped along `f`. -/
noncomputable def mapRep {l : ℕ} (p : SO3Rep K l) : SO3Rep L l :=
  ⟨map f p, map_mem_harmonicSubmodule f p.property⟩

@[simp] theorem coe_mapRep {l : ℕ} (p : SO3Rep K l) :
    (mapRep f p : MvPolynomial (Fin 3) L) = map f p := rfl

theorem mapRep_add {l : ℕ} (p q : SO3Rep K l) : mapRep f (p + q) = mapRep f p + mapRep f q :=
  Subtype.ext (by simp)

theorem mapRep_smul {l : ℕ} (c : K) (p : SO3Rep K l) : mapRep f (c • p) = f c • mapRep f p :=
  Subtype.ext (by simp [smul_eq_C_mul])

theorem mapRep_injective {l : ℕ} : Function.Injective (mapRep f (l := l)) := fun _ _ h =>
  Subtype.ext (map_injective f f.injective (congrArg Subtype.val h))

/-- The vector field of a matrix commutes with mapping the coefficients. -/
theorem vectorField_map (A : Matrix (Fin 3) (Fin 3) K) (p : MvPolynomial (Fin 3) K) :
    vectorField (A.map f) (map f p) = map f (vectorField A p) := by
  simp only [vectorField_apply, map_sum, map_mul, map_C, map_X, pderiv_map, Matrix.map_apply]

/-- The generator of rotations about the `x`-axis, `L₁ = E₃₂ - E₂₃`. -/
def gen₁ (R : Type*) [CommRing R] : Matrix (Fin 3) (Fin 3) R := !![0, 0, 0; 0, 0, -1; 0, 1, 0]

/-- The generator of rotations about the `y`-axis, `L₂ = E₁₃ - E₃₁`. -/
def gen₂ (R : Type*) [CommRing R] : Matrix (Fin 3) (Fin 3) R := !![0, 0, 1; 0, 0, 0; -1, 0, 0]

/-- The generator of rotations about the `z`-axis, `L₃ = E₂₁ - E₁₂`. -/
def gen₃ (R : Type*) [CommRing R] : Matrix (Fin 3) (Fin 3) R := !![0, -1, 0; 1, 0, 0; 0, 0, 0]

theorem gen₁_map : (gen₁ K).map f = gen₁ L := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [gen₁]

theorem gen₂_map : (gen₂ K).map f = gen₂ L := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [gen₂]

theorem gen₃_map : (gen₃ K).map f = gen₃ L := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [gen₃]

theorem gen₁_transpose (R : Type*) [CommRing R] : (gen₁ R)ᵀ = -gen₁ R := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [gen₁]

theorem gen₂_transpose (R : Type*) [CommRing R] : (gen₂ R)ᵀ = -gen₂ R := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [gen₂]

theorem gen₃_transpose (R : Type*) [CommRing R] : (gen₃ R)ᵀ = -gen₃ R := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [gen₃]

/-- Every skew-symmetric `3 × 3` matrix over a field of characteristic zero is
`X₃₂ L₁ + X₁₃ L₂ + X₂₁ L₃`. -/
theorem eq_gen_of_transpose_eq_neg [CharZero L] {X : Matrix (Fin 3) (Fin 3) L} (hX : Xᵀ = -X) :
    X = X 2 1 • gen₁ L + X 0 2 • gen₂ L + X 1 0 • gen₃ L := by
  conv_lhs => rw [SO3Rep.eq_of_transpose_eq_neg hX]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [gen₁, gen₂, gen₃]

end BaseChange

section Descent

variable (K : Type*) [Field K] [CharZero K]

/-- The harmonic polynomials of degree `l` in three variables form a nonzero space. -/
theorem nontrivial (l : ℕ) : Nontrivial (SO3Rep K l) :=
  Module.nontrivial_of_finrank_pos (R := K) (by rw [SO3Rep.finrank_eq]; omega)

/-- The harmonic polynomials of degree `l` form an irreducible module of so(3) over every field of
characteristic zero. -/
theorem isIrreducible_of_charZero (l : ℕ) :
    LieModule.IsIrreducible K (so (Fin 3) K) (SO3Rep K l) := by
  let L := AlgebraicClosure K
  obtain ⟨i, hi⟩ := IsAlgClosed.isSquare (-1 : L)
  have hL : LieModule.IsIrreducible L (so (Fin 3) L) (SO3Rep L l) := SO3Rep.isIrreducible i hi.symm l
  let f := algebraMap K L
  have _ := nontrivial K l
  refine LieModule.IsIrreducible.mk fun N hN => ?_
  let P : Submodule L (SO3Rep L l) := Submodule.span L (mapRep f '' (N : Set (SO3Rep K l)))
  have hgen : ∀ (g : Matrix (Fin 3) (Fin 3) K) (hgK : gᵀ = -g) (hgL : (g.map f)ᵀ = -(g.map f)),
      ∀ v ∈ N, (⁅(⟨g.map f, (mem_so _ _ _).mpr hgL⟩ : so (Fin 3) L), mapRep f v⁆ : SO3Rep L l) =
        mapRep f ⁅(⟨g, (mem_so _ _ _).mpr hgK⟩ : so (Fin 3) K), v⁆ := by
    intro g _ _ v _
    apply Subtype.ext
    rw [OpenTanuki.RepresentationTheory.coe_lie, coe_mapRep, coe_mapRep,
      OpenTanuki.RepresentationTheory.coe_lie]
    exact vectorField_map f g v
  have hmem : ∀ (B : so (Fin 3) L), ∀ v ∈ N, ⁅B, mapRep f v⁆ ∈ P := by
    intro B v hv
    have hB : B = (B.val 2 1) • (⟨gen₁ L, (mem_so _ _ _).mpr (gen₁_transpose L)⟩ : so (Fin 3) L) +
        (B.val 0 2) • (⟨gen₂ L, (mem_so _ _ _).mpr (gen₂_transpose L)⟩ : so (Fin 3) L) +
        (B.val 1 0) • (⟨gen₃ L, (mem_so _ _ _).mpr (gen₃_transpose L)⟩ : so (Fin 3) L) :=
      Subtype.ext (eq_gen_of_transpose_eq_neg ((mem_so _ _ B.val).mp B.property))
    have e₁ := hgen (gen₁ K) (gen₁_transpose K) (by rw [gen₁_map]; exact gen₁_transpose L) v hv
    have e₂ := hgen (gen₂ K) (gen₂_transpose K) (by rw [gen₂_map]; exact gen₂_transpose L) v hv
    have e₃ := hgen (gen₃ K) (gen₃_transpose K) (by rw [gen₃_map]; exact gen₃_transpose L) v hv
    simp only [gen₁_map, gen₂_map, gen₃_map] at e₁ e₂ e₃
    rw [hB, add_lie, add_lie, smul_lie, smul_lie, smul_lie, e₁, e₂, e₃]
    refine P.add_mem (P.add_mem (P.smul_mem _ ?_) (P.smul_mem _ ?_)) (P.smul_mem _ ?_) <;>
      exact Submodule.subset_span ⟨_, N.lie_mem hv, rfl⟩
  let P' : LieSubmodule L (so (Fin 3) L) (SO3Rep L l) :=
    { P with
      lie_mem := fun {B w} hw => by
        change w ∈ P at hw
        change ⁅B, w⁆ ∈ P
        induction hw using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨v, hv, rfl⟩ := hx
          exact hmem B v hv
        | zero => rw [lie_zero]; exact P.zero_mem
        | add x y _ _ hx hy => rw [lie_add]; exact P.add_mem hx hy
        | smul c x _ hx => rw [lie_smul]; exact P.smul_mem c hx }
  rcases IsSimpleOrder.eq_bot_or_eq_top P' with h | h
  · exfalso
    apply hN
    rw [LieSubmodule.eq_bot_iff]
    intro v hv
    have hP : mapRep f v ∈ P' := Submodule.subset_span ⟨v, hv, rfl⟩
    rw [h, LieSubmodule.mem_bot] at hP
    apply mapRep_injective f
    rw [hP]
    exact Subtype.ext (by simp)
  · -- the span over `L` has dimension at most that of `N` over `K`
    let N₀ : Submodule K (SO3Rep K l) := N.toSubmodule
    have _ : Module.Free K N₀ := Module.Free.of_divisionRing K N₀
    let bN := Module.finBasis K N₀
    have hspan : P ≤ Submodule.span L (Set.range fun j => mapRep f (bN j : SO3Rep K l)) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨v, hv, rfl⟩
      have hv₀ : v ∈ N₀ := hv
      have hsum := bN.sum_repr ⟨v, hv₀⟩
      have hv' : v = ∑ j, bN.repr ⟨v, hv₀⟩ j • (bN j : SO3Rep K l) := by
        have h1 := congrArg Subtype.val hsum
        rw [Submodule.coe_sum] at h1
        simp only [Submodule.coe_smul] at h1
        exact h1.symm
      rw [hv']
      have hmap : ∀ (s : Finset (Fin (finrank K N₀))),
          mapRep f (∑ j ∈ s, bN.repr ⟨v, hv₀⟩ j • (bN j : SO3Rep K l)) =
            ∑ j ∈ s, f (bN.repr ⟨v, hv₀⟩ j) • mapRep f (bN j : SO3Rep K l) := by
        intro s
        induction s using Finset.induction_on with
        | empty => exact Subtype.ext (by simp)
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mapRep_add,
            mapRep_smul, ih]
      rw [hmap]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨j, rfl⟩)
    have hPtop : P = ⊤ := by
      have := congrArg LieSubmodule.toSubmodule h
      exact this
    have hle : 2 * l + 1 ≤ finrank K N₀ := by
      have h1 := Submodule.finrank_mono hspan
      rw [hPtop, finrank_top, SO3Rep.finrank_eq] at h1
      exact h1.trans ((finrank_range_le_card (R := L) _).trans (by simp))
    have hNtop : N.toSubmodule = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      exact le_antisymm (Submodule.finrank_le _) (by rw [SO3Rep.finrank_eq]; exact hle)
    exact (LieSubmodule.toSubmodule_eq_top N).mp hNtop

/-- Over every field of characteristic zero, the rational Clebsch-Gordan tensors assemble into an
injective map from `V_l ⊗ V_m` into the direct sum of the `V_(l+m-r)`. -/
theorem injective_cgSum_of_charZero (l m : ℕ) : Function.Injective (SO3Rep.cgSum K l m) := by
  let L := AlgebraicClosure K
  obtain ⟨i, hi⟩ := IsAlgClosed.isSquare (-1 : L)
  have hC := (SO3Rep.bijective_cgSum_of_mul_self (K := L) i hi.symm l m).1
  let f := algebraMap K L
  let b := (SO3Rep.basis K l).tensorProduct (SO3Rep.basis K m)
  let bC := (SO3Rep.basis L l).tensorProduct (SO3Rep.basis L m)
  suffices h0 : ∀ t, SO3Rep.cgSum K l m t = 0 → t = 0 by
    intro t₁ t₂ h
    exact sub_eq_zero.mp (h0 _ (by rw [map_sub, h, sub_self]))
  intro t ht
  have hc : ∀ (r : Fin (2 * min l m + 1)) o,
      ∑ p, b.repr t p * SO3Rep.castTensor K (clebschGordan l m (l + m - r)) p.1 p.2 o = 0 := by
    intro r o
    rw [← SO3Rep.repr_cgSum, ht]
    simp
  let t' : SO3Rep L l ⊗[L] SO3Rep L m :=
    bC.repr.symm (Finsupp.mapRange f (map_zero f) (b.repr t))
  have ht' : SO3Rep.cgSum L l m t' = 0 := by
    ext r : 1
    apply (SO3Rep.basis L (l + m - r)).repr.injective
    ext o
    rw [SO3Rep.repr_cgSum]
    have h1 := congrArg f (hc r o)
    simp only [t', bC, LinearEquiv.apply_symm_apply, Finsupp.mapRange_apply, SO3Rep.castTensor,
      map_sum, map_mul, map_ratCast, map_zero] at h1 ⊢
    rw [h1]
    simp
  have ht0 : t' = 0 := hC (ht'.trans (map_zero _).symm)
  have hc0 : b.repr t = 0 := by
    ext p
    have h1 := congrArg (fun x => bC.repr x p) ht0
    simp only [t', LinearEquiv.apply_symm_apply, Finsupp.mapRange_apply, map_zero,
      Finsupp.coe_zero, Pi.zero_apply] at h1
    simpa using (map_eq_zero_iff f f.injective).mp h1
  calc t = b.repr.symm (b.repr t) := (b.repr.symm_apply_apply t).symm
    _ = 0 := by rw [hc0, map_zero]

/-- Over every field of characteristic zero, the rational Clebsch-Gordan tensors assemble into a
bijection from `V_l ⊗ V_m` onto the direct sum of the `V_(l+m-r)`, `r = 0, …, 2 min l m`. -/
theorem bijective_cgSum_of_charZero (l m : ℕ) : Function.Bijective (SO3Rep.cgSum K l m) := by
  have hdim : finrank K (SO3Rep K l ⊗[K] SO3Rep K m) =
      finrank K (⨁ r : Fin (2 * min l m + 1), SO3Rep K (l + m - r)) := by
    have hb : Function.Bijective (SO3Rep.cgSum ℂ l m).toLinearMap :=
      SO3Rep.bijective_cgSum_of_mul_self Complex.I Complex.I_mul_I l m
    have hC := LinearEquiv.finrank_eq (LinearEquiv.ofBijective _ hb)
    rw [Module.finrank_tensorProduct, Module.finrank_directSum] at hC ⊢
    simp only [SO3Rep.finrank_eq] at hC ⊢
    exact hC
  exact bijective_of_injective_of_finrank_eq _ (injective_cgSum_of_charZero K l m) hdim

end Descent

end So3

namespace Su2

variable {K : Type*} [Field K] [CharZero K]

/-- The nilpotent matrix `E = E₁₂`, whose vector field is `e = x∂_y`. -/
def matE (K : Type*) [CommRing K] : Matrix (Fin 2) (Fin 2) K := !![0, 1; 0, 0]

/-- The nilpotent matrix `F = E₂₁`, whose vector field is `f = y∂_x`. -/
def matF (K : Type*) [CommRing K] : Matrix (Fin 2) (Fin 2) K := !![0, 0; 1, 0]

/-- A subspace of binary forms invariant under `SL(2, K)` contains the images of its elements
under the vector field of a nilpotent matrix `N` with `det (1 + tN) = 1` for every `t`. -/
theorem vectorField_mem_of_unipotent {n : ℕ} (W : Submodule K (SU2Rep K n))
    (hW : ∀ g : Matrix.SpecialLinearGroup (Fin 2) K, ∀ v ∈ W, SU2Rep.slRepresentation K n g v ∈ W)
    (N : Matrix (Fin 2) (Fin 2) K) (hN : ∀ t : K, (1 + t • N).det = 1) {v : SU2Rep K n}
    (hv : v ∈ W) :
    vectorField N (v : MvPolynomial (Fin 2) K) ∈ W.map (homogeneousSubmodule (Fin 2) K n).subtype := by
  have _ : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  refine vectorField_mem_of_curve _ N 0 v ?_
  refine Set.infinite_univ.mono fun t _ => ?_
  simp only [Set.mem_ofPred_eq]
  have hmap : (0 : Matrix (Fin 2) (Fin 2) (Polynomial K)).map (Polynomial.eval t) = 0 :=
    Matrix.map_zero _ (Polynomial.eval_zero)
  rw [hmap, smul_zero, add_zero]
  exact Submodule.mem_map_of_mem (hW ⟨1 + t • N, hN t⟩ v hv)

/-- A subspace of binary forms that is invariant under the special linear group `SL(2, K)`, over a
field of characteristic zero, is invariant under the Lie algebra sl₂: it is invariant under
`e = x∂_y` and `f = y∂_x`, by differentiating the curves `1 + tE` and `1 + tF`, and hence under
`h = [e, f]`. -/
theorem lie_mem_of_forall_slRepresentation_mem {n : ℕ} (W : Submodule K (SU2Rep K n))
    (hW : ∀ g : Matrix.SpecialLinearGroup (Fin 2) K, ∀ v ∈ W, SU2Rep.slRepresentation K n g v ∈ W)
    (A : sl (Fin 2) K) {v : SU2Rep K n} (hv : v ∈ W) : ⁅A, v⁆ ∈ W := by
  set W' := W.map (homogeneousSubmodule (Fin 2) K n).subtype with hW'
  have hdetE : ∀ t : K, (1 + t • matE K).det = 1 := fun t => by
    simp [matE, Matrix.det_fin_two]
  have hdetF : ∀ t : K, (1 + t • matF K).det = 1 := fun t => by
    simp [matF, Matrix.det_fin_two]
  have hE : ∀ w ∈ W, vectorField (matE K) (w : MvPolynomial (Fin 2) K) ∈ W' :=
    fun w hw => vectorField_mem_of_unipotent W hW _ hdetE hw
  have hF : ∀ w ∈ W, vectorField (matF K) (w : MvPolynomial (Fin 2) K) ∈ W' :=
    fun w hw => vectorField_mem_of_unipotent W hW _ hdetF hw
  have hH : vectorField ⁅matE K, matF K⁆ (v : MvPolynomial (Fin 2) K) ∈ W' := by
    rw [← vectorField_lie, Derivation.commutator_apply]
    obtain ⟨u, hu, hu'⟩ := hF v hv
    obtain ⟨u₂, hu₂, hu₂'⟩ := hE v hv
    have h1 := hE u hu
    have h2 := hF u₂ hu₂
    simp only [Submodule.coe_subtype] at hu' hu₂'
    rw [hu'] at h1
    rw [hu₂'] at h2
    exact W'.sub_mem h1 h2
  have hA : A.val = A.val 0 0 • ⁅matE K, matF K⁆ + A.val 0 1 • matE K + A.val 1 0 • matF K := by
    have htr : A.val 0 0 + A.val 1 1 = 0 := by
      have h0 : A.val.trace = 0 := A.property
      rwa [Matrix.trace_fin_two] at h0
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [matE, matF, Ring.lie_def]
    linear_combination htr
  have hsum : vectorField A.val (v : MvPolynomial (Fin 2) K) ∈ W' := by
    rw [hA, vectorField_add, vectorField_add, vectorField_smul, vectorField_smul, vectorField_smul]
    simp only [Derivation.add_apply, Derivation.smul_apply]
    exact W'.add_mem (W'.add_mem (W'.smul_mem _ hH) (W'.smul_mem _ (hE v hv)))
      (W'.smul_mem _ (hF v hv))
  obtain ⟨w, hw, hw'⟩ := hsum
  rw [← SU2Rep.coe_lie] at hw'
  rwa [← Subtype.ext hw']

end Su2

end Catalogue.Properties.Representations
