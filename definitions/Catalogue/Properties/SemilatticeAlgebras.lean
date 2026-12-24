import Catalogue.SemilatticeAlgebras
import Catalogue.Properties.Semilattices

/-! The properties of the semilattice algebras `R[S]` that the record O000647 asserts.

* `R[S]` is associative and commutative, since the meet is (`isAssociative`, `isCommutative`).
* Solomon's isomorphism: the linear map `ζ` with `ζ([x])(y) := [y ≤ x]` (`zeta`) is a
  multiplicative bijection `R[S] → R^S` over every commutative ring (`zeta_bijective`), since
  `[y ≤ x ∧ x'] = [y ≤ x][y ≤ x']`. It is injective because `ζ(a)(y)` is the sum of the
  coefficients of `a` at the elements above `y`, so the coefficients vanish from the top down
  (`zeta_injective`), and surjective because `ζ([y])` is the indicator of `y` plus those of the
  elements below `y`, so the indicators lie in the range from the bottom up (`zeta_surjective`).
* Hence `R[S]` is unital (`isUnital`): the preimage of the identity of `R^S` is an identity. -/

namespace Catalogue.SemilatticeAlgebras

open OpenTanuki Structures Properties

variable (S : Type*) [SemilatticeInf S] [Finite S] (R : Type*) [CommRing R]

/-- The semilattice algebra `R[S]` is associative, since the meet is. -/
theorem isAssociative : IsAssociative (SemilatticeAlgebras S R) :=
  MagmaAlgebra.isAssociative R (Semilattices.isAssociative S)

/-- The semilattice algebra `R[S]` is commutative, since the meet is. -/
theorem isCommutative : IsCommutative (SemilatticeAlgebras S R) :=
  MagmaAlgebra.isCommutative R (Semilattices.isCommutative S)

open Semilattices MonoidAlgebra

open scoped Classical in
/-- The character `x ↦ (y ↦ [y ≤ x])` of `(S, ∧)`, multiplicative since
`[y ≤ x ∧ x'] = [y ≤ x][y ≤ x']`. -/
noncomputable def character : Semilattices S →ₙ* (S → R) where
  toFun x y := if y ≤ val x then 1 else 0
  map_mul' x x' := funext fun y => by
    show (if y ≤ val x ⊓ val x' then (1 : R) else 0) =
      (if y ≤ val x then 1 else 0) * (if y ≤ val x' then 1 else 0)
    simp only [le_inf_iff]
    split_ifs <;> simp_all

/-- Solomon's map `ζ : R[S] → R^S`, the multiplicative linear map with `ζ([x])(y) := [y ≤ x]`. -/
noncomputable def zeta : SemilatticeAlgebras S R →ₙₐ[R] (S → R) :=
  MonoidAlgebra.liftMagma R (character S R)

open scoped Classical in
/-- The value of `ζ` on `r[x]` is `y ↦ r [y ≤ x]`. -/
theorem zeta_single (x : Semilattices S) (r : R) (y : S) :
    zeta S R (single x r) y = r * if y ≤ val x then 1 else 0 := by
  simp [zeta, MonoidAlgebra.liftMagma, character]

open scoped Classical in
/-- The value `ζ(a)(y)` is the sum of the coefficients of `a` at the elements above `y`. -/
theorem zeta_apply [Fintype S] (a : SemilatticeAlgebras S R) (y : S) :
    zeta S R a y = ∑ s : S, a.coeff (mk s) * if y ≤ s then 1 else 0 := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, Pi.add_apply, ha, hb, coeff_add, Finsupp.add_apply,
      add_mul, Finset.sum_add_distrib]
  | single x r =>
    rw [zeta_single, Finset.sum_eq_single (val x)]
    · simp [coeff_single, mk, val]
    · intro s _ hs
      have hxs : x ≠ mk s := fun h => hs (congrArg val h).symm
      simp [coeff_single, hxs]
    · simp

/-- Solomon's map `ζ` is injective: if `ζ(a) = 0`, the coefficients of `a` vanish from the top
down, since `ζ(a)(y)` is the coefficient at `y` plus those at the elements above `y`. -/
theorem zeta_injective : Function.Injective (zeta S R) := by
  classical
  have := Fintype.ofFinite S
  refine (injective_iff_map_eq_zero (zeta S R)).2 fun a ha => ?_
  have key : ∀ y : S, a.coeff (mk y) = 0 := by
    intro y
    induction y using WellFoundedGT.induction with
    | _ y ih =>
      have h := congrFun ha y
      rw [zeta_apply, Pi.zero_apply, Finset.sum_eq_single y] at h
      · simpa using h
      · intro s _ hs
        by_cases hys : y ≤ s
        · rw [ih s (lt_of_le_of_ne hys (Ne.symm hs)), zero_mul]
        · simp [hys]
      · simp
  ext x
  exact key (val x)

/-- Solomon's map `ζ` as a linear map. -/
noncomputable def zetaLinear : SemilatticeAlgebras S R →ₗ[R] (S → R) where
  toFun := zeta S R
  map_add' := map_add _
  map_smul' := map_smul _

open scoped Classical in
/-- The indicator of `y` lies in the range of Solomon's map `ζ`, by induction from the bottom:
`ζ([y])` is the indicator of `y` plus the indicators of the elements below `y`. -/
theorem single_mem_range (y : S) : Pi.single y 1 ∈ LinearMap.range (zetaLinear S R) := by
  have := Fintype.ofFinite S
  induction y using WellFoundedLT.induction with
  | _ y ih =>
    have h : zetaLinear S R (single (mk y) 1) =
        Pi.single y 1 + ∑ z ∈ Finset.univ.filter (· < y), Pi.single z 1 := by
      funext w
      change zeta S R (single (mk y) 1) w = _
      rw [zeta_single, Pi.add_apply, Finset.sum_apply]
      change (1 : R) * (if w ≤ y then 1 else 0) = _
      simp only [Pi.single_apply, one_mul]
      by_cases hwy : w = y
      · subst hwy
        simp
      · simp [hwy, le_iff_lt_or_eq]
    have hsum : ∑ z ∈ Finset.univ.filter (· < y), (Pi.single z 1 : S → R) ∈
        LinearMap.range (zetaLinear S R) :=
      Submodule.sum_mem _ fun z hz => ih z (Finset.mem_filter.1 hz).2
    have := Submodule.sub_mem _ (LinearMap.mem_range_self _ (single (mk y) 1)) hsum
    rwa [h, add_sub_cancel_right] at this

/-- Solomon's map `ζ` is surjective: every function is a combination of indicators. -/
theorem zeta_surjective : Function.Surjective (zeta S R) := by
  classical
  have := Fintype.ofFinite S
  intro f
  have : f ∈ LinearMap.range (zetaLinear S R) := by
    rw [← Finset.univ_sum_single f]
    refine Submodule.sum_mem _ fun y _ => ?_
    rw [show Pi.single y (f y) = f y • (Pi.single y 1 : S → R) by simp [← Pi.single_smul]]
    exact Submodule.smul_mem _ _ (single_mem_range S R y)
  obtain ⟨a, ha⟩ := this
  exact ⟨a, ha⟩

/-- Solomon's isomorphism: the multiplicative linear map `ζ : R[S] → R^S` is a bijection, so that
`R[S] ≅ R^{|S|}` over every commutative ring. -/
theorem zeta_bijective : Function.Bijective (zeta S R) :=
  ⟨zeta_injective S R, zeta_surjective S R⟩

/-- The semilattice algebra `R[S]` is unital: the preimage under Solomon's isomorphism of the
identity of `R^S` is an identity. -/
theorem isUnital : Properties.IsUnital (SemilatticeAlgebras S R) := by
  obtain ⟨u, hu⟩ := zeta_surjective S R 1
  refine isUnital_of_one u fun x => ⟨zeta_injective S R ?_, zeta_injective S R ?_⟩
  · rw [map_mul, hu, one_mul]
  · rw [map_mul, hu, mul_one]

end Catalogue.SemilatticeAlgebras
