import Catalogue.GreenAlgebrasCyclicPrimeOrder
import Catalogue.Properties.Transfer
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.RingTheory.Artinian.Module

/-! The properties of the Green algebras `A_p(R) = R[x]/((x - 2) U_{p-1}(x/2))` of the cyclic groups
of prime order that the record O000125 asserts.

* Over every commutative ring `R`, `A_p(R)` is unital (`isUnital`), associative
  (`isAssociative`), and commutative (`isCommutative`), since it is a quotient of `R[x]`.
* Over every field `F` of characteristic `0`, `A_p(F)` is semisimple (`isSemisimple`).

The polynomial `U_{p-1}(x/2)` is Mathlib's `S_{p-1}`. Over the reals, `U_n` has the `n` distinct
roots `cos((k + 1)π/(n + 1))`, so `S_n` has the `n` distinct roots `2 cos((k + 1)π/(n + 1))` and
is separable (`chebyshevS_real_separable`); since `S_n(2) = n + 1 ≠ 0`, the defining polynomial
`(x - 2) S_{p-1}` is separable over the reals (`modulus_real_separable`), hence over the
rationals and over every field of characteristic `0` (`modulus_separable`). The quotient of `F[x]`
by a separable polynomial has no nonzero nilpotent elements, and a reduced commutative ring of
finite dimension over a field is semisimple. -/

namespace Catalogue.GreenAlgebrasCyclicPrimeOrder

open Properties Polynomial

/-- For every prime `p` and every commutative ring `R`, the Green algebra `A_p(R)` is unital, with
identity `v_1 = 1`. -/
theorem isUnital (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] :
    Properties.IsUnital (GreenAlgebrasCyclicPrimeOrder p R) :=
  MulOneClass.isUnital

/-- For every prime `p` and every commutative ring `R`, the Green algebra `A_p(R)` is associative,
since associativity passes from `R[x]` to the quotient. -/
theorem isAssociative (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] :
    IsAssociative (GreenAlgebrasCyclicPrimeOrder p R) :=
  isAssociative_iff.2 mul_assoc

/-- For every prime `p` and every commutative ring `R`, the Green algebra `A_p(R)` is commutative,
since commutativity passes from `R[x]` to the quotient. -/
theorem isCommutative (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] :
    IsCommutative (GreenAlgebrasCyclicPrimeOrder p R) :=
  isCommutative_iff.2 mul_comm

/-- For every nonzero commutative ring `R` and every `n`, the polynomial `S_n = U_n(x/2)` has degree
`n`. -/
theorem natDegree_chebyshevS (R : Type*) [CommRing R] [Nontrivial R] (n : ℕ) :
    (Chebyshev.S R n).natDegree = n := by
  obtain ⟨h1, h2⟩ := chebyshevS_natDegree_le_and_coeff R n
  exact le_antisymm h1 (le_natDegree_of_ne_zero (by rw [h2]; exact one_ne_zero))

/-- For every `n`, the polynomial `S_n = U_n(x/2)` over the reals is separable: its roots are the
`n` distinct numbers `2 cos((k + 1)π/(n + 1))` for `0 ≤ k < n`, twice the roots of `U_n`. -/
theorem chebyshevS_real_separable (n : ℕ) : (Chebyshev.S ℝ n).Separable := by
  classical
  have hS0 : Chebyshev.S ℝ n ≠ 0 := by
    intro h
    have := (chebyshevS_natDegree_le_and_coeff ℝ n).2
    rw [h, coeff_zero] at this
    exact zero_ne_one this
  have hU0 : Chebyshev.U ℝ n ≠ 0 := by
    intro h
    have := Chebyshev.leadingCoeff_U_natCast ℝ n
    rw [h, leadingCoeff_zero] at this
    exact pow_ne_zero n two_ne_zero this.symm
  set r : Multiset ℝ := (Chebyshev.U ℝ n).roots.map (fun x => 2 * x) with hr
  have hrU : (Chebyshev.U ℝ n).roots.Nodup := by
    rw [Chebyshev.roots_U_real]
    exact Finset.nodup _
  have hcardU : Multiset.card (Chebyshev.U ℝ n).roots = n := by
    rw [Chebyshev.roots_U_real, Finset.card_val, Finset.card_image_of_injOn, Finset.card_range]
    exact (Finset.range n).nodup_map_iff_injOn.mp (Chebyshev.roots_U_real_nodup n)
  have hrnodup : r.Nodup := hrU.map (fun a b h => by simpa using h)
  have hrle : r ≤ (Chebyshev.S ℝ n).roots := by
    refine (Multiset.le_iff_subset hrnodup).2 fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
    rw [mem_roots hS0, IsRoot]
    have hUy : (Chebyshev.U ℝ n).eval y = 0 := (mem_roots hU0).1 hy
    rw [← Chebyshev.S_comp_two_mul_X ℝ n] at hUy
    simpa [eval_comp] using hUy
  have hcard : Multiset.card (Chebyshev.S ℝ n).roots = (Chebyshev.S ℝ n).natDegree := by
    refine le_antisymm (card_roots' _) ?_
    have h := Multiset.card_le_card hrle
    rw [hr, Multiset.card_map, hcardU] at h
    rwa [natDegree_chebyshevS]
  have heq : r = (Chebyshev.S ℝ n).roots :=
    Multiset.eq_of_le_of_card_le hrle
      (by rw [hcard, natDegree_chebyshevS, hr, Multiset.card_map, hcardU])
  exact (nodup_roots_iff_of_splits hS0 (splits_iff_card_roots.2 hcard)).1 (heq ▸ hrnodup)

/-- For every `p`, the defining polynomial `(x - 2) S_{p-1}` of the Green algebra over the reals is
separable, since `S_{p-1}` is separable and `S_{p-1}(2) = p ≠ 0`. -/
theorem modulus_real_separable (p : ℕ) : (modulus p ℝ).Separable := by
  refine separable_X_sub_C.mul (chebyshevS_real_separable (p - 1)) ?_
  refine (irreducible_X_sub_C (2 : ℝ)).coprime_iff_not_dvd.2 ?_
  rw [dvd_iff_isRoot, IsRoot, Chebyshev.S_eval_two]
  push_cast
  positivity

/-- The defining polynomial is mapped to the defining polynomial by every ring homomorphism. -/
theorem modulus_map (p : ℕ) {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (modulus p R).map f = modulus p S := by
  rw [modulus, modulus, Polynomial.map_mul, Polynomial.map_sub, map_X, map_C, map_ofNat,
    Chebyshev.map_S]

/-- For every `p` and every field `F` of characteristic `0`, the defining polynomial
`(x - 2) U_{p-1}(x/2)` of the Green algebra over `F` is separable: it is separable over the reals,
hence over the rationals, and hence over `F`. -/
theorem modulus_separable (p : ℕ) (F : Type*) [Field F] [CharZero F] :
    (modulus p F).Separable := by
  have hQ : (modulus p ℚ).Separable := by
    rw [← separable_map (algebraMap ℚ ℝ), modulus_map]
    exact modulus_real_separable p
  rw [← modulus_map p (algebraMap ℚ F)]
  exact hQ.map

/-- For every prime `p` and every field `F` of characteristic `0`, the Green algebra `A_p(F)` is
semisimple: its defining polynomial is separable, so `A_p(F)` is a reduced commutative ring of
finite dimension over `F`, a product of fields. -/
theorem isSemisimple (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [CharZero F] :
    IsSemisimple (GreenAlgebrasCyclicPrimeOrder p F) := by
  have : Module.Finite F (GreenAlgebrasCyclicPrimeOrder p F) :=
    Module.Finite.of_basis (powerBasis p F)
  have : IsArtinianRing (GreenAlgebrasCyclicPrimeOrder p F) := .of_finite F _
  have : IsReduced (GreenAlgebrasCyclicPrimeOrder p F) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp
      (isRadical_iff_span_singleton.mp (modulus_separable p F).squarefree.isRadical)
  exact IsArtinianRing.isSemisimpleRing_of_isReduced _

end Catalogue.GreenAlgebrasCyclicPrimeOrder
