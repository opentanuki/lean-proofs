import Catalogue.SymmetricGroupAlgebras
import Catalogue.Properties.Families.GroupAndRepresentationAlgebras

/-! The properties of the symmetric group algebras `R[S_n]` that the record O000357 asserts.

* Over every commutative ring `R`, `R[S_n]` is unital (`isUnital`) and associative
  (`isAssociative`), and it is commutative for `n ≤ 2` (`isCommutative`), since `S_n` is then
  abelian.
* Over every nonzero commutative ring `R`, `R[S_n]` is not commutative for `n ≥ 3`
  (`not_isCommutative`), since the transpositions `(1 2)` and `(2 3)` do not commute
  (`transpositions_not_commute`).
* Over a field `F` of characteristic `0` or of characteristic greater than `n`, `F[S_n]` is
  semisimple, by Maschke's theorem, since the characteristic does not divide `n!`
  (`isSemisimple`), and over a field of positive characteristic at most `n` it is not semisimple
  (`not_isSemisimple`).
* Over every field `F`, `F[S_n]` is Frobenius (`isFrobenius`). -/

namespace Catalogue.SymmetricGroupAlgebras

open Properties GroupAndRepresentationAlgebras

/-- For every `n` and every commutative ring `R`, the group algebra `R[S_n]` is unital, with the
identity permutation as identity. -/
theorem isUnital (n : ℕ) (R : Type*) [CommRing R] :
    Properties.IsUnital (SymmetricGroupAlgebras n R) :=
  monoidAlgebra_isUnital R _

/-- For every `n` and every commutative ring `R`, the group algebra `R[S_n]` is associative. -/
theorem isAssociative (n : ℕ) (R : Type*) [CommRing R] :
    IsAssociative (SymmetricGroupAlgebras n R) :=
  monoidAlgebra_isAssociative R _

/-- For `n ≤ 2` every two permutations of `n` letters commute. -/
theorem perm_commute_of_le_two {n : ℕ} (hn : n ≤ 2) (σ τ : Equiv.Perm (Fin n)) :
    σ * τ = τ * σ := by
  interval_cases n <;> revert σ τ <;> decide

/-- For every `n ≤ 2` and every commutative ring `R`, the group algebra `R[S_n]` is commutative,
since the groups `S_0`, `S_1`, and `S_2` are abelian. -/
theorem isCommutative {n : ℕ} (hn : n ≤ 2) (R : Type*) [CommRing R] :
    IsCommutative (SymmetricGroupAlgebras n R) :=
  monoidAlgebra_isCommutative R _ (perm_commute_of_le_two hn)

/-- For every `n ≥ 3` the transpositions `(1 2)` and `(2 3)` of the letters `1, 2, 3`, which are
`0, 1, 2` in `Fin n`, do not commute: `(1 2)(2 3)` sends `1` to `2`, while `(2 3)(1 2)` sends `1`
to `3`. -/
theorem transpositions_not_commute {n : ℕ} (hn : 3 ≤ n) :
    Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ * Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩ ≠
      Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩ * Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ := by
  intro h
  set a : Fin n := ⟨0, by omega⟩
  set b : Fin n := ⟨1, by omega⟩
  set c : Fin n := ⟨2, by omega⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  have hac : a ≠ c := by simp [a, c, Fin.ext_iff]
  have hbc : b ≠ c := by simp [b, c, Fin.ext_iff]
  have h0 := congrArg (fun σ : Equiv.Perm (Fin n) => σ a) h
  simp only [Equiv.Perm.coe_mul, Function.comp_apply] at h0
  rw [Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_left, Equiv.swap_apply_left] at h0
  exact hbc h0

/-- For every `n ≥ 3` and every nonzero commutative ring `R`, the group algebra `R[S_n]` is not
commutative, since the products of the basis elements of the transpositions `(1 2)` and `(2 3)` in
the two orders are the basis elements of the different permutations `(1 2 3)` and `(1 3 2)`. -/
theorem not_isCommutative {n : ℕ} (hn : 3 ≤ n) (R : Type*) [CommRing R] [Nontrivial R] :
    ¬IsCommutative (SymmetricGroupAlgebras n R) :=
  monoidAlgebra_not_isCommutative R _ (transpositions_not_commute hn)

/-- For every `n` and every field `F` of characteristic `0` or of characteristic greater than `n`,
the group algebra `F[S_n]` is semisimple, by Maschke's theorem, since the characteristic does not
divide `n!`, the order of `S_n`. -/
theorem isSemisimple (n : ℕ) (F : Type*) [Field F] (hF : ringChar F = 0 ∨ n < ringChar F) :
    IsSemisimple (SymmetricGroupAlgebras n F) :=
  monoidAlgebra_isSemisimple F _ (by
    rw [Fintype.card_perm, Fintype.card_fin]
    exact (natCast_ne_zero_iff F _).2 (not_ringChar_dvd_factorial F hF))

/-- For every `n` and every field `F` of positive characteristic at most `n`, the group algebra
`F[S_n]` is not semisimple, since the characteristic divides `n!`. -/
theorem not_isSemisimple (n : ℕ) (F : Type*) [Field F] (h0 : 0 < ringChar F)
    (hn : ringChar F ≤ n) : ¬IsSemisimple (SymmetricGroupAlgebras n F) :=
  monoidAlgebra_not_isSemisimple F _ (by
    rw [Fintype.card_perm, Fintype.card_fin]
    exact (CharP.cast_eq_zero_iff F (ringChar F) _).2 (Nat.dvd_factorial h0 hn))

/-- For every `n` and every field `F`, the group algebra `F[S_n]` is Frobenius, with the linear form
taking the coefficient of the identity permutation. -/
theorem isFrobenius (n : ℕ) (F : Type*) [Field F] : IsFrobenius F (SymmetricGroupAlgebras n F) :=
  monoidAlgebra_isFrobenius F _

end Catalogue.SymmetricGroupAlgebras
