import Catalogue.WreathProductGroupAlgebras
import Catalogue.Properties.SymmetricGroupAlgebras

/-! The properties of the group algebras `R[G ≀ S_n]` of the wreath products `G ≀ S_n = G^n ⋊ S_n`
of a finite group `G` that the record O000360 asserts, and its commutativity.

* Over every commutative ring `R`, `R[G ≀ S_n]` is unital (`isUnital`) and associative
  (`isAssociative`).
* Over a field `F` whose characteristic does not divide the order of `G ≀ S_n`, `F[G ≀ S_n]` is
  semisimple, which is Maschke's theorem (`isSemisimple`), and when the characteristic divides that
  order it is not semisimple (`not_isSemisimple`).
* Over every field `F`, `F[G ≀ S_n]` is Frobenius (`isFrobenius`).
* `R[G ≀ S_n]` is commutative when `n = 1` and `G` is abelian or `n = 2` and `G` is trivial
  (`isCommutative`), and over every nonzero commutative ring it is not commutative in every other
  case with `n ≥ 1`: for `n ≥ 3`, for `n = 2` with `G` nontrivial, and for `n = 1` with `G`
  nonabelian (`not_isCommutative`). The witnesses are the transpositions `(1 2)` and `(2 3)` of
  `S_n` for `n ≥ 3`, the elements `(g, 1; id)` and `(1, 1; (1 2))` for `n = 2` and `g ≠ 1`
  (`wreath_two_not_commute`), and two noncommuting elements of `G` for `n = 1`. -/

namespace Catalogue.WreathProductGroupAlgebras

open Properties GroupAndRepresentationAlgebras

variable (G : Type*) [Group G] [Fintype G]

/-- For every finite group `G`, every `n`, and every commutative ring `R`, the group algebra
`R[G ≀ S_n]` is unital, with the basis element of the identity `(1, …, 1; id)` as identity. -/
theorem isUnital (n : ℕ) (R : Type*) [CommRing R] :
    Properties.IsUnital (WreathProductGroupAlgebras G n R) :=
  monoidAlgebra_isUnital R _

/-- For every finite group `G`, every `n`, and every commutative ring `R`, the group algebra
`R[G ≀ S_n]` is associative. -/
theorem isAssociative (n : ℕ) (R : Type*) [CommRing R] :
    IsAssociative (WreathProductGroupAlgebras G n R) :=
  monoidAlgebra_isAssociative R _

/-- Maschke's theorem: for every finite group `G`, every `n`, and every field `F` whose
characteristic does not divide the order of `G ≀ S_n`, the group algebra `F[G ≀ S_n]` is
semisimple. -/
theorem isSemisimple (n : ℕ) (F : Type*) [Field F]
    (hF : ¬ringChar F ∣ Fintype.card (WreathProduct G n)) :
    IsSemisimple (WreathProductGroupAlgebras G n F) :=
  monoidAlgebra_isSemisimple F _ ((natCast_ne_zero_iff F _).2 hF)

/-- For every finite group `G`, every `n`, and every field `F` whose characteristic divides the
order of `G ≀ S_n`, the group algebra `F[G ≀ S_n]` is not semisimple. -/
theorem not_isSemisimple (n : ℕ) (F : Type*) [Field F]
    (hF : ringChar F ∣ Fintype.card (WreathProduct G n)) :
    ¬IsSemisimple (WreathProductGroupAlgebras G n F) :=
  monoidAlgebra_not_isSemisimple F _ ((CharP.cast_eq_zero_iff F (ringChar F) _).2 hF)

/-- For every finite group `G`, every `n`, and every field `F`, the group algebra `F[G ≀ S_n]` is
Frobenius, with the linear form taking the coefficient of the identity. -/
theorem isFrobenius (n : ℕ) (F : Type*) [Field F] :
    IsFrobenius F (WreathProductGroupAlgebras G n F) :=
  monoidAlgebra_isFrobenius F _

omit [Fintype G] in
/-- The wreath product `G ≀ S_n` is abelian when `n = 1` and `G` is abelian, or when `n = 2` and
`G` is trivial. -/
theorem wreath_commute {n : ℕ}
    (h : (n = 1 ∧ ∀ g h : G, g * h = h * g) ∨ (n = 2 ∧ Subsingleton G))
    (x y : WreathProduct G n) : x * y = y * x := by
  rcases h with ⟨rfl, hG⟩ | ⟨rfl, hG⟩
  · have hx : x.right = 1 := Subsingleton.elim _ _
    have hy : y.right = 1 := Subsingleton.elim _ _
    refine SemidirectProduct.ext ?_ (Subsingleton.elim _ _)
    rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left, hx, hy]
    simp only [map_one, MulAut.one_apply]
    funext i
    exact hG _ _
  · refine SemidirectProduct.ext (Subsingleton.elim _ _) ?_
    rw [SemidirectProduct.mul_right, SemidirectProduct.mul_right]
    exact SymmetricGroupAlgebras.perm_commute_of_le_two le_rfl _ _

/-- For every finite group `G`, every commutative ring `R`, and every `n` such that `n = 1` and `G`
is abelian or `n = 2` and `G` is trivial, the group algebra `R[G ≀ S_n]` is commutative, since the
wreath product `G ≀ S_n` is then abelian. -/
theorem isCommutative {n : ℕ} (R : Type*) [CommRing R]
    (h : (n = 1 ∧ ∀ g h : G, g * h = h * g) ∨ (n = 2 ∧ Subsingleton G)) :
    IsCommutative (WreathProductGroupAlgebras G n R) :=
  monoidAlgebra_isCommutative R _ (wreath_commute G h)

omit [Fintype G] in
/-- For an element `g ≠ 1` of `G`, the elements `x := (g, 1; id)` and `y := (1, 1; (1 2))` of
`G ≀ S_2` do not commute: the first coordinate of `xy` is `g`, while that of
`yx = ((1, g); (1 2))` is `1`. -/
theorem wreath_two_not_commute {g : G} (hg : g ≠ 1) :
    SemidirectProduct.inl (Pi.mulSingle 0 g) * SemidirectProduct.inr (Equiv.swap 0 1) ≠
      (SemidirectProduct.inr (Equiv.swap 0 1) * SemidirectProduct.inl (Pi.mulSingle 0 g) :
        WreathProduct G 2) := by
  intro h
  have h0 := congrFun (congrArg SemidirectProduct.left h) 0
  simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
    SemidirectProduct.left_inr, SemidirectProduct.right_inr, map_one, Pi.mul_apply, Pi.one_apply,
    mul_one, one_mul, Pi.mulSingle_eq_same] at h0
  change g = Pi.mulSingle (M := fun _ : Fin 2 => G) 0 g ((Equiv.swap (0 : Fin 2) 1)⁻¹ 0) at h0
  rw [Equiv.swap_inv, Equiv.swap_apply_left, Pi.mulSingle_eq_of_ne (by decide)] at h0
  exact hg h0

/-- For every finite group `G`, every nonzero commutative ring `R`, and every `n` such that
`n ≥ 3`, or `n = 2` and `G` is nontrivial, or `n = 1` and `G` is not abelian, the group algebra
`R[G ≀ S_n]` is not commutative, since two elements of `G ≀ S_n` do not commute. -/
theorem not_isCommutative {n : ℕ} (R : Type*) [CommRing R] [Nontrivial R]
    (h : 3 ≤ n ∨ (n = 2 ∧ Nontrivial G) ∨ (n = 1 ∧ ∃ g h : G, g * h ≠ h * g)) :
    ¬IsCommutative (WreathProductGroupAlgebras G n R) := by
  rcases h with hn | ⟨rfl, hG⟩ | ⟨rfl, g, g', hgg'⟩
  · refine monoidAlgebra_not_isCommutative R _
      (g := SemidirectProduct.inr (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩))
      (h := SemidirectProduct.inr (Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩)) ?_
    rw [← map_mul, ← map_mul, Ne, SemidirectProduct.inr_injective.eq_iff]
    exact SymmetricGroupAlgebras.transpositions_not_commute hn
  · obtain ⟨g, hg⟩ := exists_ne (1 : G)
    exact monoidAlgebra_not_isCommutative R _ (wreath_two_not_commute G hg)
  · refine monoidAlgebra_not_isCommutative R _
      (g := SemidirectProduct.inl (fun _ => g)) (h := SemidirectProduct.inl (fun _ => g')) ?_
    rw [← map_mul, ← map_mul, Ne, SemidirectProduct.inl_injective.eq_iff]
    intro he
    exact hgg' (congrFun he 0)

end Catalogue.WreathProductGroupAlgebras
