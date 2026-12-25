import OpenTanuki.Algebra.NaiveBounds
import OpenTanuki.Standard.GroupAlgebra
import Mathlib.Algebra.Group.ConjFinite

/-! Elementary rank bounds for the algebra `R[M]` of a finite magma `M`, the free module with
basis `M` and the product of `M` extended bilinearly. This covers the algebras of finite groups,
monoids, semigroups, loops, and quasigroups.

The basis `M` gives `R[M]` the rank `|M|`, so multiplication has rank at most `|M|²`. When `M`
has an identity element, as a monoid or a loop does, the algebra is unital and its multiplication
has rank at least `|M|`. A bilinear map that sends each pair of basis elements to the basis
element of a binary operation on `M` has rank at least the number of values of the operation. For
a finite group `G` over a field, a central element of `F[G]` takes
the same coefficient on conjugate elements, so the center has dimension at most the number
`k(G)` of conjugacy classes, and the commutator of `F[G]` has rank at least `|G| - k(G)`. -/

namespace OpenTanuki

open Module

section Ring

variable (R : Type*) [CommRing R] [StrongRankCondition R] (M : Type*) [Finite M]

/-- The algebra `R[M]` of a finite magma `M` has rank `|M|` over `R`. -/
theorem finrank_monoidAlgebra : finrank R (MonoidAlgebra R M) = Nat.card M := by
  have : Fintype M := Fintype.ofFinite M
  rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis M R), Nat.card_eq_fintype_card]

/-- The multiplication of the algebra `R[M]` of a finite magma `M` has rank at most `|M|²`. -/
theorem algebraRank_monoidAlgebra_le_card_mul_card [Mul M] :
    algebraRank R (MonoidAlgebra R M) ≤ Nat.card M * Nat.card M := by
  have h := algebraRank_le_finrank_mul_finrank (R := R) (A := MonoidAlgebra R M)
  rwa [finrank_monoidAlgebra] at h

end Ring

section Field

variable (F : Type*) [Field F]

/-- The multiplication of the algebra `F[M]` of a finite magma `M` with an identity element,
such as a finite monoid or a finite loop, has rank at least `|M|`. -/
theorem card_le_algebraRank_monoidAlgebra (M : Type*) [MulOneClass M] [Finite M] :
    Nat.card M ≤ algebraRank F (MonoidAlgebra F M) := by
  have h := finrank_le_algebraRank F (MonoidAlgebra F M)
  rwa [finrank_monoidAlgebra] at h

/-- Let `φ` be a binary operation on a finite set `M`, and let `f` be a bilinear map on `F[M]`
that sends each pair of basis elements `e_a, e_b` to the basis element `e_{φ a b}`. Then the rank
of `f` is at least the number of values of `φ`. Group commutator maps, conjugation actions, and
the divisions of quasigroup algebras have this form. -/
theorem card_image_le_bilinearRank_of_single {M : Type*} [Fintype M] [DecidableEq M]
    (φ : M → M → M) (f : MonoidAlgebra F M →ₗ[F] MonoidAlgebra F M →ₗ[F] MonoidAlgebra F M)
    (hf : ∀ a b, f (MonoidAlgebra.single a 1) (MonoidAlgebra.single b 1) =
      MonoidAlgebra.single (φ a b) 1) :
    (Finset.univ.image fun p : M × M => φ p.1 p.2).card ≤ bilinearRank f :=
  card_le_bilinearRank_of_basis_values (MonoidAlgebra.basis M F) f _ fun k hk => by
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hk
    exact ⟨MonoidAlgebra.single p.1 1, MonoidAlgebra.single p.2 1, by
      rw [hf, MonoidAlgebra.basis_apply]⟩

/-- Let `φ` be a binary operation on a finite set `M` such that `b ↦ φ a b` is surjective for
some `a`, as for the divisions of a quasigroup or conjugation in a group, and let `f` be a
bilinear map on `F[M]` that sends each pair of basis elements `e_a, e_b` to `e_{φ a b}`. Then the
rank of `f` is at least `|M|`. -/
theorem card_le_bilinearRank_of_single_surjective {M : Type*} [Finite M] (φ : M → M → M)
    (f : MonoidAlgebra F M →ₗ[F] MonoidAlgebra F M →ₗ[F] MonoidAlgebra F M)
    (hf : ∀ a b, f (MonoidAlgebra.single a 1) (MonoidAlgebra.single b 1) =
      MonoidAlgebra.single (φ a b) 1) (a : M) (ha : Function.Surjective (φ a)) :
    Nat.card M ≤ bilinearRank f := by
  classical
  have : Fintype M := Fintype.ofFinite M
  have h := card_image_le_bilinearRank_of_single F φ f hf
  have himage : (Finset.univ.image fun p : M × M => φ p.1 p.2) = Finset.univ := by
    refine Finset.eq_univ_of_forall fun k => ?_
    obtain ⟨b, hb⟩ := ha k
    exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_univ _, hb⟩
  rwa [himage, Finset.card_univ, ← Nat.card_eq_fintype_card] at h

variable (G : Type*) [Group G]

/-- A central element `x` of the group algebra `F[G]` has the same coefficient at `h` and at every
conjugate `g h g⁻¹`. -/
theorem coeff_conj_of_mem_center {x : MonoidAlgebra F G}
    (hx : x ∈ Subalgebra.center F (MonoidAlgebra F G)) (g h : G) :
    x.coeff (g * h * g⁻¹) = x.coeff h := by
  have hc := Subalgebra.mem_center_iff.mp hx (MonoidAlgebra.single g 1)
  have hgh := congrArg (fun z : MonoidAlgebra F G => z.coeff (g * h)) hc
  simp only [MonoidAlgebra.coeff_single_mul_apply, MonoidAlgebra.coeff_mul_single_apply, one_mul,
    mul_one, inv_mul_cancel_left] at hgh
  exact hgh.symm

/-- The center of the group algebra `F[G]` of a finite group `G` has dimension at most the number
`k(G)` of conjugacy classes of `G`. -/
theorem finrank_center_monoidAlgebra_le [Finite G] :
    finrank F (Subalgebra.center F (MonoidAlgebra F G)) ≤ Nat.card (ConjClasses G) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  let rep : ConjClasses G → G := fun c => Classical.choose (ConjClasses.exists_rep c)
  have hrep (c : ConjClasses G) : ConjClasses.mk (rep c) = c :=
    Classical.choose_spec (ConjClasses.exists_rep c)
  let φ : Subalgebra.center F (MonoidAlgebra F G) →ₗ[F] (ConjClasses G → F) :=
    { toFun := fun x c => (x : MonoidAlgebra F G).coeff (rep c)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hall (g : G) : (x : MonoidAlgebra F G).coeff g = 0 := by
      obtain ⟨k, hk⟩ :=
        isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp (hrep (ConjClasses.mk g)))
      rw [← hk, coeff_conj_of_mem_center F G x.2]
      exact congrFun hx (ConjClasses.mk g)
    have hx0 : (x : MonoidAlgebra F G) = 0 := by
      ext g
      simpa using hall g
    exact Subtype.ext hx0
  calc finrank F (Subalgebra.center F (MonoidAlgebra F G))
      ≤ finrank F (ConjClasses G → F) := LinearMap.finrank_le_finrank_of_injective hφ
    _ = Fintype.card (ConjClasses G) := Module.finrank_fintype_fun_eq_card F
    _ = Nat.card (ConjClasses G) := Nat.card_eq_fintype_card.symm

/-- The commutator `(x, y) ↦ x y - y x` of the group algebra `F[G]` of a finite group `G` has rank
at least `|G| - k(G)`, where `k(G)` is the number of conjugacy classes of `G`. -/
theorem card_sub_card_conjClasses_le_bilinearRank_commutator [Finite G] :
    Nat.card G - Nat.card (ConjClasses G) ≤
      bilinearRank (LinearMap.mul F (MonoidAlgebra F G) -
        (LinearMap.mul F (MonoidAlgebra F G)).flip) := by
  have h := finrank_sub_finrank_center_le_bilinearRank_commutator F (MonoidAlgebra F G)
  have hc := finrank_center_monoidAlgebra_le F G
  rw [finrank_monoidAlgebra] at h
  omega

end Field

end OpenTanuki
