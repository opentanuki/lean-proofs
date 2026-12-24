import Catalogue.BooleanUnionSemilatticeAlgebras
import Catalogue.Properties.Support.MatricesSemigroups
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Artinian.Algebra

/-! The properties of the Boolean union semilattice algebras `F[2^[n], ∪]` that the record O000286
asserts. A subset `S` of `{1, …, n}` is written as the number `∑ s ∈ S, 2^(s-1)`, so that union is
bitwise or and `S ⊆ U` says `S ||| U = U`.

* `F[2^[n], ∪]` is associative, commutative, and unital, with identity `e_∅` (`isAssociative`,
  `isCommutative`, `isUnital`), being Mathlib's monoid algebra of a commutative monoid.
* `F[2^[n], ∪]` is semisimple (`isSemisimple`). The linear map `ζ` with `ζ(e_S)(U) := [S ⊆ U]`
  is a ring homomorphism to the functions on the subsets, since
  `[S ∪ T ⊆ U] = [S ⊆ U][T ⊆ U]` (`zeta`), and it is injective, since the coefficient of `e_U`
  in `x` is `ζ(x)(U)` minus those of the proper subsets of `U`, which have smaller numbers
  (`zeta_injective`). So the algebra is reduced, and a reduced commutative algebra of finite
  dimension over a field is semisimple, by Mathlib's theorem that it is a product of fields. -/

namespace Catalogue

open OpenTanuki Properties

namespace BooleanUnionSemilatticeAlgebras

/-- `F[2^[n], ∪]` is associative. -/
theorem isAssociative (n : ℕ) (F : Type*) [Field F] :
    IsAssociative (BooleanUnionSemilatticeAlgebras n F) :=
  isAssociative_of_semigroup _

/-- `F[2^[n], ∪]` is commutative, since union is commutative. -/
theorem isCommutative (n : ℕ) (F : Type*) [Field F] :
    IsCommutative (BooleanUnionSemilatticeAlgebras n F) :=
  ListMonoid.isCommutative_of_comm _ fun x _ y _ => Nat.or_comm x y

/-- `F[2^[n], ∪]` is unital, with the basis element `e_∅` of the empty set as its identity. -/
theorem isUnital (n : ℕ) (F : Type*) [Field F] :
    Properties.IsUnital (BooleanUnionSemilatticeAlgebras n F) :=
  isUnital_of_mulOneClass _

/-- The union `S ∪ T` lies in `U` exactly when both `S` and `T` do. -/
theorem or_or_eq_iff (S T U : ℕ) : (S ||| T) ||| U = U ↔ S ||| U = U ∧ T ||| U = U := by
  constructor
  · intro h
    constructor
    · rw [← h, ← Nat.or_assoc, ← Nat.or_assoc, Nat.or_self]
    · rw [← h, ← Nat.or_assoc, Nat.or_comm T (S ||| T), Nat.or_assoc S T T, Nat.or_self]
  · rintro ⟨hS, hT⟩
    rw [Nat.or_assoc, hT, hS]

/-- The characters `S ↦ (U ↦ [S ⊆ U])` of the monoid of subsets, a monoid homomorphism to the
functions on the subsets `U`, numbered by `Fin (2^n)`. -/
def character (n : ℕ) (F : Type*) [Field F] :
    (monoid n).Carrier →* (Fin (2 ^ n) → F) where
  toFun S U := if S.1 ||| U = U then 1 else 0
  map_one' := funext fun U => by
    show (if 0 ||| (U : ℕ) = U then (1 : F) else 0) = 1
    rw [Nat.zero_or, ite_eq_left rfl]
  map_mul' S T := funext fun U => by
    show (if (S.1 ||| T.1) ||| U = U then (1 : F) else 0) =
      (if S.1 ||| U = U then 1 else 0) * (if T.1 ||| U = U then 1 else 0)
    by_cases hS : S.1 ||| U = U <;> by_cases hT : T.1 ||| U = U <;>
      simp [hS, hT, or_or_eq_iff]

/-- The zeta map `ζ : F[2^[n], ∪] → (Fin (2^n) → F)` with `ζ(e_S)(U) := [S ⊆ U]`, a ring
homomorphism. -/
noncomputable def zeta (n : ℕ) (F : Type*) [Field F] :
    BooleanUnionSemilatticeAlgebras n F →ₐ[F] (Fin (2 ^ n) → F) :=
  MonoidAlgebra.lift F (Fin (2 ^ n) → F) (monoid n).Carrier (character n F)

/-- The zeta map sends the basis element `e_S` to the indicator `U ↦ [S ⊆ U]`. -/
theorem zeta_basis (n : ℕ) (F : Type*) [Field F] (a U : Fin (2 ^ n)) :
    zeta n F (basis n F a) U = if (a : ℕ) ||| U = U then 1 else 0 := by
  rw [basis, ListMonoid.basisOfLength_apply, ListMonoid.basis_apply, zeta,
    MonoidAlgebra.lift_single, one_smul]
  show (if (ListMonoid.equivFin _ |>.symm _).1 ||| (U : ℕ) = U then (1 : F) else 0) = _
  rw [ListMonoid.equivFin_symm_apply]
  simp only [monoid, List.get_eq_getElem, List.getElem_range]
  rfl

/-- The value of `ζ(x)` at `U` is the sum of the coefficients of `x` at the subsets of `U`. -/
theorem zeta_apply (n : ℕ) (F : Type*) [Field F] (x : BooleanUnionSemilatticeAlgebras n F)
    (U : Fin (2 ^ n)) :
    zeta n F x U = ∑ a, (basis n F).repr x a * if (a : ℕ) ||| U = U then 1 else 0 := by
  conv_lhs => rw [← (basis n F).sum_repr x]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, zeta_basis]

/-- The zeta map is injective: if `ζ(x) = 0`, then by induction on the number of `U`, the
coefficient of `e_U` in `x` is `ζ(x)(U) = 0` minus the coefficients at the proper subsets of `U`,
which have smaller numbers. -/
theorem zeta_injective (n : ℕ) (F : Type*) [Field F] : Function.Injective (zeta n F) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  suffices h : ∀ k, ∀ U : Fin (2 ^ n), (U : ℕ) = k → (basis n F).repr x U = 0 by
    rw [← (basis n F).sum_repr x]
    exact Finset.sum_eq_zero fun a _ => by rw [h a a rfl, zero_smul]
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro U hU
    have h0 := zeta_apply n F x U
    rw [hx, Pi.zero_apply, Finset.sum_eq_single U (fun a _ ha => ?_) (by simp)] at h0
    · rw [ite_eq_left (Nat.or_self U), mul_one] at h0
      exact h0.symm
    · by_cases h : (a : ℕ) ||| U = U
      · have hlt : (a : ℕ) < U := lt_of_le_of_ne (h ▸ Nat.left_le_or) fun h' => ha (Fin.ext h')
        rw [ih a (hU ▸ hlt) a rfl, zero_mul]
      · rw [ite_eq_right h, mul_zero]

/-- `F[2^[n], ∪]` is semisimple: the injective ring homomorphism `ζ` to the reduced ring
`Fin (2^n) → F` shows that it is reduced, and a reduced commutative algebra of finite dimension
over a field is semisimple. -/
theorem isSemisimple (n : ℕ) (F : Type*) [Field F] :
    IsSemisimple (BooleanUnionSemilatticeAlgebras n F) := by
  let _ : CommMonoid (monoid n).Carrier :=
    { (inferInstance : Monoid (monoid n).Carrier) with
      mul_comm := fun x y => Subtype.ext (Nat.or_comm x.1 y.1) }
  have : IsReduced (BooleanUnionSemilatticeAlgebras n F) := ⟨fun x hx =>
    zeta_injective n F (by rw [map_zero]; exact (hx.map (zeta n F)).eq_zero)⟩
  have : Module.Finite F (BooleanUnionSemilatticeAlgebras n F) :=
    Module.Finite.of_basis (basis n F)
  have : IsArtinianRing (BooleanUnionSemilatticeAlgebras n F) :=
    IsArtinianRing.of_finite F (BooleanUnionSemilatticeAlgebras n F)
  exact IsArtinianRing.isSemisimpleRing_of_isReduced (BooleanUnionSemilatticeAlgebras n F)

end BooleanUnionSemilatticeAlgebras

end Catalogue
