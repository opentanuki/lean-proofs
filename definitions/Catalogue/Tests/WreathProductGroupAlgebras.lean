import Catalogue.WreathProductGroupAlgebras
import Catalogue.Tests.SymmetricGroupAlgebras

/-! Checks of the definitions of O000360, M001283, and M001284 against the records, with values
computed outside Lean from the records' text for `C_2 ≀ S_2`, the hyperoctahedral group of order
`8`: the lexicographic order of the elements `(g_1, g_2; σ)`, the multiplication table for
`(g; σ)(h; τ) = (g_1 h_{σ⁻¹(1)}, g_2 h_{σ⁻¹(2)}; στ)`, and the Fourier transform of
`∑ t, (t + 1) e_t` for the representation by signed permutation matrices over `ℚ`; and for
`S_3 ≀ S_3`, where `G` is not abelian and `S_3` has elements with `σ ≠ σ⁻¹`, the numbers of three
elements and a product of two basis elements, which would change if `h_{σ(i)}` replaced
`h_{σ⁻¹(i)}`, if `(σ · h) g` replaced `g (σ · h)`, or if `τσ` replaced `στ`. -/

namespace Catalogue.Tests.WreathProductGroupAlgebras

open Catalogue OpenTanuki Module

/-- The group `C_2`, written multiplicatively, listed as `0, 1`. -/
abbrev C2 : Type := Multiplicative (Fin 2)

/-- The order `0, 1` of `C_2`. -/
def e2 : C2 ≃ Fin 2 := Multiplicative.toAdd

/-! The permutations of `S_2` in lexicographic order are `id, (1 2)`. -/

/-- The lexicographic order of one-line notations of length 2. -/
theorem lex_lt_iff (f g : Fin 2 → Fin 2) :
    toLex f < toLex g ↔ ∃ i, (∀ j, j < i → f j = g j) ∧ f i < g i := Iff.rfl

/-- `2! = 2`. -/
theorem fact2 : Nat.factorial 2 = 2 := rfl

/-- The permutations of `S_2` in lexicographic order are `id, (1 2)`. -/
theorem order_symm_S2 (t : Fin 2) :
    (SymmetricGroupAlgebras.order 2).symm (Fin.cast fact2.symm t) = ![1, Equiv.swap 0 1] t := by
  have hmono : ∀ a b : Fin 2, a < b →
      toLex ⇑(![1, Equiv.swap 0 1] a : Equiv.Perm (Fin 2)) < toLex ⇑(![1, Equiv.swap 0 1] b : Equiv.Perm (Fin 2)) := by
    simp only [lex_lt_iff]
    decide
  have h := Finset.orderEmbOfFin_unique (SymmetricGroupAlgebras.card_oneLineNotations 2)
    (f := fun s => toLex ⇑(![1, Equiv.swap 0 1] (Fin.cast fact2 s) : Equiv.Perm (Fin 2)))
    (fun s => Finset.mem_image_of_mem _ (Finset.mem_univ _))
    (fun a b hab => hmono _ _ hab)
  apply SymmetricGroupAlgebras.oneLine_injective 2
  simp only [SymmetricGroupAlgebras.order_symm_apply, ← h, Fin.cast_cast, Fin.cast_eq_self]

/-- The numbers of `id` and `(1 2)` are `0` and `1`. -/
theorem order_S2 (t : Fin 2) :
    (SymmetricGroupAlgebras.order 2 (![1, Equiv.swap 0 1] t) : ℕ) = t := by
  rw [← order_symm_S2, Equiv.apply_symm_apply, Fin.val_cast]

/-- The tuples `(g_1, g_2)` of the listed elements. -/
def Wg : Fin 8 → Fin 2 → C2 :=
  ![![Multiplicative.ofAdd 0, Multiplicative.ofAdd 0], ![Multiplicative.ofAdd 0, Multiplicative.ofAdd 0],
    ![Multiplicative.ofAdd 0, Multiplicative.ofAdd 1], ![Multiplicative.ofAdd 0, Multiplicative.ofAdd 1],
    ![Multiplicative.ofAdd 1, Multiplicative.ofAdd 0], ![Multiplicative.ofAdd 1, Multiplicative.ofAdd 0],
    ![Multiplicative.ofAdd 1, Multiplicative.ofAdd 1], ![Multiplicative.ofAdd 1, Multiplicative.ofAdd 1]]

/-- The numbers of the permutations of the listed elements. -/
def Ws : Fin 8 → Fin 2 := ![0, 1, 0, 1, 0, 1, 0, 1]

/-- The elements `(g_1, g_2; σ)` of `C_2 ≀ S_2` in lexicographic order. -/
def W (t : Fin 8) : WreathProduct C2 2 := ⟨Wg t, ![1, Equiv.swap 0 1] (Ws t)⟩

/-- `C_2 ≀ S_2` has order `2^2 · 2! = 8`. -/
theorem fact8 : 8 = 2 ^ 2 * Nat.factorial 2 := rfl

/-- The element of number `t` is `W t`. -/
theorem order_W (t : Fin 8) : (WreathProductGroupAlgebras.order C2 2 e2 (W t) : ℕ) = t := by
  rw [WreathProductGroupAlgebras.order_apply]
  change (SymmetricGroupAlgebras.order 2 (![1, Equiv.swap 0 1] (Ws t)) : ℕ) +
    Nat.factorial 2 * ((Tensor.powerIndex 2 2).symm fun i => e2 (Wg t i) : ℕ) = t
  rw [order_S2]
  revert t
  decide

/-- The element of number `t` is `W t`. -/
theorem order_symm_W (t : Fin 8) : (WreathProductGroupAlgebras.order C2 2 e2).symm (Fin.cast fact8 t) = W t := by
  rw [Equiv.symm_apply_eq]
  exact Fin.ext (by rw [order_W, Fin.val_cast])

/-- The multiplication table of `C_2 ≀ S_2` in this order. -/
def table8 : Fin 8 → Fin 8 → Fin 8 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7], ![1, 0, 5, 4, 3, 2, 7, 6], ![2, 3, 0, 1, 6, 7, 4, 5],
    ![3, 2, 7, 6, 1, 0, 5, 4], ![4, 5, 6, 7, 0, 1, 2, 3], ![5, 4, 1, 0, 7, 6, 3, 2],
    ![6, 7, 4, 5, 2, 3, 0, 1], ![7, 6, 3, 2, 5, 4, 1, 0]]

/-- The products of the listed elements follow `table8`. -/
theorem W_table : ∀ s t, W s * W t = W (table8 s t) := by
  decide +kernel

example (R : Type*) [CommRing R] (s t : Fin 8) :
    wreathProductGroupAlgebraMultiplication C2 2 R
        (WreathProductGroupAlgebras.basis C2 2 R e2 (Fin.cast fact8 s))
        (WreathProductGroupAlgebras.basis C2 2 R e2 (Fin.cast fact8 t)) =
      WreathProductGroupAlgebras.basis C2 2 R e2 (Fin.cast fact8 (table8 s t)) := by
  simp only [wreathProductGroupAlgebraMultiplication, LinearMap.mul_apply',
    WreathProductGroupAlgebras.basis_apply, order_symm_W, MonoidAlgebra.single_mul_single, one_mul,
    W_table]

/-! The Fourier transform for the representation of `C_2 ≀ S_2` by the signed permutation
matrices `(g; σ) ↦ diag((-1)^{g_i}) P_σ`, with `P_σ e_j = e_{σ(j)}`. -/

/-- Every element of `C_2 ≀ S_2` is listed. -/
theorem W_surjective (w : WreathProduct C2 2) : ∃ t, W t = w :=
  ⟨Fin.cast fact8.symm (WreathProductGroupAlgebras.order C2 2 e2 w), by
    rw [← order_symm_W, Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]⟩

/-- The signed permutation matrices of the listed elements. -/
def signedPerm : Fin 8 → Matrix (Fin 2) (Fin 2) ℚ :=
  ![!![1, 0; 0, 1], !![0, 1; 1, 0], !![1, 0; 0, -1], !![0, 1; -1, 0], !![-1, 0; 0, 1],
    !![0, -1; 1, 0], !![-1, 0; 0, -1], !![0, -1; -1, 0]]

/-- The signed permutation matrices are multiplicative. -/
theorem signedPerm_mul : ∀ s t, signedPerm (table8 s t) = signedPerm s * signedPerm t := by
  decide +kernel

/-- The representation by signed permutation matrices. -/
noncomputable def signedPermHom : WreathProduct C2 2 →* Matrix (Fin 2) (Fin 2) ℚ where
  toFun w := signedPerm (Fin.cast fact8.symm (WreathProductGroupAlgebras.order C2 2 e2 w))
  map_one' := by
    rw [show (1 : WreathProduct C2 2) = W 0 by decide +kernel]
    rw [show Fin.cast fact8.symm (WreathProductGroupAlgebras.order C2 2 e2 (W 0)) = 0 from
      Fin.ext (by rw [Fin.val_cast, order_W])]
    decide +kernel
  map_mul' v w := by
    obtain ⟨s, rfl⟩ := W_surjective v
    obtain ⟨t, rfl⟩ := W_surjective w
    have h : ∀ u, Fin.cast fact8.symm (WreathProductGroupAlgebras.order C2 2 e2 (W u)) = u :=
      fun u => Fin.ext (by rw [Fin.val_cast, order_W])
    rw [W_table, h, h, h, signedPerm_mul]

/-- The transform of `∑ t, (t + 1) e_t` is `∑ t, (t + 1) ρ(w_t) = (-8 -8; -4 -4)`. -/
example : wreathProductFourierTransform C2 2 ℚ 1 (fun _ => 2) (fun _ => signedPermHom)
    (∑ t : Fin 8, ((t : ℕ) + 1 : ℚ) • WreathProductGroupAlgebras.basis C2 2 ℚ e2 (Fin.cast fact8 t)) 0 =
      !![-8, -8; -4, -4] := by
  have h : ∀ u, Fin.cast fact8.symm (WreathProductGroupAlgebras.order C2 2 e2 (W u)) = u :=
    fun u => Fin.ext (by rw [Fin.val_cast, order_W])
  simp only [wreathProductFourierTransform, groupAlgebraFourierTransform, map_sum, map_smul,
    WreathProductGroupAlgebras.basis_apply, order_symm_W, Finset.sum_apply, Pi.smul_apply,
    matrixValuesExtension_single, one_smul, signedPermHom, MonoidHom.coe_mk, OneHom.coe_mk, h]
  decide +kernel

/-! ### The wreath product `S_3 ≀ S_3` -/

open Catalogue.Tests.SymmetricGroupAlgebras in
/-- The order of `G = S_3`: the lexicographic order of the one-line notations. -/
noncomputable def e6 : Equiv.Perm (Fin 3) ≃ Fin 6 :=
  (SymmetricGroupAlgebras.order 3).trans (finCongr fact3)

open Catalogue.Tests.SymmetricGroupAlgebras in
/-- The permutation `perms3 s` has the number `s` in the order `e6`. -/
theorem e6_perms3 (s : Fin 6) : e6 (perms3 s) = s := by
  simp only [e6, Equiv.trans_apply, order_perms3, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]

open Catalogue.Tests.SymmetricGroupAlgebras in
/-- The element `(g_1, g_2, g_3; σ)` of `S_3 ≀ S_3` whose entries are the permutations with the
numbers `a 0, a 1, a 2` and `s`. -/
def V (a : Fin 3 → Fin 6) (s : Fin 6) : WreathProduct (Equiv.Perm (Fin 3)) 3 :=
  ⟨fun i => perms3 (a i), perms3 s⟩

open Catalogue.Tests.SymmetricGroupAlgebras in
/-- The number of `V a s` is `((a_0 · 6 + a_1) · 6 + a_2) · 6 + s`. -/
theorem order_V (a : Fin 3 → Fin 6) (s : Fin 6) :
    (WreathProductGroupAlgebras.order _ 3 e6 (V a s) : ℕ) =
      SymmetricGroupAlgebras.order 3 (perms3 s) +
        Nat.factorial 3 * (Tensor.powerIndex 6 3).symm a := by
  rw [WreathProductGroupAlgebras.order_apply]
  simp only [V, e6_perms3]

open Catalogue.Tests.SymmetricGroupAlgebras in
/-- The numbers of the three elements of the product test, computed outside Lean from the
lexicographic orders: `339`, `583`, and `212`. -/
theorem numbers :
    (WreathProductGroupAlgebras.order _ 3 e6 (V ![1, 3, 2] 3) : ℕ) = 339 ∧
      (WreathProductGroupAlgebras.order _ 3 e6 (V ![2, 4, 1] 1) : ℕ) = 583 ∧
      (WreathProductGroupAlgebras.order _ 3 e6 (V ![0, 5, 5] 2) : ℕ) = 212 := by
  simp only [order_V, order_perms3, Fin.val_cast]
  decide

open Catalogue.Tests.SymmetricGroupAlgebras in
/-- The product `(g; σ)(h; τ) = (g_i h_{σ⁻¹(i)}; στ)` of the two elements, computed outside Lean
from the record's formula. -/
theorem V_mul : V ![1, 3, 2] 3 * V ![2, 4, 1] 1 = V ![0, 5, 5] 2 := by
  decide +kernel

/-- The product of the basis elements of numbers `339` and `583` of `R[S_3 ≀ S_3]` is the basis
element of number `212`. -/
example (R : Type*) [CommRing R] :
    WreathProductGroupAlgebras.basis _ 3 R e6 ⟨339, by decide⟩ *
        WreathProductGroupAlgebras.basis _ 3 R e6 ⟨583, by decide⟩ =
      WreathProductGroupAlgebras.basis _ 3 R e6 ⟨212, by decide⟩ := by
  obtain ⟨h1, h2, h3⟩ := numbers
  have s1 : (WreathProductGroupAlgebras.order _ 3 e6).symm ⟨339, by decide⟩ = V ![1, 3, 2] 3 :=
    (Equiv.symm_apply_eq _).mpr (Fin.ext h1.symm)
  have s2 : (WreathProductGroupAlgebras.order _ 3 e6).symm ⟨583, by decide⟩ = V ![2, 4, 1] 1 :=
    (Equiv.symm_apply_eq _).mpr (Fin.ext h2.symm)
  have s3 : (WreathProductGroupAlgebras.order _ 3 e6).symm ⟨212, by decide⟩ = V ![0, 5, 5] 2 :=
    (Equiv.symm_apply_eq _).mpr (Fin.ext h3.symm)
  simp only [WreathProductGroupAlgebras.basis_apply, s1, s2, s3, MonoidAlgebra.single_mul_single,
    one_mul, V_mul]

end Catalogue.Tests.WreathProductGroupAlgebras
