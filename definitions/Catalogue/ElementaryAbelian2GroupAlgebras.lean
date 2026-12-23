import Catalogue.Support.GroupsTransforms
import Mathlib.Data.Nat.Bitwise

/-! The group algebras of the elementary abelian 2-groups and their maps: O000009 (Group algebras
of elementary abelian 2-groups), M000015 (Dyadic convolution), M000016 (Walsh-Hadamard
transform), and M000615 (Elementary abelian 2-group algebra squaring).

The group `C_2^n` is `𝔽_2^n = Fin n → ZMod 2` under addition, the bitwise exclusive or, written
multiplicatively, and `R[C_2^n]` is Mathlib's `MonoidAlgebra`. The record fixes no order of the
basis `e_g`; it is ordered here lexicographically in the bit strings `g = (g_1, …, g_n)`, the
order of the record O000356 of which this is the specialization to the sizes `(2, …, 2)`, so
that `e_g` has the index `∑ k, g_k 2^{n-k}`. In this order the structure tensor is the library's
dyadic convolution tensor, and the Walsh-Hadamard transform is the library's Walsh-Hadamard
matrix applied to the coordinates, with its values `x̂_h` in the same order of `h`. -/

namespace Catalogue

open OpenTanuki Module

/-- The group algebra `R[C_2^n]` of the elementary abelian group of order `2^n` over a
commutative ring `R`: the free `R`-module with basis `e_g` for the bit strings `g ∈ 𝔽_2^n` and
product `e_g e_h := e_{g ⊕ h}`. -/
abbrev ElementaryAbelian2GroupAlgebras (n : ℕ) (R : Type*) [CommRing R] : Type _ :=
  MonoidAlgebra R (Multiplicative (Fin n → ZMod 2))

/-- The numbering of the bit strings `g = (g_1, …, g_n)` in lexicographic order, in which `g` has
the number `∑ k, g_k 2^{n-k}`. -/
def ElementaryAbelian2GroupAlgebras.index (n : ℕ) : (Fin n → ZMod 2) ≃ Fin (2 ^ n) :=
  (Tensor.powerIndex 2 n).symm

/-- The basis `e_g` of `R[C_2^n]`, with the bit strings `g` in lexicographic order. -/
noncomputable def ElementaryAbelian2GroupAlgebras.basis (n : ℕ) (R : Type*) [CommRing R] :
    Basis (Fin (2 ^ n)) R (ElementaryAbelian2GroupAlgebras n R) :=
  (MonoidAlgebra.basis _ R).reindex
    (Multiplicative.toAdd.trans (ElementaryAbelian2GroupAlgebras.index n))

/-- The basis element of index `i` is `e_g` for the bit string `g` with number `i`. -/
theorem ElementaryAbelian2GroupAlgebras.basis_apply (n : ℕ) (R : Type*) [CommRing R]
    (i : Fin (2 ^ n)) : ElementaryAbelian2GroupAlgebras.basis n R i =
      MonoidAlgebra.single (Multiplicative.ofAdd ((ElementaryAbelian2GroupAlgebras.index n).symm i)) 1 := by
  simp [ElementaryAbelian2GroupAlgebras.basis]

/-- Appending the bits `a, b < 2` to `u, v` commutes with the bitwise exclusive or. -/
private theorem xor_add_two_mul (a b u v : ℕ) (ha : a < 2) (hb : b < 2) :
    (a + 2 * u) ^^^ (b + 2 * v) = (a ^^^ b) + 2 * (u ^^^ v) := by
  have key := Nat.xor_bit (decide (a = 1)) u (decide (b = 1)) v
  simp only [Nat.bit_val] at key
  rw [add_comm a, add_comm b, add_comm (a ^^^ b)]
  interval_cases a <;> interval_cases b <;> simpa using key

/-- The sum in `ZMod 2` is the exclusive or of the bits. -/
private theorem val_add_zmod_two (x y : ZMod 2) : (x + y).val = x.val ^^^ y.val := by
  revert x y
  decide

/-- The number of a bit string of length `n + 1` is twice the number of its first `n` bits plus its
last bit. -/
theorem ElementaryAbelian2GroupAlgebras.index_succ (n : ℕ) (g : Fin (n + 1) → ZMod 2) :
    (ElementaryAbelian2GroupAlgebras.index (n + 1) g : ℕ) =
      (g (Fin.last n)).val + 2 * ElementaryAbelian2GroupAlgebras.index n (Fin.init g) := rfl

/-- The number of the sum `g ⊕ h` of two bit strings is the bitwise exclusive or of their
numbers. -/
theorem ElementaryAbelian2GroupAlgebras.index_add :
    ∀ (n : ℕ) (g h : Fin n → ZMod 2),
      (ElementaryAbelian2GroupAlgebras.index n (g + h) : ℕ) =
        (ElementaryAbelian2GroupAlgebras.index n g : ℕ) ^^^ ElementaryAbelian2GroupAlgebras.index n h
  | 0, _, _ => by
    simp only [Fin.val_eq_zero, Nat.zero_xor]
  | n + 1, g, h => by
    rw [ElementaryAbelian2GroupAlgebras.index_succ, ElementaryAbelian2GroupAlgebras.index_succ,
      ElementaryAbelian2GroupAlgebras.index_succ, show Fin.init (g + h) = Fin.init g + Fin.init h from rfl,
      ElementaryAbelian2GroupAlgebras.index_add n, Pi.add_apply, val_add_zmod_two,
      xor_add_two_mul _ _ _ _ (ZMod.val_lt _) (ZMod.val_lt _)]

/-- The structure tensor of `R[C_2^n]` in the lexicographic basis is the dyadic convolution
tensor, `e_i e_j = e_{i ⊕ j}` with `⊕` the bitwise exclusive or of the indices. -/
theorem ElementaryAbelian2GroupAlgebras.structureTensor_basis (n : ℕ) (R : Type*) [CommRing R] :
    structureTensor (ElementaryAbelian2GroupAlgebras.basis n R) = Tensor.dyadicConvolution n := by
  rw [ElementaryAbelian2GroupAlgebras.basis, structureTensor_monoidAlgebra]
  funext i j o
  simp only [Tensor.groupAlgebra, Tensor.twistedGroup, Tensor.dyadicConvolution, Equiv.symm_trans_apply,
    Multiplicative.toAdd_symm_eq]
  congr 1
  apply propext
  rw [← ofAdd_add, EmbeddingLike.apply_eq_iff_eq,
    ← (ElementaryAbelian2GroupAlgebras.index n).injective.eq_iff, Equiv.apply_symm_apply,
    Fin.ext_iff, ElementaryAbelian2GroupAlgebras.index_add, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]

/-- Dyadic convolution, the multiplication `(x, y) ↦ xy` of `R[C_2^n]`, whose coordinates are
`z_h := ∑ g, x_g y_{g ⊕ h}`. -/
noncomputable def dyadicConvolution (n : ℕ) (R : Type*) [CommRing R] :
    ElementaryAbelian2GroupAlgebras n R →ₗ[R] ElementaryAbelian2GroupAlgebras n R →ₗ[R]
      ElementaryAbelian2GroupAlgebras n R :=
  LinearMap.mul R (ElementaryAbelian2GroupAlgebras n R)

/-- The Walsh-Hadamard transform `x ↦ x̂` with `x̂_h := ∑ g, (-1)^{g · h} x_g` for `h ∈ 𝔽_2^n`,
where `g · h := g_1 h_1 + ⋯ + g_n h_n` modulo `2`. In the lexicographic numbering `(-1)^{g · h}`
is the entry of the library's Walsh-Hadamard matrix at the numbers of `h` and `g`, and the values
`x̂_h` are listed in the same order. -/
noncomputable def walshHadamardTransform (n : ℕ) (R : Type*) [CommRing R] :
    ElementaryAbelian2GroupAlgebras n R →ₗ[R] (Fin (2 ^ n) → R) :=
  (walshHadamard n : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R).mulVecLin ∘ₗ
    (ElementaryAbelian2GroupAlgebras.basis n R).equivFun.toLinearMap

/-- The binary digit of weight `2^b` of the number of a bit string `g` is `g_{n-b}`, the entry of
`g` at the reversed position `Fin.rev b`. -/
theorem ElementaryAbelian2GroupAlgebras.testBit_index :
    ∀ (n : ℕ) (g : Fin n → ZMod 2) (b : Fin n),
      (ElementaryAbelian2GroupAlgebras.index n g : ℕ).testBit b = decide (g (Fin.rev b) = 1)
  | 0, _, b => b.elim0
  | n + 1, g, b => by
    rw [ElementaryAbelian2GroupAlgebras.index_succ]
    have ha := ZMod.val_lt (g (Fin.last n))
    induction b using Fin.cases with
    | zero =>
      rw [Fin.val_zero, Nat.testBit_zero, Fin.rev_zero]
      congr 1
      apply propext
      rw [show ((g (Fin.last n)).val + 2 * _) % 2 = (g (Fin.last n)).val by omega]
      generalize g (Fin.last n) = a
      revert a
      decide
    | succ b =>
      rw [Fin.val_succ, Nat.testBit_succ, Fin.rev_succ,
        show ((g (Fin.last n)).val + 2 * (ElementaryAbelian2GroupAlgebras.index n (Fin.init g) : ℕ)) / 2 =
          ElementaryAbelian2GroupAlgebras.index n (Fin.init g) by omega,
        ElementaryAbelian2GroupAlgebras.testBit_index n (Fin.init g) b]
      rfl

/-- The entry of the library's Walsh-Hadamard matrix at the numbers of `h` and `g` is
`(-1)^{g · h}` with `g · h := g_1 h_1 + ⋯ + g_n h_n` modulo `2`. -/
theorem ElementaryAbelian2GroupAlgebras.walshHadamard_index (n : ℕ) (R : Type*) [CommRing R]
    (g h : Fin n → ZMod 2) :
    (walshHadamard n : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) (ElementaryAbelian2GroupAlgebras.index n h)
      (ElementaryAbelian2GroupAlgebras.index n g) = (-1) ^ (∑ k, g k * h k).val := by
  simp only [walshHadamard, ElementaryAbelian2GroupAlgebras.testBit_index]
  rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := (∑ k, g k * h k).val)]
  congr 1
  have e1 : (∑ b : Fin n, if (decide (h (Fin.rev b) = 1) && decide (g (Fin.rev b) = 1)) = true
      then 1 else 0) = ∑ k, (g k).val * (h k).val := by
    rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Fin.revPerm_apply, Fin.rev_rev]
    generalize g k = a
    generalize h k = c
    revert a c
    decide
  have e2 : (∑ k, g k * h k).val = (∑ k, (g k).val * (h k).val) % 2 := by
    rw [← ZMod.val_natCast 2]
    push_cast
    simp only [ZMod.natCast_val, ZMod.cast_id', id_eq]
  rw [e1, e2, Nat.mod_mod]

/-- The Walsh-Hadamard transform has the coordinates `x̂_h = ∑ g, (-1)^{g · h} x_g`. -/
theorem walshHadamardTransform_apply (n : ℕ) (R : Type*) [CommRing R]
    (x : ElementaryAbelian2GroupAlgebras n R) (h : Fin n → ZMod 2) :
    walshHadamardTransform n R x (ElementaryAbelian2GroupAlgebras.index n h) =
      ∑ g, (-1) ^ (∑ k, g k * h k).val * x.coeff (Multiplicative.ofAdd g) := by
  simp only [walshHadamardTransform, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Basis.equivFun_apply]
  rw [← Equiv.sum_comp (ElementaryAbelian2GroupAlgebras.index n)]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [ElementaryAbelian2GroupAlgebras.walshHadamard_index, ElementaryAbelian2GroupAlgebras.basis,
    reindexBasis_repr, Equiv.symm_trans_apply, Equiv.symm_apply_apply, Multiplicative.toAdd_symm_eq]

/-- Squaring `x ↦ x^2 := xx` in `R[C_2^n]`, with the coordinates `z_h := ∑ g, x_g x_{g ⊕ h}`: the
coordinates of `x^2` in the lexicographic basis as polynomials in the coordinates of `x`. -/
noncomputable def elementaryAbelian2GroupAlgebraSquaring (n : ℕ) (R : Type*) [CommRing R] :
    Fin (2 ^ n) → MvPolynomial (Fin (2 ^ n)) R :=
  diagonalPolynomial (ElementaryAbelian2GroupAlgebras.basis n R)
    (ElementaryAbelian2GroupAlgebras.basis n R) (LinearMap.mul R (ElementaryAbelian2GroupAlgebras n R))

end Catalogue
