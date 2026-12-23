import Catalogue.Support.Combinatorial
import Mathlib.GroupTheory.Coxeter.Length

/-! The nilCoxeter algebras of finite Coxeter groups and their maps: O000262 (NilCoxeter algebras of
finite Coxeter groups), M000512 (NilCoxeter multiplication), M000810 (NilCoxeter algebra squaring),
M000811 (NilCoxeter algebra commutator), and M000905 (NilCoxeter algebra anti-involution).

A finite Coxeter system `(W, S)` is Mathlib's `CoxeterSystem M W` for a Coxeter matrix `M`, with its
length function `ℓ`, together with an enumeration `e : Fin d ≃ W` of the group, which gives the
basis `u_{e 0}, …, u_{e (d - 1)}`; the record orders the basis by the enumeration given with the
Coxeter system. The product `u_x u_y := u_{xy}` when `ℓ(xy) = ℓ(x) + ℓ(y)` and `0` otherwise is
associative with identity `u_1`, which makes the algebra a ring and an `F`-algebra. -/

namespace Catalogue

open OpenTanuki Module

namespace NilcoxeterAlgebras

/-- The structure constants of the nilCoxeter algebra in the basis `u_{e a}`:
`u_x u_y := u_{xy}` when `ℓ(xy) = ℓ(x) + ℓ(y)`, and `0` otherwise. -/
noncomputable def tensor {B : Type*} {M : CoxeterMatrix B} {W : Type*} [Group W] [DecidableEq W]
    (cs : CoxeterSystem M W) {d : ℕ} (e : Fin d ≃ W) (F : Type*) [Field F] : Tensor d d d F :=
  fun a b c =>
    if e a * e b = e c ∧ cs.length (e c) = cs.length (e a) + cs.length (e b) then 1 else 0

end NilcoxeterAlgebras

/-- The nilCoxeter algebra `NC(W)` of a finite Coxeter system `(W, S)` over a field `F`, with the
elements of `W` enumerated by `e`: the algebra with basis `u_w` for `w ∈ W` and product
`u_x u_y := u_{xy}` if `ℓ(xy) = ℓ(x) + ℓ(y)` and `0` otherwise. -/
abbrev NilcoxeterAlgebras {B : Type*} {M : CoxeterMatrix B} {W : Type*} [Group W] [DecidableEq W]
    (cs : CoxeterSystem M W) {d : ℕ} (e : Fin d ≃ W) (F : Type*) [Field F] : Type _ :=
  StructAlg F (NilcoxeterAlgebras.tensor cs e F)

/-- The basis `u_{e 0}, …, u_{e (d - 1)}` of `NC(W)`. -/
noncomputable def NilcoxeterAlgebras.basis {B : Type*} {M : CoxeterMatrix B} {W : Type*} [Group W]
    [DecidableEq W] (cs : CoxeterSystem M W) {d : ℕ} (e : Fin d ≃ W) (F : Type*) [Field F] :
    Basis (Fin d) F (NilcoxeterAlgebras cs e F) :=
  StructAlg.basis

namespace NilcoxeterAlgebras

variable {B : Type*} {M : CoxeterMatrix B} {W : Type*} [Group W] [DecidableEq W]
  (cs : CoxeterSystem M W) {d : ℕ} (e : Fin d ≃ W) {F : Type*} [Field F]

/-- The structure constants vanish unless the third index is that of the product. -/
theorem tensor_of_ne {a b c : Fin d} (h : e c ≠ e a * e b) : tensor cs e F a b c = 0 := by
  simp [tensor, Ne.symm h]

/-- The basis element `u_1` is a left identity. -/
theorem tensor_one_left (j k : Fin d) : tensor cs e F (e.symm 1) j k = if j = k then 1 else 0 := by
  by_cases h : j = k
  · subst h
    simp [tensor]
  · simp [tensor, e.apply_eq_iff_eq, h]

/-- The basis element `u_1` is a right identity. -/
theorem tensor_one_right (i k : Fin d) :
    tensor cs e F i (e.symm 1) k = if i = k then 1 else 0 := by
  by_cases h : i = k
  · subst h
    simp [tensor]
  · simp [tensor, e.apply_eq_iff_eq, h]

/-- The structure constants satisfy the associativity equations: both bracketings of
`u_x u_y u_z` are `u_{xyz}` when `ℓ(xyz) = ℓ(x) + ℓ(y) + ℓ(z)` and `0` otherwise. -/
theorem tensor_assoc (i j k l : Fin d) :
    ∑ m, tensor cs e F i j m * tensor cs e F m k l =
      ∑ m, tensor cs e F j k m * tensor cs e F i m l := by
  rw [Finset.sum_eq_single (e.symm (e i * e j))
      (fun m _ hm => by rw [tensor_of_ne cs e (fun h => hm (by simp [← h])), zero_mul])
      (by simp),
    Finset.sum_eq_single (e.symm (e j * e k))
      (fun m _ hm => by rw [tensor_of_ne cs e (fun h => hm (by simp [← h])), zero_mul])
      (by simp)]
  simp only [tensor, Equiv.apply_symm_apply, true_and, mul_ite, mul_one, mul_zero]
  have h₁ := cs.length_mul_le (e i * e j) (e k)
  have h₂ := cs.length_mul_le (e i) (e j)
  have h₃ := cs.length_mul_le (e i) (e j * e k)
  have h₄ := cs.length_mul_le (e j) (e k)
  rw [← mul_assoc] at h₃
  by_cases hw : e i * e j * e k = e l
  · simp only [hw, ← mul_assoc, true_and]
    rw [hw] at h₁ h₃
    split_ifs <;> first | rfl | omega
  · have hw' : ¬e i * (e j * e k) = e l := by rwa [← mul_assoc]
    simp [hw, hw']

end NilcoxeterAlgebras

/-- `NC(W)` is an associative ring with identity `u_1`. -/
noncomputable instance NilcoxeterAlgebras.instRing {B : Type*} {M : CoxeterMatrix B} {W : Type*}
    [Group W] [DecidableEq W] (cs : CoxeterSystem M W) {d : ℕ} (e : Fin d ≃ W) (F : Type*)
    [Field F] : Ring (NilcoxeterAlgebras cs e F) :=
  StructAlg.ring (StructAlg.basis (e.symm 1))
    (StructAlg.basis_mul_of_tensor (NilcoxeterAlgebras.tensor_one_left cs e))
    (StructAlg.mul_basis_of_tensor (NilcoxeterAlgebras.tensor_one_right cs e))
    (StructAlg.mul_assoc_of_tensor (NilcoxeterAlgebras.tensor_assoc cs e))

/-- `NC(W)` is an associative unital `F`-algebra. -/
noncomputable instance NilcoxeterAlgebras.instAlgebra {B : Type*} {M : CoxeterMatrix B}
    {W : Type*} [Group W] [DecidableEq W] (cs : CoxeterSystem M W) {d : ℕ} (e : Fin d ≃ W)
    (F : Type*) [Field F] : Algebra F (NilcoxeterAlgebras cs e F) :=
  Algebra.ofModule smul_mul_assoc mul_smul_comm

/-- NilCoxeter multiplication, the bilinear map `(x, y) ↦ xy` of `NC(W)`. -/
noncomputable def nilcoxeterMultiplication {B : Type*} {M : CoxeterMatrix B} {W : Type*} [Group W]
    [DecidableEq W] (cs : CoxeterSystem M W) {d : ℕ} (e : Fin d ≃ W) (F : Type*) [Field F] :
    NilcoxeterAlgebras cs e F →ₗ[F] NilcoxeterAlgebras cs e F →ₗ[F] NilcoxeterAlgebras cs e F :=
  LinearMap.mul F (NilcoxeterAlgebras cs e F)

/-- Squaring in `NC(W)`, `x ↦ x^2 := xx`: the coordinates of `x^2` in the basis `u_{e a}` as
polynomials in the coordinates of `x`. -/
noncomputable def nilcoxeterSquaring {B : Type*} {M : CoxeterMatrix B} {W : Type*} [Group W]
    [DecidableEq W] (cs : CoxeterSystem M W) {d : ℕ} (e : Fin d ≃ W) (F : Type*) [Field F] :
    Fin d → MvPolynomial (Fin d) F :=
  diagonalPolynomial (NilcoxeterAlgebras.basis cs e F) (NilcoxeterAlgebras.basis cs e F)
    (LinearMap.mul F (NilcoxeterAlgebras cs e F))

/-- The commutator of `NC(W)`, the bilinear map `(x, y) ↦ xy - yx`. -/
noncomputable def nilcoxeterCommutator {B : Type*} {M : CoxeterMatrix B} {W : Type*} [Group W]
    [DecidableEq W] (cs : CoxeterSystem M W) {d : ℕ} (e : Fin d ≃ W) (F : Type*) [Field F] :
    NilcoxeterAlgebras cs e F →ₗ[F] NilcoxeterAlgebras cs e F →ₗ[F] NilcoxeterAlgebras cs e F :=
  LinearMap.mul F (NilcoxeterAlgebras cs e F) - (LinearMap.mul F (NilcoxeterAlgebras cs e F)).flip

/-- The anti-involution `x* := ∑_w x_w u_{w⁻¹}` of `NC(W)`: the linear map that sends `u_w` to the
sum of the basis elements `u_v` with `v = w⁻¹`, which is `u_{w⁻¹}`. -/
noncomputable def nilcoxeterAntiInvolution {B : Type*} {M : CoxeterMatrix B} {W : Type*} [Group W]
    [DecidableEq W] (cs : CoxeterSystem M W) {d : ℕ} (e : Fin d ≃ W) (F : Type*) [Field F] :
    NilcoxeterAlgebras cs e F →ₗ[F] NilcoxeterAlgebras cs e F :=
  basisRelabel (NilcoxeterAlgebras.basis cs e F) fun a c => decide (e c = (e a)⁻¹)

end Catalogue
