import Catalogue.Basic
import Catalogue.Properties.Support.Hypercomplex
import OpenTanuki.LinearAlgebra.InverseCertificate
import OpenTanuki.Structures.TableChecks
import OpenTanuki.Structures.MagmaAlgebra
import OpenTanuki.GroupTheory.GroupAlgebra

/-! An algebra decomposition certificate checks multiplication on the coordinate basis and
verifies the linear inverse. It applies to arbitrary bilinear products. A factor decomposition
certificate for the algebra `R[M]` of an enumerated magma has as target the block-diagonal tensor
of a family of factors, which is the structure tensor of their product; its check uses the
operation of the magma and multiplies within one block at a time, and an accepted certificate is
a ring isomorphism of `R[M]` with the product of the factors. -/

namespace OpenTanuki.Structures

open Catalogue
open scoped Matrix

/-- A proposed isomorphism of algebras given in their coordinate bases. -/
structure DecompositionCert (R : Type*) (m n : ℕ) where
  linear : MatrixInverseCert R m n

namespace DecompositionCert

variable {R : Type*} [CommRing R] [DecidableEq R] {m n : ℕ}
  (c : DecompositionCert R m n) (T : Tensor m m m R) (S : Tensor n n n R)

/-- Check the linear inverse and the preservation of every basis product. -/
def check : Bool :=
  c.linear.check && (OpTable.all fun i => OpTable.all fun j => decide
    (c.linear.forward *ᵥ T i j = S.eval (c.linear.forward.col i) (c.linear.forward.col j)))

private theorem check_iff : c.check T S = true ↔ c.linear.check = true ∧
    ∀ i j, c.linear.forward *ᵥ T i j = S.eval (c.linear.forward.col i) (c.linear.forward.col j) := by
  simp only [check, Bool.and_eq_true, OpTable.all_eq_true, decide_eq_true_eq]

/-- An accepted certificate is an additive and multiplicative equivalence of the algebras. -/
def sound (h : c.check T S = true) : StructAlg R T ≃+* StructAlg R S := by
  obtain ⟨hi, hm⟩ := (c.check_iff T S).mp h
  let e : StructAlg R T ≃ₗ[R] StructAlg R S :=
    StructAlg.equivFun.trans ((c.linear.linearEquiv hi).trans StructAlg.equivFun.symm)
  have hcol (i : Fin m) : e (StructAlg.basis i) = c.linear.forward.col i := by
    change c.linear.forward *ᵥ (StructAlg.basis i : StructAlg R T) = _
    have hb : (StructAlg.basis i : StructAlg R T) = Pi.single i 1 := by
      funext o
      simp [StructAlg.basis_apply, Pi.single_apply, eq_comm]
    rw [hb, Matrix.mulVec_single_one]
  let lhs := (LinearMap.mul R (StructAlg R T)).compr₂ e.toLinearMap
  let rhs := (LinearMap.mul R (StructAlg R S)).compl₁₂ e.toLinearMap e.toLinearMap
  have hprod : lhs = rhs := StructAlg.basis.ext fun i => StructAlg.basis.ext fun j => by
    change e (StructAlg.basis i * StructAlg.basis j) = e (StructAlg.basis i) * e (StructAlg.basis j)
    rw [hcol i, hcol j]
    change c.linear.forward *ᵥ (StructAlg.basis i * StructAlg.basis j : StructAlg R T) = _
    have hb : (StructAlg.basis i * StructAlg.basis j : StructAlg R T) = T i j :=
      StructAlg.ext (StructAlg.basis_mul_basis_apply i j)
    rw [hb]
    exact hm i j
  exact { e with
    map_add' := map_add e
    map_mul' := fun x y =>
      congrArg (fun p : StructAlg R T →ₗ[R] StructAlg R T →ₗ[R] StructAlg R S => p x y) hprod }

/-- The equivalence acts by the forward matrix of the certificate. -/
theorem sound_apply (h : c.check T S = true) (x : StructAlg R T) :
    c.sound T S h x = c.linear.forward *ᵥ x := rfl

/-- The equivalence is linear over the coefficient ring. -/
theorem sound_smul (h : c.check T S = true) (r : R) (x : StructAlg R T) :
    c.sound T S h (r • x) = r • c.sound T S h x := by
  exact (c.linear.linearEquiv ((c.check_iff T S).mp h).1).map_smul r (x : Fin m → R)

end DecompositionCert

section Factors

open GroupTheory

variable {R : Type*} [CommRing R] {k : ℕ} {n : Fin k → ℕ}

/-- The entry of the block-diagonal tensor at three indices given by block and position: the entry
of the common block, or `0` when the blocks differ. -/
def blockEntry (S : (i : Fin k) → Tensor (n i) (n i) (n i) R) (p q r : Σ i, Fin (n i)) : R :=
  if h : p.1 = r.1 ∧ q.1 = r.1 then
    S r.1 (Fin.cast (congrArg n h.1) p.2) (Fin.cast (congrArg n h.2) q.2) r.2
  else 0

theorem blockEntry_same (S : (i : Fin k) → Tensor (n i) (n i) (n i) R) (b : Fin k)
    (a₁ a₂ a : Fin (n b)) : blockEntry S ⟨b, a₁⟩ ⟨b, a₂⟩ ⟨b, a⟩ = S b a₁ a₂ a := by
  simp [blockEntry]

theorem blockEntry_left (S : (i : Fin k) → Tensor (n i) (n i) (n i) R) {b c : Fin k} (h : c ≠ b)
    (a₁ : Fin (n c)) (q : Σ i, Fin (n i)) (a : Fin (n b)) : blockEntry S ⟨c, a₁⟩ q ⟨b, a⟩ = 0 := by
  simp [blockEntry, h]

theorem blockEntry_middle (S : (i : Fin k) → Tensor (n i) (n i) (n i) R) {b c : Fin k}
    (h : c ≠ b) (p : Σ i, Fin (n i)) (a₂ : Fin (n c)) (a : Fin (n b)) :
    blockEntry S p ⟨c, a₂⟩ ⟨b, a⟩ = 0 := by
  simp [blockEntry, h]

/-- The block-diagonal tensor of a family of tensors, with the blocks in increasing order: the
structure tensor of the product of the algebras of the blocks. -/
def _root_.OpenTanuki.Tensor.blockSum (S : (i : Fin k) → Tensor (n i) (n i) (n i) R) :
    Tensor (∑ i, n i) (∑ i, n i) (∑ i, n i) R := fun p q r =>
  blockEntry S ((blockIndex k n).symm p) ((blockIndex k n).symm q) ((blockIndex k n).symm r)

theorem blockSum_blockIndex (S : (i : Fin k) → Tensor (n i) (n i) (n i) R)
    (p q r : Σ i, Fin (n i)) :
    Tensor.blockSum S (blockIndex k n p) (blockIndex k n q) (blockIndex k n r) =
      blockEntry S p q r := by
  simp only [Tensor.blockSum, Equiv.symm_apply_apply]

/-- The coordinates of a vector in one block. -/
def blockPart (x : Fin (∑ i, n i) → R) (b : Fin k) : Fin (n b) → R :=
  fun a => x (blockIndex k n ⟨b, a⟩)

private theorem sum_blockIndex (f : Fin (∑ i, n i) → R) :
    ∑ p, f p = ∑ b, ∑ a : Fin (n b), f (blockIndex k n ⟨b, a⟩) := by
  rw [← Equiv.sum_comp (blockIndex k n), Fintype.sum_sigma]

/-- The bilinear map of the block-diagonal tensor multiplies within each block. -/
theorem blockSum_eval (S : (i : Fin k) → Tensor (n i) (n i) (n i) R)
    (x y : Fin (∑ i, n i) → R) (b : Fin k) :
    blockPart ((Tensor.blockSum S).eval x y) b = (S b).eval (blockPart x b) (blockPart y b) := by
  funext a
  simp only [blockPart, Tensor.eval]
  rw [sum_blockIndex, Finset.sum_eq_single b]
  · refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [sum_blockIndex, Finset.sum_eq_single b]
    · refine Finset.sum_congr rfl fun a₂ _ => ?_
      rw [blockSum_blockIndex, blockEntry_same]
    · intro c _ hc
      refine Finset.sum_eq_zero fun a₂ _ => ?_
      rw [blockSum_blockIndex, blockEntry_middle S hc, zero_mul, zero_mul]
    · exact fun h => absurd (Finset.mem_univ b) h
  · intro c _ hc
    refine Finset.sum_eq_zero fun a₁ _ => Finset.sum_eq_zero fun q _ => ?_
    obtain ⟨q', rfl⟩ := (blockIndex k n).surjective q
    rw [blockSum_blockIndex, blockEntry_left S hc, zero_mul, zero_mul]
  · exact fun h => absurd (Finset.mem_univ b) h

/-- The algebra of the block-diagonal tensor is the product of the algebras of the blocks. -/
def blockSumRingEquiv (S : (i : Fin k) → Tensor (n i) (n i) (n i) R) :
    StructAlg R (Tensor.blockSum S) ≃+* ((i : Fin k) → StructAlg R (S i)) where
  toFun x b := blockPart (StructAlg.equivFun x) b
  invFun y := StructAlg.equivFun.symm fun p =>
    y ((blockIndex k n).symm p).1 ((blockIndex k n).symm p).2
  left_inv x := by
    funext p
    simp only [blockPart, Sigma.eta, Equiv.apply_symm_apply]
    rfl
  right_inv y := by
    funext b a
    simp only [blockPart]
    rw [LinearEquiv.apply_symm_apply, Equiv.symm_apply_apply]
  map_mul' x y := by
    funext b
    exact blockSum_eval S x y b
  map_add' x y := rfl

/-- A factor decomposition certificate: the forward matrix from the coordinates of the source to
the concatenated coordinates of the factors, with its inverse. -/
structure FactorDecompositionCert (R : Type*) (m : ℕ) (n : Fin k → ℕ) where
  linear : MatrixInverseCert R m (∑ i, n i)

namespace FactorDecompositionCert

variable {m : ℕ} (c : FactorDecompositionCert R m n) {M : Type*} [Mul M]

/-- The coordinates in the block `b` of the image of the basis element `j`. -/
def blockColumn (b : Fin k) (j : Fin m) : Fin (n b) → R :=
  fun a => c.linear.forward (blockIndex k n ⟨b, a⟩) j

/-- Check the inverse, and that the image of each product of basis elements is the product of the
images, computed in each block separately. -/
def checkMagma [DecidableEq R] (e : M ≃ Fin m) (S : (i : Fin k) → Tensor (n i) (n i) (n i) R) :
    Bool :=
  c.linear.check && (OpTable.all fun i => OpTable.all fun j => decide
    (∀ b, c.blockColumn b (e (e.symm i * e.symm j)) = (S b).eval (c.blockColumn b i) (c.blockColumn b j)))

/-- Check the products of the basis element `i` with all basis elements, block by block. -/
def checkMagmaRow [DecidableEq R] (e : M ≃ Fin m) (S : (i : Fin k) → Tensor (n i) (n i) (n i) R)
    (i : Fin m) : Bool :=
  OpTable.all fun j => decide
    (∀ b, c.blockColumn b (e (e.symm i * e.symm j)) = (S b).eval (c.blockColumn b i) (c.blockColumn b j))

/-- The check of a factor decomposition certificate is the check of its inverse and of each row. -/
theorem checkMagma_of_rows [DecidableEq R] {e : M ≃ Fin m}
    {S : (i : Fin k) → Tensor (n i) (n i) (n i) R} (hl : c.linear.check = true)
    (hr : ∀ i, c.checkMagmaRow e S i = true) : c.checkMagma e S = true := by
  simp only [checkMagma, Bool.and_eq_true]
  exact ⟨hl, OpTable.all_eq_true.mpr hr⟩

private theorem check_of_checkMagma [DecidableEq R] {e : M ≃ Fin m}
    {S : (i : Fin k) → Tensor (n i) (n i) (n i) R} (h : c.checkMagma e S = true) :
    DecompositionCert.check ⟨c.linear⟩ (tableTensor R e) (Tensor.blockSum S) = true := by
  simp only [checkMagma, Bool.and_eq_true, OpTable.all_eq_true, decide_eq_true_eq] at h
  simp only [DecompositionCert.check, Bool.and_eq_true, OpTable.all_eq_true, decide_eq_true_eq]
  refine ⟨h.1, fun i j => ?_⟩
  have hcol : c.linear.forward *ᵥ tableTensor R e i j = c.linear.forward.col (e (e.symm i * e.symm j)) := by
    have ht : tableTensor R e i j = Pi.single (e (e.symm i * e.symm j)) 1 := by
      funext o
      simp only [tableTensor, Pi.single_apply]
      exact if_congr eq_comm rfl rfl
    rw [ht, Matrix.mulVec_single_one]
  rw [hcol]
  funext p
  obtain ⟨⟨b, a⟩, rfl⟩ := (blockIndex k n).surjective p
  have h1 := congrFun (h.2 i j b) a
  have h2 := congrFun (blockSum_eval S (c.linear.forward.col i) (c.linear.forward.col j) b) a
  exact h1.trans h2.symm

/-- An accepted certificate is a ring isomorphism of the algebra of the magma with the product of
the factors. -/
noncomputable def soundMagma [DecidableEq R] (e : M ≃ Fin m)
    (S : (i : Fin k) → Tensor (n i) (n i) (n i) R) (h : c.checkMagma e S = true) :
    MagmaAlgebra R M ≃+* ((i : Fin k) → StructAlg R (S i)) :=
  (Catalogue.Properties.ringEquivOfBasis (MagmaAlgebra.basis R M e)
    (structureTensor_magmaAlgebra_basis R e)).symm.trans
    ((DecompositionCert.sound ⟨c.linear⟩ _ _ (c.check_of_checkMagma h)).trans (blockSumRingEquiv S))

/-- The isomorphism sends each basis element of the algebra of the magma to its block columns. -/
theorem soundMagma_basis [DecidableEq R] (e : M ≃ Fin m)
    (S : (i : Fin k) → Tensor (n i) (n i) (n i) R) (h : c.checkMagma e S = true) (j : Fin m)
    (b : Fin k) :
    StructAlg.equivFun (c.soundMagma e S h (MagmaAlgebra.basis R M e j) b) = c.blockColumn b j := by
  have h1 : (Catalogue.Properties.ringEquivOfBasis (MagmaAlgebra.basis R M e)
      (structureTensor_magmaAlgebra_basis R e)).symm (MagmaAlgebra.basis R M e j) =
        StructAlg.basis j := by
    rw [RingEquiv.symm_apply_eq]
    exact (Catalogue.Properties.structAlgEquiv_basis _ _ j).symm
  have hb : (StructAlg.basis j : StructAlg R (tableTensor R e)) = Pi.single j 1 := by
    funext o
    rw [StructAlg.basis_apply, Pi.single_apply]
    exact if_congr eq_comm rfl rfl
  funext a
  simp only [soundMagma, RingEquiv.trans_apply, h1]
  change (c.linear.forward *ᵥ (StructAlg.basis j : StructAlg R (tableTensor R e)))
    (blockIndex k n ⟨b, a⟩) = c.linear.forward (blockIndex k n ⟨b, a⟩) j
  rw [hb, Matrix.mulVec_single_one]
  rfl

end FactorDecompositionCert

end Factors

end OpenTanuki.Structures
