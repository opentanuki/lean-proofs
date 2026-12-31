import Catalogue.AffineQuasigroupAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import Catalogue.BinaryExtensionFields
import Catalogue.RankHelpers.LiteralInstances
import OpenTanuki.Catalogue.StructureConstants
import OpenTanuki.Catalogue.IntegerCertificate
import OpenTanuki.Structures.MagmaAlgebra
import OpenTanuki.Catalogue.BilinearCounts
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Algebra.QuadraticAlderStrassen

/-! Multiplication in the quasigroup algebra of the affine quasigroup `x * y := w x + w y` on `F_4`, through its integer operation table. -/

namespace AffineQuasigroupAlgebras.R023024
open OpenTanuki Catalogue

section Bridges

variable {F : Type*} [Field F] {A : Type*} [NonUnitalNonAssocRing A] [Module F A]
  [SMulCommClass F A A] [IsScalarTower F A A] [Module.Finite F A] {d : ℕ}

theorem rank_bridge_basis (b : Module.Basis (Fin d) F A) (c : Fin d → Fin d → Fin d → ℤ)
    (h : ∀ i j k, structureTensor b i j k = (c i j k : F)) :
    bilinearRank (LinearMap.mul F A) = tensorRank (Tensor.structureConstants (R := F) c) := by
  have e : structureTensor b = Tensor.structureConstants (R := F) c := by
    funext i j k
    exact h i j k
  rw [← e]
  exact algebraRank_eq b

theorem border_bridge_basis (b : Module.Basis (Fin d) F A) (c : Fin d → Fin d → Fin d → ℤ)
    (h : ∀ i j k, structureTensor b i j k = (c i j k : F)) :
    bilinearBorderRank (LinearMap.mul F A) = borderRank (Tensor.structureConstants (R := F) c) := by
  have e : structureTensor b = Tensor.structureConstants (R := F) c := by
    funext i j k
    exact h i j k
  rw [← e]
  exact bilinearBorderRank_mul_eq b

theorem quad_bridge_basis (b : Module.Basis (Fin d) F A) (c : Fin d → Fin d → Fin d → ℤ)
    (h : ∀ i j k, structureTensor b i j k = (c i j k : F)) :
    StraightLine.quadraticComplexity (bilinearPolynomials (LinearMap.mul F A)) =
      StraightLine.quadraticComplexity (Tensor.structureConstants (R := F) c).bilinearPolynomial := by
  have e : structureTensor b = Tensor.structureConstants (R := F) c := by
    funext i j k
    exact h i j k
  rw [← e]
  exact quadraticComplexity_bilinearPolynomials_mul b

end Bridges

section RingBridges

variable {R : Type*} [CommRing R] [StrongRankCondition R] {A : Type*} [NonUnitalNonAssocRing A]
  [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] [Module.Free R A] [Module.Finite R A]
  {d : ℕ}

theorem rank_bridge_basis_ring (b : Module.Basis (Fin d) R A) (c : Fin d → Fin d → Fin d → ℤ)
    (h : ∀ i j k, structureTensor b i j k = (c i j k : R)) :
    bilinearRank (LinearMap.mul R A) = tensorRank (Tensor.structureConstants (R := R) c) := by
  have e : structureTensor b = Tensor.structureConstants (R := R) c := by
    funext i j k
    exact h i j k
  rw [← e]
  exact algebraRank_eq b

end RingBridges

/-- An integer decomposition of `D` times an integer tensor bounds its rank over every commutative
ring in which `D` has an inverse. -/
theorem tensorRank_le_of_int_scaled {R : Type*} [CommRing R] {d r : ℕ} (T : Fin d → Fin d → Fin d → ℤ)
    (D : ℤ) (u : R) (hu : (D : R) * u = 1) (a : Fin r → Fin d → ℤ) (b : Fin r → Fin d → ℤ)
    (c : Fin r → Fin d → ℤ) (h : ∀ i j o, D * T i j o = ∑ t, a t i * b t j * c t o) :
    tensorRank (Tensor.structureConstants (R := R) T) ≤ r :=
  tensorRank_le
    { a := fun t i => (a t i : R)
      b := fun t j => (b t j : R)
      c := fun t o => (c t o : R) * u
      coefficients := fun i j o => by
        have h' := congrArg (Int.cast : ℤ → R) (h i j o)
        push_cast at h'
        have e : (T i j o : R) = (D : R) * u * T i j o := by rw [hu, one_mul]
        simp only [Tensor.structureConstants]
        rw [e, mul_comm (D : R) u, mul_assoc, h', Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        ring }

/-- The polynomial `w^2 + w + 1` over `F_2`. -/
noncomputable abbrev g4 : Polynomial (ZMod 2) := Polynomial.X ^ 2 + Polynomial.X + 1

/-- The basis `1, w` of `F_4 = F_2[w]/(w^2 + w + 1)`. -/
noncomputable def bF : Module.Basis (Fin 2) (ZMod 2) (BinaryExtensionFields g4) :=
  BinaryExtensionFields.basis 2 g4 BinaryExtensionFields.degree_X_sq_add_X_add_one_le
    BinaryExtensionFields.coeff_X_sq_add_X_add_one

theorem bF_zero : bF 0 = 1 := by
  rw [bF, BinaryExtensionFields.basis, monicQuotientBasis_apply]; simp

theorem bF_one : bF 1 = AdjoinRoot.root g4 := by
  rw [bF, BinaryExtensionFields.basis, monicQuotientBasis_apply]; simp

theorem root_sq : (AdjoinRoot.root g4) ^ 2 = AdjoinRoot.root g4 + 1 := by
  have h := AdjoinRoot.eval₂_root g4
  simp only [g4, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one] at h
  have h2 : (2 : BinaryExtensionFields g4) = 0 := by
    have e := map_ofNat (algebraMap (ZMod 2) (BinaryExtensionFields g4)) 2
    rw [← e, show (OfNat.ofNat 2 : ZMod 2) = 0 by decide, map_zero]
  linear_combination h - (AdjoinRoot.root g4 + 1) * h2

/-- The code `c_0 + 2 c_1` of `c_0 + c_1 w`. -/
def enc (v : Fin 2 → ZMod 2) : Fin 4 :=
  ⟨(v 0).val + 2 * (v 1).val, by have := ZMod.val_lt (v 0); have := ZMod.val_lt (v 1); omega⟩

/-- The coordinates of the element with code `i`. -/
def dec (i : Fin 4) : Fin 2 → ZMod 2 := ![((i : ℕ) % 2 : ℕ), ((i : ℕ) / 2 : ℕ)]

/-- The coordinates and the codes. -/
def code : (Fin 2 → ZMod 2) ≃ Fin 4 where
  toFun := enc
  invFun := dec
  left_inv := by decide
  right_inv := by decide

/-- The numbering of `F_4`. -/
noncomputable def e4 : BinaryExtensionFields g4 ≃ Fin 4 := bF.equivFun.toEquiv.trans code

/-- The coordinates of `w (x + y)` from those of `x` and `y`. -/
def Mw (u v : Fin 2 → ZMod 2) : Fin 2 → ZMod 2 := ![u 1 + v 1, u 0 + u 1 + v 0 + v 1]

theorem key (u v : Fin 2 → ZMod 2) :
    AdjoinRoot.root g4 * bF.equivFun.symm u + AdjoinRoot.root g4 * bF.equivFun.symm v + 0 =
      bF.equivFun.symm (Mw u v) := by
  simp only [Module.Basis.equivFun_symm_apply, Fin.sum_univ_two, bF_zero, bF_one, Mw,
    Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.smul_def, map_add, mul_one, add_zero]
  linear_combination (algebraMap (ZMod 2) (BinaryExtensionFields g4) (u 1) +
    algebraMap (ZMod 2) (BinaryExtensionFields g4) (v 1)) * root_sq

/-- The unit `w`. -/
noncomputable abbrev uw : (BinaryExtensionFields g4)ˣ :=
  ⟨AdjoinRoot.root (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)), -(AdjoinRoot.root (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)) + 1), by have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)); simp at h; linear_combination -h, by have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)); simp at h; linear_combination -h⟩

/-- The numbering of the quasigroup. -/
noncomputable def eQ : AffineQuasigroups (BinaryExtensionFields g4) uw uw 0 ≃ Fin 4 := e4

theorem table_eq (i j : Fin 4) : eQ (eQ.symm i * eQ.symm j) = enc (Mw (dec i) (dec j)) := by
  show e4 (AdjoinRoot.root g4 * e4.symm i + AdjoinRoot.root g4 * e4.symm j + 0) = _
  have hs : ∀ i, e4.symm i = bF.equivFun.symm (dec i) := fun i => rfl
  rw [hs, hs, key]
  show code (bF.equivFun (bF.equivFun.symm _)) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- The integer operation table of the quasigroup in the numbering `eQ`. -/
def cT : Fin 4 → Fin 4 → Fin 4 → ℤ := fun i j k => if enc (Mw (dec i) (dec j)) = k then 1 else 0

theorem hcast (R : Type*) [CommRing R] (i j k : Fin 4) :
    structureTensor (Structures.MagmaAlgebra.basis R
      (AffineQuasigroups (BinaryExtensionFields g4) uw uw 0) eQ) i j k = (cT i j k : R) := by
  rw [Structures.structureTensor_magmaAlgebra_basis]
  simp only [Structures.tableTensor, table_eq, cT]
  split_ifs <;> simp

/-- The characters of `F_4` as an additive group. -/
def chA : Fin 4 → Fin 4 → ℤ := ![![1, 1, 1, 1], ![1, -1, 1, -1], ![1, 1, -1, -1], ![1, -1, -1, 1]]

/-- The characters composed with the inverse of multiplication by `w`. -/
def chC : Fin 4 → Fin 4 → ℤ := ![![1, 1, 1, 1], ![1, -1, -1, 1], ![1, -1, 1, -1], ![1, 1, -1, -1]]

theorem dec_ok : ∀ i j o, (4 : ℤ) * cT i j o = ∑ t, chA t i * chA t j * chC t o := by decide

theorem rank_le_four (R : Type*) [CommRing R] (u : R) (hu : ((4 : ℤ) : R) * u = 1) :
    tensorRank (Tensor.structureConstants (R := R) cT) ≤ 4 :=
  tensorRank_le_of_int_scaled cT 4 u hu chA chA chC dec_ok

theorem lower_four (R : Type) [Field R] : 4 ≤ borderRank (Tensor.structureConstants (R := R) cT) :=
  le_borderRank_of_int_first R cT id (fun z => (0, enc (Mw (dec z) (dec 0))))
    (fun x y => if x = y then 1 else 0) 1 (by decide) (by simp)

theorem main (R : Type) [Field R] (hchar2 : (2 : R) ≠ 0) :
    OpenTanuki.StraightLine.quadraticComplexity (OpenTanuki.bilinearPolynomials (Catalogue.affineQuasigroupAlgebraMultiplication (Catalogue.BinaryExtensionFields (Polynomial.X ^ 2 + Polynomial.X + 1)) (⟨AdjoinRoot.root (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)), -(AdjoinRoot.root (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)) + 1), by have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)); simp at h; linear_combination -h, by have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)); simp at h; linear_combination -h⟩) (⟨AdjoinRoot.root (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)), -(AdjoinRoot.root (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)) + 1), by have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)); simp at h; linear_combination -h, by have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)); simp at h; linear_combination -h⟩) 0 R)) = 4 := by
  have h4 : ((4 : ℤ) : R) ≠ 0 := by
    have e : ((4 : ℤ) : R) = 2 * 2 := by norm_num
    rw [e]; exact mul_ne_zero hchar2 hchar2
  unfold Catalogue.affineQuasigroupAlgebraMultiplication
  rw [quad_bridge_basis (Structures.MagmaAlgebra.basis R _ eQ) cT (hcast R)]
  refine le_antisymm ((Tensor.quadraticComplexity_le_tensorRank _).trans
    (rank_le_four R _ (mul_inv_cancel₀ h4))) ?_
  have hz0 : ∀ a b : Fin 4, a ≠ b → cT a 0 (enc (Mw (dec b) (dec 0))) = 0 := by decide
  have hn0 : ∀ a : Fin 4, cT a 0 (enc (Mw (dec a) (dec 0))) = 1 := by decide
  have hli := Tensor.linearIndependent_bilinearPolynomial (Tensor.structureConstants (R := R) cT)
    (fun a => enc (Mw (dec a) (dec 0))) (fun a => a) (fun _ => 0)
    (fun a b h => by simp only [Tensor.structureConstants, hz0 a b h, Int.cast_zero])
    (fun a => by simp only [Tensor.structureConstants, hn0 a, Int.cast_one]; exact one_ne_zero)
  have h := Tensor.le_multiplicativeComplexity_of_linearIndependent _ _ hli
  rw [Tensor.multiplicativeComplexity_eq_quadraticComplexity] at h
  exact h

end AffineQuasigroupAlgebras.R023024