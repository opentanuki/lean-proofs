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
import OpenTanuki.Border.Degeneration
import OpenTanuki.Border.Transform
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.FieldTheory.Finite.Basic

/-! Multiplication in the quasigroup algebra of the affine quasigroup `x * y := w x + w y` on `F_4`, through its integer operation table. -/

namespace AffineQuasigroupAlgebras.R023028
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

/-- The variable `t` in the field of rational functions over `F`. -/
noncomputable def tF (F : Type*) [Field F] : FractionRing (Polynomial F) :=
  algebraMap (Polynomial F) _ Polynomial.X

theorem tF_ne_zero (F : Type*) [Field F] : tF F ≠ 0 := by
  intro h
  exact Polynomial.X_ne_zero (IsFractionRing.injective (Polynomial F) (FractionRing (Polynomial F))
    (h.trans (map_zero _).symm))

theorem algebraMap_C_eq (F : Type*) [Field F] (c : F) :
    algebraMap (Polynomial F) (FractionRing (Polynomial F)) (Polynomial.C c) =
      algebraMap F (FractionRing (Polynomial F)) c := by
  rw [IsScalarTower.algebraMap_apply F (Polynomial F) (FractionRing (Polynomial F)),
    Polynomial.algebraMap_eq]

/-- A weighted degeneration. Let `M := ∑ t, A t ⊗ B t ⊗ C t` be an integer tensor of rank at most
`r`, and let `w₁, w₂, w₃` be weights on the three index sets such that `M` vanishes where
`w₁ i + w₂ j < w₃ o` and equals `D T` where `w₁ i + w₂ j = w₃ o`. If `T` vanishes off that face,
then `T` has border rank at most `r` over every field in which `D` is nonzero. -/
theorem borderRank_le_of_weighted {m n k r : ℕ} (F : Type*) [Field F] (T : Tensor m n k ℤ)
    (A : Fin r → Fin m → ℤ) (B : Fin r → Fin n → ℤ) (C : Fin r → Fin k → ℤ) (D : ℤ)
    (w₁ : Fin m → ℕ) (w₂ : Fin n → ℕ) (w₃ : Fin k → ℕ)
    (hlow : ∀ i j o, w₁ i + w₂ j < w₃ o → ∑ t, A t i * B t j * C t o = 0)
    (heq : ∀ i j o, w₁ i + w₂ j = w₃ o → ∑ t, A t i * B t j * C t o = D * T i j o)
    (hT : ∀ i j o, w₁ i + w₂ j ≠ w₃ o → T i j o = 0) (hD : (D : F) ≠ 0) :
    borderRank (fun i j o => (T i j o : F)) ≤ r := by
  classical
  have hτ := tF_ne_zero F
  let M : Tensor m n k ℤ := fun i j o => ∑ t, A t i * B t j * C t o
  let Q : Tensor m n k (Polynomial F) := fun i j o =>
    if w₃ o ≤ w₁ i + w₂ j then
      Polynomial.C ((M i j o : F) / D) * Polynomial.X ^ (w₁ i + w₂ j - w₃ o) else 0
  refine HasPolynomialDegeneration.borderRank_le ⟨Q, fun i j o => ?_, ⟨?_⟩⟩
  · simp only [Q]
    split_ifs with h
    · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      rcases Nat.lt_or_eq_of_le h with h' | h'
      · rw [zero_pow (by omega), mul_zero, hT i j o (by omega), Int.cast_zero]
      · rw [h', Nat.sub_self, pow_zero, mul_one, show M i j o = D * T i j o from heq i j o h'.symm,
          Int.cast_mul, mul_div_cancel_left₀ _ hD]
    · rw [Polynomial.eval_zero, hT i j o (by omega), Int.cast_zero]
  · exact
    { a := fun t i => (A t i : FractionRing (Polynomial F)) * tF F ^ w₁ i
      b := fun t j => (B t j : FractionRing (Polynomial F)) * tF F ^ w₂ j
      c := fun t o => (C t o : FractionRing (Polynomial F)) / D * (tF F ^ w₃ o)⁻¹
      coefficients := fun i j o => by
        have hsum : ∑ t, (A t i : FractionRing (Polynomial F)) * tF F ^ w₁ i *
            ((B t j : FractionRing (Polynomial F)) * tF F ^ w₂ j) *
            ((C t o : FractionRing (Polynomial F)) / D * (tF F ^ w₃ o)⁻¹) =
            ((M i j o : ℤ) : FractionRing (Polynomial F)) / D *
              (tF F ^ (w₁ i + w₂ j) * (tF F ^ w₃ o)⁻¹) := by
          simp only [M, Int.cast_sum, Int.cast_mul, Finset.sum_div, Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [pow_add]
          ring
        rw [hsum]
        simp only [Q]
        split_ifs with h
        · rw [map_mul, map_pow, algebraMap_C_eq, map_div₀, map_intCast, map_intCast,
            ← pow_sub₀ _ hτ h]
          rfl
        · rw [show M i j o = 0 from hlow i j o (by omega), map_zero]
          simp }

/-- The structure constants of `F_2[x, y]/(x^2, y^2)` in the basis `1, x, y, x y`. -/
def Txy : Fin 4 → Fin 4 → Fin 4 → ℤ :=
  ![![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![0, 1, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 0, 0]],
    ![![0, 0, 1, 0], ![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 0, 0, 0]],
    ![![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]]

/-- The elements of the quasigroup in the basis `1, x, y, x y` modulo `2`. -/
def Pm : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, 0; 1, 1, 0, 0; 1, 0, 1, 0; 1, 1, 1, 1]

/-- The basis `1, x, y, x y` in the quasigroup basis modulo `2`, twisted by multiplication by `w`. -/
def Sm : Matrix (Fin 4) (Fin 4) ℤ := !![1, 1, 1, 1; 0, 0, 0, 1; 0, 1, 0, 1; 0, 0, 1, 1]

/-- The integer differences, which are even. -/
def Em : Fin 4 → Fin 4 → Fin 4 → ℤ :=
  ![![![0, 0, 0, 0], ![-1, 0, 0, 0], ![-1, 0, 0, 0], ![-2, 0, -1, -1]],
    ![![-1, 0, 0, 0], ![-1, 0, -1, 0], ![-2, 0, -1, -1], ![-3, -1, -2, -1]],
    ![![-1, 0, 0, 0], ![-2, 0, -1, -1], ![-1, 0, 0, -1], ![-3, -1, -1, -2]],
    ![![-2, 0, -1, -1], ![-3, -1, -2, -1], ![-3, -1, -1, -2], ![-4, -2, -3, -3]]]

theorem mod2 : ∀ i j o, cT i j o =
    (∑ a, Pm i a * ∑ b, Pm j b * ∑ c, Sm o c * Txy a b c) + 2 * Em i j o := by decide

theorem border_le_xy (R : Type) [Field R] (h2 : (2 : R) = 0) :
    borderRank (Tensor.structureConstants (R := R) cT) ≤
      borderRank (Tensor.structureConstants (R := R) Txy) := by
  have e : Tensor.structureConstants (R := R) cT = (Tensor.structureConstants (R := R) Txy).transform
      (Pm.map (Int.cast : ℤ → R)) (Pm.map (Int.cast : ℤ → R)) (Sm.map (Int.cast : ℤ → R)) := by
    funext i j o
    rw [Tensor.transform_apply]
    simp only [Tensor.structureConstants, Matrix.map_apply]
    rw [mod2 i j o]
    push_cast
    rw [h2, zero_mul, add_zero]
  rw [e]
  exact borderRank_transform_le _ _ _ _

/-- The values of `1, x, y, x y` at the points `(0, 0), (1, 0), (0, 1), (1, 1)`. -/
def evP : Fin 4 → Fin 4 → ℤ := ![![1, 0, 0, 0], ![1, 1, 0, 0], ![1, 0, 1, 0], ![1, 1, 1, 1]]

/-- The idempotents of the four points. -/
def idemP : Fin 4 → Fin 4 → ℤ := ![![1, -1, -1, 1], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, 1]]

/-- The degrees of `1, x, y, x y`. -/
def wtP : Fin 4 → ℕ := ![0, 1, 1, 2]

theorem border_xy_le (R : Type) [Field R] :
    borderRank (Tensor.structureConstants (R := R) Txy) ≤ 4 :=
  borderRank_le_of_weighted R Txy evP evP idemP 1 wtP wtP wtP (by decide) (by decide) (by decide)
    (by simp)

theorem main (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 2) :
    OpenTanuki.bilinearBorderRank (Catalogue.affineQuasigroupAlgebraMultiplication (Catalogue.BinaryExtensionFields (Polynomial.X ^ 2 + Polynomial.X + 1)) (⟨AdjoinRoot.root (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)), -(AdjoinRoot.root (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)) + 1), by have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)); simp at h; linear_combination -h, by have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)); simp at h; linear_combination -h⟩) (⟨AdjoinRoot.root (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)), -(AdjoinRoot.root (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)) + 1), by have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)); simp at h; linear_combination -h, by have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)); simp at h; linear_combination -h⟩) 0 R) = 4 := by
  have h2 : (2 : R) = 0 := by
    have h := FiniteField.cast_card_eq_zero R
    rw [hcard] at h
    exact_mod_cast h
  unfold Catalogue.affineQuasigroupAlgebraMultiplication
  rw [border_bridge_basis (Structures.MagmaAlgebra.basis R _ eQ) cT (hcast R)]
  exact le_antisymm ((border_le_xy R h2).trans (border_xy_le R)) (lower_four R)

end AffineQuasigroupAlgebras.R023028