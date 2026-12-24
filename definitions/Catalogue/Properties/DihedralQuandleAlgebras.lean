import Catalogue.DihedralQuandleAlgebras
import Catalogue.Properties.DihedralQuandles

/-! The properties of the dihedral quandle algebras `F[Dih_n]` that the record O000651 asserts.

* For `n ≥ 3` the algebra is not associative (`not_isAssociative`), since `Dih_n` is not, by the
  transfer theorem `MagmaAlgebra.isAssociative_iff`.
* For `n ≥ 2` it is not unital (`not_isUnital`): the coefficient of `e_z` in `u e_y` is the
  coefficient of `e_{2y - z}` in `u` (`coeff_mul_single`), so an identity `u` would have
  coefficient `1` at every `e_y`, while `u e_0 = e_0` forces the coefficient of `e_1` to vanish.
* The algebra is commutative exactly when `n` divides `3` (`isCommutative`, `not_isCommutative`),
  by the transfer theorems, since `Dih_n` is. -/

namespace Catalogue.DihedralQuandleAlgebras

open OpenTanuki Structures Properties DihedralQuandles

/-- For `n ≥ 3` and a field `F`, the dihedral quandle algebra `F[Dih_n]` is not associative:
`(e_1e_0)e_0 = e_1` and `e_1(e_0e_0) = e_{-1}` are different basis elements. -/
theorem not_isAssociative {n : ℕ} (hn : 3 ≤ n) (F : Type*) [Field F] :
    ¬ IsAssociative (DihedralQuandleAlgebras n F) := fun h =>
  DihedralQuandles.not_isAssociative hn ((MagmaAlgebra.isAssociative_iff F).1 h)

/-- The coefficient of `e_z` in `u e_y` is the coefficient of `e_{2y - z}` in `u`, since
`x ▷ y = z` exactly when `x = 2y - z`. -/
theorem coeff_mul_single {n : ℕ} {F : Type*} [Field F] (u : DihedralQuandleAlgebras n F)
    (y z : DihedralQuandles n) :
    (u * MonoidAlgebra.single y 1).coeff z = u.coeff (mk (2 * val y - val z)) := by
  rw [MonoidAlgebra.coeff_mul_single_eq_coeff_mul (mk (2 * val y - val z)), mul_one]
  intro x _
  constructor
  · intro h
    apply ext_val
    rw [← h, val_mul, val_mk]
    ring
  · intro h
    apply ext_val
    rw [h, val_mul, val_mk]
    ring

/-- For `n ≥ 2` and a field `F`, the dihedral quandle algebra `F[Dih_n]` is not unital. -/
theorem not_isUnital {n : ℕ} (hn : 2 ≤ n) (F : Type*) [Field F] :
    ¬ Properties.IsUnital (DihedralQuandleAlgebras n F) := by
  have : Fact (1 < n) := ⟨hn⟩
  rintro ⟨u, hu⟩
  have h1 := congrArg (fun v : DihedralQuandleAlgebras n F => v.coeff (mk 1))
    (hu (MonoidAlgebra.single (mk 1) 1)).1
  have h0 := congrArg (fun v : DihedralQuandleAlgebras n F => v.coeff (mk (-1)))
    (hu (MonoidAlgebra.single (mk 0) 1)).1
  simp only [coeff_mul_single, val_mk, MonoidAlgebra.coeff_single] at h1 h0
  have e1 : mk (2 * 1 - 1) = (mk 1 : DihedralQuandles n) := ext_val (by simp only [val_mk]; ring)
  have e0 : mk (2 * 0 - -1) = (mk 1 : DihedralQuandles n) := ext_val (by simp only [val_mk]; ring)
  have hne : (mk 0 : DihedralQuandles n) ≠ mk (-1) := fun h =>
    neg_ne_zero.2 (one_ne_zero (α := ZMod n)) (congrArg val h).symm
  rw [e1, Finsupp.single_eq_same] at h1
  rw [e0, Finsupp.single_eq_of_ne hne.symm, h1] at h0
  exact one_ne_zero h0

/-- When `n` divides `3`, the dihedral quandle algebra `F[Dih_n]` is commutative, since `Dih_n`
is. -/
theorem isCommutative {n : ℕ} (hn : n ∣ 3) (F : Type*) [Field F] :
    IsCommutative (DihedralQuandleAlgebras n F) :=
  MagmaAlgebra.isCommutative F (DihedralQuandles.isCommutative hn)

/-- For `n` other than `1` and `3`, the dihedral quandle algebra `F[Dih_n]` is not commutative:
`e_1e_0 = e_{-1}` and `e_0e_1 = e_2` are different basis elements. -/
theorem not_isCommutative {n : ℕ} (hn1 : n ≠ 1) (hn3 : n ≠ 3) (F : Type*) [Field F] :
    ¬ IsCommutative (DihedralQuandleAlgebras n F) := fun h =>
  DihedralQuandles.not_isCommutative hn1 hn3 ((MagmaAlgebra.isCommutative_iff F).1 h)

/-- The dihedral quandle algebra `F[Dih_1]` is unital, with identity `e_0`, since `Dih_1` is. -/
theorem isUnital_one (F : Type*) [Field F] : Properties.IsUnital (DihedralQuandleAlgebras 1 F) :=
  MagmaAlgebra.isUnital F DihedralQuandles.isUnital_one

end Catalogue.DihedralQuandleAlgebras
