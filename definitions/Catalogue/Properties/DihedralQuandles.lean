import Catalogue.DihedralQuandles
import Catalogue.Properties.Support.MagmasSemigroupsQuandles

/-! The properties of the dihedral quandles `Dih_n` that the record O000650 asserts, and the
quandle axioms of its construction.

* `Dih_n` satisfies the quandle axioms (`isQuandle`): `x ↦ x ▷ y = 2y - x` is an involution,
  `(x ▷ y) ▷ z = (x ▷ z) ▷ (y ▷ z)`, and `x ▷ x = x`. In particular it is idempotent
  (`isIdempotent`); it is also medial (`isMedial`).
* For odd `n` it is connected (`isConnectedQuandle`): `0 ▷ y = 2y`, and `2` is invertible
  modulo an odd `n`, so every element is joined to `0`.
* For `n` other than `1` and `3` it is not commutative (`not_isCommutative`): `1 ▷ 0 = 0 ▷ 1`
  would mean `3 = 0` in `ℤ/n`. For `n ≥ 3` it is not associative (`not_isAssociative`):
  `(1 ▷ 0) ▷ 0 = 1` and `1 ▷ (0 ▷ 0) = -1`.
* Conversely, `Dih_n` is commutative when `n` divides `3` (`isCommutative`), and associative for
  `1 ≤ n ≤ 2` (`isAssociative`), when `2 = 0` in `ℤ/n`; `Dih_1` is unital (`isUnital_one`). -/

namespace Catalogue.DihedralQuandles

open Properties

variable {n : ℕ}

/-- The product of `Dih_n` in terms of residues: `x ▷ y = 2y - x`. -/
theorem val_mul (x y : DihedralQuandles n) : val (x * y) = 2 * val y - val x := rfl

/-- Elements of `Dih_n` are equal when their residues are. -/
theorem ext_val {x y : DihedralQuandles n} (h : val x = val y) : x = y := h

/-- The residue of `mk x` is `x`. -/
@[simp] theorem val_mk (x : ZMod n) : val (mk x) = x := rfl

/-- The dihedral quandle `Dih_n` is idempotent: `x ▷ x = 2x - x = x`. -/
theorem isIdempotent (n : ℕ) : IsIdempotent (DihedralQuandles n) := fun x =>
  ext_val (by rw [val_mul]; ring)

/-- The dihedral quandle `Dih_n` satisfies the quandle axioms: every right multiplication
`x ↦ 2y - x` is an involution and so a bijection, `(x ▷ y) ▷ z = (x ▷ z) ▷ (y ▷ z)`, and
`x ▷ x = x`. -/
theorem isQuandle (n : ℕ) : IsQuandle (DihedralQuandles n) := by
  refine ⟨⟨fun y => Function.Involutive.bijective fun x => ext_val ?_, fun x y z => ext_val ?_⟩,
    isIdempotent n⟩
  · simp only [val_mul]
    ring
  · simp only [val_mul]
    ring

/-- The dihedral quandle `Dih_n` is medial: both `(x ▷ y) ▷ (z ▷ w)` and `(x ▷ z) ▷ (y ▷ w)`
equal `x - 2y - 2z + 4w`. -/
theorem isMedial (n : ℕ) : IsMedial (DihedralQuandles n) := fun x y z w =>
  ext_val (by simp only [val_mul]; ring)

/-- For odd `n`, the dihedral quandle `Dih_n` is connected: `0 ▷ y = 2y`, and since `2` is
invertible modulo `n`, every residue is `0 ▷ y` for some `y`. -/
theorem isConnectedQuandle (hn : Odd n) : IsConnectedQuandle (DihedralQuandles n) := by
  let u := ZMod.unitOfCoprime 2 (Nat.coprime_two_left.2 hn)
  have hu : (2 : ZMod n) * ↑u⁻¹ = 1 := by
    rw [← Units.mul_inv u]
    congr 1
  have key : ∀ x : DihedralQuandles n, Relation.EqvGen (fun a b : DihedralQuandles n =>
      ∃ y, a * y = b) (mk 0) x := fun x =>
    Relation.EqvGen.rel _ _ ⟨mk (↑u⁻¹ * val x), ext_val (by
      rw [val_mul, val_mk, val_mk, ← mul_assoc, hu]
      ring)⟩
  exact fun x z => (key x).symm.trans _ _ _ (key z)

/-- For `n` other than `1` and `3`, the dihedral quandle `Dih_n` is not commutative:
`1 ▷ 0 = -1` and `0 ▷ 1 = 2`, which agree only if `3 = 0` in `ℤ/n`, that is, if `n` divides
`3`. -/
theorem not_isCommutative (hn1 : n ≠ 1) (hn3 : n ≠ 3) : ¬ IsCommutative (DihedralQuandles n) := by
  refine not_isCommutative_of (x := mk 1) (y := mk 0) fun h => ?_
  have h' := congrArg val h
  simp only [val_mul, val_mk] at h'
  have h3 : ((3 : ℕ) : ZMod n) = 0 := by
    push_cast
    linear_combination -h'
  rw [ZMod.natCast_eq_zero_iff] at h3
  rcases (Nat.dvd_prime Nat.prime_three).1 h3 with h | h
  · exact hn1 h
  · exact hn3 h

/-- For `n ≥ 3`, the dihedral quandle `Dih_n` is not associative: `(1 ▷ 0) ▷ 0 = 1` and
`1 ▷ (0 ▷ 0) = -1`, which differ since `2 ≠ 0` in `ℤ/n`. -/
theorem not_isAssociative (hn : 3 ≤ n) : ¬ IsAssociative (DihedralQuandles n) := by
  refine not_isAssociative_of (x := mk 1) (y := mk 0) (z := mk 0) fun h => ?_
  have h' := congrArg val h
  simp only [val_mul, val_mk] at h'
  have h2 : ((2 : ℕ) : ZMod n) = 0 := by
    push_cast
    linear_combination h'
  rw [ZMod.natCast_eq_zero_iff] at h2
  have := Nat.le_of_dvd (by norm_num) h2
  omega

/-- When `n` divides `3`, that is, for `n = 1` and `n = 3`, the dihedral quandle `Dih_n` is
commutative: `(2y - x) - (2x - y) = 3(y - x) = 0` in `ℤ/n`. -/
theorem isCommutative (hn : n ∣ 3) : IsCommutative (DihedralQuandles n) := by
  have h3 : ((3 : ℕ) : ZMod n) = 0 := (ZMod.natCast_eq_zero_iff 3 n).2 hn
  push_cast at h3
  refine isCommutative_iff.2 fun x y => ext_val ?_
  simp only [val_mul]
  linear_combination (val y - val x) * h3

/-- For `1 ≤ n ≤ 2` the dihedral quandle `Dih_n` is associative: `(x ▷ y) ▷ z - x ▷ (y ▷ z) =
2(x - z) = 0` in `ℤ/n`. -/
theorem isAssociative (hn0 : 0 < n) (hn : n ≤ 2) : IsAssociative (DihedralQuandles n) := by
  have hdvd : n ∣ 2 := by interval_cases n <;> norm_num
  have h2 : ((2 : ℕ) : ZMod n) = 0 := (ZMod.natCast_eq_zero_iff 2 n).2 hdvd
  push_cast at h2
  refine isAssociative_iff.2 fun x y z => ext_val ?_
  simp only [val_mul]
  linear_combination (val x - val z) * h2

/-- The dihedral quandle `Dih_1` on one element is unital, its only element being an identity. -/
theorem isUnital_one : Properties.IsUnital (DihedralQuandles 1) :=
  isUnital_of_one (mk 0) fun _ => ⟨ext_val (Subsingleton.elim (α := ZMod 1) _ _),
    ext_val (Subsingleton.elim (α := ZMod 1) _ _)⟩

end Catalogue.DihedralQuandles
