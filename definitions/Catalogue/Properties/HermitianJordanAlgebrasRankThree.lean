import Catalogue.HermitianJordanAlgebrasRankThree
import Catalogue.Properties.Support.Nonassociative

/-! The properties of the Hermitian Jordan algebras `H_3(A)` of rank three over the composition
algebras `A` of dimension `m` that the record O000231 asserts, for `F = ℝ` and `m = 1, 2, 4, 8`.

* `H_3(A)` is commutative for every `m` and every field (`isCommutative`), since the product is the
  symmetrized product `(XY + YX)/2`.
* `H_3(A)` is unital for every `m ≥ 1` and every field in which `2 ≠ 0`, such as `ℝ`
  (`isUnital`): the identity matrix `I` satisfies `IY = YI = Y`, because `e_0` is the identity of
  `A` (`cdMul_unit_left`, `cdMul_unit_right`), and the coordinates of the Hermitian matrix with
  coordinates `y` are `y` (`coord_entry`).

The record's claim that `H_3(A)` is a Jordan algebra is not proved here. -/

namespace Catalogue.HermitianJordanAlgebrasRankThree

open OpenTanuki Finset Properties

/-- Products with `e_0` on either side have the sign `1`. -/
theorem cdSign_zero : ∀ n : ℕ, (∀ j, cdSign n 0 j = 1) ∧ (∀ i, cdSign n i 0 = 1)
  | 0 => ⟨fun _ => rfl, fun _ => rfl⟩
  | n + 1 => by
    obtain ⟨hl, hr⟩ := cdSign_zero n
    refine ⟨fun j => ?_, fun i => ?_⟩
    · simp only [cdSign, ite_eq_left (Nat.two_pow_pos n)]
      split_ifs <;> simp [hl, hr]
    · simp only [cdSign, ite_eq_left (Nat.two_pow_pos n)]
      split_ifs <;> simp [hr]

variable {m : ℕ} {F : Type*} [Field F]

/-- The coordinate vector of the identity `e_0` of `A`. -/
def unitVec (m : ℕ) (F : Type*) [Field F] : Fin m → F := fun u => if (u : ℕ) = 0 then 1 else 0

/-- `e_0` is a left identity of `A`: `e_0 a = a`. -/
theorem cdMul_unit_left (a : Fin m → F) : cdMul m F (unitVec m F) a = a := by
  funext k
  simp only [cdMul, unitVec, ite_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_eq_single ⟨0, by have := k.2; omega⟩
    (fun b _ hb => Finset.sum_eq_zero fun j _ => by
    rw [ite_eq_right fun h => hb (Fin.ext h)]; simp) (by simp)]
  rw [Finset.sum_eq_single k (fun j _ hj => by
    rw [ite_eq_right fun h => hj (Fin.ext (by simpa using h))]) (by simp)]
  simp [(cdSign_zero _).1]

/-- `e_0` is a right identity of `A`: `a e_0 = a`. -/
theorem cdMul_unit_right (a : Fin m → F) : cdMul m F a (unitVec m F) = a := by
  funext k
  simp only [cdMul, unitVec, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single k (fun i _ hi => Finset.sum_eq_zero fun j _ => by
    split_ifs with h1 h2 <;> first | rfl | exact absurd (Fin.ext (by simpa [h2] using h1)) hi)
    (by simp)]
  rw [Finset.sum_eq_single ⟨0, by have := k.2; omega⟩ (fun j _ hj => by
    split_ifs with h1 h2 <;> first | rfl | exact absurd (Fin.ext h2) hj) (by simp)]
  simp [(cdSign_zero _).2]

/-- The product of `A` vanishes when a factor is `0`. -/
theorem cdMul_zero_left (a : Fin m → F) : cdMul m F 0 a = 0 := by
  funext k; simp [cdMul]

/-- The product of `A` vanishes when a factor is `0`. -/
theorem cdMul_zero_right (a : Fin m → F) : cdMul m F a 0 = 0 := by
  funext k; simp [cdMul]

/-- For `m ≥ 1`, the coordinates of the Hermitian matrix with coordinates `y` are `y`. -/
theorem coord_entry (hm : 0 < m) (y : Fin (3 + 3 * m) → F) : coord m F (entry m F y) = y := by
  funext c
  unfold coord
  split_ifs with hc
  · simp [entry, coordAt, hm]
  · obtain ⟨p, hpdef⟩ : ∃ p, ((c : ℕ) - 3) / m = p := ⟨_, rfl⟩
    obtain ⟨u, hudef⟩ : ∃ u, ((c : ℕ) - 3) % m = u := ⟨_, rfl⟩
    have hu : u < m := hudef ▸ Nat.mod_lt _ hm
    have hcu : (c : ℕ) = 3 + p * m + u := by
      have := Nat.div_add_mod' ((c : ℕ) - 3) m; rw [hpdef, hudef] at this; omega
    have hp : p < 3 := by
      have := c.2
      by_contra h
      push Not at h
      nlinarith
    have hsum : ∀ g : Fin m → F, (∑ x : Fin m, if (x : ℕ) = u then g x else 0) = g ⟨u, hu⟩ :=
      fun g => by
        rw [Finset.sum_eq_single ⟨u, hu⟩ (fun k _ hk => by
          rw [ite_eq_right fun h => hk (Fin.ext h)]) (by simp), ite_eq_left rfl]
    have hy : ∀ (k : ℕ) (hk : k < 3 + 3 * m), k = c → y ⟨k, hk⟩ = y c :=
      fun k hk h => congrArg y (Fin.ext h)
    simp only [hpdef, hudef]
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
    interval_cases p <;> simp [hsum, entry, coordAt] <;>
      exact (dite_eq_left (by omega)).trans (hy _ _ (by omega))

/-- The Hermitian matrix with coordinate `1` at the diagonal positions and `0` elsewhere is the
identity matrix, with `e_0` on the diagonal. -/
theorem entry_one (i j : Fin 3) :
    entry m F (fun c => if (c : ℕ) < 3 then 1 else 0) i j = if i = j then unitVec m F else 0 := by
  funext u
  by_cases hij : i = j
  · subst hij
    have h1 :
        coordAt (fun c : Fin (3 + 3 * m) => if (c : ℕ) < 3 then (1 : F) else 0) (i : ℕ) = 1 := by
      unfold coordAt
      split_ifs with h
      · simp [i.2]
      · omega
    simp only [entry, ↓reduceIte, h1, unitVec]
  · have hz : ∀ v : Fin m, coordAt (fun c : Fin (3 + 3 * m) => if (c : ℕ) < 3 then (1 : F) else 0)
        (3 + ((i : ℕ) + j - 1) * m + v) = 0 := by
      intro v
      unfold coordAt
      split_ifs with h1
      · have : ¬(3 + ((i : ℕ) + j - 1) * m + (v : ℕ) < 3) := by omega
        simp [this]
      · rfl
    simp only [entry, hij, ↓reduceIte, Pi.zero_apply]
    split_ifs
    · exact hz u
    · simp only [cdConj, hz, neg_zero, ite_self]

/-- Multiplication by the identity matrix on the left: `IY = Y`. -/
theorem matMul_one_left (Y : Fin 3 → Fin 3 → Fin m → F) :
    matMul m F (entry m F (fun c => if (c : ℕ) < 3 then 1 else 0)) Y = Y := by
  funext i k
  simp only [matMul, entry_one]
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [ite_eq_right (Ne.symm hj), cdMul_zero_left])
    (by simp), ite_eq_left rfl, cdMul_unit_left]

/-- Multiplication by the identity matrix on the right: `YI = Y`. -/
theorem matMul_one_right (Y : Fin 3 → Fin 3 → Fin m → F) :
    matMul m F Y (entry m F (fun c => if (c : ℕ) < 3 then 1 else 0)) = Y := by
  funext i k
  simp only [matMul, entry_one]
  rw [Finset.sum_eq_single k (fun j _ hj => by rw [ite_eq_right hj, cdMul_zero_right])
    (by simp), ite_eq_left rfl, cdMul_unit_right]

/-- For every `m` and every field `F`, `H_3(A)` is commutative. -/
theorem isCommutative (m : ℕ) (F : Type*) [Field F] :
    IsCommutative (HermitianJordanAlgebrasRankThree m F) :=
  isCommutative_iff.2 fun x y => by
    apply StructAlg.equivFun.injective
    rw [HermitianJordanAlgebrasRankThree.mul_eq_jordanCoords,
      HermitianJordanAlgebrasRankThree.mul_eq_jordanCoords]
    unfold jordanCoords
    congr 1
    funext i k u
    ring

/-- For every `m ≥ 1`, in particular `m = 1, 2, 4, 8`, and every field `F` in which `2 ≠ 0`, such
as `ℝ`, `H_3(A)` is unital, with the identity matrix as identity. -/
theorem isUnital {m : ℕ} (hm : 0 < m) {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    Properties.IsUnital (HermitianJordanAlgebrasRankThree m F) := by
  have key : ∀ y : Fin (3 + 3 * m) → F,
      coord m F (fun i k u => (2 : F)⁻¹ * (entry m F y i k u + entry m F y i k u)) = y :=
      fun y => by
    have : (fun i k u => (2 : F)⁻¹ * (entry m F y i k u + entry m F y i k u)) = entry m F y := by
      funext i k u
      rw [← two_mul, ← mul_assoc, inv_mul_cancel₀ h2, one_mul]
    rw [this, coord_entry hm]
  refine ⟨⟨StructAlg.equivFun.symm fun c => if (c : ℕ) < 3 then 1 else 0, fun y => ⟨?_, ?_⟩⟩⟩
  all_goals
    apply StructAlg.equivFun.injective
    rw [HermitianJordanAlgebrasRankThree.mul_eq_jordanCoords, LinearEquiv.apply_symm_apply]
    unfold jordanCoords
    rw [matMul_one_left, matMul_one_right]
    exact key _

end Catalogue.HermitianJordanAlgebrasRankThree
