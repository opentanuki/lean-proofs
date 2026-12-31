import Catalogue.Maps.QuaternionicInnerProduct
import Catalogue.RankHelpers.FiniteInstances
import Catalogue.RankHelpers.MoreInstances
import OpenTanuki.Bilinear.NaiveBounds

/-! Over every commutative ring, the quaternionic inner product `p̄_1 q_1 + p̄_2 q_2` of two pairs
of quaternions has tensor rank at most 16. Each product `p̄_m q_m` is a combination of eight
products of a linear form in the coordinates of `p_m` and a linear form in those of `q_m`, with
integer coefficients; the sixteen products together give the decomposition, which `ring` checks
coordinate by coordinate. -/

namespace Quaternions.R017790
open OpenTanuki Catalogue

def Acoef : Fin 16 → Fin 8 → ℤ := ![![0, 0, 0, (-1), 0, 0, 0, 0], ![0, 0, (-1), 0, 0, 0, 0, 0], ![0, 1, 0, (-1), 0, 0, 0, 0], ![0, (-1), (-1), 0, 0, 0, 0, 0], ![1, 0, 0, (-1), 0, 0, 0, 0], ![(-1), 0, (-1), 0, 0, 0, 0, 0], ![1, 1, (-1), (-1), 0, 0, 0, 0], ![(-1), (-1), (-1), (-1), 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, (-1)], ![0, 0, 0, 0, 0, 0, (-1), 0], ![0, 0, 0, 0, 0, 1, 0, (-1)], ![0, 0, 0, 0, 0, (-1), (-1), 0], ![0, 0, 0, 0, 1, 0, 0, (-1)], ![0, 0, 0, 0, (-1), 0, (-1), 0], ![0, 0, 0, 0, 1, 1, (-1), (-1)], ![0, 0, 0, 0, (-1), (-1), (-1), (-1)]]

def Bcoef : Fin 16 → Fin 8 → ℤ := ![![0, 1, 0, 1, 0, 0, 0, 0], ![1, 0, 1, 0, 0, 0, 0, 0], ![(-1), 1, 0, 0, 0, 0, 0, 0], ![1, (-1), 1, 1, 0, 0, 0, 0], ![1, 1, (-1), 1, 0, 0, 0, 0], ![0, 0, (-1), 1, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 1], ![0, 0, 0, 0, 1, 0, 1, 0], ![0, 0, 0, 0, (-1), 1, 0, 0], ![0, 0, 0, 0, 1, (-1), 1, 1], ![0, 0, 0, 0, 1, 1, (-1), 1], ![0, 0, 0, 0, 0, 0, (-1), 1], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1]]

def Ccoef : Fin 16 → Fin 4 → ℤ := ![![(-1), (-1), 1, 1], ![(-1), 1, 1, (-1)], ![1, 0, 0, (-1)], ![0, 0, 0, 1], ![0, 1, 0, 0], ![0, 1, 1, 0], ![1, (-1), 0, 0], ![0, 0, (-1), (-1)], ![(-1), (-1), 1, 1], ![(-1), 1, 1, (-1)], ![1, 0, 0, (-1)], ![0, 0, 0, 1], ![0, 1, 0, 0], ![0, 1, 1, 0], ![1, (-1), 0, 0], ![0, 0, (-1), (-1)]]

/-- The linear form `x ↦ ∑ i, v i x_i` with integer coefficients `v`. -/
noncomputable def form (R : Type) [CommRing R] (v : Fin (4 * 2) → ℤ) : (Fin (4 * 2) → R) →ₗ[R] R :=
  ∑ i : Fin (4 * 2), ((v i : ℤ) : R) • LinearMap.proj i

/-- The quaternion with integer coordinates `c` in `1, i, j, k`. -/
def quat (R : Type) [CommRing R] (c : Fin 4 → ℤ) : Quaternions R :=
  ⟨(c 0 : R), (c 1 : R), (c 2 : R), (c 3 : R)⟩

theorem form_apply (R : Type) [CommRing R] (v : Fin (4 * 2) → ℤ) (x : Fin (4 * 2) → R) :
    form R v x = ∑ i : Fin (4 * 2), (v i : R) * x i := by
  simp [form, LinearMap.sum_apply]

theorem component_zero (R : Type) [CommRing R] (x : Fin (4 * 2) → R) :
    QuaternionicInnerProduct.component 2 R 0 x = ⟨x 0, x 1, x 2, x 3⟩ := rfl

theorem component_one (R : Type) [CommRing R] (x : Fin (4 * 2) → R) :
    QuaternionicInnerProduct.component 2 R 1 x = ⟨x 4, x 5, x 6, x 7⟩ := rfl

theorem inner_apply (R : Type) [CommRing R] (x y : Fin (4 * 2) → R) :
    Catalogue.quaternionicInnerProduct 2 R x y =
      quaternionConjugation R ⟨x 0, x 1, x 2, x 3⟩ * ⟨y 0, y 1, y 2, y 3⟩ +
        quaternionConjugation R ⟨x 4, x 5, x 6, x 7⟩ * ⟨y 4, y 5, y 6, y 7⟩ := by
  simp only [quaternionicInnerProduct, Fin.sum_univ_two, LinearMap.add_apply,
    LinearMap.compl₁₂_apply, LinearMap.mul_apply', LinearMap.comp_apply, component_zero,
    component_one]

theorem decomposition (R : Type) [CommRing R] (x y : Fin (4 * 2) → R) :
    Catalogue.quaternionicInnerProduct 2 R x y =
      ∑ t ∈ Finset.univ, (form R (Acoef t) x * form R (Bcoef t) y) • quat R (Ccoef t) := by
  rw [inner_apply]
  simp only [form_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  ext <;> simp [quaternionConjugation, quat, Acoef, Bcoef, Ccoef, Fin.succ] <;> ring

theorem main (R : Type) [CommRing R] [StrongRankCondition R] :
    OpenTanuki.bilinearRank (Catalogue.quaternionicInnerProduct 2 R) ≤ 16 := by
  have h := bilinearRank_le_card_of_eq_sum (Finset.univ : Finset (Fin 16))
    (fun t => form R (Acoef t)) (fun t => form R (Bcoef t)) (fun t => quat R (Ccoef t))
    (decomposition R)
  simpa using h

end Quaternions.R017790