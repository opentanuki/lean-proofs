import Catalogue.CayleyDicksonLoopAlgebras
import Catalogue.RankHelpers.FiniteInstances
import Catalogue.RankHelpers.MoreInstances
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Catalogue.SelectionFlattening
import OpenTanuki.Border.Transform

/-! Over every field, multiplication in the loop algebra `R[Q_n]` of the Cayley-Dickson loop of
order `2^(n+1)` has border rank at least `2^(n+1)`. The basis element `[e_0]` is a right identity,
so the slice of the structure tensor at `[e_0]` in the second argument is the identity matrix of
size `2^(n+1)`, and border rank is at least the rank of any slice combination. -/

namespace CayleyDicksonLoopAlgebras.R017784
open OpenTanuki Catalogue

/-- An algebra of dimension `d`, not necessarily associative, with a right identity `u` has
border rank at least `d`: multiplying by `u` gives an identity slice of the structure tensor. -/
theorem le_bilinearBorderRank_of_right_unit {F : Type*} [Field F] {A : Type*}
    [NonUnitalNonAssocRing A] [Module F A] [SMulCommClass F A A] [IsScalarTower F A A]
    [Module.Finite F A] {d : ℕ} (b : Module.Basis (Fin d) F A) (u : A) (hu : ∀ x : A, x * u = x) :
    d ≤ OpenTanuki.bilinearBorderRank (LinearMap.mul F A) := by
  rw [OpenTanuki.bilinearBorderRank_mul_eq b]
  let c : Matrix (Fin 1) (Fin d) F := fun _ j => b.repr u j
  have hT : ∀ i o, Tensor.mapSecond c (structureTensor b) i 0 o = if i = o then 1 else 0 := by
    intro i o
    simp only [Tensor.mapSecond, c, structureTensor_apply]
    have h1 : b i * u = ∑ j, b.repr u j • (b i * b j) := by
      conv_lhs => rw [← b.sum_repr u]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_smul_comm]
    have h2 := congrArg (fun x => b.repr x o) h1
    simp only [hu, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply] at h2
    rw [← h2]
  have hsel := le_borderRank_of_selection_first (Tensor.mapSecond c (structureTensor b))
    (fun i => (0, i)) (fun i i' => by rw [hT])
  exact hsel.trans (borderRank_le_iff.mpr ((borderRankLE_borderRank _).mapSecond _))

theorem main (n : ℕ) (R : Type) [Field R] (hchar2 : (2 : R) ≠ 0) :
    (2 ^ (n + 1)) ≤ OpenTanuki.bilinearBorderRank (Catalogue.cayleyDicksonLoopAlgebraMultiplication n R) := by
  have _h := hchar2
  exact le_bilinearBorderRank_of_right_unit (CayleyDicksonLoopAlgebras.basis n R)
    (CayleyDicksonLoopAlgebras.basis n R ⟨0, Nat.two_pow_pos (n + 1)⟩)
    (CayleyDicksonLoopAlgebras.mul_basis_zero n)

end CayleyDicksonLoopAlgebras.R017784