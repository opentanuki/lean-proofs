import Catalogue.Basic

/-! The identities of a Lie ring for an algebra `StructAlg R T` given by a structure tensor `T`: an
alternating structure tensor gives an alternating product, and a structure tensor satisfying the
Jacobi equations on basis elements gives a product satisfying the Jacobi identity in Leibniz
form. -/

namespace Catalogue

open OpenTanuki Finset

namespace StructAlg

variable {R : Type*} [CommRing R] {d : ℕ} {T : Tensor d d d R}

/-- An alternating structure tensor, `T i j k = -T j i k` and `T i i k = 0`, gives `x * x = 0`. -/
theorem mul_self_of_tensor (h1 : ∀ i j k, T j i k = -T i j k) (h2 : ∀ i k, T i i k = 0)
    (x : StructAlg R T) : x * x = 0 := by
  refine StructAlg.ext fun c => ?_
  rw [StructAlg.mul_apply, StructAlg.zero_apply, ← Finset.sum_product']
  refine Finset.sum_involution (fun p _ => p.swap) (fun p _ => ?_) (fun p _ hp => ?_)
    (fun p _ => Finset.mem_univ _) (fun p _ => Prod.swap_swap p)
  · simp only [Prod.fst_swap, Prod.snd_swap]
    rw [h1 p.1 p.2 c]
    ring
  · intro h
    apply hp
    have : p.1 = p.2 := (Prod.ext_iff.mp h).1.symm
    rw [this, h2]
    ring

/-- The Jacobi identity in the Leibniz form `x(yz) = (xy)z + y(xz)` holds when it holds on basis
elements, that is, when `∑ m, T j k m * T i m l = ∑ m, T i j m * T m k l + ∑ m, T i k m * T j m l`
for all `i, j, k, l`. -/
theorem leibniz_of_tensor
    (h : ∀ i j k l, ∑ m, T j k m * T i m l = ∑ m, T i j m * T m k l + ∑ m, T i k m * T j m l)
    (x y z : StructAlg R T) : x * (y * z) = x * y * z + y * (x * z) := by
  refine StructAlg.ext fun e => ?_
  have r1 : ∀ f : Fin d → Fin d → Fin d → R, ∑ m, ∑ b, ∑ c, f b c m = ∑ b, ∑ c, ∑ m, f b c m :=
    fun f => Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
  have r2 : ∀ f : Fin d → Fin d → Fin d → Fin d → R,
      ∑ m, ∑ c, ∑ a, ∑ b, f a b c m = ∑ a, ∑ b, ∑ c, ∑ m, f a b c m := fun f =>
    calc ∑ m, ∑ c, ∑ a, ∑ b, f a b c m = ∑ c, ∑ m, ∑ a, ∑ b, f a b c m := Finset.sum_comm
      _ = ∑ c, ∑ a, ∑ m, ∑ b, f a b c m := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ c, ∑ a, ∑ b, ∑ m, f a b c m :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a, ∑ c, ∑ b, ∑ m, f a b c m := Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ c, ∑ m, f a b c m := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have r3 : ∀ f : Fin d → Fin d → Fin d → Fin d → R,
      ∑ b, ∑ m, ∑ a, ∑ c, f a b c m = ∑ a, ∑ b, ∑ c, ∑ m, f a b c m := fun f =>
    calc ∑ b, ∑ m, ∑ a, ∑ c, f a b c m = ∑ b, ∑ a, ∑ m, ∑ c, f a b c m :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ m, ∑ c, f a b c m := Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ c, ∑ m, f a b c m :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have h1 : (x * (y * z)) e =
      ∑ a, ∑ b, ∑ c, x a * y b * z c * ∑ m, T b c m * T a m e := by
    simp only [StructAlg.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => (r1 _).trans ?_
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun m _ => by ring
  have h2 : (x * y * z) e =
      ∑ a, ∑ b, ∑ c, x a * y b * z c * ∑ m, T a b m * T m c e := by
    simp only [StructAlg.mul_apply, Finset.sum_mul, Finset.mul_sum]
    refine (r2 _).trans ?_
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun m _ => by ring
  have h3 : (y * (x * z)) e =
      ∑ a, ∑ b, ∑ c, x a * y b * z c * ∑ m, T a c m * T b m e := by
    simp only [StructAlg.mul_apply, Finset.mul_sum]
    refine (r3 _).trans ?_
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun m _ => by ring
  rw [StructAlg.add_apply, h1, h2, h3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [h, mul_add]

end StructAlg

end Catalogue
