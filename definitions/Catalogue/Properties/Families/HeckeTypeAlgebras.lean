import Mathlib.GroupTheory.Coxeter.Length

/-! Facts about Coxeter systems that the properties of the Hecke-type algebras share: in a Coxeter
system `(W, S)` whose group is not abelian, two simple reflections `s` and `t` do not commute
(`exists_simple_not_commute`), and then `ℓ(st) = 2` (`length_simple_mul_simple`), so that `st` is
a product of lengths `ℓ(s) + ℓ(t)`, which the products `T_s T_t` and `u_s u_t` of the
Iwahori-Hecke and nilCoxeter algebras record. -/

namespace Catalogue.HeckeTypeAlgebras

variable {B : Type*} {M : CoxeterMatrix B} {W : Type*} [Group W] (cs : CoxeterSystem M W)

/-- If `W` is not abelian, then two simple reflections `s` and `t` do not commute, since the simple
reflections generate `W`. -/
theorem exists_simple_not_commute (h : ∃ x y : W, x * y ≠ y * x) :
    ∃ i j : B, cs.simple i * cs.simple j ≠ cs.simple j * cs.simple i := by
  by_contra hc
  have hc' : ∀ i j : B, cs.simple i * cs.simple j = cs.simple j * cs.simple i :=
    fun i j => by_contra fun hne => hc ⟨i, j, hne⟩
  obtain ⟨x, y, hxy⟩ := h
  apply hxy
  have hs : ∀ (i : B) (y : W), cs.simple i * y = y * cs.simple i := fun i y =>
    cs.simple_induction (p := fun y => cs.simple i * y = y * cs.simple i) y (fun j => hc' i j)
      (by rw [mul_one, one_mul])
      (fun a b ha hb => by rw [← mul_assoc, ha, mul_assoc, hb, ← mul_assoc])
  exact cs.simple_induction (p := fun x => x * y = y * x) x (fun i => hs i y)
    (by rw [mul_one, one_mul])
    (fun a b ha hb => by rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc])

/-- If the simple reflections `s` and `t` do not commute, then `ℓ(st) = 2`. -/
theorem length_simple_mul_simple {i j : B}
    (h : cs.simple i * cs.simple j ≠ cs.simple j * cs.simple i) :
    cs.length (cs.simple i * cs.simple j) = 2 := by
  rcases cs.length_simple_mul (cs.simple j) i with h1 | h1
  · rw [h1, cs.length_simple]
  · exfalso
    rw [cs.length_simple] at h1
    have h0 : cs.simple i * cs.simple j = 1 := cs.length_eq_zero_iff.1 (by omega)
    exact h (by rw [h0, eq_comm, mul_eq_one_comm, h0])

end Catalogue.HeckeTypeAlgebras
