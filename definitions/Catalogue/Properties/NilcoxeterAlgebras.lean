import Catalogue.NilcoxeterAlgebras
import Catalogue.Properties.Families.HeckeTypeAlgebras
import Catalogue.Properties.Transfer

/-! The properties of the nilCoxeter algebras `NC(W)` of finite Coxeter systems `(W, S)` that the
record O000262 asserts, and their commutativity.

* `NC(W)` is associative (`isAssociative`) and unital, with identity `u_1` (`isUnital`), from the
  equations of the structure constants proved with the definition.
* `NC(W)` is local (`isLocal`). The coefficient `ε(x) := x_1` of `u_1` is multiplicative
  (`counit_mul`), since `u_x u_y` has a coefficient at `u_1` only for `x = y = 1`. Products do not
  lower the length: if the coefficients of `x` vanish at every `u_w` with `ℓ(w) < m` and those of
  `y` at every `u_w` with `ℓ(w) < m'`, then those of `xy` vanish at every `u_w` with
  `ℓ(w) < m + m'` (`mul_apply_eq_zero_of_length_lt`). So every `x` with `ε(x) = 0` is nilpotent
  (`isNilpotent_of_counit_eq_zero`), every `x` with `ε(x) ≠ 0` is a unit
  (`isUnit_of_counit_ne_zero`), and of two elements with sum `1` one has `ε ≠ 0`.
* `NC(W)` is commutative when `W` is abelian (`isCommutative`) and not commutative otherwise
  (`not_isCommutative`), since `u_s u_t = u_{st}` and `u_t u_s = u_{ts}` for simple reflections
  `s` and `t` that do not commute. -/

namespace Catalogue.NilcoxeterAlgebras

open Properties

variable {B : Type*} {M : CoxeterMatrix B} {W : Type*} [Group W] [DecidableEq W]
  (cs : CoxeterSystem M W) {d : ℕ} (e : Fin d ≃ W) (F : Type*) [Field F]

/-- For every finite Coxeter system `(W, S)`, every enumeration of `W`, and every field `F`, the
nilCoxeter algebra `NC(W)` is associative: both `(u_x u_y) u_z` and `u_x (u_y u_z)` are `u_{xyz}`
when `ℓ(xyz) = ℓ(x) + ℓ(y) + ℓ(z)` and `0` otherwise. -/
theorem isAssociative : IsAssociative (NilcoxeterAlgebras cs e F) :=
  StructAlg.isAssociative_iff_tensor.2 (tensor_assoc cs e)

/-- For every finite Coxeter system `(W, S)`, every enumeration of `W`, and every field `F`, the
nilCoxeter algebra `NC(W)` is unital, with identity `u_1`. -/
theorem isUnital : Properties.IsUnital (NilcoxeterAlgebras cs e F) :=
  StructAlg.isUnital_of_tensor (e.symm 1) (tensor_one_left cs e) (tensor_one_right cs e)

/-! ### The local property -/

/-- The structure constants at `u_1`: `u_x u_y` has the coefficient `1` at `u_1` when `x = y = 1`
and `0` otherwise. -/
theorem tensor_apply_one (i j : Fin d) :
    tensor cs e F i j (e.symm 1) = if i = e.symm 1 ∧ j = e.symm 1 then 1 else 0 := by
  simp only [tensor, Equiv.apply_symm_apply, cs.length_one]
  by_cases hi : i = e.symm 1
  · by_cases hj : j = e.symm 1
    · subst hi hj
      simp [cs.length_one]
    · have hj' : e j ≠ 1 := fun h => hj (by rw [← h, Equiv.symm_apply_apply])
      have : cs.length (e j) ≠ 0 := fun h => hj' (cs.length_eq_zero_iff.1 h)
      rw [ite_eq_right (fun h => this (by omega)), ite_eq_right (fun h => hj h.2)]
  · have hi' : e i ≠ 1 := fun h => hi (by rw [← h, Equiv.symm_apply_apply])
    have : cs.length (e i) ≠ 0 := fun h => hi' (cs.length_eq_zero_iff.1 h)
    rw [ite_eq_right (fun h => this (by omega)), ite_eq_right (fun h => hi h.1)]

/-- The coefficient `ε(x) := x_1` of `u_1` is multiplicative: `ε(xy) = ε(x) ε(y)`. -/
theorem counit_mul (x y : NilcoxeterAlgebras cs e F) :
    (x * y) (e.symm 1) = x (e.symm 1) * y (e.symm 1) := by
  rw [StructAlg.mul_apply, Finset.sum_eq_single (e.symm 1) (fun i _ hi =>
      Finset.sum_eq_zero fun j _ => by rw [tensor_apply_one, ite_eq_right (fun h => hi h.1), zero_mul,
        zero_mul]) (by simp),
    Finset.sum_eq_single (e.symm 1) (fun j _ hj => by
      rw [tensor_apply_one, ite_eq_right (fun h => hj h.2), zero_mul, zero_mul]) (by simp),
    tensor_apply_one, ite_eq_left ⟨rfl, rfl⟩, one_mul]

/-- Products do not lower the length: if `x_w = 0` whenever `ℓ(w) < m` and `y_w = 0` whenever
`ℓ(w) < m'`, then `(xy)_w = 0` whenever `ℓ(w) < m + m'`. -/
theorem mul_apply_eq_zero_of_length_lt {x y : NilcoxeterAlgebras cs e F} {m m' : ℕ}
    (hx : ∀ k, cs.length (e k) < m → x k = 0) (hy : ∀ k, cs.length (e k) < m' → y k = 0)
    (k : Fin d) (hk : cs.length (e k) < m + m') : (x * y) k = 0 := by
  rw [StructAlg.mul_apply]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  by_cases h : e i * e j = e k ∧ cs.length (e k) = cs.length (e i) + cs.length (e j)
  · by_cases hi : cs.length (e i) < m
    · rw [hx i hi, mul_zero, zero_mul]
    · rw [hy j (by omega), mul_zero]
  · simp only [tensor, ite_eq_right h, zero_mul]

/-- Every element `x` with `ε(x) = x_1 = 0` is nilpotent, since its powers `x^n` have `(x^n)_w = 0`
whenever `ℓ(w) < n`. -/
theorem isNilpotent_of_counit_eq_zero {x : NilcoxeterAlgebras cs e F} (hx : x (e.symm 1) = 0) :
    IsNilpotent x := by
  have hpow : ∀ n : ℕ, ∀ k, cs.length (e k) < n → (x ^ n) k = 0 := by
    intro n
    induction n with
    | zero => intro k hk; omega
    | succ n ih =>
      intro k hk
      rw [pow_succ]
      refine mul_apply_eq_zero_of_length_lt cs e F ih (fun k hk => ?_) k hk
      have h0 : e k = 1 := cs.length_eq_zero_iff.1 (by omega)
      rw [show k = e.symm 1 by rw [← h0, Equiv.symm_apply_apply], hx]
  set L := Finset.univ.sup fun k : Fin d => cs.length (e k)
  exact ⟨L + 1, funext fun k => hpow (L + 1) k
    (Nat.lt_succ_of_le (Finset.le_sup (f := fun k : Fin d => cs.length (e k)) (Finset.mem_univ k)))⟩

/-- The identity of `NC(W)` has the coefficient `1` at `u_1`. -/
theorem one_apply_one : (1 : NilcoxeterAlgebras cs e F) (e.symm 1) = 1 := by
  change (StructAlg.basis (e.symm 1) : NilcoxeterAlgebras cs e F) (e.symm 1) = 1
  rw [StructAlg.basis_apply, ite_eq_left rfl]

/-- Every element `x` with `ε(x) = x_1 ≠ 0` is a unit: `x = c(1 - n)` for `c := x_1` and
`n := 1 - c⁻¹ x`, which has `ε(n) = 0` and is therefore nilpotent. -/
theorem isUnit_of_counit_ne_zero {x : NilcoxeterAlgebras cs e F} (hx : x (e.symm 1) ≠ 0) :
    IsUnit x := by
  set c := x (e.symm 1)
  have hn : IsNilpotent (1 - c⁻¹ • x) := isNilpotent_of_counit_eq_zero cs e F (by
    rw [StructAlg.sub_apply, StructAlg.smul_apply, one_apply_one, inv_mul_cancel₀ hx, sub_self])
  have hu : IsUnit (c⁻¹ • x) := by
    have := hn.isUnit_one_sub
    rwa [sub_sub_cancel] at this
  have hc : IsUnit (algebraMap F (NilcoxeterAlgebras cs e F) c) := (Ne.isUnit hx).map _
  have hx' : x = algebraMap F (NilcoxeterAlgebras cs e F) c * (c⁻¹ • x) := by
    rw [← Algebra.smul_def, smul_smul, mul_inv_cancel₀ hx, one_smul]
  rw [hx']
  exact hc.mul hu

/-- For every finite Coxeter system `(W, S)`, every enumeration of `W`, and every field `F`, the
nilCoxeter algebra `NC(W)` is local: the span of the `u_w` with `w ≠ 1` is a nilpotent ideal with
quotient `F`, so of two elements with sum `1` one has a coefficient `ε ≠ 0` at `u_1` and is a
unit. -/
theorem isLocal : IsLocal (NilcoxeterAlgebras cs e F) := by
  have : Nontrivial (NilcoxeterAlgebras cs e F) := ⟨⟨1, 0, fun h => by
    have := congrFun h (e.symm 1)
    rw [one_apply_one] at this
    exact one_ne_zero this⟩⟩
  refine IsLocalRing.of_is_unit_or_is_unit_of_add_one fun {a b} hab => ?_
  have h1 := congrFun hab (e.symm 1)
  rw [StructAlg.add_apply, one_apply_one] at h1
  by_cases ha : a (e.symm 1) = 0
  · exact Or.inr (isUnit_of_counit_ne_zero cs e F (by rw [ha, zero_add] at h1; rw [h1]; exact one_ne_zero))
  · exact Or.inl (isUnit_of_counit_ne_zero cs e F ha)

/-! ### Commutativity -/

/-- For every finite Coxeter system `(W, S)` whose group `W` is abelian, every enumeration of `W`,
and every field `F`, the nilCoxeter algebra `NC(W)` is commutative, since `u_x u_y` and `u_y u_x`
are both `u_{xy}` or both `0`. -/
theorem isCommutative (h : ∀ x y : W, x * y = y * x) : IsCommutative (NilcoxeterAlgebras cs e F) :=
  StructAlg.isCommutative_iff_tensor.2 fun i j k => by
    simp only [tensor, h (e i) (e j), Nat.add_comm (cs.length (e i))]

/-- For every finite Coxeter system `(W, S)` whose group `W` is not abelian, every enumeration of
`W`, and every field `F`, the nilCoxeter algebra `NC(W)` is not commutative: for simple reflections
`s` and `t` that do not commute, `u_s u_t = u_{st}` and `u_t u_s = u_{ts}` are different basis
elements. -/
theorem not_isCommutative (h : ∃ x y : W, x * y ≠ y * x) :
    ¬IsCommutative (NilcoxeterAlgebras cs e F) := by
  obtain ⟨i, j, hij⟩ := HeckeTypeAlgebras.exists_simple_not_commute cs h
  rw [StructAlg.isCommutative_iff_tensor]
  intro hc
  have h2 := hc (e.symm (cs.simple i)) (e.symm (cs.simple j)) (e.symm (cs.simple i * cs.simple j))
  have hlen : cs.length (cs.simple i * cs.simple j) =
      cs.length (cs.simple i) + cs.length (cs.simple j) := by
    rw [HeckeTypeAlgebras.length_simple_mul_simple cs hij, cs.length_simple, cs.length_simple]
  unfold tensor at h2
  simp only [Equiv.apply_symm_apply] at h2
  rw [ite_eq_left (by simp [hlen]), ite_eq_right (fun h' => hij h'.1.symm)] at h2
  exact one_ne_zero h2

end Catalogue.NilcoxeterAlgebras
