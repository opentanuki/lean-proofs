import Catalogue.IwahoriHeckeAlgebras
import Catalogue.Properties.Families.GroupAndRepresentationAlgebras
import Catalogue.Properties.Support.GroupsDiagrams
import Catalogue.Properties.Families.HeckeTypeAlgebras
import OpenTanuki.Standard.GroupAlgebra

/-! The properties of the Iwahori-Hecke algebras `H_q(W)` of finite Coxeter systems `(W, S)` that
the record O000261 asserts, as far as they are proved here, and their noncommutativity.

* For every parameter `q`, `H_q(W)` is unital, with identity `T_1` (`isUnital`): `T_1` acts as the
  identity, and for a reduced word `s_1 ⋯ s_k` of `x` the lengths of `s_j ⋯ s_k` increase with
  the number of letters, so `T_{s_1} (⋯ (T_{s_k} T_1)) = T_x` (`leftAction_single_one`).
* For `q = 1`, `T_s` acts by `T_s T_w = T_{sw}` (`simpleAction_one`), so `T_x T_y = T_{xy}`
  (`tensor_one_eq`) and the coordinate map is an isomorphism with the group algebra `F[W]`
  (`groupAlgebraEquiv`, `groupAlgebraEquiv_mul`). Hence `H_1(W)` is associative
  (`isAssociative_one`) and Frobenius (`isFrobenius_one`), and over a field in which the order of
  `W` is not zero, such as every field of characteristic `0`, it is semisimple by Maschke's theorem
  (`isSemisimple_one`), for the ring structure `instRingOne`.
* For every `q`, `H_q(W)` is not commutative when `W` is not abelian (`not_isCommutative`): two
  simple reflections `s` and `t` do not commute (`HeckeTypeAlgebras.exists_simple_not_commute`),
  `ℓ(st) = 2` (`HeckeTypeAlgebras.length_simple_mul_simple`), and `T_s T_t = T_{st}` and `T_t T_s = T_{ts}` are different basis
  elements.

The associativity of `H_q(W)` and its Frobenius property for every `q ≠ 0` rest on the theory of
reduced words (the exchange condition), which Mathlib does not provide, and are not proved here. -/

namespace Catalogue.IwahoriHeckeAlgebras

open Properties GroupAndRepresentationAlgebras

variable {B : Type*} {M : CoxeterMatrix B} {W : Type*} [Group W] [DecidableEq W]
  (cs : CoxeterSystem M W)

section Action

variable {F : Type*} [Field F]

/-- For a simple reflection `s` and an element `u` with `ℓ(u) < ℓ(su)`, `T_s T_u = T_{su}`. -/
theorem simpleAction_single_of_lt (q : F) (i : B) {u : W}
    (h : cs.length u < cs.length (cs.simple i * u)) :
    simpleAction cs q i (Pi.single u 1) = Pi.single (cs.simple i * u) 1 := by
  have hss : ∀ w : W, cs.simple i * (cs.simple i * w) = w := fun w => by
    rw [← mul_assoc, cs.simple_mul_simple_self, one_mul]
  funext w
  simp only [simpleAction]
  by_cases hw : w = cs.simple i * u
  · subst hw
    have hne : cs.simple i * u ≠ u := fun h' => by rw [h'] at h; exact lt_irrefl _ h
    rw [hss, ite_eq_left h, Pi.single_eq_same, Pi.single_eq_same, Pi.single_eq_of_ne hne, mul_zero,
      add_zero]
  · have hsw : cs.simple i * w ≠ u := fun h' => hw (by rw [← h', hss])
    rw [Pi.single_eq_of_ne hw, Pi.single_eq_of_ne hsw]
    split_ifs with hl
    · by_cases hwu : w = u
      · subst hwu
        exact absurd hl (by omega)
      · rw [Pi.single_eq_of_ne hwu, mul_zero, zero_add]
    · rw [mul_zero]

/-- For a reduced word `ω = s_1 ⋯ s_k`, `T_{s_1} (⋯ (T_{s_k} T_1)) = T_{s_1 ⋯ s_k}`. -/
theorem foldr_single_one (q : F) :
    ∀ ω : List B, cs.IsReduced ω →
      ω.foldr (simpleAction cs q) (Pi.single 1 1) = Pi.single (cs.wordProd ω) 1
  | [], _ => by rw [List.foldr_nil, CoxeterSystem.wordProd_nil]
  | i :: ω, h => by
    have hω : cs.IsReduced ω := by simpa using h.drop 1
    rw [List.foldr_cons, foldr_single_one q ω hω, cs.wordProd_cons]
    refine simpleAction_single_of_lt cs q i ?_
    have h1 : cs.length (cs.wordProd (i :: ω)) = (i :: ω).length := h
    have h2 : cs.length (cs.wordProd ω) = ω.length := hω
    rw [cs.wordProd_cons, List.length_cons] at h1
    omega

/-- For every `x ∈ W`, `T_x T_1 = T_x`. -/
theorem leftAction_single_one (q : F) (x : W) :
    leftAction cs q x (Pi.single 1 1) = Pi.single x 1 := by
  have h := Classical.choose_spec (cs.exists_isReduced x)
  rw [leftAction, reducedWord, foldr_single_one cs q _ h.1, ← h.2]

omit [DecidableEq W] in
/-- For `q = 1`, `T_s` acts by `(T_s v)_w = v_{sw}`, that is, `T_s T_w = T_{sw}`. -/
theorem simpleAction_one (i : B) (v : W → F) :
    simpleAction cs 1 i v = fun w => v (cs.simple i * w) := by
  funext w
  simp only [simpleAction]
  split_ifs <;> ring

omit [DecidableEq W] in
/-- For `q = 1`, `T_{s_1} (⋯ (T_{s_k} v))` is `w ↦ v((s_1 ⋯ s_k)⁻¹ w)`. -/
theorem foldr_one (ω : List B) (v : W → F) :
    ω.foldr (simpleAction cs 1) v = fun w => v ((cs.wordProd ω)⁻¹ * w) := by
  induction ω with
  | nil =>
    funext w
    rw [List.foldr_nil, CoxeterSystem.wordProd_nil, inv_one, one_mul]
  | cons i ω ih =>
    funext w
    rw [List.foldr_cons, simpleAction_one, ih, cs.wordProd_cons, mul_inv_rev, cs.inv_simple,
      mul_assoc]

omit [DecidableEq W] in
/-- For `q = 1`, `T_x` acts by `(T_x v)_w = v_{x⁻¹ w}`, that is, `T_x T_y = T_{xy}`. -/
theorem leftAction_one_param (x : W) (v : W → F) :
    leftAction cs 1 x v = fun w => v (x⁻¹ * w) := by
  have h := Classical.choose_spec (cs.exists_isReduced x)
  rw [leftAction, reducedWord, foldr_one, ← h.2]

end Action

variable {d : ℕ} (e : Fin d ≃ W) (F : Type*) [Field F]

/-! ### The identity -/

/-- For every finite Coxeter system `(W, S)`, every enumeration of `W`, every field `F`, and every
`q ∈ F`, the Iwahori-Hecke algebra `H_q(W)` is unital, with identity `T_1`. -/
theorem isUnital (q : F) : Properties.IsUnital (IwahoriHeckeAlgebras cs e F q) := by
  refine StructAlg.isUnital_of_tensor (e.symm 1) (fun j k => ?_) (fun i k => ?_)
  · simp only [tensor, Equiv.apply_symm_apply, leftAction_one, Pi.single_apply,
      e.apply_eq_iff_eq, eq_comm]
  · simp only [tensor, Equiv.apply_symm_apply, leftAction_single_one, Pi.single_apply,
      e.apply_eq_iff_eq, eq_comm]

/-! ### The parameter `q = 1` -/

/-- For `q = 1` the structure constants of `H_1(W)` are those of the group algebra `F[W]` in the
basis `e_w`: `T_x T_y = T_{xy}`. -/
theorem tensor_one_eq (i j k : Fin d) :
    tensor cs e F 1 i j k =
      ((MonoidAlgebra.basis W F).reindex e.symm).repr
        (((MonoidAlgebra.basis W F).reindex e.symm) i *
          ((MonoidAlgebra.basis W F).reindex e.symm) j) k := by
  rw [← OpenTanuki.structureTensor_apply, OpenTanuki.structureTensor_monoidAlgebra]
  simp only [tensor, leftAction_one_param, OpenTanuki.Tensor.groupAlgebra,
    OpenTanuki.Tensor.twistedGroup, Equiv.symm_symm, Pi.single_apply, inv_mul_eq_iff_eq_mul]
  exact if_congr eq_comm rfl rfl

/-- For `q = 1`, the coordinate map `x ↦ ∑ w, x_w e_w` from `H_1(W)` to the group algebra `F[W]`,
a linear equivalence. -/
noncomputable def groupAlgebraEquiv : IwahoriHeckeAlgebras cs e F 1 ≃ₗ[F] MonoidAlgebra F W :=
  GroupsDiagrams.coordEquiv ((MonoidAlgebra.basis W F).reindex e.symm)

/-- For `q = 1`, the coordinate map from `H_1(W)` to the group algebra `F[W]` preserves products. -/
theorem groupAlgebraEquiv_mul (x y : IwahoriHeckeAlgebras cs e F 1) :
    groupAlgebraEquiv cs e F (x * y) = groupAlgebraEquiv cs e F x * groupAlgebraEquiv cs e F y :=
  GroupsDiagrams.coordEquiv_mul _ (tensor_one_eq cs e F) x y

/-- For every finite Coxeter system `(W, S)`, every enumeration of `W`, and every field `F`, the
Iwahori-Hecke algebra `H_1(W)` with parameter `q = 1` is associative, since it is isomorphic to the
group algebra `F[W]`. -/
theorem isAssociative_one : IsAssociative (IwahoriHeckeAlgebras cs e F 1) :=
  IsAssociative.of_injective (groupAlgebraEquiv cs e F).injective (groupAlgebraEquiv_mul cs e F)
    (monoidAlgebra_isAssociative F W)

/-- The ring structure of `H_1(W)`, with identity `T_1`. -/
noncomputable instance instRingOne : Ring (IwahoriHeckeAlgebras cs e F 1) :=
  StructAlg.ring (StructAlg.basis (e.symm 1))
    (StructAlg.basis_mul_of_tensor fun j k => by
      simp only [tensor, Equiv.apply_symm_apply, leftAction_one, Pi.single_apply,
        e.apply_eq_iff_eq, eq_comm])
    (StructAlg.mul_basis_of_tensor fun i k => by
      simp only [tensor, Equiv.apply_symm_apply, leftAction_single_one, Pi.single_apply,
        e.apply_eq_iff_eq, eq_comm])
    (isAssociative_iff.1 (isAssociative_one cs e F))

/-- For `q = 1`, the coordinate map is a ring isomorphism from `H_1(W)` to `F[W]`. -/
noncomputable def groupAlgebraRingEquiv : IwahoriHeckeAlgebras cs e F 1 ≃+* MonoidAlgebra F W :=
  { (groupAlgebraEquiv cs e F).toEquiv with
    map_mul' := fun x y => groupAlgebraEquiv_mul cs e F x y
    map_add' := fun x y => (groupAlgebraEquiv cs e F).map_add x y }

/-- For every finite Coxeter system `(W, S)`, every enumeration of the `d` elements of `W`, and
every field `F` in which `d ≠ 0`, such as every field of characteristic `0`, the Iwahori-Hecke
algebra `H_1(W)` with parameter `q = 1` is semisimple, since it is isomorphic to the group algebra
`F[W]`, which is semisimple by Maschke's theorem. -/
theorem isSemisimple_one (hd : (d : F) ≠ 0) : IsSemisimple (IwahoriHeckeAlgebras cs e F 1) := by
  have : Fintype W := Fintype.ofEquiv _ e
  refine (isSemisimple_congr (groupAlgebraRingEquiv cs e F)).2
    (monoidAlgebra_isSemisimple F W ?_)
  rwa [Fintype.card_congr e.symm, Fintype.card_fin]

/-- For every finite Coxeter system `(W, S)`, every enumeration of `W`, and every field `F`, the
Iwahori-Hecke algebra `H_1(W)` with parameter `q = 1` is Frobenius, since it is isomorphic to the
group algebra `F[W]`. -/
theorem isFrobenius_one : IsFrobenius F (IwahoriHeckeAlgebras cs e F 1) := by
  have : Finite W := Finite.of_equiv _ e
  exact (isFrobenius_congr (groupAlgebraEquiv cs e F) (groupAlgebraEquiv_mul cs e F)).2
    (monoidAlgebra_isFrobenius F W)

/-! ### Noncommutativity -/

/-- For every finite Coxeter system `(W, S)` whose group `W` is not abelian, every enumeration of
`W`, every field `F`, and every `q ∈ F`, the Iwahori-Hecke algebra `H_q(W)` is not commutative: for
simple reflections `s` and `t` that do not commute, `T_s T_t = T_{st}` and `T_t T_s = T_{ts}` are
different basis elements. -/
theorem not_isCommutative (q : F) (h : ∃ x y : W, x * y ≠ y * x) :
    ¬IsCommutative (IwahoriHeckeAlgebras cs e F q) := by
  obtain ⟨i, j, hij⟩ := HeckeTypeAlgebras.exists_simple_not_commute cs h
  rw [StructAlg.isCommutative_iff_tensor]
  intro hc
  have h2 := hc (e.symm (cs.simple i)) (e.symm (cs.simple j)) (e.symm (cs.simple i * cs.simple j))
  have hl : ∀ {a b : B}, cs.simple a * cs.simple b ≠ cs.simple b * cs.simple a →
      cs.length (cs.simple b) < cs.length (cs.simple a * cs.simple b) := fun hab => by
    rw [HeckeTypeAlgebras.length_simple_mul_simple cs hab, cs.length_simple]
    norm_num
  simp only [tensor, Equiv.apply_symm_apply, leftAction_simple] at h2
  rw [simpleAction_single_of_lt cs q i (hl hij), simpleAction_single_of_lt cs q j (hl hij.symm),
    Pi.single_eq_same, Pi.single_eq_of_ne hij] at h2
  exact one_ne_zero h2

end Catalogue.IwahoriHeckeAlgebras
