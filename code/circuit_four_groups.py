"""Concrete four-element code loops and one-dimensional unitary groups."""


MAPS = {
    "Catalogue.codeLoopAlgebraCommutator",
    "Catalogue.codeLoopAlgebraAssociator",
    "Catalogue.finiteUnitaryGroupAlgebraCommutator",
    "Catalogue.finiteUnitaryGroupAlgebraConjugationAction",
}


def module_text(g, circuit, decl, opening):
    code = decl.startswith("Catalogue.codeLoop")
    assoc = decl.endswith("Associator")
    expected = {"n": 4, "k": 1, "C": {"literal": "1111"}} if code else {"n": 1, "q": 3}
    if circuit.sizes != [4] * (4 if assoc else 3) or circuit.values != expected:
        raise g.GeneratorError(f"{circuit.key}: the four-element rule requires the specified group and arity, got {circuit.values!r}, {circuit.sizes!r}")
    ring = circuit.ring
    method = ("The factor set of the length-four repetition code gives a cyclic group of order four."
              if code else "The unitary group in dimension one is abelian, so its conjugation action fixes every element.")
    out = opening(g, circuit, method, [] if code else ["Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots"])
    out += (REPETITION if code else UNITARY).splitlines()
    basis = (f"CodeLoopAlgebras.basis evenCode factor {ring} (k := 1) number" if code else
             f"UnitaryGroupAlgebrasOverFiniteFields.basis 1 3 1 {ring} e")
    args = " ".join(circuit.args)
    binders = [*circuit.binders(), *([] if code else ["(e : U ≃ Fin 4)"]),
               *circuit.input_binders(), "(k : Fin 4)"]
    applied = g.short(decl) + (" evenCode factor " if code else " 1 3 1 ") + ring
    out += ["", "/-- The four coordinates agree with the catalogue map in the indicated basis. -/",
            g.header("theorem correct", binders, ":"),
            f"    let B := {basis}",
            f"    program {ring} {args} k = (B.repr ({applied}"]
    out.extend(f"      (∑ i, {x} i • B i)" for x in circuit.args)
    out[-1] += ")) k := by"
    out += ["  intro B"]
    if code:
        law = "IsAssociative" if assoc else "IsCommutative"
        out += ["  let e : CodeLoops evenCode factor ≃ Fin 4 :=",
                "    CodeLoops.equiv evenCode factor (k := 1) number",
                f"  have law : Properties.{law} (CodeLoops evenCode factor) := by",
                "    refine ⟨fun a b c => ?_⟩" if assoc else
                "    refine IsMulCommutative.of_comm fun a b => ?_"]
        indices = "ijl" if assoc else "ij"
        out.extend(f"    obtain ⟨{i}, rfl⟩ := e.symm.surjective {x}"
                   for i, x in zip(indices, "abc"))
        out += ["    apply e.injective", "    revert " + " ".join(indices),
                "    decide +kernel"]
        for x, a in zip(circuit.args, "XYZ"):
            out.append(f"  let {a} := ∑ i, {x} i • B i")
        product = "X * Y * Z - X * (Y * Z)" if assoc else "X * Y - Y * X"
        prop = "isAssociative" if assoc else "isCommutative"
        rule = "assoc X Y Z" if assoc else "is_comm.comm X Y"
        out += [f"  change program {ring} {args} k = B.repr ({product}) k",
                f"  rw [(MagmaAlgebra.{prop} {ring} law).{rule}, sub_self, map_zero, Finsupp.zero_apply]",
                "  fin_cases k <;> simp [program]"]
    else:
        comm = decl.endswith("Commutator")
        action = "commutatorMap_apply" if comm else "conjAction_apply"
        out += [f"  have h (i j : Fin 4) : {applied} (B i) (B j) = " + ("0" if comm else "B j") + " := by",
                f"    simp only [B, {g.short(decl)}, UnitaryGroupAlgebrasOverFiniteFields.basis,",
                "      Module.Basis.reindex_apply, MonoidAlgebra.basis_apply,",
                f"      OpenTanuki.GroupTheory.{action}]",
                "    rw [commutes (e.symm i) (e.symm j), " +
                ("sub_self]" if comm else "mul_assoc, mul_inv_cancel, mul_one]"),
                "  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, h]",
                ("  fin_cases k <;> simp [program]" if comm else
                 "  fin_cases k <;> simp +decide [program, Fin.sum_univ_succ] <;> ring")]
    return "\n".join([*out, "", f"end Circuits.{circuit.key}", ""])


REPETITION = """open OpenTanuki.Structures

private def repetition : Submodule (ZMod 2) (Fin 4 → ZMod 2) where
  carrier := {x | ∀ i, x i = x 0}
  zero_mem' := fun _ => rfl
  add_mem' := fun {x y} hx hy i => by simp only [Pi.add_apply, hx i, hy i]
  smul_mem' := fun r x hx i => by simp only [Pi.smul_apply, hx i]

private theorem word (x : repetition) : x.val = fun _ => x.val 0 :=
  funext x.property

private def number : repetition ≃ Fin (2 ^ 1) where
  toFun x := x.val 0
  invFun a := ⟨fun _ => a, fun _ => rfl⟩
  left_inv x := Subtype.ext (word x).symm
  right_inv _ := rfl

private theorem evenCode : IsDoublyEven repetition := by
  intro x
  rw [word x]
  generalize x.val 0 = a
  revert a
  decide +kernel

private def factor : CodeFactorSet repetition where
  value x y := x.val 0 * y.val 0
  zero_left x := zero_mul _
  zero_right x := mul_zero _
  square x := by
    rw [word x]
    change x.val 0 * x.val 0 = _
    generalize x.val 0 = a
    revert a
    decide +kernel
  commutator x y := by
    rw [word x, word y]
    generalize x.val 0 = a
    generalize y.val 0 = b
    revert a b
    decide +kernel
  associator x y z := by
    simp only [Submodule.coe_add, Pi.add_apply]
    rw [word x, word y, word z]
    generalize x.val 0 = a
    generalize y.val 0 = b
    generalize z.val 0 = c
    revert a b c
    decide +kernel
"""


UNITARY = """local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private abbrev K := GaloisField 3 (2 * 1)
private abbrev U := UnitaryGroupsOverFiniteFields 1 3 1

private theorem unitaryCriterion (A : GL (Fin 1) K) :
    A ∈ UnitaryGroupsOverFiniteFields.unitary 1 K (iterateFrobenius K 3 1) ↔
      A.val 0 0 ^ 4 = 1 := by
  change (A.val.map (iterateFrobenius K 3 1))ᵀ * A.val = 1 ↔ _
  rw [← Matrix.ext_iff]
  simp [Fin.forall_fin_one, Matrix.mul_apply, frobenius_def, pow_succ]

private noncomputable def fourthRoots : U ≃ rootsOfUnity 4 K where
  toFun g := ⟨GeneralLinearGroup.det g.val, by
    rw [mem_rootsOfUnity']
    change g.val.val.det ^ 4 = 1
    rw [Matrix.det_eq_elem_of_subsingleton _ 0]
    exact (unitaryCriterion g.val).mp g.property⟩
  invFun z := ⟨GeneralLinearGroup.scalar (Fin 1) z.val, by
    rw [unitaryCriterion]
    change (Matrix.scalar (Fin 1) z.val.val) 0 0 ^ 4 = 1
    simpa using (mem_rootsOfUnity' 4 z.val).mp z.property⟩
  left_inv g := by
    apply Subtype.ext
    apply Units.ext
    change Matrix.scalar (Fin 1) (g.val.val.det) = g.val.val
    ext i j
    fin_cases i
    fin_cases j
    rw [Matrix.det_eq_elem_of_subsingleton _ 0]
    simp
  right_inv z := by
    apply Subtype.ext
    change GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin 1) z.val) = z.val
    simp [GeneralLinearGroup.det_scalar]

/-- An enumeration exists since the unitary scalars are the fourth roots of unity. -/
noncomputable def numbering : U ≃ Fin 4 := by
  have hc : Nat.card Kˣ = 8 := by
    rw [Nat.card_units, GaloisField.card 3 (2 * 1) (by decide)]
    decide
  have h : Nat.card U = 4 := by
    obtain ⟨a, ha⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic Kˣ)
    rw [hc] at ha
    have hp : IsPrimitiveRoot (a ^ 2) 4 := by
      rw [IsPrimitiveRoot.iff_orderOf, orderOf_pow_of_dvd (by decide) (by rw [ha]; decide), ha]
    exact (Nat.card_congr fourthRoots).trans hp.card_rootsOfUnity'
  exact (Nat.equivFinOfCardPos (by rw [h]; decide)).trans (finCongr h)

private theorem commutes (a b : U) : a * b = b * a := by
  apply Subtype.ext
  apply Units.ext
  change a.val.val * b.val.val = b.val.val * a.val.val
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.mul_apply, mul_comm]
"""
