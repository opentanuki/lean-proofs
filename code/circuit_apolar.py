"""Read the standard monomial basis from the elimination for a linear Hafnian."""

def applicable(inst):
    return inst.name == "genericHafnianApolarMultiplication" and inst.circuit.values.get("n") == 2


def basis(ring):
    return f"((ApolarAlgebras.basis 1 {ring} (genericHafnian 2 {ring})).reindex (finCongr (hafDimension {ring})))"


def lemmas():
    return """private theorem hafTwo (R : Type*) [Field R] : genericHafnian 2 R = X 0 := by
  rw [genericHafnian, show Finset.univ.filter
      (fun σ : Equiv.Perm (Fin 2) => ∀ i, σ i ≠ i ∧ σ (σ i) = i) = {Equiv.swap 0 1}
        by decide +kernel, Finset.sum_singleton]
  simp +decide [Fin.prod_univ_two, Equiv.swap_apply_def, ApolarAlgebras.pairVar,
    ApolarAlgebras.pairOffset]

private theorem hafCoeff (R : Type*) [Field R] (a : ℕ) :
    ApolarAlgebras.coeffFn 1 (genericHafnian 2 R) [a] = if a = 1 then 1 else 0 := by
  rw [ApolarAlgebras.coeffFn, hafTwo, coeff_X]
  congr 1
  apply propext
  constructor
  · intro he
    have h := DFunLike.congr_fun he 0
    simpa [List.getD, eq_comm] using h
  · rintro rfl
    ext i
    fin_cases i
    simp [List.getD]

private theorem hafElimination (R : Type*) [Field R] [DecidableEq R] :
    ApolarAlgebras.elimination 1 1 (ApolarAlgebras.coeffFn 1 (genericHafnian 2 R)) =
      ([[0], [1]], [(1, [0, 1], [1]), (0, [1, 0], [0, 1])]) := by
  have hm : ApolarAlgebras.monomials 1 1 = [[0], [1]] := by decide +kernel
  norm_num [ApolarAlgebras.elimination, hm, ApolarAlgebras.step, ApolarAlgebras.derivative,
    ApolarAlgebras.reduce, ApolarAlgebras.addPad, List.findIdx?_cons, List.getD,
    List.zipWith, Nat.descFactorial, hafCoeff]

private theorem hafDegree (R : Type*) [Field R] :
    (genericHafnian 2 R).totalDegree = 1 := by rw [hafTwo, totalDegree_X]

private theorem hafDimension (R : Type*) [Field R] [DecidableEq R] :
    ApolarAlgebras.dim 1 R (genericHafnian 2 R) = 2 := by
  rw [ApolarAlgebras.dim, hafDegree, ApolarAlgebras.standardMonomials, hafElimination]
  rfl

private theorem hafTable (R : Type*) [Field R] [DecidableEq R] :
    ApolarAlgebras.table 1 1 (ApolarAlgebras.coeffFn 1 (genericHafnian 2 R)) =
      [[[1, 0], [0, 1]], [[0, 1], [0, 0]]] := by
  have hm : ApolarAlgebras.monomials 1 1 = [[0], [1]] := by decide +kernel
  norm_num [ApolarAlgebras.table, hafElimination, hm, ApolarAlgebras.derivative,
    ApolarAlgebras.reduce, ApolarAlgebras.addPad, List.getD, List.zipWith, Nat.descFactorial,
    show List.range 2 = [0, 1] by decide, hafCoeff]
""".split("\n")


def proof(ring):
    return [
        f"  let B := {basis(ring)}",
        "  have ht (i j o : Fin 2) : OpenTanuki.structureTensor B i j o =",
        "      if i.val + j.val = o.val then 1 else 0 := by",
        "    rw [OpenTanuki.structureTensor_apply]",
        "    simp only [B, Module.Basis.repr_reindex_apply, Module.Basis.reindex_apply,",
        "      ApolarAlgebras.basis, StructAlg.basis_repr, StructAlg.basis_mul_basis_apply]",
        "    simp only [ApolarAlgebras.tensor, ApolarAlgebras.entry,",
        "      finCongr_symm, finCongr_apply, Fin.val_cast]",
        f"    erw [hafDegree {ring}, hafTable {ring}]",
        "    fin_cases i <;> fin_cases j <;> fin_cases o <;> simp +decide [List.getD]",
        f"  change program {ring} u x k = B.repr ((∑ i, u i • B i) * (∑ i, x i • B i)) k",
        "  simp only [repr_mul_eq_structureTensor, Module.Basis.repr_sum_self, ht]",
        "  fin_cases k <;> simp +decide [program, Fin.sum_univ_two] <;> ring",
    ]
