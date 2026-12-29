"""Evaluate a nested Jordan product using the single-product coordinate lemma."""

import itertools

FAMILIES = {
    "symmetricMatrixJordan": "JordanAlgebrasSymmetricMatrices",
    "matrixJordan": "JordanAlgebrasFullMatrices",
    "triangularJordan": "JordanAlgebrasUpperTriangularMatrices",
    "hermitianMatrixJordan": "JordanAlgebrasComplexHermitianMatrices",
    "quaternionHermitianMatrixJordan": "JordanAlgebrasQuaternionHermitianMatrices",
    "jordanSpinFactor": "JordanSpinFactors",
    "hermitianRankThreeJordan": "HermitianJordanAlgebrasRankThree",
}


def products(kind, n, d, ring):
    if kind == "jordanSpinFactor":
        return [" + ".join(f"a {i} * b {i}" for i in range(d)),
                *(f"a 0 * b {i} + a {i} * b 0" for i in range(1, d))]
    if kind in ("hermitianMatrixJordan", "quaternionHermitianMatrixJordan"):
        if n != 2:
            return None
        pairs = [[(k, k), *((i, i) for i in range(2, d))] for k in range(2)]
        pairs.extend([[(0, j), (j, 1)] for j in range(2, d)])
    else:
        if kind == "symmetricMatrixJordan":
            positions = [(i, i) for i in range(n)] + list(itertools.combinations(range(n), 2))
        elif kind == "triangularJordan":
            positions = list(itertools.combinations_with_replacement(range(n), 2))
        else:
            positions = list(itertools.product(range(n), repeat=2))
        at = {p: i for i, p in enumerate(positions)}
        if kind == "symmetricMatrixJordan":
            at.update({p[::-1]: i for i, p in enumerate(positions)})
        pairs = [[(at[i, k], at[k, j]) for k in range(n) if (i, k) in at and (k, j) in at]
                 for i, j in positions]
    return [f"(2 : {ring})⁻¹ * (" +
            " + ".join(f"a {i} * b {j} + b {i} * a {j}" for i, j in row) + ")" for row in pairs]


def proof(inst, ring, wrap, wrap_list, input_append_fact, closings):
    limits = ("Associator", "TripleProduct", "QuadraticRepresentation")
    kind = next((p for p in FAMILIES if inst.name in [p + suffix for suffix in limits]), None)
    if inst.name == "hermitianRankThreeJordanSquaring":
        kind = "hermitianRankThreeJordan"
    if kind is None:
        return None
    family = FAMILIES[kind]
    rank_three = kind == "hermitianRankThreeJordan"
    n = int(inst.values["m" if rank_three or kind == "jordanSpinFactor" else "n"])
    d = inst.circuit.sizes[-1]
    if d > 9:
        return None
    formula = products("symmetricMatrixJordan", 3, d, ring) if rank_three else products(kind, n, d, ring)
    if not formula or len(formula) != d:
        return None
    space = f"{family} {n} {ring}"
    laws = ["Fin.sum_univ_succ", "invOf_eq_inv"]
    facts = []
    reduce = ["    rw [StructAlg.mul_apply]"]
    if rank_three:
        reduce = ["    change (StructAlg.equivFun (a * b)) q = _",
                  f"    rw [{family}.mul_eq_jordanCoords]"]
        laws.extend(family + "." + term for term in (
            "jordanCoords", "coord", "matMul", "entry", "cdMul", "cdConj", "coordAt"))
        laws.extend(["StructAlg.equivFun_apply", "OpenTanuki.cdSign", "Finset.sum_apply"])
    elif kind == "jordanSpinFactor":
        laws.append("OpenTanuki.Tensor.spinFactor")
    else:
        laws += [family + ".tensor", family + ".basisMatrix", family + ".coord",
                 "Matrix.mul_apply", "Matrix.single_apply", "Matrix.smul_apply", "Matrix.add_apply",
                 "Fin.divNat", "Fin.modNat", "Fin.val_natCast", "Matrix.sum_apply", "smul_eq_mul"]
        if kind == "matrixJordan":
            indices, names = inst.matrix_positions()
            facts += indices
            laws.extend([*names, "finProdFinEquiv_symm_apply"])
        elif kind == "triangularJordan":
            laws += [family + ".positions"]
        else:
            laws += ["hermitianPosition", "hermitianBasisMatrix", "hermitianCoord"]
            if kind != "symmetricMatrixJordan":
                laws += [family + ".unit", family + ".component", "← one_add_one_eq_two"]
            if kind == "hermitianMatrixJordan":
                laws += [f"QuadraticAlgebra.{component}_{op}" for component in ("re", "im")
                         for op in ("mul", "star", "smul", "one", "zero")]
            if kind == "quaternionHermitianMatrixJordan":
                laws += [f"Quaternion.{component}_{op}" for component in ("re", "imI", "imJ", "imK")
                         for op in ("mul", "star", "smul")]
    facts.extend([
        f"  have hProduct (a b : {space}) (q : Fin {d}) :",
        wrap("      (a * b) q = ![" + ", ".join(formula) + "] q := by", 8),
        *reduce,
        "    fin_cases q",
        wrap_list("    all_goals simp +decide [", laws, "]", 6),
        "    all_goals field_simp",
        "    all_goals ring",
        *(["    all_goals exact Or.inl trivial"] if rank_three else []),
    ])
    if inst.name.endswith("Squaring"):
        facts += [
            f"  rw [{inst.name}]",
            "  erw [eval_diagonalPolynomial_sum]",
            f"  simp only [LinearMap.mul_apply', {family}.basis, structAlg_sum_smul_basis,",
            "    StructAlg.basis_repr]",
        ]
    elif inst.name.endswith("QuadraticRepresentation"):
        facts += [
            *input_append_fact(inst.circuit),
            f"  rw [{inst.name}, {family}.basis, ← hPoint]",
            "  refine Eq.trans ?_ (StructAlg.eval_quadraticRepresentationPolynomial",
            f"    (StructAlg.equivFun.symm x : {space}) (StructAlg.equivFun.symm y) k).symm",
        ]
    else:
        op = "jordanTripleMap_apply" if inst.name.endswith("TripleProduct") else "associatorMap_apply"
        facts += [
            f"  simp only [{inst.name}, {family}.basis, structAlg_sum_smul_basis,",
            f"    Catalogue.{op}, StructAlg.basis_repr]",
        ]
    return [
        *facts, "  fin_cases k",
        "  all_goals simp only [StructAlg.smul_apply, StructAlg.sub_apply, StructAlg.add_apply,",
        "    hProduct, structAlg_equivFun_symm_apply_apply, program, Fin.zero_eta, Fin.mk_one,",
        "    Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]",
        *(["  all_goals field_simp"] if rank_three else []),
        *closings,
    ]
