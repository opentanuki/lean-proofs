"""Finite multiplication tables, the Killing trace, and nested products in their stated bases."""

from fractions import Fraction
import itertools


def literal(data):
    if isinstance(data, (list, tuple)):
        return "![" + ", ".join(map(literal, data)) + "]"
    return str(data)


def lie_tensor(n, orthogonal):
    indices = list(itertools.combinations(range(n), 2) if orthogonal else itertools.permutations(range(n), 2))
    space = []
    for a, b in indices:
        space.append({(a, b): 1, **({(b, a): -1} if orthogonal else {})})
    if not orthogonal:
        space += [{(a, a): 1, (a + 1, a + 1): -1} for a in range(n - 1)]

    def bracket(x, y):
        def at(i, j):
            return sum(x.get((i, k), 0) * y.get((k, j), 0) - y.get((i, k), 0) * x.get((k, j), 0)
                       for k in range(n))
        coords = [at(i, j) for i, j in indices]
        if not orthogonal:
            coords += [sum(at(j, j) for j in range(i + 1)) for i in range(n - 1)]
        return coords
    return [[bracket(x, y) for y in space] for x in space]


def zygotic(n):
    genotypes = list(itertools.combinations_with_replacement(range(n), 2))
    return [[[sum(tuple(sorted((i, j))) == z for i in a for j in b)
              for z in genotypes] for b in genotypes] for a in genotypes]


def johnson(n):
    pairs = list(itertools.combinations(range(n), 2))
    edges = [(i, j) for i, j in pairs if i and (i, j) != (1, 2)]

    def weight(a):
        w = {edge: int(edge == a) for edge in edges}
        for k in range(3, n):
            w[0, k] = -sum(v for (i, j), v in w.items() if k in (i, j))
        w[1, 2] = Fraction(sum((1 if not i else -1) * v for (i, j), v in w.items() if i < 3), 2)
        for k in (1, 2):
            w[0, k] = -sum(v for (i, j), v in w.items() if k in (i, j))
        return w

    def dot(a, b):
        h = {edge: a[edge] * b[edge] for edge in pairs}
        sums = [sum(v for edge, v in h.items() if i in edge) for i in range(n)]
        u = [(s - sum(sums) / (2 * n - 2)) / (n - 2) for s in sums]
        return [h[i, j] - u[i] - u[j] for i, j in edges]

    space = [weight(edge) for edge in edges]
    return [[dot(a, b) for b in space] for a in space]


def terms(tensor, scale):
    d = len(tensor)
    result = []
    for k in range(d):
        summands = []
        for i in range(d):
            for j in range(d):
                v = Fraction(tensor[i][j][k], scale)
                if not v:
                    continue
                number = "" if abs(v) == 1 else f"({abs(v)}) * "
                summands.append(("- " if v < 0 else "+ ") + number + f"a {i} * b {j}")
        result.append(" ".join(summands).removeprefix("+ ") or "0")
    return result


def table(data, ty):
    d = len(data)
    return [f"  let values : Fin {d} → Fin {d} → Fin {d} → {ty} :=",
            "    ![" + ",\n      ".join(literal(slab) for slab in data) + "]"]


def product(space, tensor, scale, laws, wrap, wrap_list):
    d = len(tensor)
    return [
        f"  have hProduct (a b : {space}) (k : Fin {d}) :",
        wrap("      (a * b) k = ![" + ", ".join(terms(tensor, scale)) + "] k := by", 8),
        "    rw [StructAlg.mul_apply]",
        "    fin_cases k",
        wrap_list("    all_goals simp +decide [", ["Fin.sum_univ_succ", *laws], "]", 6),
        *(["    all_goals field_simp [hne4, hne2]"] if scale != 1 else []),
        "    all_goals ring",
    ]


def proof(inst, ring, wrap, wrap_list, closings):
    name = inst.name
    n = inst.circuit.values.get("n")
    if name == "sandwichMatrixCommutator":
        return [
            "  simp only [sandwichMatrixCommutator, LinearMap.mk₂_apply, SandwichMatrixAlgebras.basis,",
            "    structAlg_sum_smul_basis, StructAlg.basis_repr, StructAlg.sub_apply, StructAlg.mul_apply,",
            "    structAlg_equivFun_symm_apply_apply]",
            "  fin_cases k <;> simp +decide [program, SandwichMatrixAlgebras.tensor, Fin.sum_univ_succ,",
            "    finProdFinEquiv_symm_apply, finProdFinEquiv, Fin.divNat, Fin.modNat] <;> ring",
        ]
    if name == "exteriorBosonizationAntipode" and n == 1:
        family = "ExteriorBosonizationHopfAlgebras"
        return [
            f"  let B := {family}.basis 1 {ring}",
            f"  have h (i : Fin 4) : exteriorBosonizationAntipode 1 {ring} (B i) =",
            "      ![B 0, B 3, B 2, -B 1] i := by",
            "    simp only [B, exteriorBosonizationAntipode, Module.Basis.constr_basis]",
            f"    have hc : {family}.card 1 0 = 0 := by decide",
            f"    have hd : {family}.card 1 1 = 1 := by decide",
            "    fin_cases i",
            f"    all_goals simp +decide [{family}.indexEquiv, finProdFinEquiv_symm_apply,",
            "      hc, hd, Fin.divNat, Fin.modNat]",
            "    all_goals rfl",
            f"  change program {ring} u k = B.repr (exteriorBosonizationAntipode 1 {ring}",
            "    (∑ i, u i • B i)) k",
            "  simp only [map_sum, map_smul, h]",
            "  fin_cases k <;> simp +decide [program, Fin.sum_univ_succ, Finsupp.single_apply]",
        ]
    facts = []
    scale = 1
    tensor = None
    if name in ("orthogonalLieBracket", "orthogonalLieKillingForm") and n == 4:
        family = "OrthogonalLieAlgebras"
        tensor = lie_tensor(4, True)
        facts = [f"  have hPair (i : Fin 6) : {family}.pair 4 i =",
                 "      (![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] : Fin 6 → Fin 4 × Fin 4) i := by",
                 "    fin_cases i <;> decide +kernel"]
        laws = [family + ".tensor", family + ".coord", family + ".basisMatrix", "hPair",
                "LinearMap.coe_mk", "AddHom.coe_mk", "Matrix.mul_apply", "Matrix.single_apply",
                "Matrix.sub_apply"]
    elif name == "specialLinearLieKillingForm" and n == 3:
        family = "SpecialLinearLieAlgebras"
        tensor = lie_tensor(3, False)
        facts = [
            *table(tensor, "ℤ"),
            "  have hc : ∀ i j k, OpenTanuki.Tensor.slBracket ℤ 3 i j k = values i j k := by decide +kernel",
            f"  have ht (i j k : Fin 8) : OpenTanuki.Tensor.slBracket {ring} 3 i j k = (values i j k : {ring}) :=",
            f"    (OpenTanuki.Tensor.slBracket_eq_cast {ring} 3 i j k).trans (congrArg Int.cast (hc i j k))",
        ]
        laws = ["ht", "values"]
    elif name.startswith("mendelianZygotic") and n == 3 and not name.endswith(("Weight", "Addition")):
        family = "MendelianZygoticAlgebras"
        tensor, scale = zygotic(n), 4
        facts = [
            f"  have hne4 : (4 : {ring}) ≠ 0 := by",
            f"    rw [show (4 : {ring}) = 2 * 2 by norm_num]",
            "    exact mul_ne_zero hne2 hne2",
            *table(tensor, "ℕ"),
            "  have hc (i j k : Fin 6) : OpenTanuki.Zygotic.count 3 i j k = values i j k := by",
            "    fin_cases i <;> fin_cases j <;> fin_cases k <;> decide +kernel",
            f"  have ht (i j k : Fin 6) : {family}.tensor 3 {ring} i j k =",
            f"      (values i j k : {ring}) / 4 := by",
            "    exact congrArg (fun z : ℕ => (z : " + ring + ") / 4) (hc i j k)",
        ]
        laws = ["ht", "values"]
    elif name.startswith("nortonJohnson") and n == 5 and not name.endswith("Addition"):
        family = "NortonAlgebrasJohnsonGraphs"
        tensor = johnson(n)
        facts = [
            *table(tensor, "ℚ"),
            f"  let f := algebraMap ℚ {ring}",
            f"  have hc : ∀ i j k, {family}.tensor 5 ℚ i j k = values i j k := by decide +kernel",
            f"  have he (a : Fin 5) (i j : ℕ) : f ({family}.extend 5 (Pi.single a 1) i j) =",
            f"      {family}.extend 5 (Pi.single a (1 : {ring})) i j := by",
            f"    simp only [{family}.extend, {family}.edgeValue, {family}.coordAt,",
            "      Pi.single_apply, apply_ite f, apply_dite f, map_sum, map_div₀, map_zero, map_one,",
            "      map_ofNat, map_neg, map_sub, map_add]",
            f"  have ht (i j k : Fin 5) : {family}.tensor 5 {ring} i j k = f (values i j k) := by",
            "    rw [← hc i j k]",
            f"    simp only [{family}.tensor, {family}.proj, he, apply_ite f, map_sum, map_div₀,",
            "      map_zero, map_natCast, map_ofNat, map_mul, map_sub]",
        ]
        laws = ["ht", "values", "map_div₀"]
    elif name in ("orthosymplecticLieSuperbracket", "queerLieSuperbracket", "kacSuperalgebraMultiplication"):
        if name == "kacSuperalgebraMultiplication":
            family = "KacJordanSuperalgebraK10"
            # Expand the two sums once, retaining a symbolic destination. The
            # sparse product then needs only the nonzero destination tests.
            return [
                f"  simp only [{name}, {family}.basis, LinearMap.mul_apply',",
                "    structAlg_sum_smul_basis, StructAlg.basis_repr, StructAlg.mul_apply,",
                "    structAlg_equivFun_symm_apply_apply]",
                f"  simp +decide [Fin.sum_univ_succ, {family}.tensor, {family}.listed, invOf_eq_inv]",
                "  fin_cases k",
                "  all_goals simp +decide [program]",
                *closings,
            ]
        else:
            osp = name.startswith("orthosymplectic")
            family = "OrthosymplecticLieSuperalgebras" if osp else "QueerLieSuperalgebras"
            laws = [family + "." + key for key in ["coord", "basisMat", "unitMat", "parity"]]
            if osp:
                facts = [f"  have hp : {family}.upperPairs 1 = [(1, 1)] := by decide"]
                laws += [family + ".entry", family + ".tri", "hp", "List.getD", "invOf_eq_inv"]
            else:
                laws += [family + ".pos", "Fintype.sum_sum_type", "Matrix.fromBlocks"]
            laws += ["Matrix.mul_apply", "Matrix.sub_apply", "Matrix.smul_apply", "Matrix.add_apply",
                     "smul_eq_mul"]
        laws += [family + ".tensor", "StructAlg.mul_apply", "Fin.sum_univ_succ"]
    else:
        return None
    if tensor is not None:
        facts += product(f"{family} {n} {ring}", tensor, scale, laws, wrap, wrap_list)
        laws = ["hProduct"]
    if name.endswith("Squaring"):
        facts += [f"  rw [{name}]", "  erw [eval_diagonalPolynomial_sum]"]
    if name.endswith("KillingForm"):
        facts += [f"  rw [Subsingleton.elim k 0, {name}_apply]"]
        laws += ["Fin.sum_univ_succ", "Pi.single_apply"]
    else:
        facts.append("  fin_cases k")
    facts.extend([f"  all_goals simp only [{name}, {family}.basis, LinearMap.mul_apply',",
                  "    " + ("Catalogue.associatorMap_apply, " if name.endswith("Associator") else "") +
                  "structAlg_sum_smul_basis, StructAlg.basis_repr,",
                  "    StructAlg.sub_apply]"])
    return [*facts, wrap_list("  all_goals simp +decide [",
                              ["program", *laws, "-StructAlg.equivFun_symm_apply",
                               "structAlg_equivFun_symm_apply_apply", "invOf_eq_inv"], "]", 4),
            *(["  all_goals field_simp [hne4, hne2]"] if scale != 1 else
              ["  all_goals field_simp"] if name.startswith("nortonJohnson") else []),
            *closings]
