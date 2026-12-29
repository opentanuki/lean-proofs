"""Coordinate evaluation for the polynomial laws of small matrix groups."""


def vector_parts(n, t):
    entries = ", ".join([*(f"v {i}" for i in range(n)), "z"])
    return [
        f"  have hLast (z : {t}) (v : Fin {n} → {t}) :",
        f"      Fin.lastCases (n := {n}) (motive := fun _ => {t}) z v = ![{entries}] := by",
        "    funext j",
        "    fin_cases j <;> rfl",
    ]


def joined(n, m, t):
    entries = ", ".join([*(f"a {i}" for i in range(n)), *(f"b {i}" for i in range(m))])
    return [
        f"  have hAppend (a : Fin {n} → {t}) (b : Fin {m} → {t}) :",
        f"      Fin.append a b = ![{entries}] := by",
        "    funext j",
        "    fin_cases j <;> rfl",
    ]


def heisenberg(inst, t, wrap_list):
    m = int(inst.values["m"])
    items = [inst.name, "LieGroups.heisenbergVector", "LieGroups.heisenbergParts", "hLast", "hAppend",
             "program", "dotProduct", "Fin.sum_univ_succ", "-Fin.natAdd_eq_addNat"]
    if inst.name.endswith("AdjointAction"):
        items.append("heisenbergGroupConjugation")
    return [
        *vector_parts(2 * m, t),
        *joined(m, m, t),
        "  fin_cases k",
        wrap_list("  all_goals simp [", items, "]", 4),
        "  all_goals ring",
    ]


def triangular(inst, t, wrap_list):
    n = int(inst.values["n"])
    strict = inst.name.startswith("unitriangular")
    extra = inst.name.startswith("borel")
    positions = [(i, j) for i in range(n) for j in range(i + strict, n)]
    d = len(positions)
    indices = dict(zip(positions, range(d)))
    at = "LieGroups.strictEntries" if strict else "upperEntries"
    fill = "LieGroups.strictOfCoords" if strict else "upperOfCoords"
    coord = "strictCoord" if strict else "upperCoord"
    entries = ", ".join(f"M {i} {j}" for i, j in positions)
    dense = "; ".join(", ".join(f"v {indices[i, j]}" if (i, j) in indices else "0"
                               for j in range(n)) for i in range(n))
    lines = [
        f"  have hEntries (M : Matrix (Fin {n}) (Fin {n}) ({t})) :",
        f"      {at} {n} M = ![{entries}] := by",
        "    funext j",
        "    fin_cases j <;> rfl",
        f"  have hMatrix (v : Fin {d} → {t}) :",
        f"      {fill} {n} v = !![{dense}] := by",
    ]
    for (i, j), a in indices.items():
        lines.append(f"    have h{a} : {coord} {n} {i} {j} (by decide) = {a} := by decide")
    lines += [
        "    ext i j",
        "    fin_cases i <;> fin_cases j",
        wrap_list("    all_goals simp +decide [", [fill, *(f"h{i}" for i in range(d))], "]", 6),
    ]
    items = [inst.name, "hMatrix", "hEntries", "program", "Matrix.mul_apply", "Fin.sum_univ_succ",
             "-Fin.natAdd_eq_addNat"]
    if extra:
        lines += vector_parts(d, t)
        items.extend(["hLast", "Fin.prod_univ_succ"])
    if not strict:
        items.extend(["LieGroups.upperVariables", "Matrix.adjugate_fin_two", "Matrix.adjugate_fin_three",
                      "Matrix.smul_apply", "smul_eq_mul"])
    elif not inst.name.endswith("Multiplication"):
        members = ", ".join(map(str, range(1, n)))
        lines.append(f"  have hRange : Finset.Ico 1 {n} = ({{{members}}} : Finset ℕ) := by decide")
        items.extend(["hRange", "pow_succ", "Matrix.one_apply", "Matrix.neg_apply", "Matrix.add_apply"])
    return [
        *lines,
        "  fin_cases k",
        wrap_list("  all_goals simp +decide [", items, "]", 4),
        "  all_goals ring",
    ]


def coordinate_proof(inst, ring, wrap_list):
    t = f"MvPolynomial (Fin {sum(inst.circuit.sizes[:-1])}) {ring}"
    if inst.name == "homogeneousTransformationMultiplication":
        return homogeneous_multiplication(ring)
    if inst.name == "quaternionicInnerProduct" and inst.circuit.values.get("n") == 1:
        return [
            "  have hIndex (i : Fin 4) : finProdFinEquiv ((0 : Fin 1), i) = i := by",
            "    fin_cases i <;> decide",
            "  fin_cases k",
            "  all_goals simp [program, quaternionicInnerProduct, QuaternionicInnerProduct.component,",
            "    quaternionConjugation, quaternion_repr, hIndex]",
            "  all_goals ring",
        ]
    if inst.name == "quaternionMatrixVectorProduct" and inst.circuit.values.get("m") == 1 and \
            inst.circuit.values.get("n") == 1:
        return [
            "  have hIndex (i : Fin 4) (j : Fin 1) : finProdFinEquiv (i, j) = i := by",
            "    fin_cases i <;> fin_cases j <;> decide",
            f"  have h := quaternionMatrixVectorProduct_apply 1 1 {ring} v x k 0",
            "  simp only [hIndex, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,",
            "    Module.Basis.equivFun_symm_apply, quaternion_sum_smul_basis, quaternion_repr] at h",
            "  rw [h]",
            "  fin_cases k <;> simp [program] <;> ring",
        ]
    if inst.name.startswith("heisenbergGroup"):
        return heisenberg(inst, t, wrap_list)
    if inst.name.startswith(("borelSubgroup", "specialLinearBorelSubgroup", "unitriangularGroup")):
        return triangular(inst, t, wrap_list)
    if inst.name in ("isometryGroupInverse", "isometryGroupConjugation"):
        return isometry(inst, ring, wrap_list)
    return matrix_law(inst, t, wrap_list)


def homogeneous_multiplication(ring):
    positions = [(i, j) for i in range(4) for j in range(4) if i < 3 or j == 3]
    pairs = ", ".join(f"({i}, {j})" for i, j in positions)
    def entry(i, j):
        return "B.repr u " + str(positions.index((i, j))) if (i, j) in positions else "0"
    rows = [", ".join(entry(i, j) for j in range(4)) for i in range(4)]
    lines = [
        f"  let B := HomogeneousTransformationMatrices.basis {ring}",
        "  let pos : Fin 13 → Fin 4 × Fin 4 :=",
        f"    ![{pairs}]",
        f"  have hOut (u : HomogeneousTransformationMatrices {ring}) (q : Fin 13) :",
        "      B.repr u q = u.1 (pos q).1 (pos q).2 := by",
        "    fin_cases q",
    ]
    for i, j in positions:
        lines.append(f"    · exact TwoBlockUpperTriangularMatrixAlgebras.basis_repr 3 1 {ring} u {i} {j} (by decide)")
    lines += [
        f"  have hIn (u : HomogeneousTransformationMatrices {ring}) (i j : Fin 4) :",
        "      u.1 i j =",
        "        (!![" + ";\n           ".join(rows) + f"] : Matrix (Fin 4) (Fin 4) {ring}) i j := by",
        "    have hu : Matrix.BlockTriangular u.1 (fun p => decide (3 ≤ (p : ℕ))) := u.property",
        "    fin_cases i <;> fin_cases j",
    ]
    for i in range(4):
        for j in range(4):
            if (i, j) in positions:
                lines.append(f"    · exact (hOut u {positions.index((i, j))}).symm")
            else:
                lines.append(f"    · exact @hu {i} {j} (by decide)")
    return [
        *lines,
        f"  have hSum (u : Fin 13 → {ring}) (q : Fin 13) :",
        "      B.repr (∑ i, u i • B i) q = u q := by",
        "    rw [← Module.Basis.equivFun_symm_apply, ← Module.Basis.equivFun_apply,",
        "      LinearEquiv.apply_symm_apply]",
        "  change program _ x y k = B.repr ((∑ i, x i • B i) * (∑ i, y i • B i)) k",
        "  rw [hOut, Subalgebra.coe_mul, Matrix.mul_apply]",
        "  simp only [hIn, hSum]",
        "  fin_cases k <;> simp [program, pos, Fin.sum_univ_succ] <;> ring",
    ]


def matrix_indices(n, m, title="", pair=True):
    width = n * m
    numbers = "; ".join(", ".join(str(m * i + j) for j in range(m)) for i in range(n))
    entries = ", ".join(f"({i}, {j})" for i in range(n) for j in range(m))
    facts, names = [], []
    if pair:
        facts += [
            f"  have hIndex{title} (i : Fin {n}) (j : Fin {m}) : finProdFinEquiv (i, j) =",
            f"      (!![{numbers}] : Matrix (Fin {n}) (Fin {m}) (Fin {width})) i j := by",
            "    fin_cases i; fin_cases j; decide" if width == 1 else
            "    fin_cases i <;> fin_cases j <;> decide",
        ]
        names += [f"hIndex{title}"]
    facts += [
        f"  have hParts{title} (i : Fin {width}) : (@finProdFinEquiv {n} {m}).symm i =",
        f"      (![{entries}] : Fin {width} → Fin {n} × Fin {m}) i := by",
        "    fin_cases i; decide" if width == 1 else "    fin_cases i <;> decide",
    ]
    return facts, [*names, f"hParts{title}"]


MATRIX = [
    "OpenTanuki.GroupTheory.Coordinates.matrixVariables", "Matrix.map_apply", "Matrix.mvPolynomialX_apply",
    "MvPolynomial.rename_X", "Function.comp_apply", "OpenTanuki.vecOfMatrix", "Matrix.of_apply",
    "Matrix.mul_apply", "Matrix.transpose_apply", "Matrix.mulVec", "Matrix.vecMul", "Matrix.add_apply",
    "Matrix.sub_apply",
    "Matrix.one_apply", "dotProduct", "Fin.sum_univ_succ", "-Fin.natAdd_eq_addNat",
]


def isometry(inst, ring, wrap_list):
    n = int(inst.values["n"])
    if n != 2 or "!![0, 1; 1, 0]" not in inst.application:
        return None
    form = f"(!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) {ring})"
    facts = [
        f"  have hForm : {form}⁻¹ = {form} := by",
        "    apply Matrix.inv_eq_right_inv",
        "    ext i j",
        "    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ]",
    ]
    rules = ["hForm", "program", "LieGroups.unvec", "LinearMap.coe_mk", "AddHom.coe_mk", *MATRIX]
    if inst.name.endswith("Conjugation"):
        facts += [
            f"  let A (v : Fin 4 → {ring}) : Matrix (Fin 2) (Fin 2) {ring} :=",
            "    Matrix.of fun i j => v (finProdFinEquiv (i, j))",
            f"  have hVec (v : Fin 4 → {ring}) : OpenTanuki.vecOfMatrix (A v) = v := by",
            "    funext q",
            "    simp [A, OpenTanuki.vecOfMatrix]",
            "  have he := OpenTanuki.GroupTheory.Coordinates.eval_formConjPoly_matrix",
            f"    {form} (A x) (A y) k",
            "  simp only [hVec] at he",
            "  have hp : Fin.append x y = ![x 0, x 1, x 2, x 3, y 0, y 1, y 2, y 3] := by",
            "    funext q",
            "    fin_cases q <;> rfl",
            "  rw [hp] at he",
            "  rw [isometryGroupConjugation, he]",
        ]
        rules.append("A")
    else:
        rules.append(inst.name)
    indices, names = matrix_indices(2, 2)
    return [
        *facts, *indices,
        "  fin_cases k",
        wrap_list("  all_goals simp +decide [", [*rules, *names], "]", 4),
        "  all_goals ring",
    ]

def matrix_law(inst, t, wrap_list):
    name = inst.name
    items = ["program", name, *MATRIX]
    if name == "homogeneousTransformationComposition":
        items.remove("OpenTanuki.GroupTheory.Coordinates.matrixVariables")
        facts, names = matrix_indices(3, 4)
        items += [*names, "homogeneousMatrix", "Fin.castAdd", "Fin.natAdd"]
    elif name == "generalLinearGroupAdjointRepresentation" and inst.circuit.values["n"] == 2:
        facts, names = matrix_indices(2, 2)
        extra, more = matrix_indices(4, 4, "Outer", False)
        facts += extra
        items += [*names, *more, "Matrix.adjugate_fin_two"]
    elif name in ("rotationGroupAdjointAction", "rigidMotionAdjointAction"):
        facts, names = matrix_indices(3, 3)
        items += names
        if name == "rigidMotionAdjointAction":
            facts += joined(3, 3, t)
            items += ["hAppend", "LieGroups.affineLinear", "LieGroups.affineTranslation", "cross_apply",
                      "Matrix.vecHead", "Matrix.vecTail"]
    elif name == "lorentzGroupAdjointAction":
        facts, names = matrix_indices(4, 4)
        items += [*names, "lorentzGroupAdjointAction.conjugate", "lorentzGroupAdjointAction.position",
                  "OpenTanuki.AlgebraicGroups.MatrixAlgGroup.lorentzMatrix",
                  "OpenTanuki.AlgebraicGroups.MatrixAlgGroup.lorentzForm",
                  "Matrix.diagonal_apply", "Matrix.smul_apply", "smul_eq_mul"]
    elif name == "compactSymplecticGroupMultiplication" and inst.circuit.values["n"] == 1:
        facts, names = matrix_indices(4, 1)
        extra, more = matrix_indices(1, 1, "Inner")
        facts += extra
        items += [*names, *more, "LieGroups.quaternionIndex", "LieGroups.quaternionComponent",
                  "Quaternion.re_mul", "Quaternion.imI_mul", "Quaternion.imJ_mul", "Quaternion.imK_mul"]
    else:
        return None
    return [
        *facts,
        "  fin_cases k",
        wrap_list("  all_goals simp +decide [", items, "]", 4),
        "  all_goals ring",
    ]


def rational(circuit, name, ring, size):
    if name == "homogeneousTransformationInverse":
        lines, indices = matrix_indices(3, 4)
        return lines, [*indices, *MATRIX[1:], "Matrix.det_fin_three", "Matrix.adjugate_fin_three",
                       "Matrix.smul_apply", "smul_eq_mul", "div_eq_mul_inv", "Fin.last", "Fin.castSucc"]
    if name not in ("cayleyTransform", "conformalOrthogonalGroupInverse", "affineGroupInverse",
                    "similarityGroupInverse", "affineGroupConjugation") or circuit.values.get("n") != 2:
        return None
    lines, indices = matrix_indices(2, 2)
    lines += [
        f"  have hVar (i : Fin {size}) : algebraMap (MvPolynomial (Fin {size}) {ring})",
        f"      (RatFun {size} {ring}) (MvPolynomial.X i) = vars {size} {ring} i := rfl",
    ]
    rules = [*indices, "hVar", *MATRIX, "Matrix.det_fin_two", "Matrix.adjugate_fin_two", "Matrix.smul_apply",
             "smul_eq_mul", "div_eq_mul_inv", "map_pow"]
    if name == "cayleyTransform":
        rules.append("OpenTanuki.AlgebraicGroups.MatrixAlgGroup.cayleyRat")
    elif name != "conformalOrthogonalGroupInverse":
        lines.extend(joined(4, 2, f"MvPolynomial (Fin {size}) {ring}"))
        rules += ["LieGroups.affineLinear", "LieGroups.affineTranslation", "hAppend", name + ".numerator"]
    return lines, rules

