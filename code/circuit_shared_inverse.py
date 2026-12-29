"""Inverse certificates for monoid and group algebras with a single denominator.

The numerator vector is read from the last quotient or reciprocal products in
the circuit. The first lemma proves that this extraction preserves every output
by definitional equality and the sign law. The second lemma is a division-free
check of the product against the algebra's multiplication table. Only then is
the factor cancelled, at the generic point of the map.
"""

# Map declaration, specialized dimension, parameter, basis, index of the identity.
TABLES = {
    "partialRotationMonoidInverse": (7, {"n": 2}, "PartialRotationMonoidAlgebras.basis 2", 4),
    "elementaryAbelian2GroupAlgebraInverse": (8, {"n": 3}, "ElementaryAbelian2GroupAlgebras.basis 3", 0),
    "groupAlgebraInverseForTheDihedralGroups": (8, {"N": 4}, "DihedralGroupAlgebras.basis 4", 0),
}


def cut(circuit, name):
    """Separate a common scalar reciprocal without commuting any other gates."""
    if name not in TABLES:
        return None
    size, parameters, basis, unit = TABLES[name]
    program = circuit.program
    if (circuit.values != parameters or len(program.inputs) != 1 or len(program.inputs[0]) != size
            or program.constants or len(program.outputs) != size):
        return None
    lines = {line.name: line for line in program.lines}
    divs = [line for line in program.lines if line.divides]
    if (not divs or len({line.args[-1] for line in divs}) != 1 or
            any(w not in lines for w in program.outputs)):
        return None
    if all(line.is_quotient for line in divs) and set(program.outputs) == {line.name for line in divs}:
        nums = [(lines[w].args[0], 1) for w in program.outputs]
        excluded = set(program.outputs)
        reciprocal = False
    elif len(divs) == 1 and divs[0].is_reciprocal:
        inverse = divs[0].name
        excluded = {inverse, *program.outputs}
        nums = []
        for wire in program.outputs:
            line = lines[wire]
            if not (line.is_product and line.factors[1] == inverse and abs(line.coefficient) == 1):
                return None
            nums.append((line.factors[0], line.coefficient))
        reciprocal = True
    else:
        return None
    kept = [line for line in program.lines if line.name not in excluded]
    if (any(set(line.operands()) & excluded for line in kept)
            or any(w in excluded for w, _ in nums) or divs[0].args[-1] in excluded):
        return None
    return size, basis, unit, nums, kept, reciprocal


def vector(size, unit, value):
    return "![" + ", ".join(value if i == unit else "0" for i in range(size)) + "]"


def lemmas(certificate, circuit, line_text, wrap, lean_name):
    size, _, unit, nums, kept, reciprocal = certificate
    denominator = "divisors F x 0"
    factor = f" * (1 / {denominator})" if reciprocal else f" / {denominator}"
    numerators = [("-" if c < 0 else "") + lean_name(w) for w, c in nums]
    signs = (["  fin_cases j"] + ["  · " + ("exact (neg_mul _ _).symm" if c < 0 else "rfl")
                                 for _, c in nums] if any(c < 0 for _, c in nums)
             else ["  fin_cases j <;> rfl"])
    return [
        "set_option linter.unusedVariables false in",
        f"private def numerators (F : Type*) [Field F] (x : Fin {size} → F) : Fin {size} → F :=",
        *(f"  let {lean_name(name)} := x {i}" for i, name in enumerate(circuit.program.input_names())),
        *(wrap(f"  let {lean_name(line.name)} := {line_text(line, [], 'F')}", 6) for line in kept),
        "  ![" + ", ".join(numerators) + "]",
        "",
        f"private theorem output_eq (F : Type*) [Field F] (x : Fin {size} → F) (j : Fin {size}) :",
        f"    program F x j = numerators F x j{factor} := by",
        *signs,
        "",
        "set_option maxHeartbeats 8000000 in",
        "/-- Left multiplication carries the numerators to the denominator times the unit. -/",
        f"private theorem product_eq (F : Type*) [Field F] (x : Fin {size} → F) (o : Fin {size}) :",
        "    (∑ i, ∑ j, (if W i j = o then (1 : F) else 0) * x i * numerators F x j) =",
        f"      {vector(size, unit, denominator)} o := by",
        "  fin_cases o",
        "  all_goals simp +decide [Fin.sum_univ_succ, W]",
        "  all_goals simp only [numerators, divisors, Matrix.cons_val, Fin.isValue]",
        "  all_goals grind only",
        "",
    ]


def proof(certificate, count, ring):
    size, basis, unit, _, _, reciprocal = certificate
    ty = f"RatFun {size} {ring}"
    x = f"vars {size} {ring}"
    hn = ["hn" + ".2" * i + (".1" if i + 1 < count else "") for i in range(count)]
    norm = "one_div, " if reciprocal else "div_eq_mul_inv, "
    return [
        f"  let B : Module.Basis (Fin {size}) {ring} _ := {basis} {ring}",
        f"  have hT (i j k : Fin {size}) : structureTensor B i j k = if W i j = k then 1 else 0 :=",
        f"    structure_table {ring} i j k",
        f"  have he : ∀ o : Fin {size}, B.repr 1 o = {vector(size, unit, '1')} o :=",
        "    repr_one_eq B _ (by",
        "      intro j o",
        "      fin_cases j <;> fin_cases o <;> simp +decide [Fin.sum_univ_succ, hT, W])",
        f"  have hn := nonvanishing {ring}",
        f"  have hd := mul_inv_cancel₀ (divisors_ne_zero ({ty}) ({x})",
        "    " + " ".join(hn[:4]),
        *(["    " + " ".join(hn[4:])] if count > 4 else []),
        "    0)",
        f"  have key : inverseRational B = program ({ty}) ({x}) := by",
        "    refine inverseRational_eq_of_mul B _ fun o => ?_",
        "    simp only [he, hT, apply_ite, map_zero, map_one, output_eq,",
        f"      {norm}← mul_assoc, ← Finset.sum_mul]",
        "    rw [product_eq]",
        "    fin_cases o <;> simp [hd]",
        "  exact (congrFun key k).symm",
    ]
