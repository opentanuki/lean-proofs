"""Proofs of the three stages of the block inverse of the deformed E3 algebra."""

import re

FIRST = ["m0", "m1", "m2", "m3"]
SECOND = ["m32", "m37", "m44", "m49"]
FINAL = ["m109", "m114", "m119", "m124"]
RESIDUAL = [[], ["m10", "m15", "m22", "m27"], ["m98", "m100", "m102", "m104"]]


def matches(circuit):
    outputs = circuit.program.outputs
    by_name = {line.name: line for line in circuit.program.lines}
    return (circuit.mapping["id"] == "M003674" and circuit.values == {"alpha1": 1, "alpha2": 3}
            and len(outputs) == 12 and all(name in by_name for name in (*RESIDUAL[1], *RESIDUAL[2]))
            and all(name in by_name and by_name[name].is_quotient and
                    list(by_name[name].args) == [num, divisor] for name, num, divisor in
                    zip(outputs, FIRST + SECOND + FINAL, ["D"] * 4 + ["Ds"] * 4 + ["Dc"] * 4)))


def block_certificate(circuit, inverse, line_text, wrap, ring):
    """Factor the inverse equations at the four residual wires of each diagonal block.

    The arithmetic in the private lemmas is over a field with arbitrary previous
    numerators. The final application uses definitional equality with the actual
    circuit for all intermediate values.
    """
    tensor = inverse["tensor"]
    wires = {line.name: line_text(line, [], ring) for line in circuit.program.lines}
    inputs = {name: f"x {i}" for i, name in enumerate(circuit.program.input_names())}

    def expression(wire, cut):
        if wire in cut:
            return cut[wire]
        if wire in inputs:
            return inputs[wire]
        return "(" + re.sub(r"\b[a-zA-Z]\w*\b", lambda m: expression(m[0], cut), wires[wire]) + ")"

    def entry(o, j):
        terms = []
        for i in range(12):
            value = tensor[i][j][o]
            if value:
                magnitude = "" if abs(value) == 1 else f"{abs(value)} * "
                terms.append(("- " if value < 0 else "+ ") + magnitude + f"x {i}")
        return "(" + " ".join(terms).removeprefix("+ ") + ")" if terms else None

    def dot(o, values):
        return " + ".join(f"{entry(o, j)} * ({v})" for j, v in values.items() if entry(o, j)) or "0"

    denominator = expression("D", {})
    previous = {"D": "D", **{w: f"u {i}" for i, w in enumerate(FIRST)},
                **{w: f"v {i}" for i, w in enumerate(SECOND)}}
    facts = []
    for o in range(12):
        stage, index = divmod(o, 4)
        cuts = {"D": "D", **{w: f"r {i}" for i, w in enumerate(RESIDUAL[stage])}}
        prefix = {}
        if stage >= 1:
            prefix.update({j: f"u {j} / D" for j in range(4)})
        if stage >= 2:
            prefix.update({4+j: f"v {j} / (D * D)" for j in range(4)})
        columns = [FIRST, SECOND, FINAL][stage]
        z = {4 * stage + j: expression(w, cuts) for j, w in enumerate(columns)}
        divisor = ["D", "(D * D)", "(D * D * D)"][stage]
        total = dot(o, {**prefix, **{j: f"{a} / {divisor}" for j, a in z.items()}})
        value = "1" if o == 0 else "0"
        diagonal = dot(o, z)
        target = f"-(D * r {index})" if stage else (value if o else "D")
        condition = f" (hd : D = {denominator})" if stage or not o else ""
        facts.extend([
            f"private theorem row{o} (F : Type*) [Field F] (x : Fin 12 → F)",
            wrap(f"    (D : F) (hD : D ≠ 0){condition}", 6) if condition else "    (D : F)",
        ])
        if stage:
            residual = expression(RESIDUAL[stage][index], previous)
            args = "u r" if stage == 1 else "u v r"
            facts += [f"    ({args} : Fin 4 → F)", wrap(f"    (hr : r {index} = {residual})", 6)]
            numerator = f"(D * {residual} + ({diagonal}))"
        else:
            numerator = f"({diagonal})"
        facts += [
            wrap(f"    : {total} = {value} := by", 6),
            wrap(f"  have h : {diagonal} = {target} := by", 6),
            *(["    rw [hd]"] if condition else []),
            "    ring",
            "  calc",
            wrap(f"    _ = {numerator} / {divisor} := by", 8),
            *(["      field_simp", "      ring"] if stage else ["      ring"]),
            f"    _ = {value} := by",
        ]
        if stage:
            facts += ["      rw [h, ← hr]", "      ring"]
        elif o == 0:
            facts += ["      rw [h, div_self hD]"]
        else:
            facts += ["      rw [h, zero_div]"]
        facts.append("")

    ty = f"RatFun 12 {ring}"
    products = [dot(o, {j: f"y {j}" for j in range(12)}) for o in range(12)]
    lines = [
        f"  let x := vars 12 {ring}",
        f"  have hProduct (y : Fin 12 → {ty}) :",
        "      (StructAlg.genericMulMatrix T).mulVec y =",
        wrap("        ![" + ", ".join(products) + "] := by", 10),
        "    funext o",
        "    fin_cases o",
        "    all_goals simp [x, StructAlg.genericMulMatrix, Matrix.mulVec, dotProduct, ht, table,",
        "      values, Fin.sum_univ_succ]",
        "    all_goals ring",
        f"  have hm : (StructAlg.genericMulMatrix T).mulVec (program ({ty}) x) =",
        f"      fun o => algebraMap {ring} _ (StructAlg.identityCoords T o) := by",
        "    rw [hProduct, StructAlg.identityCoords_eq e hleft hright]",
    ]
    for name, body in inputs.items():
        lines.append(f"    let {name} := {body}")
    for name, body in wires.items():
        if name not in ("Ds", "Dc"):
            lines.append(f"    let {name} := {body}")
        if name == "m104":
            break
    for sym, group in (("u", FIRST), ("v", SECOND), ("r", RESIDUAL[1]), ("s2", RESIDUAL[2])):
        lines.append(f"    let {sym} : Fin 4 → {ty} := ![{', '.join(group)}]")
    lines += [
        "    have hD : D ≠ 0 := by",
        "      apply mul_ne_zero",
        "      · have h : p = x 0 + x 1 + x 2 + x 3 := by",
        "          dsimp [p, s, t, a0, a1, a2, a3]",
        "          ring",
        "        rw [h]",
        f"        exact (nonvanishing {ring}).1",
        "      · have h : q = x 0 - x 1 - x 2 + x 3 := by",
        "          dsimp [q, s, t, a0, a1, a2, a3]",
        "          ring",
        "        rw [h]",
        f"        exact (nonvanishing {ring}).2",
        "    funext o",
        "    fin_cases o",
        "    all_goals simp only [e, LinearEquiv.apply_symm_apply, Fin.zero_eta, Fin.mk_one,",
        "      Fin.reduceFinMk, Fin.isValue, Matrix.cons_val, map_one, map_zero]",
    ]
    for o in range(12):
        tail = ["", " u r rfl", " u v s2 rfl"][o // 4]
        agreement = " hD rfl" if not 0 < o < 4 else ""
        lines.append(f"    · exact row{o} _ x D{agreement}{tail}")
    return facts, lines
