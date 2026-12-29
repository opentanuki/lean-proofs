"""Proof rules for small coordinate maps and basis-independent polynomial maps."""

import re



BOOLEAN_MAPS = {
    "Catalogue.vectorialBooleanFunction",
    "Catalogue.binaryLinearLayer",
    "Catalogue.presentSBox",
    "Catalogue.keccakChi",
}
ADDITION_MAPS = {
    "Catalogue.zassenhausAlgebraAddition",
    "Catalogue.finiteSemifieldAddition",
}
EVALUATION_MAP = "Catalogue.reedSolomonEvaluationEncoding"
SYNDROME_MAP = "Catalogue.bchSyndromes"
BCH_ENCODING = "Catalogue.bchEncoding"


def applies(db, record):
    algorithm = db.find("algorithm", record["algorithm"])
    mapping = db.find("map", algorithm["map"])
    formalization = mapping.get("formalization") or {}
    declarations = formalization.get("declarations") or []
    return bool(declarations and declarations[0]["name"] in BOOLEAN_MAPS | ADDITION_MAPS |
                {"Catalogue.codeLoopAlgebraCommutator", "Catalogue.codeLoopAlgebraAssociator",
                 "Catalogue.finiteUnitaryGroupAlgebraCommutator",
                 "Catalogue.finiteUnitaryGroupAlgebraConjugationAction"} |
                {EVALUATION_MAP, SYNDROME_MAP, BCH_ENCODING})


def module_text(g, db, record, directory):
    circuit = g.Circuit(db, record, directory)
    decl = g.declaration(circuit.mapping, "the statement")["name"]
    if circuit.divides or circuit.domain or circuit.primes:
        raise g.GeneratorError(f"{circuit.key}: this coordinate rule requires a total program with integral coefficients")
    circuit.basis_names = [None] * len(circuit.sizes)
    circuit.space_types = [None] * len(circuit.sizes)
    circuit_four_groups = g.load_rule("circuit_four_groups")
    if decl in circuit_four_groups.MAPS:
        return circuit_four_groups.module_text(g, circuit, decl, opening)
    if decl in BOOLEAN_MAPS:
        return boolean_module(g, circuit, decl)
    if decl in ADDITION_MAPS:
        return addition_module(g, circuit, decl)
    if decl == SYNDROME_MAP:
        return syndrome_module(g, circuit)
    if decl == BCH_ENCODING:
        return bch_encoding(g, circuit)
    return evaluation_module(g, circuit, decl)


def opening(g, circuit, method, imports=()):
    mapping = circuit.mapping
    out = g.module_header(
        circuit, [mapping["formalization"]["module"], g.SUPPORT_GENERAL, *imports],
        f"/-! The circuit {circuit.key} computes {mapping['name']}. The definition `program` "
        f"transcribes the circuit file `{circuit.file_path}`. The theorem `correct` compares its outputs "
        f"with the existing catalogue map. {method}")
    out.extend([f"namespace Circuits.{circuit.key}", "", "open Catalogue MvPolynomial Matrix", ""])
    out.extend(circuit.program_lines(False, f"Fin {circuit.sizes[-1]} → {circuit.ring}"))
    out.append("")
    return out


def boolean_module(g, circuit, decl):
    if len(circuit.sizes) != 2 or circuit.sizes[0] > 5 or circuit.sizes[1] > 5:
        raise g.GeneratorError(f"{circuit.key}: the Boolean rule covers at most five input and output coordinates")
    n, m = circuit.sizes
    if circuit.fixed_ring not in (None, "ZMod 2"):
        raise g.GeneratorError(f"{circuit.key}: the Boolean map is defined over ZMod 2")
    applied = g.short(decl)
    if decl in ("Catalogue.vectorialBooleanFunction", "Catalogue.binaryLinearLayer"):
        if (circuit.values.get("n"), circuit.values.get("m")) != (n, m):
            raise g.GeneratorError(f"{circuit.key}: the Boolean parameters do not match the circuit shape")
        table = decl == "Catalogue.vectorialBooleanFunction"
        kind = f"(Fin {n} → ZMod 2) → (Fin {m} → ZMod 2)" if table else f"Matrix (Fin {m}) (Fin {n}) (ZMod 2)"
        value = g.element_value(circuit.values.get("S" if table else "A"), kind, None, {})
        if not value:
            raise g.GeneratorError(f"{circuit.key}: the Boolean table or matrix has no representation")
        applied += f" {n} {m} {value}"
    x = circuit.args[0]
    entries = ", ".join(f"{x} {i}" for i in range(n))
    out = opening(g, circuit, "The proof checks the two possible values of each input coordinate.")
    out += ["set_option maxHeartbeats 4000000 in",
            "/-- Each coordinate agrees at every input over the field with two elements. -/",
            f"theorem correct ({x} : Fin {n} → ZMod 2) (k : Fin {m}) :",
            g.wrap(f"    program (ZMod 2) {x} k = {applied} {x} k := by", 6),
            f"  have hv : {x} = ![{entries}] := by",
            "    funext i",
            "    fin_cases i <;> rfl",
            "  rw [hv]"]
    for i in range(n):
        out.append(f"  generalize {x} {i} = bit{i}")
    out.append("  fin_cases k")
    for i in range(n):
        out.append(f"  all_goals fin_cases bit{i}")
    out.append("  all_goals decide")
    return "\n".join([*out, "", f"end Circuits.{circuit.key}", ""])


def syndrome_module(g, circuit):
    if circuit.fixed_ring != "ZMod 2":
        raise g.GeneratorError(f"{circuit.key}: the syndrome rule requires a binary base field")
    values = circuit.values
    n, e, b, delta = (values.get(name) for name in ("n", "e", "b", "delta"))
    h, alpha = (values.get(name) for name in ("h", "alpha"))
    if isinstance(h, dict):
        h = h.get("literal")
    if isinstance(alpha, dict):
        alpha = alpha.get("literal")
    coefficients = g.univariate(h.replace("x", "X")) if isinstance(h, str) else None
    if (any(type(v) is not int or v < 1 for v in (n, e, b, delta)) or delta < 2
            or circuit.sizes != [n, e * (delta - 1)] or alpha != "x"
            or not coefficients or len(coefficients) != e + 1 or coefficients[-1] != 1
            or (b + delta - 2) * (n - 1) > 40):
        raise g.GeneratorError(f"{circuit.key}: the parameters do not give a supported root-power syndrome map")
    x = circuit.args[0]
    d = circuit.sizes[-1]
    out = opening(g, circuit, "The proof evaluates each power of the recorded root in the quotient basis.",
                  [g.SUPPORT_EVALUATION, "Mathlib.Algebra.Field.ZMod"])
    out += ["local instance : Fact (Nat.Prime 2) := ⟨by decide⟩", "",
            f"private noncomputable abbrev modulus : Polynomial (ZMod 2) := {g.polynomial_text(coefficients)}",
            "",
            "set_option linter.unusedSimpArgs false in",
            "set_option maxHeartbeats 4000000 in",
            "/-- Each syndrome has the recorded coordinates in the power basis of the quotient. -/",
            f"theorem correct ({x} : Fin {n} → ZMod 2) (k : Fin {d}) :",
            g.wrap(f"    program (ZMod 2) {x} k = bchSyndromes {n} {e} (ZMod 2) modulus "
                   f"(by unfold modulus; quotient_side) (by unfold modulus; quotient_side) "
                   f"(AdjoinRoot.root modulus) {b} {delta} {x} k := by", 6)]
    powers = sorted({(b + j) * i for j in range(delta - 1) for i in range(n)})
    basis = f"monicQuotientBasis modulus {e} (by unfold modulus; quotient_side) (by unfold modulus; quotient_side)"
    lines, names = g.quotient_power_facts(coefficients, basis, powers)
    out += [line.replace("(by simp only", "(by unfold modulus; simp only") for line in lines]
    out.append("  simp only [basisPowCoord, map_pow, AdjoinRoot.mk_X, map_one, pow_zero, pow_one] at "
               + " ".join(names))
    reductions, residues = g.quotient_residue_facts(coefficients, powers, 2)
    out += reductions
    positions = ", ".join(f"({i // e}, {i % e})" for i in range(d))
    out += [f"  have hpos (j : Fin {d}) : (@finProdFinEquiv {delta - 1} {e}).symm j =",
            f"      (![{positions}] : "
            f"Fin {d} → Fin {delta - 1} × Fin {e}) j := by",
            "    fin_cases j <;> decide",
            "  have hPow (a c : ℕ) : (AdjoinRoot.root modulus ^ a) ^ c =",
            "      AdjoinRoot.mk modulus (Polynomial.X ^ (a * c)) := by",
            "    rw [← pow_mul, ← AdjoinRoot.mk_X, map_pow]",
            "  simp only [program, bchSyndromes, LinearMap.pi_apply, LinearMap.comp_apply, hpos,",
            "    Fintype.linearCombination_apply, map_sum, map_smul, Module.Basis.coord_apply, smul_eq_mul, hPow]",
            "  fin_cases k",
            "  all_goals simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.sum_univ_succ,",
            "    Matrix.cons_val, " + ", ".join([*names, *residues]) + "]",
            "  all_goals ring"]
    return "\n".join([*out, "", f"end Circuits.{circuit.key}", ""])


def bch_encoding(g, circuit):
    """The binary (7, 4) instance whose two roots have the same cubic minimal polynomial."""
    values = circuit.values
    modulus, alpha = (values.get(name) for name in ("h", "alpha"))
    modulus = modulus.get("literal") if isinstance(modulus, dict) else modulus
    alpha = alpha.get("literal") if isinstance(alpha, dict) else alpha
    polynomial = g.univariate(modulus.replace("x", "X")) if isinstance(modulus, str) else None
    n, e, b, delta, k = (values.get(name) for name in ("n", "e", "b", "delta", "k"))
    if (circuit.fixed_ring != "ZMod 2" or (n, e, b, delta, k) != (7, 3, 1, 3, 4)
            or circuit.sizes != [k, n] or alpha != "x" or polynomial != [1, 1, 0, 1]):
        raise g.GeneratorError(f"{circuit.key}: the generator has no BCH encoder rule at these parameters")
    x = circuit.args[0]
    out = opening(g, circuit, "The proof checks the order of the root and the generator polynomial.",
                  ["Circuits.Support.FieldConstants", "Mathlib.Tactic.ReduceModChar"])
    out += [
        "local instance : Fact (Nat.Prime 2) := ⟨by decide⟩",
        "private noncomputable abbrev modulus : Polynomial (ZMod 2) := 1 + Polynomial.X + Polynomial.X ^ 3",
        "private theorem monicModulus : modulus.Monic := by unfold modulus; monicity!",
        "private theorem degreeModulus : modulus.natDegree = 3 := by unfold modulus; compute_degree!",
        "private theorem irreducibleModulus : Irreducible modulus := by",
        "  refine Circuits.FieldConstants.irreducible_of_no_root (by decide) degreeModulus ?_",
        "  intro a",
        "  change Polynomial.eval a (1 + Polynomial.X + Polynomial.X ^ 3 : Polynomial (ZMod 2)) ≠ 0",
        "  rw [Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]",
        "  fin_cases a <;> decide",
        "local instance : Fact (Irreducible modulus) := ⟨irreducibleModulus⟩",
        "private noncomputable abbrev root : AdjoinRoot modulus := AdjoinRoot.root modulus",
        "local instance : CharP (AdjoinRoot modulus) 2 :=",
        "  charP_of_injective_algebraMap (algebraMap (ZMod 2) (AdjoinRoot modulus)).injective 2",
        "private theorem rootRelation : 1 + root + root ^ 3 = 0 := by",
        "  simpa [modulus, root, Polynomial.eval₂_add, Polynomial.eval₂_X_pow] using",
        "    AdjoinRoot.eval₂_root modulus",
        "private theorem rootOrder : orderOf root = 7 := by",
        "  let : Fact (Nat.Prime 7) := ⟨by decide⟩",
        "  have hTwo : (2 : AdjoinRoot modulus) = 0 := by",
        "    exact_mod_cast Circuits.FieldConstants.natCast_char_eq_zero 2 modulus",
        "  refine orderOf_eq_prime ?_ ?_",
        "  · have h := rootRelation",
        "    linear_combination (norm := (ring_nf; simp [hTwo]))",
        "      (root ^ 4 + root ^ 2 + root + 1) * h",
        "  · intro h",
        "    have relation := rootRelation",
        "    rw [h] at relation",
        "    simp [one_add_one_eq_two, hTwo] at relation",
        "private theorem generator_eq : bchGenerator 1 3 modulus root = modulus := by",
        "  have h₁ : minpoly (ZMod 2) root = modulus :=",
        "    (minpoly.eq_of_irreducible_of_monic irreducibleModulus",
        "      (by rw [show root = AdjoinRoot.root modulus from rfl, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])",
        "      monicModulus).symm",
        "  have h₂ : minpoly (ZMod 2) (root ^ 2) = modulus := by",
        "    symm",
        "    apply minpoly.eq_of_irreducible_of_monic irreducibleModulus _ monicModulus",
        "    have h := congrArg (fun a : AdjoinRoot modulus => a ^ 2) rootRelation",
        "    simp only [add_pow_char (p := 2), one_pow, zero_pow (by decide : 2 ≠ 0)] at h",
        "    simpa [modulus, ← pow_mul] using h",
        "  unfold bchGenerator",
        "  have hr : Finset.range (3 - 1) = {0, 1} := by decide",
        "  rw [hr, Finset.lcm_insert, Finset.lcm_singleton]",
        "  simp [h₁, h₂, lcm_same, monicModulus.normalize_eq_self]",
        "",
        "set_option linter.unusedSimpArgs false in",
        "/-- Each output equals the corresponding coefficient of the encoded message. -/",
        f"theorem correct ({x} : Fin 4 → ZMod 2) (j : Fin 7) :",
        g.wrap(f"    program (ZMod 2) {x} j = bchEncoding 7 3 (ZMod 2) modulus "
               f"⟨monicModulus, irreducibleModulus, degreeModulus⟩ root rootOrder 1 3 4 "
               f"(by rw [generator_eq, degreeModulus]) {x} j := by", 6),
        "  simp only [bchEncoding, generator_eq]",
        "  fin_cases j",
        "  all_goals simp [program, polyMulEncoding, modulus, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,",
        "    Fin.sum_univ_succ, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]",
        "  all_goals ring",
    ]
    return "\n".join([*out, "", f"end Circuits.{circuit.key}", ""])


def addition_module(g, circuit, decl):
    n = circuit.sizes[-1]
    if circuit.sizes != [n, n, n]:
        raise g.GeneratorError(f"{circuit.key}: the addition rule expects equally sized coordinate vectors")
    ring = circuit.ring
    values = circuit.values
    p = values.get("p")
    if type(p) is not int or not circuit.db.checker._is_prime(p):
        raise g.GeneratorError(f"{circuit.key}: the addition map requires a fixed prime")
    if decl == "Catalogue.finiteSemifieldAddition":
        if values.get("N") != n:
            raise g.GeneratorError(f"{circuit.key}: the semifield dimension does not match the circuit")
        rt = f"(ZMod {p})"
        extra = [f"(T : OpenTanuki.Tensor {n} {n} {n} {rt})", f"(hT : IsSemifieldTensor {p} {n} T)"]
        applied = f"finiteSemifieldAddition {p} {n} T hT"
    else:
        r = values.get("r")
        if type(r) is not int or r < 1 or p**r != n:
            raise g.GeneratorError(f"{circuit.key}: the enumeration size does not match the circuit")
        rt = ring
        extra = [*circuit.binders("Field"), "{K : Type*}", "[Field K]", "[DecidableEq K]",
                 f"(e : K ≃ Fin {n})", f"[Algebra K {ring}]"]
        applied = f"zassenhausAlgebraAddition {p} {r} e {ring}"
    x, y = circuit.args
    point = f"Fin.append {x} {y}"
    binders = [*extra, f"({x} {y} : Fin {n} → {rt})", f"(k : Fin {n})"]
    lemmas = [g.short(decl), "basisAddition", "map_add", "eval_X"]
    if decl == "Catalogue.finiteSemifieldAddition":
        lemmas.extend(["Fin.append_left", "Fin.append_right"])
    out = opening(g, circuit, "The coordinates of addition are independent of the chosen basis.")
    out += [f"local instance : Fact (Nat.Prime {p}) := ⟨by decide⟩", "",
            "/-- Addition agrees in every basis admitted by the map's parameters. -/",
            g.header("theorem correct", binders, ":"),
            g.wrap(f"    program {rt} {x} {y} k = eval ({point}) ({applied} k) := by", 6),
            f"  simp only [{', '.join(lemmas)}]",
            "  fin_cases k <;> rfl"]
    return "\n".join([*out, "", f"end Circuits.{circuit.key}", ""])


def evaluation_module(g, circuit, decl):
    if len(circuit.sizes) != 2:
        raise g.GeneratorError(f"{circuit.key}: evaluation requires one input vector")
    k, n = circuit.sizes
    if (circuit.values.get("k"), circuit.values.get("n")) != (k, n) or n > 8:
        raise g.GeneratorError(f"{circuit.key}: evaluation dimensions do not match a supported instance")
    points = circuit.values.get("alpha")
    if isinstance(points, dict) and points.keys() == {"literal"}:
        points = points["literal"]
    if not isinstance(points, str) or not re.fullmatch(r"[0-9]+", points) or len(points) != n:
        raise g.GeneratorError(f"{circuit.key}: evaluation points must be a tuple of one-digit integers")
    entries = list(map(int, points))
    differences = {abs(a - b) for a in entries for b in entries if a != b}
    if len(set(entries)) != n or any(d != 1 and d not in circuit.assumed for d in differences):
        raise g.GeneratorError(f"{circuit.key}: the record does not ensure that the evaluation points are distinct")
    ring, x = circuit.ring, circuit.args[0]
    ty = f"Fin {n} → {ring}"
    vector = "![" + ", ".join(points) + "]"
    scalar_binders = [*circuit.binders("Field"), *(f"[Invertible ({d} : {ring})]" for d in sorted(differences - {1}))]
    out = opening(g, circuit, "The proof checks distinctness of the recorded points and reads the Vandermonde matrix.")
    out += ["/-- The evaluation points are distinct under the recorded invertibility assumptions. -/",
            g.header("private theorem points_injective", scalar_binders, ":"),
            f"    Function.Injective ({vector} : {ty}) := by",
            "  intro i j h",
            "  fin_cases i <;> fin_cases j"]
    for a in entries:
        for b in entries:
            if a == b:
                out.append("  · rfl")
                continue
            d = abs(a - b)
            ne = f"(one_ne_zero : (1 : {ring}) ≠ 0)" if d == 1 else f"(Invertible.ne_zero ({d} : {ring}))"
            out += ["  · exfalso", f"    change ({a} : {ring}) = {b} at h",
                    f"    apply {ne}",
                    f"    linear_combination {'-' if b > a else ''}h"]
    binders = [*scalar_binders, f"({x} : Fin {k} → {ring})", f"(j : Fin {n})"]
    out += ["", "/-- Each output is the value at the corresponding recorded evaluation point. -/",
            g.header("theorem correct", binders, ":"),
            g.wrap(f"    program {ring} {x} j = {g.short(decl)} {n} {k} {ring} "
                   f"{vector} (points_injective {ring}) {x} j := by", 6),
            "  fin_cases j <;>",
            f"    simp [program, {g.short(decl)}, Matrix.mulVec, dotProduct]"]
    return "\n".join([*out, "", f"end Circuits.{circuit.key}", ""])
