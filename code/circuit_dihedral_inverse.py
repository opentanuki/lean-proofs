"""The inverse in the group algebra of the symmetries of a square.

Write a group element as a pair of elements of the cyclic algebra of order
four. Multiplication by the pair (a*, -b) gives a central element with three
coordinates. Its adjugate needs only quadratics in these three coordinates.
The expansion of each output of the circuit is checked separately in Lean.
"""

def certificate_prelude():
    """Reflect integer polynomials into the kernel normalizer for commutative rings."""
    return [
        "private abbrev PolyExpr := Lean.Grind.CommRing.Expr", "",
        "private def env {F : Type*} (x : Fin 8 → F) : Lean.RArray F :=",
        "  .branch 4 (.branch 2 (.branch 1 (.leaf (x 0)) (.leaf (x 1)))",
        "      (.branch 3 (.leaf (x 2)) (.leaf (x 3))))",
        "    (.branch 6 (.branch 5 (.leaf (x 4)) (.leaf (x 5)))",
        "      (.branch 7 (.leaf (x 6)) (.leaf (x 7))))", "",
        "private theorem expand {F : Type*} [Field F] (x : Fin 8 → F) (a b : PolyExpr)",
        "    (h : (a.toPoly_k == b.toPoly_k) = true) : a.denote (env x) = b.denote (env x) := by",
        "  apply Lean.Grind.CommRing.Expr.eq_of_toPoly_eq",
        "  simpa only [Lean.Grind.CommRing.Expr.toPoly_k_eq_toPoly] using h", "",
        "private def word (a b c d e : Nat) : PolyExpr :=",
        "  .mul (.mul (.mul (.mul (.var a) (.var b)) (.var c)) (.var d)) (.var e)", "",
        "private def corr (j : Nat) : PolyExpr :=",
        "  let p : Nat → PolyExpr := fun i => .mul (.var i) (.var ((i + j) % 4))",
        "  let q : Nat → PolyExpr := fun i => .mul (.var (i + 4)) (.var (4 + (i + j) % 4))",
        "  let u : PolyExpr := .add (.add (.add (p 0) (p 1)) (p 2)) (p 3)",
        "  .sub (.sub (.sub (.sub u (q 0)) (q 1)) (q 2)) (q 3)", "",
        "private def normExpr : PolyExpr :=",
        "  let a := corr 0",
        "  let b : PolyExpr := .mul (.num 2) (corr 1)",
        "  let c := corr 2",
        "  .mul (.mul (.add (.add a b) c) (.add (.sub a b) c)) (.sub a c)", "",
        "private def adjExpr : Fin 3 → PolyExpr :=",
        "  let a := corr 0",
        "  let b := corr 1",
        "  let c := corr 2",
        "  let d : PolyExpr := .mul (.num 2) (.pow b 2)",
        "  ![.sub (.mul a (.add a c)) d, .mul (.neg (.sub a c)) b, .sub d (.mul c (.add a c))]", "",
    ]


def code(circuit, index):
    """Reify a left-associated sum of signed, scaled words in the input variables."""
    lines = {w.name: w for w in circuit.program.lines}
    names = {name: i for i, name in enumerate(circuit.program.input_names())}
    inverse, = [w for w in lines.values() if w.divides]
    den = index is None
    expr = lines[inverse.args[-1] if den else lines[circuit.program.outputs[index]].factors[0]]
    name = "denExpr" if den else f"numExpr{index}"
    result = [f"private def {name} : PolyExpr :="]
    prev = None
    for j, (factor, term) in enumerate(expr.terms):
        tail = []
        while term not in names:
            op = lines[term]
            if not op.is_product or op.coefficient != 1:
                raise ValueError("expected a monomial in the expanded square-group inverse")
            term, arg = op.factors
            tail.append(names[arg])
        indices = [names[term], *reversed(tail)]
        if len(indices) != (6 if den else 5) or factor.denominator != 1:
            raise ValueError("expected an integral homogeneous expression")
        body = "word " + " ".join(map(str, indices[:5]))
        if den:
            body = f".mul ({body}) (.var {indices[5]})"
        if abs(factor) != 1:
            sign = ".neg " if factor < 0 and not j else ""
            body = f".mul ({sign}(.num {abs(factor)})) ({body})"
        elif factor < 0 and not j:
            body = f".neg ({body})"
        if j:
            op = ".add" if factor > 0 else ".sub"
            body = f"{op} {prev} ({body})"
        prev = f"s{j}"
        result.append(f"  let {prev} : PolyExpr := {body}")
    return [*result, "  " + prev, ""]


def central_lines():
    c = []
    for j in range(3):
        terms = [f"x {i} * x {(i+j)%4}" for i in range(4)]
        neg = [f"x {i+4} * x {4+(i+j)%4}" for i in range(4)]
        c.append(" + ".join(terms) + " -\n      " + " - ".join(neg))
    return [
        "private def central (F : Type*) [Field F] (x : Fin 8 → F) : Fin 3 → F :=",
        "  ![" + ",\n    ".join(c) + "]", "",
        "private def centralNorm (F : Type*) [Field F] (c : Fin 3 → F) : F :=",
        "  (c 0 + 2 * c 1 + c 2) * (c 0 - 2 * c 1 + c 2) * (c 0 - c 2)", "",
        "private def adj (F : Type*) [Field F] (c : Fin 3 → F) : Fin 3 → F :=",
        "  ![c 0 * (c 0 + c 2) - 2 * c 1 ^ 2, -(c 0 - c 2) * c 1,",
        "    2 * c 1 ^ 2 - c 2 * (c 0 + c 2)]", "",
    ]


def den_lemma(circuit):
    return [
        *central_lines(),
        *certificate_prelude(),
        *code(circuit, None),
        "private noncomputable def rawDen (F : Type*) [Field F] (x : Fin 8 → F) : F :=",
        "  denExpr.denote (env x)", "",
        "private theorem norm_expansion (F : Type*) [Field F] (x : Fin 8 → F) :",
        "    rawDen F x = centralNorm F (central F x) :=",
        "  expand x denExpr normExpr (by decide +kernel)", "",
    ]


def factor(ring, x, polys, wrap):
    if len(polys) != 5:
        raise ValueError("expected four evaluations at signs and a quadratic in four differences")
    return [
        f"    change rawDen {ring} {x} = _",
        "    rw [norm_expansion]",
        f"    let c := central {ring} {x}",
        wrap(f"    have h₁ : c 0 + 2 * c 1 + c 2 = ({polys[0]}) * ({polys[1]}) := by", 8),
        "      simp [c, central]", "      ring",
        wrap(f"    have h₂ : c 0 - 2 * c 1 + c 2 = ({polys[2]}) * ({polys[3]}) := by", 8),
        "      simp [c, central]", "      ring",
        wrap(f"    have h₃ : c 0 - c 2 = {polys[4]} := by", 8),
        "      simp [c, central]", "      ring",
        "    rw [centralNorm, h₁, h₂, h₃]",
        "    ac_rfl",
    ]


def lemmas(circuit):
    rows = []
    for i in range(8):
        terms = [f"x {(k-i)%4 if i < 4 else 4+(i-k)%4} * t {min(k,4-k)}" for k in range(4)]
        rows.append(("(" if i < 4 else "-(") + " + ".join(terms) + ")")
    result = [
        "private def makePair (F : Type*) [Field F] (x : Fin 8 → F) (t : Fin 3 → F) : Fin 8 → F :=",
        "  ![" + ",\n    ".join(rows) + "]", "",
        "private def centralMul (F : Type*) [Field F] (c t : Fin 3 → F) : Fin 8 → F :=",
        "  let u := c 0 * t 0 + 2 * c 1 * t 1 + c 2 * t 2",
        "  let v := c 0 * t 1 + c 1 * t 0 + c 1 * t 2 + c 2 * t 1",
        "  let w := c 0 * t 2 + 2 * c 1 * t 1 + c 2 * t 0",
        "  ![u, v, w, v, 0, 0, 0, 0]", "",
        "private theorem pair_product (F : Type*) [Field F] (x : Fin 8 → F) (t : Fin 3 → F) (o : Fin 8) :",
        "    (∑ i, ∑ j, (if W i j = o then (1 : F) else 0) * x i * makePair F x t j) =",
        "    centralMul F (central F x) t o := by",
        "  fin_cases o",
        "  all_goals simp +decide [W, Fin.sum_univ_succ, makePair, centralMul, central]",
        "  all_goals ring", "",
        "private theorem adj_product (F : Type*) [Field F] (c : Fin 3 → F) :",
        "    centralMul F c (adj F c) = ![centralNorm F c, 0, 0, 0, 0, 0, 0, 0] := by",
        "  funext i",
        "  fin_cases i <;> simp [centralMul, adj, centralNorm] <;> ring", "",
        "private def numerators (F : Type*) [Field F] (x : Fin 8 → F) : Fin 8 → F :=",
        "  makePair F x (adj F (central F x))", "",
    ]
    for i in range(8):
        terms = [f"(.mul (.var {(k-i)%4 if i < 4 else 4+(i-k)%4}) (adjExpr {min(k,4-k)}))" for k in range(4)]
        rhs = f".add (.add (.add {terms[0]} {terms[1]})\n      {terms[2]}) {terms[3]}"
        if i >= 4:
            rhs = f".neg ({rhs})"
        result += [
            *code(circuit, i),
            f"private def adjRow{i} : PolyExpr :=",
            f"  {rhs}", "",
            f"private theorem expansion{i} (F : Type*) [Field F] (x : Fin 8 → F) :",
            f"    numExpr{i}.denote (env x) = numerators F x {i} :=",
            f"  expand x numExpr{i} adjRow{i} (by decide +kernel)", "",
        ]
    result += [
        "private theorem output_eq (F : Type*) [Field F] (x : Fin 8 → F) (j : Fin 8) :",
        "    program F x j = numerators F x j * (1 / divisors F x 0) := by",
        "  fin_cases j",
        *(f"  · exact congrArg (fun z => z * (1 / divisors F x 0)) (expansion{i} F x)" for i in range(8)), "",
        "private theorem product_eq (F : Type*) [Field F] (x : Fin 8 → F) (o : Fin 8) :",
        "    (∑ i, ∑ j, (if W i j = o then (1 : F) else 0) * x i * numerators F x j) =",
        "      ![divisors F x 0, 0, 0, 0, 0, 0, 0, 0] o := by",
        "  unfold numerators",
        "  rw [pair_product, adj_product, ← norm_expansion]",
        "  rfl", "",
    ]
    return result
