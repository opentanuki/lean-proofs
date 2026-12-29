"""Finite power series over a commutative ring with the stated units."""

from fractions import Fraction
from math import factorial


WEIGHTS = {
    "powerSeriesExponential": [Fraction(1, factorial(i)) for i in range(5)],
    "powerSeriesLogarithm": [Fraction(0), *(Fraction((-1)**(i + 1), i) for i in range(1, 5))],
    "powerSeriesSquareRoot": [Fraction(1), Fraction(1, 2), Fraction(-1, 8), Fraction(1, 16), Fraction(-5, 128)],
    "powerSeriesPower": [Fraction((-1)**i) for i in range(5)],
}


def supported(inst):
    return (inst.name in WEIGHTS and inst.values["n"] == "5" and inst.circuit.sizes == [4, 4]
            and (inst.name != "powerSeriesPower" or inst.circuit.values.get("alpha") == -1))


def coordinates(kind, primes, poly_add, poly_mul, poly_scale):
    """Independently compute coefficients of g, g², g³, and g⁴ by truncated convolution."""
    zero = (0,) * len(primes)
    power = [{((), zero): 1}, {}, {}, {}, {}]
    terms = [None, *[{((i,), zero): 1} for i in range(4)]]
    result = [{} for _ in range(4)]
    for exponent, c in enumerate(WEIGHTS[kind][1:], 1):
        power = [poly_add(*[(1, poly_mul(power[i - j], terms[j])) for j in range(1, i + 1)]) for i in range(5)]
        # Preserve the Catalan numerator in the coefficient used by the Lean definition.
        # Cancellation of 2 is a consequence of the unit relation, not a ring identity.
        numerator = 2 if kind == "powerSeriesSquareRoot" and exponent == 3 else 1
        result = [poly_add((1, a), (numerator, poly_scale(b, c / numerator, primes)))
                  for a, b in zip(result, power[1:])]
    return result


def unit_lemma(ring):
    return [
        f"private theorem seriesUnits ({ring} : Type*) [CommRing {ring}] [Invertible (2 : {ring})]",
        f"    [Invertible (3 : {ring})] (j : ℕ) (hj : 0 < j) (hj' : j < 5) : IsUnit (j : {ring}) := by",
        "  interval_cases j",
        "  · simp",
        f"  · simpa using isUnit_of_invertible (2 : {ring})",
        f"  · simpa using isUnit_of_invertible (3 : {ring})",
        f"  · have h := (isUnit_of_invertible (2 : {ring})).mul (isUnit_of_invertible (2 : {ring}))",
        f"    simpa only [Nat.cast_ofNat, show (2 : {ring}) * 2 = 4 by ring] using h",
        "",
    ]


def coefficient_facts(name, ring, coefficient_text, wrap):
    inv2, inv3 = f"⅟(2 : {ring})", f"⅟(3 : {ring})"
    lines, names = [], []
    if name == "powerSeriesSquareRoot":
        for i, c in enumerate([1, 1, 2, 5]):
            lines.append(f"  have hCatalan{i} : catalan {i} = {c} := by decide +kernel")
            names.append(f"hCatalan{i}")
        return lines, names
    lines += [
        f"  have hInverse (a b : {ring}) (h : a * b = 1) : Ring.inverse a = b := by",
        "    calc",
        "      _ = Ring.inverse a * (a * b) := by rw [h, mul_one]",
        "      _ = b := by rw [← mul_assoc, Ring.inverse_mul_cancel a (IsUnit.of_mul_eq_one b h), one_mul]",
    ]
    factors = {1: (0, 0), 2: (1, 0), 3: (0, 1), 4: (2, 0), 6: (1, 1), 24: (3, 1)}
    denominators = [1, 2, 3, 4] if name == "powerSeriesLogarithm" else [1, 2, 6, 24]
    for d in denominators:
        a, b = factors[d]
        value = coefficient_text(Fraction(1, d), [2, 3], ring) or "1"
        proof = f"(2 * {inv2}) ^ {a} * (3 * {inv3}) ^ {b}"
        lines += [
            f"  have hInv{d} : Ring.inverse ({d} : {ring}) = {value} := by",
            "    apply hInverse",
            f"    calc _ = {proof} := by ring",
            "         _ = 1 := by rw [mul_invOf_self, mul_invOf_self]; simp",
        ]
        names.append(f"hInv{d}")
    if name != "powerSeriesLogarithm":
        for k in range(5):
            lines += [f"  have hFact{k} : ((Nat.factorial {k} : ℕ) : {ring}) = {factorial(k)} := by",
                      "    norm_num [Nat.factorial]"]
            names += [f"hFact{k}"]
    if name == "powerSeriesPower":
        lines = lines[-10:]
        for i in range(5):
            d = factorial(i)
            lines += [
                wrap(f"  have hPow{i} : (∏ j ∈ Finset.range {i}, ((-1 : {ring}) - j)) * "
                     f"Ring.inverse (Nat.factorial {i} : {ring}) = ({(-1)**i} : {ring}) := by", 6),
                f"    rw [hFact{i}]",
                f"    have hu : IsUnit ({d} : {ring}) := by",
            ]
            if d == 1:
                lines += ["      exact isUnit_one"]
            else:
                a, b = factors[d]
                lines += [f"      rw [show ({d} : {ring}) = (2 : {ring}) ^ {a} * 3 ^ {b} by ring]",
                          f"      exact ((isUnit_of_invertible (2 : {ring})).pow _).mul",
                          f"        ((isUnit_of_invertible (3 : {ring})).pow _)"]
            lines += [
                f"    have hp : (∏ j ∈ Finset.range {i}, ((-1 : {ring}) - j)) = ({(-1)**i} : {ring}) * {d} := by",
                "      norm_num [Finset.prod_range_succ]",
                "      all_goals ring",
                "    rw [hp, mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]",
            ]
        names = [f"hPow{i}" for i in range(5)]
    return lines, names

def proof(inst, ring, quotient_power_facts, remainder, coefficient_text, wrap, wrap_list):
    name = inst.name
    if name not in ("powerSeriesComposition", "modularComposition") and not supported(inst):
        return None
    n = int(inst.values["n"])
    if n < 2 or n > 6:
        return None
    num_vars = sum(inst.circuit.sizes[:-1])
    poly = f"MvPolynomial (Fin {num_vars}) {ring}"
    if name == "modularComposition":
        if n != 4 or inst.circuit.values.get("f") not in ("x^4+x+1", {"literal": "x^4+x+1"}):
            return None
        g = [1, 1, 0, 0, 1]
        basis = f"UnivariatePolynomialQuotients.basis 4 {ring} {inst.values['f']} (by quotient_side) (by quotient_side)"
    else:
        g = [0] * n + [1]
        basis = f"TruncatedPolynomialAlgebras.basis {n} {ring}"
    lines, names = quotient_power_facts(g, basis, range(2 * n - 1))
    entries = []
    for o in range(n):
        terms = []
        for i in range(n):
            for j in range(n):
                c = remainder(i + j, g)[1][o]
                if c:
                    terms.append(("- " if c < 0 else "+ ") + (f"{abs(c)} * " if abs(c) > 1 else "")
                                 + f"u {i} * v {j}")
        entries.append(" ".join(terms).removeprefix("+ ") or "0")
    unit = "![1, " + ", ".join(["0"] * (n - 1)) + "]"
    lines += [
        wrap(f"  have hTensor (a b q : Fin {n}) : OpenTanuki.structureTensor ({basis}) a b q =", 6),
        wrap(f"      basisPowCoord ({basis}) ((a : ℕ) + b) q := by", 8),
        "    exact structureTensor_monicQuotientBasis _ _ _ _ _ _ _",
        f"  have hUnit (o : Fin {n}) :",
        wrap(f"      coordOne ({basis}) ({poly}) o = {unit} o := by", 8),
        wrap(f"    have he : ({basis}).repr 1 o = basisPowCoord ({basis}) 0 o :=", 6),
        "      monicQuotientBasis_repr_one _ _ _ _ _",
        "    rw [coordOne, he, hX0]",
        "    fin_cases o <;> simp",
        f"  have hMul (u v : Fin {n} → {poly}) (o : Fin {n}) :",
        wrap(f"      coordMul ({basis}) ({poly}) u v o =", 8),
        wrap("      ![" + ", ".join(entries) + "] o := by", 8),
        "    fin_cases o",
        wrap_list("    all_goals simp [", ["coordMul", "hTensor", *names, "Fin.sum_univ_succ"], "]", 6),
        "    all_goals ring",
    ]
    args = [name, "Fin.sum_univ_succ", "coordPow", "hMul", "hUnit", "-Fin.natAdd_eq_addNat"]
    if name in WEIGHTS:
        coefficient_lines, extra = coefficient_facts(name, ring, coefficient_text, wrap)
        lines += coefficient_lines
        lines += [
            f"  simp only [{name}, TruncatedPolynomialAlgebras.seriesCoords, Finset.sum_range_succ,",
            "    Finset.sum_range_zero, " + ", ".join(extra) + "]",
        ]
        args.extend(["TruncatedPolynomialAlgebras.idealElement", *extra])
    return [
        *lines, "  fin_cases k",
        wrap_list("  all_goals simp +decide [", ["program", *args], "]", 4),
    ]
