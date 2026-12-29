"""The proof rule of code/circuit_to_lean.py for circuits over a fixed finite field.

A circuit over a finite field declares the field GF(p)[x]/(g) on its field line, and its constants are elements of
that field, polynomials in the class of x. The Lean module takes the field as Mathlib's `AdjoinRoot g` over `ZMod p`,
with the instance `Fact (Irreducible g)` proved from the absence of roots, which covers moduli of degree 2 and 3. It
names the class of x `gen`, and each constant of the program is a polynomial in `gen`. The correctness theorem
compares the outputs with the catalogue's Lean definition of the map at the instance's parameters. Its proof unfolds
the definition, rewrites a generator polynomial of a code as an explicit polynomial where the map has one, and closes
each output with `linear_combination`. The coefficients of the closing are computed here: the difference of the two
sides, a polynomial in `gen` and the inputs with integer coefficients, is divided by g(gen), and the remainder is
divided by p, using the relations `g(gen) = 0` and `(p : F) = 0`.

The script code/circuit_to_lean.py calls module_text for every circuit whose program has a field line. Run directly,
this module writes the Lean module of one circuit file:

    python3 code/circuit_field_constants.py <circuit.txt> --map M001394 --parameter n=7 --parameter k=3 \\
        --parameter b=1 --parameter alpha=x --key C000999
"""

import argparse
import importlib.util
import re
import sys
from pathlib import Path

import yaml

try:
    import sympy
except ImportError:
    # applies() needs no sympy, so that the general rules run without it
    sympy = None

ROOT = Path(__file__).resolve().parents[1]
SUPPORT = "Circuits.Support.FieldConstants"
WIDTH = 100
SUMS = {1: "Fin.sum_univ_one", 2: "Fin.sum_univ_two", 3: "Fin.sum_univ_three", 4: "Fin.sum_univ_four",
        5: "Fin.sum_univ_five", 6: "Fin.sum_univ_six", 7: "Fin.sum_univ_seven", 8: "Fin.sum_univ_eight"}
PRODUCTS = {1: "Fin.prod_univ_one", 2: "Fin.prod_univ_two", 3: "Fin.prod_univ_three", 4: "Fin.prod_univ_four"}
MATRIX = ["Matrix.mulVecLin_apply", "Matrix.mulVec", "dotProduct", "Matrix.of_apply"]
INDICES = ["Fin.isValue", "Fin.val_zero", "Fin.val_one", "Fin.val_two", "Fin.coe_ofNat_eq_mod", "Nat.reduceMod",
           "Nat.cast_ofNat", "Nat.cast_zero", "Nat.cast_one", "Nat.reduceSub", "Nat.reduceAdd", "Nat.reduceMul",
           "Nat.reducePow", "Nat.reduceLeDiff", "Nat.reduceEqDiff", "↓reduceIte", "Fin.zero_eta", "Fin.mk_one",
           "Fin.reduceFinMk", "Bool.false_eq_true", "Matrix.cons_val_zero", "Matrix.cons_val_one",
           "Matrix.head_cons", "zero_add", "add_zero", "sub_zero"]
COEFFICIENTS = ["Polynomial.coeff_add", "Polynomial.coeff_C_mul_X_pow"]


class FieldError(Exception):
    """A circuit, or the map it computes, that this rule cannot prove."""


def _sibling(name):
    """A script of this directory, loaded once from its path."""
    if name not in sys.modules:
        spec = importlib.util.spec_from_file_location(name, Path(__file__).with_name(f"{name}.py"))
        sys.modules[name] = module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
    return sys.modules[name]


# arithmetic in GF(p)[x]/(g), with elements as tuples of coefficients from degree 0 up ---------------------------

class Field:
    """The field GF(p)[x]/(g) of a field line, with its arithmetic and Lean texts."""

    def __init__(self, field):
        self.p, self.modulus = field.characteristic, tuple(field.modulus)
        self.degree = len(self.modulus) - 1
        self.text = field.text

    def reduce(self, coefficients):
        a = [c % self.p for c in coefficients]
        while len(a) > self.degree:
            c = a.pop()
            if c:
                shift = len(a) - self.degree
                for i, v in enumerate(self.modulus[:-1]):
                    a[shift + i] = (a[shift + i] - c * v) % self.p
        return tuple(a + [0] * (self.degree - len(a)))

    def mul(self, a, b):
        out = [0] * (len(a) + len(b))
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                out[i + j] += x * y
        return self.reduce(out)

    def add(self, a, b):
        return self.reduce([x + y for x, y in zip(a, b)])

    def neg(self, a):
        return self.reduce([-x for x in a])

    def one(self):
        return self.reduce([1])

    def zero(self):
        return self.reduce([0])

    def power(self, a, e):
        out = self.one()
        for _ in range(e):
            out = self.mul(out, a)
        return out

    def element(self, text):
        """An element written as a polynomial in x, such as `x^2 + 1`, `x`, or `0`."""
        poly = sympy.Poly(sympy.sympify(text.replace("^", "**")), sympy.Symbol("x"))
        if poly.is_zero:
            return self.zero()
        coefficients = [0] * (poly.degree() + 1)
        for (e,), c in poly.terms():
            coefficients[e] = int(c)
        return self.reduce(coefficients)

    def inverse(self, a):
        for code in range(1, self.p ** self.degree):
            b = self.reduce([(code // self.p ** i) % self.p for i in range(self.degree)])
            if self.mul(a, b) == self.one():
                return b
        raise FieldError(f"the element {a} has no inverse")

    def lean_type(self):
        return f"AdjoinRoot ({self.lean_modulus()} : Polynomial (ZMod {self.p}))"

    def lean_modulus(self):
        terms = []
        for e in range(self.degree, -1, -1):
            c = self.modulus[e]
            if not c:
                continue
            power = "X" if e == 1 else ("1" if e == 0 else f"X ^ {e}")
            terms.append(power if c == 1 else (f"{c}" if e == 0 else f"{c} * {power}"))
        return " + ".join(terms)

    def sympy_element(self, a, g):
        return sum((c * g ** k for k, c in enumerate(a)), sympy.Integer(0))


def lean_poly(expr, texts):
    """A polynomial in the atoms as a Lean sum, such as `gen ^ 2 * x 1 + x 0`."""
    expr = sympy.expand(expr)
    if expr == 0:
        return "0"
    symbols = sorted(expr.free_symbols, key=lambda s: s.name)
    if not symbols:
        return str(expr)
    poly = sympy.Poly(expr, *symbols)
    out = []
    for monomial, c in poly.terms():
        c = sympy.Integer(c)
        factors = [texts[s] + (f" ^ {e}" if e > 1 else "") for s, e in zip(symbols, monomial) if e]
        if abs(c) != 1 or not factors:
            factors.insert(0, str(abs(c)))
        term = " * ".join(factors)
        out.append((" - " if c < 0 else " + ") + term if out else ("-" if c < 0 else "") + term)
    return "".join(out)


# the maps of the rule ------------------------------------------------------------------------------------------

def _int(values, name):
    if name not in values:
        raise FieldError(f"the circuit fixes no value of the parameter {name}")
    return int(values[name])


class Map:
    """A map of the catalogue that the rule reads, at the circuit's parameters: its sizes, the matrix of its entries
    as elements of the field, its Lean application, and the steps that unfold its definition."""

    def __init__(self, decl, values, field):
        self.decl, self.values, self.field = decl, values, field
        self.haves, self.extra_closing = [], []
        reader = READERS.get(decl)
        if reader is None:
            raise FieldError(f"the rule for finite fields has no reading of {decl}")
        reader(self)

    def element(self, name):
        value = self.values.get(name, "")
        if isinstance(value, dict) and value.keys() == {"literal"}:
            value = value["literal"]
        return self.field.element(str(value))


def _order_fact(self, alpha, n):
    """The fact `orderOf α = n` for an element α of prime order n, from α^n = 1 and α ≠ 1."""
    F = self.field
    if alpha != F.reduce([0, 1]):
        raise FieldError("the rule proves the order of α only for α = x")
    if F.power(alpha, n) != F.one() or alpha == F.one() or any(n % d == 0 for d in range(2, n)):
        raise FieldError(f"the rule proves the order of α only when it is a prime, and α does not have order {n}")
    return alpha


def read_syndromes(self):
    F = self.field
    n, k, b = _int(self.values, "n"), _int(self.values, "k"), _int(self.values, "b")
    alpha = self.element("alpha")
    _order_fact(self, alpha, n)
    self.inputs, self.outputs = n, n - k
    self.rows = [[F.power(alpha, (b + j) * i) for i in range(n)] for j in range(n - k)]
    self.application = f"reedSolomonSyndromes {n} {k} {b} F {element_text(alpha)} horder"
    self.order = (alpha, n)
    self.lean_entry = lambda j, i, gen, inverse: self.field.sympy_element(alpha, gen) ** ((b + j) * i)
    self.unfold = [[self.decl, *MATRIX, SUMS[n], *INDICES]]


def _generator(self):
    """The generator polynomial ∏_{b ≤ i < b + n - k} (y - α^i), coefficients from degree 0 up."""
    F = self.field
    n, k, b = _int(self.values, "n"), _int(self.values, "k"), _int(self.values, "b")
    alpha = self.element("alpha")
    _order_fact(self, alpha, n)
    g = [F.one()]
    for i in range(b, b + n - k):
        root = F.neg(F.power(alpha, i))
        out = [F.zero()] * (len(g) + 1)
        for d, c in enumerate(g):
            out[d + 1] = F.add(out[d + 1], c)
            out[d] = F.add(out[d], F.mul(c, root))
        g = out
    return n, k, b, alpha, g


def read_generator_encoding(self):
    F = self.field
    n, k, b, alpha, g = _generator(self)
    self.inputs, self.outputs = k, n
    self.rows = [[g[j - i] if 0 <= j - i < len(g) else F.zero() for i in range(k)] for j in range(n)]
    self.application = f"reedSolomonGeneratorEncoding {n} {k} {b} F {element_text(alpha)} horder"
    self.order = (alpha, n)
    self.generator = (n, k, b, alpha, g)
    self.lean_entry = lambda j, i, gen, inverse: (self.field.sympy_element(g[j - i], gen) if 0 <= j - i < len(g)
                                                  else sympy.Integer(0))
    self.unfold = [["Catalogue.reedSolomonGeneratorEncoding", "Catalogue.polyMulEncoding", "hgen", *MATRIX,
                    SUMS[k], *COEFFICIENTS, *INDICES]]


def _divide(F, f, g):
    """The quotient and remainder of f by the monic g over the field, as lists of elements from degree 0 up."""
    f, quotient = list(f), [F.zero()] * max(1, len(f) - len(g) + 1)
    while len(f) >= len(g):
        c, shift = f[-1], len(f) - len(g)
        quotient[shift] = c
        for d, a in enumerate(g):
            f[shift + d] = F.add(f[shift + d], F.neg(F.mul(c, a)))
        f.pop()
    return quotient, f + [F.zero()] * (len(g) - 1 - len(f))


def read_systematic(self):
    F = self.field
    n, k, b, alpha, g = _generator(self)
    shift = n - k
    divided = [_divide(F, [F.zero()] * (shift + i) + [F.one()], g) for i in range(k)]
    self.inputs, self.outputs = k, n
    self.rows = [[F.neg(divided[i][1][j]) if j < shift else (F.one() if j == shift + i else F.zero())
                  for i in range(k)] for j in range(n)]
    self.application = (f"reedSolomonSystematicEncoding {n} {k} {b} "
                        f"({F.lean_type()}) {element_text(alpha)} horder")
    self.order = (alpha, n)
    self.generator = (n, k, b, alpha, g)
    self.systematic = (shift, divided)

    def lean_entry(j, i, gen, inverse):
        if j < shift:
            return -F.sympy_element(divided[i][1][j], gen)
        return sympy.Integer(1 if j == shift + i else 0)
    self.lean_entry = lean_entry
    self.unfold = [["Catalogue.reedSolomonSystematicEncoding", "LinearMap.pi_apply", "LinearMap.coe_comp",
                    "Function.comp_apply", "Polynomial.lcoeff_apply", "LinearMap.sub_apply", "LinearMap.mulLeft_apply",
                    "Polynomial.modByMonicHom_apply", "LinearMap.coe_mk", "AddHom.coe_mk", "Nat.reduceSub", "hshift",
                    "hgen", "hmod", "Polynomial.coeff_sub", *COEFFICIENTS, *INDICES]]


def _points(self):
    F = self.field
    k = _int(self.values, "k")
    basis = [F.element(t) for t in str(self.values.get("basis", "")).split(".")]
    beta = self.element("beta")
    if len(basis) != k:
        raise FieldError(f"the basis {self.values.get('basis')} does not have {k} elements")

    def span(l, gen):
        """The point ω_l of the span as the Lean definition writes it, an integer polynomial in gen."""
        return sum((F.sympy_element(basis[t], gen) for t in range(k) if l >> t & 1), sympy.Integer(0))
    self.span = span
    self.beta_poly = lambda gen: F.sympy_element(beta, gen)
    points = []
    for l in range(2 ** k):
        point = beta
        for t in range(k):
            if l >> t & 1:
                point = F.add(point, basis[t])
        points.append(point)
    return k, basis, beta, points


def read_additive(self):
    F = self.field
    k, basis, beta, points = _points(self)
    size = 2 ** k
    self.inputs = self.outputs = size
    self.rows = [[F.power(points[l], i) for i in range(size)] for l in range(size)]
    vector = "![" + ", ".join(element_text(v) for v in basis) + "]"
    self.application = f"additiveFourierTransform {k} F {vector} {element_text(beta)}"
    self.lean_entry = lambda l, i, gen, inverse: (self.beta_poly(gen) + self.span(l, gen)) ** i
    self.order = None
    self.bits = (size, k)
    self.unfold = [[self.decl, "Catalogue.subspacePoint", *MATRIX, SUMS[size], SUMS.get(k, "Fin.sum_univ_two"),
                    *self.bit_names(), *INDICES]]


def read_lin_chung_han(self):
    F = self.field
    k, basis, beta, points = _points(self)
    size = 2 ** k

    # the points ω_l of the span, without the shift
    span = [F.add(p, F.neg(beta)) for p in points]

    def vanish(j, x):
        out = F.one()
        for l in range(2 ** j):
            out = F.mul(out, F.add(x, F.neg(span[l])))
        return out

    rows = []
    for l in range(size):
        row = []
        for i in range(size):
            value = F.one()
            for j in range(k):
                if i >> j & 1:
                    value = F.mul(value, F.mul(vanish(j, points[l]), F.inverse(vanish(j, basis[j]))))
            row.append(value)
        rows.append(row)
    self.inputs = self.outputs = size
    self.rows = rows
    vector = "![" + ", ".join(element_text(v) for v in basis) + "]"
    self.application = f"additiveFourierTransformInTheLinChungHanBasis {k} F {vector} {element_text(beta)}"
    self.order = None
    self.bits = (size, k)
    self.denominators = [vanish(j, basis[j]) for j in range(k)]

    def lean_entry(l, i, gen, inverse):
        """X_i(β + ω_l) as the definition writes it: each W_j(x) / W_j(v_j) a product of linear factors over a
        product of linear factors, whose inverses are the symbols that inverse gives."""
        out = sympy.Integer(1)
        point = self.beta_poly(gen) + self.span(l, gen)
        for j in range(k):
            if i >> j & 1:
                numerator, denominator = sympy.Integer(1), sympy.Integer(1)
                for m in range(2 ** j):
                    numerator *= point - self.span(m, gen)
                    denominator *= F.sympy_element(basis[j], gen) - self.span(m, gen)
                out *= numerator * inverse(denominator)
        return out
    self.lean_entry = lean_entry
    self.unfold = [[self.decl, "Catalogue.linChungHanPoly", "Catalogue.subspaceVanishing", "Catalogue.subspacePoint",
                    *MATRIX, SUMS[size], PRODUCTS.get(k, "Fin.prod_univ_two"), SUMS.get(k, "Fin.sum_univ_two"),
                    "Finset.prod_range_succ", "Finset.prod_range_zero", *self.bit_names(), *INDICES]]


def _bit_names(self):
    size, k = self.bits
    top = max(size, 2 ** k)
    return [f"bit{l}_{t}" for l in range(top) for t in range(k)]


Map.bit_names = _bit_names

READERS = {
    "Catalogue.reedSolomonSyndromes": read_syndromes,
    "Catalogue.reedSolomonSystematicEncoding": read_systematic,
    "Catalogue.reedSolomonGeneratorEncoding": read_generator_encoding,
    "Catalogue.additiveFourierTransform": read_additive,
    "Catalogue.additiveFourierTransformInTheLinChungHanBasis": read_lin_chung_han,
}


def element_text(a):
    """An element of the field as a Lean polynomial in `gen`, such as `gen ^ 2 + 1`."""
    terms = []
    for e in range(len(a) - 1, -1, -1):
        c = a[e]
        if not c:
            continue
        power = "gen" if e == 1 else ("1" if e == 0 else f"gen ^ {e}")
        terms.append(power if c == 1 else (f"{c}" if e == 0 else f"{c} * {power}"))
    return "(" + " + ".join(terms) + ")" if len(terms) > 1 else (terms[0] if terms else "0")


# the module ------------------------------------------------------------------------------------------------------

def applies(db, record, directory):
    """Whether this rule proves the circuit of a record: its file declares a finite field."""
    if record.get("format", "circuit-text") != "circuit-text":
        return False
    try:
        program = db.checker.parse((Path(directory) / record["file"]).read_text(encoding="utf-8"))
    except (OSError, db.checker.CircuitError):
        return False
    return isinstance(program.field, db.checker.FiniteField)


class Proof:
    """The data of one module: the program, the field, the map at its parameters, and the closings."""

    def __init__(self, checker, program, mapping, values, key, file_path, name, error=FieldError):
        self.checker, self.program, self.mapping, self.values = checker, program, mapping, values
        self.key, self.file_path, self.name, self.error = key, file_path, name, error
        if program.field is None:
            raise error(f"{key}: the circuit declares no finite field")
        formal = mapping["formalization"]
        self.decl, self.module = formal["declarations"][0]["name"], formal["module"]
        self.field = Field(program.field)
        if self.field.degree > 3:
            raise error(f"{key}: the rule proves the irreducibility of moduli of degree 2 and 3 alone")
        try:
            self.map = Map(self.decl, values, self.field)
        except FieldError as failure:
            raise error(f"{key}: {failure}") from None
        if len(program.inputs) != 1 or len(program.input_names()) != self.map.inputs or \
                len(program.outputs) != self.map.outputs:
            raise error(f"{key}: the program has the shape {[len(g) for g in program.inputs]} → {len(program.outputs)}, "
                        f"and {mapping['id']} maps {self.map.inputs} coordinates to {self.map.outputs}")
        self.gen = sympy.Symbol("gen")
        self.texts = {self.gen: "gen"}
        self.xs = [sympy.Symbol(f"x_{j:03d}") for j in range(self.map.inputs)]
        for j, s in enumerate(self.xs):
            self.texts[s] = f"x {j}"
        self.inverses, self.used = {}, set()

    def evaluate(self):
        F, values = self.field, {}
        for j, name in enumerate(self.program.input_names()):
            values[name] = self.xs[j]
        for name, c in self.program.constants.items():
            if name in self.program.elements:
                values[name] = F.sympy_element(F.reduce(list(c.coefficients)), self.gen)
            else:
                values[name] = sympy.Rational(c.numerator, c.denominator)
        for line in self.program.lines:
            if line.is_product:
                x, y = line.factors
                c = line.coefficient
                values[line.name] = sympy.Rational(c.numerator, c.denominator) * values[x] * values[y]
            elif line.is_fma:
                x, y, w = line.args
                values[line.name] = values[x] * values[y] + values[w]
            elif line.divides:
                raise self.error(f"{self.key}: the rule for finite fields has no divisions")
            else:
                values[line.name] = sum((sympy.Rational(c.numerator, c.denominator) * values[n]
                                         for c, n in line.terms), sympy.Integer(0))
        return [sympy.expand(values[n]) for n in self.program.outputs]

    def reduce(self, difference):
        """The coefficients of g(gen) and of p in a polynomial in gen that vanishes in the field, or None."""
        F, gen = self.field, self.gen
        modulus = sum((c * gen ** e for e, c in enumerate(F.modulus)), sympy.Integer(0))
        quotient, rest = sympy.div(sympy.Poly(sympy.expand(difference), gen), sympy.Poly(modulus, gen))
        over = sympy.expand(rest.as_expr() / F.p)
        if any(not c.is_integer for c in over.as_coefficients_dict().values()):
            return None
        return sympy.expand(quotient.as_expr()), over

    def closing(self, difference):
        """The coefficient of each fact in a difference that vanishes in the field: the facts `f * f⁻¹ = 1` of the
        inverses, `hg`, and `hp`, or None. An inverse I of f is replaced by the inverse e of f in the field, since
        I - e = e (f I - 1) - I (f e - 1), where f e - 1 vanishes in the field."""
        cofactors, difference = {}, sympy.expand(difference)

        def add(name, value):
            cofactors[name] = sympy.expand(cofactors.get(name, 0) + value)
        for symbol, (factor, inverse, name) in self.inverses.items():
            if symbol not in difference.free_symbols:
                continue
            substituted = sympy.expand(difference.subs(symbol, inverse))
            quotient, rest = sympy.div(sympy.Poly(difference - substituted, symbol),
                                       sympy.Poly(symbol - inverse, symbol))
            q = quotient.as_expr()
            found = self.reduce(factor * inverse - 1)
            add(name, q * inverse)
            add("hg", -q * symbol * found[0])
            add("hp", -q * symbol * found[1])
            difference = substituted
        found = self.reduce(difference)
        if found is None:
            return None
        add("hg", found[0])
        add("hp", found[1])
        return {name: c for name, c in cofactors.items() if c != 0}

    def inverse_symbol(self, factor):
        """The symbol of the inverse of an integer polynomial in gen, registered with its fact."""
        factor = sympy.expand(factor)
        if not factor.free_symbols:
            return sympy.Rational(1, factor)
        for symbol, (f, _, _) in self.inverses.items():
            if sympy.expand(f - factor) == 0:
                return symbol
        F = self.field
        poly = sympy.Poly(factor, self.gen)
        coefficients = [0] * (poly.degree() + 1)
        for (e,), c in poly.terms():
            coefficients[e] = int(c)
        inverse = F.sympy_element(F.inverse(F.reduce(coefficients)), self.gen)
        symbol = sympy.Symbol(f"inv_{len(self.inverses)}")
        name = f"hinv{len(self.inverses)}"
        self.inverses[symbol] = (factor, inverse, name)
        self.texts[symbol] = f"({lean_poly(factor, self.texts)})⁻¹"
        return symbol

    def rows(self):
        n_in = self.map.inputs
        return [sympy.expand(sum((self.map.lean_entry(r, i, self.gen, self.inverse_symbol) * self.xs[i]
                                  for i in range(n_in)), sympy.Integer(0))) for r in range(self.map.outputs)]

    def terms(self, cofactors):
        return [f"({lean_poly(c, self.texts)}{'' if c.free_symbols else ' : F'}) * {name}"
                for name, c in sorted(cofactors.items())]

    def closings(self):
        out = []
        for k, (lhs, rhs) in enumerate(zip(self.evaluate(), self.rows())):
            found = self.closing(lhs - rhs)
            if found is None:
                raise self.error(f"{self.key}: output {k} ({self.program.outputs[k]}) differs from coordinate {k} of "
                                 f"{self.mapping['id']}")
            self.used |= set(found)
            terms = self.terms(found)
            if terms:
                out.append(wrap(f"  case «{k}» => linear_combination " + " + ".join(terms), 6))
        # an output whose two sides agree may be closed by the unfolding already, and `ring` closes any other
        out.append("  all_goals ring")
        return out

    def inverse_facts(self):
        """The facts `f * f⁻¹ = 1` for the inverses that the closings use, each from `f ≠ 0`."""
        lines = []
        for symbol, (factor, inverse, name) in self.inverses.items():
            if name not in self.used:
                continue
            text = lean_poly(factor, self.texts)
            q, h = self.reduce(factor * inverse - 1)
            terms = self.terms({"h": inverse, **({"hg": -q} if q != 0 else {}), **({"hp": -h} if h != 0 else {})})
            lines.append(f"  have {name} : ({text}) * ({text})⁻¹ = 1 := by")
            lines.append("    refine mul_inv_cancel₀ fun h => ?_")
            lines.append(wrap("    have h1 : (1 : F) = 0 := by linear_combination " + " + ".join(terms), 8))
            lines.append("    exact one_ne_zero h1")
        return lines

    def generator_lemma(self):
        """The lemma hgen that writes the generator polynomial of a code as an explicit polynomial in `C gen`."""
        F = self.field
        n, k, b, alpha, g = self.map.generator
        X, A = sympy.Symbol("X"), sympy.Symbol("A")
        texts = {X: "X", A: "C gen"}
        lhs = sympy.Integer(1)
        for i in range(b, b + n - k):
            lhs *= X - F.sympy_element(alpha, A) ** i
        rhs = sum((F.sympy_element(c, A) * X ** d for d, c in enumerate(g)), sympy.Integer(0))
        modulus = sum((c * A ** e for e, c in enumerate(F.modulus)), sympy.Integer(0))
        quotient, rest = sympy.div(sympy.Poly(sympy.expand(lhs - rhs), A), sympy.Poly(modulus, A))
        over = sympy.expand(rest.as_expr() / F.p)
        polynomial = " + ".join(f"C {element_text(c)} * X ^ {d}" for d, c in reversed(list(enumerate(g))))
        terms = [f"({lean_poly(quotient.as_expr(), texts)}) * hgC"] if quotient.as_expr() != 0 else []
        if over != 0:
            terms.append(f"({lean_poly(over, texts)}) * hpC")
        return [
            wrap(f"  have hgen : reedSolomonGenerator {n} {k} {b} {element_text(alpha)} = {polynomial} := by", 6),
            "    have hgC : " + self.modulus_text("C gen") + " = 0 := by",
            "      have h := congrArg Polynomial.C hg",
            "      simp only [map_add, map_pow, map_mul, map_one, map_zero, map_ofNat] at h",
            "      exact h",
            f"    have hpC : ({F.p} : Polynomial F) = 0 := by",
            f"      rw [← map_ofNat Polynomial.C {F.p}, hp, map_zero]",
            "    rw [reedSolomonGenerator, Finset.prod_Ico_eq_prod_range]",
            "    simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceAdd, Nat.reduceSub, one_mul,",
            "      map_add, map_pow, map_mul, map_one, map_sub, map_ofNat]",
            wrap("    linear_combination " + (" + ".join(terms) if terms else "0"), 6),
        ]

    def systematic_lemmas(self):
        """The lemmas hshift, which writes the shifted message as a polynomial, and hmod, which gives its remainder
        on division by the generator polynomial through the quotient and remainder that the script computes."""
        F = self.field
        n, k, b, alpha, g = self.map.generator
        shift, divided = self.map.systematic
        X, A = sympy.Symbol("X"), sympy.Symbol("A")
        us = [sympy.Symbol(f"U_{i:03d}") for i in range(k)]
        texts = {X: "X", A: "C gen", **{u: f"C (x {i})" for i, u in enumerate(us)}}

        def coefficient_text(t, which):
            terms = [f"{element_text(divided[i][which][t])} * x {i}" for i in range(k)
                     if t < len(divided[i][which]) and divided[i][which][t] != F.zero()]
            return " + ".join(terms) or "0"

        def coefficient(t, which, atom):
            return sum((F.sympy_element(divided[i][which][t], atom) * us[i] for i in range(k)
                        if t < len(divided[i][which])), sympy.Integer(0))
        degree_q = max(len(divided[i][0]) for i in range(k))
        remainder = " + ".join(f"C ({coefficient_text(t, 1)}) * X ^ {t}" for t in range(len(g) - 1))
        quotient = " + ".join(f"C ({coefficient_text(t, 0)}) * X ^ {t}" for t in range(degree_q))
        generator = " + ".join(f"C {element_text(c)} * X ^ {d}" for d, c in reversed(list(enumerate(g))))
        shifted = " + ".join(f"C (x {i}) * X ^ {shift + i}" for i in range(k))
        r = sum((coefficient(t, 1, A) * X ** t for t in range(len(g) - 1)), sympy.Integer(0))
        q = sum((coefficient(t, 0, A) * X ** t for t in range(degree_q)), sympy.Integer(0))
        G = sum((F.sympy_element(c, A) * X ** d for d, c in enumerate(g)), sympy.Integer(0))
        f = sum((us[i] * X ** (shift + i) for i in range(k)), sympy.Integer(0))
        modulus = sum((c * A ** e for e, c in enumerate(F.modulus)), sympy.Integer(0))
        cof, rest = sympy.div(sympy.Poly(sympy.expand(r + G * q - f), A), sympy.Poly(modulus, A))
        over = sympy.expand(rest.as_expr() / F.p)
        terms = ([f"({lean_poly(cof.as_expr(), texts)}) * hgC"] if cof.as_expr() != 0 else []) + \
            ([f"({lean_poly(over, texts)}) * hpC"] if over != 0 else [])
        sums = SUMS[k]
        return [
            wrap(f"  have hshift : X ^ {shift} * ∑ i : Fin {k}, Polynomial.monomial (i : ℕ) (x i) = {shifted} := by", 6),
            f"    rw [{sums}]",
            "    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, ← Polynomial.C_mul_X_pow_eq_monomial]",
            "    ring",
            wrap(f"  have hmod : ({shifted}) %ₘ ({generator}) = {remainder} := by", 6),
            wrap(f"    refine (Polynomial.div_modByMonic_unique ({quotient}) _ (by monicity!) ⟨?_, ?_⟩).2", 6),
            "    · have hgC : " + self.modulus_text("C gen") + " = 0 := by",
            "        have h := congrArg Polynomial.C hg",
            "        simp only [map_add, map_pow, map_mul, map_one, map_zero, map_ofNat] at h",
            "        exact h",
            f"      have hpC : ({F.p} : Polynomial F) = 0 := by",
            f"        rw [← map_ofNat Polynomial.C {F.p}, hp, map_zero]",
            "      simp only [map_add, map_pow, map_mul, map_one, map_zero, map_ofNat]",
            wrap("      linear_combination " + (" + ".join(terms) if terms else "0"), 8),
            "    · refine Polynomial.degree_lt_degree (lt_of_le_of_lt (b := " + str(len(g) - 2) + ") (by compute_degree) ?_)",
            wrap(f"      rw [show ({generator} : Polynomial F).natDegree = {len(g) - 1} by compute_degree!]", 8),
            "      norm_num",
        ]

    def modulus_text(self, atom):
        F = self.field
        terms = []
        for e in range(F.degree, -1, -1):
            c = F.modulus[e]
            if not c:
                continue
            power = atom if e == 1 else ("1" if e == 0 else f"{atom} ^ {e}")
            terms.append(power if c == 1 else (f"{c}" if e == 0 else f"{c} * {power}"))
        return " + ".join(terms)

    def text(self):
        program, F, mp, key = self.program, self.field, self.map, self.key
        closings = self.closings()
        decl = self.decl.removeprefix("Catalogue.")
        algebraic = _sibling("circuit_algebraic")
        lines = [f"import {self.module}", f"import {SUPPORT}", "import Mathlib.Tactic.NormNum.Prime", ""]
        lines.append(algebraic.wrap_doc(
            f"/-! The circuit {key} ({self.name}) computes the map {self.mapping['id']} ({self.mapping['name']}) over "
            f"the field `{F.lean_type()}` with {F.p ** F.degree} elements. The definition `program` transcribes the "
            f"circuit file `{self.file_path}` of the catalogue database line by line, and it writes each constant "
            f"`gf(f)` of the file as the polynomial f in `gen`, the class of `X`. The theorem `correct` compares its "
            f"outputs with `{decl}`, the catalogue's Lean definition of the map, at the circuit's parameters. The "
            f"proof unfolds the definition and closes each output with `linear_combination`, using the relation of "
            f"`gen` and the characteristic {F.p}, with coefficients that the script computes.\n\nThis file is "
            f"generated by `code/circuit_to_lean.py` from the circuit file: change the circuit file and rerun the "
            f"script rather than editing this file. -/"))
        lines += ["", "-- one list of simp arguments serves every output and every coefficient, and not every one needs",
                  "-- all of them, and `ring` closes the outputs whose sides agree without the relations",
                  "set_option linter.unusedSimpArgs false", "set_option linter.unusedTactic false",
                  "set_option linter.unreachableTactic false", "",
                  f"namespace Circuits.{key}", "", "open Catalogue Polynomial", ""]
        lines.append(algebraic.wrap_doc(f"/-- The field of the circuit, `ZMod {F.p}` adjoined a root of "
                                        f"`{F.lean_modulus()}`. -/"))
        lines.append(f"abbrev F : Type := {F.lean_type()}")
        lines.append("")
        lines.append(f"/-- The modulus `{F.lean_modulus()}` is irreducible, since it has degree "
                     f"{F.degree} and no root. -/")
        if F.p not in (2, 3):
            lines.append(f"instance : Fact (Nat.Prime {F.p}) := ⟨by norm_num⟩")
            lines.append("")
        modulus = f"({F.lean_modulus()} : Polynomial (ZMod {F.p}))"
        lines.append(f"instance : Fact (Irreducible {modulus}) := by")
        for a in range(F.p):
            lines.append(f"  have h{a} : ¬ {modulus}.IsRoot {a} := by")
            lines.append("    simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul,")
            lines.append("      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]")
            lines.append("    decide")
        lines.append(f"  exact ⟨Circuits.FieldConstants.irreducible_of_no_root (p := {F.p}) (n := {F.degree}) (by decide)")
        lines.append(f"    (by compute_degree!) (fun a => by fin_cases a; exacts [{', '.join(f'h{a}' for a in range(F.p))}])⟩")
        lines.append("")
        lines.append("/-- The class of `X` in the field. -/")
        lines.append(f"noncomputable abbrev gen : F := AdjoinRoot.root ({F.lean_modulus()} : Polynomial (ZMod {F.p}))")
        lines.append("")
        lines.append(f"theorem hg : {self.modulus_text('gen')} = 0 := by")
        lines.append(f"  have h := AdjoinRoot.eval₂_root ({F.lean_modulus()} : Polynomial (ZMod {F.p}))")
        lines.append("  simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, Polynomial.eval₂_X,")
        lines.append("    Polynomial.eval₂_one, Polynomial.eval₂_ofNat, map_ofNat] at h")
        lines.append("  exact h")
        lines.append("")
        lines.append(f"theorem hp : ({F.p} : F) = 0 := by")
        lines.append(f"  exact_mod_cast Circuits.FieldConstants.natCast_char_eq_zero {F.p} _")
        lines.append("")
        if mp.order is not None:
            alpha, n = mp.order
            difference = sympy.expand(F.sympy_element(alpha, self.gen) ** n - 1)
            q, h = self.reduce(difference)
            terms = self.terms({**({"hg": q} if q != 0 else {}), **({"hp": h} if h != 0 else {})})
            # gen = 1 would make g(1), an integer prime to p, vanish in F, and a c + b p = 1 gives 1 = 0
            c = sum(F.modulus) % F.p
            a = pow(c, -1, F.p)
            b = -((a * sum(F.modulus) - 1) // F.p)
            lines.append(f"theorem horder : orderOf {element_text(alpha)} = {n} := by")
            lines.append(f"  have : Fact (Nat.Prime {n}) := ⟨by norm_num⟩")
            lines.append("  refine orderOf_eq_prime ?_ ?_")
            lines.append(wrap("  · linear_combination " + (" + ".join(terms) if terms else "0"), 6))
            lines.append("  · intro h")
            lines.append("    have h1 := hg")
            lines.append("    rw [h] at h1")
            lines.append(f"    exact one_ne_zero (by linear_combination ({a} : F) * h1 + ({b} : F) * hp)")
            lines.append("")
        names = ", ".join(f"`{x}`" for x in program.input_names()[:3]) + \
            (", ..." if len(program.input_names()) > 3 else "")
        lines.append(algebraic.wrap_doc(
            f"/-- The straight-line program of the circuit over `F`. The inputs {names} are the entries of `x`, "
            f"each constant is its element of `F`, and each further `let` is one line of the circuit file. The "
            f"result lists the outputs in order. -/"))
        n_in, n_out = mp.inputs, mp.outputs
        lines.append(f"noncomputable def program (x : Fin {n_in} → F) : Fin {n_out} → F :=")
        for j, name in enumerate(program.input_names()):
            lines.append(f"  let {algebraic.lean_name(name)} := x {j}")
        for name, c in program.constants.items():
            if name in program.elements:
                value = element_text(F.reduce(list(c.coefficients)))
            else:
                value = algebraic._coefficient(c)
            lines.append(f"  let {algebraic.lean_name(name)} : F := {value}")
        for line in program.lines:
            lines.append(wrap(f"  let {algebraic.lean_name(line.name)} := {algebraic.line_text(line)}", 4))
        lines.append(wrap("  ![" + ", ".join(algebraic.lean_name(o) for o in program.outputs) + "]", 4))
        lines.append("")
        lines.append(algebraic.wrap_doc(
            f"/-- Let `x` in `Fin {n_in} → F` be the input of the map. Then output `k` of `program x` is coordinate "
            f"`k` of `{decl}` at `x`, at the circuit's parameters. -/"))
        lines.append(f"theorem correct (x : Fin {n_in} → F) (k : Fin {n_out}) :")
        lines.append(wrap(f"    program x k = {mp.application} x k := by", 6))
        if getattr(mp, "bits", None):
            for name in mp.bit_names():
                l, t = (int(v) for v in name.removeprefix("bit").split("_"))
                lines.append(f"  have {name} : Nat.testBit {l} {t} = {'true' if l >> t & 1 else 'false'} := by decide")
        if getattr(mp, "generator", None):
            lines += self.generator_lemma()
        if getattr(mp, "systematic", None):
            lines += self.systematic_lemmas()
        lines += self.inverse_facts()
        lines.append("  simp only [program]")
        lines.append("  fin_cases k")
        lines.append("  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]")
        for unfold in mp.unfold:
            lines.append(algebraic.wrap_list("  all_goals conv_rhs => simp only [", unfold, "]", 4))
        lines += closings
        lines += ["", f"end Circuits.{key}", ""]
        return "\n".join(lines)


def wrap(text, indent):
    return _sibling("circuit_algebraic").wrap(text, indent)


def module_text(db, record, directory, error=FieldError):
    """The Lean module of one circuit record whose program declares a finite field, with db a database of
    code/circuit_to_lean.py."""
    directory = Path(directory)
    if sympy is None:
        raise error(f"{record['id']}: the rule for finite fields needs the Python package sympy")
    checker = db.checker
    program = checker.parse((directory / record["file"]).read_text(encoding="utf-8"))
    algorithm = db.find("algorithm", record["algorithm"])
    mapping = db.find("map", algorithm["map"])
    values = {**(algorithm.get("parameters") or {}), **(record.get("parameters") or {})}
    file_path = f"circuits/{directory.name}/{record['file']}"
    return Proof(checker, program, mapping, values, record["id"], file_path, record["name"], error).text()


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("circuit", type=Path, help="a circuit file with a field line")
    parser.add_argument("--map", required=True, help="the identifier of the map, such as M001394")
    parser.add_argument("--parameter", action="append", default=[], help="a parameter value, such as n=7")
    parser.add_argument("--key", default="C000000", help="the identifier that names the namespace")
    parser.add_argument("--name", default="Circuit", help="the name of the circuit in the module's comment")
    parser.add_argument("--database", type=Path, default=ROOT.parent / "database",
                        help="a checkout of the catalogue database")
    parser.add_argument("--output", type=Path, help="write the module to this file")
    args = parser.parse_args()
    checker = _sibling("circuit_algebraic").load_checker(args.database)
    program = checker.parse(args.circuit.read_text(encoding="utf-8"))
    mapping = None
    for path in sorted((args.database / "maps").glob("*/map.yml")):
        text = path.read_text(encoding="utf-8")
        if re.search(rf"^id: {re.escape(args.map)}\s*$", text, re.M):
            mapping = yaml.safe_load(text)
            break
    if mapping is None:
        sys.exit(f"the database has no map {args.map}")
    values = dict(item.split("=", 1) for item in args.parameter)
    try:
        text = Proof(checker, program, mapping, values, args.key, args.circuit.name, args.name).text()
    except FieldError as failure:
        sys.exit(str(failure))
    if args.output:
        args.output.write_text(text, encoding="utf-8")
    else:
        sys.stdout.write(text)


if __name__ == "__main__":
    main()
