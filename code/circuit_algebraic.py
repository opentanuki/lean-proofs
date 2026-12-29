"""The proof rule of code/circuit_to_lean.py for circuits with algebraic constants.

A circuit with algebraic constants computes a map over the real numbers, such as a discrete cosine transform or the
Haar wavelet transform. Its program gives each constant a real value: a cosine of a rational multiple of π, the
reciprocal of √2, or a polynomial in earlier constants. The proof writes the cosines and sines that the map's Lean
definition produces, and the values of the constants, as polynomials in C := cos(π/N) for one even N, through the
lemmas of Circuits.Support.Algebraic. These facts state that a cosine or a sine of the map equals ± cos(aπ/N), that
cos(aπ/N) is the Chebyshev polynomial T_a at C, and that C satisfies T_{N/2}(C) = 0, or the factor of it that remains
after dividing by C when N is twice an odd prime. A map with √2 alone uses the relation 2 (√2)⁻¹² = 1 instead.

Each output closes with `linear_combination (norm := ring_nf)`, whose coefficients this module computes. It
substitutes each fact into the difference of the two sides, in an order in which every substitution removes one atom,
and divides the remainder by the relation of C, which must leave zero. The normalization with ring_nf gives every
angle one form, so that the facts apply to the cosines whatever form the map's definition gives their arguments.

The script code/circuit_to_lean.py calls module_text for every circuit whose program has an algebraic constant. Run
directly, this module writes the Lean module of one circuit file:

    python3 code/circuit_algebraic.py <circuit.txt> --map M001264 --parameter n=4 --key C000999
"""

import argparse
import importlib.util
import math
import re
import sys
from fractions import Fraction
from pathlib import Path

import yaml

try:
    import sympy
except ImportError:
    # applies() needs no sympy, so that the general rules run without it
    sympy = None

ROOT = Path(__file__).resolve().parents[1]
SUPPORT = "Circuits.Support.Algebraic"
LEMMAS = "Circuits.Algebraic"
WIDTH = 100
SUMS = {1: "Fin.sum_univ_one", 2: "Fin.sum_univ_two", 3: "Fin.sum_univ_three", 4: "Fin.sum_univ_four",
        5: "Fin.sum_univ_five", 6: "Fin.sum_univ_six", 7: "Fin.sum_univ_seven", 8: "Fin.sum_univ_eight"}
# lemmas that read a matrix-vector product entry by entry and evaluate the casts of its indices
MATRIX = ["Matrix.mulVecLin_apply", "Matrix.mulVec", "dotProduct", "Matrix.of_apply"]
INDICES = ["Fin.isValue", "Fin.val_zero", "Fin.val_one", "Fin.val_two", "Fin.coe_ofNat_eq_mod", "Nat.reduceMod",
           "Nat.cast_ofNat", "Nat.cast_zero", "Nat.cast_one", "CharP.cast_eq_zero", "Nat.reduceSub", "Nat.reduceAdd",
           "Nat.reduceMul", "Nat.reducePow", "Nat.reduceEqDiff", "Nat.reduceLT", "↓reduceIte", "↓reduceDIte",
           "Fin.zero_eta", "Fin.mk_one", "Fin.reduceFinMk"]
HAAR = ["LinearMap.pi_apply", "LinearMap.coe_comp", "Function.comp_apply", "LinearMap.proj_apply",
        "LinearMap.smul_apply", "LinearMap.add_apply", "LinearMap.sub_apply", "LinearMap.funLeft_apply", "Pi.smul_apply",
        "Pi.add_apply", "Pi.sub_apply", "smul_eq_mul"]
# the precision to which a constant's value must match the real value that the module gives it
MATCH = Fraction(1, 10 ** 30)


class AlgebraicError(Exception):
    """A circuit, or the map it computes, that this rule cannot prove."""


# the maps of the rule ------------------------------------------------------------------------------------------------

class Family:
    """A map of the catalogue whose Lean definition the rule reads: its size and Lean application at the circuit's
    parameters, the entries of its matrix, the lemmas that unfold its definition, and the denominator N of the angles
    of its cosines, or None for a map with √2 alone."""

    def __init__(self, parameter, size, entry, angles, haar=False, arguments="", unfold=(), basis=None):
        self.parameter, self.size_of, self.entry, self.angles, self.haar = parameter, size, entry, angles, haar
        self.arguments, self.extra, self.basis = arguments, list(unfold), basis

    def value(self, values):
        if self.parameter not in values:
            raise AlgebraicError(f"the circuit fixes no value of the parameter {self.parameter}")
        return int(values[self.parameter])


def _cos(q):
    return ("cos", Fraction(q))


def _sin(q):
    return ("sin", Fraction(q))


def _dct_i(n, k, j):
    if j == 0:
        return Fraction(1, 2)
    if j == n - 1:
        return Fraction((-1) ** k, 2)
    return _cos(Fraction(j * k, n - 1))


# the lemmas that unfold a linear map given by its function and evaluate the filter of its sum
FILTERED = ["LinearMap.coe_mk", "AddHom.coe_mk", "Finset.sum_filter", "Nat.reduceLeDiff", "and_self", "and_true",
            "true_and", "and_false", "false_and"]

# the lemmas that read the coordinates of an element of an algebra written in its basis
BASIS = ["LinearMap.coe_comp", "Function.comp_apply", "LinearEquiv.coe_coe", "Module.Basis.equivFun_apply",
         "Module.Basis.repr_sum_self"]

FAMILIES = {
    "Catalogue.discreteHartleyTransform": Family(
        "n", lambda n: n, lambda n, k, j: ("sum", [_cos(Fraction(2 * j * k, n)), _sin(Fraction(2 * j * k, n))]),
        lambda n: max(4, 2 * n if n % 2 else n), basis="CyclicGroupAlgebras.basis {n} ℝ"),
    "Catalogue.discreteCosineTransformI": Family(
        "n", lambda n: n, _dct_i, lambda n: 2 * (n - 1), arguments=" (by norm_num)", unfold=FILTERED),
    "Catalogue.discreteSineTransformI": Family(
        "n", lambda n: n, lambda n, k, j: _sin(Fraction((j + 1) * (k + 1), n + 1)), lambda n: 2 * (n + 1)),
    "Catalogue.discreteCosineTransformII": Family(
        "n", lambda n: n, lambda n, k, j: _cos(Fraction((2 * j + 1) * k, 2 * n)), lambda n: 2 * n),
    "Catalogue.discreteCosineTransformIII": Family(
        "n", lambda n: n, lambda n, k, j: Fraction(1, 2) if j == 0 else _cos(Fraction(j * (2 * k + 1), 2 * n)),
        lambda n: 2 * n),
    "Catalogue.discreteCosineTransformIV": Family(
        "n", lambda n: n, lambda n, k, j: _cos(Fraction((2 * j + 1) * (2 * k + 1), 4 * n)), lambda n: 4 * n),
    "Catalogue.discreteSineTransformII": Family(
        "n", lambda n: n, lambda n, k, j: _sin(Fraction((2 * j + 1) * (k + 1), 2 * n)), lambda n: 2 * n),
    "Catalogue.discreteSineTransformIII": Family(
        "n", lambda n: n, lambda n, k, j: Fraction((-1) ** k, 2) if j == n - 1 else
        _sin(Fraction((j + 1) * (2 * k + 1), 2 * n)), lambda n: 2 * n),
    "Catalogue.discreteSineTransformIV": Family(
        "n", lambda n: n, lambda n, k, j: _sin(Fraction((2 * j + 1) * (2 * k + 1), 4 * n)), lambda n: 4 * n),
    "Catalogue.haarWaveletTransform": Family("m", lambda m: 2 ** m, None, lambda m: None, haar=True),
}


def haar_matrix(m):
    """The matrix of the Haar wavelet transform with m levels, with entries t^l c for t := (√2)⁻¹, as dictionaries
    {(k, j): (rational, power of t)}, following the recurrence of the Lean definition."""
    size = 2 ** m
    approximations = {0: {t: {t: (Fraction(1), 0)} for t in range(size)}}
    details = {}
    for l in range(1, m + 1):
        previous = approximations[l - 1]
        approximation, detail = {}, {}
        for t in range(2 ** (m - l)):
            a, b = previous[2 * t], previous[2 * t + 1]
            approximation[t] = _combine(a, b, 1)
            detail[t] = _combine(a, b, -1)
        approximations[l], details[l] = approximation, detail
    rows = [approximations[m][0]]
    for q in range(m):
        rows += [details[m - q][t] for t in range(2 ** q)]
    return rows


def _combine(a, b, sign):
    out = {}
    for row, s in ((a, 1), (b, sign)):
        for j, (c, power) in row.items():
            out[j] = (out.get(j, (Fraction(0), 0))[0] + s * c, power + 1)
    return {j: v for j, v in out.items() if v[0]}


# atoms, facts, and the substitution of facts ---------------------------------------------------------------------

def _integer(n):
    return f"({n})" if n < 0 else str(n)


def _frac_text(q):
    return str(q.numerator) if q.denominator == 1 else f"{q.numerator} / {q.denominator}"


def chebyshev(k):
    return sympy.chebyshevt(k, sympy.Symbol("u"))


class System:
    """The atoms of a proof, as sympy symbols with their Lean texts, and the facts about them. A fact either
    substitutes an expression for an atom, or states that a polynomial in one base atom vanishes."""

    def __init__(self, N, sqrt2):
        self.N, self.sqrt2 = N, sqrt2
        self.symbols, self.texts, self.keys = {}, {}, {}
        self.facts, self.order = {}, []
        self.relations = []
        self.base = None
        if N is not None:
            if N < 4 or N % 2:
                raise AlgebraicError(f"the angles of the map have the denominator {N}, and the rule needs an even "
                                     f"denominator of at least 4")
            half = N // 2
            power_of_two = half & (half - 1) == 0
            prime = half > 2 and all(half % p for p in range(2, math.isqrt(half) + 1))
            if not (power_of_two or prime or N == 18):
                raise AlgebraicError(f"the rule writes cos(π/{N}) by the relation T_{half} = 0, whose factor without "
                                     f"the root 0 is irreducible only when {half} is a power of 2 or a prime")
            self.base = self.atom(("cos", Fraction(1, N)), f"Real.cos (Real.pi / {N})")
            self.prime = not power_of_two
            self._top()
        elif sqrt2:
            t = self.atom(("invsqrt2",), "(Real.sqrt 2)⁻¹")
            self.relation("ht", 2 * t ** 2 - 1, "2 * (Real.sqrt 2)⁻¹ ^ 2 = 1", f"{LEMMAS}.inv_sqrt_two_relation", t)

    def atom(self, key, text):
        if key not in self.symbols:
            symbol = sympy.Symbol(f"v{len(self.symbols)}")
            self.symbols[key], self.texts[symbol], self.keys[symbol] = symbol, text, key
        return self.symbols[key]

    def input(self, j):
        return self.atom(("x", j), f"x {j}")

    def theta(self):
        return f"(Real.pi / {self.N})"

    def multiple(self, a):
        """The Lean text of the angle aπ/N."""
        if a == 0:
            return "0"
        if 2 * a == self.N:
            return "Real.pi / 2"
        return f"Real.pi / {self.N}" if a == 1 else f"{a} * {self.theta()}"

    def chain(self, a):
        """cos(aπ/N) for 0 ≤ a ≤ N/2, as 1, 0, the base atom, or the atom of a fact a_k."""
        if a == 0:
            return sympy.Integer(1)
        if 2 * a == self.N:
            return sympy.Integer(0)
        if a == 1:
            return self.base
        symbol = self.atom(("cos", Fraction(a, self.N)), f"Real.cos ({a} * {self.theta()})")
        self._chain_fact(a)
        return symbol

    def _poly_text(self, expr):
        return lean_poly(sympy.expand(expr), self.texts)

    def _chain_fact(self, a):
        name = f"a{a}"
        if name in self.facts:
            return
        u, base = sympy.Symbol("u"), self.base
        value = sympy.expand(chebyshev(a).subs(u, base))
        lhs = self.symbols[("cos", Fraction(a, self.N))]
        statement = f"Real.cos ({a} * {self.theta()}) = {self._poly_text(value)}"
        if a == 2:
            proof, deps = f"Real.cos_two_mul {self.theta()}", []
        else:
            x = self.multiple(a - 2) if a > 3 else f"Real.pi / {self.N}"
            y = f"{a - 1} * {self.theta()}"
            rewrites = [f"a{a - 1}"] + ([f"a{a - 2}"] if a > 3 else [])
            proof = (f"by\n      rw [{LEMMAS}.cos_three_term (θ := {self.theta()}) (x := {x})\n"
                     f"        (y := {y}) (z := {a} * {self.theta()}) (by ring) (by ring),\n"
                     f"        {', '.join(rewrites)}]\n      ring")
            deps = rewrites
            for k in range(2, a):
                self.chain(k)
        self.substitution(name, lhs, value, statement, proof, deps, level=2 + self.N - a)

    def _top(self):
        u, base, half = sympy.Symbol("u"), self.base, self.N // 2
        top = sympy.expand(chebyshev(half).subs(u, base))
        if self.N == 18:
            # T₃(cos(π/18)) = cos(π/6), so 4 T₃² - 3 vanishes at the base.
            self.chain(3)
            t = chebyshev(3).subs(u, base)
            reduced = sympy.expand(4*t**2 - 3)
            statement = f"{self._poly_text(reduced)} = 0"
            proof = (f"by\n      have h : 4 * Real.cos (3 * {self.theta()}) ^ 2 - 3 = 0 := by\n"
                     "        rw [show 3 * (Real.pi / 18) = Real.pi / 6 by ring, Real.cos_pi_div_six]\n"
                     "        linear_combination Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)\n"
                     "      rw [a3] at h\n      linear_combination h")
            self.relation("top", reduced, statement, proof, base, ["a3"])
            return
        if half == 2:
            # cos(2θ) = 2 C^2 - 1 is the top itself
            statement = f"{self._poly_text(top)} = 0"
            proof = (f"by\n      rw [← Real.cos_two_mul]\n"
                     f"      exact {LEMMAS}.cos_eq_zero_of_eq_pi_div_two (by ring)")
            deps = []
        else:
            for k in range(2, half):
                self.chain(k)
            statement = f"{self._poly_text(top)} = 0"
            x = self.multiple(half - 2) if half > 3 else f"Real.pi / {self.N}"
            rewrites = [f"a{half - 1}"] + ([f"a{half - 2}"] if half > 3 else [])
            proof = (f"by\n      rw [← {LEMMAS}.cos_eq_zero_of_eq_pi_div_two (y := {half} * {self.theta()}) (by ring),\n"
                     f"        {LEMMAS}.cos_three_term (θ := {self.theta()}) (x := {x})\n"
                     f"        (y := {half - 1} * {self.theta()}) (z := {half} * {self.theta()}) (by ring) (by ring), "
                     f"{', '.join(rewrites)}]\n      ring")
            deps = rewrites
        if not self.prime:
            self.relation("top", top, statement, proof, base, deps)
            return
        # T_p(C) = C m(C) for an odd prime p, and C ≠ 0
        reduced = sympy.expand(sympy.cancel(top / base))
        self.facts["top0"] = Fact("top0", None, None, statement, proof, deps)
        statement = f"{self._poly_text(reduced)} = 0"
        proof = (f"by\n      have hc := {LEMMAS}.cos_pi_div_ne_zero (N := {self.N}) (by norm_num)\n"
                 f"      push_cast at hc\n"
                 f"      have hm : Real.cos (Real.pi / {self.N}) * ({self._poly_text(reduced)}) = 0 := by\n"
                 f"        linear_combination top0\n"
                 f"      exact (mul_eq_zero.mp hm).resolve_left hc")
        self.relation("top", reduced, statement, proof, base, ["top0"])

    def substitution(self, name, lhs, rhs, statement, proof, deps=(), level=0):
        self.facts[name] = Fact(name, lhs, rhs, statement, proof, list(deps), level)

    def relation(self, name, poly, statement, proof, variable, deps=()):
        self.facts[name] = Fact(name, None, poly, statement, proof, list(deps))
        self.relations.append((name, poly, variable))

    def cosine(self, q):
        """cos(πq) as an atom, with the fact that reduces it to ± cos(aπ/N)."""
        q = Fraction(q)
        if q == 0:
            symbol = self.atom(("cos", q), "Real.cos 0")
            if "z0" not in self.facts:
                self.substitution("z0", symbol, sympy.Integer(1), "Real.cos 0 = 1", "Real.cos_zero")
            return symbol
        sign, a, n, negative = self._reduce(q)
        if not negative and n == 0 and 0 < a < self.N // 2:
            return self.chain(a)
        symbol = self.atom(("cos", q), f"Real.cos (Real.pi * ({_frac_text(q)}))")
        name = f"g{len(self.facts)}"
        target = self.chain(a)
        lemma = "cos_reduce_neg" if negative else "cos_reduce"
        statement = f"Real.cos (Real.pi * ({_frac_text(q)})) = {self._poly_text(sign * target)}"
        proof = f"by\n      rw [{LEMMAS}.{lemma} (x := {self.multiple(a)}) {_integer(n)} (by push_cast; ring)]\n      norm_num"
        self.substitution(name, symbol, sign * target, statement, proof, [f"a{a}"] if self._has(f"a{a}") else [])
        return symbol

    def sine(self, q):
        """sin(πq) as an atom, with the fact that reduces it to ± cos(aπ/N), since sin(πq) = cos(π/2 - πq)."""
        q = Fraction(q)
        sign, a, n, negative = self._reduce(Fraction(1, 2) - q)
        symbol = self.atom(("sin", q), "Real.sin 0" if q == 0 else f"Real.sin (Real.pi * ({_frac_text(q)}))")
        name = f"g{len(self.facts)}"
        target = self.chain(a)
        lemma = "sin_reduce_neg" if negative else "sin_reduce"
        angle = "0" if q == 0 else f"Real.pi * ({_frac_text(q)})"
        statement = f"Real.sin ({angle}) = {self._poly_text(sign * target)}"
        proof = f"by\n      rw [{LEMMAS}.{lemma} (x := {self.multiple(a)}) {_integer(n)} (by push_cast; ring)]\n      norm_num"
        self.substitution(name, symbol, sign * target, statement, proof, [f"a{a}"] if self._has(f"a{a}") else [])
        return symbol

    def inverse_sqrt_two(self):
        if self.N is None:
            return self.symbols[("invsqrt2",)]
        if self.N % 4:
            raise AlgebraicError(f"(√2)⁻¹ = cos(π/4) is not a cosine of a multiple of π/{self.N}")
        symbol = self.atom(("invsqrt2",), "(Real.sqrt 2)⁻¹")
        if "ht" not in self.facts:
            target = self.chain(self.N // 4)
            self.substitution("ht", symbol, target, "(Real.sqrt 2)⁻¹ = Real.cos (Real.pi / 4)",
                              f"{LEMMAS}.inv_sqrt_two_eq_cos")
        return symbol

    def _has(self, name):
        return name in self.facts

    def _reduce(self, q):
        """q = ± a/N + n with 0 ≤ a ≤ N/2, as (sign (-1)^n, a, n, whether a/N enters negated)."""
        twice = math.floor(q / 2)
        r = q - 2 * twice
        if r <= Fraction(1, 2):
            base, negative, n = r, False, 2 * twice
        elif r <= 1:
            base, negative, n = 1 - r, True, 2 * twice + 1
        elif r <= Fraction(3, 2):
            base, negative, n = r - 1, False, 2 * twice + 1
        else:
            base, negative, n = 2 - r, True, 2 * twice + 2
        a = base * self.N
        if a.denominator != 1:
            raise AlgebraicError(f"the angle {q}π is not a multiple of π/{self.N}")
        return (-1) ** (n % 2), int(a), n, negative

    def entry(self, value):
        """A matrix entry, a rational number or a cosine or sine of a rational multiple of π, as an expression."""
        if isinstance(value, Fraction):
            return sympy.Rational(value.numerator, value.denominator)
        if value[0] == "sum":
            return sum((self.entry(item) for item in value[1]), sympy.Integer(0))
        kind, q = value
        return self.cosine(q) if kind == "cos" else self.sine(q)

    def reduce(self, expr):
        """Substitute the facts into an expression and divide it by the relations, returning the coefficient of each
        fact and the remainder."""
        expr = sympy.expand(expr)
        cofactors = {}
        while True:
            present = expr.free_symbols
            candidates = [f for f in self.facts.values() if f.lhs is not None and f.lhs in present]
            if not candidates:
                break
            fact = min(candidates, key=lambda f: (f.level, f.name))
            atom, value = fact.lhs, fact.rhs
            substituted = sympy.expand(expr.subs(atom, value))
            quotient, rest = sympy.div(sympy.Poly(expr - substituted, atom), sympy.Poly(atom - value, atom))
            if not rest.is_zero:
                raise AlgebraicError(f"the substitution of {fact.name} does not divide")
            cofactors[fact.name] = sympy.expand(cofactors.get(fact.name, 0) + quotient.as_expr())
            expr = substituted
        for name, poly, variable in self.relations:
            if variable not in expr.free_symbols:
                continue
            quotient, rest = sympy.div(sympy.Poly(expr, variable), sympy.Poly(poly, variable))
            cofactors[name] = sympy.expand(cofactors.get(name, 0) + quotient.as_expr())
            expr = sympy.expand(rest.as_expr())
        return {k: v for k, v in cofactors.items() if v != 0}, expr

    def needed(self, names):
        """The facts with the given names and every fact that their proofs use, in the order of their creation."""
        found, stack = set(), list(names)
        while stack:
            name = stack.pop()
            if name not in found:
                found.add(name)
                stack.extend(self.facts[name].deps)
        return [f for f in self.facts.values() if f.name in found]

    def numeric(self, expr):
        """The value of an expression in the atoms other than the inputs, to 40 digits."""
        subs = {}
        for symbol, key in self.keys.items():
            if key[0] == "cos":
                subs[symbol] = sympy.cos(sympy.pi * sympy.Rational(key[1].numerator, key[1].denominator))
            elif key[0] == "sin":
                subs[symbol] = sympy.sin(sympy.pi * sympy.Rational(key[1].numerator, key[1].denominator))
            elif key[0] == "invsqrt2":
                subs[symbol] = 1 / sympy.sqrt(2)
        return sympy.N(expr.subs(subs), 40)


class Fact:
    """A fact `name : statement` with its proof: lhs = rhs for a substitution, or rhs = 0 for a relation."""

    def __init__(self, name, lhs, rhs, statement, proof, deps, level=0):
        self.name, self.lhs, self.rhs, self.statement, self.proof = name, lhs, rhs, statement, proof
        self.deps, self.level = deps, level

    def lines(self):
        return wrap(f"  have {self.name} : {self.statement} := {self.proof}", 6).split("\n")


def lean_poly(expr, texts):
    """A polynomial in the atoms as a Lean sum of terms such as `-3 * Real.cos (Real.pi / 8) ^ 2 * x 1`."""
    expr = sympy.expand(expr)
    if expr == 0:
        return "0"
    symbols = sorted(expr.free_symbols, key=lambda s: int(s.name[1:]))
    if not symbols:
        return _number(sympy.Rational(expr))
    poly = sympy.Poly(expr, *symbols)
    out = []
    for monomial, c in sorted(poly.terms(), key=lambda t: (-sum(t[0]), t[0]), reverse=False):
        c = sympy.Rational(c)
        factors = []
        for symbol, e in zip(symbols, monomial):
            if e:
                factors.append(texts[symbol] + (f" ^ {e}" if e > 1 else ""))
        if abs(c) != 1 or not factors:
            factors.insert(0, _number(abs(c)) if abs(c).q == 1 else f"({_number(abs(c))})")
        term = " * ".join(factors)
        out.append((" - " if c < 0 else " + ") + term if out else ("-" if c < 0 else "") + term)
    return "".join(out)


def _number(c):
    c = sympy.Rational(c)
    return str(c.p) if c.q == 1 else f"{c.p} / {c.q}"


def wrap(text, indent):
    """Break a long line after its plus and minus signs, keeping each line within the width."""
    out = []
    for line in text.split("\n"):
        if len(line) <= WIDTH:
            out.append(line)
            continue
        split = re.split(r"(?<=\S) ([+-]) ", line)
        pieces = [term + (f" {op}" if op else "") for term, op in zip(split[::2], split[1::2] + [""])]
        current, first = "", True
        for piece in pieces:
            candidate = f"{current} {piece}" if current else piece
            limit = WIDTH - (0 if first else indent)
            if current and len(candidate) > limit:
                out.append(current if first else " " * indent + current)
                current, first = piece, False
            else:
                current = candidate
        out.append(current if first else " " * indent + current)
    return "\n".join(out)


# the program and the module ----------------------------------------------------------------------------------------

def load_checker(database):
    path = Path(database) / "tools" / "circuits.py"
    spec = importlib.util.spec_from_file_location("database_circuits_algebraic", path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


def applies(db, record, directory):
    """Whether this rule proves the circuit of a record: its file declares an algebraic constant, or its map is one
    whose Lean definition the rule reads, such as a cosine transform with rational coefficients at small sizes."""
    if record.get("format", "circuit-text") != "circuit-text":
        return False
    try:
        program = db.checker.parse((Path(directory) / record["file"]).read_text(encoding="utf-8"))
    except (OSError, db.checker.CircuitError):
        # the general rules report a file that does not parse
        return False
    if getattr(program, "algebraic", None):
        return True
    mapping = db.find("map", db.find("algorithm", record["algorithm"])["map"])
    declarations = mapping.get("formalization", {}).get("declarations") or [{}]
    return declarations[0].get("name") in FAMILIES


def _coefficient(c):
    c = Fraction(c)
    return str(c.numerator) if c.denominator == 1 else f"({c.numerator} / {c.denominator})"


def _term(c, name):
    c = Fraction(c)
    magnitude = abs(c)
    if magnitude == 1:
        body = name
    elif magnitude.numerator == 1:
        body = f"{name} / {magnitude.denominator}"
    else:
        body = f"{_coefficient(magnitude)} * {name}"
    return body, c < 0


LEAN_KEYWORDS = frozenset("fun let in have show from by at with match do if then else end open namespace theorem "
                          "def lemma example where".split())


def lean_name(name):
    return f"«{name}»" if name in LEAN_KEYWORDS else name


def line_text(line):
    if line.is_product:
        x, y = (lean_name(n) for n in line.factors)
        c = line.coefficient
        body = f"{x} * {y}" if abs(c) == 1 else f"{_coefficient(abs(c))} * {x} * {y}"
        return f"-({body})" if c < 0 else body
    if line.is_fma:
        x, y, w = (lean_name(n) for n in line.args)
        return f"{x} * {y} + {w}"
    if line.is_quotient:
        return f"{lean_name(line.args[0])} / {lean_name(line.args[1])}"
    if line.is_reciprocal:
        return f"1 / {lean_name(line.args[0])}"
    out = ""
    for k, (c, name) in enumerate(line.terms):
        body, negative = _term(c, lean_name(name))
        if k == 0:
            out = f"-{body}" if negative else body
        else:
            out += f" - {body}" if negative else f" + {body}"
    return out


def _sympy_poly(poly, symbols):
    """A polynomial of the database, {monomial of variable numbers: Fraction}, as a sympy expression."""
    out = sympy.Integer(0)
    for m, c in poly.items():
        term = sympy.Rational(c.numerator, c.denominator)
        for i in m:
            term *= symbols[i]
        out += term
    return out


class Proof:
    """The data of one module: the program, the map, the values of the constants, and the facts."""

    def __init__(self, checker, program, mapping, values, key, file_path, name, error=AlgebraicError):
        self.checker, self.program, self.mapping, self.values = checker, program, mapping, values
        self.key, self.file_path, self.name, self.error = key, file_path, name, error
        formal = mapping["formalization"]
        self.decl = formal["declarations"][0]["name"]
        self.module = formal["module"]
        if self.decl not in FAMILIES:
            raise error(f"{key}: the rule for algebraic constants has no reading of {self.decl}, the Lean definition of "
                        f"{mapping['id']}")
        self.family = FAMILIES[self.decl]
        try:
            self.parameter = self.family.value(values)
            self.size = self.family.size_of(self.parameter)
            if len(program.inputs) != 1 or len(program.input_names()) != self.size or \
                    len(program.outputs) != self.size:
                raise AlgebraicError(f"the program has the shape {[len(g) for g in program.inputs]} → "
                                     f"{len(program.outputs)}, and {mapping['id']} maps {self.size} coordinates to "
                                     f"{self.size}")
            self.system = System(self.family.angles(self.parameter), self.family.haar)
            self.rows = self.matrix()
            self.constants = self.instantiate()
        except AlgebraicError as failure:
            raise error(f"{key}: {failure}") from None

    def matrix(self):
        system, n = self.system, self.size
        if self.family.haar:
            t = system.inverse_sqrt_two()
            return [sum((sympy.Rational(c.numerator, c.denominator) * t ** power * system.input(j)
                         for j, (c, power) in row.items()), sympy.Integer(0))
                    for row in haar_matrix(self.parameter)]
        return [sum((system.entry(self.family.entry(n, k, j)) * system.input(j) for j in range(n)), sympy.Integer(0))
                for k in range(n)]

    def candidates(self):
        """The real values that the rule can give an algebraic constant: cos(aπ/N) for 0 < a < N/2, or (√2)⁻¹."""
        system = self.system
        if system.N is None:
            return [(system.inverse_sqrt_two(), "(Real.sqrt 2)⁻¹")]
        out = []
        for a in range(1, system.N // 2):
            text = f"Real.cos (Real.pi / {system.N})" if a == 1 else f"Real.cos ({a} * Real.pi / {system.N})"
            out.append((a, text))
        return out

    def instantiate(self):
        """The real value of each algebraic constant, as (expression in the atoms, Lean text), checked exactly
        against the constant's polynomial and its root."""
        system, out, variables = self.system, {}, {}
        for name, constant in self.program.algebraic.items():
            lower, upper = constant.bounds(MATCH)
            middle = (lower + upper) / 2
            found = None
            for candidate, text in self.candidates():
                expr = system.chain(candidate) if isinstance(candidate, int) else candidate
                value = system.numeric(expr)
                if abs(Fraction(str(value)) - middle) < Fraction(1, 10 ** 25):
                    found = (expr, text)
                    break
            if found is None and constant.value is not None:
                found = (_sympy_poly(constant.value, variables), self.poly_in_constants(constant.value))
            if found is None:
                raise AlgebraicError(f"the constant {name} = {constant} is none of the real values of the rule, "
                                     f"{', '.join(t for _, t in self.candidates())}")
            expr, text = found
            # the polynomial of the constant vanishes at the value, exactly
            relation = _sympy_poly(constant.relation, {**variables, constant.index: expr})
            _, rest = system.reduce(relation)
            if rest != 0:
                raise AlgebraicError(f"the polynomial of {name} does not vanish at {text}")
            variables[constant.index] = expr
            out[name] = (expr, text)
        return out

    def poly_in_constants(self, value):
        """The Lean text of a polynomial in earlier constants. The factors of each term and the terms follow the order
        in which the circuit file declares the constants, since the variable numbers of the constants depend on the
        circuits that the process has read before."""
        position = {c.index: k for k, c in enumerate(self.program.algebraic.values())}
        names = {c.index: lean_name(n) for n, c in self.program.algebraic.items()}
        terms = []
        for m, c in sorted(value.items(), key=lambda t: sorted(position[i] for i in t[0])):
            factors = [names[i] for i in sorted(m, key=position.get)]
            if abs(c) != 1 or not factors:
                factors.insert(0, _coefficient(abs(c)))
            term = " * ".join(factors)
            terms.append((" - " if c < 0 else " + ") + term if terms else ("-" if c < 0 else "") + term)
        return "".join(terms)

    def evaluate(self):
        """The outputs of the program as expressions in the atoms."""
        system, values = self.system, {}
        for j, name in enumerate(self.program.input_names()):
            values[name] = system.input(j)
        for name, c in self.program.constants.items():
            if name in self.constants:
                values[name] = self.constants[name][0]
            else:
                values[name] = sympy.Rational(c.numerator, c.denominator)
        for line in self.program.lines:
            if line.is_product:
                x, y = line.factors
                values[line.name] = sympy.Rational(line.coefficient.numerator, line.coefficient.denominator) * \
                    values[x] * values[y]
            elif line.is_fma:
                x, y, w = line.args
                values[line.name] = values[x] * values[y] + values[w]
            elif line.divides:
                raise self.error(f"{self.key}: the rule for algebraic constants has no form for divisions")
            else:
                values[line.name] = sum((sympy.Rational(c.numerator, c.denominator) * values[n] for c, n in line.terms),
                                        sympy.Integer(0))
        return [sympy.expand(values[n]) for n in self.program.outputs]

    def closings(self):
        """One closing tactic for each output, and the facts that they use."""
        outputs, closings, used = self.evaluate(), [], set()
        for k, (lhs, rhs) in enumerate(zip(outputs, self.rows)):
            cofactors, rest = self.system.reduce(lhs - rhs)
            if rest != 0:
                raise self.error(f"{self.key}: output {k} ({self.program.outputs[k]}) differs from coordinate {k} of "
                                 f"{self.mapping['id']}")
            used |= set(cofactors)
            if not cofactors:
                closings.append(f"  case «{k}» => ring_nf")
                continue
            terms = [f"({lean_poly(c, self.system.texts)}) * {name}" for name, c in sorted(cofactors.items())]
            closings.append(wrap(f"  case «{k}» => linear_combination (norm := ring_nf) " + " + ".join(terms), 6))
        return closings, self.system.needed(used)

    def text(self):
        program, n, key = self.program, self.size, self.key
        closings, facts = self.closings()
        decl = self.decl.removeprefix("Catalogue.")
        application = f"{decl} {self.parameter}{self.family.arguments}"
        inputs = program.input_names()
        lines = [f"import {self.module}", f"import {SUPPORT}", ""]
        values = ", ".join(f"`{name} := {text}`" for name, (_, text) in self.constants.items())
        lines.append(wrap_doc(
            f"/-! The circuit {key} ({self.name}) computes the map {self.mapping['id']} ({self.mapping['name']}) over "
            f"the real numbers at {self.family.parameter} = {self.parameter}. The definition `program` transcribes the "
            f"circuit file `{self.file_path}` of the catalogue database line by line, and it gives the algebraic "
            f"constants their real values {values}. The theorem `correct` compares its outputs with `{application}`, "
            f"the catalogue's Lean definition of the map. The proof writes the coefficients of the map and the "
            f"constants as polynomials in one cosine with the lemmas of `{SUPPORT}`, and it closes each output with "
            f"`linear_combination`, whose coefficients the script computes.\n\nThis file is generated by "
            f"`code/circuit_to_lean.py` from the circuit file: change the circuit file and rerun the script rather "
            f"than editing this file. -/"))
        lines += ["", f"namespace Circuits.{key}", "", "open Catalogue", ""]
        names = ", ".join(f"`{x}`" for x in inputs[:3]) + (", ..." if len(inputs) > 3 else "")
        used = {name for line in program.lines for name in line.operands()} | set(program.outputs)
        if any(name not in used for name in program.constants):
            lines.append("-- a constant that only defines later constants stays, as the circuit file declares it")
            lines.append("set_option linter.unusedVariables false in")
        lines.append(wrap_doc(
            f"/-- The straight-line program of the circuit over the real numbers. The inputs {names} are the "
            f"entries of `x`, each algebraic constant holds its real value, and each further `let` is one line of the "
            f"circuit file. The result lists the outputs in order. -/"))
        lines.append(f"noncomputable def program (x : Fin {n} → ℝ) : Fin {n} → ℝ :=")
        for j, name in enumerate(inputs):
            lines.append(f"  let {lean_name(name)} := x {j}")
        for name, c in program.constants.items():
            text = self.constants[name][1] if name in self.constants else _coefficient(c)
            lines.append(wrap(f"  let {lean_name(name)} : ℝ := {text}", 4))
        for line in program.lines:
            lines.append(wrap(f"  let {lean_name(line.name)} := {line_text(line)}", 4))
        lines.append(wrap("  ![" + ", ".join(lean_name(o) for o in program.outputs) + "]", 4))
        lines += ["", "-- one list of simp arguments serves every output, and not every output needs all of them",
                  "set_option linter.unusedSimpArgs false in",
                  "-- `ring_nf` closes an output whose two sides agree once their angles take one form",
                  "set_option linter.unusedTactic false in", "set_option linter.unreachableTactic false in"]
        argument, reading = "x", f"a real sequence of length {n}"
        if self.family.basis:
            basis = self.family.basis.format(n=self.parameter)
            argument = f"(∑ i, x i • {basis} i)"
            reading = f"the coordinates of an element in the basis `{basis}`"
        lines.append(wrap_doc(
            f"/-- Let `x` in `Fin {n} → ℝ` be {reading}. Then output `k` of `program x` is coordinate `k` of "
            f"`{application}` at {'that element' if self.family.basis else '`x`'}. -/"))
        lines.append(f"theorem correct (x : Fin {n} → ℝ) (k : Fin {n}) :")
        lines.append(wrap(f"    program x k = {application} {argument} k := by", 6))
        lines += self.haves()
        for fact in facts:
            lines += fact.lines()
        lines.append("  simp only [program]")
        lines.append("  fin_cases k")
        lines.append("  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]")
        if self.family.basis:
            # the coordinates of the element are read before the sums of the matrix product are expanded
            lines.append(wrap_list("  all_goals conv_rhs => simp only [", [self.decl, *BASIS], "]", 4))
        lines.append(wrap_list("  all_goals conv_rhs => simp only [", self.unfold(), "]", 4))
        lines += closings
        lines += ["", f"end Circuits.{key}", ""]
        return "\n".join(lines)

    def haves(self):
        if not self.family.haar:
            return []
        out = []
        for p in range(1, self.size):
            q = p.bit_length() - 1
            out.append(f"  have l{p} : Nat.log 2 {p} = {q} := Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)")
        return out

    def unfold(self):
        if self.family.haar:
            logs = [f"l{p}" for p in range(1, self.size)]
            return ["Catalogue.haarWaveletTransform", "Catalogue.haarDetail", "Catalogue.haarApproximation", *HAAR,
                    *logs, *INDICES]
        if self.size not in SUMS:
            raise self.error(f"{self.key}: the rule reads matrices of size at most 8")
        extra = [] if self.family.basis else [self.decl, *self.family.extra]
        return [*extra, *MATRIX, SUMS[self.size], *INDICES]


def wrap_doc(text):
    """Wrap a doc comment at the width, keeping paragraph breaks and never breaking a code span."""
    out = []
    for paragraph in text.split("\n\n"):
        words, current = re.findall(r"(?:`[^`]*`|[^\s`])+", paragraph), ""
        for word in words:
            candidate = f"{current} {word}" if current else word
            if len(candidate) > WIDTH and current:
                out.append(current)
                current = word
            else:
                current = candidate
        out.append(current)
        out.append("")
    return "\n".join(out[:-1])


def wrap_list(start, items, end, indent):
    lines, current = [], start
    for k, item in enumerate(items):
        piece = item + (", " if k < len(items) - 1 else end)
        if len(current) + len(piece.rstrip()) > WIDTH:
            lines.append(current.rstrip())
            current = " " * indent
        current += piece
    lines.append(current)
    return "\n".join(lines)


class RealCoordinates(Proof):
    """Program transcription shared by real coordinate maps with trigonometric constants."""

    def __init__(self, program, mapping, key, file_path, error, denominator):
        self.program, self.mapping, self.key = program, mapping, key
        self.file_path, self.error = file_path, error
        self.system = System(denominator, False)
        self.constants = self.instantiate()

    def program_module(self, args):
        p, formal = self.program, self.mapping["formalization"]
        out = [f"import {formal['module']}", "import Circuits.Support.General", "import Circuits.Support.Algebraic", "",
               wrap_doc(f"/-! The circuit {self.key} computes {self.mapping['name']}. The definition "
                        f"`program` transcribes `{self.file_path}` in the order of its assignments, and the theorem "
                        f"`correct` compares the resulting coordinates with the catalogue map. -/"),
               "", f"namespace Circuits.{self.key}", "", "open Catalogue", "",
               "/-- The real program with each algebraic constant written as its trigonometric value. -/"]
        binders = " ".join(f"({x} : Fin {len(group)} → ℝ)" for x, group in zip(args, p.inputs))
        out.append(f"noncomputable def program {binders} : Fin {len(p.outputs)} → ℝ :=")
        for x, group in zip(args, p.inputs):
            out.extend(f"  let {lean_name(name)} := {x} {j}" for j, name in enumerate(group))
        for name, c in p.constants.items():
            text = self.constants[name][1] if name in self.constants else _coefficient(c)
            out.append(wrap(f"  let {lean_name(name)} : ℝ := {text}", 4))
        for line in p.lines:
            out.append(wrap(f"  let {lean_name(line.name)} := {line_text(line)}", 4))
        out.extend([wrap("  ![" + ", ".join(lean_name(o) for o in p.outputs) + "]", 4), ""])
        return out

    def su3(self):
        if [len(v) for v in self.program.inputs] != [8, 8] or len(self.program.outputs) != 8:
            raise self.error(f"{self.key}: the Lie bracket takes two vectors of length eight")
        out = self.program_module(("x", "y"))
        out += """set_option maxHeartbeats 4000000 in
/-- The bracket is expressed in the ordered basis of Gell-Mann generators. -/
theorem correct (x y : Fin 8 → ℝ) (k : Fin 8) :
    program x y k = Su3LieAlgebra.basis.repr (su3LieBracket
      (∑ i, x i • Su3LieAlgebra.basis i) (∑ i, y i • Su3LieAlgebra.basis i)) k := by
  simp only [Su3LieAlgebra.basis, su3LieBracket, structAlg_sum_smul_basis,
    LinearMap.mul_apply', StructAlg.basis_repr, StructAlg.mul_apply,
    structAlg_equivFun_symm_apply_apply]
  fin_cases k
  all_goals simp [program, Fin.sum_univ_succ, Su3LieAlgebra.tensor_eq,
    Su3LieAlgebra.tensorZ_eq_table, Su3LieAlgebra.table, Su3LieAlgebra.toReal,
    Zsqrtd.lift_apply_apply, Real.cos_pi_div_six]
  all_goals ring""".splitlines()
        return "\n".join([*out, "", f"end Circuits.{self.key}", ""])


def module_text(db, record, directory, error=AlgebraicError):
    """The Lean module of one circuit record whose program has algebraic constants, with db a database of
    code/circuit_to_lean.py."""
    directory = Path(directory)
    if sympy is None:
        raise error(f"{record['id']}: the rule for algebraic constants needs the Python package sympy")
    checker = db.checker
    program = checker.parse((directory / record["file"]).read_text(encoding="utf-8"))
    algorithm = db.find("algorithm", record["algorithm"])
    mapping = db.find("map", algorithm["map"])
    values = {**(algorithm.get("parameters") or {}), **(record.get("parameters") or {})}
    file_path = f"circuits/{directory.name}/{record['file']}"
    decl = mapping["formalization"]["declarations"][0]["name"]
    if decl == "Catalogue.su3LieBracket":
        return RealCoordinates(program, mapping, record["id"], file_path, error, 6).su3()
    return Proof(checker, program, mapping, values, record["id"], file_path, record["name"], error).text()


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("circuit", type=Path, help="a circuit file with algebraic constants")
    parser.add_argument("--map", required=True, help="the identifier of the map, such as M001264")
    parser.add_argument("--parameter", action="append", default=[], help="a parameter value, such as n=4")
    parser.add_argument("--key", default="C000000", help="the identifier that names the namespace")
    parser.add_argument("--name", default="Circuit", help="the name of the circuit in the module's comment")
    parser.add_argument("--database", type=Path, default=ROOT.parent / "database",
                        help="a checkout of the catalogue database")
    parser.add_argument("--output", type=Path, help="write the module to this file")
    args = parser.parse_args()
    checker = load_checker(args.database)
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
    except AlgebraicError as failure:
        sys.exit(str(failure))
    if args.output:
        args.output.write_text(text, encoding="utf-8")
    else:
        sys.stdout.write(text)


if __name__ == "__main__":
    main()
