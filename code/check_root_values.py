"""Check algebraic constants independently in a real cyclotomic field.

Take N to be a common denominator of the angles in units of π. Work in the
quotient of the rational polynomial ring by the minimal polynomial of
cos(π/N). The largest real root gives the required embedding since all its
conjugates are cosines of integer multiples of π/N. A rational interval for
that root selects the value specified by the last digit of each decimal.
"""

import ast
from fractions import Fraction
from functools import lru_cache
from math import lcm
import re

import sympy as sp


X = sp.Symbol("X")
COSINE = re.compile(r"Real\.cos \((?:(\d+) \* )?Real\.pi / (\d+)\)")


def poly(expr):
    return sp.Poly(expr, X, domain=sp.QQ)


@lru_cache(maxsize=32)
def embedding(n, digits):
    modulus = poly(sp.minimal_polynomial(sp.cos(sp.pi / n), X))
    interval, _ = modulus.intervals(eps=sp.Rational(1, 10 ** (digits + 40)))[-1]
    return modulus, interval


def evaluate(expression, names, modulus):
    """Read a polynomial in earlier constants with rational coefficients."""
    if not re.fullmatch(r"[A-Za-z0-9_ +*/()^-]+", expression):
        raise ValueError("unrecognized polynomial expression")

    def visit(node):
        if isinstance(node, ast.Name) and node.id in names:
            return names[node.id]
        if isinstance(node, ast.Constant) and type(node.value) is int:
            return poly(node.value)
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
            return -visit(node.operand)
        if isinstance(node, ast.BinOp):
            a = visit(node.left)
            if isinstance(node.op, ast.Pow):
                if not isinstance(node.right, ast.Constant) or type(node.right.value) is not int:
                    raise ValueError("an exponent must be a natural number")
                exponent, result = node.right.value, poly(1)
                while exponent:
                    if exponent % 2:
                        result = (result * a).rem(modulus)
                    a = (a * a).rem(modulus)
                    exponent //= 2
                return result
            b = visit(node.right)
            if isinstance(node.op, ast.Add):
                return a + b
            if isinstance(node.op, ast.Sub):
                return a - b
            if isinstance(node.op, ast.Mult):
                return (a * b).rem(modulus)
            if isinstance(node.op, ast.Div) and b.degree() == 0:
                return a.mul_ground(1 / b.LC())
        raise ValueError("expected rational arithmetic on earlier constants")

    return visit(ast.parse(expression.replace("^", "**"), mode="eval").body)


def enclosure(value, interval):
    """Horner evaluation with rational lower and upper bounds."""
    lo = hi = 0
    a, b = interval
    for c in value.all_coeffs():
        products = (lo * a, hi * a, lo * b, hi * b)
        lo, hi = min(products) + c, max(products) + c
    return lo, hi


def check(expressions, roots):
    algebraic = {name: expr for name, expr in expressions.items() if isinstance(expr, str)}
    if list(algebraic) != list(roots):
        raise ValueError("the names or order of the algebraic constants differ")
    if not roots:
        return
    angles = {}
    for name, expression in algebraic.items():
        match = COSINE.fullmatch(expression)
        if match:
            angles[name] = Fraction(int(match[1] or 1), int(match[2]))
        elif expression == "(Real.sqrt 2)⁻¹":
            angles[name] = Fraction(1, 4)
    if not angles:
        raise ValueError("no recognized trigonometric or square-root constant")
    n = lcm(*(a.denominator for a in angles.values()))
    if n < 2:
        raise ValueError("expected a nonintegral multiple of π")
    places = {name: len(decimal.partition(".")[2]) for name, (_, decimal) in roots.items()}
    modulus, interval = embedding(n, max(places.values()))
    names = {name: poly(c) for name, c in expressions.items() if name not in algebraic}
    for name, (relation, decimal) in roots.items():
        if name in angles:
            k = int(n * angles[name]) % (2 * n)
            value = poly(sp.chebyshevt(k, X)).rem(modulus)
        else:
            value = evaluate(expressions[name], names, modulus)
        names[name] = value
        if not evaluate(relation, names, modulus).is_zero:
            raise ValueError(f"the polynomial of {name} does not vanish at its value in the module")
        lo, hi = enclosure(value, interval)
        center = sp.Rational(decimal)
        unit = sp.Rational(1, 10 ** places[name])
        if not center - unit < lo <= hi < center + unit:
            raise ValueError(f"the value of {name} is outside the decimal interval in the circuit")
