"""Round trips, exact roots, and point evaluations for additional scalar types."""

from fractions import Fraction
from pathlib import Path
import random
from types import SimpleNamespace
import unittest

import check_circuit_values as values
import check_circuits as reader
import check_root_values as roots
import circuit_algebraic
import circuit_field_constants as fields
import circuit_to_lean as generator

DATABASE = Path(__file__).resolve().parents[2] / "database"

IDENTITY = """\
def program (R : Type*) [CommRing R] (x : Fin 1 → R) : Fin 1 → R :=
  let a := x 0
  ![a]
"""


class ProgramTests(unittest.TestCase):
    def test_program_boundary(self):
        self.assertEqual(reader.program_text(IDENTITY + "\n-- An identity.\nend Example\n"),
                         ["input a", "output a"])
        for tail in ("\n  + ![a]\n", "\n-- comment\n  + ![a]\n", "\n" + IDENTITY):
            with self.subTest(tail=tail), self.assertRaises(reader.Mismatch):
                reader.program_text(IDENTITY + tail)

    def test_conjugates(self):
        # Both cosines satisfy the polynomial. Only the positive root is in the interval.
        relation = {"r": ("2*r^2 - 1", "0.70710678118654752440")}
        roots.check({"r": "Real.cos (Real.pi / 4)"}, relation)
        roots.check({"r": "(Real.sqrt 2)⁻¹"}, relation)
        with self.assertRaisesRegex(ValueError, "outside"):
            roots.check({"r": "Real.cos (3 * Real.pi / 4)"}, relation)

    def test_dependent_root(self):
        relation = {"r": ("2*r^2 - 1", "0.70710678118654752440"),
                    "s": ("s - 2*r^2", "1.00000000000000000000")}
        roots.check({"r": "Real.cos (Real.pi / 4)", "s": "2 * r ^ 2"}, relation)
        with self.assertRaisesRegex(ValueError, "does not vanish"):
            roots.check({"r": "Real.cos (Real.pi / 4)", "s": "2 * r ^ 2 + 1 / 10 ^ 30"}, relation)

    def test_constant_order(self):
        with self.assertRaisesRegex(ValueError, "order"):
            roots.check({"r": "Real.cos (Real.pi / 4)", "s": "2 * r ^ 2"},
                        {"s": ("s - 1", "1.0000"), "r": ("2*r^2 - 1", "0.7071")})


@unittest.skipUnless((DATABASE / "tools/circuits.py").is_file(), "the database checkout is unavailable")
class PointTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.checker = circuit_algebraic.load_checker(DATABASE)

    def test_divisor_assumptions(self):
        def theorems(scale, assumed):
            program = self.checker.parse("input a\noutput c\nb = " + scale + "a\nc = 1 / b\n")
            circuit = SimpleNamespace(
                program=program, key="inverse", db=SimpleNamespace(checker=self.checker),
                ring="R", args=["x"], sizes=[1], primes=[], assumed=assumed, label_of={"a": "x 0"},
                hypotheses=self.checker.record_polynomials(program, ["a"], "polynomial"),
                input_binders=lambda: ["(x : Fin 1 → R)"])
            return "\n".join(generator.divisor_theorems(circuit, "1", ["a"], map_units={2}))

        # Recording the map's unit requirement must leave the general divisor theorem unchanged.
        text = theorems("", [])
        self.assertEqual(text, theorems("", [2]))
        self.assertNotIn("Invertible", text)
        self.assertEqual(generator.additional_units([2, 3], {2}), [3])
        self.assertIn("[Invertible (3 : R)]", theorems("", [2, 3]))

        # The constant in the denominator 2a genuinely requires that 2 is a unit.
        scaled = theorems("2*", [2])
        self.assertIn("[Invertible (2 : R)]", scaled)
        self.assertIn("Invertible.ne_zero (2 : R)", scaled)
        with self.assertRaises(generator.GeneratorError):
            theorems("2*", [])

    def test_direct_rational_evaluation(self):
        program = self.checker.parse("input a b\nconstant c = 3/2\noutput v w\n"
                                     "s = fma(a, b, c)\nt = s - a/2\nv = t / b\nw = 1 / b\n")
        points = values.direct_points(program, 20, random.Random(1))
        self.assertEqual(len(points), 20)
        for (a, b), (v, w) in points:
            self.assertNotEqual(b, 0)
            self.assertEqual(v * b, a * b + Fraction(3, 2) - a / 2)
            self.assertEqual(w * b, 1)
        self.assertEqual(points, values.points_for(self.checker, program, 20, random.Random(1)))

    def test_nonunits(self):
        program = self.checker.parse("input a b\noutput c\nc = a / b\n")
        points = values.direct_points(program, 24, random.Random(2), 4)
        self.assertEqual(len(points), 24)
        for (a, b), (c,) in points:
            self.assertIn(b, (1, 3))
            self.assertEqual(c * b % 4, a)
        program = self.checker.parse("input a\noutput b\nb = a/2\n")
        with self.assertRaisesRegex(ValueError, "not a unit"):
            values.direct_points(program, 1, random.Random(1), 4)

    def test_unused_divisor(self):
        program = self.checker.parse("input a\noutput a\nb = 2*a\nc = 1 / b\n")
        with self.assertRaisesRegex(ValueError, "too few points have invertible divisors"):
            values.direct_points(program, 1, random.Random(1), 2)

    def test_point_characteristic(self):
        program = self.checker.parse("input a\noutput a\n")
        fixed = IDENTITY.replace("[CommRing R]", "[CommRing R] [CharP R 3]")
        for p in (2, 4, True, 0, 3.0):
            with self.subTest(prime=p), self.assertRaises(ValueError):
                values.sample_lines("C000000", fixed, self.checker, program, 2, random.Random(1), prime=p)
        _, expected = values.sample_lines("C000000", fixed, self.checker, program, 2, random.Random(1), prime=3)
        self.assertEqual(len(expected), 2)

    def test_binary_linear_samples(self):
        program = self.checker.parse("input a\ninput b\noutput c\nc = a + b\n")
        lines = values.binary_extension_lines("C000000", program, 16, random.Random(3))
        self.assertEqual(sum(line.startswith("example ") for line in lines), 16)
        self.assertTrue(any("linear_combination" in line for line in lines))
        nonlinear = self.checker.parse("input a\ninput b\noutput c\nc = a * b\n")
        with self.assertRaisesRegex(ValueError, "linear program"):
            values.binary_extension_lines("C000000", nonlinear, 1, random.Random(3))

    def test_systematic_extension(self):
        # The first four symbols are the parity symbols in increasing degree.
        text = """\
input a b c
field GF(2)[x]/(x^3 + x + 1)
constant g = gf(x)
constant u = gf(x + 1)
constant v = gf(x^2)
constant w = gf(x^2 + 1)
constant s = gf(x^2 + x)
constant t = gf(x^2 + x + 1)
output r0 r1 r2 r3 a b c
ua = u * a
wb = w * b
tc = t * c
ga = g * a
sc = s * c
vb = v * b
r0 = ua + wb + tc
r1 = ga + wb + sc
r2 = a + b + c
r3 = ua + vb + sc
"""
        mapping = {"id": "M001393", "name": "Systematic Reed-Solomon encoding",
                   "formalization": {"module": "Catalogue.Maps.ReedSolomonSystematicEncoding",
                                     "declarations": [{"name": "Catalogue.reedSolomonSystematicEncoding"}]}}
        parameters = {"n": 7, "k": 3, "b": 1, "alpha": {"literal": "x"}}
        proof = fields.Proof(self.checker, self.checker.parse(text), mapping, parameters,
                             "C000000", "test.txt", "Test circuit").text()
        self.assertIn("reedSolomonSystematicEncoding 7 3 1 (AdjoinRoot (X ^ 3 + X + 1 : Polynomial (ZMod 2)))",
                      " ".join(proof.split()))
        reader.compare_finite_field(proof, text, self.checker)
        with self.assertRaises(reader.Mismatch):
            reader.compare_finite_field(proof.replace("AdjoinRoot.root (X ^ 3", "AdjoinRoot.root (X ^ 2"), text,
                                        self.checker)


if __name__ == "__main__":
    unittest.main()
