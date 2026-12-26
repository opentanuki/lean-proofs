from pathlib import Path
import unittest

import circuit_algebraic
import circuit_field_constants as rule

ROOT = Path(__file__).resolve().parents[1]
DATABASE = ROOT.parent / "database"

# the Reed-Solomon syndromes of a word of length 7 over GF(8) at x, x^2, x^3, x^4, with constants for the powers of x
SYNDROMES = """\
input a0 a1 a2 a3 a4 a5 a6
field GF(2)[x]/(x^3 + x + 1)
constant c010 = gf(x)
constant c011 = gf(x + 1)
constant c100 = gf(x^2)
constant c101 = gf(x^2 + 1)
constant c110 = gf(x^2 + x)
constant c111 = gf(x^2 + x + 1)
output o0 o1 o2 o3
"""


def syndromes():
    # x^e for e from 0 to 6, by name
    powers = ["1", "c010", "c100", "c011", "c110", "c111", "c101"]
    lines = []
    for j in range(4):
        terms = []
        for i in range(7):
            e = ((1 + j) * i) % 7
            if e == 0:
                terms.append(f"a{i}")
            else:
                lines.append(f"m{j}_{i} = {powers[e]} * a{i}")
                terms.append(f"m{j}_{i}")
        lines.append(f"o{j} = " + " + ".join(terms))
    return SYNDROMES + "\n".join(lines) + "\n"


def mapping(identifier, declaration, module):
    return {"id": identifier, "name": "Test map",
            "formalization": {"module": module, "declarations": [{"name": declaration}]}}


@unittest.skipUnless((DATABASE / "tools" / "circuits.py").is_file(), "the database checkout is unavailable")
class FieldRuleTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.checker = circuit_algebraic.load_checker(DATABASE)

    def proof(self, text, values):
        program = self.checker.parse(text)
        return rule.Proof(self.checker, program, mapping("M001394", "Catalogue.reedSolomonSyndromes",
                                                         "Catalogue.Maps.ReedSolomonSyndromes"), values, "C000000",
                          "test.txt", "Test circuit")

    def test_field_arithmetic(self):
        field = rule.Field(self.checker.finite_field(2, "x^3 + x + 1"))
        x = field.element("x")
        self.assertEqual(field.power(x, 7), field.one())
        self.assertEqual(field.mul(x, field.inverse(x)), field.one())
        self.assertEqual(field.lean_modulus(), "X ^ 3 + X + 1")
        self.assertEqual(rule.element_text(field.element("x^2 + 1")), "(gen ^ 2 + 1)")

    def test_syndromes(self):
        text = self.proof(syndromes(), {"n": 7, "k": 3, "b": 1, "alpha": "x"}).text()
        self.assertIn("abbrev F : Type := AdjoinRoot (X ^ 3 + X + 1 : Polynomial (ZMod 2))", text)
        self.assertIn("theorem horder : orderOf gen = 7 := by", text)
        self.assertIn("  let c101 : F := (gen ^ 2 + 1)", text)
        self.assertIn("program x k = reedSolomonSyndromes 7 3 1 F gen horder x k := by", text)

    def test_wrong_circuit(self):
        text = syndromes().replace("o0 = a0", "o0 = a1 + a0", 1).replace("+ m0_1 +", "+", 1)
        with self.assertRaisesRegex(rule.FieldError, "output 0 .* differs"):
            self.proof(text, {"n": 7, "k": 3, "b": 1, "alpha": "x"}).text()

    def test_parameters(self):
        with self.assertRaisesRegex(rule.FieldError, "only for α = x"):
            self.proof(syndromes(), {"n": 7, "k": 3, "b": 1, "alpha": "x + 1"})


if __name__ == "__main__":
    unittest.main()
