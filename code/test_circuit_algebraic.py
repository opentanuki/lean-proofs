from pathlib import Path
import unittest

import circuit_algebraic as rule

ROOT = Path(__file__).resolve().parents[1]
DATABASE = ROOT.parent / "database"

HAAR = """\
input a0 a1 a2 a3
constant r = root(2*r^2 - 1, 0.70710678118654752440)
output o0 o1 o2 o3
o0 = a0/2 + a1/2 + a2/2 + a3/2
o1 = a0/2 + a1/2 - a2/2 - a3/2
m_r_a0 = r * a0
m_r_a1 = r * a1
o2 = m_r_a0 - m_r_a1
m_r_a2 = r * a2
m_r_a3 = r * a3
o3 = m_r_a2 - m_r_a3
"""

COSINES = """\
input a0 a1 a2 a3
constant c1 = root(8*c1^4 - 8*c1^2 + 1, 0.92387953251128675613)
constant c2 = root(c2 - 2*c1^2 + 1, 0.70710678118654752440)
constant c3 = root(c3 - 4*c1^3 + 3*c1, 0.38268343236508977173)
output o0 o1 o2 o3
o0 = a0 + a1 + a2 + a3
m_c1_a0 = c1 * a0
u = c1 * a1
v = c1 * u
w = c1 * v
m_c3_a2 = c3 * a2
m_c1_a3 = c1 * a3
o1 = m_c1_a0 + 4*w - 3*u - m_c3_a2 - m_c1_a3
e = a0 - a1 - a2 + a3
o2 = c2 * e
m_c3_a0 = c3 * a0
m_c1_a2 = c1 * a2
m_c3_a3 = c3 * a3
o3 = m_c3_a0 - u + m_c1_a2 - m_c3_a3
"""


def mapping(identifier, declaration, module):
    return {"id": identifier, "name": "Test map",
            "formalization": {"module": module, "declarations": [{"name": declaration}]}}


@unittest.skipUnless((DATABASE / "tools" / "circuits.py").is_file(), "the database checkout is unavailable")
class AlgebraicRuleTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.checker = rule.load_checker(DATABASE)

    def proof(self, text, identifier, declaration, module, values):
        program = self.checker.parse(text)
        return rule.Proof(self.checker, program, mapping(identifier, declaration, module), values, "C000000",
                          "test.txt", "Test circuit")

    def test_haar(self):
        proof = self.proof(HAAR, "M001274", "Catalogue.haarWaveletTransform", "Catalogue.Maps.HaarWaveletTransform",
                           {"m": 2})
        self.assertEqual(proof.constants["r"][1], "(Real.sqrt 2)⁻¹")
        text = proof.text()
        self.assertIn("  let r : ℝ := (Real.sqrt 2)⁻¹", text)
        self.assertIn("  have ht : 2 * (Real.sqrt 2)⁻¹ ^ 2 = 1 := Circuits.Algebraic.inv_sqrt_two_relation", text)
        self.assertIn("theorem correct (x : Fin 4 → ℝ) (k : Fin 4) :\n    program x k = haarWaveletTransform 2 x k", text)
        self.assertIn("  case «0» => linear_combination (norm := ring_nf)", text)

    def test_cosines_use_the_chain_and_the_relation(self):
        # o1 computes cos(3 pi/8) a1 as (4 c1^3 - 3 c1) a1, which needs the chain fact a3
        proof = self.proof(COSINES, "M001264", "Catalogue.discreteCosineTransformII",
                           "Catalogue.Maps.DiscreteCosineTransformII", {"n": 4})
        self.assertEqual(proof.constants["c3"][1], "Real.cos (3 * Real.pi / 8)")
        module = proof.text()
        self.assertIn("  have a3 : Real.cos (3 * (Real.pi / 8)) = 4 * Real.cos (Real.pi / 8) ^ 3 -", module)
        self.assertIn("Matrix.mulVecLin_apply", module)

    def test_wrong_circuit(self):
        text = HAAR.replace("o3 = m_r_a2 - m_r_a3", "o3 = m_r_a2 + m_r_a3")
        with self.assertRaisesRegex(rule.AlgebraicError, "output 3 .* differs"):
            self.proof(text, "M001274", "Catalogue.haarWaveletTransform", "Catalogue.Maps.HaarWaveletTransform",
                       {"m": 2}).text()

    def test_unknown_constant(self):
        text = HAAR.replace("root(2*r^2 - 1, 0.70710678118654752440)", "root(r^2 - 3, 1.7320508075688772)")
        with self.assertRaisesRegex(rule.AlgebraicError, "none of the real values"):
            self.proof(text, "M001274", "Catalogue.haarWaveletTransform", "Catalogue.Maps.HaarWaveletTransform",
                       {"m": 2})


if __name__ == "__main__":
    unittest.main()
