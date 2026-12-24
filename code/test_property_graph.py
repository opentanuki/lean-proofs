from pathlib import Path
import subprocess
import sys
import unittest

from property_graph import statement


class PropertyGraphTests(unittest.TestCase):
    def test_regenerates_cayley_dickson_pilot(self):
        code = Path(__file__).resolve().parent
        pilot = code / "fixtures" / "cayley-dickson-properties"
        regenerated = subprocess.check_output([
            sys.executable, "-B", str(code / "property_graph.py"), str(pilot.with_suffix(".yml")),
        ])
        self.assertEqual(regenerated, pilot.with_suffix(".json").read_bytes())

    def test_sat_certificate_replaces_witness(self):
        certificate = {"formula": "Test.formula", "dimacs": "test.cnf", "format": "lrat",
                       "proof": "test.lrat"}
        node = {"id": "no-injection", "title": "Pigeonhole principle",
                "informal": "Let the formula encode three objects in two boxes. Then it is unsatisfiable.",
                "statement": "Test.unsat", "certificate": certificate}
        self.assertEqual(statement(node, "node", None, None)["certificate"], certificate)
        with self.assertRaisesRegex(ValueError, "both a witness and a certificate"):
            statement({**node, "witness": "Test.proof"}, "node", None, None)


if __name__ == "__main__":
    unittest.main()
