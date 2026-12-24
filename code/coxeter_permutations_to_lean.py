#!/usr/bin/env python3
"""Write the Lean data module of the permutation representations of the exceptional Coxeter groups.

    gap -q coxeter_permutations.g        # writes coxeter.json
    python3 coxeter_permutations_to_lean.py coxeter.json \
        ../definitions/Catalogue/Properties/Support/CoxeterGroupsData.lean

For each of W(E_6), W(E_7), W(E_8), W(F_4), W(G_2), W(H_3), W(H_4), the GAP script computes the action
of the presented Coxeter group on the cosets of a maximal parabolic subgroup, and, for the groups
whose rotation subgroup is perfect, words x, y in the generators s_1 s_i of the rotation subgroup
with s_1 s_i = [x, y]. GAP multiplies permutations from left to right, Lean's `Equiv.Perm` from
right to left, with the same one-line notation; a GAP word therefore becomes the reversed Lean word.
"""
import json
import sys


def lean_list(xs):
    return "[" + ", ".join(xs) + "]"


def inverse(p):
    inv = [0] * len(p)
    for i, j in enumerate(p):
        inv[j] = i
    return inv


def lean_word(letters):
    # GAP letter k > 0 is generator k, k < 0 its inverse; reverse for Lean's multiplication.
    return lean_list(f"({abs(k) - 1}, {'true' if k > 0 else 'false'})" for k in reversed(letters))


NAMES = {"E6": ("e6", "W(E_6)"), "E7": ("e7", "W(E_7)"), "E8": ("e8", "W(E_8)"), "F4": ("f4", "W(F_4)"),
         "G2": ("g2", "W(G_2)"), "H3": ("h3", "W(H_3)"), "H4": ("h4", "W(H_4)")}


def main():
    data = json.load(open(sys.argv[1]))
    out = ["import OpenTanuki.GroupTheory.PermGroup", "import Catalogue.Properties.Support.PermCodes",
           "import Mathlib.Data.Fin.VecNotation", "",
           "/-! Permutation representations of the exceptional Coxeter groups `W(E_6)`, `W(E_7)`, "
           "`W(E_8)`, `W(F_4)`,",
           "`W(G_2)`, `W(H_3)`, and `W(H_4)` on the cosets of a maximal parabolic subgroup, computed with GAP, the",
           "computer algebra system for computational group theory (`code/coxeter_permutations.g`), and,",
           "for the groups whose rotation subgroup is perfect, words in the generators `s_1 s_i` of the",
           "rotation subgroup that express each generator as a commutator. The images of the simple",
           "reflections are checked against the Coxeter relations in the property modules. -/", "",
           "namespace Catalogue.Properties.CoxeterGroupsData", "", "open OpenTanuki.GroupTheory Catalogue.Properties", ""]
    for key in ["E6", "E7", "E8", "F4", "G2", "H3", "H4"]:
        d = data[key]
        low, sym = NAMES[key]
        n, gens = d["degree"], d["generators"]
        r = len(gens)
        for i, p in enumerate(gens):
            if n >= 200:
                # One natural number per permutation, eight bits per point, for fast evaluation.
                code = sum(v << (8 * k) for k, v in enumerate(p))
                icode = sum(v << (8 * k) for k, v in enumerate(inverse(p)))
                out.append(f"/-- The image of the simple reflection `s_{i + 1}` of `{sym}` as a permutation of the "
                           f"`{n}` cosets of a maximal parabolic subgroup, stored eight bits per point. -/")
                out.append(f"def {low}s{i} : Equiv.Perm (Fin {n}) :=")
                out.append(f"  PermCodes.ofCode {n} {code}")
                out.append(f"    {icode}")
                out.append("    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)")
                out.append("")
                continue
            if n > 100:
                out.append("set_option maxRecDepth 10000 in")
            out.append(f"/-- The image of the simple reflection `s_{i + 1}` of `{sym}` as a permutation of the "
                       f"`{n}` cosets of a maximal parabolic subgroup, in one-line notation. -/")
            out.append(f"def {low}s{i} : Equiv.Perm (Fin {n}) where")
            out.append("  toFun := !" + lean_list(map(str, p)))
            out.append("  invFun := !" + lean_list(map(str, inverse(p))))
            out.append("  left_inv := by decide +kernel")
            out.append("  right_inv := by decide +kernel")
            out.append("")
        out.append(f"/-- The images of the simple reflections of `{sym}`. -/")
        out.append(f"def {low} : Fin {r} → Equiv.Perm (Fin {n}) := " + "!" + lean_list(f"{low}s{i}" for i in range(r)))
        out.append("")
        if "commutators" in d:
            out.append(f"/-- Words `x, y` in the generators `s_1 s_2, …, s_1 s_{r}` of the rotation subgroup "
                       f"of `{sym}` with `s_1 s_i = [x, y]`, where `[x, y] := xyx⁻¹y⁻¹`. -/")
            out.append(f"def {low}Words : List (List (GroupWord {r - 1} × GroupWord {r - 1})) :=")
            items = [f"[({lean_word(x)}, {lean_word(y)})]" for x, y in d["commutators"]]
            out.append("  " + lean_list(items))
            out.append("")
    out.append("end Catalogue.Properties.CoxeterGroupsData")
    open(sys.argv[2], "w").write("\n".join(out) + "\n")


if __name__ == "__main__":
    main()
