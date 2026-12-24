#!/usr/bin/env python3
"""Compute a Schreier stabilizer chain and emit its Lean certificate."""

import argparse
from collections import deque
import json
from pathlib import Path
import re


def compose(left, right):
    return tuple(left[i] for i in right)


def inverse(permutation):
    result = [0] * len(permutation)
    for i, image in enumerate(permutation):
        result[image] = i
    return tuple(result)


def inverse_word(word):
    return [(i, not positive) for i, positive in reversed(word)]


def concatenate(*words):
    result = []
    for word in words:
        for i, positive in word:
            if result and result[-1] == (i, not positive):
                result.pop()
            else:
                result.append((i, positive))
    return result


def symmetric_generators(strong):
    symmetric = strong.copy()
    for permutation, word in strong.items():
        symmetric.setdefault(inverse(permutation), inverse_word(word))
    return symmetric


def orbit_representatives(base, identity, symmetric):
    representatives = {base: (identity, [])}
    queue = deque([base])
    while queue:
        point = queue.popleft()
        representative, word = representatives[point]
        for generator, letter_word in symmetric.items():
            image = generator[point]
            if image not in representatives:
                representatives[image] = (
                    compose(generator, representative), concatenate(letter_word, word)
                )
                queue.append(image)
    return representatives


def stabilizer_generators(identity, symmetric, representatives):
    result = {}
    for point, (representative, word) in representatives.items():
        for generator, letter_word in symmetric.items():
            image = generator[point]
            other, other_word = representatives[image]
            residual = compose(inverse(other), compose(generator, representative))
            if residual != identity and residual not in result:
                result[residual] = concatenate(inverse_word(other_word), letter_word, word)
    return result


def filter_generators(generators):
    # A pivot fixes every point before its key's first component and sends that point to the second.
    pivots = {}
    retained = {}
    for permutation, word in generators.items():
        while True:
            point = next((i for i, image in enumerate(permutation) if i != image), None)
            if point is None:
                break
            key = point, permutation[point]
            if key not in pivots:
                retained[permutation] = word
                pivots[key] = inverse(permutation), inverse_word(word)
                break
            inverse_pivot, inverse_pivot_word = pivots[key]
            permutation = compose(inverse_pivot, permutation)
            word = concatenate(inverse_pivot_word, word)
    return retained


def schreier_levels(degree, generators):
    identity = tuple(range(degree))
    strong = {p: [(i, True)] for i, p in enumerate(generators) if p != identity}
    while strong:
        base = next(i for i in range(degree) if any(p[i] != i for p in strong))
        symmetric = symmetric_generators(strong)
        representatives = orbit_representatives(base, identity, symmetric)
        strong = filter_generators(stabilizer_generators(identity, symmetric, representatives))
        yield base, [word for point, (_, word) in representatives.items() if point != base], list(strong.values())


def read_generators(path):
    data = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(data, dict) or set(data) != {"degree", "generators"}:
        raise ValueError("expected a JSON object with degree and generators")
    degree, generators = data["degree"], data["generators"]
    if type(degree) is not int or degree < 0:
        raise ValueError("degree must be a nonnegative integer")
    if not isinstance(generators, list):
        raise ValueError("generators must be a list of permutations")
    expected = list(range(degree))
    if any(not isinstance(p, list) or len(p) != degree or
           any(type(x) is not int for x in p) or sorted(p) != expected for p in generators):
        raise ValueError("each generator must contain each point of the specified degree exactly once")
    return degree, [tuple(p) for p in generators]


def lean_list(elements):
    return "[" + ", ".join(elements) + "]"


def lean_word(word):
    return lean_list(f"({i}, {'true' if positive else 'false'})" for i, positive in word)


def lean_module(degree, generators, namespace):
    yield "import OpenTanuki.GroupTheory.Certificates.SchreierSims"
    yield "import Mathlib.Data.Fin.VecNotation"
    yield ""
    yield f"namespace {namespace}"
    yield ""
    yield "open OpenTanuki.GroupTheory"
    yield ""
    for i, permutation in enumerate(generators):
        yield f"private def gen{i} : Equiv.Perm (Fin {degree}) where"
        yield "  toFun := !" + lean_list(map(str, permutation))
        yield "  invFun := !" + lean_list(map(str, inverse(permutation)))
        yield "  left_inv := by decide +kernel"
        yield "  right_inv := by decide +kernel"
        yield ""
    yield "/-- The indexed generators of the permutation group. -/"
    yield f"def generators : List (Equiv.Perm (Fin {degree})) := " + lean_list(
        f"gen{i}" for i in range(len(generators))
    )
    yield ""
    yield "/-- The base, transversal words, and stabilizer generators. -/"
    yield f"def certificate : PermGroup.SchreierCertificate {degree} {len(generators)} :="
    levels = []
    for base, representatives, stabilizer in schreier_levels(degree, generators):
        levels.append(
            "{ basePoint := " + str(base) + ",\n"
            "     representatives := " + lean_list(map(lean_word, representatives)) + ",\n"
            "     stabilizerGenerators := " + lean_list(map(lean_word, stabilizer)) + " }"
        )
    yield "  [" + ",\n   ".join(levels) + "]"
    yield ""
    yield "set_option maxRecDepth 10000 in"
    yield "set_option maxHeartbeats 3000000 in"
    yield "/-- The recorded stabilizer chain passes the Schreier–Sims checks. -/"
    yield "theorem checked : PermGroup.SchreierCertificate.check generators certificate = true := by decide +kernel"
    yield ""
    yield f"end {namespace}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("generators", type=Path, help="JSON object with degree and generators")
    parser.add_argument("--namespace", default="OpenTanuki.GroupTheory.Certificates.GeneratedSchreier",
                        help="namespace for the generated declarations")
    args = parser.parse_args()
    try:
        if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)*", args.namespace):
            raise ValueError("--namespace must be a dotted Lean identifier")
        degree, generators = read_generators(args.generators)
        print("\n".join(lean_module(degree, generators, args.namespace)))
    except (OSError, ValueError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
