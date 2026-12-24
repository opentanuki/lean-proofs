#!/usr/bin/env python3
"""Generate a checked Lean simplicity certificate for a finite permutation group."""

import argparse
from collections import deque
from itertools import product
from pathlib import Path
import re

from schreier_sims_to_lean import (
    compose,
    inverse,
    lean_list,
    lean_module as schreier_module,
    lean_word,
    read_generators,
    schreier_levels,
)


def enumerate_group(degree, generators):
    identity = tuple(range(degree))

    def evaluate(word):
        value = identity
        for index, positive in word:
            generator = generators[index]
            value = compose(value, generator if positive else inverse(generator))
        return value

    transversals = [
        [identity] + [evaluate(word) for word in words]
        for _, words, _ in schreier_levels(degree, generators)
    ]
    elements = []
    for representatives in product(*transversals):
        value = identity
        for representative in representatives:
            value = compose(value, representative)
        elements.append(value)
    return elements


def conjugate(g, h, g_inv):
    return compose(compose(g, h), g_inv)


def conjugacy_classes(elements):
    labels = {g: i for i, g in enumerate(elements)}
    inverses = [inverse(g) for g in elements]
    representatives = []
    class_of = [-1] * len(elements)
    conjugators = [0] * len(elements)
    for i, representative in enumerate(elements):
        if class_of[i] >= 0:
            continue
        label = len(representatives)
        representatives.append(i)
        for j, (g, g_inv) in enumerate(zip(elements, inverses)):
            target = labels[conjugate(g, representative, g_inv)]
            if class_of[target] < 0:
                class_of[target] = label
                conjugators[target] = j
    return representatives, class_of, conjugators


def normal_generation_words(elements, generators, representatives):
    labels = {g: i for i, g in enumerate(elements)}
    inverses = [inverse(g) for g in elements]
    targets = {labels[g] for g in generators}
    for index in representatives:
        if index == 0:
            yield {}
            continue

        representative = elements[index]
        steps = {}
        for j, (g, g_inv) in enumerate(zip(elements, inverses)):
            c = conjugate(g, representative, g_inv)
            steps.setdefault(c, (j, True))
            steps.setdefault(inverse(c), (j, False))
        parents = {0: None}
        pending = deque([0])
        while pending and not targets <= parents.keys():
            current = pending.popleft()
            for step, witness in steps.items():
                following = labels[compose(elements[current], step)]
                if following not in parents:
                    parents[following] = current, witness
                    pending.append(following)
        if not targets <= parents.keys():
            raise ValueError(f"conjugacy class with representative {index} does not normally generate")

        words = {}
        for target in sorted(targets):
            word = []
            current = target
            while current:
                current, witness = parents[current]
                word.append(witness)
            words[target] = list(reversed(word))
        yield words


def check_class_sizes(order, class_of):
    if order < 2:
        raise ValueError("a simple group must be nontrivial")
    counts = [0] * (max(class_of) + 1)
    for label in class_of:
        counts[label] += 1
    sizes = {counts[0]}
    for size in counts[1:]:
        sizes |= {total + size for total in sizes}
    if any(1 < size < order and order % size == 0 for size in sizes):
        raise ValueError("the class-size criterion is inconclusive for this group")


def lean_module(degree, generators, namespace, class_sizes):
    elements = enumerate_group(degree, generators)
    order = len(elements)
    if order < 2:
        raise ValueError("a simple group must be nontrivial")
    reps, class_of, conjugators = conjugacy_classes(elements)
    if class_sizes:
        check_class_sizes(order, class_of)
    else:
        expressions = list(normal_generation_words(elements, generators, reps))

    yield "import OpenTanuki.GroupTheory.Certificates.Simplicity"
    schreier = list(schreier_module(degree, generators, namespace))
    yield from schreier[:3]
    yield "/-! A finite permutation group with a checked simplicity certificate. -/"
    yield ""
    yield from schreier[3:-1]
    yield f"private def enumeration : PermGroup {degree} generators ≃ Fin {order} :="
    yield "  certificate.enumerate generators checked"
    yield ""
    yield f"private def classes : ConjugacyClassData {order} {len(reps)} where"
    for name, values in [("representative", reps), ("classOf", class_of), ("conjugator", conjugators)]:
        yield f"  {name} := !" + lean_list(map(str, values))
    yield ""
    if class_sizes:
        yield "set_option maxRecDepth 10000 in"
        yield "set_option maxHeartbeats 3000000 in"
        yield "/-- The group is simple by the class-size criterion. -/"
        yield "theorem simple : IsSimpleGroup (PermGroup _ generators) :="
        yield "  classes.soundClassSizes enumeration (by decide +kernel)"
    else:
        yield f"private def simplicity : SimplicityCertificate {order} {len(reps)} where"
        yield "  toConjugacyClassData := classes"
        yield "  expression r target := match r.val, target.val with"
        for r, row in enumerate(expressions):
            for target, word in row.items():
                if word:
                    yield f"    | {r}, {target} => {lean_word(word)}"
        yield "    | _, _ => []"
        yield ""
        yield "set_option maxRecDepth 10000 in"
        yield "set_option maxHeartbeats 3000000 in"
        yield "/-- Every nonidentity conjugacy class normally generates the group. -/"
        yield "theorem simple : IsSimpleGroup (PermGroup _ generators) :="
        yield "  simplicity.soundPermGroup enumeration (by decide +kernel)"
    yield ""
    yield f"end {namespace}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("generators", type=Path, help="JSON object with degree and generators")
    parser.add_argument("--class-sizes", action="store_true", help="use the class-size criterion")
    parser.add_argument("--namespace", default="OpenTanuki.GroupTheory.Certificates.GeneratedSimplicity")
    args = parser.parse_args()
    try:
        if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)*", args.namespace):
            raise ValueError("--namespace must be a dotted Lean identifier")
        degree, generators = read_generators(args.generators)
        print("\n".join(lean_module(degree, generators, args.namespace, args.class_sizes)))
    except (OSError, ValueError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
