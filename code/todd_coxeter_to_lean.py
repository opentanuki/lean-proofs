#!/usr/bin/env python3
"""Enumerate left cosets and emit a Lean CosetTable with transition witnesses."""

import argparse
from dataclasses import dataclass
import json
from pathlib import Path
import re

from schreier_sims_to_lean import lean_list, lean_word


def multiply(*words):
    reduced = []
    for word in words:
        for letter in word:
            if reduced and reduced[-1] == -letter:
                reduced.pop()
            else:
                reduced.append(letter)
    return tuple(reduced)


def invert(word):
    return tuple(-letter for letter in reversed(word))


def substitute(word, images):
    return multiply(*(images[letter - 1] if letter > 0 else invert(images[-letter - 1])
                      for letter in word))


@dataclass(frozen=True)
class Witness:
    """The subgroup word and conjugate relators in an equality L = R h N."""

    subgroup: tuple = ()
    subgroup_value: tuple = ()
    relators: tuple = ()


IDENTITY = Witness()


def conjugate(prefix, factors):
    return ((multiply(prefix, word), relator) for word, relator in factors)


def join_factors(first, second):
    result = list(first)
    for word, relator in second:
        if result and result[-1] == (word, -relator):
            result.pop()
        else:
            result.append((word, relator))
    return tuple(result)


def reverse_witness(witness):
    # From L = R h N, obtain R = L h⁻¹ (h N⁻¹ h⁻¹).
    inverted = ((word, -relator) for word, relator in reversed(witness.relators))
    return Witness(invert(witness.subgroup), invert(witness.subgroup_value),
                   tuple(conjugate(witness.subgroup_value, inverted)))


def compose_witnesses(*witnesses):
    result = IDENTITY
    for witness in witnesses:
        # Substitute R = S k M in L = R h N, giving L = S (k h) (h⁻¹ M h) N.
        moved = conjugate(invert(result.subgroup_value), witness.relators)
        result = Witness(multiply(witness.subgroup, result.subgroup),
                         multiply(witness.subgroup_value, result.subgroup_value),
                         join_factors(moved, result.relators))
    return result


@dataclass(frozen=True)
class Edge:
    target: int
    witness: Witness


class CosetEnumeration:
    """A Felsch enumeration with witnesses on table entries and coincidences."""

    def __init__(self, rank, relations, subgroup_generators, max_cosets):
        self.rank = rank
        self.relations = relations
        self.subgroup_generators = subgroup_generators
        self.max_cosets = max_cosets
        self.letters = [sign * i for i in range(1, rank + 1) for sign in (1, -1)]
        self.rows = [{}]
        self.representatives = [()]
        self.parents = [Edge(0, IDENTITY)]

    def set_edge(self, start, letter, target, witness):
        self.rows[start][letter] = Edge(target, witness)
        self.rows[target][-letter] = Edge(start, reverse_witness(witness))

    def define(self, start, letter):
        target = len(self.rows)
        if target >= self.max_cosets:
            raise ValueError(f"coset enumeration exceeded the limit of {self.max_cosets} definitions")
        self.rows.append({})
        self.representatives.append(multiply((letter,), self.representatives[start]))
        self.parents.append(Edge(target, IDENTITY))
        self.set_edge(start, letter, target, IDENTITY)

    def root_and_witness(self, index):
        root = index
        witness = IDENTITY
        while self.parents[root].target != root:
            parent = self.parents[root]
            witness = compose_witnesses(witness, parent.witness)
            root = parent.target
        if root != index:
            self.parents[index] = Edge(root, witness)
        return root, witness

    def link_roots(self, left, right, witness):
        # The least row keeps its representative. In particular, the base remains the empty word.
        if left < right:
            left, right = right, left
            witness = reverse_witness(witness)
        self.parents[left] = Edge(right, witness)

    def normalized_rows(self):
        rows = [{} for _ in self.rows]
        for start, row in enumerate(self.rows):
            source, source_witness = self.root_and_witness(start)
            for letter, edge in row.items():
                target, target_witness = self.root_and_witness(edge.target)
                witness = compose_witnesses(
                    reverse_witness(source_witness), edge.witness, target_witness
                )
                previous = rows[source].get(letter)
                if previous is None:
                    rows[source][letter] = Edge(target, witness)
                elif previous.target != target:
                    self.link_roots(previous.target, target,
                                    compose_witnesses(reverse_witness(previous.witness), witness))
                    return None
        return rows

    def merge(self, left, right, witness):
        self.link_roots(left, right, witness)
        rows = self.normalized_rows()
        while rows is None:
            rows = self.normalized_rows()
        self.rows = rows

    def scan(self, start, target, word, obligation):
        # Left multiplication reads a word from its rightmost letter. Track both ends of the path.
        letters = word[::-1]
        left, right = [], []
        first, last = 0, len(letters) - 1
        while first <= last:
            edge = self.rows[start].get(letters[first])
            if edge is None:
                break
            left.append(edge.witness)
            start = edge.target
            first += 1
        while first <= last:
            edge = self.rows[target].get(-letters[last])
            if edge is None:
                break
            right.append(edge.witness)
            target = edge.target
            last -= 1
        if first < last or (first > last and start == target):
            return False
        witness = compose_witnesses(reverse_witness(compose_witnesses(*left)), obligation, *right)
        if first == last:
            self.set_edge(start, letters[first], target, witness)
        else:
            self.merge(start, target, witness)
        return True

    def active_rows(self):
        return [i for i, parent in enumerate(self.parents) if parent.target == i]

    def deduce(self, active):
        for i, word in enumerate(self.subgroup_generators, 1):
            if self.scan(0, 0, word, Witness((i,), multiply(word))):
                return True
        for row in active:
            for i, word in enumerate(self.relations, 1):
                obligation = Witness(relators=((invert(self.representatives[row]), i),))
                if self.scan(row, row, word, obligation):
                    return True
        return False

    def enumerate(self):
        while True:
            active = self.active_rows()
            if self.deduce(active):
                continue
            missing = next(((row, letter) for row in active for letter in self.letters
                            if letter not in self.rows[row]), None)
            if missing is None:
                self.verify(active)
                return active
            self.define(*missing)

    def follow(self, row, word):
        for letter in reversed(word):
            row = self.rows[row][letter].target
        return row

    def verify(self, active):
        for word in self.subgroup_generators:
            if self.follow(0, word) != 0:
                raise ValueError("subgroup word fails to fix the base")
        for row in active:
            if self.follow(0, self.representatives[row]) != row:
                raise ValueError("representative reaches the wrong row")
            if any(self.follow(row, relation) != row for relation in self.relations):
                raise ValueError("relator fails to fix a row")
            for letter, edge in self.rows[row].items():
                if self.rows[edge.target][-letter].target != row:
                    raise ValueError("inverse columns disagree")
                lhs = multiply(invert(self.representatives[edge.target]), (letter,),
                               self.representatives[row])
                subgroup = substitute(edge.witness.subgroup, self.subgroup_generators)
                factors = (multiply(word, substitute((relator,), self.relations), invert(word))
                           for word, relator in edge.witness.relators)
                if lhs != multiply(subgroup, *factors):
                    raise ValueError("transition fails its free-group witness")


def read_presentation(path):
    data = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(data, dict) or set(data) != {"rank", "relations", "subgroup_generators"}:
        raise ValueError("expected a JSON object with rank, relations, and subgroup_generators")
    rank, relations, subgroup = data["rank"], data["relations"], data["subgroup_generators"]
    if type(rank) is not int or rank < 0:
        raise ValueError("rank must be a nonnegative integer")
    for family in (relations, subgroup):
        if not isinstance(family, list) or any(
                not isinstance(word, list) or
                any(type(letter) is not int or not 1 <= abs(letter) <= rank for letter in word)
                for word in family):
            raise ValueError("each word must be a list of signed one-based generator indices")
    return rank, list(map(tuple, relations)), list(map(tuple, subgroup))


def lean_signed_word(word):
    return lean_word((abs(letter) - 1, letter > 0) for letter in word)


def lean_factors(factors):
    return lean_list(f"({lean_signed_word(word)}, {abs(relator) - 1}, "
                     f"{'true' if relator > 0 else 'false'})" for word, relator in factors)


def lean_vector(values):
    return "!" + lean_list(values)


def lean_transition_table(enumeration, active, positive, field):
    sign = 1 if positive else -1
    columns = []
    for letter in range(1, enumeration.rank + 1):
        witnesses = [enumeration.rows[row][sign * letter].witness for row in active]
        columns.append(lean_vector(field(witness) for witness in witnesses))
    return "![" + ",\n    ".join(columns) + "]"


def lean_module(enumeration, namespace):
    active = enumeration.enumerate()
    rank, size = enumeration.rank, len(active)
    labels = {row: i for i, row in enumerate(active)}
    yield "import OpenTanuki.GroupTheory.Certificates.CosetTable"
    yield "import Mathlib.Data.Fin.VecNotation"
    yield ""
    yield "/-! A finite coset action and free-group witnesses for its transitions."
    yield "The checked certificate gives the index of the specified subgroup. -/"
    yield ""
    yield f"namespace {namespace}"
    yield ""
    yield "open OpenTanuki.GroupTheory"
    yield ""
    for a in range(rank):
        yield "set_option maxRecDepth 10000 in"
        yield f"private def image{a} : Equiv.Perm (Fin {size}) where"
        for field, letter in (("toFun", a + 1), ("invFun", -a - 1)):
            values = (str(labels[enumeration.rows[row][letter].target]) for row in active)
            yield f"  {field} := " + lean_vector(values)
        yield "  left_inv := by decide +kernel"
        yield "  right_inv := by decide +kernel"
        yield ""
    yield "/-- The relators of the presentation. -/"
    yield f"def relations : List (GroupWord {rank}) := " + lean_list(
        map(lean_signed_word, enumeration.relations))
    yield ""
    yield "/-- The words generating the subgroup. -/"
    yield f"def subgroupGenerators : List (GroupWord {rank}) := " + lean_list(
        map(lean_signed_word, enumeration.subgroup_generators))
    yield ""
    subgroup_type = f"GroupWord {len(enumeration.subgroup_generators)}"
    proof_type = f"List (GroupWord {rank} × Fin {len(enumeration.relations)} × Bool)"
    for name, output, field in (("subgroupWords", subgroup_type, lambda w: lean_signed_word(w.subgroup)),
                                ("derivations", proof_type, lambda w: lean_factors(w.relators))):
        for prefix, sign in (("positive", True), ("negative", False)):
            yield "set_option maxRecDepth 10000 in"
            yield f"private def {prefix}_{name} : Fin {rank} → Fin {size} → {output} :="
            yield "  " + lean_transition_table(enumeration, active, sign, field)
            yield ""
    yield "set_option maxRecDepth 10000 in"
    yield "/-- The coset action, representatives, and transition witnesses. -/"
    yield f"def certificate : CosetTable {rank} {size} relations subgroupGenerators where"
    yield "  base := 0"
    yield "  images := " + lean_vector(f"image{a}" for a in range(rank))
    yield "  representative := " + lean_vector(
        lean_signed_word(enumeration.representatives[row]) for row in active)
    yield "  subgroupWord a b := if b then positive_subgroupWords a else negative_subgroupWords a"
    yield "  derivation a b := if b then positive_derivations a else negative_derivations a"
    yield ""
    yield "set_option maxRecDepth 10000 in"
    yield "set_option maxHeartbeats 5000000 in"
    yield "/-- Every listed transition is checked in the free group. -/"
    yield "theorem checked : certificate.check = true := by decide +kernel"
    yield ""
    yield "/-- The resulting index of the specified subgroup in the presented group. -/"
    yield f"theorem subgroup_index : (CosetTable.subgroup relations subgroupGenerators).index = {size} :="
    yield "  certificate.index_eq checked"
    yield ""
    yield f"end {namespace}"


def main():
    parser = argparse.ArgumentParser(
        description=__doc__,
        epilog="Encode words as lists of signed one-based generator indices. Use [] for the identity.",
    )
    parser.add_argument("presentation", type=Path,
                        help="JSON object with rank, relations, and subgroup_generators")
    parser.add_argument("--max-cosets", type=int, default=1000,
                        help="maximum number of coset definitions, including the base")
    parser.add_argument("--namespace", default="OpenTanuki.GroupTheory.Certificates.GeneratedCosets",
                        help="namespace for the generated declarations")
    args = parser.parse_args()
    try:
        if args.max_cosets < 1:
            raise ValueError("--max-cosets must be positive")
        if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)*", args.namespace):
            raise ValueError("--namespace must be a dotted Lean identifier")
        rank, relations, subgroup = read_presentation(args.presentation)
        enumeration = CosetEnumeration(rank, relations, subgroup, args.max_cosets)
        print("\n".join(lean_module(enumeration, args.namespace)))
    except (ValueError, OSError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
