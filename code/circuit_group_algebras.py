"""The proof rule of code/circuit_to_lean.py for circuits of the maps of monoid, group, and magma algebras.

The algebra R[M] of a monoid, a group, or a magma M is Mathlib's MonoidAlgebra R M, or the catalogue's MagmaAlgebra
R M, and the catalogue numbers its basis e_g by an enumeration s : Fin N → M of the elements of M. Its maps send basis
elements to basis elements, or to differences of two of them: the product sends e_{s i} and e_{s j} to e_{s i * s j},
the commutator to e_{s i * s j} - e_{s j * s i}, the involution sends e_g to e_{g⁻¹}, the conjugation action sends
e_g and e_h to e_{g h g⁻¹}, and the group commutator map sends them to e_{g⁻¹ h⁻¹ g h}. This module computes the
tables of these operations, such as the index W i j of the product s i * s j, from a model of M that follows its Lean
definition, and writes a proof in three steps:

* the facts that the basis element of index i is e_{s i}, which the catalogue's lemmas give, and that the elements
  s i satisfy the tables, such as s i * s j = s (W i j), which `decide` checks;
* the lemmas of Circuits.Support.GroupAlgebras, which turn coordinate k of the map at the inputs ∑ i, x i • b i into
  a sum over the table: ∑ i, x i * y (D i k) for a product with a left division D, which `decide` checks as well, and
  the sum of the products x i * y j with W i j = k otherwise;
* the evaluation of this sum at each output with `simp` and the comparison with the program with `ring` or
  `linear_combination`, as in the general rule.

The statement is the general rule's: output k of the program is coordinate k of the catalogue's Lean definition of
the map at the inputs ∑ i, x i • b i in the catalogue's basis b, or for a polynomial map the polynomial of index k
evaluated at the input coordinates. A basis indexed by Fin E for an expression E that Lean does not reduce to a
numeral, such as Nat.factorial 3 / 2, is read through its reindexing by finCongr to Fin N, which lists the same
elements, and the polynomials of such a map are evaluated through the same cast of the indices.

A family whose catalogue basis takes an enumeration e : G ≃ Fin N of the group reads the worklist's value
`e: canonical` as Circuits.canonical of circuits/Circuits/Support/Canonical.lean, the elements in increasing order of
their codes, and the field labels GFq as ZMod q for a prime q and as the computable fields Circuits.GF4 and
Circuits.GF8 of that module, which are isomorphic to the catalogue's fields with 4 and 8 elements. The discrete
Fourier transform and its inverse over a prime field GF(q) with a principal root of unity are stated at ZMod q with the
module's theorem `principal`, which `decide` checks.

When an earlier circuit of the same map and parameters has a module of this rule that evaluates the map, the proof of
a new circuit rewrites the map with that circuit's theorem `correct` and compares the two programs.

The script code/circuit_to_lean.py calls module_text for every circuit for which applies holds. Run directly, this
module writes the Lean module of one circuit record:

    python3 code/circuit_group_algebras.py <circuit directory> [--database PATH]
"""

import argparse
import importlib.util
import itertools
import re
from fractions import Fraction
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SUPPORT = "Circuits.Support.GroupAlgebras"
# the comment that marks the modules of this rule, and the one that marks those that evaluate the map
RULE_MARK = "-- the rule of `code/circuit_group_algebras.py` reads the map through its values on basis elements"
EVALUATION_MARK = "-- `decide` checks the facts that evaluate the map at the elements of the basis"
# the simp arguments that evaluate the program's output vector and the table lookups at numerals
CASES = ["Fin.zero_eta", "Fin.mk_one", "Fin.reduceFinMk", "Fin.isValue", "Matrix.cons_val"]
LOOKUP = ["Fin.sum_univ_succ", "Fin.sum_univ_zero", "Matrix.cons_val_zero", "Matrix.cons_val_succ",
          "Matrix.cons_val_one", "Matrix.cons_val", "Fin.isValue", "Fin.succ_zero_eq_one", "Fin.succ_one_eq_two",
          "Fin.reduceSucc"]
# the sums with a condition at each pair, evaluated term by term, beyond which the rule gives up
TABLE_LIMIT = 40000


class RuleError(Exception):
    """A circuit that this rule cannot prove."""


# models of the monoids and magmas -------------------------------------------------------------------------------

def nat_text(text, values):
    """A natural-number expression of a Lean type, with parameter values substituted, in Lean syntax."""
    text = re.sub(r"\b(\w+)\.factorial\b", r"Nat.factorial \1", text)
    for name, value in sorted(values.items(), key=lambda item: -len(item[0])):
        text = re.sub(rf"(?<![\w.']){re.escape(name)}(?![\w'])", str(value), text)
    return text


def literal_value(text):
    """The value of a Lean natural-number expression of numerals, +, *, and ^, which Lean reduces to a numeral when
    it compares types, or None."""
    if not re.fullmatch(r"[\d\s+*^()]+", text):
        return None
    try:
        return int(eval(text.replace("^", "**"), {"__builtins__": {}}))
    except (SyntaxError, ValueError):
        return None


def factorial(n):
    out = 1
    for k in range(2, n + 1):
        out *= k
    return out


class Model:
    """The elements of a monoid or magma in the order of the catalogue's basis, its operation, and the Lean terms
    that name the elements: `element`, a function `Fin N → M`, and the proof that the basis element of index i is
    `MonoidAlgebra.single (element i) 1`."""

    def __init__(self, elements, mul, inv=None, element=None, basis_fact=None, definitions=(), cast=None,
                 support=()):
        self.elements, self.mul, self.inv = elements, mul, inv
        self.index = {e: i for i, e in enumerate(elements)}
        if len(self.index) != len(elements):
            raise RuleError("the model lists an element twice")
        self.element, self.basis_fact = element, basis_fact
        # Lean definitions that the module writes before the theorem, such as an explicit list of elements
        self.definitions = list(definitions)
        # for a basis indexed by an expression E: (E, the proof of E = N)
        self.cast = cast
        self.support = list(support)

    @property
    def size(self):
        return len(self.elements)

    def product(self, a, b):
        return self.index[self.mul(self.elements[a], self.elements[b])]


def zmod(n):
    return lambda a: a % n


def quaternion_model(args, ring, basis):
    n = 2

    def mul(a, b):
        (s, i), (t, j) = a, b
        if s == "a" and t == "a":
            return ("a", (i + j) % (2 * n))
        if s == "a":
            return ("xa", (j - i) % (2 * n))
        if t == "a":
            return ("xa", (i + j) % (2 * n))
        return ("a", (n + j - i) % (2 * n))

    def inv(a):
        s, i = a
        return ("a", (-i) % (2 * n)) if s == "a" else ("xa", (n + i) % (2 * n))

    elements = [("a", 0), ("a", 1), ("xa", 0), ("xa", 3), ("a", 2), ("a", 3), ("xa", 2), ("xa", 1)]
    return Model(elements, mul, inv, "QuaternionGroupAlgebra.element",
                 f"fun i => QuaternionGroupAlgebra.basis_apply {ring} i")


def cyclic_model(args, ring, basis):
    n = int(args[0])
    return Model(list(range(n)), lambda a, b: (a + b) % n, lambda a: (-a) % n,
                 "fun i => Multiplicative.ofAdd i", f"fun i => CyclicGroupAlgebras.basis_apply {n} {ring} i")


def elementary_abelian_model(args, ring, basis):
    n = int(args[0])
    # the numbering of the bit strings is a bijection that turns their sum into the exclusive or of the numbers
    return Model(list(range(2 ** n)), lambda a, b: a ^ b, lambda a: a,
                 f"fun i => Multiplicative.ofAdd ((ElementaryAbelian2GroupAlgebras.index {n}).symm i)",
                 f"fun i => ElementaryAbelian2GroupAlgebras.basis_apply {n} {ring} i")


def dihedral_model(args, ring, basis):
    N = int(args[0])

    def mul(a, b):
        (s, i), (t, j) = a, b
        if s == "r" and t == "r":
            return ("r", (i + j) % N)
        if s == "r":
            return ("sr", (j - i) % N)
        if t == "r":
            return ("sr", (i + j) % N)
        return ("r", (j - i) % N)

    def inv(a):
        s, i = a
        return ("r", (-i) % N) if s == "r" else a

    elements = [("r", t) for t in range(N)] + [("sr", (-t) % N) for t in range(N)]
    return Model(elements, mul, inv, f"DihedralGroupAlgebras.element {N}",
                 f"fun i => DihedralGroupAlgebras.basis_apply {N} {ring} i")


def alternating_model(args, ring, basis):
    n = int(args[0])
    if n < 2:
        raise RuleError("the basis of the alternating group algebra needs n ≥ 2")

    def sign(p):
        return (-1) ** sum(1 for i in range(n) for j in range(i + 1, n) if p[i] > p[j])

    def mul(a, b):
        return tuple(a[b[x]] for x in range(n))

    def inv(a):
        out = [0] * n
        for x in range(n):
            out[a[x]] = x
        return tuple(out)

    elements = sorted(p for p in itertools.permutations(range(n)) if sign(p) == 1)
    size = len(elements)
    expression = f"Nat.factorial {n} / 2"
    proof = "card"
    terms = []
    for p in elements:
        terms.append(f"⟨⟨{vector(p)}, {vector(inv(p))}, by decide, by decide⟩, "
                     f"Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩")
    definitions = [
        f"/-- The alternating group of `{n}` letters has `{size}` elements. -/",
        f"theorem card : {expression} = {size} := by decide +kernel", "",
        f"/-- The even permutations of `{n}` letters in the lexicographic order of their one-line notations, "
        f"each given by its one-line notation and that of its inverse. -/",
        f"def element : Fin {size} → AlternatingGroups {n} :=",
        wrap_items("  ![", terms, "]", 4)]
    witnesses = []
    for a, b in zip(elements, elements[1:]):
        position = next(i for i in range(n) if a[i] != b[i])
        witnesses.append(f"toLex_lt_of_witness {position} (by decide) (by decide)")
    hn = "(by norm_num)"
    fact = [
        f"have hmono : StrictMono fun i : Fin {size} => toLex ⇑(element i : Equiv.Perm (Fin {n})) := by",
        "  refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_",
        "  fin_cases i",
        wrap_items("  exacts [", witnesses, "]", 4, 96),
        "intro i",
        f"rw [Module.Basis.reindex_apply, finCongr_symm, finCongr_apply, AlternatingGroupAlgebras.basis,",
        f"  Module.Basis.reindex_apply, MonoidAlgebra.basis_apply,",
        f"  alternating_order_symm {n} {size} {hn} {proof} element hmono]"]
    return Model(elements, mul, inv, "element", fact, definitions, cast=(expression, proof))


def words(letters, k):
    return [tuple(w) for w in itertools.product(letters, repeat=k)]


def pmul(f, g):
    """The composite f ∘ g of partial maps written as words, as in the catalogue's `pmul`."""
    return tuple(0 if v == 0 else (f[v - 1] if v - 1 < len(f) else 0) for v in g)


def list_monoid_model(family, n, elements, mul, ring, cast=None):
    """A monoid of the catalogue given by a `ListMonoid` with the basis `basisOfLength`, or with the basis
    `ListMonoid.basis` read through a cast of its index type."""
    monoid = f"{family}.monoid {n}"
    if cast is None:
        element = f"fun i => ({monoid}).equivFin.symm (finCongr ({family}.length_elems {n}).symm i)"
        fact = f"by intro i; rw [{family}.basis, ListMonoid.basisOfLength_apply, ListMonoid.basis_apply]"
        return Model(elements, mul, None, element, fact)
    expression, size = cast
    element = f"fun i => ({monoid}).equivFin.symm (Fin.cast card.symm i)"
    definitions = [f"/-- The monoid of the algebra has `{size}` elements. -/",
                   f"theorem card : {expression} = {size} := by decide +kernel"]
    fact = [f"intro i",
            f"rw [Module.Basis.reindex_apply, finCongr_symm, finCongr_apply, {family}.basis, ListMonoid.basis_apply]"]
    return Model(elements, mul, None, element, fact, definitions, cast=(expression, "card"))


def full_transformation_model(args, ring, basis):
    n = int(args[0])
    elements = [w for w in words(range(n + 1), n) if all(v != 0 for v in w)]
    return list_monoid_model("FullTransformationMonoidAlgebras", n, elements, pmul, ring)


def boolean_semilattice_model(args, ring, basis):
    n = int(args[0])
    return list_monoid_model("BooleanUnionSemilatticeAlgebras", n, list(range(2 ** n)), lambda a, b: a | b, ring)


def partial_rotation_model(args, ring, basis):
    n = int(args[0])

    def rotation(f):
        return any(all(f[x] == 0 or f[x] == (x + j) % n + 1 for x in range(n)) for j in range(n))

    elements = [w for w in words(range(n + 1), n) if rotation(w)]
    return list_monoid_model("PartialRotationMonoidAlgebras", n, elements, pmul, ring,
                             cast=(f"(PartialRotationMonoidAlgebras.monoid {n}).elems.length", len(elements)))


def dihedral_quandle_model(args, ring, basis):
    n = int(args[0])
    return Model(list(range(n)), lambda x, y: (2 * y - x) % n, None,
                 f"fun i => (DihedralQuandles.equivFin {n}).symm i",
                 f"by intro i; rw [DihedralQuandleAlgebras.basis, OpenTanuki.Structures.MagmaAlgebra.basis_apply]")


def metacyclic_model(args, ring, basis):
    m, n, r, t = (int(a) for a in args[:4])

    def mul(x, y):
        (i, j), (i2, j2) = x, y
        carry = t if j + j2 >= n else 0
        return ((i + r ** j * i2 + carry) % m, (j + j2) % n)

    def inv(x):
        i, j = x
        if j == 0:
            return ((-i) % m, 0)
        return ((-(r ** (n - j) * (i + t))) % m, n - j)

    elements = [(p % m, p // m) for p in range(m * n)]
    return Model(elements, mul, inv, f"fun i => (MetacyclicGroupAlgebras.order {m} {n} {r} {t}).symm i",
                 f"by intro i; rw [MetacyclicGroupAlgebras.basis, Module.Basis.reindex_apply, "
                 f"MonoidAlgebra.basis_apply]")


def extraspecial_model(args, ring, basis):
    p, n = int(args[0]), int(args[1])
    minus = args[2] == "true"

    def dot(u, v):
        return sum(a * b for a, b in zip(u, v)) % p

    def delta(a, b, a2, b2):
        if not minus or n == 0:
            return 0
        if p == 2:
            return (a[0] * a2[0] + b[0] * b2[0]) % p
        return 1 if a[0] + a2[0] >= p else 0

    def mul(x, y):
        (a, b, c), (a2, b2, c2) = x, y
        return (tuple((u + v) % p for u, v in zip(a, a2)), tuple((u + v) % p for u, v in zip(b, b2)),
                (c + c2 + dot(a, b2) + delta(a, b, a2, b2)) % p)

    def inv(x):
        a, b, c = x
        na, nb = tuple((-u) % p for u in a), tuple((-u) % p for u in b)
        return (na, nb, (-c + dot(a, b) - delta(na, nb, a, b)) % p)

    elements = []
    for digits in itertools.product(range(p), repeat=2 * n + 1):
        elements.append((tuple(digits[:n]), tuple(digits[n:2 * n]), digits[2 * n]))
    m = "true" if minus else "false"
    return Model(elements, mul, inv, f"fun i => (ExtraspecialGroupAlgebras.order {p} {n} {m}).symm i",
                 f"by intro i; rw [ExtraspecialGroupAlgebras.basis, Module.Basis.reindex_apply, "
                 f"MonoidAlgebra.basis_apply]")


class FiniteField:
    """A field of the worklist label GFq: ZMod q for a prime q, or the computable binary fields `Circuits.GF4` and
    `Circuits.GF8` of circuits/Circuits/Support/Canonical.lean, with elements coded by numbers below q."""

    BINARY = {4: (2, 0b111), 8: (3, 0b1011)}

    def __init__(self, q):
        self.q = q
        if q in self.BINARY:
            self.m, self.modulus = self.BINARY[q]
            self.lean = f"Circuits.GF{q}"
        elif q > 1 and all(q % p for p in range(2, int(q ** 0.5) + 1)):
            self.m, self.modulus, self.lean = None, None, f"ZMod {q}"
        else:
            raise RuleError(f"the rule has no computable model of the field with {q} elements")

    def add(self, a, b):
        return a ^ b if self.m else (a + b) % self.q

    def neg(self, a):
        return a if self.m else (-a) % self.q

    def mul(self, a, b):
        if not self.m:
            return a * b % self.q
        out = 0
        for i in range(self.m):
            if b >> i & 1:
                out ^= a << i
        for i in range(2 * self.m - 2, self.m - 1, -1):
            if out >> i & 1:
                out ^= self.modulus << (i - self.m)
        return out

    def inv(self, a):
        return next(b for b in range(1, self.q) if self.mul(a, b) == 1)

    def literal(self, a):
        return f"{self.lean}.ofCode {a}" if self.m else str(a)


def field_of(text):
    """The field of a label GFq, or of a Lean type `ZMod q`, `Circuits.GF4`, or `Circuits.GF8`, or None."""
    text = str(text).strip()
    while text.startswith("(") and text.endswith(")"):
        text = text[1:-1].strip()
    found = re.fullmatch(r"(?:GF|ZMod |Circuits\.GF)(\d+)", text)
    return FiniteField(int(found[1])) if found else None


def matrix_product(F, A, B):
    n = len(A)
    out = []
    for i in range(n):
        row = []
        for j in range(n):
            v = 0
            for k in range(n):
                v = F.add(v, F.mul(A[i][k], B[k][j]))
            row.append(v)
        out.append(tuple(row))
    return tuple(out)


def determinant(F, A):
    n = len(A)
    if n == 1:
        return A[0][0]
    total = 0
    for j in range(n):
        minor = tuple(tuple(A[i][k] for k in range(n) if k != j) for i in range(1, n))
        term = F.mul(A[0][j], determinant(F, minor))
        total = F.add(total, term if j % 2 == 0 else F.neg(term))
    return total


def matrix_inverse(F, A, elements):
    one = tuple(tuple(int(i == j) for j in range(len(A))) for i in range(len(A)))
    return next(B for B in elements if matrix_product(F, A, B) == one)


def matrix_text(F, A):
    return "!![" + "; ".join(", ".join(F.literal(a) for a in row) for row in A) + "]"


def canonical_model(family, group, n, F, ring, units):
    """A group of n × n matrices over F with the canonical enumeration of circuits/Circuits/Support/Canonical.lean:
    its elements in increasing order of their codes, the entries read row by row, so that `card`, the list
    `element`, and the facts that its codes increase are checked by `decide`."""
    every = [tuple(tuple(e[i * n:(i + 1) * n]) for i in range(n)) for e in itertools.product(range(F.q), repeat=n * n)]
    invertible = [A for A in every if determinant(F, A) != 0]
    elements = invertible if units else [A for A in invertible if determinant(F, A) == 1]
    elements.sort(key=lambda A: sum(a * F.q ** (n * n - 1 - k) for k, a in enumerate(x for row in A for x in row)))
    N = len(elements)
    terms = []
    for A in elements:
        if units:
            terms.append(f"⟨{matrix_text(F, A)}, {matrix_text(F, matrix_inverse(F, A, invertible))}, by decide, "
                         f"by decide⟩")
        else:
            terms.append(f"⟨{matrix_text(F, A)}, by decide⟩")
    definitions = [
        f"/-- The group has `{N}` elements. -/",
        f"theorem card : Fintype.card ({group}) = {N} := by decide +kernel", "",
        f"/-- The elements of the group in increasing order of their codes, which read the entries row by row; "
        f"this is the canonical enumeration `Circuits.canonical`. -/",
        f"def element : Fin {N} → {group} :=", wrap_items("  ![", terms, "]", 4)]
    fact = ["have hcodes : ∀ i : Fin " + str(N - 1) + ",",
            "    Circuits.LexCode.code (element i.castSucc) < Circuits.LexCode.code (element i.succ) := by",
            "  decide +kernel",
            "intro i",
            f"rw [{family}.basis, Module.Basis.reindex_apply, MonoidAlgebra.basis_apply,",
            f"  Circuits.canonical_symm_eq _ {N} card element (Circuits.code_strictMono_of_succ _ hcodes)]"]
    model = Model(elements, lambda A, B: matrix_product(F, A, B), lambda A: matrix_inverse(F, A, invertible),
                  "element", fact, definitions)
    model.canonical = True
    return model


def general_linear_model(args, ring, basis):
    F = field_of(args[1])
    n = int(args[0])
    return canonical_model("GeneralLinearGroupAlgebrasOverFiniteFields",
                           f"GeneralLinearGroupsOverFiniteFields {n} ({F.lean})", n, F, ring, True)


def special_linear_model(args, ring, basis):
    F = field_of(args[1])
    n = int(args[0])
    return canonical_model("SpecialLinearGroupAlgebrasOverFiniteFields",
                           f"SpecialLinearGroupsOverFiniteFields {n} ({F.lean})", n, F, ring, False)


FAMILIES = {
    "GeneralLinearGroupAlgebrasOverFiniteFields": general_linear_model,
    "SpecialLinearGroupAlgebrasOverFiniteFields": special_linear_model,
    "ExtraspecialGroupAlgebras": extraspecial_model,
    "FullTransformationMonoidAlgebras": full_transformation_model,
    "BooleanUnionSemilatticeAlgebras": boolean_semilattice_model,
    "PartialRotationMonoidAlgebras": partial_rotation_model,
    "DihedralQuandleAlgebras": dihedral_quandle_model,
    "MetacyclicGroupAlgebras": metacyclic_model,
    "QuaternionGroupAlgebra": quaternion_model,
    "CyclicGroupAlgebras": cyclic_model,
    "ElementaryAbelian2GroupAlgebras": elementary_abelian_model,
    "DihedralGroupAlgebras": dihedral_model,
    "AlternatingGroupAlgebras": alternating_model,
}


# Lean text --------------------------------------------------------------------------------------------------------

def vector(items):
    return "![" + ", ".join(str(v) for v in items) + "]"


def wrap_items(start, items, end, indent, width=100):
    """A bracketed list broken at commas."""
    lines, current = [], start
    for k, item in enumerate(items):
        piece = item + ("," if k < len(items) - 1 else end)
        if len(current) + 1 + len(piece) > width and current.strip() not in ("", start.strip()):
            lines.append(current.rstrip())
            current = " " * indent + piece
        else:
            current += ("" if current.endswith(("[", "![")) else " ") + piece
    lines.append(current)
    return "\n".join(lines)


def table_definition(name, rows, size, doc):
    out = [f"/-- {doc} -/", f"def {name} : Fin {size} → Fin {size} → Fin {size} :="]
    out.append(wrap_items("  ![", [vector(r) for r in rows], "]", 4))
    return out


def vector_definition(name, values, size, doc):
    return [f"/-- {doc} -/", f"def {name} : Fin {size} → Fin {size} :=", wrap_items("  ![", [str(v) for v in values], "]", 4)]


# the forms of the maps --------------------------------------------------------------------------------------------

class Form:
    """The shape of a map's Lean definition: its kind, the catalogue definitions to unfold on the way to it, and the
    lemmas that evaluate it on basis elements."""

    def __init__(self, kind, unfold, lemmas):
        self.kind, self.unfold, self.lemmas = kind, unfold, lemmas


# patterns of definition bodies, whitespace normalized, with the kind of map and the lemmas that apply it to
# MonoidAlgebra.single g 1
PATTERNS = [
    (r"LinearMap\.mul \w+ \(?[^()]*(?:\([^()]*\))?[^()]*\)?", "mul",
     ["LinearMap.mul_apply'", "MonoidAlgebra.single_mul_single", "mul_one"]),
    (r"LinearMap\.mul (\w+) \((.+)\) - \(LinearMap\.mul \1 \(\2\)\)\.flip", "comm",
     ["LinearMap.sub_apply", "LinearMap.flip_apply", "LinearMap.mul_apply'", "MonoidAlgebra.single_mul_single",
      "mul_one"]),
    (r"(?:OpenTanuki\.)?GroupTheory\.commutatorMap", "comm", ["OpenTanuki.GroupTheory.commutatorMap_apply"]),
    (r"(?:OpenTanuki\.)?(?:Structures\.)?MagmaAlgebra\.commutatorMap \w+", "comm",
     ["OpenTanuki.Structures.MagmaAlgebra.commutatorMap_apply", "MonoidAlgebra.single_mul_single", "mul_one"]),
    (r"(?:OpenTanuki\.)?GroupTheory\.invol(?: \(\w+ := [^()]+\))*", "invol", ["OpenTanuki.GroupTheory.invol_apply"]),
    (r"\(MonoidAlgebra\.mapDomainLinearEquiv \w+ \w+ \(Equiv\.inv \w+\)\)\.toLinearMap", "invol",
     ["LinearEquiv.coe_coe", "MonoidAlgebra.mapDomainLinearEquiv_single", "Equiv.inv_apply"]),
    (r"(?:OpenTanuki\.)?GroupTheory\.conjAction", "conj", ["OpenTanuki.GroupTheory.conjAction_apply"]),
    (r"(?:Catalogue\.)?SimpleGroupAlgebras\.groupCommutatorMap .+", "gcomm",
     ["SimpleGroupAlgebras.groupCommutatorMap_single"]),
    (r"diagonalPolynomial \(.+\) \(.+\) \(LinearMap\.mul \w+ \(?.+?\)?\)", "sq",
     ["LinearMap.mul_apply'", "MonoidAlgebra.single_mul_single", "mul_one"]),
    (r"\(.+\)\.mulVecLin ∘ₗ \(.+\)\.equivFun\.toLinearMap", "matvec", []),
    (r"\(.+\)\.equivFun\.symm\.toLinearMap ∘ₗ\s*\(.+\)\.mulVecLin", "vecmat", []),
    (r"(?:OpenTanuki\.)?(?:Hypercomplex\.)?associatorMap \w+ \(.+\)", "assoc",
     ["Hypercomplex.associatorMap_apply", "MonoidAlgebra.single_mul_single", "mul_one"]),
]


# the maps whose Lean definition is the inverse of the generic element: by their body, or by their name
INVERSE_PATTERN = r"inverseRational \(.+\)"
NAMED_FORMS = {"Catalogue.cyclicConvolutionInverse": "cyclic_inverse"}
INVERSES = ("inverse", "cyclic_inverse")


def body_of(source):
    header = re.search(r"\b(?:def|abbrev)\s+[\w.']+", source)
    rest = source[header.end():] if header else source
    return re.sub(r"\s+", " ", re.split(r":=", rest, maxsplit=1)[-1]).strip()


def form_of(c2l, name, depth=0):
    """The form of a definition of the catalogue, following definitions whose body is another one applied to
    arguments."""
    index = c2l.lean_index()
    if name not in index.decls or depth > 4:
        return None
    if name in NAMED_FORMS:
        return Form(NAMED_FORMS[name], [c2l.short(name)], [])
    body = body_of(index.decls[name][1])
    if re.fullmatch(INVERSE_PATTERN, body):
        return Form("inverse", [c2l.short(name)], [])
    for pattern, kind, lemmas in PATTERNS:
        if re.fullmatch(pattern, body):
            return Form(kind, [c2l.short(name)], lemmas)
    head = re.match(r"\(?([\w.']+)", body)
    if head:
        full = index.lookup(head[1], index.decls[name][2], index.decls[name][3])
        if full and full != name:
            inner = form_of(c2l, full, depth + 1)
            if inner:
                return Form(inner.kind, [c2l.short(name), *inner.unfold], inner.lemmas)
    return None


# the matrices of the maps that apply a matrix to the coordinates: for the map's Lean definition, the matrix as a
# function of the parameter values, rows indexed by the output, and the definitions that evaluate its entries


def popcount(n):
    return bin(n).count("1")


MATRICES = {
    "walshHadamardTransform": (
        lambda v: [[(-1) ** popcount(k & j) for j in range(2 ** v["n"])] for k in range(2 ** v["n"])],
        ["OpenTanuki.walshHadamard"]),
    "booleanSemilatticeFourierTransform": (
        lambda v: [[int((j | k) == k) for j in range(2 ** v["n"])] for k in range(2 ** v["n"])],
        ["Matrix.of_apply"]),
    "discreteFourierTransformOfLength2": (
        lambda v: [[1, 1], [1, -1]], ["discreteFourierTransform", "Matrix.of_apply"]),
}


# the values of Lean arguments that the records give in another form, for the map's Lean definition: the sign `+`
# or `-` of an extraspecial group is the Boolean `minus`
EXTRASPECIAL = lambda values: {"minus": values.get("sign") == "-"} if "sign" in values else {}
VALUES = {f"extraspecialPGroupAlgebra{kind}": EXTRASPECIAL
          for kind in ("Multiplication", "Squaring", "Commutator", "Involution", "ConjugationAction",
                       "GroupCommutator")}


# the transforms over a fixed prime field GF(q) with a principal root of unity ω, whose Lean definitions take the
# field, ω, and a proof that ω is principal as arguments
FIELD_TRANSFORMS = {"discreteFourierTransform": "matvec", "inverseDiscreteFourierTransform": "vecmat"}


def prime_field(text):
    """The prime q of the name GFq of a prime field, or None."""
    if isinstance(text, dict) and text.keys() == {"literal"}:
        text = text["literal"]
    found = re.fullmatch(r"GF(\d+)", str(text))
    if not found:
        return None
    q = int(found[1])
    return q if q > 1 and all(q % p for p in range(2, int(q ** 0.5) + 1)) else None


def transform_field(db, mapping, algorithm, record, values):
    """The prime field of a transform, including a domain fixed by the circuit's assumptions."""
    base = mapping["base_ring"]
    named = prime_field(values.get(base))
    domains = {fact["domain"] for source in (algorithm, record) for fact in source.get("assumptions", [])
               if fact.get("parameter") == base and fact.get("predicate") == "equals-domain" and fact.get("domain")}
    if not domains:
        return named, None
    if len(domains) != 1:
        return None, None
    identifier = next(iter(domains))
    domain = db.find("domain", identifier)
    cardinality = domain.get("cardinality")
    if domain.get("type") != "finite-field" or cardinality != domain.get("characteristic"):
        return None, None
    q = prime_field(f"GF{cardinality}")
    if not q or (base in values and named != q):
        return None, None
    return q, identifier


class FieldTransformProof:
    """The module of a circuit for the discrete Fourier transform or its inverse over a fixed prime field GF(q) with
    a principal root of unity ω: the theorem states the map at the field ZMod q, the root ω, and the theorem
    `principal` that ω is a principal root, which `decide` checks."""

    def __init__(self, c2l, db, record, directory, error):
        self.c2l, self.db, self.error = c2l, db, error
        algorithm = db.find("algorithm", record["algorithm"])
        self.mapping = db.find("map", algorithm["map"])
        values = {**(algorithm.get("parameters") or {}), **(record.get("parameters") or {})}
        self.q, domain = transform_field(db, self.mapping, algorithm, record, values)
        if self.q is None:
            raise error(f"{record['id']}: the circuit does not fix a prime field for the transform")
        self.circuit = circuit = c2l.Circuit(db, record, directory, fixed_domain=domain)
        self.key = circuit.key
        if circuit.divides:
            raise error(f"{self.key}: the program of a transform divides")
        decl = c2l.declaration(self.mapping, "the statement")
        self.name = c2l.short(decl["name"])
        self.kind = FIELD_TRANSFORMS[self.name]
        self.n, self.omega = int(values["n"]), int(values["omega"]) % self.q
        q, n, w = self.q, self.n, self.omega
        if pow(w, n, q) != 1 or any(sum(pow(w, j * l, q) for j in range(n)) % q for l in range(1, n)):
            raise error(f"{self.key}: {w} is not a principal {n}-th root of unity modulo {q}")
        self.ring_type = f"ZMod {q}"
        winv = pow(w, -1, q)
        self.ninv = pow(n, -1, q) if self.kind == "vecmat" else None
        if self.kind == "matvec":
            self.matrix = [[pow(w, j * k, q) for j in range(n)] for k in range(n)]
        else:
            self.matrix = [[self.ninv * pow(winv, j * k, q) % q for k in range(n)] for j in range(n)]
        self.winv = winv
        if circuit.sizes != [n, n]:
            raise error(f"{self.key}: the program has the shape {circuit.sizes}, and the transform maps {n} "
                        f"coordinates to {n}")

    def check(self):
        """The program's outputs are the rows of the matrix modulo q."""
        for k, output in enumerate(self.circuit.outputs()):
            value = self.c2l.at_inverses(output, self.circuit.primes)
            if any(len(m) != 1 or c.denominator != 1 for m, c in value.items()):
                raise self.error(f"{self.key}: output {k} is not a linear form with integer coefficients")
            row = [0] * self.n
            for (j,), c in value.items():
                row[j] = int(c) % self.q
            if row != self.matrix[k]:
                raise self.error(f"{self.key}: output {k} of the program is not coordinate {k} of "
                                 f"{self.mapping['id']} modulo {self.q}")

    def text(self):
        c2l, circuit, mapping = self.c2l, self.circuit, self.mapping
        key, q, n, w = self.key, self.q, self.n, self.omega
        if circuit.primes:
            raise self.error(f"{self.key}: the program has a fractional coefficient, which the rule for transforms "
                             f"over GF({q}) does not read")
        self.check()
        F = f"(ZMod {q})"
        application = f"{self.name} {n} {F} {w} principal"
        basis = f"CyclicGroupAlgebras.basis {n} {F}"
        imports = sorted({mapping["formalization"]["module"], "Catalogue.CyclicGroupAlgebras"}) + \
            ["Mathlib.Tactic.ReduceModChar", SUPPORT]
        where = c2l.instance_phrase(circuit.values)
        if self.kind == "matvec":
            compares = (f"compares its outputs with `{application}`, the catalogue's Lean definition of the map at "
                        f"these parameters, at the input with the input coordinates in the basis `{basis}`")
        else:
            compares = (f"compares its outputs with the coordinates of `{application}`, the catalogue's Lean "
                        f"definition of the map at these parameters, in the basis `{basis}`")
        out = c2l.module_header(circuit, imports,
            f"/-! The circuit {key} ({circuit.record['name']}) computes the map {mapping['id']} ({mapping['name']})"
            f"{where} over the field `ZMod {q}` with the principal root of unity `{w}`. The definition `program` "
            f"transcribes the circuit file `{circuit.file_path}` of the catalogue database line by line, and the "
            f"theorem `correct` {compares}. The proof applies the matrix of the map to the input coordinates, "
            f"evaluates its entries at numerals, reduces them modulo {q} with `reduce_mod_char`, and closes each "
            f"output with `ring`.")
        out += [f"namespace Circuits.{key}", "", "open Catalogue", ""]
        out += [f"/-- `{q}` is a prime, so that `ZMod {q}` is a field. -/",
                f"instance factPrime : Fact (Nat.Prime {q}) := ⟨by decide⟩", "",
                f"/-- `{w}` is a principal `{n}`-th root of unity in `ZMod {q}`: its `{n}`-th power is `1`, and the "
                f"sums of its powers `{w}^(j l)` over `j < {n}` vanish for `0 < l < {n}`. -/",
                f"theorem principal : IsPrincipalRoot ({w} : ZMod {q}) {n} :=",
                f"  ⟨by decide, fun l h0 hl => by interval_cases l <;> decide⟩", ""]
        if self.kind == "vecmat":
            out += [f"/-- `{n}` is invertible in `ZMod {q}`, with the inverse `{self.ninv}`. -/",
                    f"instance invertibleLength : Invertible (({n} : ℕ) : ZMod {q}) := ⟨{self.ninv}, by decide, by "
                    f"decide⟩", ""]
        out += circuit.program_lines(False, f"Fin {n} → {circuit.ring}")
        out.append("")
        out.append(RULE_MARK)
        out += ["-- one list of simp arguments serves every output, and not every output needs all of them",
                "set_option linter.unusedSimpArgs false in",
                "-- `simp` and `reduce_mod_char` may close an output before `ring`",
                "set_option linter.unusedTactic false in", "set_option linter.unreachableTactic false in",
                EVALUATION_MARK]
        x = circuit.args[0]
        if self.kind == "matvec":
            out.append(c2l.wrap_doc(
                f"/-- Let `{x}` in `Fin {n} → ZMod {q}` be the coordinates of an element of "
                f"`CyclicGroupAlgebras {n} (ZMod {q})` in the basis `{basis}`. Then output `k` of `program "
                f"{F} {x}` is coordinate `k` of the value of `{application}` at this element. -/"))
            out.append(f"theorem correct ({x} : Fin {n} → ZMod {q}) (k : Fin {n}) :")
            out.append(f"    program {F} {x} k =")
            out.append(f"      {application} (∑ i, {x} i • {basis} i) k := by")
            out.append(c2l.wrap(f"  refine Eq.trans ?_ (mulVecLin_equivFun_sum ({basis}) _ {x} k).symm", 4))
            facts = []
        else:
            out.append(c2l.wrap_doc(
                f"/-- Let `{x}` in `Fin {n} → ZMod {q}` be a vector. Then output `k` of `program {F} {x}` is "
                f"coordinate `k` of `{application} {x}` in the basis `{basis}`. -/"))
            out.append(f"theorem correct ({x} : Fin {n} → ZMod {q}) (k : Fin {n}) :")
            out.append(f"    program {F} {x} k = ({basis}).repr ({application} {x}) k := by")
            out.append(f"  have hmat : ∀ (M : Matrix (Fin {n}) (Fin {n}) (ZMod {q})) (X : Fin {n} → ZMod {q}),")
            out.append(f"      ({basis}).repr ((({basis}).equivFun.symm.toLinearMap ∘ₗ M.mulVecLin) X) k =")
            out.append(f"        ∑ j, M k j * X j := by")
            out.append("    intro M X")
            out.append("    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,")
            out.append("      Module.Basis.equivFun_symm_apply, Module.Basis.repr_sum_self, Matrix.mulVecLin_apply,")
            out.append("      Matrix.mulVec, dotProduct]")
            out.append(f"  have h1 : ⅟(({n} : ℕ) : ZMod {q}) = {self.ninv} := rfl")
            out.append(f"  have h2 : Ring.inverse ({w} : ZMod {q}) = {self.winv} :=")
            out.append(f"    Ring.inverse_unit ⟨{w}, {self.winv}, by decide, by decide⟩")
            out.append(f"  refine Eq.trans ?_ (hmat _ {x}).symm")
            facts = ["h1", "h2"]
        out.append(f"  show program {F} {x} k = ∑ j : Fin {n}, _")
        out.append("  simp only [program]")
        out.append("  fin_cases k")
        out.append(c2l.wrap_list("  all_goals simp only [", CASES, "]", 4))
        if facts:
            # the inverses are rewritten before `simp` writes the cast of the length as a numeral
            out.append(c2l.wrap_list("  all_goals conv_rhs => simp only [", ["Matrix.of_apply", *facts], "]", 4))
        out.append(c2l.wrap_list("  all_goals conv_rhs => simp [", ["Fin.sum_univ_succ", "Matrix.of_apply", *facts],
                                 "]", 4))
        out.append("  all_goals try reduce_mod_char")
        out.append("  all_goals try ring")
        out += ["", f"end Circuits.{key}", ""]
        return "\n".join(out)


# the hook ---------------------------------------------------------------------------------------------------------

def generator(error, db=None):
    """The module of code/circuit_to_lean.py that calls this rule, found from its error class or its database
    class, or loaded from its path when this module runs directly."""
    for name in (getattr(error, "__module__", ""), type(db).__module__ if db is not None else "",
                 "circuit_to_lean", "__main__"):
        module = sys.modules.get(name)
        if module is not None and hasattr(module, "Circuit") and hasattr(module, "general_module"):
            return module
    if "circuit_to_lean" not in sys.modules:
        spec = importlib.util.spec_from_file_location("circuit_to_lean", Path(__file__).with_name("circuit_to_lean.py"))
        sys.modules["circuit_to_lean"] = module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
    return sys.modules["circuit_to_lean"]


def family_of(c2l, mapping, db=None):
    """The family of the algebra of a map, from the head of the type of its first space, from the basis that its
    definition names, or from the Lean type of its object, or None."""
    decl = (mapping.get("formalization") or {}).get("declarations") or []
    if not decl:
        return None
    found = c2l.split_signature(decl[0])
    if found is None:
        return None
    lean_type = found[1]
    for name in FAMILIES:
        if re.search(rf"(?<![\w.]){re.escape(name)}\b", lean_type) or \
                re.search(rf"\(?{re.escape(name)}\.basis\b", decl[0]["source"]):
            return name
    if db is not None:
        for space in [*mapping.get("inputs", []), mapping.get("output", {})]:
            if isinstance(space, dict) and "object" in space:
                try:
                    obj = db.find("object", space["object"])
                except Exception:
                    continue
                names = [c2l.short(d["name"]) for d in (obj.get("formalization") or {}).get("declarations", [])]
                if names and names[0] in FAMILIES:
                    return names[0]
    return None


def circuits_of(db):
    """The database's circuit records, read again when a record disappears while they are read, as when a
    submission running beside this one is rolled back."""
    for _ in range(3):
        try:
            return db.circuits()
        except OSError:
            db.circuit_records = None
    return []


def module_path(key):
    return ROOT / "circuits" / "Circuits" / f"{key}.lean"


def written_here(key):
    path = module_path(key)
    try:
        return path.is_file() and RULE_MARK in path.read_text(encoding="utf-8")
    except OSError:
        return False


def applies(db, record, directory):
    """Whether this rule proves the circuit of a record: its map is one of a monoid, group, or magma algebra of a
    family that the rule models, in a form that it reads, and no other rule has written a module for this circuit or
    for another circuit of the same map at the same parameters."""
    try:
        if record.get("format", "circuit-text") != "circuit-text":
            return False
        algorithm = db.find("algorithm", record["algorithm"])
        mapping = db.find("map", algorithm["map"])
    except Exception:
        return False
    c2l = generator(None, db)
    decl = ((mapping.get("formalization") or {}).get("declarations") or [{}])[0].get("name")
    form = form_of(c2l, decl) if decl else None
    if not decl or family_of(c2l, mapping, db) is None or form is None:
        return False
    values = {**(algorithm.get("parameters") or {}), **(record.get("parameters") or {})}
    if form.kind in ("matvec", "vecmat"):
        name = c2l.short(decl)
        if name in FIELD_TRANSFORMS:
            if transform_field(db, mapping, algorithm, record, values)[0] is None:
                return False
        elif name not in MATRICES:
            return False
    if module_path(record["id"]).is_file():
        return written_here(record["id"])
    for other, _ in circuits_of(db):
        if other["id"] == record["id"] or not module_path(other["id"]).is_file():
            continue
        text = db.record_text("algorithm", other["algorithm"])
        if text is None or not re.search(rf"^map: {re.escape(mapping['id'])}\s*$", text, re.M):
            continue
        found = db.find("algorithm", other["algorithm"])
        if {**(found.get("parameters") or {}), **(other.get("parameters") or {})} == values and \
                not written_here(other["id"]):
            return False
    return True


# the proofs -------------------------------------------------------------------------------------------------------

class TermInstance:
    """The application of a map's Lean definition at the circuit's parameters, for definitions that take arguments
    that the generator's Instance does not write: a field `K : Type` with the worklist label GFq, written as a
    computable field, and an enumeration `e : G ≃ Fin N` with the value `canonical`, written as the canonical
    enumeration with the module's theorem `card`."""

    def __init__(self, c2l, circuit, size, error):
        self.decl = decl = c2l.declaration(circuit.mapping, "the statement")
        found = c2l.split_signature(decl)
        binders, lean_type = found
        base = circuit.mapping["base_ring"]
        stated = {c2l.PARAMETER_NAMES.get(n, n): v for n, v in circuit.values.items()}
        ring = circuit.ring
        self.values, args, self.fields = {}, [], []
        self.cls, self.hypotheses, self.ring_type = "CommRing", [], ring
        for bracket, names, kind in c2l.split_binders(binders):
            if bracket != "(":
                continue
            for name in names:
                if re.fullmatch(r"Type[\s_*u]*", kind) and name == base:
                    value = ring
                elif re.fullmatch(r"Type[\s_*u]*", kind) and field_of(stated.get(name, "")) is not None:
                    F = field_of(stated[name])
                    self.fields.append(F)
                    value = f"({F.lean})"
                elif "≃ Fin" in kind:
                    if stated.get(name, "canonical") != "canonical":
                        raise error(f"{circuit.key}: the enumeration {name} has the value {stated[name]}, and the rule "
                                    f"writes only the canonical enumeration")
                    value = f"(Circuits.canonical _ {size} card)"
                elif kind in ("ℕ", "Bool", "ℤ") and name in stated:
                    value = c2l.lean_value(stated[name])
                else:
                    raise error(f"{circuit.key}: the argument {name} : {kind} of {decl['name']} has no value that the "
                                f"rule can write")
                self.values[name] = value
                args.append(value)
        self.name = c2l.short(decl["name"])
        self.application = " ".join([self.name, *args])
        self.lean_type = c2l.substitute(lean_type, self.values)

    def object_type(self, space, obj):
        raise RuleError("the type of the algebra comes from the basis that the definition names")


def needs_terms(c2l, mapping, values):
    """Whether a map's definition takes a field or an enumeration that the generator's Instance does not write."""
    found = c2l.split_signature(c2l.declaration(mapping, "the statement"))
    if found is None:
        return False
    stated = {c2l.PARAMETER_NAMES.get(n, n): v for n, v in values.items()}
    for bracket, names, kind in c2l.split_binders(found[0]):
        for name in names:
            if bracket == "(" and ("≃ Fin" in kind or re.fullmatch(r"Type[\s_*u]*", kind) and
                                   field_of(stated.get(name, "")) is not None):
                return True
    return False


class Proof:
    """The data of one module of this rule."""

    def __init__(self, c2l, db, record, directory, error):
        self.c2l, self.db, self.error = c2l, db, error
        self.circuit = circuit = c2l.Circuit(db, record, directory)
        self.key, self.mapping = circuit.key, circuit.mapping
        name = c2l.short(c2l.declaration(self.mapping, "the statement")["name"])
        recorded = dict(circuit.values)
        circuit.values.update(VALUES.get(name, lambda v: {})(circuit.values))
        try:
            if needs_terms(c2l, self.mapping, circuit.values):
                self.inst = inst = TermInstance(c2l, circuit, circuit.sizes[0], error)
            else:
                self.inst = inst = c2l.Instance(circuit, c2l.lean_index())
        finally:
            circuit.values.clear()
            circuit.values.update(recorded)
        decl = c2l.declaration(self.mapping, "the statement")
        self.form = form_of(c2l, decl["name"])
        if self.form is not None and (self.form.kind in INVERSES) != bool(circuit.divides):
            raise error(f"{self.key}: the rule for monoid and magma algebras proves programs with divisions for the "
                        f"inverse and programs without divisions for every other map")
        family = family_of(c2l, self.mapping, db)
        if self.form is None or family is None:
            raise error(f"{self.key}: the rule for monoid and magma algebras does not read {decl['name']}")
        self.ring, self.ring_type = circuit.ring, inst.ring_type
        self.fixed = self.ring_type != self.ring
        lean_type = inst.lean_type
        self.polynomial = re.fullmatch(r"Fin (?P<d>.+?) → MvPolynomial \(Fin (?P<n>.+)\) (?P<r>.+)", lean_type)
        self.rational = re.fullmatch(r"Fin (?P<d>.+) → (?:StraightLine\.Division\.)?RatFun (?P<n>.+) (?P<r>\S+)",
                                     lean_type)
        # the type of the algebra and its catalogue basis at the circuit's parameters
        if self.polynomial or self.rational:
            type_text = self.algebra_type(family)
        else:
            spaces = c2l.split_linear(lean_type, self.ring_type)
            if len(spaces) != len(self.mapping["inputs"]) + 1:
                raise error(f"{self.key}: the Lean type {lean_type} has no form of the rule")
            algebra = spaces if self.form.kind != "matvec" else spaces[:-1]
            if len(set(algebra)) != 1:
                raise error(f"{self.key}: the spaces of {self.mapping['id']} are not one algebra")
            if self.form.kind == "matvec" and not re.fullmatch(rf"Fin .+ → {re.escape(self.ring_type)}", spaces[-1]):
                raise error(f"{self.key}: the output of {self.mapping['id']} is not a coordinate space")
            type_text = spaces[0]
        head, args = c2l.application_args(type_text)
        if c2l.short(head) != family:
            raise error(f"{self.key}: the space {type_text} is not an algebra of the family {family}")
        self.type_text = type_text
        self.basis = self.basis_text(family, type_text)
        rt = f"({self.ring_type})" if " " in self.ring_type else self.ring_type
        self.model = FAMILIES[family](args, rt, self.basis)
        self.size = self.model.size
        self.matrix = None
        if self.form.kind == "matvec":
            name = self.c2l.short(decl["name"])
            if name not in MATRICES:
                raise error(f"{self.key}: the rule has no model of the matrix of {decl['name']}")
            stated = {self.c2l.PARAMETER_NAMES.get(n, n): v for n, v in circuit.values.items()}
            self.matrix = MATRICES[name][0](stated)
            self.form.lemmas = MATRICES[name][1]
        # In the two-point partial rotation monoid the enumerated basis length reduces
        # definitionally to seven. The proof below checks every product in that very basis.
        self.partial_inverse = name == "partialRotationMonoidInverse" and args[0] == "2" and self.size == 7
        if self.rational and self.model.cast and not self.partial_inverse:
            raise error(f"{self.key}: the rule reads inverses only in bases indexed by numerals or products and powers "
                        f"of numerals")
        if self.circuit.sizes[:-1] != [self.size] * (len(self.circuit.sizes) - 1) or \
                self.circuit.sizes[-1] != (len(self.matrix) if self.matrix else self.size):
            raise error(f"{self.key}: the program has the shape {self.circuit.sizes}, and the algebra has dimension "
                        f"{self.size}")
        # the expression of the index type of the basis, and the basis in the statement
        expression = self.basis_index(family, args)
        self.expression = expression
        if self.model.cast is None and expression is not None and literal_value(expression) is None:
            raise error(f"{self.key}: the basis is indexed by Fin ({expression}), which the model does not cast")
        if self.model.cast is not None:
            self.statement_basis = f"(({self.basis}).reindex (finCongr {self.model.cast[1]}))"
        else:
            self.statement_basis = f"({self.basis})"
        self.index_type = f"Fin {self.size}" if self.model.cast or expression is None else f"Fin ({expression})"
        self.instances = self.fact_instances(decl)
        for F in getattr(inst, "fields", []):
            if not F.m:
                self.instances.append(f"Fact (Nat.Prime {F.q})")

    def fact_instances(self, decl):
        """The instances `Fact P` that the map's definition takes, at the circuit's parameters, each proved by
        `decide`, with the natural-number parameters written as numerals of type ℕ."""
        found = self.c2l.split_signature(decl)
        stated = {self.c2l.PARAMETER_NAMES.get(n, n): v for n, v in self.circuit.values.items()}
        out = []
        for bracket, _, kind in self.c2l.split_binders(found[0]):
            if bracket != "[" or not kind.startswith("Fact "):
                continue
            text = kind
            for name, value in sorted(stated.items(), key=lambda item: -len(item[0])):
                if isinstance(value, int):
                    text = re.sub(rf"(?<![\w.']){re.escape(name)}(?![\w'])", f"({value} : ℕ)", text)
            if re.search(r"(?<![\w.'])[a-z](?![\w'])", text.removeprefix("Fact ")):
                raise self.error(f"{self.key}: the instance {kind} of {decl['name']} has a parameter without value")
            out.append(text)
        return out

    def instance_lines(self):
        lines = []
        for k, text in enumerate(self.instances):
            prime = re.fullmatch(r"Fact \(Nat\.Prime (\d+)\)", text)
            if prime:
                lines.append(f"/-- `{prime[1]}` is a prime, so that `ZMod {prime[1]}` is a field. -/")
            else:
                lines.append(f"/-- The condition `{text.removeprefix('Fact ')}` on the parameters, which `decide` "
                             f"checks. -/")
            lines.append(f"instance fact{k + 1} : {text} := ⟨by decide⟩")
        return lines + ([""] if lines else [])

    def algebra_type(self, family):
        """The type of the algebra of a polynomial or rational map, from the basis that its definition names, with
        the arguments of the map at the circuit's parameters, or else from its object."""
        c2l, index = self.c2l, self.c2l.lean_index()
        decl = c2l.declaration(self.mapping, "the statement")
        body = body_of(decl["source"])
        found = re.search(rf"\((?:Catalogue\.)?{re.escape(family)}\.basis ([^()]*(?:\([^()]*\)[^()]*)*)\)", body)
        name = f"Catalogue.{family}.basis"
        if found and name in index.decls and f"Catalogue.{family}" in index.decls:
            _, args = c2l.application_args(f"basis {found[1]}")
            signature = c2l.split_signature({"name": name, "source": index.decls[name][1]})
            names = [n for b, ns, _ in c2l.split_binders(signature[0]) if b == "(" for n in ns]
            values = {n: c2l.substitute(a, self.inst.values) for n, a in zip(names, args)}
            main = c2l.split_signature({"name": f"Catalogue.{family}", "source": index.decls[f"Catalogue.{family}"][1]})
            type_names = [n for b, ns, _ in c2l.split_binders(main[0]) if b == "(" for n in ns]
            if all(n in values for n in type_names):
                return " ".join([family, *(f"({values[n]})" if " " in values[n] and not values[n].startswith("(")
                                           else values[n] for n in type_names)])
        objects = [o for o in self.circuit.objects if o]
        if not objects:
            raise self.error(f"{self.key}: {self.mapping['id']} names no object")
        return self.inst.object_type(self.circuit.spaces[0], objects[0])

    def basis_text(self, family, type_text):
        name = f"Catalogue.{family}.basis"
        index = self.c2l.lean_index()
        if name not in index.decls:
            raise self.error(f"{self.key}: the catalogue has no basis {family}.basis")
        decl = {"name": name, "source": index.decls[name][1]}
        head, args = self.c2l.application_args(type_text)
        main = {"name": f"Catalogue.{family}", "source": index.decls[f"Catalogue.{family}"][1]}
        signature = self.c2l.split_signature(main)
        names = [n for b, ns, _ in self.c2l.split_binders(signature[0]) if b == "(" for n in ns] if signature else []
        by_name = dict(zip(names, args))
        found = self.c2l.split_signature(decl)
        out = []
        for bracket, ns, kind in self.c2l.split_binders(found[0]):
            if bracket != "(":
                continue
            for n in ns:
                if n in by_name:
                    out.append(by_name[n])
                elif "≃ Fin" in kind:
                    out.append(f"(Circuits.canonical _ {self.circuit.sizes[0]} card)")
                elif re.search(r"[<≤≠]", kind):
                    out.append("(by norm_num)")
                else:
                    raise self.error(f"{self.key}: the basis {name} takes the argument {n}, which the type does not")
        self.basis_signature = (found, by_name)
        return " ".join([family + ".basis", *out])

    def basis_index(self, family, args):
        found, by_name = self.basis_signature
        size = re.match(r"Basis \(Fin (.+?)\) ", found[1]) or re.match(r"Basis \(Fin (\S+)\) ", found[1])
        if not size:
            return None
        text = nat_text(size[1].strip(), by_name)
        text = re.sub(r"^\((.*)\)$", r"\1", text)
        if re.fullmatch(r"[A-Za-z]\w*", text):
            # the size of an enumeration argument, which the circuit fixes as a numeral
            return None
        return None if re.fullmatch(r"\d+", text) else text

    # tables

    def tables(self):
        """The Lean definitions of the tables, the facts that `decide` checks, and the term of the lemma that gives
        coordinate k, with the sum that it yields at numerals."""
        m, N, kind = self.model, self.size, self.form.kind
        s = m.element
        idx = self.index_type
        defs, facts = [], []
        elems = m.elements
        if kind in ("mul", "sq", "comm", "assoc"):
            W = [[m.product(i, j) for j in range(N)] for i in range(N)]
            defs += table_definition("W", W, N, "The table of the product: `W i j` is the index of the product of "
                                                "the elements of indices `i` and `j`.")
            facts.append(f"  have hW : ∀ i j : {idx}, {app(s, 'i')} * {app(s, 'j')} = {app(s, 'W i j')} := by "
                         f"decide +kernel")
            D = self.division(W)
            if D is not None:
                defs += table_definition("D", D, N, "The left division: `D i k` is the index `j` with `W i j = k`.")
                facts.append(f"  have hD1 : ∀ i j : {idx}, D i (W i j) = j := by decide +kernel")
                facts.append(f"  have hD2 : ∀ i k : {idx}, W i (D i k) = k := by decide +kernel")
            return defs, facts, W, D
        if kind == "invol":
            if m.inv is None:
                raise self.error(f"{self.key}: the model has no inverse")
            S = [m.index[m.inv(elems[i])] for i in range(N)]
            T = [0] * N
            for i, j in enumerate(S):
                T[j] = i
            defs += vector_definition("S", S, N, "The inverses: `S i` is the index of the inverse of the element of "
                                                 "index `i`.")
            defs += vector_definition("T", T, N, "The inverse permutation of `S`.")
            facts.append(f"  have hS : ∀ i : {idx}, ({app(s, 'i')})⁻¹ = {app(s, 'S i')} := by decide +kernel")
            facts.append(f"  have hT1 : ∀ i : {idx}, T (S i) = i := by decide +kernel")
            facts.append(f"  have hT2 : ∀ k : {idx}, S (T k) = k := by decide +kernel")
            return defs, facts, S, T
        if kind == "conj":
            inv = m.inv
            W = [[m.index[m.mul(m.mul(elems[i], elems[j]), inv(elems[i]))] for j in range(N)] for i in range(N)]
            D = [[m.index[m.mul(m.mul(inv(elems[i]), elems[k]), elems[i])] for k in range(N)] for i in range(N)]
            defs += table_definition("W", W, N, "The table of the conjugation: `W i j` is the index of `g h g⁻¹` "
                                                "for the elements `g` and `h` of indices `i` and `j`.")
            defs += table_definition("D", D, N, "The inverse conjugation: `D i k` is the index of `g⁻¹ h g` for "
                                                "the elements `g` and `h` of indices `i` and `k`.")
            facts.append(f"  have hW : ∀ i j : {idx}, {app(s, 'i')} * {app(s, 'j')} * ({app(s, 'i')})⁻¹ = "
                         f"{app(s, 'W i j')} := by decide +kernel")
            facts.append(f"  have hD1 : ∀ i j : {idx}, D i (W i j) = j := by decide +kernel")
            facts.append(f"  have hD2 : ∀ i k : {idx}, W i (D i k) = k := by decide +kernel")
            return defs, facts, W, D
        if kind == "gcomm":
            inv = m.inv
            W = [[m.index[m.mul(m.mul(m.mul(inv(elems[i]), inv(elems[j])), elems[i]), elems[j])]
                  for j in range(N)] for i in range(N)]
            defs += table_definition("W", W, N, "The table of the group commutator: `W i j` is the index of "
                                                "`g⁻¹ h⁻¹ g h` for the elements `g` and `h` of indices `i` and `j`.")
            facts.append(f"  have hW : ∀ i j : {idx}, ({app(s, 'i')})⁻¹ * ({app(s, 'j')})⁻¹ * {app(s, 'i')} * "
                         f"{app(s, 'j')} = {app(s, 'W i j')} := by decide +kernel")
            return defs, facts, W, self.division(W)
        if kind == "matvec":
            return [], [], None, None
        raise self.error(f"{self.key}: the rule has no tables for maps of the kind {kind}")

    def division(self, W):
        N = self.size
        D = [[None] * N for _ in range(N)]
        for i in range(N):
            for j in range(N):
                if D[i][W[i][j]] is not None:
                    return None
                D[i][W[i][j]] = j
        return D

    # coordinates

    def coordinates(self, W, D):
        """The lemma application that gives coordinate k of the map, the sum it yields with numerals, and that sum
        as polynomials in the coordinates, one for each output, {(i, j, ...): coefficient} with input positions."""
        kind, B, N = self.form.kind, self.statement_basis, self.size
        args = self.circuit.args
        hf_unfold = ", ".join(["hb", *self.form.unfold, *self.form.lemmas])
        rows = [[0] * N for _ in range(N)]
        x = args[0]
        y = args[1] if len(args) > 1 else args[0]
        offset = N if len(args) > 1 else 0
        polys = []
        if kind in ("mul", "gcomm", "conj"):
            unfold = hf_unfold + (", hW" if kind != "mul" else ", hW")
            hf = f"(fun i j => by simp only [{unfold}])"
            if D is not None:
                lemma = f"repr_bilinear_div {B} _ W D {hf} hD1 hD2 {x} {y} k"
                rhs = f"∑ i : Fin {N}, {x} i * {y} (D i k)"
                for k in range(N):
                    polys.append(sparse((((i,), (offset + D[i][k],)), 1) for i in range(N)))
            else:
                self.check_table_size(N * N)
                lemma = f"repr_bilinear_table {B} _ W {hf} {x} {y} k"
                rhs = f"∑ i : Fin {N}, ∑ j : Fin {N}, if W i j = k then {x} i * {y} j else 0"
                for k in range(N):
                    polys.append(sparse((((i,), (offset + j,)), 1) for i in range(N) for j in range(N)
                                        if W[i][j] == k))
            return lemma, rhs, polys
        if kind == "sq":
            hf = f"(fun i j => by simp only [hb, {', '.join(self.form.lemmas)}, hW])"
            mul = f"(LinearMap.mul {self.ring_type} _)"
            if D is not None:
                lemma = f"eval_diagonal_div {B} {mul} W D {hf} hD1 hD2 {x} k"
                rhs = f"∑ i : Fin {N}, {x} i * {x} (D i k)"
                for k in range(N):
                    polys.append(sparse((((i,), (D[i][k],)), 1) for i in range(N)))
            else:
                self.check_table_size(N * N)
                lemma = f"eval_diagonal_table {B} {mul} W {hf} {x} k"
                rhs = f"∑ i : Fin {N}, ∑ j : Fin {N}, if W i j = k then {x} i * {x} j else 0"
                for k in range(N):
                    polys.append(sparse((((i,), (j,)), 1) for i in range(N) for j in range(N) if W[i][j] == k))
            if self.model.cast:
                lemma = (f"(eval_diagonalPolynomial_cast ({self.basis}) {mul} {self.model.cast[1]} {x} k).trans "
                         f"({lemma})")
            return lemma, rhs, polys
        if kind == "comm":
            hf = f"(fun i j => by simp only [{hf_unfold}, hW])"
            if D is not None:
                lemma = f"repr_commutator_div {B} _ W D {hf} hD1 hD2 {x} {y} k"
                rhs = f"∑ i : Fin {N}, {x} i * {y} (D i k) - ∑ i : Fin {N}, {y} i * {x} (D i k)"
            else:
                self.check_table_size(2 * N * N)
                lemma = f"repr_commutator_table {B} _ W {hf} {x} {y} k"
                rhs = (f"∑ i : Fin {N}, ∑ j : Fin {N}, ((if W i j = k then {x} i * {y} j else 0) - "
                       f"if W j i = k then {x} i * {y} j else 0)")
            for k in range(N):
                terms = [(((i,), (offset + j,)), 1) for i in range(N) for j in range(N) if W[i][j] == k]
                terms += [(((i,), (offset + j,)), -1) for i in range(N) for j in range(N) if W[j][i] == k]
                polys.append(sparse(terms))
            return lemma, rhs, polys
        if kind == "invol":
            S, T = W, D
            hf = f"(fun i => by simp only [{hf_unfold}, hS])"
            lemma = f"repr_linear_perm {B} _ S T {hf} hT1 hT2 {x} k"
            rhs = f"{x} (T k)"
            for k in range(N):
                polys.append(sparse([(((T[k],),), 1)]))
            return lemma, rhs, polys
        if kind == "assoc":
            z = args[2]
            hf = f"(fun i j l => by simp only [{hf_unfold}, hW])"
            if D is not None:
                lemma = f"repr_associator_div {B} _ W D {hf} hD1 hD2 {x} {y} {z} k"
                rhs = (f"∑ i : Fin {N}, ∑ j : Fin {N}, {x} i * {y} j * {z} (D (W i j) k) - "
                       f"∑ i : Fin {N}, ∑ j : Fin {N}, {x} i * {y} j * {z} (D j (D i k))")
            else:
                self.check_table_size(2 * N ** 3)
                lemma = f"repr_associator_table {B} _ W {hf} {x} {y} {z} k"
                rhs = (f"∑ i : Fin {N}, ∑ j : Fin {N}, ∑ l : Fin {N}, ((if W (W i j) l = k then {x} i * {y} j * "
                       f"{z} l else 0) - if W i (W j l) = k then {x} i * {y} j * {z} l else 0)")
            for k in range(N):
                terms = []
                for i in range(N):
                    for j in range(N):
                        for l in range(N):
                            if W[W[i][j]][l] == k:
                                terms.append((((i,), (N + j,), (2 * N + l,)), 1))
                            if W[i][W[j][l]] == k:
                                terms.append((((i,), (N + j,), (2 * N + l,)), -1))
                polys.append(sparse(terms))
            return lemma, rhs, polys
        if kind == "matvec":
            lemma = f"mulVecLin_equivFun_sum {B} _ {x} k"
            rhs = f"∑ j : Fin {N}, _"
            for row in self.matrix:
                polys.append(sparse((((j,),), c) for j, c in enumerate(row)))
            return lemma, rhs, polys
        raise self.error(f"{self.key}: the rule has no coordinates for maps of the kind {kind}")

    def check_table_size(self, terms):
        if terms * self.size > TABLE_LIMIT:
            raise self.error(f"{self.key}: the map has no left division, and its coordinates have {terms} conditional "
                             f"terms each, which the evaluation term by term does not reach")

    # the module

    def inverse_text(self):
        """The module of a circuit for the inverse, through the rule for rational maps of code/circuit_to_lean.py,
        with the structure constants that the table of the product gives."""
        c2l, circuit, m, N = self.c2l, self.circuit, self.model, self.size
        W = [[m.product(i, j) for j in range(N)] for i in range(N)]
        units = [u for u in range(N) if all(W[u][j] == j and W[j][u] == j for j in range(N))]
        if not units:
            raise self.error(f"{self.key}: the algebra has no identity among its basis elements")
        u = units[0]
        tensor = [[[Fraction(int(W[i][j] == k)) for k in range(N)] for j in range(N)] for i in range(N)]
        identity = [Fraction(int(k == u)) for k in range(N)]
        d, n = literal_value(self.rational["d"]), literal_value(self.rational["n"])
        if self.partial_inverse:
            d = n = N
        if d is None or n is None:
            raise self.error(f"{self.key}: the dimensions of {self.inst.lean_type} are not numerals")
        lookup = ["Matrix.cons_val_zero", "Matrix.cons_val_succ", "Matrix.cons_val", "Fin.isValue", "Fin.reduceSucc"]
        if self.form.kind == "inverse":
            evaluate = ["structure_table", "W", *lookup]
        else:
            evaluate = ["S", "Pi.single_apply", *lookup]
        inverse = {"tensor": tensor, "identity": identity, "unfold": [], "basis": self.basis, "evaluate": evaluate}
        text = c2l.rational_module(circuit, str(d), str(n), self.inst.application, [SUPPORT], inverse)
        lines = text.split("\n")
        insert = [RULE_MARK, ""]
        if self.form.kind == "inverse":
            insert += table_definition("W", W, N, "The table of the product: `W i j` is the index of the product "
                                                  "of the elements of indices `i` and `j`.")
            insert.append("")
            insert += self.structure_lemma()
            insert.append("")
        else:
            S = [[(k - j) % N for j in range(N)] for k in range(N)]
            insert += table_definition("S", S, N, "The differences of the indices: `S k j` is `k - j` modulo the "
                                                  "order of the group.")
            insert.append("")
        at = next(k for k, line in enumerate(lines) if line.startswith("-- one list of lemmas serves every polynomial"))
        lines[at:at] = insert
        if self.form.kind == "cyclic_inverse":
            start = next(k for k, line in enumerate(lines) if line.startswith("  have he : ∀ o,"))
            end = next(k for k in range(start, len(lines)) if lines[k].startswith("  have key :"))
            del lines[start:end]
            out = []
            for line in lines:
                if line.strip() == f"simp only [{self.form.unfold[0]}]":
                    continue
                line = line.replace("refine inverseRational_eq_of_mul _ _ fun o => ?_",
                                    "refine cyclicConvolutionInverse_eq_of_table S (by decide +kernel) _ fun o => ?_")
                line = line.replace("simp only [program, he]", "simp only [program]")
                out.append(line)
            lines = out
        # the polynomials of large programs need more steps and a deeper recursion than the defaults
        out = []
        for line in lines:
            if line.startswith(("theorem nonvanishing", "theorem correct")) and N > 4:
                at = block_start(out)
                options = ["set_option maxRecDepth 20000 in"]
                if line.startswith("theorem nonvanishing"):
                    options.append(f"set_option maxHeartbeats {c2l.HEARTBEATS} in")
                out[at:at] = options
            out.append(line)
        return "\n".join(out)

    def structure_lemma(self):
        m, ring, N = self.model, self.ring, self.size
        if self.partial_inverse:
            return [
                "/-- The table of the partial rotations gives the structure constants. -/",
                f"theorem structure_table ({ring} : Type*) [Field {ring}] (i j k : Fin 7) :",
                f"    OpenTanuki.structureTensor (PartialRotationMonoidAlgebras.basis 2 {ring}) i j k =",
                "      if W i j = k then 1 else 0 := by",
                "  apply structureTensor_table _ W",
                "  intro a b",
                f"  apply ListMonoid.basis_mul_basis (PartialRotationMonoidAlgebras.monoid 2) {ring}",
                "  fin_cases a <;> fin_cases b <;> decide +kernel",
            ]
        B = self.statement_basis
        out = [f"/-- The structure constants of the basis `{display(B)}`: the product of the basis elements of indices "
               f"`i` and `j` is the basis element of index `W i j`. -/",
               self.c2l.header("theorem structure_table", [f"({ring} : Type*)", f"[Field {ring}]", f"(i j k : Fin {N})"],
                               ":"),
               f"    OpenTanuki.structureTensor {B} i j k = if W i j = k then 1 else 0 := by"]
        out.append(self.basis_fact())
        idx = self.index_type
        out.append(f"  have hW : ∀ i j : {idx}, {app(m.element, 'i')} * {app(m.element, 'j')} = "
                   f"{app(m.element, 'W i j')} := by decide +kernel")
        out.append(self.c2l.wrap(f"  exact structureTensor_table _ W (fun i j => by simp only [hb, "
                                 f"MonoidAlgebra.single_mul_single, mul_one, hW]) i j k", 4))
        return out

    def text(self):
        if self.form.kind in INVERSES:
            return self.inverse_text()
        c2l, circuit, mapping, inst = self.c2l, self.circuit, self.mapping, self.inst
        key, ring, N = self.key, self.ring, self.size
        reference = self.reference()
        defs, facts, W, D = self.tables()
        lemma, rhs, polys = self.coordinates(W, D)
        self.check_outputs(polys, reference)
        certificates = circuit.certificates() if reference is None else \
            c2l.reference_certificates(circuit, reference[1])
        imports = sorted({mapping["formalization"]["module"]} |
                         {o["formalization"]["module"] for o in circuit.objects if o}) + [SUPPORT]
        if getattr(self.model, "canonical", False) or getattr(inst, "fields", []):
            imports.append("Circuits.Support.Canonical")
        if any(not F.m for F in getattr(inst, "fields", [])):
            imports.append("Mathlib.Algebra.Field.ZMod")
        if reference:
            imports.append(f"Circuits.{reference[0]}")
        cls = inst.cls
        scope = "field" if cls == "Field" else "commutative ring"
        where = c2l.instance_phrase(circuit.values)
        over = f"over `{self.ring_type}`" if self.fixed else f"over every {scope}{c2l.primes_phrase(circuit.primes)}"
        application = inst.application
        if self.polynomial:
            compares = (f"compares its outputs with `{application}`, the catalogue's Lean definition of the map"
                        f"{' at these parameters' if circuit.values else ''}, evaluated at the input coordinates")
        else:
            reading = (f" in the basis `{display(self.statement_basis)}`" if self.form.kind == "matvec" else
                       f", read in the basis `{display(self.statement_basis)}`")
            compares = (f"compares its outputs with `{application}`, the catalogue's Lean definition of the map"
                        f"{' at these parameters' if circuit.values else ''}, at the inputs with the input "
                        f"coordinates{reading}")
        if reference:
            method = (f"The proof rewrites the map with the theorem `Circuits.{reference[0]}.correct` of the circuit "
                      f"{reference[0]}, which states the same equation for its own program, and compares the two "
                      f"programs: it {circuit.summary(certificates)}")
        elif self.form.kind == "matvec":
            method = (f"The proof writes each coordinate of the map as the matrix of the map applied to the input "
                      f"coordinates with a lemma of `{SUPPORT}`, evaluates the entries of the matrix with `simp` and "
                      f"`decide`, and {circuit.summary(certificates)}")
        else:
            method = (f"The proof writes the basis elements as the elements of the algebra's monoid or magma, checks "
                      f"the tables of its operation with `decide`, reads each coordinate of the map as a sum over "
                      f"these tables with the lemmas of `{SUPPORT}`, and {circuit.summary(certificates)}")
        out = c2l.module_header(circuit, imports,
            f"/-! The circuit {key} ({circuit.record['name']}) computes the map {mapping['id']} ({mapping['name']})"
            f"{where} {over}. The definition `program` transcribes the circuit file `{circuit.file_path}` of the "
            f"catalogue database line by line, and the theorem `correct` {compares}. {method}")
        out += [f"namespace Circuits.{key}", "", "open Catalogue MvPolynomial", ""]
        out += self.instance_lines()
        out += circuit.program_lines(False, f"Fin {N} → {ring}")
        out.append("")
        if reference and getattr(self.model, "canonical", False):
            # the statement names the theorem `card` of the canonical enumeration
            out += self.model.definitions[:2] + [""]
        if not reference:
            for block in [self.model.definitions, defs]:
                for line in block:
                    out.append(line)
                if block:
                    out.append("")
        out.append(RULE_MARK)
        out += circuit.options()
        if not reference and not circuit.heartbeats():
            out.insert(len(out) - len(circuit.options()), "-- the evaluation of the map takes many steps")
            out.insert(len(out) - len(circuit.options()), f"set_option maxHeartbeats {self.heartbeats()} in")
        if not reference:
            out.append(EVALUATION_MARK)
        statement, doc = self.statement()
        out.append(c2l.wrap_doc(doc))
        out += statement
        out += circuit.inverse_haves(certificates)
        if reference:
            args = " ".join([*([] if self.fixed else [ring]), *circuit.args])
            out.append(f"  rw [← Circuits.{reference[0]}.correct {args} k]")
            out.append(f"  simp only [program, Circuits.{reference[0]}.program]")
            out.append("  fin_cases k")
            out.append(c2l.wrap_list("  all_goals simp only [", CASES, "]", 4))
            out += circuit.closings(certificates, tolerant=True)
            out += ["", f"end Circuits.{key}", ""]
            return "\n".join(out)
        if self.form.kind != "matvec":
            out.append(self.basis_fact())
        out += facts
        out.append(c2l.wrap(f"  refine Eq.trans ?_ ({lemma}).symm", 4))
        out.append(c2l.wrap(f"  show program {self.ring_argument()} {' '.join(circuit.args)} k = {rhs}", 4))
        out.append("  simp only [program]")
        out.append("  fin_cases k")
        out.append(c2l.wrap_list("  all_goals simp only [", CASES, "]", 4))
        tables = [n for n in ("W", "D", "S", "T") if any(re.search(rf"^def {n} ", line) for line in defs)]
        conditional = "if " in rhs
        lookup = c2l.unique([*LOOKUP, *tables])
        if self.form.kind == "matvec":
            out.append(c2l.wrap_list("  all_goals conv_rhs => simp +decide [",
                                     ["Fin.sum_univ_succ", *self.form.lemmas], "]", 4))
        elif conditional:
            out.append(c2l.wrap_list("  all_goals conv_rhs => simp +decide only [",
                                     [*lookup, "↓reduceIte", "mul_zero", "add_zero", "zero_add", "sub_zero",
                                      "zero_sub"], "]", 4))
        else:
            out.append(c2l.wrap_list("  all_goals conv_rhs => simp only [", lookup, "]", 4))
        out += circuit.closings(certificates, tolerant=True)
        out += ["", f"end Circuits.{key}", ""]
        return "\n".join(out)

    def heartbeats(self):
        return self.c2l.HEARTBEATS * (10 if self.size >= 16 else 1)

    def ring_argument(self):
        rt = f"({self.ring_type})" if " " in self.ring_type else self.ring_type
        return rt

    def basis_fact(self):
        """The fact that the basis element of index i in the statement's basis is `single (s i) 1`."""
        m = self.model
        statement = (f"  have hb : ∀ i : {self.index_type}, {self.statement_basis} i = "
                     f"MonoidAlgebra.single ({app(m.element, 'i')}) 1")
        if isinstance(m.basis_fact, list):
            return self.c2l.wrap(statement + " := by", 6) + "\n" + "\n".join(
                "    " + line.replace("\n", "\n    ") for line in m.basis_fact)
        return self.c2l.wrap(statement + f" := {m.basis_fact}", 6)

    def statement(self):
        """The theorem's header and target, and its docstring."""
        c2l, circuit, ring, N = self.c2l, self.circuit, self.ring, self.size
        args = circuit.args
        rt = self.ring_argument()
        cls = self.inst.cls
        scope = "field" if cls == "Field" else "commutative ring"
        fixed = self.fixed
        binders = [] if fixed else [*circuit.binders(cls), *(f"[{h}]" for h in self.inst.hypotheses)]
        groups = itertools.groupby(args, key=lambda a: N)
        binders.append(f"({' '.join(args)} : Fin {N} → {self.ring_type if fixed else ring})")
        # the equations of the circuit's input domain, which the proof's certificates use
        binders.extend(circuit.domain_binders())
        binders.append(f"(k : Fin {N})")
        header = c2l.header("theorem correct", binders, ":")
        application = self.inst.application
        circuit.space_types = [self.type_text if o else None for o in circuit.objects]
        circuit.basis_names = [display(self.statement_basis) if o else None for o in circuit.objects]
        lets = circuit.lets_text()
        if fixed:
            lets = lets.replace(f"→ {ring}`", f"→ {self.ring_type}`")
        if self.polynomial:
            if self.model.cast:
                proof = self.model.cast[1]
                point = (f"(fun i => {args[0]} (Fin.cast {proof} i))" if len(args) == 1 else None)
                if point is None:
                    raise self.error(f"{self.key}: the rule casts the indices of polynomial maps of one argument only")
                target = [c2l.wrap(f"    program {rt} {' '.join(args)} k = eval {point} ({application} "
                                   f"(Fin.cast {proof}.symm k)) := by", 6)]
                conclusion = (f"output `k` of `program {rt} {' '.join(args)}` is the polynomial `{application}` of "
                              f"index `k`, through the cast of the indices, evaluated at `{args[0]}`")
            else:
                if len(args) == 1:
                    point, at = args[0], f"`{args[0]}`"
                else:
                    point = "![" + ", ".join(circuit.labels) + "]"
                    at = "the coordinates of " + " followed by those of ".join(f"`{a}`" for a in args)
                target = [c2l.wrap(f"    program {rt} {' '.join(args)} k = eval {point} ({application} k) := by", 6)]
                conclusion = (f"output `k` of `program {rt} {' '.join(args)}` is the polynomial "
                              f"`{application} k` evaluated at {at}")
        else:
            B = self.statement_basis
            inputs = [f"(∑ i, {a} i • {B} i)" for a in args]
            if self.form.kind == "matvec":
                target = [f"    program {rt} {' '.join(args)} k =",
                          f"      {application}" + "".join(f"\n        {i}" for i in inputs) + " k := by"]
            else:
                target = [f"    program {rt} {' '.join(args)} k = {B}.repr",
                          f"      ({application}" + "".join(f"\n        {i}" for i in inputs) + ") k := by"]
            target = [c2l.wrap(line, 8) if len(line) > 100 else line for line in "\n".join(target).split("\n")]
            these = "this input" if len(args) == 1 else "these inputs"
            conclusion = (f"output `k` of `program {rt} {' '.join(args)}` is coordinate `k` of the value of "
                          f"`{application}` at {these}" +
                          ("" if self.form.kind == "matvec" else f", in the basis `{display(B)}`"))
        if fixed:
            intro = f"Let {lets}"
        else:
            hyps = self.inst.hypotheses
            hyp_words = f" with {c2l.listing(hyps)}" if hyps else ""
            intro = f"Let `{ring}` be a {scope}{c2l.primes_phrase(circuit.primes)}{hyp_words}, and let {lets}"
        doc = f"/-- {intro}. Then {conclusion}. -/"
        return [header, *target], doc

    # checks

    def check_outputs(self, polys, reference):
        """The program's outputs are the coordinates that the tables give, so that a wrong table or program is
        reported here rather than in the build."""
        if reference is not None:
            return
        outputs = self.circuit.outputs()
        for k, (output, expected) in enumerate(zip(outputs, polys)):
            value = self.c2l.at_inverses(output, self.circuit.primes)
            target = flatten(expected)
            if {m: v for m, v in value.items() if v} != {m: v for m, v in target.items() if v}:
                raise self.error(f"{self.key}: output {k} of the program is not coordinate {k} of "
                                 f"{self.mapping['id']}")

    def reference(self):
        """An earlier circuit of the same map at the same parameters whose module of this rule evaluates the map,
        and whose denominators divide those of the circuit: its identifier and program, or None."""
        c2l, circuit, db = self.c2l, self.circuit, self.db
        found = []
        for record, directory in circuits_of(db):
            if record["id"] >= circuit.key or record.get("input_domain") or record.get("nonvanishing"):
                continue
            text = db.record_text("algorithm", record["algorithm"])
            if text is None or not re.search(rf"^map: {re.escape(self.mapping['id'])}\s*$", text, re.M):
                continue
            algorithm = db.find("algorithm", record["algorithm"])
            values = {**(algorithm.get("parameters") or {}), **(record.get("parameters") or {})}
            if values != circuit.values:
                continue
            path = module_path(record["id"])
            if not path.is_file():
                continue
            module = path.read_text(encoding="utf-8")
            if RULE_MARK not in module or EVALUATION_MARK not in module:
                continue
            try:
                program = db.checker.parse((directory / record["file"]).read_text(encoding="utf-8"))
            except (OSError, db.checker.CircuitError):
                continue
            if db.checker.divides(program):
                continue
            denominators = db.checker.denominators(program)
            primes = set().union(*map(db.checker.prime_factors, denominators)) if denominators else set()
            if not primes <= set(circuit.primes):
                continue
            found.append((record["id"], program))
        return min(found, key=lambda item: item[0]) if found else None


def app(function, argument):
    """A function applied to an argument, with a lambda reduced."""
    found = re.fullmatch(r"fun (\w+) => (.+)", function)
    if found:
        return re.sub(rf"(?<![\w.']){found[1]}(?![\w'])", f"({argument})" if " " in argument else argument,
                      found[2])
    return f"{function} ({argument})" if " " in argument else f"{function} {argument}"


def display(text):
    """An expression without its outer parentheses, for a code span of a docstring."""
    if text.startswith("(") and text.endswith(")"):
        depth = 0
        for k, c in enumerate(text):
            depth += {"(": 1, ")": -1}.get(c, 0)
            if depth == 0 and k < len(text) - 1:
                return text
        return text[1:-1]
    return text


def block_start(lines):
    """The position of the first line of the docstring and the options that precede a declaration that would follow
    the given lines."""
    at = len(lines)
    if at and lines[at - 1].rstrip().endswith("-/"):
        while at > 0 and not lines[at - 1].startswith("/--"):
            at -= 1
        at -= 1
    while at > 0 and lines[at - 1].startswith(("set_option", "--")):
        at -= 1
    return at


def flatten(poly):
    """A polynomial with monomials given argument by argument as one with sorted tuples of input positions."""
    out = {}
    for m, c in poly.items():
        key = tuple(sorted(sum(m, ())))
        out[key] = out.get(key, 0) + c
    return {m: c for m, c in out.items() if c}


def sparse(terms):
    out = {}
    for m, c in terms:
        out[m] = out.get(m, 0) + c
    return {m: c for m, c in out.items() if c}


def module_text(db, record, directory, error=RuleError):
    """The Lean module of one circuit record of a map of a monoid, group, or magma algebra, with db a database of
    code/circuit_to_lean.py."""
    c2l = generator(error, db)
    try:
        algorithm = db.find("algorithm", record["algorithm"])
        decl = c2l.declaration(db.find("map", algorithm["map"]), "the statement")
        if c2l.short(decl["name"]) in FIELD_TRANSFORMS:
            return FieldTransformProof(c2l, db, record, Path(directory), error).text()
        return Proof(c2l, db, record, Path(directory), error).text()
    except c2l.GeneratorError as failure:
        if isinstance(failure, error):
            raise
        raise error(str(failure)) from None
    except RuleError as failure:
        raise error(str(failure)) from None


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("directory", type=Path, help="the directory of a circuit record, with circuit.yml")
    parser.add_argument("--database", type=Path, default=ROOT.parent / "database",
                        help="a checkout of the catalogue database")
    parser.add_argument("--output", type=Path, help="write the module to this file")
    args = parser.parse_args()
    c2l = generator(None)
    import yaml
    db = c2l.Database(args.database.resolve())
    record = yaml.safe_load((args.directory / "circuit.yml").read_text(encoding="utf-8"))
    try:
        text = module_text(db, record, args.directory, c2l.GeneratorError)
    except c2l.GeneratorError as failure:
        sys.exit(str(failure))
    if args.output:
        args.output.write_text(text, encoding="utf-8")
    else:
        sys.stdout.write(text)


if __name__ == "__main__":
    main()
