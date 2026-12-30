#!/usr/bin/env python3
"""Write the Lean proofs that the circuits of the catalogue compute their maps.

A circuit of the catalogue database is a record circuits/<slug>/circuit.yml whose straight-line
program is a text file beside it, in the circuit-text format of the database guide. For each circuit
this script writes the module circuits/Circuits/<ID>.lean of the Lean library Circuits, which holds

* `program`, the program transcribed line by line as a function of the input coordinate vectors. A
  program without divisions is defined over every commutative ring `R`, and a program with
  divisions over every field. A coefficient or a constant p/q is p times the inverses `⅟p` of the
  prime factors of q, so that each prime dividing a denominator adds a hypothesis
  `[Invertible (p : R)]`;
* `correct`, the theorem that output k of the program is coordinate k of the catalogue's Lean map
  at the input coordinates, under the equations of the record's input domain if it has one;
* for a program with divisions, `nonvanishing`, the theorem that the polynomials of the record's
  nonvanishing hypothesis are nonzero at the generic point, and `divisors`, `divisors_eq`, and
  `divisors_ne_zero`, which list the divisor of each division and show at every point of every field
  that it is a constant times a product of powers of these polynomials, and so nonzero wherever
  they are.

The statement of `correct` follows the Lean type of the map:

* a multilinear map `A₁ →ₗ[R] ... →ₗ[R] P` between objects of the catalogue and coordinate spaces
  `Fin d → R` is applied to the elements `∑ i, x i • b i` of the bases `b` of the inputs, and its
  value is read in the basis of the output;
* a polynomial map `Fin d → MvPolynomial (Fin n) R` is evaluated at the input coordinates, listed
  argument after argument;
* a rational map `Fin d → RatFun n F` over a field `F` is compared with the program at the generic
  point, the variables of the field of rational functions.

Each proof unfolds the map with `simp`, splits the outputs with `fin_cases`, and closes each output
with `ring` or `linear_combination`. The support module Circuits.Support.Hypercomplex writes the
elements, products, and coordinates of the hypercomplex algebras explicitly, and the table ALGEBRAS
lists its lemmas for the Lean type of each object. The coefficients of `linear_combination`, which
the script computes, are multiples of three kinds of identities:

* `p * ⅟p = 1` for each prime p of a denominator;
* the equations of the input domain. Their multiples need the map's polynomials, which the script
  reads from the program when the map is homogeneous and the domain is one equation `q = c` with
  `q` homogeneous: raising each term of the program to the map's degree by powers of `q / c` gives
  the map;
* `P * P⁻¹ = 1` for each divisor `P` of a program, each nonvanishing polynomial, and each
  denominator of an output. The map's coordinate is the output's numerator times the inverse of its
  denominator, or times inverses of the nonvanishing polynomials, and each output tries both forms.

Lean checks every certificate, so that a wrong guess makes the build fail rather than prove
anything false.

The rules above serve the maps of the modules in DEDICATED_MODULES without parameters. Every other
map goes through the general rule, which states the theorem in the same forms at the parameter
values that the circuit record fixes, such as `cliffordProduct 0 2 R`. Its proof unfolds every
definition of the catalogue that the map and its objects use and evaluates the structure constants
with `simp` and `decide`. The support module Circuits.Support.General supplies the lemmas for the
Lean type of each object:

* an algebra `StructAlg R T` reads its products through the structure tensor `T`;
* in any other algebra with a basis, the coordinates of a product are a bilinear form in the
  coordinates of the factors whose coefficients are the structure constants, and a further lemma
  evaluates these constants for monoid algebras and for quotients `R[X]/(g)`. For a quotient, the
  proof first states the coordinates of the classes of `X^n`, which the script computes from the
  remainders of `X^n` modulo `g` and Lean checks by divisibility;
* an inverse `inverseRational b` is the vector of rational functions whose product with the generic
  element is the identity. The script reads the structure constants from a circuit for the
  object's multiplication, and Lean checks that the program's outputs satisfy this equation.

When an earlier circuit of the same map and parameters has a module of the general rule, the
proof of a new circuit rewrites the map with that circuit's theorem `correct` and compares the two
programs, so that the map is evaluated only once.

The map, its objects, and their bases are the declarations named in the `formalization` fields of
the map and object records, so that the theorem is stated for the catalogue's own definitions. The
programs are read by tools/circuits.py of the database checkout, the parser that its linter uses.
The script also writes the root module circuits/Circuits.lean, which imports every module of the
library, and rerunning it on an unchanged database leaves every file as it is. With --check it
writes nothing and fails when a circuit has no module, when a module differs from what the script
would write, or when a module belongs to no circuit.

    python3 code/circuit_to_lean.py                    # the database checkout beside this one
    python3 code/circuit_to_lean.py --database PATH
    python3 code/circuit_to_lean.py --check

A circuit record cites its module in an evidence entry with the role formalization, whose citation
names this repository's reference, the path circuits/Circuits/<ID>.lean, and the declaration
Circuits.<ID>.correct.
"""

import argparse
import ast
import importlib.util
import itertools
import math
import re
import sys
from fractions import Fraction
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parents[1]
LIBRARY = ROOT / "circuits"
SIGNATURE = "This file is generated by `code/circuit_to_lean.py`"
CIRCUIT_MODULE = re.compile(r"C\d{6}")
WIDTH = 100
# names of the circuit-text format that Lean reserves, written as «name» in the modules
KEYWORDS = frozenset("""
    abbrev at attribute axiom break by calc catch class continue decreasing_by def deriving do elab
    else end example exists export extends finally for forall from fun have if import in include
    inductive infix infixl infixr initialize instance lemma let local macro match mutual namespace
    noncomputable nofun nomatch notation omit opaque open partial postfix prefix private protected
    rec return scoped section set_option show sorry structure suffices syntax termination_by then
    theorem this try universe unless unsafe using variable where with Prop Sort Type alias nonrec
    builtin_initialize declare_syntax_cat elab_rules macro_rules module prelude meta extern
    implemented_by register_simp_attr irreducible_def mut obtain rcases rintro to generalizing says only
    hiding renaming""".split())
COUNTS = {1: "an element", 2: "two elements", 3: "three elements", 4: "four elements"}
# the lemmas that unfold the catalogue's helpers for vectors, matrices, linear maps, and the coordinates of
# products, applied with `simp only` before the evaluation with `simp`
UNFOLD = ["OpenTanuki.vecOfMatrix", "finProdFinEquiv_symm_apply", "eval_diagonalPolynomial_sum", "LinearMap.mul_apply'",
          "LinearMap.sub_apply", "LinearMap.add_apply", "LinearMap.neg_apply", "LinearMap.flip_apply",
          "LinearMap.compl₁₂_apply", "LinearMap.compr₂_apply", "LinearMap.restrictScalars_apply", "LinearMap.coe_comp",
          "Function.comp_apply", "LinearMap.coe_mk", "AddHom.coe_mk", "Hypercomplex.associatorMap_apply",
          "Hypercomplex.quaternionMap", "Hypercomplex.structAlgLinear_apply", "Hypercomplex.diagonalMap_repr",
          "Hypercomplex.diagonalMap_structAlg_apply", "map_sub", "map_add", "map_neg", "Finsupp.coe_sub",
          "Finsupp.coe_add", "Finsupp.coe_neg", "Pi.sub_apply", "Pi.add_apply", "Pi.neg_apply", "StructAlg.sub_apply",
          "StructAlg.add_apply", "StructAlg.neg_apply", "basisAddition"]
EVALUATE = ["Fin.divNat", "Fin.modNat", "Fin.sum_univ_succ", "diagonalPolynomial", "OpenTanuki.bilinearTensor",
            "Fin.castAdd", "Fin.natAdd"]
SUPPORT = "Circuits.Support.Hypercomplex"
# maps of the catalogue that the proofs read through coordinate lemmas of the support module rather than unfold
READ_BY_LEMMAS = frozenset({"complexConjugation", "dualNumberConjugation"})
STRUCT_ALG = ["structAlg_sum_smul_basis", "StructAlg.basis_repr", "structAlg_equivFun_symm_apply_apply"]
# for the Lean type of each object whose elements the proofs write in coordinates: the support module, the lemmas
# that write elements, products, and coordinates explicitly, and the lemmas that evaluate them
ALGEBRAS = {
    "Quaternions": (SUPPORT, ["quaternion_sum_smul_basis", "quaternion_repr"], []),
    "Biquaternions": (SUPPORT,
                      ["biquaternion_sum_smul_basis", "biquaternion_repr"],
                      ["complexOf_mul", "complexOf_add", "complexOf_sub", "complexOf_neg", "complex_repr",
                       "complexConjugation_complexOf"]),
    "DualQuaternions": (SUPPORT,
                        ["dualQuaternion_sum_smul_basis", "dualQuaternion_repr"],
                        ["dualOf_mul", "dualOf_add", "dualOf_sub", "dualOf_neg", "dual_repr",
                         "dualNumberConjugation_dualOf"]),
    "Octonions": (SUPPORT,
                  ["Octonions.basis", "CayleyDicksonAlgebras.basis", *STRUCT_ALG, "octonion_mul_apply"], []),
    "BicomplexNumbers": (SUPPORT,
                         ["BicomplexNumbers.basis", "MulticomplexNumbers.basis", *STRUCT_ALG, "bicomplex_mul_apply"],
                         []),
    "Pentarnions": (SUPPORT, ["Pentarnions.basis", *STRUCT_ALG, "pentarnion_mul_apply"], []),
}
# the lemmas that move a ring homomorphism inside a polynomial expression
RING_HOM = ["map_add", "map_sub", "map_neg", "map_mul", "map_pow", "map_ofNat", "map_one", "map_zero"]
# the limit on the heartbeats of a theorem whose certificates or outputs are long, and the size of the expanded
# outputs above which a theorem receives it
HEARTBEATS = 2000000
LONG = 20000
# a Lean expression for a natural number in the type of a map, such as 3 * 3 or 4 + 3
NAT = r"(?:\d+|\([\d\s+*^]+\))"


class GeneratorError(Exception):
    """A circuit, or a record it depends on, that the script cannot turn into a Lean proof."""


def load_checker(database):
    """The circuit parser of the database checkout, loaded from its path so that there is one parser."""
    path = database / "tools" / "circuits.py"
    if not path.is_file():
        raise GeneratorError(f"{database} has no tools/circuits.py, the parser of the circuit-text format")
    spec = importlib.util.spec_from_file_location("database_circuits", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


class Database:
    """The records of a database checkout, read when they are first needed.

    A caller that keeps an index of the checkout may pass it as `record_source`, an object with the methods
    `texts(kind)`, `text(kind, key)`, `record(kind, key)`, `circuit_records()`, and `circuits_of_maps(map_ids)`, which
    answer as the methods of this class do without one. One circuit then reads only the records that its proof uses
    instead of every record of every kind it touches."""

    def __init__(self, root, record_source=None):
        self.root = root
        self.checker = load_checker(root)
        self.texts = {}
        self.index = None
        self.record_source = record_source

    def find(self, kind, key):
        """A record by identifier, stored as <id>.yml or as <kind>.yml in its own directory."""
        if self.record_source is not None:
            record = self.record_source.record(kind, key)
            if record is None:
                raise GeneratorError(f"the database has no {kind} {key}")
            return record
        text = self.record_text(kind, key)
        if text is None:
            raise GeneratorError(f"the database has no {kind} {key}")
        return yaml.load(text, Loader=getattr(yaml, "CSafeLoader", yaml.SafeLoader))

    def record_text(self, kind, key):
        """The text of a record by identifier, or None, from an index of the records of the kind built once."""
        if self.record_source is not None:
            return self.record_source.text(kind, key)
        indexes = self.__dict__.setdefault("by_id", {})
        texts = self.load(kind)
        # the index follows the loaded texts, which a caller may drop to read new records
        if kind not in indexes or indexes[kind][0] is not texts:
            index = {}
            for path, text in texts:
                found = re.search(r"^id: (\S+)\s*$", text, re.M)
                if found:
                    index.setdefault(found[1], text)
            indexes[kind] = (texts, index)
        return indexes[kind][1].get(key)

    def load(self, kind):
        if kind not in self.texts and self.record_source is not None:
            self.texts[kind] = self.record_source.texts(kind)
        if kind not in self.texts:
            directory = self.root / f"{kind}s"
            paths = sorted(directory.glob("*.yml")) + sorted(directory.glob(f"*/{kind}.yml"))
            self.texts[kind] = [(path, path.read_text(encoding="utf-8")) for path in paths]
        return self.texts[kind]

    def declaration_index(self):
        """Every Lean declaration that a map or object record formalizes, by the name that `open Catalogue` makes
        available, mapped to the texts of the records that list it."""
        if self.index is None:
            self.index = {}
            for kind in ("object", "map"):
                for _, text in self.load(kind):
                    for found in re.finditer(r"^\s+- name: (Catalogue\.[\w.']+)\s*$", text, re.M):
                        self.index.setdefault(short(found[1]), []).append(text)
        return self.index

    def source(self, name):
        """The source of a declaration that a record formalizes, whether it defines a type, and the modules of the
        records that list it, each of which can use it, or None."""
        texts = self.declaration_index().get(name)
        if not texts:
            return None
        source, modules = None, set()
        for text in texts:
            formal = yaml.safe_load(text)["formalization"]
            for d in formal["declarations"]:
                if short(d["name"]) == name:
                    source = source or d["source"]
                    modules.add(formal["module"])
        return source, re.search(r":\s*Type[\s_*]*:=", source) is not None, modules

    def referenced(self, sources, exclude, modules):
        """The declarations of the catalogue in the given modules that some source uses, directly or through another
        such declaration, other than types, bases, the helpers of `Catalogue.Hypercomplex`, which the proofs read
        through their lemmas, and the excluded names, in the order in which they are found."""
        found, queue, seen = [], list(sources), set(exclude)
        while queue:
            text = queue.pop(0)
            for token in re.findall(r"[A-Za-z_][\w.']*", text):
                for name in (token, token.removeprefix("Catalogue.")):
                    if name in seen or name in READ_BY_LEMMAS or name.startswith("Hypercomplex.") \
                            or name.endswith(".basis"):
                        continue
                    entry = self.source(name)
                    if entry is None:
                        continue
                    seen.add(name)
                    source, is_type, listed = entry
                    if not is_type and listed & modules:
                        found.append(name)
                        queue.append(source)
        return found

    def imports(self, module):
        """A module of the catalogue's definitions with every catalogue module that it imports, directly or not."""
        found, queue = set(), [module]
        while queue:
            name = queue.pop()
            if name in found:
                continue
            found.add(name)
            path = ROOT / "definitions" / (name.replace(".", "/") + ".lean")
            if path.is_file():
                queue += re.findall(r"^import (Catalogue\.[\w.]+)", path.read_text(encoding="utf-8"), re.M)
        return found

    def circuits(self):
        """Every circuit record with its directory, in the order of their identifiers, read once."""
        if getattr(self, "circuit_records", None) is None and self.record_source is not None:
            self.circuit_records = self.record_source.circuit_records()
        if getattr(self, "circuit_records", None) is None:
            loader = getattr(yaml, "CSafeLoader", yaml.SafeLoader)
            found = [(yaml.load(path.read_text(encoding="utf-8"), Loader=loader), path.parent)
                     for path in sorted((self.root / "circuits").glob("*/circuit.yml"))]
            self.circuit_records = sorted(found, key=lambda item: item[0]["id"])
        return self.circuit_records

    def circuits_of_maps(self, map_ids):
        """The circuit records with their directories, in the order of `circuits`, among which are all those whose
        algorithm computes one of the maps. Without a record source these are all circuits; a record source may leave out the
        circuits whose algorithm it knows to compute another map. Callers still check the map of each circuit."""
        if self.record_source is not None:
            return self.record_source.circuits_of_maps(map_ids)
        return self.circuits()


# polynomials in the input coordinates and the inverses ⅟p, as {(coordinates, exponents): integer},
# where coordinates is a sorted tuple of input positions and exponents has one entry for each prime

def poly_add(*terms):
    out = {}
    for factor, poly in terms:
        for key, value in poly.items():
            out[key] = out.get(key, 0) + factor * value
    return {key: value for key, value in out.items() if value}


def poly_mul(left, right):
    out = {}
    for (m1, e1), a in left.items():
        for (m2, e2), b in right.items():
            key = (tuple(sorted(m1 + m2)), tuple(x + y for x, y in zip(e1, e2)))
            out[key] = out.get(key, 0) + a * b
    return {key: value for key, value in out.items() if value}


def poly_scale(poly, coefficient, primes):
    """A polynomial times a rational coefficient, whose denominator becomes powers of the ⅟p."""
    exponents = prime_exponents(coefficient.denominator, primes)
    return {(m, tuple(x + y for x, y in zip(e, exponents))): value * coefficient.numerator
            for (m, e), value in poly.items()}


def prime_exponents(n, primes):
    out = []
    for p in primes:
        e = 0
        while n % p == 0:
            n, e = n // p, e + 1
        out.append(e)
    if n != 1:
        raise ValueError(f"{n} has a prime factor outside {primes}")
    return tuple(out)


def with_inverses(poly, primes):
    """A polynomial in the input coordinates with rational coefficients, {coordinates: Fraction}, as a polynomial in
    the coordinates and the inverses ⅟p."""
    zero = (0,) * len(primes)
    return poly_add(*((1, poly_scale({(m, zero): 1}, Fraction(c), primes)) for m, c in poly.items()))


def at_inverses(poly, primes):
    """The polynomial in the input coordinates that a polynomial in the coordinates and the ⅟p takes at ⅟p = 1/p."""
    value = {}
    for (m, e), c in poly.items():
        denominator = 1
        for p, k in zip(primes, e):
            denominator *= p ** k
        value[m] = value.get(m, 0) + Fraction(c, denominator)
    return {m: v for m, v in value.items() if v}


def evaluate(program, primes, limit):
    """The outputs of a program that does not divide as polynomials in its input coordinates and the inverses ⅟p,
    or None when the expansion needs more than limit operations on terms."""
    zero = (0,) * len(primes)
    values, index = {}, 0
    for group in program.inputs:
        for name in group:
            values[name] = {((index,), zero): 1}
            index += 1
    for name, c in program.constants.items():
        values[name] = poly_scale({((), zero): 1}, c, primes)
    for line in program.lines:
        if line.is_product:
            left, right = (values[n] for n in line.factors)
            limit -= len(left) * len(right)
            values[line.name] = poly_scale(poly_mul(left, right), line.coefficient, primes)
        elif line.is_fma:
            x, y, w = (values[n] for n in line.args)
            limit -= len(x) * len(y) + len(w)
            values[line.name] = poly_add((1, poly_mul(x, y)), (1, w))
        elif line.operation:
            raise GeneratorError(f"line {line.number}: a {line.kind} has no polynomial value")
        else:
            limit -= sum(len(values[n]) for _, n in line.terms)
            values[line.name] = poly_add(*((1, poly_scale(values[n], c, primes)) for c, n in line.terms))
        if limit < 0:
            return None
    return [values[name] for name in program.outputs]


def certificate(output, primes):
    """Polynomials G_1, ..., G_m and exponents n_1, ..., n_m with output - P equal to the sum of
    ⅟p_1^n_1 ... ⅟p_(i-1)^n_(i-1) (p_i ⅟p_i - 1) G_i, where P is the output at ⅟p = 1/p, a polynomial
    in the input coordinates alone. Returns P and the pairs (G_i, n_i), or None twice when P has a
    coefficient that is not an integer."""
    value = at_inverses(output, primes)
    if any(v.denominator != 1 for v in value.values()):
        return None, None
    zero = (0,) * len(primes)
    target = {(m, zero): int(v) for m, v in value.items() if v}
    rest = poly_add((1, output), (-1, target))
    parts = []
    for i, p in enumerate(primes):
        # divide by p t - 1 from the lowest power of t := ⅟p, leaving a remainder at the highest power
        top = max((e[i] for _, e in rest), default=0)
        layers = [{(m, e[:i] + (0,) + e[i + 1:]): c for (m, e), c in rest.items() if e[i] == k}
                  for k in range(top + 1)]
        quotient, previous = [], {}
        for k in range(top):
            previous = poly_add((p, previous), (-1, layers[k]))
            quotient.append(previous)
        rest = poly_add((1, layers[top]), (-p, previous)) if top else layers[0]
        shifted = {}
        for k, layer in enumerate(quotient):
            for (m, e), c in layer.items():
                shifted[(m, e[:i] + (k,) + e[i + 1:])] = c
        parts.append((shifted, top))
    if rest:
        raise AssertionError("the output minus its value at the inverses is not divisible as expected")
    return target, parts


def check_certificate(output, target, parts, primes):
    """Confirm the identity output - P = sum of the prefixes times (p ⅟p - 1) G_i exactly."""
    zero = (0,) * len(primes)
    total, prefix = dict(target), {((), zero): 1}
    for i, (g, n) in enumerate(parts):
        unit = tuple(int(j == i) for j in range(len(primes)))
        relation = {((), unit): primes[i], ((), zero): -1}
        total = poly_add((1, total), (1, poly_mul(prefix, poly_mul(relation, g))))
        prefix = poly_mul(prefix, {((), tuple(n if j == i else 0 for j in range(len(primes)))): 1})
    if poly_add((1, total), (-1, output)):
        raise AssertionError("the certificate does not reproduce the output")


# programs with divisions, evaluated with an atom t_j for the inverse of each divisor, of each nonvanishing
# polynomial, and of the denominator of each output, so that a polynomial maps (coordinates, exponents of the atoms)
# to an integer, as for the inverses ⅟p

def atom_certificate(rest, polys, characteristic=None):
    """Polynomials G_j and exponents n_j with rest equal to the sum of t_1^n_1 ... t_(j-1)^n_(j-1) (P_j t_j - 1) G_j,
    where P_j is polys[j], a polynomial {coordinates: integer} in the coordinates alone; or None when rest does not
    vanish at t_j = 1/P_j."""
    width = len(polys)
    zero = (0,) * width
    parts = []
    for j, poly in enumerate(polys):
        factor = {(m, zero): c for m, c in poly.items()}
        top = max((e[j] for _, e in rest), default=0)
        layers = [{(m, e[:j] + (0,) + e[j + 1:]): c for (m, e), c in rest.items() if e[j] == k}
                  for k in range(top + 1)]
        quotient, previous = [], {}
        for k in range(top):
            previous = poly_add((1, poly_mul(factor, previous)), (-1, layers[k]))
            quotient.append(previous)
        rest = poly_add((1, layers[top]), (-1, poly_mul(factor, previous))) if top else layers[0]
        shifted = {}
        for k, layer in enumerate(quotient):
            for (m, e), c in layer.items():
                shifted[(m, e[:j] + (k,) + e[j + 1:])] = c
        parts.append((shifted, top))
    return None if any(c % characteristic if characteristic else c for c in rest.values()) else parts


def check_atom_certificate(value, parts, polys, characteristic=None):
    """Confirm that value is the combination of the relations P_j t_j - 1 that parts describes."""
    width = len(polys)
    zero = (0,) * width
    total, prefix = {}, {((), zero): 1}
    for j, (g, n) in enumerate(parts):
        unit = tuple(int(i == j) for i in range(width))
        relation = poly_add((1, {(m, unit): c for m, c in polys[j].items()}), (-1, {((), zero): 1}))
        total = poly_add((1, total), (1, poly_mul(prefix, poly_mul(relation, g))))
        prefix = poly_mul(prefix, {((), tuple(n if i == j else 0 for i in range(width))): 1})
    difference = poly_add((1, total), (-1, value))
    if any(c % characteristic if characteristic else c for c in difference.values()):
        raise AssertionError("the certificate does not reproduce the difference")


def integral(poly, key, what):
    if any(Fraction(c).denominator != 1 for c in poly.values()):
        raise GeneratorError(f"{key}: {what} has a coefficient that is not an integer")
    return {m: int(c) for m, c in poly.items() if c}


def reduced(value, factors, checker, key, name):
    """The numerator and the denominator of an output, with integer coefficients, after cancelling each of the given
    polynomials as often as it divides both."""
    budget = checker._Budget(checker.EVALUATION_TERMS)
    num, den = value
    for f in factors:
        while set(den) != {()}:
            a, b = checker._exact_quotient(num, f, budget), checker._exact_quotient(den, f, budget)
            if a is None or b is None:
                break
            num, den = a, b
    return integral(num, key, f"the numerator of {name}"), integral(den, key, f"the denominator of {name}")


def factor_by(poly, factors, checker, primes=()):
    """Exponents e_i and an integer c with poly = c times the product of factors[i]^e_i, where c is a product of the
    given primes up to sign, or None."""
    budget = checker._Budget(checker.EVALUATION_TERMS)
    rest, exponents = {m: Fraction(c) for m, c in poly.items()}, []
    for f in factors:
        e = 0
        while set(rest) != {()}:
            quotient = checker._exact_quotient(rest, {m: Fraction(c) for m, c in f.items()}, budget)
            if quotient is None:
                break
            rest, e = quotient, e + 1
        exponents.append(e)
    if set(rest) != {()} or rest[()].denominator != 1:
        return None
    c = abs(int(rest[()]))
    for p in primes:
        while c % p == 0:
            c //= p
    return (exponents, int(rest[()])) if c == 1 else None


# the input domain

def homogenize(value, mapping, program, domain, key):
    """The map's polynomial on the domain, read from the value of the program there. When the map is homogeneous of
    degree d in one argument and the domain is one equation q = c in that argument, where q is homogeneous of degree e
    and c is a nonzero constant, multiplying each term of degree d - e t by (q / c)^t leaves the value on the domain
    unchanged and gives the only homogeneous polynomial of degree d with that value there."""
    shape = mapping.get("polynomial") or {}
    if not shape.get("homogeneous") or len(domain) != 1:
        raise GeneratorError(f"{key}: the script reads the map's polynomials from the program only for a homogeneous "
                             f"map on a domain of one equation")
    (g,) = domain
    constant = g.get((), Fraction(0))
    q = {m: c for m, c in g.items() if m}
    degrees = {len(m) for m in q}
    starts = [sum(len(group) for group in program.inputs[:i]) for i in range(len(program.inputs) + 1)]
    groups = {next(i for i in range(len(program.inputs)) if starts[i] <= j < starts[i + 1]) for m in q for j in m}
    if not constant or len(degrees) != 1 or len(groups) != 1:
        raise GeneratorError(f"{key}: the input domain is not one equation q = c in one argument with q homogeneous")
    (e,), (group,) = degrees, groups
    multidegree = shape.get("multidegree") or ([shape["degree"]] if "degree" in shape else None)
    if not multidegree or len(multidegree) != len(program.inputs):
        raise GeneratorError(f"{key}: {mapping['id']} states no degree for each argument")
    d = multidegree[group]
    # q / c, as {coordinates: Fraction}, since q - (-constant) = 0 on the domain
    ratio = {m: c / -constant for m, c in q.items()}
    out = {}
    for m, c in value.items():
        k = sum(starts[group] <= j < starts[group + 1] for j in m)
        if k > d or (d - k) % e:
            raise GeneratorError(f"{key}: the program has a term of degree {k} in argument {group + 1}, which no "
                                 f"power of the domain's equation raises to the map's degree {d}")
        term = {m: c}
        for _ in range((d - k) // e):
            term = rational_mul(term, ratio)
        for mono, v in term.items():
            out[mono] = out.get(mono, 0) + v
    return {m: v for m, v in out.items() if v}


def rational_mul(left, right):
    out = {}
    for m1, a in left.items():
        for m2, b in right.items():
            m = tuple(sorted(m1 + m2))
            out[m] = out.get(m, 0) + a * b
    return {m: v for m, v in out.items() if v}


def cofactors(difference, domain, checker, key, name):
    """Polynomials c_1, ..., c_m with difference = c_1 g_1 + ... + c_m g_m for the domain polynomials g_j, by division
    with remainder, which must leave nothing."""
    budget = checker._Budget(checker.EVALUATION_TERMS)
    out = [{} for _ in domain]
    rest = dict(difference)
    leads = [checker._lead(g) for g in domain]
    while rest:
        m = checker._lead(rest)
        for j, (g, lead) in enumerate(zip(domain, leads)):
            if checker._monomial_divides(lead, m):
                shift, c = checker._monomial_quotient(m, lead), rest[m] / g[lead]
                out[j][shift] = out[j].get(shift, 0) + c
                rest = checker._combine([(1, rest), (-c, {tuple(sorted(shift + mg)): v for mg, v in g.items()})],
                                        budget)
                break
        else:
            raise GeneratorError(f"{key}: the output {name} minus the map's coordinate is not a combination of the "
                                 f"domain's equations by division in their order")
    return out


def lean_polynomial(text, labels, primes, ring):
    """A polynomial or an equation of a record, in the notation of the database guide, as Lean text in which each
    input name becomes its coordinate and each division by an integer becomes a product with inverses ⅟p."""
    pattern = re.compile(r"\s*(?:(?P<name>[A-Za-z][A-Za-z0-9_]*)|(?P<number>[0-9]+)|(?P<op>[-+*/^()=]))")
    tokens, position = [], 0
    while position < len(text):
        found = pattern.match(text, position)
        if not found or found.end() == position:
            break
        tokens.append((found.lastgroup, found.group(found.lastgroup)))
        position = found.end()
    out, i = [], 0
    while i < len(tokens):
        kind, value = tokens[i]
        if kind == "name":
            out.append(labels[value])
        elif value == "/":
            out.append("* " + coefficient_text(Fraction(1, int(tokens[i + 1][1])), primes, ring))
            i += 1
        else:
            out.append(value)
        i += 1
    joined = " ".join(out).replace("( ", "(").replace(" )", ")")
    return re.sub(r"(^|[(=] ?)- ", r"\1-", joined)


# Lean text

def lean_name(name):
    return f"«{name}»" if name in KEYWORDS else name


def short(name):
    """A declaration of the catalogue by the name that `open Catalogue` makes available."""
    return name.removeprefix("Catalogue.")


def inverse(p, ring):
    return f"⅟({p} : {ring})"


def coefficient_text(c, primes, ring):
    """The magnitude of a coefficient as a product of an integer and powers of the ⅟p, or "" for 1."""
    parts = [str(c.numerator)] if c.numerator != 1 else []
    for p, e in zip(primes, prime_exponents(c.denominator, primes)):
        if e:
            parts.append(inverse(p, ring) + (f" ^ {e}" if e > 1 else ""))
    return " * ".join(parts)


def line_text(line, primes, ring):
    if line.is_product:
        x, y = (lean_name(n) for n in line.factors)
        c = line.coefficient
        body = " * ".join(filter(None, [coefficient_text(abs(c), primes, ring), x, y]))
        return f"-({body})" if c < 0 else body
    if line.is_fma:
        x, y, w = (lean_name(n) for n in line.args)
        return f"{x} * {y} + {w}"
    if line.is_quotient:
        x, y = (lean_name(n) for n in line.args)
        return f"{x} / {y}"
    if line.is_reciprocal:
        return f"1 / {lean_name(line.args[0])}"
    out = ""
    for k, (c, name) in enumerate(line.terms):
        term = " * ".join(filter(None, [coefficient_text(abs(c), primes, ring), lean_name(name)]))
        if k == 0:
            out = f"-{term}" if c < 0 else term
        else:
            out += f" - {term}" if c < 0 else f" + {term}"
    return out


def poly_text(poly, labels, primes, ring):
    """A polynomial as a Lean sum of terms such as `2 * x 1 * y 3 * ⅟(2 : R)`."""
    out = []
    for (m, e), c in sorted(poly.items()):
        factors = [labels[i] for i in m]
        factors += [inverse(p, ring) + (f" ^ {k}" if k > 1 else "") for p, k in zip(primes, e) if k]
        if abs(c) != 1 or not factors:
            factors.insert(0, str(abs(c)))
        term = " * ".join(factors)
        out.append((" - " if c < 0 else " + ") + term if out else ("-" if c < 0 else "") + term)
    return "".join(out) or "0"


def wrap(text, indent):
    """Break a long expression after its plus and minus signs, which end the broken lines."""
    split = re.split(r"(?<=\S) ([+-]) ", text)
    pieces = [term + (f" {op}" if op else "") for term, op in zip(split[::2], split[1::2] + [""])]
    lines, current = [], ""
    for piece in pieces:
        candidate = f"{current} {piece}" if current else piece
        limit = WIDTH - (indent if lines else 0)
        if current and len(candidate) > limit:
            lines.append(current)
            current = piece
        else:
            current = candidate
    lines.append(current)
    return ("\n" + " " * indent).join(lines)


def listing(items):
    items = [f"`{item}`" for item in items]
    if len(items) <= 2:
        return " and ".join(items)
    return ", ".join(items[:-1]) + ", and " + items[-1]


def name_range(names):
    if len(names) <= 4:
        return listing(names)
    return f"`{names[0]}`, ..., `{names[-1]}`"


def primes_phrase(primes):
    if not primes:
        return ""
    verb = "is" if len(primes) == 1 else "are"
    return f" in which {listing(str(p) for p in primes)} {verb} invertible"


def basis_text(labels):
    """A basis in a code span, with the labels after the second left out when there are more than five."""
    shown = labels if len(labels) <= 5 else [labels[0], labels[1], "...", labels[-1]]
    return f"`{', '.join(shown)}`"


def nat_value(text):
    """The value of a Lean expression for a natural number, such as `9`, `(3 * 3)`, or `(2 ^ 3)`."""
    if not re.fullmatch(NAT, text):
        raise ValueError(f"{text} is not a numeral expression")
    return int(eval(text.replace("^", "**"), {"__builtins__": {}}))


# the records

def declaration(record, what):
    """The first Lean declaration of a record's formalization, with its source."""
    formal = record.get("formalization")
    if not formal or not formal.get("declarations"):
        raise GeneratorError(f"{record['id']} has no Lean definition in its formalization field, which {what} needs")
    return formal["declarations"][0]


def basis_declaration(record):
    formal = record.get("formalization") or {}
    found = [d for d in formal.get("declarations", []) if d["name"].endswith(".basis")]
    if not found:
        raise GeneratorError(f"{record['id']} names no Lean basis in its formalization field")
    return found[0]


def takes_only_ring(decl):
    """Whether a declaration's only explicit argument is the commutative ring R."""
    name = re.escape(decl["name"].rsplit(".", 1)[-1])
    return re.search(rf"\b{name}\s*\(R : Type\*\)\s*\[CommRing R\]\s*:", decl["source"]) is not None


def signature(decl):
    """The class of the ring, CommRing or Field, and the type of a declaration whose only explicit argument is that
    ring, or None for any other declaration."""
    name = re.escape(decl["name"].rsplit(".", 1)[-1])
    found = re.search(rf"\b{name}\s*\((?P<ring>\w+) : Type\*\)\s*\[(?P<cls>CommRing|Field) (?P=ring)\]\s*:"
                      rf"\s*(?P<type>.*?)\s*(?::=|\bwhere\b)", decl["source"], re.S)
    if not found:
        return None
    return found["cls"], found["ring"], re.sub(r"\s+", " ", found["type"])


def structure_constant_product(mapping, objects):
    """The rule for the product of an algebra given by structure constants: the map is
    `LinearMap.mul R (A R)`, the inputs and the output are the object A, whose Lean type is
    `StructAlg R T` with the basis `StructAlg.basis`. Returns the simp arguments that evaluate the
    structure constants, or None when the map has another form."""
    decl = declaration(mapping, "the statement")
    found = re.search(r":=\s*LinearMap\.mul\s+R\s+\(([\w.]+)\s+R\)\s*$", decl["source"])
    if not found or None in objects or len({o["id"] for o in objects}) != 1:
        return None
    obj = objects[0]
    main, basis = declaration(obj, "the statement"), basis_declaration(obj)
    if short(main["name"]) != short(found[1]) or "StructAlg R" not in main["source"]:
        return None
    if "StructAlg.basis" not in basis["source"]:
        return None
    if not all(takes_only_ring(d) for d in (decl, main, basis)):
        return None
    helpers = [d["name"] for d in obj["formalization"]["declarations"] if d not in (main, basis)]
    return [short(name) for name in helpers]


def primes_of(record, algorithm, mapping, program, checker, polynomials, fixed_domain=None):
    """The primes that divide a denominator of the program or of the record's polynomials, each of which the records
    must assume invertible in the base ring."""
    found = checker.denominators(program) | {c.denominator for poly in polynomials for c in poly.values()
                                             if c.denominator != 1}
    primes = sorted(set().union(*map(checker.prime_factors, found)))
    base = mapping["base_ring"]
    assumed = set()
    for fact in [*record.get("assumptions", []), *algorithm.get("assumptions", [])]:
        if fixed_domain and fact.get("parameter") == base and fact.get("predicate") == "equals-domain" and \
                fact.get("domain") == fixed_domain:
            continue
        if fact.get("parameter") == base and fact.get("predicate") == "characteristic-equal" and \
                type(fact.get("value")) is int:
            # the characteristic, which the theorem assumes with `CharP` or `CharZero`
            continue
        if fact.get("parameter") != base or fact.get("predicate") != "invertible" or type(fact.get("value")) is not int:
            raise GeneratorError(f"{record['id']}: the assumption {fact} has no Lean form in the generator")
        assumed |= checker.prime_factors(abs(fact["value"]))
    missing = [p for p in primes if p not in assumed]
    if missing:
        raise GeneratorError(f"{record['id']}: the program divides by {listing(map(str, missing))}, "
                             f"which the records do not assume invertible")
    return primes


def fixed_prime_ring(db, record, algorithm, mapping):
    """Read a base-field equality only when its domain is the field of residues modulo a prime."""
    base = mapping["base_ring"]
    facts = [*record.get("assumptions", []), *algorithm.get("assumptions", [])]
    domains = {f.get("domain") for f in facts if f.get("parameter") == base and
               f.get("predicate") == "equals-domain" and f.get("domain")}
    if len(domains) != 1:
        return None, None
    identifier = next(iter(domains))
    domain = db.find("domain", identifier)
    if (identifier == "D000002" and mapping["id"] == "M003101"
            and mapping["parameters"][base].get("domain") == identifier
            and domain.get("type") == "integral-domain" and domain.get("characteristic") == 0):
        return identifier, "ℤ"
    prime = domain.get("characteristic")
    if type(prime) is not int or domain.get("type") != "finite-field" or domain.get("cardinality") != prime:
        return None, None
    if not db.checker._is_prime(prime):
        return None, None
    for fact in facts:
        if fact.get("parameter") != base:
            continue
        if fact.get("predicate") == "characteristic-equal" and fact.get("value") != prime:
            raise GeneratorError(f"{record['id']}: the stated characteristic differs from the fixed field")
        if fact.get("predicate") == "invertible" and type(fact.get("value")) is int and fact["value"] % prime == 0:
            raise GeneratorError(f"{record['id']}: an invertibility assumption fails in the fixed field")
    return identifier, f"ZMod {prime}"


def argument_names(mapping, program, reserved):
    """Names for the input coordinate vectors: the map's symbols when they are plain identifiers,
    otherwise x, y, z, u, v, w, avoiding every name of the program."""
    used = set(reserved) | {name for group in program.inputs for name in group}
    used |= {line.name for line in program.lines} | set(program.constants)
    out = []
    pool = [s.get("symbol", "") for s in mapping["inputs"]] + list("xyzuvw")
    # when the program uses every short name, the inputs take fresh names arg1, arg2, ... that no wire uses
    pool += [f"arg{k}" for k in range(1, 4 * len(program.inputs) + len(used) + 2)]
    for _ in program.inputs:
        name = next((c for c in pool if re.fullmatch(r"[a-z][A-Za-z0-9]*", c) and c not in used and c not in out
                     and c not in KEYWORDS), None)
        if name is None:
            raise GeneratorError(f"{mapping['id']}: no free name for an input")
        out.append(name)
    return out


def evaluation_point(poly, size):
    """A point with coordinates 0, 1, and -1 at which a polynomial takes the value 1 or -1, or None."""
    for weight in range(1, min(size, 3) + 1):
        for support in itertools.combinations(range(size), weight):
            for signs in itertools.product((1, -1), repeat=weight):
                point = [0] * size
                for j, s in zip(support, signs):
                    point[j] = s
                value = sum(c * eval_monomial(m, point) for m, c in poly.items())
                if value in (1, -1):
                    return point
    # A homogeneous multilinear determinant term isolates its coefficient on its own support.
    for support in sorted({frozenset(m) for m, c in poly.items() if abs(c) == 1},
                          key=lambda positions: (len(positions), tuple(sorted(positions)))):
        point = [int(j in support) for j in range(size)]
        if sum(c * eval_monomial(m, point) for m, c in poly.items()) in (1, -1):
            return point
    return None


def eval_monomial(m, point):
    out = 1
    for j in m:
        out *= point[j]
    return out


# These coordinates are independent of the specified algebra parameter. Quantifying over the Lean
# parameter also covers catalogue labels whose tables are not involved in addition.
PARAMETRIC_COORDINATES = {
    "M000956": ("beta", "β"),
    "M003437": ("P", "P"),
    "M003471": ("label", "t"),
    "M003513": ("beta", "β"),
}


class Circuit:
    """A circuit record with its program and the records it depends on, checked for the parts that every proof rule
    shares."""

    def __init__(self, db, record, directory, fixed_domain=None):
        self.db, self.record, self.key = db, record, record["id"]
        key = self.key
        if record.get("format", "circuit-text") != "circuit-text":
            raise GeneratorError(f"{key}: the format {record['format']} has no parser")
        self.file = directory / record["file"]
        checker = db.checker
        try:
            self.program = checker.parse(self.file.read_text(encoding="utf-8"))
        except checker.CircuitError as error:
            raise GeneratorError(f"{key}: {record['file']}: {error}") from error
        except OSError as error:
            # a record whose circuit file is gone, such as a submission rolled back while the script runs
            raise GeneratorError(f"{key}: cannot read {record['file']}: {error}") from error
        program = self.program
        self.algorithm = db.find("algorithm", record["algorithm"])
        self.mapping = db.find("map", self.algorithm["map"])
        self.fixed_domain, self.fixed_ring = fixed_prime_ring(db, record, self.algorithm, self.mapping)
        for source in (record, self.algorithm):
            for field in ("domain", "options"):
                if source.get(field):
                    raise GeneratorError(f"{key}: the field {field} of {source['id']} has no Lean form in the "
                                         f"generator")
        # the values of the map's parameters that the circuit fixes, from the algorithm and the circuit record
        self.values = {**(self.algorithm.get("parameters") or {}), **(record.get("parameters") or {})}
        missing = set(self.mapping.get("parameters", {})) - {self.mapping["base_ring"]} - set(self.values)
        self.free_parameters = set()
        parametric = PARAMETRIC_COORDINATES.get(self.mapping["id"])
        if parametric and (parametric[0] in missing or self.mapping["id"] == "M003471"):
            missing.discard(parametric[0])
            self.free_parameters.add(parametric[1])
        if self.mapping["id"] == "M000304" and self.values.get("d") == 1 and "g" in missing:
            missing.remove("g")
            self.free_parameters.add("g")
        if missing:
            raise GeneratorError(f"{key}: the circuit fixes no value for the parameters {listing(sorted(missing))} of "
                                 f"{self.mapping['id']}")
        self.spaces = [*self.mapping["inputs"], self.mapping["output"]]
        self.objects = [db.find("object", space["object"]) if "object" in space else None for space in self.spaces]
        try:
            self.domain = checker.record_polynomials(program, record.get("input_domain", {}).get("equations", []),
                                                     "equation")
            self.hypotheses = checker.record_polynomials(
                program, record.get("nonvanishing", {}).get("polynomials", []), "polynomial")
        except checker.CircuitError as error:
            raise GeneratorError(f"{key}: {error}") from error
        self.equations = record.get("input_domain", {}).get("equations", [])
        self.divides = checker.divides(program)
        if self.divides and not self.hypotheses:
            raise GeneratorError(f"{key}: the program divides, and the record states no nonvanishing hypothesis")
        self.primes = primes_of(record, self.algorithm, self.mapping, program, checker,
                                [*self.domain, *self.hypotheses], fixed_domain or self.fixed_domain)
        self.assumed = sorted(set().union(*(checker.prime_factors(abs(fact["value"]))
                                            for fact in [*record.get("assumptions", []),
                                                         *self.algorithm.get("assumptions", [])]
                                            if fact.get("predicate") == "invertible")))
        self.names = ({name for group in program.inputs for name in group} | {line.name for line in program.lines}
                      | set(program.constants))
        self.ring = next((r for r in ("R", "S", "A", "B") if r not in self.names), None)
        if self.ring is None:
            raise GeneratorError(f"{key}: the program uses every name that the generator gives the ring")
        self.hyp_names = ["hdom"] if len(self.domain) == 1 else [f"hdom{j + 1}" for j in range(len(self.domain))]
        self.args = argument_names(self.mapping, program, {self.ring, "i", "k", "h", *self.hyp_names}
                                   | {f"h{p}" for p in self.primes})
        self.labels = [f"{self.args[g]} {j}" for g, group in enumerate(program.inputs) for j in range(len(group))]
        self.label_of = {name: label for name, label in zip(program.input_names(), self.labels)}
        self.sizes = [len(group) for group in program.inputs] + [len(program.outputs)]
        if len(program.inputs) != len(self.mapping["inputs"]):
            raise GeneratorError(f"{key}: the program has {len(program.inputs)} inputs, and {self.mapping['id']} has "
                                 f"{len(self.mapping['inputs'])}")
        self.check_bases()
        # the Lean bases and types of the spaces at the circuit's parameter values, which the general rule sets
        self.basis_names = None
        self.space_types = None

    def check_bases(self):
        """The algorithm's bases, when it states them, are those of the map's objects."""
        basis = self.algorithm.get("basis", {})
        stated = [*basis.get("inputs", [None] * len(self.mapping["inputs"])), basis.get("output")]
        for labels, space, obj in zip(stated, self.spaces, self.objects):
            expected = obj.get("basis") if obj else space.get("basis")
            if labels is not None and expected is not None and list(labels) != list(expected):
                raise GeneratorError(f"{self.key}: {self.algorithm['id']} uses a basis other than that of "
                                     f"{obj['id'] if obj else self.mapping['id']}")

    @property
    def file_path(self):
        return self.file.relative_to(self.db.root).as_posix()

    def binders(self, cls="CommRing"):
        ring = self.ring
        return [f"({ring} : Type*)", f"[{cls} {ring}]", *(f"[Invertible ({p} : {ring})]" for p in self.primes),
                *self.characteristic_binders()]

    def characteristic_binders(self):
        """The binders of the characteristic that the records assume: `[CharP R p]`, or `[CharZero R]` for 0."""
        base = self.mapping["base_ring"]
        out = []
        for fact in [*self.record.get("assumptions", []), *self.algorithm.get("assumptions", [])]:
            if fact.get("parameter") == base and fact.get("predicate") == "characteristic-equal":
                value = fact["value"]
                binder = f"[CharZero {self.ring}]" if value == 0 else f"[CharP {self.ring} {value}]"
                if binder not in out:
                    out.append(binder)
        return out

    def input_binders(self):
        out, groups = [], itertools.groupby(zip(self.args, self.program.inputs), key=lambda item: len(item[1]))
        for size, items in groups:
            out.append(f"({' '.join(a for a, _ in items)} : Fin {size} → {self.ring})")
        return out

    def domain_binders(self):
        return [f"({h} : {lean_polynomial(text, self.label_of, self.primes, self.ring)})"
                for h, text in zip(self.hyp_names, self.equations)]

    def program_doc(self, field):
        program = self.program
        groups = [f"{name_range(group)} are {'the entries' if k == 0 else 'those'} of `{a}`"
                  for k, (group, a) in enumerate(zip(program.inputs, self.args))]
        groups = groups[0] if len(groups) == 1 else (
            f"{groups[0]}, and {groups[1]}" if len(groups) == 2 else ", ".join(groups[:-1]) + f", and {groups[-1]}")
        over = f"the field `{self.ring}`" if field else f"`{self.ring}`"
        sentences = [f"The straight-line program of the circuit over {over}.", f"The inputs {groups}."]
        if len(program.constants) == 1:
            sentences.append(f"The constant {name_range(list(program.constants))} holds the value of its constant "
                             f"line.")
        elif program.constants:
            sentences.append(f"The constants {name_range(list(program.constants))} hold the values of the constant "
                             f"lines.")
        notes = []
        if self.primes:
            notes.append("`⅟p` in place of division by a prime `p`")
        if any(line.is_fma for line in program.lines):
            notes.append("`x * y + w` for a fused multiply-add `fma(x, y, w)`")
        note = f", with {' and '.join(notes)}" if notes else ""
        sentences.append(f"Each further `let` is one line of the circuit file{note}, and the result lists the outputs "
                         f"{name_range(program.outputs)}.")
        return wrap_doc("/-- " + " ".join(sentences) + " -/")

    def program_lines(self, field, output_type):
        """The definition `program`, preceded by its docstring."""
        program, ring = self.program, self.ring
        out = []
        analysis = self.db.checker.analyze(program)
        if any(not analysis.uses[name] and name not in program.outputs for name in self.names):
            out.append("-- the circuit file defines names that no later line and no output uses")
            out.append("set_option linter.unusedVariables false in")
        if self.mapping["id"] == "M000707":
            out.append(f"set_option maxHeartbeats {HEARTBEATS} in")
        out.append(self.program_doc(field))
        binders = [*self.binders("Field" if field else "CommRing"), *self.input_binders()]
        out.append(header("def program", binders, f": {output_type} :="))
        for g, group in enumerate(program.inputs):
            for j, name in enumerate(group):
                out.append(f"  let {lean_name(name)} := {self.args[g]} {j}")
        for name, c in program.constants.items():
            out.append(f"  let {lean_name(name)} : {ring} := {coefficient_text(c, self.primes, ring) or '1'}")
        for line in program.lines:
            out.append(wrap(f"  let {lean_name(line.name)} := {line_text(line, self.primes, ring)}", 6))
        out.append(wrap("  ![" + ", ".join(lean_name(n) for n in program.outputs) + "]", 4))
        return out

    def outputs(self):
        """The outputs of a program that does not divide, as polynomials in the coordinates and the ⅟p."""
        outputs = evaluate(self.program, self.primes, self.db.checker.EVALUATION_TERMS)
        if outputs is None:
            raise GeneratorError(f"{self.key}: the expansion of the program exceeds "
                                 f"{self.db.checker.EVALUATION_TERMS} operations on terms")
        return outputs

    def certificates(self):
        """For each output, the cofactors of the domain's equations and the certificate for the inverses ⅟p, such that
        the output minus the map's coordinate is their combination."""
        outputs, primes = self.outputs(), self.primes
        out = []
        if getattr(self, "series_kind", None) and not self.domain:
            targets = load_rule("circuit_power_series").coordinates(
                self.series_kind, primes, poly_add, poly_mul, poly_scale)
            for name, output, target in zip(self.program.outputs, outputs, targets, strict=True):
                difference = poly_add((1, output), (-1, target))
                zero, parts = certificate(difference, primes)
                if zero != {}:
                    raise GeneratorError(f"{self.key}: output {name} differs from its truncated power series")
                check_certificate(output, target, parts, primes)
                out.append(([], parts))
            return out
        for name, output in zip(self.program.outputs, outputs):
            if not self.domain and getattr(self, "rational_map", False):
                # a map over a field whose definition has inverses: its coordinates come out with p⁻¹, which only
                # the field closing removes, whatever the coefficients of the output
                out.append(([], RATIONAL))
                continue
            if not self.domain:
                target, parts = certificate(output, primes)
                if target is None and getattr(self, "rational_field", False):
                    # a map with rational coefficients over a field: the closing writes each ⅟p as p⁻¹ and clears the
                    # denominators
                    out.append(([], RATIONAL))
                    continue
                if target is None:
                    raise GeneratorError(f"{self.key}: the output {name} has a coefficient that is not an integer once "
                                         f"each inverse ⅟p is 1/p, so it is no coordinate of {self.mapping['id']}")
                check_certificate(output, target, parts, primes)
                out.append(([], parts))
                continue
            value = at_inverses(output, primes)
            reference = homogenize(value, self.mapping, self.program, self.domain, self.key)
            difference = {m: v for m, v in ((m, value.get(m, 0) - reference.get(m, 0))
                                            for m in set(value) | set(reference)) if v}
            factors = cofactors(difference, self.domain, self.db.checker, self.key, name)
            try:
                rest = poly_add((1, output), (-1, with_inverses(reference, primes)),
                                *((-1, poly_mul(with_inverses(c, primes), with_inverses(g, primes)))
                                  for c, g in zip(factors, self.domain)))
            except ValueError as error:
                raise GeneratorError(f"{self.key}: the output {name}: {error}") from error
            target, parts = certificate(rest, primes)
            if target is None or target:
                raise GeneratorError(f"{self.key}: the certificate of the output {name} leaves a remainder")
            check_certificate(rest, target, parts, primes)
            out.append(([with_inverses(c, primes) for c in factors], parts))
        return out

    def closing(self, cofactor_list, parts):
        """The tactic that closes one output: ring, or linear_combination with the certificate, or for an output with
        rational coefficients over a field, `ring` or `field_simp` after writing each ⅟p as p⁻¹."""
        if parts == RATIONAL:
            return wrap("  · first | ((try simp only [invOf_eq_inv]); ring1) | ((try simp only [invOf_eq_inv]); "
                        "field_simp; done) | ((try simp only [invOf_eq_inv]); field_simp; ring1)", 6)
        primes, ring = self.primes, self.ring
        terms = [f"({poly_text(c, self.labels, primes, ring)}) * {h}"
                 for c, h in zip(cofactor_list, self.hyp_names) if c]
        prefix = []
        for p, (g, n) in zip(primes, parts):
            if g:
                factor = poly_text(g, self.labels, primes, ring)
                scale = " * ".join(prefix)
                terms.append(f"({scale} * ({factor})) * h{p}" if scale else f"({factor}) * h{p}")
            if n:
                prefix.append(inverse(p, ring) + (f" ^ {n}" if n > 1 else ""))
        if not terms:
            return "  · ring"
        return wrap("  · linear_combination " + " + ".join(terms), 6)

    def closings(self, certificates, tolerant=False):
        """The tactics that close the outputs after `fin_cases`: `linear_combination` for each output that needs a
        certificate, addressed by its case, and `ring` for every other output that the evaluation left open. With
        tolerant, a case that the evaluation closed already is skipped rather than an error."""
        out, rest = [], False
        for k, (cofactor_list, parts) in enumerate(certificates):
            tactic = self.closing(cofactor_list, parts)
            if tactic == "  · ring":
                rest = True
            else:
                out.append(wrap(f"  {'try ' if tolerant else ''}case «{k}» =>" + tactic.removeprefix("  ·"), 6))
        if rest:
            out.append("  all_goals ring")
        return out

    def expanded_size(self):
        """The number of nodes of the outputs once every name is replaced by its definition, which is what the
        proofs give to `ring` after unfolding `program`."""
        size = {name: 1 for name in [*self.program.input_names(), *self.program.constants]}
        for line in self.program.lines:
            size[line.name] = 1 + sum(size[name] for name in line.operands())
        return sum(size[name] for name in self.program.outputs)

    def heartbeats(self):
        """The option that raises the heartbeats of a theorem whose outputs expand to long polynomials, if any."""
        if self.expanded_size() <= LONG:
            return []
        return ["-- the outputs of the program expand to long polynomials",
                f"set_option maxHeartbeats {HEARTBEATS} in"]

    def options(self):
        """The options before the theorem `correct` of the forms that close the remaining outputs with `ring`."""
        return [*self.heartbeats(),
                "-- one list of simp arguments serves every output, and not every output needs all of them",
                "set_option linter.unusedSimpArgs false in",
                "-- `simp` closes each output whose coordinate it evaluates to the program's expression, which may",
                "-- leave `ring` no output to close",
                "set_option linter.unusedTactic false in",
                "set_option linter.unreachableTactic false in"]

    def inverse_haves(self, certificates):
        if any(parts == RATIONAL for _, parts in certificates):
            # `field_simp` clears the denominators p once it knows that they are nonzero
            return [f"  have hne{p} : ({p} : {self.ring}) ≠ 0 := Invertible.ne_zero _" for p in self.primes]
        used = [p for n, p in enumerate(self.primes) if any(parts[n][0] for _, parts in certificates)]
        return [f"  have h{p} : ({p} : {self.ring}) * ⅟{p} = 1 := mul_invOf_self {p}" for p in used]

    def summary(self, certificates):
        """The closing phrase of the module docstring's description of the proof."""
        if any(parts == RATIONAL for _, parts in certificates):
            return ("closes each output with `ring` or `field_simp` after writing each inverse ⅟p as p⁻¹, since the "
                    "map has rational coefficients.")
        relations = []
        if any(parts[n][0] for _, parts in certificates for n in range(len(self.primes))):
            used = [p for n, p in enumerate(self.primes) if any(parts[n][0] for _, parts in certificates)]
            relations.append(listing(f"{p} * ⅟{p} - 1" for p in used))
        if any(any(c) for c, _ in certificates):
            relations.append("the equation of the input domain" if len(self.domain) == 1
                             else "the equations of the input domain")
        if not relations:
            return "closes each output with `ring`."
        return (f"closes each output with `linear_combination`, adding to it a combination of "
                f"{' and of '.join(relations)} that the script computes.")

    def lets_text(self):
        """The inputs of the theorem in words, consecutive inputs of one space together, followed by the equations of
        the input domain, for the theorem's docstring."""
        phrases, k = [], 0
        while k < len(self.args):
            j = k
            while j + 1 < len(self.args) and self.describe(j + 1, 1) == self.describe(k, 1):
                j += 1
            names, count = self.args[k:j + 1], j - k + 1
            phrases.append(f"{listing(names)} in `Fin {self.sizes[k]} → {self.ring}` be {self.describe(k, count)}")
            k = j + 1
        text = phrases[0] if len(phrases) == 1 else ", ".join(phrases[:-1]) + f", and let {phrases[-1]}"
        if self.equations:
            texts = [lean_polynomial(t, self.label_of, self.primes, self.ring) for t in self.equations]
            text += f", such that {listing(texts)}"
        return text

    def describe(self, index, count):
        """What the coordinate vectors of count inputs of the space of input index hold."""
        space, obj = self.spaces[index], self.objects[index]
        if obj:
            type_name = short(declaration(obj, "the statement")["name"])
            written = self.space_types[index] if self.space_types else f"{type_name} {self.ring}"
            words = self.basis_words(index)
            in_basis = f" in the basis {words}" if words else ""
            return f"the coordinates of {COUNTS.get(count, f'{count} elements')} of `{written}`{in_basis}"
        if space.get("basis"):
            return f"coordinates in the basis {self.basis_words(index)}"
        return "coordinates"

    def basis_words(self, index):
        """The basis of a space: its labels when they are plain names, and otherwise the Lean basis of its object."""
        space, obj = self.spaces[index], self.objects[index]
        labels = obj.get("basis") if obj else space["basis"]
        if labels and (all(re.fullmatch(r"[A-Za-z0-9_]+", str(label)) for label in labels) or not obj):
            return basis_text([str(label) for label in labels])
        if self.basis_names and self.basis_names[index]:
            return f"`{self.basis_names[index]}`"
        if self.basis_names is not None and not any(d["name"].endswith(".basis")
                                                    for d in obj["formalization"].get("declarations", [])):
            return None
        return f"`{short(basis_declaration(obj)['name'])} {self.ring}`"

    def domain_phrase(self):
        if not self.equations:
            return ""
        texts = [lean_polynomial(t, self.label_of, self.primes, self.ring) for t in self.equations]
        return f" that satisfy {listing(texts)}"


def load_algebraic():
    """The proof rule for circuits with algebraic constants, code/circuit_algebraic.py, loaded once from its path."""
    if "circuit_algebraic" not in sys.modules:
        spec = importlib.util.spec_from_file_location("circuit_algebraic", Path(__file__).with_name("circuit_algebraic.py"))
        sys.modules["circuit_algebraic"] = module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
    return sys.modules["circuit_algebraic"]


def load_rule(name):
    """A proof rule in the module code/<name>.py beside this script, loaded once from its path."""
    if name not in sys.modules:
        spec = importlib.util.spec_from_file_location(name, Path(__file__).with_name(f"{name}.py"))
        sys.modules[name] = module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
    return sys.modules[name]


LONG_PROGRAM = 400


def scaled_limits(text):
    """Programs longer than LONG_PROGRAM lines get heartbeat and recursion limits proportional to their length on
    the definition `program` and the theorem `correct`, unless their rule already sets them there. Shorter programs
    are unchanged, so this applies to every rule alike and needs no rule of its own for a large circuit."""
    lets = len(re.findall(r"^\s+let ", text, re.M))
    if lets <= LONG_PROGRAM:
        return text
    beats = f"set_option maxHeartbeats {HEARTBEATS * -(-lets // LONG_PROGRAM)} in"
    depth = f"set_option maxRecDepth {max(8192, 8 * lets)} in"
    for decl, options in ((r"def program\b", (depth,)), (r"theorem correct\b", (beats, depth))):
        # the declaration with its own docstring, which never contains the end of another docstring
        found = re.search(rf"^(/--(?:(?!-/)(?:.|\n))*-/\n)?{decl}", text, re.M)
        if not found:
            continue
        before = text[:found.start()].rstrip("\n").split("\n")[-6:]
        missing = [o for o in options if not any(o.split()[1] in line for line in before)]
        if missing:
            text = text[:found.start()] + "\n".join(missing) + "\n" + text[found.start():]
    return text


def module_text(db, record, directory):
    """The Lean module of one circuit, with proof limits scaled to the program's length (scaled_limits)."""
    return scaled_limits(_module_text(db, record, directory))


def _module_text(db, record, directory):
    """The Lean module of one circuit, from the first rule that applies."""
    groups = load_rule("circuit_group_algebras")
    if groups.applies(db, record, directory):
        return groups.module_text(db, record, directory, GeneratorError)
    algebraic = load_algebraic()
    if algebraic.applies(db, record, directory):
        mapping = db.find("map", db.find("algorithm", record["algorithm"])["map"])
        decl = declaration(mapping, "the statement")["name"]
        if decl in ("Catalogue.jpegForwardDiscreteCosineTransform", "Catalogue.jpegInverseDiscreteCosineTransform"):
            program = db.checker.parse((directory / record["file"]).read_text(encoding="utf-8"))
            file_path = f"circuits/{directory.name}/{record['file']}"
            return load_rule("circuit_indexed_jpeg").module_text(
                algebraic, program, mapping, record["id"], file_path, GeneratorError)
        return algebraic.module_text(db, record, directory, GeneratorError)
    fields = load_rule("circuit_field_constants")
    if fields.applies(db, record, directory):
        return fields.module_text(db, record, directory, GeneratorError)
    cyc = load_rule("circuit_complex_constants")
    if cyc.applies(db, record, directory):
        return cyc.module_text(db, record, directory, GeneratorError)
    small = load_rule("circuit_small_instances")
    if small.applies(db, record):
        return small.module_text(sys.modules[__name__], db, record, directory)
    coordinate = load_rule("circuit_coordinate_maps")
    if coordinate.applies(db, record, directory):
        return coordinate.module_text(db, record, directory, GeneratorError)
    circuit = Circuit(db, record, directory)
    key, mapping = circuit.key, circuit.mapping
    # a definition with a hypothesis on its field, such as its characteristic, needs the general rule's statement
    if circuit.values or mapping["formalization"]["module"] not in DEDICATED_MODULES or \
            re.search(r"\[CharP ", declaration(mapping, "the statement")["source"].split(":=")[0]):
        return general_module(circuit)
    decl = declaration(mapping, "the statement")
    if decl["name"] == "Catalogue.pureOctonionCrossProduct" and \
            load_rule("circuit_indexed_cayley").matches(circuit.program, 3, "cross", False):
        return general_module(circuit)
    helpers = None if circuit.divides else structure_constant_product(mapping, circuit.objects)
    if helpers is not None:
        return product_module(circuit, helpers)
    found = signature(decl)
    if found is None:
        raise GeneratorError(f"{key}: the generator has no proof rule for the Lean definition of {mapping['id']}, "
                             f"{decl['name']}, whose explicit arguments are not one ring")
    cls, _, lean_type = found
    polynomial = re.fullmatch(rf"Fin (?P<d>{NAT}) → MvPolynomial \(Fin (?P<n>{NAT})\) \w+", lean_type)
    rational = re.fullmatch(rf"Fin (?P<d>{NAT}) → StraightLine\.Division\.RatFun (?P<n>{NAT}) \w+", lean_type)
    if polynomial and not circuit.divides:
        return polynomial_module(circuit, cls, polynomial["d"], polynomial["n"])
    if rational and circuit.divides:
        return rational_module(circuit, rational["d"], rational["n"])
    if circuit.divides:
        raise GeneratorError(f"{key}: the program divides, and the generator has proof rules with divisions only for "
                             f"rational maps, whose Lean type is Fin d → RatFun n F")
    spaces = split_linear(lean_type, found[1])
    if len(spaces) == len(mapping["inputs"]) + 1:
        return multilinear_module(circuit, cls, spaces)
    raise GeneratorError(f"{key}: the generator has no proof rule for the Lean definition of {mapping['id']}, "
                         f"{decl['name']} : {lean_type}")


# the general rule: maps with parameters, and maps of objects without dedicated support lemmas

# the modules whose maps the rules above prove with the dedicated lemmas of Circuits.Support.Hypercomplex
DEDICATED_MODULES = frozenset({
    "Catalogue.Quaternions", "Catalogue.Biquaternions", "Catalogue.DualQuaternions", "Catalogue.Octonions",
    "Catalogue.BicomplexNumbers", "Catalogue.Pentarnions", "Catalogue.NaturalMaps.AdditionsHypercomplex",
    "Catalogue.Maps.PureQuaternionMultiplication"})
# the names of the database's parameters for the Greek letters of Lean binders
PARAMETER_NAMES = {"δ": "delta", "β": "beta", "ξ": "xi", "ζ": "zeta", "α": "alpha", "θ": "theta", "ω": "omega",
                   "Φ": "Phi", "λ": "lambda", "lam": "lambda", "ℓ": "l", "γ": "gamma", "ε": "epsilon", "μ": "mu", "ν": "nu",
                   "α₁": "alpha1", "α₂": "alpha2"}
# the lemmas that write the elements, products, and coordinates of an algebra `StructAlg R T` explicitly
STRUCT_ALG_LEMMAS = ["structAlg_sum_smul_basis", "StructAlg.basis_repr", "StructAlg.mul_apply",
                     "structAlg_equivFun_symm_apply_apply"]
# the lemmas that write the coordinates of products in any basis through the structure constants, and the lemmas
# that evaluate the structure constants for the Lean type of an object
BASIS_LEMMAS = ["repr_mul_eq_structureTensor", "Module.Basis.repr_sum_self"]
STRUCTURE_CONSTANTS = {
    "MonoidAlgebra": ["structureTensor_monoidAlgebra_reindex", "Equiv.symm_symm", "Multiplicative.toAdd_symm_eq",
                      "ofAdd_add"],
}
QUOTIENT_LEMMAS = ["structureTensor_monicQuotientBasis", "Nat.cast_ofNat", "Fin.val_zero", "Fin.val_one",
                   "Fin.val_two"]
QUATERNION_ALGEBRA_LEMMAS = ["quaternionAlgebra_sum_smul_basis", "quaternionAlgebra_repr"]
# the Lean types of objects whose coordinate vectors the general rule indexes by the basis's own size expression;
# none at present, since numerals serve every proof rule
EXPRESSION_INDEXED = frozenset()
# the lemmas that write the elements and coordinates of matrices explicitly, for the first stage and the evaluation
MATRIX_LEMMAS = ["matrix_sum_smul_basis_reindex", "matrix_basis_repr_reindex", "finProdFinEquiv_pair"]
MATRIX_EVALUATE = ["Matrix.mul_apply", "Matrix.of_apply", "Matrix.transpose_apply", "Matrix.trace_fin_two",
                   "Matrix.trace_fin_three", "Matrix.det_fin_two", "Matrix.det_fin_three", "Matrix.sub_apply",
                   "Matrix.add_apply", "Matrix.smul_apply", "Matrix.neg_apply", "finProdFinEquiv_symm_apply",
                   "Fin.divNat", "Fin.modNat", "Matrix.mulVec", "dotProduct", "Matrix.adjugate_fin_two",
                   "Matrix.adjugate_fin_three"]
# the trace form and the norm polynomial: the lemmas of the first stage and of the evaluation, and the largest
# dimension whose determinant the evaluation expands
TRACE_LEMMAS = (["traceForm_apply"], ["traceForm_apply"])
NORM_LEMMAS = (["normPolynomial", "mulMatrixPolynomial"],
               ["Matrix.det_succ_row_zero", "Matrix.det_fin_zero", "Matrix.submatrix_apply", "Matrix.of_apply",
                "Fin.succAbove_zero", "Fin.succ_succAbove_zero", "Fin.succ_succAbove_succ", "Fin.sum_univ_succ"])
NORM_DIMENSION = 6
# the certificate of an output with rational coefficients, which the closing proves over a field without one
RATIONAL = "rational"
SUPPORT_GENERAL = "Circuits.Support.General"
# the support module for the maps of algebras given by structure constants that apply linear maps given on the basis
SUPPORT_EVALUATION = "Circuits.Support.Evaluation"
# the lemmas that evaluate a sign `(-1) ^ n` once `decide` settles the parity of `n`
SIGN_LEMMAS = ["Even.neg_one_pow", "Odd.neg_one_pow"]
# the lemmas that evaluate linear maps given on a basis, bilinear maps given by formulas or tensors, and finite sums
# and products over `Fin n`
GENERAL_EVALUATE = ["map_sum", "map_smul", "Module.Basis.constr_basis", "Finset.sum_apply", "Pi.smul_apply", "smul_eq_mul",
                    "StructAlg.basis_apply", "StructAlg.smul_apply", "LinearMap.mk₂_apply", "tensorBilin_apply",
                    "OpenTanuki.Tensor.eval", "Fin.prod_univ_succ", "Module.Basis.constr_apply_fintype", "Module.Basis.equivFun_apply",
                    "Module.Basis.repr_self", "Finsupp.single_apply", "Finsupp.smul_apply",
                    "Finsupp.coe_finsetSum", "cross_apply", "map_mul", "map_pow", "MvPolynomial.eval_X",
                    "MvPolynomial.eval_C", "Matrix.of_apply", "Matrix.det_fin_two", "Matrix.det_fin_three"]
# the framework's definitions that the general rule unfolds when an object's definition names them
FRAMEWORK_UNFOLD = {"Tensor.cayleyDickson": ["OpenTanuki.Tensor.cayleyDickson", "OpenTanuki.cdSign"],
                    "cdSign": ["OpenTanuki.cdSign"],
                    "slBracket": ["OpenTanuki.Tensor.slBracket", "OpenTanuki.Tensor.slCoord",
                                  "OpenTanuki.Tensor.slBasis", "OpenTanuki.Tensor.offDiagonalPositions",
                                  "Matrix.mul_apply", "Matrix.sub_apply"]}
FRAMEWORK_TENSORS = frozenset({"polyMul", "matMul", "cyclicConvolution", "directSum", "kronPow", "gametic", "zygotic",
                               "spinFactor", "powerIndex", "heisenberg", "almostAbelian", "nullFiliform",
                               "nullFiliformZinbiel", "nullFiliformLeibniz", "filiformLeibniz", "leibnizL34",
                               "zinbielZ44", "zinbielZ45", "simMatMul", "dyadicConvolution", "oneLayerBoundary"})
# declarations that the general rule never unfolds: the helpers that the dedicated lemmas read
KEPT_FOLDED = frozenset({"StructAlg", "Tensor", "diagonalPolynomial", "bilinearTensor", "structureTensor",
                         "tensorBilin", "monicQuotientBasis", "upperCoord", "lowerCoord", "strictCoord", "traceForm"})
# the indices of the coordinates of structured square matrices among the positions in row-major order: the helper,
# the relation between the row `i` and the column `j` that its proof argument states, and the positions it counts
COORDINATE_HELPERS = {"upperCoord": ("{i} ≤ {j}", lambda i, j: i <= j),
                      "lowerCoord": ("{j} ≤ {i}", lambda i, j: j <= i),
                      "strictCoord": ("{i} < {j}", lambda i, j: i < j)}
# the matrices with given coordinates, and the coordinate helpers that their entries read
MATRICES_OF_COORDINATES = {"upperOfCoords": ["upperCoord"], "lowerOfCoords": ["lowerCoord"],
                           "symmetricOfCoords": ["upperCoord"], "skewOfCoords": ["strictCoord"],
                           "diagSkewOfCoords": ["upperCoord"], "denseOfCoords": []}
MATRIX_PRODUCT_LEMMAS = ["Matrix.mul_apply", "Matrix.mulVec", "dotProduct", "min_def", "max_def", "finProdFinEquiv_pair"]
KEPT_PREFIXES = ("StructAlg.", "Tensor.", "Hypercomplex.")
# the helpers under these prefixes that no lemma reads, which the general rule unfolds
UNFOLDED_HELPERS = frozenset({"Hypercomplex.tensorOfBilin"})
LEAN_HEADER = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:(?:noncomputable|private|protected|partial|unsafe|scoped|nonrec)\s+)*"
                         r"(def|abbrev|theorem|lemma|instance|structure|class|inductive|irreducible_def)\s+"
                         r"(?:\([^)]*\)\s*)?([^\s:(\[{]+)?")


class LeanIndex:
    """The top-level declarations of the catalogue's Lean definitions under definitions/Catalogue, by full name, with
    their kind, their source, and the namespaces in which their names resolve."""

    def __init__(self):
        self.decls = {}
        for path in sorted((ROOT / "definitions" / "Catalogue").rglob("*.lean")):
            self.read(path.read_text(encoding="utf-8"))

    def read(self, text):
        lines, spaces, opened, i = text.split("\n"), [], [], 0
        while i < len(lines):
            line = lines[i]
            found = re.match(r"^namespace\s+(\S+)", line)
            if found:
                spaces.append(found[1])
                i += 1
                continue
            found = re.match(r"^end\s+(\S+)", line)
            if found and spaces and spaces[-1] == found[1]:
                spaces.pop()
                i += 1
                continue
            found = re.match(r"^open\s+([^\n]*?)(?:\s+in)?\s*$", line)
            if found:
                opened += [n for n in found[1].split() if re.fullmatch(r"[\w.]+", n)]
            found = LEAN_HEADER.match(line)
            if not found or not found[2]:
                i += 1
                continue
            end = i + 1
            while end < len(lines) and (not lines[end] or lines[end][0] in " \t)]}|"):
                end += 1
            name = found[2]
            full = name.removeprefix("_root_.") if name.startswith("_root_.") else ".".join([*spaces, name])
            self.decls.setdefault(full, (found[1], "\n".join(lines[i:end]), tuple(spaces), tuple(opened)))
            i = end

    def lookup(self, token, spaces, opened=()):
        """The full name of a declaration that a token names inside the given namespaces, or None."""
        prefixes = [".".join(spaces[:k]) for k in range(len(spaces), -1, -1)]
        prefixes += [o for o in opened] + [f"Catalogue.{o}" for o in opened]
        for prefix in prefixes:
            full = f"{prefix}.{token}" if prefix else token
            if full in self.decls:
                return full
        return None

    def closure(self, roots):
        """The definitions of the catalogue that the given declarations use, directly or through one another, other
        than theorems, instances, structures, and type-valued definitions, in the order in which they are found."""
        found, queue, seen = [], list(roots), set(roots)
        while queue:
            name = queue.pop(0)
            kind, source, spaces, opened = self.decls[name]
            body = re.split(r":=|\bwhere\b", source, maxsplit=1)[-1]
            for token in re.findall(r"[A-Za-z_][\w.']*", body):
                full = self.lookup(token, spaces, opened)
                if full is None or full in seen:
                    continue
                seen.add(full)
                kind2, source2, _, _ = self.decls[full]
                if kind2 in ("def", "abbrev") and not self.unfoldable(full) and \
                        short(full) not in KEPT_FOLDED and not short(full).startswith(KEPT_PREFIXES):
                    # a type: its definition names the structure tensor, which the evaluation unfolds
                    queue.append(full)
                    continue
                if not self.unfoldable(full):
                    continue
                found.append(full)
                queue.append(full)
        self.visited = seen
        return found

    def unfoldable(self, name):
        """Whether the general rule unfolds a declaration: a definition that is not a type and not one of the helpers
        that the support lemmas read."""
        kind, source, _, _ = self.decls[name]
        if kind not in ("def", "abbrev") or short(name) in KEPT_FOLDED or \
                short(name).startswith(KEPT_PREFIXES) and short(name) not in UNFOLDED_HELPERS:
            return False
        return re.search(r":\s*Type[\s_*u]*:=", source) is None

    def is_tensor(self, name):
        """Whether a definition of the catalogue is a structure tensor or a bilinear map that defines one."""
        found = split_signature({"name": name, "source": self.decls[name][1]})
        return found is not None and re.match(r"(?:OpenTanuki\.)?Tensor\b|\(Fin \S+ → \w+\) →ₗ", found[1]) is not None

    def type_head(self, name, depth=0):
        """The head of the definition of a type of the catalogue, through abbreviations: `StructAlg`,
        `MonoidAlgebra`, `AdjoinRoot`, or another name outside the catalogue."""
        if name not in self.decls or depth > 6:
            return None
        source = self.decls[name][1]
        body = re.split(r":=", source, maxsplit=1)[-1].strip()
        head = re.match(r"\(?([\w.']+)", body)
        if not head:
            return None
        full = self.lookup(head[1], self.decls[name][2], self.decls[name][3])
        if full is None or full == name:
            return head[1]
        if short(full) in KEPT_FOLDED:
            return short(full)
        return self.type_head(full, depth + 1) or head[1]

    def is_struct_alg(self, name):
        """Whether a type of the catalogue is an algebra `StructAlg R T`, directly or through abbreviations."""
        return self.type_head(name) == "StructAlg"


def split_binders(text):
    """The binder groups of a Lean signature as (bracket, names, type) triples."""
    out, i = [], 0
    pairs = {"(": ")", "[": "]", "{": "}", "⦃": "⦄"}
    while i < len(text):
        c = text[i]
        if c.isspace():
            i += 1
            continue
        if c not in pairs:
            raise GeneratorError(f"cannot read the binders {text!r}")
        depth, j = 0, i
        while j < len(text):
            if text[j] in pairs:
                depth += 1
            elif text[j] in pairs.values():
                depth -= 1
                if depth == 0:
                    break
            j += 1
        inner = text[i + 1:j].strip()
        if c == "[":
            out.append(("[", [], inner))
        else:
            names, _, kind = inner.partition(" : ")
            out.append((c, names.split(), kind.strip()))
        i = j + 1
    return out


def split_signature(decl, inferred_type=None):
    """The binders and the type of a declaration, or None when it states no type."""
    name = re.escape(decl["name"].rsplit(".", 1)[-1])
    found = re.search(rf"\b(?:def|abbrev)\s+(?:[\w.']+\.)?{name}(?![\w'])", decl["source"])
    if not found:
        return None
    s, depth, i = decl["source"][found.end():], 0, 0
    while i < len(s):
        if s[i] in "([{⦃":
            depth += 1
        elif s[i] in ")]}⦄":
            depth -= 1
        elif depth == 0 and s.startswith(":=", i):
            if inferred_type is not None and s[i + 2:].lstrip().startswith("StructAlg.unitInverseRational "):
                return re.sub(r"\s+", " ", s[:i]).strip(), inferred_type
            return None
        elif depth == 0 and s[i] == ":":
            break
        i += 1
    rest, depth, j = s[i + 1:], 0, 0
    while j < len(rest):
        if rest[j] in "([{":
            depth += 1
        elif rest[j] in ")]}":
            depth -= 1
        elif depth == 0 and (rest.startswith(":=", j) or re.match(r"where\b", rest[j:]) and not rest[j - 1].isalnum()):
            break
        j += 1
    return re.sub(r"\s+", " ", s[:i]).strip(), re.sub(r"\s+", " ", rest[:j]).strip()


def lean_value(value):
    if isinstance(value, bool):
        return "true" if value else "false"
    if isinstance(value, int):
        return f"({value})" if value < 0 else str(value)
    if isinstance(value, str) and re.fullmatch(r"[\w^+*.\-]+", value):
        # a polynomial in `x`, a matrix of digits, or another compact value of the worklist, written as it is
        return value
    raise GeneratorError(f"the parameter value {value!r} has no Lean form in the generator")


def parenthesized(text):
    """Whether a Lean expression is one pair of parentheses around the rest."""
    if not text.startswith("(") or not text.endswith(")"):
        return False
    depth = 0
    for i, ch in enumerate(text):
        depth += ch == "("
        depth -= ch == ")"
        if depth == 0 and i < len(text) - 1:
            return False
    return True


def parameter_literal(value):
    return value["literal"] if isinstance(value, dict) and value.keys() == {"literal"} else value


def element_value(value, kind, ring_binder, values):
    """The Lean text of a parameter value that is an element of the base ring (an integer) or a polynomial in `X`
    with integer coefficients over it (a string such as `X^4 + X + 1`), typed by the binder's kind, or None."""
    value = parameter_literal(value)
    ring = values.get(ring_binder, ring_binder) if ring_binder else None
    if ring and kind in (ring, ring_binder, f"({ring})") and isinstance(value, int) and not isinstance(value, bool):
        return f"({value} : {ring})"
    if ring and re.fullmatch(rf"\(?(?:{re.escape(ring)}|{re.escape(ring_binder)})\)?ˣ", kind.strip()) and value in (1, -1):
        # a unit of the base ring: 1 or -1
        return f"({value} : {ring}ˣ)"
    kind = kind.strip()
    if kind.startswith("Matrix "):
        if value == "nilpotent shift" and re.fullmatch(r"Matrix \(Fin \(4 - 1\)\) \(Fin \(4 - 1\)\) .+", kind):
            value = "000.100.010"
        elif value == "adjacency matrix of C_4" and re.fullmatch(r"Matrix \(Fin 4\) \(Fin 4\) .+", kind):
            value = "0101.1010.0101.1010"
    digits = str(value) if isinstance(value, (str, int)) and re.fullmatch(r"\d+(?:\.\d+)*", str(value)) else None
    pairs = re.fullmatch(r"(?:Fin (\d+) → |Finset \()Fin (\d+) × Fin (\d+)\)?", kind)
    if pairs and digits and all(len(t) == 2 for t in digits.split(".")):
        # a list or a set of positions, each written as its row and column counted from 1
        items = [(int(t[0]) - 1, int(t[1]) - 1) for t in digits.split(".")]
        if all(i < int(pairs[2]) and j < int(pairs[3]) for i, j in items):
            body = ", ".join(f"({i}, {j})" for i, j in items)
            if kind.startswith("Fin ") and len(items) == int(pairs[1]):
                return f"(![{body}] : {kind})"
            if kind.startswith("Finset"):
                return f"({{{body}}} : {kind})"
    tuple_ = re.fullmatch(r"Fin (\d+) → ℕ", kind)
    if tuple_ and digits and "." not in digits and len(digits) == int(tuple_[1]):
        return f"(![{', '.join(digits)}] : {kind})"
    table = re.fullmatch(r"\(Fin (\d+) → ZMod 2\) → \(?Fin 1 → ZMod 2\)?", kind)
    if table and digits and "." not in digits and len(digits) == 2 ** int(table[1]):
        # a Boolean function given by its table, the first input bit the highest
        n = int(table[1])
        points = [f"x = ![{', '.join(format(i, f'0{n}b'))}]" for i, b in enumerate(digits) if b == "1"]
        condition = " ∨ ".join(points) if points else "False"
        return f"(fun x => ![if {condition} then 1 else 0] : {kind})"
    matrix = re.fullmatch(r"Matrix \(Fin (\d+|\([^()]*\))\) \(Fin (\d+|\([^()]*\))\) (.+)", kind.strip())
    if matrix and isinstance(value, (str, int)) and re.fullmatch(r"\d+(?:\.\d+)*", str(value)):
        # a matrix written as its rows of one-digit entries, separated by dots
        rows = str(value).split(".")
        size = [nat_expression(re.sub(r"^\((.*)\)$", r"\1", t)) for t in (matrix[1], matrix[2])]
        if len(rows) == 1 and all(n is not None and n > 0 for n in size) and len(rows[0]) == size[0] * size[1]:
            width = size[1]
            rows = [rows[0][i:i + width] for i in range(0, len(rows[0]), width)]
        if len(rows) == size[0] and all(len(r) == size[1] for r in rows):
            entries = "; ".join(", ".join(r) for r in rows)
            return f"(!![{entries}] : {kind.strip()})"
    if kind.startswith("AdjoinRoot ") and value == "x":
        return f"(AdjoinRoot.root {kind.removeprefix('AdjoinRoot ')})"
    polynomial = re.fullmatch(r"(?:Polynomial\s+(.+)|(.+)\[X\])", kind.strip())
    if polynomial and isinstance(value, str):
        names = {v.casefold() for v in re.findall(r"\b[xy]\b", value, re.I)}
        coefficients = univariate(re.sub(r"\b[xy]\b", "X", value, flags=re.I)) if len(names) <= 1 else None
        if coefficients is not None:
            return f"({polynomial_text(coefficients)} : Polynomial {polynomial[1] or polynomial[2]})"
    return None


def substitute(text, values):
    """A Lean expression with each parameter name replaced by its value."""
    if not values:
        return text
    pattern = re.compile(r"(?<![\w.'])(" + "|".join(re.escape(n) for n in sorted(values, key=len, reverse=True)) +
                         r")(?![\w'])")
    return pattern.sub(lambda m: values[m[1]], text)


def without_type_ascription(text):
    """Read the value of a Lean term, dropping its outer type annotation."""
    text = text.strip()
    if text.startswith("(") and text.endswith(")") and len(application_args(f"value {text}")[1]) == 1:
        text = text[1:-1].strip()
    depth = 0
    for i, character in enumerate(text):
        if character in "([{":
            depth += 1
        elif character in ")]}":
            depth -= 1
        elif character == ":" and depth == 0:
            return text[:i].rstrip()
    return text


def numeral_zmod(text):
    """Write a concrete residue ring with its modulus as a numeral."""
    def simplify(match):
        modulus = nat_expression(match[1])
        return f"ZMod {modulus}" if modulus is not None else match[0]

    return re.sub(r"ZMod \(([0-9\s+*^/-]+)\)", simplify, text)


def nat_expression(text):
    """The value of a Lean expression for a natural number built from numerals, `+`, `-`, `*`, `/`, `^`, and
    parentheses, with the truncated subtraction and the floor division of the natural numbers, or None."""
    if not re.fullmatch(r"[\d\s+*^()/-]+", text):
        return None
    tokens = re.findall(r"\d+|[-+*/^()]", text)
    position = [0]

    def peek():
        return tokens[position[0]] if position[0] < len(tokens) else None

    def take():
        position[0] += 1
        return tokens[position[0] - 1]

    def atom():
        t = take()
        if t == "(":
            v = expression()
            take()
            return v
        return int(t)

    def power():
        b = atom()
        if peek() == "^":
            take()
            return b ** power()
        return b

    def product():
        v = power()
        while peek() in ("*", "/"):
            op = take()
            w = power()
            v = v * w if op == "*" else (v // w if w else 0)
        return v

    def expression():
        v = product()
        while peek() in ("+", "-"):
            op = take()
            w = product()
            v = v + w if op == "+" else max(v - w, 0)
        return v

    try:
        return expression()
    except (IndexError, ValueError):
        return None


def application_args(text):
    """The head and the arguments of a Lean application such as `CliffordAlgebras 0 2 R` or `Foo (n + 1) R`."""
    tokens, depth, current = [], 0, ""
    for c in text.strip():
        if c == " " and depth == 0:
            if current:
                tokens.append(current)
            current = ""
            continue
        depth += {"(": 1, ")": -1, "[": 1, "]": -1}.get(c, 0)
        current += c
    if current:
        tokens.append(current)
    return tokens[0], tokens[1:]


def univariate(text):
    """A polynomial in `X` with integer coefficients, written in Lean with `Polynomial.X` or `X`, numerals, `+`, `-`,
    `*`, `^`, `Polynomial.C`, and parentheses, as its list of coefficients from the constant term up, or None."""
    text = re.sub(r"\bPolynomial\.", "", text)
    tokens = re.findall(r"\d+|[A-Za-z_]\w*|[-+*^()]|\S", text)
    position = [0]

    def peek():
        return tokens[position[0]] if position[0] < len(tokens) else None

    def take():
        position[0] += 1
        return tokens[position[0] - 1]

    def add(a, b, sign=1):
        out = [0] * max(len(a), len(b))
        for i, c in enumerate(a):
            out[i] += c
        for i, c in enumerate(b):
            out[i] += sign * c
        return out

    def mul(a, b):
        out = [0] * (len(a) + len(b) - 1) if a and b else []
        for i, c in enumerate(a):
            for j, e in enumerate(b):
                out[i + j] += c * e
        return out

    def atom():
        t = take()
        if t == "(":
            v = expression()
            if take() != ")":
                raise ValueError
            return v
        if t in ("X", "x"):
            return [0, 1]
        if t == "C":
            return atom()
        if t is not None and t.isdigit():
            return [int(t)]
        raise ValueError

    def power():
        b = atom()
        if peek() == "^":
            take()
            e = take()
            if not e.isdigit():
                raise ValueError
            out = [1]
            for _ in range(int(e)):
                out = mul(out, b)
            return out
        return b

    def product():
        v = power()
        while peek() == "*":
            take()
            v = mul(v, power())
        return v

    def expression():
        if peek() == "-":
            take()
            v = add([], product(), -1)
        else:
            v = product()
        while peek() in ("+", "-"):
            op = take()
            v = add(v, product(), 1 if op == "+" else -1)
        return v

    try:
        v = expression()
    except (ValueError, IndexError, AttributeError):
        return None
    if position[0] != len(tokens):
        return None
    while v and v[-1] == 0:
        v.pop()
    return v


def remainder(n, g):
    """The quotient and the remainder of `X^n` on division by the monic integer polynomial `g`."""
    d = len(g) - 1
    rest = [0] * n + [1]
    quotient = [0] * max(n - d + 1, 1)
    for k in range(n, d - 1, -1):
        c = rest[k]
        if c:
            quotient[k - d] = c
            for i, e in enumerate(g):
                rest[k - d + i] -= c * e
    return quotient, (rest[:d] + [0] * d)[:d]


def polynomial_text(coefficients):
    """A polynomial with integer coefficients as Lean text in `Polynomial.X` and `Polynomial.C`."""
    terms = []
    for i, c in enumerate(coefficients):
        if not c:
            continue
        x = "1" if i == 0 else ("Polynomial.X" if i == 1 else f"Polynomial.X ^ {i}")
        body = x if abs(c) == 1 and i else (f"Polynomial.C {abs(c)}" if i == 0 and abs(c) != 1 else
                                             (x if i == 0 else f"Polynomial.C {abs(c)} * {x}"))
        terms.append(("-" if c < 0 else "+", body))
    if not terms:
        return "0"
    text = ("-" if terms[0][0] == "-" else "") + terms[0][1]
    for sign, body in terms[1:]:
        text += f" {sign} {body}"
    return text


def quotient_power_facts(g, basis_text, powers, modulus_rewrites=()):
    """Prove power coordinates by checking polynomial division in Lean."""
    lines, names = [], []
    for n in powers:
        q, r = remainder(n, g)
        name = f"hX{n}"
        vector = "![" + ", ".join(str(c) for c in r) + "]"
        lines.append(wrap(f"  have {name} : ∀ k, basisPowCoord ({basis_text}) {n} k = {vector} k := fun k =>", 6))
        lines.append(wrap(f"    monicQuotientBasis_repr_mk_of_dvd _ _ _ _ _ _ (Dvd.intro ({polynomial_text(q)}) "
                          f"(by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, "
                          f"Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ, map_one, map_zero, map_neg, "
                          f"map_ofNat{', Units.val_neg, Units.val_one' if 'ˣ' in basis_text else ''}"
                          f"{''.join(', ' + rule for rule in modulus_rewrites)}]; ring)) k", 6))
        names.append(name)
    return lines, names


def quotient_residue_facts(g, powers, modulus):
    """Check reductions of the coefficients obtained by polynomial division."""
    entries = {value for n in powers for value in remainder(n, g)[1]}
    lines, names = [], []
    for value in sorted(c for c in entries if not 0 <= c < modulus):
        name = f"hResidue{len(names)}"
        lines.append(f"  have {name} : ({value} : ZMod {modulus}) = {value % modulus} := by decide")
        names.append(name)
    return lines, names


def quotient_remainder_facts(g, modulus, powers):
    lines = [wrap(f"  have hModulusDegree : ({modulus}).degree = {len(g) - 1} := by compute_degree!", 6)]
    names = []
    for power in powers:
        q, r = remainder(power, g)
        name = f"hRem{power}"
        lines.append(wrap(f"  have {name} : Polynomial.X ^ {power} %ₘ {modulus} = {polynomial_text(r)} :=", 6))
        lines.append(wrap(f"    (Polynomial.div_modByMonic_unique ({polynomial_text(q)}) ({polynomial_text(r)}) "
                          f"(by monicity!) ⟨by ring, by rw [hModulusDegree]; compute_degree!; all_goals norm_num⟩).2",
                          6))
        names.append(name)
    small = [name for name in names if name in ("hRem0", "hRem1")]
    if small:
        lines.append("  simp only [pow_zero, pow_one] at " + " ".join(small))
    return lines, names


def degree_one_basis_facts(modulus, ring, side_conditions="(by quotient_side) (by quotient_side)"):
    """Write the coordinates of one in a quotient with a one-element power basis."""
    basis = f"monicQuotientBasis {modulus} 1 {side_conditions}"
    return [
        wrap(f"  have hBasisZero : ({basis}) (0 : Fin 1) = 1 := by", 6),
        "    simp [monicQuotientBasis_apply]",
        wrap(f"  have hOne : ({basis}).repr 1 (0 : Fin 1) = (1 : {ring}) := by", 6),
        "    rw [← hBasisZero]",
        "    simp [Finsupp.single_apply]",
    ]


def unit_tensor_instance(inst, d):
    """A table for a catalogue tensor used by an inverse with an inferred type."""
    modulus, m = inst.values.get("g"), inst.values.get("m")
    g = univariate(without_type_ascription(modulus or ""))
    ring = f"({inst.ring_type})" if " " in inst.ring_type else inst.ring_type
    small = load_rule("circuit_small_tensor_inverses").product_coefficients(inst, d, ring)
    if small:
        return small
    if inst.name == "fominKirillovE3DeformationInverse" and d == 12:
        tensor = fomin_integer_tensor(inst)
        expression = f"FominKirillovE3Deformations.tensor {ring} {inst.values['α₁']} {inst.values['α₂']}"
        return {"tensor": tensor, "identity": [1] + [0] * (d - 1), "unit_tensor": expression,
                "tensor_facts": fomin_coordinate_table(inst, ring, tensor), "tensor_theorem": "hTable"}
    skew_maps = {"truncatedSkewPolynomialMultiplication", "truncatedSkewPolynomialSquaring",
                 "truncatedSkewPolynomialInverse"}
    if inst.name in skew_maps and m == "1" and g == [0, 1]:
        n = inst.values.get("n")
        if n != str(d) or d > 6:
            raise GeneratorError(f"{inst.circuit.key}: the skew tensor dimension does not match the circuit")
        head = "TruncatedSkewPolynomialAlgebras.tensor"
        tensor = [[[int(i + j == o) for o in range(d)] for j in range(d)] for i in range(d)]
        expression = f"{head} 1 {n} {ring} {modulus} (by quotient_side) (by quotient_side)"
        facts = degree_one_basis_facts(modulus, ring)
        simp = [head, "TruncatedSkewPolynomialAlgebras.indexEquiv", "finProdFinEquiv_symm_apply",
                "Fin.divNat", "Fin.modNat", "hOne"]
        rows, columns = d, 1
    elif inst.name == "linearizedPolynomialInverse" and inst.ring_type == "ZMod 2" and \
            m == "2" and d == 4 and g and len(g) == 3 and g[-1] == 1:
        head = "LinearizedPolynomialAlgebras.tensor"
        expression = f"{head} 2 {ring} {modulus}"
        powers = sorted({a + b * 2 ** i for a in range(2) for b in range(2) for i in range(2)})
        facts, names = quotient_remainder_facts(g, modulus, powers)
        tensor = [
            [[remainder(i % 2 + (j % 2) * 2 ** (i // 2), g)[1][o % 2] if
              (i // 2 + j // 2) % 2 == o // 2 else 0 for o in range(d)] for j in range(d)]
            for i in range(d)
        ]
        simp = [head, "finProdFinEquiv_symm_apply", "Fin.divNat", "Fin.modNat", *names,
                "Polynomial.coeff_add", "Polynomial.coeff_sub", "Polynomial.coeff_neg",
                "Polynomial.coeff_X_pow", "Polynomial.coeff_X", "Polynomial.coeff_one"]
        rows, columns = 2, 2
    elif inst.name == "taftInverse" and inst.values.get("n") == "2" and d == 4 and \
            inst.circuit.values.get("zeta") == -1:
        head = "TaftAlgebras.tensor"
        expression = f"{head} 2 {ring} (-1)"
        tensor = [
            [[(-1) ** ((i % 2) * (j // 2)) if
              ((i // 2 + j // 2) % 2, i % 2 + j % 2) == divmod(o, 2) else 0
              for o in range(d)] for j in range(d)] for i in range(d)
        ]
        facts = []
        simp = [head, "Catalogue.HopfQuiverLocal.numbered", "Catalogue.HopfQuiverLocal.relTensor"]
        rows, columns = 2, 2
    else:
        raise GeneratorError(f"{inst.circuit.key}: no coefficient rule for the catalogue tensor of {inst.name}")
    coords = ", ".join(f"({i // columns}, {i % columns})" for i in range(d))
    facts += [f"  have hPos (i : Fin {d}) : (@finProdFinEquiv {rows} {columns}).symm i =",
              f"      (![{coords}] : Fin {d} → Fin {rows} × Fin {columns}) i := by",
              "    fin_cases i <;> decide"]
    return {"tensor": tensor, "identity": [1] + [0] * (d - 1), "unit_tensor": expression,
            "tensor_facts": facts, "tensor_simp": [*simp, "hPos"]}


def unit_tensor_proof(inverse, d, ring, applied, map_decl, closings):
    """Check the tensor, prove its unit, and identify its inverse by its defining linear system."""
    def vector(values):
        return "![" + ", ".join(values) + "]"

    if "tensor_theorem" in inverse:
        table = f"fun i j k => (values i j k : {ring})"
        verification = [f"    exact {inverse['tensor_theorem']} i j o"]
        table_simp = ", values, Int.cast_ofNat, Int.cast_one, Int.cast_zero, Int.cast_neg"
    else:
        table = vector([vector([vector(list(map(str, row))) for row in slab]) for slab in inverse["tensor"]])
        verification = ["    fin_cases i <;> fin_cases j <;> fin_cases o",
                        wrap_list("    all_goals simp [", ["T", "table", *inverse["tensor_simp"]], "]", 6)]
        table_simp = ""
    unit = vector(list(map(str, inverse["identity"])))
    proof = [
        *inverse["tensor_facts"],
        wrap(f"  let T : Tensor {d} {d} {d} {ring} := {inverse['unit_tensor']}", 6),
        wrap(f"  let table : Fin {d} → Fin {d} → Fin {d} → {ring} := {table}", 6),
        "  have ht (i j o) : T i j o = table i j o := by",
        *verification,
        f"  let e : StructAlg {ring} T := StructAlg.equivFun.symm {unit}",
        f"  have hleft (x : StructAlg {ring} T) : e * x = x := by",
        "    apply StructAlg.equivFun.injective",
        "    funext o",
        "    change (e * x) o = x o",
        "    rw [StructAlg.mul_apply]",
        "    fin_cases o",
        f"    all_goals simp [e, ht, table, Fin.sum_univ_succ{table_simp}]",
        f"  have hright (x : StructAlg {ring} T) : x * e = x := by",
        "    apply StructAlg.equivFun.injective",
        "    funext o",
        "    change (x * e) o = x o",
        "    rw [StructAlg.mul_apply]",
        "    fin_cases o",
        f"    all_goals simp [e, ht, table, Fin.sum_univ_succ{table_simp}]",
        f"  have hunital : _root_.IsUnital (StructAlg {ring} T) := "
        "⟨⟨e, fun x => ⟨hleft x, hright x⟩⟩⟩",
        f"  have hm : (StructAlg.genericMulMatrix T).mulVec (program (RatFun {d} {ring}) (vars {d} {ring})) =",
        f"      fun o => algebraMap {ring} _ (StructAlg.identityCoords T o) := by",
        "    funext o",
        "    rw [StructAlg.identityCoords_eq e hleft hright]",
        "    simp only [StructAlg.genericMulMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul,",
        "      StructAlg.equivFun_apply]",
        "    fin_cases o",
        f"    all_goals simp [ht, table, e, program, Fin.sum_univ_succ, div_eq_mul_inv{table_simp}]",
        *["  " + re.sub(r"^  case «", "  try case «", line) for line in closings],
        f"  have key : {applied} = program (RatFun {d} {ring}) (vars {d} {ring}) := by",
        f"    simp only [{map_decl}]",
        "    change StructAlg.unitInverseRational T = _",
        "    rw [StructAlg.unitInverseRational, ← hm, Matrix.mulVec_mulVec,",
        "      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (StructAlg.det_genericMulMatrix_ne_zero hunital)),",
        "      Matrix.one_mulVec]",
        "  exact (congrFun key k).symm",
    ]
    if "block_proof" in inverse:
        start = next(i for i, line in enumerate(proof) if line.startswith("  have hm :"))
        end = next(i for i, line in enumerate(proof) if line.startswith("  have key :"))
        proof[start:end] = inverse["block_proof"]
    return proof


class Instance:
    """A map of the catalogue at the parameter values that a circuit fixes: the application of its Lean definition,
    its base ring and the hypotheses on it, the Lean types of its spaces, and the lemmas that evaluate it."""

    def __init__(self, circuit, index):
        self.circuit, self.index = circuit, index
        mapping, key = circuit.mapping, circuit.key
        self.decl = declaration(mapping, "the statement")
        self.name = short(self.decl["name"])
        inferred_type = None
        if circuit.divides and len(circuit.sizes) == 2:
            n, d = circuit.sizes
            inferred_type = f"Fin {d} → StraightLine.Division.RatFun {n} {mapping['base_ring']}"
        found = split_signature(self.decl, inferred_type=inferred_type)
        if found is None:
            raise GeneratorError(f"{key}: the Lean definition {self.decl['name']} of {mapping['id']} states no type")
        binders, self.lean_type = found
        base = mapping["base_ring"]
        ring = f"({circuit.fixed_ring})" if circuit.fixed_ring else circuit.ring
        self.values, self.cls, self.hypotheses, args, self.ring_binder = {}, None, [], [], None
        self.parameter_binders = []
        self.parameter_definitions = []
        self.prime_facts = set()
        self.map_units = set()
        stated = {PARAMETER_NAMES.get(n, n): v for n, v in circuit.values.items()}
        if self.name == "monomial" and "exponents" in stated:
            stated["a"] = stated["exponents"]
        # a Lean binder spelled as the database's name without its underscore, such as `Da` for `D_a`
        stated.update({n.replace("_", ""): v for n, v in circuit.values.items() if "_" in n and
                       n.replace("_", "") not in stated})
        groups = split_binders(binders)
        # the Lean name of the base ring: the type argument with a ring or field instance, whatever its name
        rings = [m[2] for b, _, k in groups if b == "[" for m in [re.fullmatch(r"(CommRing|Field) (\w+)", k)] if m]
        types = [n for b, ns, k in groups if b == "(" and re.fullmatch(r"Type[\s_*u]*", k) for n in ns]
        if base not in types and len([t for t in types if t in rings]) == 1:
            base = next(t for t in types if t in rings)
        for bracket, names, kind in groups:
            if bracket == "[":
                fixed = substitute(kind, self.values)
                prime = re.fullmatch(r"Fact (?:(\d+)\.Prime|\(Nat\.Prime (\d+)\))", fixed)
                if prime:
                    self.prime_facts.add(int(prime[1] or prime[2]))
                    continue
                found = re.fullmatch(r"(CommRing|Field) (\w+)", kind)
                if found and found[2] == self.ring_binder:
                    self.cls = found[1]
                elif self.ring_binder and re.search(rf"\b{re.escape(self.ring_binder)}\b", kind):
                    hypothesis = substitute(kind, {self.ring_binder: ring, **self.values})
                    self.hypotheses.append(hypothesis)
                    unit = re.fullmatch(rf"Invertible \((\d+) : {re.escape(ring)}\)", hypothesis)
                    if unit:
                        self.map_units.add(int(unit[1]))
                continue
            for name in names:
                if bracket in "{⦃":
                    if name == "v" and self.name.startswith("steinerLoopAlgebra") and stated.get("v") == 3:
                        self.values[name] = "3"
                    continue
                if re.fullmatch(r"Type[\s_*u]*", kind) and PARAMETER_NAMES.get(name, name) == base:
                    self.ring_binder = name
                    args.append(ring)
                    self.values[name] = ring
                elif self.name == "multilevelStructuredMatrixVectorProduct" and name in ("k", "P", "B") and \
                        all(parameter_literal(stated.get(k)) == v
                            for k, v in {"s": 1, "P": 4, "N": 2, "levels": "k2units"}.items()):
                    value = {"k": "(fun _ : Fin 1 => 2)", "P": "(fun _ : Fin 1 => 4)",
                             "B": f"(fun _ (t : Fin 4) => Matrix.single ((@finProdFinEquiv 2 2).symm t).1 "
                                  f"((@finProdFinEquiv 2 2).symm t).2 (1 : {ring}))"}[name]
                    self.values[name] = value
                    args.append(value)
                elif self.name == "displacementStructuredMatrixTimesDenseMatrix" and name == "L" and \
                        parameter_literal(stated.get("L")) == "steinZ" and stated.get("n") == 2:
                    args.append(f"(steinShiftEquiv {ring})")
                    self.parameter_definitions.extend(stein_shift_definition())
                elif self.name == "structureConstantMultiplication" and name == "c" and stated.get("d") == 4 and \
                        parameter_literal(stated.get("c")) == "NA⁴₂":
                    value = f"(nilpotentTable {ring})"
                    self.values[name] = value
                    args.append(value)
                    self.parameter_definitions += [
                        "/-- In the ordered basis the products 11, 12, 13, 21, and 33 are nonzero. -/",
                        "private def nilpotentTable (R : Type*) [CommRing R] (i j k : Fin 4) : R :=",
                        "  if (i, j, k) ∈ ([(0, 0, 1), (0, 1, 3), (0, 2, 3), (1, 0, 3), (2, 2, 3)] :",
                        "      List (Fin 4 × Fin 4 × Fin 4)) then 1 else 0",
                        "",
                    ]
                elif self.name == "nilpotentLieAlgdbBracket" and name == "t" and stated.get("n") == 4 and \
                        parameter_literal(stated.get("label")) == "L4.2":
                    value = f"(NilpotentLieAlgebrasLieAlgdb.deGraaf 4 2 (0 : {ring}))"
                    self.values[name] = value
                    args.append(value)
                elif self.name.startswith("steinerLoopAlgebra") and name == "t" and stated.get("v") == 3 and \
                        str(parameter_literal(stated.get("S"))) == "123":
                    self.values[name] = "steinerTriple"
                    args.append("steinerTriple")
                    self.parameter_definitions += [
                        "private def steinerTriple : OpenTanuki.Structures.SteinerTable 3 where",
                        "  table := OpenTanuki.Structures.OpTable.ofFn ![![0, 2, 1], ![2, 1, 0], ![1, 0, 2]]",
                        "  idempotent := by decide",
                        "  commutative := by decide",
                        "  cancel := by decide",
                        "",
                    ]
                elif name in circuit.free_parameters:
                    binder_type = substitute(kind, self.values)
                    if name == "g":
                        binder_type = f"Polynomial {self.values[self.ring_binder]}"
                    self.parameter_binders.append(f"({name} : {binder_type})")
                    args.append(name)
                    self.values[name] = name
                    if name == "g":
                        self.parameter_binders.extend(["(hDegree : g.degree ≤ 1)", "(hLead : g.coeff 1 = 1)"])
                        self.values.update(hdeg="hDegree", hcoeff="hLead")
                elif kind in ("ℕ", "Bool", "ℤ") and PARAMETER_NAMES.get(name, name) in stated:
                    value = lean_value(stated[PARAMETER_NAMES.get(name, name)])
                    self.values[name] = value
                    args.append(f"({value})" if kind == "ℤ" and value.startswith("-") else value)
                elif PARAMETER_NAMES.get(name, name) in stated and \
                        element_value(stated[PARAMETER_NAMES.get(name, name)], substitute(kind, self.values),
                                      self.ring_binder, self.values) is not None:
                    # an element of the base ring or a polynomial over it that the circuit fixes
                    value = element_value(stated[PARAMETER_NAMES.get(name, name)], substitute(kind, self.values),
                                          self.ring_binder, self.values)
                    self.values[name] = value
                    args.append(value)
                elif self.name in ("powerSeriesExponential", "powerSeriesLogarithm", "powerSeriesPower") and \
                        kind == "∀ k : ℕ, 0 < k → k < n → IsUnit (k : R)" and self.values["n"] == "5":
                    if not {2, 3}.issubset(circuit.assumed):
                        raise GeneratorError(f"{key}: the series at order five requires 2 and 3 to be units")
                    self.parameter_definitions += load_rule("circuit_power_series").unit_lemma(ring)
                    args.append(f"(seriesUnits {ring})")
                    self.values[name] = f"(seriesUnits {ring})"
                    self.hypotheses.extend(f"Invertible ({p} : {ring})" for p in (2, 3) if p not in circuit.primes)
                elif re.fullmatch(r"IsPrimitiveRoot \(-1 : [^()]+\) 2", substitute(kind, self.values)):
                    # -1 is a primitive square root of unity where 2 is invertible, which the theorem assumes
                    args.append("isPrimitiveRoot_neg_one_two")
                    self.values[name] = "isPrimitiveRoot_neg_one_two"
                    self.hypotheses.append(f"Invertible (2 : {ring})")
                elif re.search(r"\b(?:degree|natDegree|coeff|Monic)\b", kind) and \
                        any(re.search(rf"\b{re.escape(n)}\b", kind) for n in self.values):
                    # the degree, the leading coefficient, or the monicity of a polynomial that the circuit fixes;
                    # the types that take the proof as an argument take the same proof
                    args.append("(by quotient_side)")
                    self.values[name] = "(by quotient_side)"
                elif re.search(r"[<≤≠]|\bNat\.Prime\b", kind) and \
                        nat_expression(re.sub(r"[<≤≠]", "+", substitute(kind, self.values))) is not None:
                    # a side condition on the parameters, which `norm_num` proves at their values
                    args.append("(by norm_num)")
                else:
                    raise GeneratorError(f"{key}: the argument {name} : {kind} of {self.decl['name']} has no value "
                                         f"that the generator can write")
        if self.ring_binder is None:
            fixed = re.search(r"→ₗ\[([^\]]+)\]", self.lean_type)
            polynomial = re.search(r"(?:MvPolynomial|(?:StraightLine\.Division\.)?RatFun) (.+)$", self.lean_type)
            if fixed:
                self.ring_type = fixed[1].strip()
            elif polynomial:
                ring_arg = application_args("coefficients " + polynomial[1])[1][-1]
                self.ring_type = re.sub(r"^\((.*)\)$", r"\1", ring_arg)
            else:
                raise GeneratorError(f"{key}: the generator cannot read the base ring of {self.decl['name']}")
            while re.fullmatch(r"\((.*)\)", self.ring_type) and self.ring_type.count("(") == 1:
                self.ring_type = self.ring_type[1:-1]
            self.ring_type = numeral_zmod(substitute(self.ring_type, self.values))
            self.cls = "CommRing"
        else:
            self.ring_type = circuit.fixed_ring or ring
            if self.cls is None:
                raise GeneratorError(f"{key}: the base ring of {self.decl['name']} is no commutative ring or field")
        self.application = " ".join([self.name, *args])
        self.quotient_cache = {}
        self.tower_cache = {}
        self.lean_type = numeral_zmod(substitute(self.lean_type, self.values))

    def unfold(self, first=False):
        """The catalogue's definitions that the map's definition and the definitions of its objects use. For the
        first stage, which writes the elements of the objects in coordinates, the structure tensors stay folded, since
        the types of the objects contain them. The index's `visited` holds the names that the closure saw."""
        cache = self.__dict__.setdefault("unfold_cache", {})
        if first not in cache:
            cache[first] = (self.compute_unfold(first), set(self.index.visited))
        self.index.visited = set(cache[first][1])
        return list(cache[first][0])

    def compute_unfold(self, first):
        roots = [self.decl["name"]]
        for obj in self.circuit.objects:
            if obj:
                roots += [d["name"] for d in obj["formalization"]["declarations"] if d["name"] in self.index.decls]
        found = [n for n in roots[1:] if self.index.unfoldable(n)] + self.index.closure(roots)
        if first:
            found = [n for n in found if not self.index.is_tensor(n)]
        out = [short(n) for n in found if n != self.decl["name"]]
        if not first:
            sources = [self.index.decls[n][1] for n in [*roots, *found, *sorted(self.index.visited)]
                       if n in self.index.decls]
            for key, names in FRAMEWORK_UNFOLD.items():
                if any(key in source for source in sources):
                    out += names
            # the standard tensors of the framework that the definitions name, such as `Tensor.polyMul`
            for source in sources:
                for name in re.findall(r"(?<![\w.])(?:OpenTanuki\.)?Tensor\.([a-z]\w*)", source):
                    if name in FRAMEWORK_TENSORS:
                        out.append(f"OpenTanuki.Tensor.{name}")
        return unique(out)

    def structured_matrices(self):
        """For a map of structured square matrices whose `_apply` theorem writes it with matrices of given coordinates,
        such as `upperOfCoords`: that theorem, the definitions of those matrices, and the facts that give the index of
        each coordinate at the circuit's matrix sizes, decided from the positions in row-major order, with their names.
        None for every other map."""
        name = self.decl["name"] + "_apply"
        found = self.index.decls.get(name)
        if found is None or found[0] != "theorem":
            return None
        statement = re.split(r":=", found[1], maxsplit=1)[0]
        matrices = [m for m in MATRICES_OF_COORDINATES if re.search(rf"\b{m}\b", statement)]
        helpers = {h for m in matrices for h in MATRICES_OF_COORDINATES[m]}
        helpers |= {h for h in COORDINATE_HELPERS if re.search(rf"\b{h}\b", self.decl["source"])}
        if not matrices and not helpers:
            return None
        sizes = sorted({v for v in self.circuit.values.values() if isinstance(v, int) and 1 <= v <= 6})
        lines, names = [], []
        for helper in sorted(helpers):
            relation, holds = COORDINATE_HELPERS[helper]
            for n in sizes:
                positions = [(i, j) for i in range(n) for j in range(n) if holds(i, j)]
                for index, (i, j) in enumerate(positions):
                    fact = f"h{helper[0].upper()}{n}_{i}_{j}"
                    condition = relation.format(i=f"({i} : Fin {n})", j=j) if relation.startswith("{i}") else \
                        relation.format(j=f"({j} : Fin {n})", i=i)
                    lines.append(wrap(f"  have {fact} : ∀ h : {condition}, {helper} {n} {i} {j} h = "
                                      f"⟨{index}, by decide⟩ := by decide", 6))
                    names.append(fact)
        return short(name), [*matrices, *MATRIX_PRODUCT_LEMMAS], lines, names

    def matrix_positions(self):
        """The facts that give the number `c i + j` of each position `(i, j)` of `Fin r × Fin c` under
        `finProdFinEquiv`, decided, with their names: for objects of square matrices whose basis is numbered row by
        row, at the matrix size, and for maps that number pairs of indices this way, at every factorization of the
        sizes of their spaces. The positions carry the numbered index type as a numeral, which the general lemma
        about `finProdFinEquiv` does not match."""
        shapes = []
        for index, obj in enumerate(self.circuit.objects):
            if obj and self.index.type_head(declaration(obj, "x")["name"]) == "Matrix":
                n = math.isqrt(self.circuit.sizes[index])
                if n * n == self.circuit.sizes[index]:
                    shapes.append((n, n))
        if not shapes:
            self.unfold()
            names = [self.decl["name"], *self.index.visited]
            if any("finProdFinEquiv" in self.index.decls[n][1] for n in names if n in self.index.decls):
                shapes = [(r, size // r) for size in sorted(set(self.circuit.sizes)) if size <= 36
                          for r in range(2, size // 2 + 1) if size % r == 0]
        # a matrix that the circuit fixes is read at the positions of the coordinates, numbered back to pairs
        matrices = any("!![" in v for v in self.values.values() if isinstance(v, str))
        column_ring = self.name != "aesColumnRingAddition" and any(
            o and declaration(o, "the statement")["name"] == "Catalogue.AesColumnRing"
            for o in self.circuit.objects)
        if column_ring:
            shapes = [(4, 8)]
        inverse_positions = matrices or column_ring or self.name in ("linearizedPolynomialComposition",
                "truncatedPolynomialMultiplicationOverFieldExtensions") or \
            self.circuit.mapping["formalization"]["module"] == "Catalogue.JordanAlgebrasFullMatrices"
        if matrices:
            shapes += [(r, size // r) for size in sorted(set(self.circuit.sizes)) if size <= 8
                       for r in (1, size)]
        lines, names = [], []
        for r, c in unique(shapes):
            for i in range(r):
                for j in range(c):
                    name = f"hP{r}_{c}_{i}_{j}"
                    names.append(name)
                    lines.append(wrap(f"  have {name} : @DFunLike.coe (Fin {r} × Fin {c} ≃ Fin {r * c}) _ _ _ "
                                      f"finProdFinEquiv (({i} : Fin {r}), ({j} : Fin {c})) = {c * i + j} := by decide",
                                      6))
                    if inverse_positions:
                        name = f"hQ{r}_{c}_{c * i + j}"
                        names.append(name)
                        lines.append(wrap(f"  have {name} : @DFunLike.coe (Fin {r * c} ≃ Fin {r} × Fin {c}) _ _ _ "
                                          f"(@finProdFinEquiv {r} {c}).symm ({c * i + j} : Fin {r * c}) = "
                                          f"(({i} : Fin {r}), ({j} : Fin {c})) := by decide", 6))
        return lines, names

    def mentions(self, pattern):
        """Whether the map's definition, or a definition of the catalogue that it uses, contains the pattern."""
        self.unfold()
        names = [self.decl["name"], *self.index.visited]
        return any(re.search(pattern, re.split(r":=", self.index.decls[n][1], maxsplit=1)[-1])
                   for n in names if n in self.index.decls)

    def uses_constr(self):
        """Whether the map's definition, or a definition that it uses, gives a linear map on a basis."""
        self.unfold()
        names = [self.decl["name"], *self.index.visited]
        return any(re.search(r"\.constr\b", self.index.decls[n][1]) for n in names if n in self.index.decls)

    def uses(self, name):
        """Whether the map's definition names a declaration of the catalogue, directly or through the definitions
        that it uses."""
        self.unfold()
        return name in self.index.visited

    def lemmas(self):
        """The lemmas of the support modules that write the elements of the map's objects in coordinates, for the
        first stage and for the evaluation."""
        first, second = [], []
        for obj in self.circuit.objects:
            if not obj:
                continue
            name = declaration(obj, "the statement")["name"]
            head = self.index.type_head(name)
            if short(name) in ALGEBRAS:
                _, unfold, evaluate = ALGEBRAS[short(name)]
                first += unfold
                second += unfold + evaluate
            elif head == "StructAlg" and self.uses_constr():
                # a linear map given on the basis applies to the element with coordinate vector `x` in the first
                # stage, before `simp` writes that element as `x` itself, and to any other element in the second
                first += STRUCT_ALG_LEMMAS + ["structAlg_constr_apply"]
                second += STRUCT_ALG_LEMMAS + ["structAlg_constr_apply", "structAlg_constr_apply_element"]
            elif head == "StructAlg":
                first += STRUCT_ALG_LEMMAS
                second += STRUCT_ALG_LEMMAS + ["structAlg_constr_apply"]
            elif head in ("ℍ", "QuaternionAlgebra"):
                first += QUATERNION_ALGEBRA_LEMMAS
                second += QUATERNION_ALGEBRA_LEMMAS
            elif head == "Matrix":
                first += MATRIX_LEMMAS
                second += MATRIX_LEMMAS + MATRIX_EVALUATE
            elif head == "AdjoinRoot" and self.name in ("basisAddition",) or head == "AdjoinRoot" and \
                    re.search(r":=\s*basisAddition\b", self.decl["source"]):
                first += BASIS_LEMMAS
                second += BASIS_LEMMAS
            elif head == "AdjoinRoot" and self.name.startswith("greenAlgebra") and self.values.get("p") == "5":
                first += BASIS_LEMMAS
                second += BASIS_LEMMAS
            elif head == "AdjoinRoot":
                first += BASIS_LEMMAS
                source = basis_declaration(obj)["source"]
                facts = self.tower_facts(obj) if "towerBasis" in source else self.quotient_facts(obj)
                second += BASIS_LEMMAS + QUOTIENT_LEMMAS + facts[1]
            elif head in STRUCTURE_CONSTANTS:
                first += BASIS_LEMMAS
                second += BASIS_LEMMAS + STRUCTURE_CONSTANTS[head]
        if "StructAlg.mul_apply" not in second and self.computes_in_struct_alg():
            # a polynomial map that computes in an algebra given by structure constants over a ring of polynomials
            constr = ["structAlg_constr_apply"] if self.uses_constr() else []
            first += STRUCT_ALG_LEMMAS + constr
            second += STRUCT_ALG_LEMMAS + ["structAlg_constr_apply"] + \
                (["structAlg_constr_apply_element"] if constr else [])
        return unique(first), unique(second)

    def computes_in_struct_alg(self):
        """Whether the map's definition, or a definition that it uses, names a type of the catalogue that is an
        algebra given by structure constants, while none of the map's objects is one."""
        if any(o and self.index.type_head(declaration(o, "x")["name"]) == "StructAlg" for o in self.circuit.objects):
            return False
        self.unfold()
        return any(self.index.decls[n][0] in ("def", "abbrev") and
                   re.search(r":\s*Type[\s_*u]*:=", self.index.decls[n][1]) and self.index.type_head(n) == "StructAlg"
                   for n in self.index.visited if n in self.index.decls)

    def quotient_polynomial(self, obj):
        """Read the monic integer polynomial of a quotient equipped with its power basis."""
        index = self.circuit.objects.index(obj)
        space_type = self.circuit.space_types[index] if self.circuit.space_types else None
        main = declaration(obj, "the statement")
        basis = basis_declaration(obj)
        if not space_type or "monicQuotientBasis" not in basis["source"]:
            raise GeneratorError(f"{self.circuit.key}: the general rule reads quotient rings only with the basis "
                                 f"monicQuotientBasis, which {obj['id']} does not use")
        header = re.search(r"\b(?:def|abbrev)\s+[\w.']+", main["source"])
        body = re.split(r":=", main["source"][header.end():] if header else main["source"], maxsplit=1)[-1].strip()
        found = re.match(r"AdjoinRoot\s*\((.*)\)\s*$", body, re.S) or re.match(r"AdjoinRoot\s+([\w.']+)\s*$", body)
        if not found:
            raise GeneratorError(f"{self.circuit.key}: cannot read the polynomial of {obj['id']}")
        poly = without_type_ascription(re.sub(r"\s+", " ", found[1]))
        signature_found = split_signature(main)
        head, args = application_args(space_type)
        names = [n for b, ns, _ in split_binders(signature_found[0]) if b == "(" for n in ns] \
            if signature_found else []
        poly = substitute(poly, dict(zip(names, args)))
        # a polynomial that the circuit fixes comes with its type, and so do the integers in it
        poly = without_type_ascription(poly)
        for _ in range(3):
            poly = re.sub(r"↑?\(\(?(-?\d+) : [^()]+\)(?: : [^()]+\))?", r"(\1)", poly)
        g = univariate(poly)
        if not g or g[-1] != 1:
            raise GeneratorError(f"{self.circuit.key}: the polynomial {poly} of {obj['id']} is not a monic "
                                 f"polynomial with integer coefficients")
        return g, space_type, basis

    def quotient_facts(self, obj):
        """Prove the coordinates of each power of the root needed for basis products."""
        if obj["id"] in self.quotient_cache:
            return self.quotient_cache[obj["id"]]
        g, space_type, basis = self.quotient_polynomial(obj)
        d = len(g) - 1
        basis_text = self.basis(obj, space_type)
        lines, names_out = quotient_power_facts(g, basis_text, range(2 * d - 1))
        self.quotient_cache[obj["id"]] = (lines, names_out, short(basis["name"]))
        return self.quotient_cache[obj["id"]]

    def tower_facts(self, obj):
        """Evaluate a tower whose outer quotient has the single basis element 1."""
        if obj["id"] in self.tower_cache:
            return self.tower_cache[obj["id"]]
        index = self.circuit.objects.index(obj)
        space = self.circuit.space_types[index]
        basis = self.basis(obj, space)
        if basis == "AesColumnRing.basis":
            result = self.aes_column_facts()
            self.tower_cache[obj["id"]] = result
            return result
        if basis.startswith("TruncatedPolynomialAlgebrasOverFieldExtensions.basis "):
            result = self.truncated_extension_facts(basis)
            self.tower_cache[obj["id"]] = result
            return result
        f, g = (self.values.get(name) for name in ("f", "g"))
        r, e = (str(self.circuit.values.get(name, "")) for name in ("r", "e"))
        if not f or not g or not r or e != "1" or not r.isdecimal():
            raise GeneratorError(f"{self.circuit.key}: this tower rule needs an outer power basis of degree one")
        coefficients = univariate(without_type_ascription(f))
        if not coefficients or coefficients[-1] != 1 or len(coefficients) != int(r) + 1:
            raise GeneratorError(f"{self.circuit.key}: the inner tower polynomial and basis dimension disagree")
        inner = f"monicQuotientBasis {f} {r} (by quotient_side) (by quotient_side)"
        outer = f"monicQuotientBasis {g} 1 (by quotient_side) (by quotient_side)"
        lines = [
            f"  let inner := {inner}",
            f"  let outer := {outer}",
            "  have houter : outer 0 = 1 := by",
            "    simp [outer, monicQuotientBasis_apply]",
            f"  have hrepr (a : AdjoinRoot {f}) : outer.repr (algebraMap _ _ a) 0 = a := by",
            "    have h : algebraMap _ _ a = a • outer 0 := by rw [houter, Algebra.smul_def, mul_one]",
            "    rw [h, map_smul, Finsupp.smul_apply, Module.Basis.repr_self]",
            "    simp",
            f"  have hpos (i : Fin {r}) : (@finProdFinEquiv 1 {r}) (0, i) = i := by",
            "    fin_cases i <;> decide",
            f"  have hTower (i j o : Fin {r}) : structureTensor ({basis}) i j o =",
            "      structureTensor inner i j o := by",
            "    change structureTensor (towerBasis inner outer) i j o = _",
            "    conv_lhs => rw [← hpos i, ← hpos j, ← hpos o]",
            "    simp only [structureTensor_apply, towerBasis_apply, towerBasis_repr, houter,",
            "      Algebra.smul_def, mul_one, ← map_mul, hrepr]",
            "  simp only [inner] at hTower",
        ]
        powers, names = quotient_power_facts(coefficients, inner, range(2 * int(r) - 1))
        modulus = re.fullmatch(r"ZMod (\d+)", self.ring_type)
        reduced = []
        if modulus:
            p = int(modulus[1])
            if p > 1:
                reductions, reduced = quotient_residue_facts(coefficients, range(2 * int(r) - 1), p)
                powers += reductions
        result = [*lines, *powers], ["hTower", *names, *reduced], short(basis_declaration(obj)["name"])
        self.tower_cache[obj["id"]] = result
        return result

    def truncated_extension_facts(self, basis):
        """Evaluate a tower with the outer relation t^l = 0."""
        family = "TruncatedPolynomialAlgebrasOverFieldExtensions"
        _, (r, l, field, g, degree, leading) = application_args(basis)
        rows, columns = nat_expression(l), nat_expression(r)
        coefficients = univariate(without_type_ascription(g))
        if not rows or not columns or rows * columns > 16 or not coefficients or \
                len(coefficients) != columns + 1 or coefficients[-1] != 1:
            raise GeneratorError(f"{self.circuit.key}: expected small monic inner and outer power bases")
        inner = f"monicQuotientBasis {g} {r} {degree} {leading}"
        outer = f"{family}.basisOverExtension {l} {field} {g}"
        powers, inner_names = quotient_power_facts(coefficients, inner, range(2 * columns - 1))
        outer_powers, outer_names = quotient_power_facts([0] * rows + [1], outer, range(2 * rows - 1))
        outer_names = [name.replace("hX", "hOuter") for name in outer_names]
        lines = [
            *powers, *[line.replace("hX", "hOuter") for line in outer_powers],
            f"  simp only [{family}.basisOverExtension] at {' '.join(outer_names)}",
            f"  have hOutside (i j o : Fin {l}) : structureTensor ({outer}) i j o =",
            "      if (i : ℕ) + (j : ℕ) = (o : ℕ) then 1 else 0 := by",
            "    fin_cases i <;> fin_cases j <;> fin_cases o",
            wrap_list("    all_goals simp [", [f"{family}.basisOverExtension", "structureTensor_monicQuotientBasis",
                      *outer_names], "]", 6),
            f"  have hTower (i j o : Fin {rows * columns}) : structureTensor ({basis}) i j o =",
            f"      if ((@finProdFinEquiv {l} {r}).symm i).1.val + ((@finProdFinEquiv {l} {r}).symm j).1.val =",
            f"          ((@finProdFinEquiv {l} {r}).symm o).1.val",
            f"      then structureTensor ({inner}) ((@finProdFinEquiv {l} {r}).symm i).2",
            f"          ((@finProdFinEquiv {l} {r}).symm j).2 ((@finProdFinEquiv {l} {r}).symm o).2 else 0 := by",
            f"    obtain ⟨⟨i, a⟩, rfl⟩ := (@finProdFinEquiv {l} {r}).surjective i",
            f"    obtain ⟨⟨j, b⟩, rfl⟩ := (@finProdFinEquiv {l} {r}).surjective j",
            f"    obtain ⟨⟨o, c⟩, rfl⟩ := (@finProdFinEquiv {l} {r}).surjective o",
            f"    simp only [structureTensor_apply, {family}.basis, towerBasis_apply, towerBasis_repr,",
            "      Equiv.symm_apply_apply, Prod.fst, Prod.snd, smul_mul_assoc, mul_smul_comm, smul_smul]",
            "    simp only [Finsupp.smul_apply, map_smul, smul_eq_mul, ← structureTensor_apply, hOutside]",
            "    split <;> simp_all [structureTensor_apply, mul_comm]",
        ]
        return lines, ["hTower", *inner_names, "finProdFinEquiv_symm_apply", "Fin.divNat", "Fin.modNat"], family + ".basis"

    def aes_column_facts(self):
        """Read the nested power coordinates of the existing four-column catalogue maps."""
        inner, inner_names = quotient_power_facts([1, 1, 0, 1, 1, 0, 0, 0, 1], "AesField.basis", range(15))
        outer, outer_names = quotient_power_facts([1, 0, 0, 0, 1], "AesColumnRing.columnBasis", range(7))
        lines = [
            *inner,
            *[line.replace("hX", "hColumn") for line in outer],
            "  simp only [AesField.basis] at " + " ".join(inner_names),
            "  simp only [AesColumnRing.columnBasis] at " + " ".join(n.replace("hX", "hColumn") for n in outer_names),
            "  have hTwo : (2 : AesField) = 0 := by",
            "    exact_mod_cast Circuits.FieldConstants.natCast_char_eq_zero 2 _",
            "  have hNeg : (-1 : AesField) = 1 := by linear_combination -hTwo",
            "  have hColumns (i j o : Fin 4) :",
            "      structureTensor AesColumnRing.columnBasis i j o = if (i + j) = o then 1 else 0 := by",
            "    fin_cases i <;> fin_cases j <;> fin_cases o",
            wrap_list("    all_goals simp [", ["AesColumnRing.columnBasis", "structureTensor_monicQuotientBasis",
                      "hNeg", *(n.replace("hX", "hColumn") for n in outer_names)], "]", 6),
            "  have hTower (i j o : Fin 32) : structureTensor AesColumnRing.basis i j o =",
            "      if ((@finProdFinEquiv 4 8).symm i).1 + ((@finProdFinEquiv 4 8).symm j).1 =",
            "          ((@finProdFinEquiv 4 8).symm o).1",
            "      then structureTensor AesField.basis ((@finProdFinEquiv 4 8).symm i).2",
            "        ((@finProdFinEquiv 4 8).symm j).2 ((@finProdFinEquiv 4 8).symm o).2 else 0 := by",
            "    obtain ⟨⟨i, a⟩, rfl⟩ := (@finProdFinEquiv 4 8).surjective i",
            "    obtain ⟨⟨j, b⟩, rfl⟩ := (@finProdFinEquiv 4 8).surjective j",
            "    obtain ⟨⟨o, c⟩, rfl⟩ := (@finProdFinEquiv 4 8).surjective o",
            "    simp only [structureTensor_apply, AesColumnRing.basis_apply, AesColumnRing.basis_repr,",
            "      Equiv.symm_apply_apply, Prod.fst, Prod.snd, smul_mul_assoc, mul_smul_comm, smul_smul]",
            "    simp only [Finsupp.smul_apply, map_smul, smul_eq_mul, ← structureTensor_apply, hColumns]",
            "    split <;> simp_all [structureTensor_apply, mul_comm]",
        ]
        names = ["hTower", *inner_names, "AesField.basis", "Fin.val_natCast", "Nat.reduceMod"]
        if self.name != "aesColumnRingMultiplication":
            literals = re.search(r"AesColumnRing\.ofBytes\s*(!\[[^\]]+\])", self.decl["source"])
            if not literals:
                raise GeneratorError(f"{self.circuit.key}: the column multiplier has no recorded byte vector")
            literal = literals[1]
            bytes_ = [int(token.strip(), 0) for token in literal[2:-1].split(",")]
            if len(bytes_) != 4 or any(n < 0 or n >= 256 for n in bytes_):
                raise GeneratorError(f"{self.circuit.key}: the column multiplier needs four literal bytes")
            coordinates = ", ".join(str((value >> bit) & 1) for value in bytes_ for bit in range(8))
            lines += [
                f"  have hBytes (k : Fin 32) : AesColumnRing.basis.repr (AesColumnRing.ofBytes {literal}) k =",
                f"      (![{coordinates}] : Fin 32 → ZMod 2) k := by",
                "    obtain ⟨⟨b, a⟩, rfl⟩ := (@finProdFinEquiv 4 8).surjective k",
                "    simp only [AesColumnRing.basis_repr, AesColumnRing.ofBytes, AesField.ofByte,",
                "      Module.Basis.equivFun_symm_apply, Module.Basis.repr_sum_self]",
                "    fin_cases b <;> fin_cases a <;> decide",
            ]
            names += ["hBytes", "LinearMap.mulLeft_apply"]
        return lines, names, "AesColumnRing.basis"

    def object_type(self, space, obj):
        """The Lean type of an object at the parameter values of a space of the map, from the bindings of the
        space in the map record, or the bare name of the type when a binding has no value."""
        main = declaration(obj, "the statement")
        found = split_signature(main)
        text = found[0] if found else main["source"].split(":=")[0]
        text = re.sub(r"^.*?\b(?:def|abbrev)\s+[\w.']+", "", text, flags=re.S) if not found else text
        args = []
        stated = {PARAMETER_NAMES.get(n, n): v for n, v in self.circuit.values.items()}
        try:
            for bracket, names, kind in split_binders(text.rsplit(" : Type", 1)[0] if not found else text):
                if bracket != "(":
                    continue
                for n in names:
                    bound = (space.get("bindings") or {}).get(PARAMETER_NAMES.get(n, n), {})
                    if isinstance(bound, dict) and "parameter" in bound:
                        name = bound["parameter"]
                        lean_names = [k for k in self.values if PARAMETER_NAMES.get(k, k) == name]
                        args.append(self.ring_type if name == self.circuit.mapping["base_ring"]
                                    else self.values[lean_names[0]] if lean_names else lean_value(stated[name]))
                    else:
                        args.append(lean_value(bound))
        except (GeneratorError, KeyError):
            return short(main["name"])
        text = " ".join([short(main["name"]), *(f"({a})" if " " in a and not parenthesized(a) else a for a in args)])
        return text

    def basis_index(self, obj, space):
        """The Lean expression of the size of an object's basis at the arguments of its type in a space, such as
        `2 * 2` for the matrices `MatrixAlgebras 2 R`, or None when it is a numeral or cannot be read."""
        if self.name == "spinGroupInverse" and obj["id"] == "O000865" and space.startswith("CliffordAlgebras "):
            return f"2 ^ ({self.values['p']} + {self.values['q']})"
        basis = basis_declaration(obj)
        found = split_signature(basis)
        if found is None:
            return None
        size = re.match(r"Basis \(Fin (.+?)\) ", found[1])
        if not size:
            size = re.match(r"Basis \(Fin (\S+)\) ", found[1])
        if not size:
            return None
        main = declaration(obj, "the statement")
        signature_found = split_signature(main)
        head, args = application_args(space)
        names = [n for b, ns, _ in split_binders(signature_found[0]) if b == "(" for n in ns] if signature_found else []
        text = substitute(size[1].strip(), dict(zip(names, args)))
        text = re.sub(r"^\((.*)\)$", r"\1", text)
        return None if re.fullmatch(r"\d+", text) else text

    def basis(self, obj, space):
        """The Lean basis of an object at the arguments of its type in a space of the map, such as
        `CliffordAlgebras.basis 0 2 R` for the space `CliffordAlgebras 0 2 R`."""
        if self.name == "spinGroupInverse" and obj["id"] == "O000865" and space.startswith("CliffordAlgebras "):
            return space.replace("CliffordAlgebras ", "CliffordAlgebras.basis ", 1)
        main, basis = declaration(obj, "the statement"), basis_declaration(obj)
        head, args = application_args(space)
        if short(main["name"]) != head:
            raise GeneratorError(f"{self.circuit.key}: the space {space} of {self.circuit.mapping['id']} is not the "
                                 f"type {short(main['name'])} of {obj['id']}")
        found = split_signature(main)
        names = [n for b, ns, _ in split_binders(found[0] if found else re.sub(
            r"^.*?\b(?:def|abbrev)\s+[\w.']+", "", main["source"].split(":=")[0], flags=re.S).rsplit(":", 1)[0])
                 if b == "(" for n in ns]
        if len(names) != len(args):
            raise GeneratorError(f"{self.circuit.key}: the space {space} gives {len(args)} arguments to "
                                 f"{short(main['name'])}, which takes {len(names)}")
        by_name = dict(zip(names, args))
        for entry, object_ in zip(self.circuit.spaces, self.circuit.objects):
            if object_ == obj:
                for name, binding in (entry.get("bindings") or {}).items():
                    if isinstance(binding, dict):
                        parameter = binding.get("parameter")
                        if parameter in self.values:
                            by_name.setdefault(name, self.values[parameter])
                        elif type(self.circuit.values.get(parameter)) is int:
                            by_name.setdefault(name, lean_value(self.circuit.values[parameter]))
                break
        found = split_signature(basis)
        if found is None:
            raise GeneratorError(f"{self.circuit.key}: the basis {basis['name']} states no type")
        basis_args = []
        for bracket, ns, kind in split_binders(found[0]):
            if bracket != "(":
                continue
            for n in ns:
                if n not in by_name and re.search(r"[<≤≠]", kind) and \
                        nat_expression(re.sub(r"[<≤≠]", "+", substitute(kind, by_name))) is not None:
                    # a side condition on the parameters, which `norm_num` proves at their values
                    basis_args.append("(by norm_num)")
                    continue
                stated = {PARAMETER_NAMES.get(k, k): v for k, v in self.circuit.values.items()}
                if n not in by_name and (n in self.values or isinstance(stated.get(n), int)):
                    # a parameter of the map that the type leaves out, such as the degree of a quotient
                    basis_args.append(self.values[n] if n in self.values else lean_value(stated[n]))
                    continue
                if n not in by_name and re.fullmatch(r"IsPrimitiveRoot \(-1 : [^()]+\) 2", substitute(kind, by_name)):
                    basis_args.append("isPrimitiveRoot_neg_one_two")
                    continue
                if n not in by_name and re.search(r"\b(?:degree|natDegree|coeff|Monic)\b", kind):
                    # the degree and the leading coefficient of a polynomial that the circuit fixes
                    basis_args.append("(by quotient_side)")
                    continue
                if n not in by_name:
                    raise GeneratorError(f"{self.circuit.key}: the basis {basis['name']} takes the argument {n}, "
                                         f"which the type {short(main['name'])} does not")
                basis_args.append(by_name[n])
        return " ".join([short(basis["name"]), *basis_args])

    def coordinate_space(self, obj, space):
        """Use the catalogue name of a quotient when its map exposes the same AdjoinRoot type."""
        if not obj or not space.startswith("AdjoinRoot "):
            return space
        position = self.circuit.objects.index(obj)
        registered = self.object_type(self.circuit.spaces[position], obj)
        head, args = application_args(registered)
        if head == "FiniteFieldExtensions" and len(args) == 2 and space == f"AdjoinRoot {args[1]}":
            return registered
        return space


def instance_phrase(values):
    """The parameter values of a circuit in words, such as "at `p = 0` and `q = 2`"."""
    def text(value):
        if type(value) is int:
            return str(value)
        if isinstance(value, dict) and value.keys() == {"literal"}:
            value = value["literal"]
            if isinstance(value, str) and not re.search(r"[\r\n] | /- | -/", value, re.X):
                return value
        return lean_value(value)

    items = [f"{n} = {text(v)}" for n, v in sorted(values.items())]
    return f" at {listing(items)}" if items else ""


# the comment that marks a module of the general rule whose proof evaluates the map, which later circuits of the same
# map and parameters may cite instead of evaluating the map again
EVALUATION_MARK = "-- `decide` evaluates the conditions in the structure constants of the map at numerals"


def reference_circuit(circuit):
    """An earlier circuit of the same map at the same parameter values whose module proves its theorem `correct` by
    evaluating the map with the general rule, without an input domain or divisions, and whose denominators divide
    those of the circuit: its identifier, program, and module path. Its theorem states the same equation for its own
    program, so that a later circuit needs only compare the two programs. Returns None when there is none."""
    if circuit.divides or circuit.free_parameters:
        return None
    db, found = circuit.db, []
    for record, directory in db.circuits_of_maps({circuit.mapping["id"]}):
        if record["id"] >= circuit.key or record.get("input_domain") or record.get("nonvanishing"):
            continue
        text = db.record_text("algorithm", record["algorithm"])
        # most algorithms compute other maps, which a scan of the text rules out before parsing it
        if text is None or not re.search(rf"^map: {re.escape(circuit.mapping['id'])}\s*$", text, re.M):
            continue
        algorithm = db.find("algorithm", record["algorithm"])
        if algorithm.get("map") != circuit.mapping["id"]:
            continue
        values = {**(algorithm.get("parameters") or {}), **(record.get("parameters") or {})}
        if values != circuit.values:
            continue
        module = LIBRARY / "Circuits" / f"{record['id']}.lean"
        if not module.is_file():
            continue
        text = module.read_text(encoding="utf-8")
        if EVALUATION_MARK not in text or "rw [← Circuits." in text:
            continue
        try:
            program = db.checker.parse((directory / record["file"]).read_text(encoding="utf-8"))
        except (OSError, db.checker.CircuitError):
            continue
        if db.checker.divides(program):
            continue
        primes = set().union(*map(db.checker.prime_factors, db.checker.denominators(program))) \
            if db.checker.denominators(program) else set()
        if not primes <= set(circuit.primes):
            continue
        found.append((record["id"], program))
    return min(found, key=lambda item: item[0]) if found else None


def same_output_terms(left, right):
    """Compare expression trees after expanding copies and reindexing input coordinates.

    Rewriting with a reference theorem can close a goal immediately when all
    outputs agree by definitional equality. Intern the nodes in one dictionary
    so that the test takes space proportional to the two programs.
    """
    nodes = {}

    def intern(node):
        return nodes.setdefault(node, len(nodes))

    def outputs(program):
        wires = {name: intern(("input", i, j)) for i, group in enumerate(program.inputs)
                 for j, name in enumerate(group)}
        for name, value in program.constants.items():
            wires[name] = intern(("constant", str(value)))
        for line in program.lines:
            if line.is_copy:
                wires[line.name] = wires[line.terms[0][1]]
            else:
                terms = tuple((c, wires[x]) for c, x in line.terms)
                factors = tuple(wires[x] for x in line.factors)
                args = tuple(wires[x] for x in line.args)
                wires[line.name] = intern((line.kind, terms, line.coefficient, factors, args))
        return tuple(wires[x] for x in program.outputs)

    return outputs(left) == outputs(right)


def reference_certificates(circuit, program):
    """For each output, the certificate for the inverses ⅟p that shows the output of the circuit minus the output of
    the reference program to be zero."""
    limit = circuit.db.checker.EVALUATION_TERMS
    new, old = circuit.outputs(), evaluate(program, circuit.primes, limit)
    if old is None:
        raise GeneratorError(f"{circuit.key}: the expansion of the reference program is too large")
    out, primes = [], circuit.primes
    for name, a, b in zip(circuit.program.outputs, new, old):
        difference = poly_add((1, a), (-1, b))
        factors = []
        if circuit.domain:
            # on an input domain the two outputs differ by a combination of the domain's equations
            value = at_inverses(difference, primes)
            factors = cofactors(value, circuit.domain, circuit.db.checker, circuit.key, name)
            try:
                difference = poly_add((1, difference),
                                      *((-1, poly_mul(with_inverses(c, primes), with_inverses(g, primes)))
                                        for c, g in zip(factors, circuit.domain)))
            except ValueError as error:
                raise GeneratorError(f"{circuit.key}: the output {name}: {error}") from error
            factors = [with_inverses(c, primes) for c in factors]
        target, parts = certificate(difference, primes)
        if target is None or target:
            raise GeneratorError(f"{circuit.key}: the output {name} differs from the reference circuit's output")
        check_certificate(difference, target, parts, primes)
        out.append((factors, parts))
    return out


def is_coordinate_addition(program, width):
    """Recognize an independent addition of the two input entries at each output position."""
    if program.constants or program.field or len(program.inputs) != 2 or len(program.lines) != width:
        return False
    if len(program.outputs) != width or any(len(group) != width for group in program.inputs):
        return False
    return all(line.name == output and not line.operation and len(line.terms) == 2 and
               set(line.terms) == {(1, left), (1, right)}
               for left, right, output, line in zip(*program.inputs, program.outputs, program.lines))


def general_module(circuit):
    """The module of a circuit for a multilinear or polynomial map of the catalogue that the rules above do not
    cover: a map with parameters, whose values the circuit record fixes, or a map of an object without dedicated
    lemmas. The statement has the form of the multilinear or the polynomial rule at these values, and the proof
    unfolds every definition of the catalogue that the map uses and decides the conditions of its structure constants
    with `decide`."""
    key, mapping, ring, program = circuit.key, circuit.mapping, circuit.ring, circuit.program
    inst = Instance(circuit, lean_index())
    ring_type, cls = inst.ring_type, inst.cls
    lean_type = inst.lean_type
    rational = re.fullmatch(
        r"Fin (?P<d>.+?) → (?:StraightLine\.Division\.)?RatFun (?P<n>.+?) (?P<r>\w+|\(.+\))", lean_type)
    if rational and circuit.divides and (inst.ring_binder or re.fullmatch(r"ZMod \d+", ring_type)):
        d_value, n_value = nat_expression(rational["d"]), nat_expression(rational["n"])
        if d_value is None or n_value is None:
            raise GeneratorError(f"{key}: the dimensions of {lean_type} are not numerals at these parameters")
        body = re.split(r":=", inst.decl["source"][re.search(r"\b(?:def|abbrev)\s+[\w.']+",
                                                               inst.decl["source"]).end():], maxsplit=1)[-1]
        inverse = None
        if re.match(r"\s*inverseRational\b", body):
            obj = circuit.objects[0]
            if obj is None:
                raise GeneratorError(f"{key}: the inverse has no object")
            circuit.space_types = [inst.object_type(sp, o) if o else None
                                   for sp, o in zip(circuit.spaces, circuit.objects)]
            _, second = inst.lemmas()
            head = lean_index().type_head(declaration(obj, "x")["name"])
            quotient = []
            if inst.name == "greenAlgebraInverseForCyclicGroupsOfPrimeOrder" and inst.values.get("p") == "5":
                tensor, identity, quotient = load_rule("circuit_basis_products").green(sys.modules[__name__], ring)
            elif inst.name == "twoBlockUpperTriangularMatrixInverse" and inst.values.get("a") == "1" \
                    and inst.values.get("b") == "2":
                tensor, identity, quotient = load_rule("circuit_basis_products").two_block(sys.modules[__name__], ring)
            elif head == "AdjoinRoot":
                g, _, _ = inst.quotient_polynomial(obj)
                tensor = [[remainder(i + j, g)[1] for j in range(d_value)] for i in range(d_value)]
                identity = [1] + [0] * (d_value - 1)
                lines, names, basis_name = inst.quotient_facts(obj)
                units = ", Units.val_neg, Units.val_one" if any("ˣ" in line for line in lines) else ""
                quotient = [*lines, f"  simp only [{basis_name}{units}] at {' '.join(names)}"]
            elif inst.name == "taftInverse":
                table = unit_tensor_instance(inst, d_value)
                tensor, identity = table["tensor"], table["identity"]
                quotient = table["tensor_facts"]
                second += table["tensor_simp"]
            else:
                tensor, identity = structure_from_multiplication(circuit, obj)
            identity_lemmas = {"MonoidAlgebra": ["monoidAlgebra_reindex_repr_one"],
                               "AdjoinRoot": ["monicQuotientBasis_repr_one"],
                               "StructAlg": ["StructAlg.structureTensor_basis"]}.get(head, [])
            if any(Fraction(c).denominator != 1 for c in identity):
                raise GeneratorError(f"{key}: the identity of {obj['id']} has coordinates that are not integers")
            if inst.name == "taftInverse":
                basis_text = f"TaftAlgebras.basis {inst.values['n']} {ring_type} {inst.values['ζ']} {inst.values['hζ']}"
            else:
                basis_text = inst.basis(obj, circuit.space_types[0])
            inverse = {"tensor": tensor, "identity": identity, "unfold": [], "basis": basis_text,
                       "facts": quotient,
                       "evaluate": unique([*second, *identity_lemmas, *SIGN_LEMMAS, *GENERAL_EVALUATE,
                                           *inst.unfold(), "map_one", "map_zero", "map_neg", "map_ofNat",
                                           "map_add", "map_sub", "Int.cast_ofNat"])}
            if inst.name == "taftInverse":
                inverse["taft_tensor"] = table["unit_tensor"]
            if quotient and any("have hTable " in line for line in quotient):
                inverse["evaluate"] = ["hTable", "values", "map_zero", "map_one", "map_ofNat", "map_neg"]
            if inst.name in ("quantumCompleteIntersectionInverse", "symmetricNakayamaInverse",
                             "erdmannSchrollInverse", "exteriorBosonizationInverse"):
                inverse["structure"] = basis_text.replace(".basis ", ".tensor ")
        elif body.lstrip().startswith("StructAlg.unitInverseRational "):
            if inst.name == "tetrahedralNicholsInverse" and d_value == n_value == 72:
                inverse = {"nichols": True}
            else:
                inverse = unit_tensor_instance(inst, d_value)
        hypotheses = list(inst.hypotheses)
        map_units = inst.map_units.copy()
        if (inst.name == "hermitianRankThreeJordanInverse" and
                mapping["parameters"][mapping["base_ring"]].get("domain") == "D000001"):
            hypotheses.append(f"Invertible (2 : {ring})")
            map_units.add(2)
        return rational_module(circuit, str(d_value), str(n_value), inst.application, [SUPPORT_GENERAL], inverse,
                               ring_type, hypotheses, map_units)
    polynomial = re.fullmatch(r"Fin (?P<d>.+?) → MvPolynomial \(Fin (?P<n>.+)\) (?P<r>.+)", lean_type)
    if circuit.divides:
        raise GeneratorError(f"{key}: the general rule proves programs with divisions only for rational maps given "
                             f"by explicit formulas over a field, of Lean type Fin d → RatFun n F")
    body = re.split(r":=", inst.decl["source"][re.search(r"\b(?:def|abbrev)\s+[\w.']+",
                                                           inst.decl["source"]).end():], maxsplit=1)[-1]
    compact_addition = bool(polynomial and max(circuit.sizes) >= 128 and re.match(r"\s*basisAddition\b", body) and
                            is_coordinate_addition(program, circuit.sizes[-1]))
    group_matrix_operation = re.match(r"\s*(glMulPoly|slInvPoly|slConjPoly)\b", body) if polynomial else None
    general_linear_operation = re.match(r"\s*MatrixAlgGroup\.(mulPoly|invPoly|conjPoly|adjointPoly)\b",
                                        body) if polynomial else None
    affine_operations = {"affineGroupMultiplication", "specialEuclideanGroupMultiplication",
                         "specialEuclideanGroupInverse", "specialEuclideanGroupConjugation",
                         "similarityGroupMultiplication", "rigidMotionComposition"}
    affine_operation = polynomial and inst.name in affine_operations
    unitary_polynomial = polynomial and inst.name in ("unitaryGroupMultiplication", "unitaryGroupConjugation",
                                                      "specialUnitaryGroupMultiplication")
    coordinate_inverse = inst.name in ("unitaryGroupInverse", "compactSymplecticGroupInverse", "su2Inverse")
    projective_permutation = inst.name == "projectiveLinearGroupInverse"
    if re.match(r"\s*normPolynomial\b", body) and max(circuit.sizes) > NORM_DIMENSION:
        raise GeneratorError(f"{key}: the general rule expands the determinant of the matrix of multiplication only up "
                             f"to dimension {NORM_DIMENSION}")
    matrix_norm = re.match(r"\s*normPolynomial\b", body) and (
        max(circuit.sizes) == 6 or inst.name == "finiteChainRingNorm" and circuit.values.get("e") == 1 or
        inst.name == "univariatePolynomialQuotientNorm" and circuit.values.get("n") == 4 or
        inst.name == "finiteFieldNorm" and max(circuit.sizes) >= 4 or
        inst.name == "binaryFieldNorm" and ring_type == "ZMod 2")
    fomin_table = inst.name in ("fominKirillovE3DeformationMultiplication",
                                "fominKirillovE3DeformationSquaring",
                                "fominKirillovE3DeformationCommutator")
    matrix_jordan = mapping["formalization"]["module"] in {
        "Catalogue.JordanAlgebrasFullMatrices", "Catalogue.JordanAlgebrasSymmetricMatrices",
        "Catalogue.JordanAlgebrasUpperTriangularMatrices", "Catalogue.JordanAlgebrasComplexHermitianMatrices",
        "Catalogue.JordanAlgebrasQuaternionHermitianMatrices",
    }
    degree_one_matrix_modulus = inst.values.get("g", "") if (
        mapping["formalization"]["module"] == "Catalogue.MatrixAlgebrasOverFieldExtensions"
        and circuit.values.get("d") == 1) else ""
    truncated_matrix = mapping["formalization"]["module"] == "Catalogue.MatrixAlgebrasOverTruncatedPolynomialRings"
    if truncated_matrix and circuit.values.get("d") == 1 and inst.name != "matrixTransposeOverTruncatedPolynomials":
        degree_one_matrix_modulus = f"(Polynomial.X ^ 1 : Polynomial {ring_type})"
    degree_one_matrix = ("g" in circuit.free_parameters or
                         univariate(without_type_ascription(degree_one_matrix_modulus)) == [0, 1])
    truncated_trace = inst.name == "matrixTraceOverTruncatedPolynomials"
    representations = load_rule("circuit_representation_instances")
    tensor_square = inst.name in ("exteriorBosonizationComultiplication", "taftComultiplication",
                                  "tetrahedralNicholsComultiplication")
    if truncated_trace:
        # The map returns the quotient coordinates in the basis used by its matrix entries.
        circuit.objects[-1] = None
    if projective_permutation or coordinate_inverse:
        # The linear map is stated directly on the displayed row-major coordinates.
        circuit.objects = [None] * len(circuit.sizes)
    # the trace of the matrix of multiplication adds the diagonal coordinates of the products with the basis, and
    # its determinant expands along the first row
    inst.extra_lemmas = (TRACE_LEMMAS if re.match(r"\s*traceForm\b", body) else
                         NORM_LEMMAS if re.match(r"\s*normPolynomial\b", body) else ([], []))
    if polynomial:
        spaces = None
    else:
        spaces = split_linear(lean_type, ring_type)
        if len(spaces) != len(mapping["inputs"]) + 1:
            raise GeneratorError(f"{key}: the generator has no proof rule for the Lean definition of {mapping['id']}, "
                                 f"{inst.decl['name']} : {inst.lean_type}")
        spaces = [inst.coordinate_space(obj, space) for obj, space in zip(circuit.objects, spaces)]
    args, d = circuit.args, circuit.sizes[-1]
    rt = f"({ring_type})" if " " in ring_type else ring_type
    circuit.basis_names = []
    circuit.space_types = [inst.object_type(space, obj) if obj else None
                           for space, obj in zip(circuit.spaces, circuit.objects)]
    circuit.rational_field = inst.cls == "Field"
    if load_rule("circuit_power_series").supported(inst):
        circuit.series_kind = inst.name
    circuit.rational_map = circuit.rational_field and (
        any(re.search(r"\b(?:Invertible|CharZero)\b", h) for h in inst.hypotheses) or inst.mentions(r"⁻¹|⅟"))
    reference = None if compact_addition else reference_circuit(circuit)
    different_lift = False
    if reference and any(re.fullmatch(r"CharP \w+ [1-9]\d*", h.strip("[]"))
                         for h in [*inst.hypotheses, *circuit.characteristic_binders()]):
        # A signed lift of a residue coefficient need not be equal to another lift
        # over the rationals. In this case evaluate the catalogue map in its own
        # characteristic, with all the original field hypotheses.
        evaluate = circuit.db.checker.evaluate_rational
        if evaluate(reference[1]) != evaluate(circuit.program):
            different_lift = True
            reference = None
    indexed = None
    loop_table = inst.name.startswith(("simpleBolLoopAlgebra", "unitOctavianLoopAlgebra"))
    if not reference:
        indexed = (load_rule("circuit_indexed_loops").transcription(inst, ROOT) if loop_table else
                   load_rule("circuit_indexed_residue").transcription(inst))
    if not indexed and not reference:
        indexed = load_rule("circuit_indexed_cayley").transcription(inst)
    if not indexed and not reference:
        indexed = load_rule("circuit_indexed_clifford").transcription(inst)
    if not indexed and not reference:
        indexed = load_rule("circuit_indexed_nichols").transcription(inst, ROOT)
    if indexed and loop_table and inst.name.endswith("Associator"):
        # An induction on the integer gates certifies integrality without materializing cubic
        # polynomials. There are no denominators or input-domain equations, so each output
        # has the empty lists of cofactors and inverse relations.
        if circuit.primes or circuit.domain or program.constants or any(
                line.kind not in ("combination", "product") or line.coefficient.denominator != 1 or
                any(c.denominator != 1 for c, _ in line.terms) for line in program.lines):
            raise GeneratorError(f"{key}: indexed associator requires an integral polynomial program")
        certificates = [([], []) for _ in program.outputs]
    else:
        certificates = reference_certificates(circuit, reference[1]) if reference else circuit.certificates()
    labels = []
    apolar = load_rule("circuit_apolar")
    if spaces is not None:
        for index, (space, obj, size) in enumerate(zip(spaces, circuit.objects, circuit.sizes)):
            vector = re.fullmatch(rf"Fin (.+) → (?:{re.escape(ring_type)}|\({re.escape(ring_type)}\))", space)
            if vector and obj is None and nat_expression(vector[1]) in (size, None):
                labels.append(None)
            elif obj is not None and apolar.applicable(inst):
                labels.append(apolar.basis(rt))
            elif obj is not None:
                labels.append(inst.basis(obj, space))
            elif index == len(spaces) - 1 and representations.direct_sum(inst, size, space):
                labels.append(None)
            elif degree_one_matrix and inst.name == "matrixTraceOverFieldExtensions" and size == 1 and \
                    space == f"AdjoinRoot {degree_one_matrix_modulus}":
                labels.append(f"monicQuotientBasis {degree_one_matrix_modulus} 1 "
                              "(by quotient_side) (by quotient_side)")
            elif truncated_trace and index == len(spaces) - 1 and space == f"TruncatedCoefficients {size} {rt}":
                labels.append(f"TruncatedCoefficients.basis {size} {rt}")
            elif tensor_square and len(spaces) == 2 and index == 1 and labels[0] and \
                    space == f"{spaces[0]} ⊗[{ring_type}] {spaces[0]}" and size == circuit.sizes[0] ** 2:
                labels.append(f"Catalogue.HopfQuiverLocal.tensorSquareBasis ({labels[0]})")
            else:
                raise GeneratorError(f"{key}: space {index + 1} of {mapping['id']} has the Lean type {space}, which is "
                                     f"neither Fin {size} → {ring_type} nor an object with a basis")
        circuit.basis_names = labels
        circuit.space_types = [sp if obj else None for sp, obj in zip(spaces, circuit.objects)]
    field = cls == "Field"
    scope = "field" if field else "commutative ring"
    fixed = ring_type != ring
    struct_alg = any(o and lean_index().type_head(declaration(o, "x")["name"]) == "StructAlg" for o in circuit.objects)
    imports = sorted({mapping["formalization"]["module"]} |
                     {o["formalization"]["module"] for o in circuit.objects if o}) + \
        [SUPPORT_EVALUATION if (struct_alg or inst.computes_in_struct_alg()) and inst.uses_constr() else SUPPORT_GENERAL]
    fixed_modulus = re.fullmatch(r"ZMod (\d+)", ring_type)
    if indexed and inst.name == "trigintaduonionSquaring":
        imports.append("Catalogue.Properties.Families.CayleyDicksonAlgebras")
    if indexed and inst.name.startswith("ghashField"):
        imports.append("Mathlib.Algebra.BigOperators.Intervals")
    # Expanding the ordinary byte-field operations gives integral identities, before reduction.
    reduce_residues = fixed_modulus and inst.name not in {
        "aesFieldAddition", "aesFieldMultiplication", "aesFieldSquaring", "aesColumnRingAddition",
        "carryLessMultiplication"}
    if reduce_residues or inst.name in ("orthogonalLiePMap", "specialLinearLiePMap"):
        imports.append("Mathlib.Tactic.ReduceModChar")
    if inst.name != "aesColumnRingAddition" and any(
            obj and declaration(obj, "the statement")["name"] == "Catalogue.AesColumnRing"
            for obj in circuit.objects):
        imports.append("Circuits.Support.FieldConstants")
    if fixed_modulus and circuit.db.checker._is_prime(int(fixed_modulus[1])) and inst.cls == "Field":
        imports.append("Mathlib.Algebra.Field.ZMod")
        inst.prime_facts.add(int(fixed_modulus[1]))
    domain = ""
    if circuit.equations:
        domain = (f", at the inputs that satisfy {listing(circuit.equations)}, the equation"
                  f"{'s' if len(circuit.equations) > 1 else ''} of its input domain")
    where = instance_phrase(circuit.values)
    over = f"over `{ring_type}`" if fixed else f"over every {scope}{primes_phrase(circuit.primes)}"
    hypotheses = [h for h in inst.hypotheses]
    # The Hermitian matrix records specify the reals. Over a general field the square and
    # the quadratic representation recover the matrix operations when 2 is invertible.
    jordan_half = (inst.name in {"hermitianMatrixJordanSquaring", "hermitianMatrixJordanQuadraticRepresentation",
                                 "hermitianRankThreeJordanSquaring", "hermitianRankThreeJordanQuadraticRepresentation",
                                 "quaternionHermitianMatrixJordanSquaring",
                                 "quaternionHermitianMatrixJordanQuadraticRepresentation"}
                   and mapping["parameters"][mapping["base_ring"]].get("domain") == "D000001"
                   and 2 not in circuit.primes)
    if jordan_half:
        hypotheses.append(f"Invertible (2 : {ring})")
    if hypotheses and not fixed:
        over += f" with {listing(hypotheses)}"
    if spaces is not None:
        reading = f", read in the basis `{labels[-1]}`" if labels[-1] else ""
        compares = (f"compares its outputs with `{inst.application}`, the catalogue's Lean definition of the map"
                    f"{' at these parameters' if circuit.values else ''}, at the inputs with the input coordinates"
                    f"{reading}")
    else:
        compares = (f"compares its outputs with `{inst.application}`, the catalogue's Lean definition of the map"
                    f"{' at these parameters' if circuit.values else ''}, evaluated at the input coordinates")
    if reference:
        imports = imports + [f"Circuits.{reference[0]}"]
        method = (f"The proof rewrites the map with the theorem `Circuits.{reference[0]}.correct` of the circuit "
                  f"{reference[0]}, which states the same equation for its own program, and compares the two programs: "
                  f"it {circuit.summary(certificates)}")
    else:
        method = (f"The proof unfolds the definitions of the catalogue that the map uses, evaluates its structure "
                  f"constants with `simp` and `decide`, and {circuit.summary(certificates)}")
    if indexed:
        method = ("The proof expands the map in its coordinates and compares each indexed expression "
                  "with the corresponding output of the circuit.")
    program_description = ("adds corresponding coordinates of the two inputs" if compact_addition else
                           f"indexes the gates of the circuit file `{circuit.file_path}` by coordinate" if indexed else
                           f"transcribes the circuit file `{circuit.file_path}` of the catalogue database line by line")
    out = module_header(circuit, imports,
        f"/-! The circuit {key} ({circuit.record['name']}) computes the map {mapping['id']} ({mapping['name']})"
        f"{where} {over}{domain}. The definition `program` {program_description}, and the theorem `correct` "
        f"{compares}. {method}")
    tower_objects = {"Catalogue.AesColumnRing", "Catalogue.FiniteChainRings",
                     "Catalogue.TruncatedPolynomialAlgebrasOverFieldExtensions"}
    tower = inst.name != "aesColumnRingAddition" and any(
        o and declaration(o, "the statement")["name"] in tower_objects for o in circuit.objects)
    namespaces = "open Catalogue MvPolynomial" + (" OpenTanuki" if tower else "")
    if inst.name.startswith("steinerLoopAlgebra") or indexed and loop_table:
        namespaces += " OpenTanuki OpenTanuki.Structures"
    if inst.name in representations.NAMES:
        namespaces += " OpenTanuki OpenTanuki.RepresentationTheory"
    rotations = load_rule("circuit_rotations")
    if inst.name in rotations.SPIN:
        namespaces += " OpenTanuki.AlgebraicGroups"
    if inst.name == "so3WignerDMatrix":
        namespaces += " OpenTanuki OpenTanuki.RepresentationTheory"
    out += [f"namespace Circuits.{key}", "", namespaces, ""]
    if apolar.applicable(inst):
        out += apolar.lemmas()
    if inst.name in representations.DECOMPOSITIONS:
        out += ["open scoped DirectSum", ""]
    matrix_rules = load_rule("circuit_matrix_instances")
    jordan_entries = matrix_rules.coordinates(inst.name, circuit.values.get("n"))
    if jordan_entries:
        out += jordan_entries[2]
    long_program = len(program.lines) >= 512 or inst.name == "nortonJohnsonAssociator"
    # For the integral structure constants, the existing coordinate proof needs
    # no extra field instance. A different lift uses reduction in the field.
    integral_block = inst.name in ("symplecticBlockLieBracket", "symplecticBlockLieAlgebraAddition") and not different_lift
    for prime in sorted(() if integral_block else inst.prime_facts):
        out.extend([f"local instance : Fact (Nat.Prime {prime}) := ⟨by decide⟩", ""])
    if compact_addition:
        out += ["/-- Add the two entries at each coordinate of the circuit. -/",
                f"def program ({ring} : Type*) [CommRing {ring}] (u v : Fin {d} → {ring}) : Fin {d} → {ring} :=",
                "  fun k => u k + v k"]
    elif indexed:
        out += indexed[0]
    else:
        if long_program:
            out.append("set_option maxRecDepth 8192 in")
        if inst.name == "nortonJohnsonAssociator":
            out.append(f"set_option maxHeartbeats {HEARTBEATS} in")
        out += circuit.program_lines(False, f"Fin {d} → {ring}")
    out.append("")
    out += inst.parameter_definitions
    lets_text = circuit.lets_text().replace(f"→ {ring}`", f"→ {ring_type}`") if fixed else circuit.lets_text()
    out += circuit.options()
    if long_program:
        out.append("set_option maxRecDepth 8192 in")
    elif matrix_jordan and inst.name.endswith("QuadraticRepresentation"):
        out.append("set_option maxRecDepth 4096 in")
    if matrix_norm:
        out.append(f"set_option maxHeartbeats {4 * HEARTBEATS} in")
        if max(circuit.sizes) == 6:
            out.append("set_option maxRecDepth 8192 in")
    if fomin_table:
        out += [f"set_option maxHeartbeats {8 * HEARTBEATS} in", "set_option maxRecDepth 4096 in"]
    if inst.name in ("mendelianZygoticAssociator", "kacSuperalgebraMultiplication", "nortonJohnsonAssociator"):
        out.append(f"set_option maxHeartbeats {4 * HEARTBEATS} in")
    if not circuit.heartbeats() and (not reference or max(circuit.sizes) >= 16):
        # the evaluation of an algebra of dimension 16 or more takes ten times the usual limit, and so does the
        # comparison of two of its programs
        limit = HEARTBEATS * (10 if max(circuit.sizes) >= 16 else 1)
        out.insert(len(out) - len(circuit.options()),
                   "-- the evaluation of the map's structure constants takes many steps")
        out.insert(len(out) - len(circuit.options()), f"set_option maxHeartbeats {limit} in")
    if reference:
        pass
    elif any(circuit.objects[i] and lean_index().type_head(declaration(circuit.objects[i], "x")["name"]) == "AdjoinRoot"
             for i in range(len(circuit.objects))):
        out.append("-- the coordinates of the classes of the powers of `X` serve every product, and not every map "
                   "needs them")
        out.append("set_option linter.unusedVariables false in")
    elif inst.structured_matrices() or inst.matrix_positions()[0]:
        out.append("-- the indices of the coordinates serve every entry, and not every output needs them all")
        out.append("set_option linter.unusedVariables false in")
    if not reference:
        out.append(EVALUATION_MARK)
    if spaces is not None:
        inputs = [f"(∑ i, {a} i • {basis} i)" if basis else a for a, basis in zip(args, labels)]
        application = f"{inst.application} {' '.join(inputs)}"
        these = "this input" if len(args) == 1 else "these inputs"
        in_basis = f", in the basis `{labels[-1]}`" if labels[-1] else ""
        conclusion = (f"output `k` of `program {rt} {' '.join(args)}` is coordinate `k` of the value of "
                      f"`{inst.application}` at {these}{in_basis}")
        if inst.name in representations.DECOMPOSITIONS:
            conclusion += ", with summands in increasing index order and basis coordinates within each summand"
            target = representations.coordinates(inst, rt, spaces[-1], application, wrap)
        elif labels[-1]:
            target = [f"    program {rt} {' '.join(args)} k = ({labels[-1]}).repr",
                      f"      ({inst.application}" + "".join(f"\n        {i}" for i in inputs) + ") k := by"]
        else:
            target = [wrap(f"    program {rt} {' '.join(args)} k = {application} k := by", 6)]
    else:
        if len(args) == 1:
            point, at = args[0], f"`{args[0]}`"
        elif compact_addition or group_matrix_operation or general_linear_operation or affine_operation or unitary_polynomial:
            point = f"(Fin.append {args[0]} {args[1]})"
            at = f"the coordinates of `{args[0]}` followed by those of `{args[1]}`"
        else:
            point = "![" + ", ".join(circuit.labels) + "]"
            at = "the coordinates of " + " followed by those of ".join(f"`{a}`" for a in args)
        conclusion = (f"output `k` of `program {rt} {' '.join(args)}` is the polynomial "
                      f"`{inst.application} k` evaluated at {at}")
        target = [wrap(f"    program {rt} {' '.join(args)} k = eval {point} ({inst.application} k) := by", 6)]
    if fixed:
        intro = f"Let {lets_text}"
    else:
        hyp_words = f" with {listing(hypotheses)}" if hypotheses else ""
        intro = f"Let `{ring}` be a {scope}{primes_phrase(circuit.primes)}{hyp_words}, and let {lets_text}"
    if any(parts == RATIONAL for _, parts in certificates):
        out.append("-- the facts that the primes are nonzero serve `field_simp`, which not every output needs")
        out.append("set_option linter.unusedVariables false in")
    out.append(wrap_doc(f"/-- {intro}. Then {conclusion}. -/"))
    # the coordinate vectors of objects whose basis size is an expression, such as `2 * 2` for matrices, have that
    # index type, so that the lemmas about the basis apply to the sums over it
    sizes = [str(n) for n in circuit.sizes]
    if spaces is not None:
        for index, (space, obj) in enumerate(zip(spaces, circuit.objects)):
            if obj is not None:
                text = inst.basis_index(obj, space)
                if text is not None and nat_expression(text) == circuit.sizes[index] and \
                        lean_index().type_head(declaration(obj, "x")["name"]) in EXPRESSION_INDEXED:
                    sizes[index] = f"({text})"
    inputs_binders = [f"({' '.join(a for a, _ in items)} : Fin {size} → {ring_type if fixed else ring})"
                      for size, items in itertools.groupby(zip(args, sizes[:-1]), key=lambda item: item[1])]
    if fixed:
        binders = []
    else:
        # a prime that the map's own hypotheses make invertible takes its instance from them, not a second one
        stated = {f"[{h}]" for h in hypotheses}
        binders = [*(b for b in circuit.binders(cls) if b not in stated), *(f"[{h}]" for h in hypotheses)]
    binders += [*inst.parameter_binders, *inputs_binders, *circuit.domain_binders(), f"(k : Fin {sizes[-1]})"]
    out.append(header("theorem correct", binders, ":"))
    out += target
    if indexed:
        out += [*indexed[1], "", f"end Circuits.{key}", ""]
        return "\n".join(out)
    if compact_addition:
        out += [f"  simp only [{inst.name}, basisAddition, program, map_add, eval_X,",
                "    Fin.append_left, Fin.append_right]",
                "", f"end Circuits.{key}", ""]
        return "\n".join(out)
    out += circuit.inverse_haves(certificates)
    if jordan_half:
        out.append(f"  have hne2 : (2 : {ring}) ≠ 0 := Invertible.ne_zero _")
    closings = circuit.closings(certificates, tolerant=True)
    characteristic = next((match[1] for binder in binders
                           if (match := re.fullmatch(rf"\[CharP {ring} ([2-9]|\d{{2,}})\]", binder))), None)
    if (characteristic and not integral_block and not inst.name.startswith("octonion") and
            closings and closings[-1] == "  all_goals ring"):
        # A normalized difference can have coefficients divisible by the characteristic.
        closings[-1:] = [
            "  all_goals first | ring1 |",
            f"    (apply sub_eq_zero.mp; ring_nf; simp [show ({characteristic} : {ring}) = 0 from by",
            f"      exact_mod_cast CharP.cast_eq_zero {ring} {characteristic}])",
        ]
    if reduce_residues and closings and closings[-1] == "  all_goals ring":
        modulus = fixed_modulus[1]
        closings[-1:] = [
            "  all_goals first | ring1 | (",
            "    apply sub_eq_zero.mp",
            "    ring_nf",
            f"    all_goals simp [show ({modulus} : {ring_type}) = 0 by decide]",
            "    all_goals reduce_mod_char",
            "    all_goals ring1)",
        ]
    if reference:
        ring_arg = [] if fixed else [ring]
        out.append(f"  rw [← Circuits.{reference[0]}.correct {' '.join([*ring_arg, *args])} k]")
        scope = "all_goals " if same_output_terms(program, reference[1]) else ""
        out.append(f"  {scope}simp only [program, Circuits.{reference[0]}.program]")
        out.append(f"  {scope}fin_cases k")
        out.append("  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]")
        out += closings
        out += ["", f"end Circuits.{key}", ""]
        return "\n".join(out)
    if apolar.applicable(inst):
        return "\n".join([*out, *apolar.proof(rt), "", f"end Circuits.{key}", ""])
    series = load_rule("circuit_power_series").proof(inst, rt, quotient_power_facts, remainder,
                                                     coefficient_text, wrap, wrap_list)
    if series:
        text = "\n".join([*out, *series, *closings, "", f"end Circuits.{key}", ""])
        if "(by quotient_side)" in text:
            text = text.replace(f"import {SUPPORT_GENERAL}\n", f"import {SUPPORT_EVALUATION}\n")
        return text
    representation = representations.proof(inst, rt, wrap, wrap_list, closings)
    if representation:
        return "\n".join([*out, *representation, "", f"end Circuits.{key}", ""])
    combinatorial = load_rule("circuit_combinatorial_instances").proof(inst, rt, wrap, input_append_fact)
    if combinatorial:
        return "\n".join([*out, *combinatorial, "", f"end Circuits.{key}", ""])
    algebra = load_rule("circuit_algebra_tables").proof(inst, rt, wrap, wrap_list, closings)
    if algebra:
        return "\n".join([*out, *algebra, "", f"end Circuits.{key}", ""])
    small = load_rule("circuit_finite_coordinates").proof(inst, wrap, wrap_list)
    if small:
        return "\n".join([*out, *small, "", f"end Circuits.{key}", ""])
    integral = load_rule("circuit_integral_instances").proof(inst, wrap, wrap_list)
    if integral:
        return "\n".join([*out, *integral, "", f"end Circuits.{key}", ""])
    if inst.name in ("greenAlgebraMultiplication", "greenAlgebraSquaring") and inst.values.get("p") == "5":
        proof = load_rule("circuit_basis_products").green_proof(sys.modules[__name__], inst, rt, closings)
        return "\n".join([*out, *proof, "", f"end Circuits.{key}", ""])
    nested_jordan = load_rule("circuit_jordan_instances").proof(inst, rt, wrap, wrap_list, input_append_fact,
                                                               closings)
    if nested_jordan:
        return "\n".join([*out, *nested_jordan, "", f"end Circuits.{key}", ""])
    groups = load_rule("circuit_group_instances")
    if inst.name == "so3WignerDMatrix" and circuit.values.get("l") == 1:
        return "\n".join([*out, *rotations.wigner(groups.matrix_indices), "", f"end Circuits.{key}", ""])
    group_coordinates = rotations.clifford(inst, rt, groups.matrix_indices, wrap_list)
    if not group_coordinates:
        group_coordinates = groups.coordinate_proof(inst, rt, wrap_list)
    if group_coordinates:
        out += [*group_coordinates, "", f"end Circuits.{key}", ""]
        return "\n".join(out)
    residue_proof = load_rule("circuit_residue_coordinates").proof(sys.modules[__name__], inst, rt)
    if residue_proof is not None:
        out += [*residue_proof, "", f"end Circuits.{key}", ""]
        text = "\n".join(out)
        if "(by quotient_side)" in text:
            text = text.replace(f"import {SUPPORT_GENERAL}\n", f"import {SUPPORT_EVALUATION}\n")
        return text
    if group_matrix_operation:
        out += [*group_matrix_coordinate_proof(inst, rt, group_matrix_operation[1], closings),
                "", f"end Circuits.{key}", ""]
        return "\n".join(out)
    if general_linear_operation:
        out += [*general_linear_coordinate_proof(inst, rt, general_linear_operation[1], closings),
                "", f"end Circuits.{key}", ""]
        return "\n".join(out)
    if affine_operation:
        out += [*affine_coordinate_proof(inst), "", f"end Circuits.{key}", ""]
        return "\n".join(out)
    if unitary_polynomial:
        out += [*unitary_coordinate_proof(inst), "", f"end Circuits.{key}", ""]
        return "\n".join(out)
    if coordinate_inverse:
        out += [*coordinate_inverse_proof(inst, rt), "", f"end Circuits.{key}", ""]
        return "\n".join(out)
    elif projective_permutation:
        width = circuit.sizes[-1]
        size = inst.values["n"]
        values = ", ".join(map(str, projective_inverse_indices(width)))
        out += [f"  have hIndex (i : Fin {width}) :",
                wrap(f"      projectiveLinearGroupInverseIndex {size} i = ![{values}] i := by", 8),
                "    fin_cases i <;> decide",
                "  simp only [projectiveLinearGroupInverse, LinearMap.funLeft_apply, hIndex]",
                "  fin_cases k <;> simp [program]"]
        out += ["", f"end Circuits.{key}", ""]
        return "\n".join(out)
    if tensor_square:
        n = circuit.sizes[0]
        formula = ("ExteriorBosonizationHopfAlgebras.comulCoeff" if inst.name.startswith("exterior")
                   else "TaftAlgebras.comulCoeff")
        indices = ", ".join("![" + ", ".join(str(j * n + l) for l in range(n)) + "]" for j in range(n))
        out += [
            f"  have hIndex (j l : Fin {n}) : (@finProdFinEquiv {n} {n}) (j, l) =",
            wrap(f"      (![{indices}] : Fin {n} → Fin {n} → Fin {n ** 2}) j l := by", 8),
            "    fin_cases j <;> fin_cases l <;> decide",
        ]
        simp = ["hIndex", "Finset.prod_range_succ"]
        if inst.name == "taftComultiplication":
            width = int(inst.values["n"])
            entries = ", ".join(f"({i // width}, {i % width})" for i in range(n))
            out += [
                f"  have hParts (i : Fin {n}) : (@finProdFinEquiv {width} {width}).symm i =",
                wrap(f"      (![{entries}] : Fin {n} → Fin {width} × Fin {width}) i := by", 8),
                "    fin_cases i <;> decide",
            ]
            simp.append("hParts")
        out += [
            f"  rw [{inst.name}]",
            f"  obtain ⟨⟨j, l⟩, rfl⟩ := (@finProdFinEquiv {n} {n}).surjective k",
            "  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,",
            "    smul_eq_mul, Catalogue.HopfQuiverLocal.tensorSquareMap_repr]",
            "  fin_cases j <;> fin_cases l",
            wrap_list("  all_goals simp +decide [", unique(["program", "Fin.sum_univ_succ", *simp,
                      formula, *inst.unfold(), *SIGN_LEMMAS]), "]", 4),
            *closings, "", f"end Circuits.{key}", "",
        ]
        return "\n".join(out).replace(f"import {SUPPORT_GENERAL}\n", f"import {SUPPORT_EVALUATION}\n")
    if inst.name == "taftAntipode" and inst.values.get("n") == "2" and circuit.values.get("zeta") == -1:
        x = args[0]
        out += [
            wrap(f"  let b := {labels[0]}", 6),
            "  have hParts (i : Fin 4) : (@finProdFinEquiv 2 2).symm i =",
            "      (![(0, 0), (0, 1), (1, 0), (1, 1)] : Fin 4 → Fin 2 × Fin 2) i := by",
            "    fin_cases i <;> decide",
            "  have hIndex (i j : Fin 2) : finProdFinEquiv (i, j) =",
            "      (!![0, 1; 2, 3] : Matrix (Fin 2) (Fin 2) (Fin 4)) i j := by",
            "    fin_cases i <;> fin_cases j <;> decide",
            f"  have hBasis (i j : Fin 4) : b.repr ({inst.application} (b i)) j =",
            f"      (!![1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0; 0, -1, 0, 0] : Matrix (Fin 4) (Fin 4) {rt}) i j := by",
            "    rw [taftAntipode, Module.Basis.constr_basis]",
            "    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self]",
            "    fin_cases i <;> fin_cases j",
            "    all_goals simp +decide [b, hParts, hIndex, Module.Basis.repr_self, Finsupp.single_apply]",
            f"  change program {rt} {x} k = b.repr ({inst.application} (∑ i, {x} i • b i)) k",
            "  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,",
            "    smul_eq_mul, hBasis, program]",
            "  fin_cases k",
            "  all_goals simp [Fin.sum_univ_succ]",
            *closings, "", f"end Circuits.{key}", "",
        ]
        return "\n".join(out).replace(f"import {SUPPORT_GENERAL}\n", f"import {SUPPORT_EVALUATION}\n")
    if truncated_trace:
        n, x = inst.values["n"], args[0]
        basis = labels[0]
        matrix_size = int(n)
        indices = ", ".join("![" + ", ".join(str(q * matrix_size ** 2 + i * (matrix_size + 1))
                                                for i in range(matrix_size)) + "]" for q in range(d))
        out += [
            wrap(f"  have hTrace : {inst.application} (∑ i, {x} i • {basis} i) =", 6),
            f"      ∑ q : Fin {d}, (∑ i : Fin {n}, {x} (finProdFinEquiv (q, finProdFinEquiv (i, i)))) •",
            f"        TruncatedCoefficients.basis {d} {rt} q := by",
            "    conv_lhs => rw [← Module.Basis.equivFun_symm_apply,",
            "      MatrixAlgebrasOverTruncatedPolynomialRings.basis, TruncatedCoefficients.basis,",
            "      ← quotientMatrixOfCoords_eq]",
            "    simp only [matrixTraceOverTruncatedPolynomials, Matrix.traceLinearMap_apply, Matrix.trace, Matrix.diag_apply,",
            "      quotientMatrixOfCoords, Matrix.of_apply, TruncatedCoefficients.basis, monicQuotientBasis_apply]",
            "    rw [Finset.sum_comm]",
            "    simp only [Finset.sum_smul]",
            f"  have hIndex (q : Fin {d}) (i : Fin {n}) : finProdFinEquiv (q, finProdFinEquiv (i, i)) =",
            f"      (![ {indices} ] : Fin {d} → Fin {n} → Fin {d * matrix_size ** 2}) q i := by",
            "    fin_cases q <;> fin_cases i <;> decide",
            "  rw [hTrace, Module.Basis.repr_sum_self]",
            "  simp only [program]",
            "  fin_cases k",
            "  all_goals simp [Fin.sum_univ_succ, hIndex]",
            *closings, "", f"end Circuits.{key}", "",
        ]
        return "\n".join(out)
    if inst.values.get("n") == "2" and (inst.name == "matrixDeterminantOverTruncatedPolynomials" or
            inst.name == "matrixDeterminantOverFieldExtensions" and degree_one_matrix):
        modulus = f"(Polynomial.X ^ {d} : Polynomial {rt})" if truncated_matrix else degree_one_matrix_modulus
        out += quotient_matrix_det_two_proof(inst, rt, modulus, d, closings)
        out += ["", f"end Circuits.{key}", ""]
        return "\n".join(out).replace(f"import {SUPPORT_GENERAL}\n", f"import {SUPPORT_EVALUATION}\n")
    if inst.name == "matrixDeterminantOverTruncatedPolynomials" and inst.values.get("n") == "1":
        out += [
            "  have hOne : (@finProdFinEquiv 1 1) (0, 0) = 0 := by decide",
            f"  have hIndex (q : Fin {d}) : (@finProdFinEquiv {d} 1) (q, 0) = q := by",
            "    fin_cases q <;> decide",
            f"  rw [{inst.name}, quotientDeterminant, Matrix.det_fin_one, quotientMatrixOfCoords_apply]",
            "  all_goals try exact le_trans Polynomial.degree_map_le (Polynomial.degree_X_pow_le _)",
            "  all_goals try (solve | simp [Polynomial.coeff_map, Polynomial.coeff_X_pow_self])",
            "  simp only [mapQuotientBasis, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply,",
            "    hOne, hIndex, MvPolynomial.eval_X, program]",
            "  all_goals fin_cases k",
            "  all_goals first | rfl | simp [hIndex, hOne]",
            "  all_goals try ring1", "", f"end Circuits.{key}", "",
        ]
        return "\n".join(out)
    if inst.name == "trionionConjugation":
        x = args[0]
        out += [
            "  simp only [trionionConjugation, Trionions.basis, StructAlg.basis_repr,",
            "    Hypercomplex.structAlgLinear_apply, structAlg_sum_smul_basis]",
            f"  change program {rt} {x} k = (Pi.single (0 : Fin 3) (2 * {x} 0) : Fin 3 → {rt}) k - {x} k",
            "  simp only [program]",
            "  fin_cases k",
            "  all_goals simp [Pi.single_apply]",
            *closings, "", f"end Circuits.{key}", "",
        ]
        return "\n".join(out)
    if inst.name == "bernsteinAlgebraWeight":
        x = args[0]
        out += [
            "  rw [BernsteinAlgebrasOneAnnihilatingCoordinate.basis, structAlg_sum_smul_basis]",
            f"  change program {rt} {x} k = {x} 0",
            "  fin_cases k",
            "  all_goals simp [program]",
            *closings, "", f"end Circuits.{key}", "",
        ]
        return "\n".join(out)
    if inst.name == "matrixTrace" and circuit.values.get("n", 0) >= 4:
        size = int(inst.values["n"])
        diag = ", ".join(str(i * (size + 1)) for i in range(size))
        out += [
            f"  have hDiag (i : Fin {size}) : finProdFinEquiv (i, i) = ![{diag}] i := by",
            "    fin_cases i <;> decide",
            "  simp only [matrixTrace, LinearMap.pi_apply, Matrix.traceLinearMap_apply, MatrixAlgebras.basis,",
            "    matrix_sum_smul_basis_reindex, Matrix.trace, Matrix.diag_apply, Matrix.of_apply]",
            "  fin_cases k",
            "  all_goals simp [program, hDiag, Fin.sum_univ_succ]",
            *closings, "", f"end Circuits.{key}", "",
        ]
        return "\n".join(out)
    if inst.name in ("symmetricMatrixJordanTrace", "hermitianMatrixJordanTrace",
                     "quaternionHermitianMatrixJordanTrace"):
        out += [*jordan_trace_proof(inst, rt, closings), "", f"end Circuits.{key}", ""]
        return "\n".join(out)
    if jordan_entries:
        out += matrix_rules.determinant(inst.name, circuit.values["n"], jordan_entries[1])
        return "\n".join([*out, "", f"end Circuits.{key}", ""])
    if inst.name in ("strictlyUpperTriangularMatrixMultiplication", "strictlyUpperTriangularMatrixCommutator"):
        out += [*strictly_upper_matrix_proof(inst, rt), "", f"end Circuits.{key}", ""]
        return "\n".join(out)
    if inst.name == "multilevelStructuredMatrixVectorProduct" and \
            parameter_literal(circuit.values.get("levels")) == "k2units":
        c, v = args
        out += [
            "  have hK (i : Fin 2) : mixedRadixDigit (fun _ : Fin 1 => 2) i 0 = i := by",
            "    fin_cases i <;> decide",
            "  have hP (i : Fin 4) : mixedRadixDigit (fun _ : Fin 1 => 4) i 0 = i := by",
            "    fin_cases i <;> decide",
            "  rw [multilevelStructuredMatrixVectorProduct]",
            "  erw [LinearMap.mk₂_apply]",
            wrap(f"  change program {rt} {c} {v} k = ∑ (r : Fin 4), ∑ (w : Fin 2), {c} r *", 6),
            "    (∏ j : Fin 1, Matrix.single",
            "      ((@finProdFinEquiv 2 2).symm (mixedRadixDigit (fun _ : Fin 1 => 4) r j)).1",
            "      ((@finProdFinEquiv 2 2).symm (mixedRadixDigit (fun _ : Fin 1 => 4) r j)).2",
            f"      (1 : {rt}) (mixedRadixDigit (fun _ : Fin 1 => 2) k j)",
            f"      (mixedRadixDigit (fun _ : Fin 1 => 2) w j)) * {v} w",
            "  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, hK, hP]",
            "  fin_cases k",
            "  all_goals simp +decide [program, Fin.sum_univ_succ,",
            "    Matrix.single_apply, finProdFinEquiv_symm_apply, Fin.divNat, Fin.modNat]",
            *closings, "", f"end Circuits.{key}", "",
        ]
        return "\n".join(out)
    if inst.name == "matrixMultiplicationWithFixedSparsityPatterns":
        x, y = args
        a, b, c = (inst.values[name] for name in ("a", "b", "c"))
        p, q = inst.values["P"], inst.values["Q"]
        left, right, dest = circuit.sizes
        out += [
            "  let T :=",
            f"    OpenTanuki.Structured.productTensor {rt}",
            wrap(f"      (rowMajorPositions {a} {b} fun x => decide (x ∈ {p})) 0", 8),
            wrap(f"      (rowMajorPositions {b} {c} fun x => decide (x ∈ {q})) 0", 8),
            wrap(f"      (sparsityOutputPositions {p} {q})", 8),
            f"  change program {rt} {x} {y} k = ∑ i : Fin {left}, ∑ j : Fin {right}, T i j k * {x} i * {y} j",
            "  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]",
            "  fin_cases k",
            "  all_goals simp +decide [T, program, rowMajorPositions, sparsityOutputPositions,",
            "    OpenTanuki.Structured.productTensor, OpenTanuki.Structured.coordMatrix,",
            "    Matrix.mul_apply, Fin.sum_univ_succ, List.finRange_succ]",
            *closings, "", f"end Circuits.{key}", "",
        ]
        return "\n".join(out)
    if inst.parameter_definitions and inst.name == "displacementStructuredMatrixTimesDenseMatrix":
        facts, names = inst.matrix_positions()
        out += [*facts,
                "  have hParts (i : Fin 4) : (@finProdFinEquiv 2 2).symm i =",
                "      (![(0, 0), (0, 1), (1, 0), (1, 1)] : Fin 4 → Fin 2 × Fin 2) i := by",
                "    fin_cases i <;> decide",
                "  have hNarrow (i : Fin 2) : (@finProdFinEquiv 2 1) (i, 0) = i := by",
                "    fin_cases i <;> decide",
                "  rw [displacementStructuredMatrixTimesDenseMatrix_apply]",
                "  fin_cases k",
                wrap_list("  all_goals simp +decide [", ["program", "steinShiftEquiv", "denseOfCoords",
                          "OpenTanuki.vecOfMatrix", "hParts", "hNarrow", "Matrix.mul_apply", "Matrix.vecMul",
                          "dotProduct", "Matrix.transpose_apply", "Fin.sum_univ_succ", *names], "]", 4),
                *closings, "", f"end Circuits.{key}", ""]
        return "\n".join(out)
    if inst.name.startswith("truncatedFreeMagmaAlgebra") and inst.values.get("d") == "1":
        generators = inst.values["k"]
        space = f"TruncatedFreeMagmaAlgebras {generators} 1 {rt}"
        coeffs = f"TruncatedFreeMagmaAlgebras.tensor {generators} 1 {rt}"
        length = f"TruncatedFreeMagmaAlgebras.word {generators} 1"
        out += [
            f"  have hLength : ∀ i, ({length} i).length = 1 := by decide",
            f"  have hZero (i j o) : {coeffs} i j o = 0 := by",
            "    simp [TruncatedFreeMagmaAlgebras.tensor, hLength]",
            f"  have hProduct (u v : {space}) : u * v = 0 := by",
            "    apply StructAlg.equivFun.injective",
            "    ext o",
            "    simp [StructAlg.equivFun_apply, StructAlg.mul_apply, hZero]",
        ]
        if inst.name.endswith("Squaring"):
            out += [f"  rw [{inst.name}]", "  erw [eval_diagonalPolynomial_sum]"]
        else:
            out += [f"  rw [{inst.name}]"]
        out += [
            "  simp only [LinearMap.sub_apply, LinearMap.flip_apply, LinearMap.mul_apply',",
            "    Hypercomplex.associatorMap_apply, hProduct, sub_zero, map_zero, Finsupp.zero_apply]",
            "  fin_cases k <;> simp [program] <;> rfl",
            "", f"end Circuits.{key}", "",
        ]
        return "\n".join(out)
    if inst.name == "iteratedMatrixMultiplicationPolynomial" and inst.values.get("d") == "1":
        x = args[0]
        out += [
            "  rw [iteratedMatrixMultiplicationPolynomial]",
            "  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, Matrix.mul_one]",
            f"  change program {rt} {x} k = eval {x} (MvPolynomial.X 0)",
            "  fin_cases k",
            "  all_goals simp [program]",
            *closings, "", f"end Circuits.{key}", "",
        ]
        return "\n".join(out)
    first, second = inst.lemmas()
    extra = getattr(inst, "extra_lemmas", ([], []))
    first, second = [*first, *extra[0]], [*second, *extra[1]]
    if inst.mentions(r"\bPi\.single\b"):
        second.append("Pi.single_apply")
    if inst.name == "quadraticFieldConjugation":
        first += [*STRUCT_ALG_LEMMAS, "AlgEquiv.toLinearMap_apply"]
        second += [*STRUCT_ALG_LEMMAS, "AlgEquiv.toLinearMap_apply",
                   "OpenTanuki.FieldTheory.MultiQuadModel.flipRoot_apply"]
    if inst.name == "monomial":
        out += [
            "  fin_cases k",
            "  all_goals simp [program, Catalogue.monomial, Fin.prod_univ_succ]",
            *closings, "", f"end Circuits.{key}", "",
        ]
        return "\n".join(out)
    if inst.name == "nilpotentLieAlgdbBracket" and inst.values.get("n") == "4":
        out += [
            f"  have hTable : NilpotentLieAlgebrasLieAlgdb.deGraaf 4 2 (0 : {rt}) = [(1, 2, 3, 1)] := rfl",
            "  simp only [hTable, nilpotentLieAlgdbBracket, LinearMap.mul_apply',",
            "    NilpotentLieAlgebrasLieAlgdb.basis, StructAlg.basis_repr, structAlg_sum_smul_basis,",
            "    StructAlg.mul_apply, structAlg_equivFun_symm_apply_apply]",
            "  fin_cases k",
            "  all_goals simp +decide [program, Fin.sum_univ_succ, NilpotentLieAlgebrasLieAlgdb.tensor,",
            "    NilpotentLieAlgebrasLieAlgdb.lookup]",
            *closings, "", f"end Circuits.{key}", "",
        ]
        return "\n".join(out)
    if matrix_jordan:
        second += ["Matrix.mul_apply", "Matrix.single_apply", "Matrix.smul_apply", "Matrix.add_apply",
                   "Fin.divNat", "Fin.modNat", "Fin.val_natCast", "Matrix.sum_apply", "smul_eq_mul"]
        module = mapping["formalization"]["module"]
        if module == "Catalogue.JordanAlgebrasComplexHermitianMatrices":
            second += ["QuadraticAlgebra.re_star", "QuadraticAlgebra.im_star", "QuadraticAlgebra.re_mul",
                       "QuadraticAlgebra.im_mul", "QuadraticAlgebra.re_smul", "QuadraticAlgebra.im_smul",
                       "QuadraticAlgebra.re_one", "QuadraticAlgebra.im_one", "QuadraticAlgebra.re_zero",
                       "QuadraticAlgebra.im_zero"]
        if module == "Catalogue.JordanAlgebrasQuaternionHermitianMatrices":
            second += [f"Quaternion.{axis}_{operation}" for axis in ("re", "imI", "imJ", "imK")
                       for operation in ("mul", "star", "smul")]
    if inst.name.startswith("steinerLoopAlgebra"):
        out += [
            "  have hLoop (i j : Fin 4) :",
            "      (SteinerLoops.equiv steinerTriple) ((SteinerLoops.equiv steinerTriple).symm i *",
            "        (SteinerLoops.equiv steinerTriple).symm j) =",
            "      (!![0, 1, 2, 3; 1, 0, 3, 2; 2, 3, 0, 1; 3, 2, 1, 0] : Matrix (Fin 4) (Fin 4) (Fin 4)) i j := by",
            "    fin_cases i <;> fin_cases j <;> decide",
        ]
        out += [
            f"  rw [{inst.name}]",
            "  simp only [SteinerLoopAlgebras.basis, MagmaAlgebra.associatorMap, MagmaAlgebra.squaring,",
            "    eval_diagonalPolynomial_sum, LinearMap.mul_apply', Hypercomplex.associatorMap_apply,",
            "    map_sub, Finsupp.coe_sub, Pi.sub_apply, repr_mul_eq_structureTensor,",
            "    Module.Basis.repr_sum_self, structureTensor_magmaAlgebra_basis, tableTensor, hLoop]",
            "  fin_cases k",
            "  all_goals simp +decide [program, Fin.sum_univ_succ]",
            *closings, "", f"end Circuits.{key}", "",
        ]
        return "\n".join(out)
    if inst.name in ("iteratedMatrixMultiplication", "iteratedMatrixMultiplicationPolynomial") and \
            circuit.values.get("d") != 2:
        second += ["List.ofFn_succ", "List.ofFn_zero", "List.prod_cons", "List.prod_nil", "Matrix.mul_one",
                   "Matrix.mul_apply", "Matrix.one_apply", "finProdFinEquiv_pair"]
    if inst.name == "matrixPower" and circuit.values.get("d") != 1:
        second += ["pow_succ", "pow_zero", "one_mul", "mul_one", "Matrix.mul_apply", "Matrix.one_apply"]
    if fomin_table:
        out += fomin_coordinate_table(inst, rt)
        first += ["FominKirillovE3Deformations.basis"]
        second += ["FominKirillovE3Deformations.basis", "hTable", "values"]
    facts = [inst.quotient_cache[o][0:3] for o in inst.quotient_cache]
    for lines, names, basis_name in facts:
        out += lines
        # a unit of the ring in the polynomial comes out as its value, as `simp` writes it in the goal
        units = ", Units.val_neg, Units.val_one" if any("ˣ" in line for line in lines) else ""
        out.append(f"  simp only [{basis_name}{units}] at {' '.join(names)}")
    tower_bases = set()
    for lines, _, basis_name in inst.tower_cache.values():
        out += lines
        tower_bases.add(basis_name)
        if basis_name == "AesColumnRing.basis":
            tower_bases.add("AesColumnRing.ofBytes")
    if matrix_norm:
        out += quotient_norm_proof(inst, rt, second, closings)
        out += ["", f"end Circuits.{key}", ""]
        return "\n".join(out).replace(f"import {SUPPORT_GENERAL}\n", f"import {SUPPORT_EVALUATION}\n")
    if inst.name == "linearizedPolynomialEvaluation" and ring_type == "ZMod 2":
        out += linearized_evaluation_proof(inst, closings)
        out += ["", f"end Circuits.{key}", ""]
        return "\n".join(out).replace(f"import {SUPPORT_GENERAL}\n", f"import {SUPPORT_EVALUATION}\n")
    if inst.name in ("truncatedSkewPolynomialMultiplication", "truncatedSkewPolynomialSquaring"):
        modulus = univariate(without_type_ascription(inst.values.get("g", "")))
        if inst.values.get("m") == "1" and modulus == [0, 1] and d <= 6:
            tensor = unit_tensor_instance(inst, d)
            out += tensor["tensor_facts"]
            second += tensor["tensor_simp"]
    if degree_one_matrix:
        proof_args = "hDegree hLead" if "g" in circuit.free_parameters else "(by quotient_side) (by quotient_side)"
        out += degree_one_basis_facts(degree_one_matrix_modulus, rt, proof_args)
        second += ["hBasisZero", "hOne", "Matrix.traceLinearMap_apply", "Matrix.trace",
                   "Matrix.transposeLinearEquiv_apply", "Matrix.transpose_apply", "LinearEquiv.coe_toLinearMap"]
    structured = inst.structured_matrices()
    if structured:
        # the map reads its matrices through its `_apply` theorem, and the index of each coordinate is decided
        apply_name, helpers, lines, names = structured
        out += lines
        first = [*helpers, *first, *names]
        second = [*second, *helpers, *names]
    lines, names = inst.matrix_positions()
    out += lines
    first, second = [*first, *names], [*second, *names, *(["finProdFinEquiv_pair"] if names else [])]
    if inst.name == "linearizedPolynomialComposition" and ring_type == "ZMod 2":
        m, modulus = inst.values.get("m"), inst.values.get("g")
        g = univariate(without_type_ascription(modulus or ""))
        if not g or g[-1] != 1 or m != str(len(g) - 1) or m not in ("1", "2", "3"):
            raise GeneratorError(f"{key}: the linearized composition rule needs a small monic quotient")
        powers = sorted({a + b * (2 ** i) for a in range(int(m)) for b in range(int(m)) for i in range(int(m))})
        lines, names = quotient_remainder_facts(g, modulus, powers)
        out += lines
        second += names
        second += ["← pow_add", "Polynomial.coeff_add", "Polynomial.coeff_sub", "Polynomial.coeff_neg",
                   "Polynomial.coeff_X_pow", "Polynomial.coeff_X", "Polynomial.coeff_one"]
    out.append("  simp only [program]")
    out.append("  fin_cases k")
    out.append("  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]")
    unfold = [name for name in inst.unfold() if name not in tower_bases]
    first_unfold = [name for name in inst.unfold(first=True) if name not in tower_bases]
    map_evaluation = [inst.name]
    if inst.uses("Catalogue.associatorMap"):
        unfold = [name for name in unfold if name != "associatorMap"]
        first_unfold = [name for name in first_unfold if name != "associatorMap"]
        first.append("Catalogue.associatorMap_apply")
    if inst.name in ("mutatedMatrixCommutator", "mutatedMatrixAssociator"):
        n, coefficient = inst.values["n"], inst.values["lam"]
        algebra = f"QuasiassociativeMatrixMutations {n} {rt} {coefficient}"
        operands, expression = (("a b", "a * b - b * a") if inst.name == "mutatedMatrixCommutator" else
                                ("a b c", "(a * b) * c - a * (b * c)"))
        out.insert(out.index("  simp only [program]"),
                   f"  have hMap ({operands} : {algebra}) : {inst.application} {operands} = {expression} := rfl")
        map_evaluation = ["hMap"]
        second.append("hMap")
    if fomin_table:
        unfold = [name for name in unfold if not name.startswith("FominKirillovE3Deformations.")]
        first_unfold = [name for name in first_unfold if not name.startswith("FominKirillovE3Deformations.")]
    out.append(wrap_list("  all_goals conv_rhs => simp only [",
                         unique([apply_name, *UNFOLD, *first]) if structured else
                         unique([*map_evaluation, *first_unfold, *UNFOLD, *first]), "]", 4))
    if inst.uses("Catalogue.tensorBilin") and any(circuit.objects):
        # a bilinear map given by a tensor on the coordinate vectors, read on an algebra, carries the algebra's
        # module structure, which `simp` does not identify with that of the coordinate vectors
        out.append("  all_goals try erw [tensorBilin_apply]")
    out.append(wrap_list("  all_goals conv_rhs => simp +decide [",
                         unique([*EVALUATE, *SIGN_LEMMAS, *GENERAL_EVALUATE, *unfold, *UNFOLD, *second]), "]", 4))
    out += closings
    out += ["", f"end Circuits.{key}", ""]
    text = "\n".join(out)
    if "(by quotient_side)" in text or "isPrimitiveRoot_neg_one_two" in text:
        # the tactic for the side conditions of quotient rings and the lemma on -1 are in the evaluation support module
        text = text.replace(f"import {SUPPORT_GENERAL}\n", f"import {SUPPORT_EVALUATION}\n")
    return text


def group_matrix_coordinate_proof(inst, ring, operation, closings):
    """Evaluate group coordinate polynomials using the matrix lemmas in the framework."""
    circuit = inst.circuit
    width = circuit.sizes[-1]
    rows = next((n for n in range(1, width + 1) if n * n == width), None)
    if rows is None or any(size != width for size in circuit.sizes):
        raise GeneratorError(f"{circuit.key}: group coordinates must enumerate equal-sized square matrices")
    indices = "; ".join(", ".join(str(i * rows + j) for j in range(rows)) for i in range(rows))
    family = "OpenTanuki.GroupTheory.Coordinates"
    x = circuit.args[0]
    adjugate = ["Matrix.adjugate_fin_two"] if rows == 2 else ["Matrix.adjugate_fin_three"]
    if operation in ("glMulPoly", "slConjPoly"):
        y = circuit.args[1]
        eval_theorem = f"{family}.eval_{operation}_matrix (A {x}) (A {y}) k"
        operations = ["Matrix.mul_apply", *(adjugate if operation == "slConjPoly" else [])]
    else:
        eval_theorem = f"{family}.eval_slInvPoly_matrix (A {x}) k"
        operations = adjugate
    return [
        f"  let A (v : Fin {width} → {ring}) : Matrix (Fin {rows}) (Fin {rows}) {ring} :=",
        "    Matrix.of fun i j => v (finProdFinEquiv (i, j))",
        f"  have hVec (v : Fin {width} → {ring}) : OpenTanuki.vecOfMatrix (A v) = v := by",
        "    funext q",
        "    simp [A, OpenTanuki.vecOfMatrix]",
        f"  have hIndex (i j : Fin {rows}) : finProdFinEquiv (i, j) =",
        wrap(f"      (!![{indices}] : Matrix (Fin {rows}) (Fin {rows}) (Fin {width})) i j := by", 8),
        "    fin_cases i <;> fin_cases j <;> decide",
        f"  have he := {eval_theorem}",
        "  simp only [hVec] at he",
        f"  rw [{inst.name}, he]",
        f"  obtain ⟨⟨i, j⟩, rfl⟩ := (@finProdFinEquiv {rows} {rows}).surjective k",
        "  simp only [OpenTanuki.vecOfMatrix, Equiv.symm_apply_apply]",
        "  fin_cases i <;> fin_cases j",
        wrap_list("  all_goals simp [", ["A", "program", "hIndex", "Matrix.of_apply", "Fin.sum_univ_succ",
                  *operations], "]", 4),
        *closings,
    ]


def projective_inverse_indices(width):
    """Return the coordinate permutation checked against the catalogue by Lean."""
    n = math.isqrt(math.isqrt(width))
    if n**4 != width or n == 0:
        raise GeneratorError("projective inverse coordinates must have fourth-power width")
    return [
        (b * n + a) * n**2 + (j * n + i)
        for i, j, a, b in itertools.product(range(n), repeat=4)
    ]


def stein_shift_definition():
    """The documented lower-shift Stein operator, whose nilpotent part has square zero."""
    return [
        "private def steinShiftEquiv (R : Type*) [Field R] :",
        "    Matrix (Fin 2) (Fin 2) R ≃ₗ[R] Matrix (Fin 2) (Fin 2) R :=",
        "  let Z : Matrix (Fin 2) (Fin 2) R := !![0, 0; 1, 0]",
        "  let N := ((mulLinearMap R).flip Z.transpose).comp (mulLinearMap R Z)",
        "  have hZ : Z * Z = 0 := by",
        "    ext i j; fin_cases i <;> fin_cases j <;> simp [Z, Matrix.mul_apply, Fin.sum_univ_succ]",
        "  LinearEquiv.ofLinearMap (steinDisplacement R Z Z.transpose) (LinearMap.id + N)",
        "    (LinearMap.ext fun A => by",
        "      simp [N, steinDisplacement, Matrix.mul_add, ← Matrix.mul_assoc, hZ])",
        "    (LinearMap.ext fun A => by",
        "      simp [N, steinDisplacement, Matrix.mul_sub, ← Matrix.mul_assoc, hZ])",
        "",
    ]


def input_append_fact(circuit):
    """Match closed coordinates of Fin.append to the circuit's input ordering."""
    x, y = circuit.args
    return [
        wrap(f"  have hPoint : Fin.append {x} {y} = ![{', '.join(circuit.labels)}] := by", 6),
        "    funext i",
        "    fin_cases i",
        "    all_goals rfl",
    ]


def general_linear_coordinate_proof(inst, ring, operation, closings):
    """Evaluate matrix group polynomials including the inverse-determinant coordinate."""
    circuit = inst.circuit
    n = int(inst.values["n"])
    if n not in (2, 3):
        raise GeneratorError(f"{circuit.key}: determinant coordinates need matrix size two or three")
    width = n * n
    x, *rest = circuit.args
    y = rest[0] if rest else ""
    point = f"(Fin.append {x} {y})" if y else x
    args = " ".join(circuit.args)
    matrix_variables = "OpenTanuki.GroupTheory.Coordinates.matrixVariables"
    left = f"(Fin.castAdd {circuit.sizes[1]} ∘ Fin.castSucc)" if y else "Fin.castSucc"
    right = (f"(Fin.natAdd {width + 1} ∘ Fin.castSucc)" if operation != "adjointPoly"
             else f"(Fin.natAdd {width + 1})")
    delta = f"(Fin.last {width})"
    left_delta = f"({delta}.castAdd {circuit.sizes[1]})" if y else delta
    delta_poly = f"(MvPolynomial.X {left_delta})"
    adjugate = f"Matrix.adjugate_fin_{'two' if n == 2 else 'three'}"
    determinant = f"Matrix.det_fin_{'two' if n == 2 else 'three'}"
    indices = "; ".join(", ".join(str(i * n + j) for j in range(n)) for i in range(n))
    lines = [
        wrap(f"  let A := {matrix_variables} {ring} (n := {n}) (N := {sum(circuit.sizes[:-1])}) {left}", 6),
        f"  have hIndex (i j : Fin {n}) : finProdFinEquiv (i, j) =",
        f"      (!![{indices}] : Matrix (Fin {n}) (Fin {n}) (Fin {width})) i j := by",
        "    fin_cases i <;> fin_cases j <;> decide",
    ]
    if y:
        lines += input_append_fact(circuit)
        lines.append(wrap(f"  let B := {matrix_variables} {ring} (n := {n}) "
                          f"(N := {sum(circuit.sizes[:-1])}) {right}", 6))
    if operation == "mulPoly":
        raw = "A * B"
        final = f"{delta_poly} * MvPolynomial.X ({delta}.natAdd {width + 1})"
    elif operation == "invPoly":
        raw = f"{delta_poly} • A.adjugate"
        final = "A.det"
    else:
        raw = f"A * B * ({delta_poly} • A.adjugate)"
        final = f"MvPolynomial.X ({delta}.natAdd {width + 1})"
    elements = ["program", "A", *(["B", "hPoint"] if y else []), "hIndex", matrix_variables,
                "Matrix.mul_apply", "Matrix.of_apply", "Matrix.smul_apply", "smul_eq_mul", adjugate,
                determinant, "Fin.sum_univ_succ", "-Fin.natAdd_eq_addNat"]
    lines.append(f"  rw [{inst.name}, OpenTanuki.AlgebraicGroups.MatrixAlgGroup.{operation}]")
    if operation != "adjointPoly":
        lines += [
            f"  refine Fin.lastCases (n := {width}) ?_ (fun q => ?_) k",
            "  · simp only [Fin.lastCases_last]",
            wrap(f"    change program {ring} {args} {delta} = eval {point} ({final})", 8),
            wrap_list("    simp [", elements, "]", 6),
            "  all_goals simp only [Fin.lastCases_castSucc]",
        ]
    index = "q" if operation != "adjointPoly" else "k"
    slot = "(finProdFinEquiv (i, j)).castSucc" if operation != "adjointPoly" else "finProdFinEquiv (i, j)"
    lines += [
        f"  obtain ⟨⟨i, j⟩, rfl⟩ := (@finProdFinEquiv {n} {n}).surjective {index}",
        "  simp only [OpenTanuki.vecOfMatrix, Equiv.symm_apply_apply]",
        wrap(f"  change program {ring} {args} ({slot}) = eval {point} (({raw}) i j)", 6),
        "  fin_cases i <;> fin_cases j",
        wrap_list("  all_goals simp [", elements, "]", 4),
        *closings,
    ]
    return lines


def affine_coordinate_proof(inst):
    """Read the row-major linear part and then the translation of an affine map."""
    circuit = inst.circuit
    n = int(inst.values.get("n", 3))
    width = n * n
    if circuit.sizes != [width + n] * len(circuit.sizes):
        raise GeneratorError(f"{circuit.key}: affine coordinates must place the translation after the matrix")
    indices = "; ".join(", ".join(str(i * n + j) for j in range(n)) for i in range(n))
    definitions = [inst.name]
    if inst.name.endswith("Multiplication") and inst.name != "affineGroupMultiplication":
        definitions.append("affineGroupMultiplication")
    if inst.name == "rigidMotionComposition":
        definitions.append("affineGroupMultiplication")
    elements = [
        "program", "hIndex", "LieGroups.affineLinear", "LieGroups.affineTranslation",
        "OpenTanuki.GroupTheory.Coordinates.matrixVariables", "Matrix.of_apply", "Matrix.mul_apply",
        "Matrix.mulVec", "Matrix.transpose_apply", "dotProduct", "Fin.sum_univ_succ",
        "-Fin.natAdd_eq_addNat",
    ]
    point = input_append_fact(circuit) if len(circuit.args) == 2 else []
    if point:
        elements.append("hPoint")
    return [
        *point,
        f"  have hIndex (i j : Fin {n}) : finProdFinEquiv (i, j) =",
        wrap(f"      (!![{indices}] : Matrix (Fin {n}) (Fin {n}) (Fin {width})) i j := by", 8),
        "    fin_cases i <;> fin_cases j <;> decide",
        f"  rw [{', '.join(definitions)}]",
        f"  refine Fin.addCases (m := {width}) (n := {n}) (fun q => ?_) (fun r => ?_) k",
        "  · simp only [Fin.append_left]",
        f"    obtain ⟨⟨i, j⟩, rfl⟩ := (@finProdFinEquiv {n} {n}).surjective q",
        "    simp only [OpenTanuki.vecOfMatrix, Equiv.symm_apply_apply]",
        "    fin_cases i <;> fin_cases j",
        wrap_list("    all_goals simp [", elements, "]", 6),
        "    all_goals ring",
        "  · simp only [Fin.append_right]",
        "    fin_cases r",
        wrap_list("    all_goals simp [", elements, "]", 6),
        "    all_goals ring",
    ]


def unitary_coordinate_proof(inst):
    """Evaluate the real part and imaginary part in their two row-major blocks."""
    circuit = inst.circuit
    n = int(inst.values["n"])
    width = n * n
    if circuit.sizes != [2 * width, 2 * width, 2 * width]:
        raise GeneratorError(f"{circuit.key}: unitary coordinates need two blocks for each matrix")
    indices = "; ".join(", ".join(str(i * n + j) for j in range(n)) for i in range(n))
    definitions = [inst.name]
    if inst.name == "specialUnitaryGroupMultiplication":
        definitions.append("unitaryGroupMultiplication")
    elements = [
        "program", "hIndex", "hPoint", "OpenTanuki.GroupTheory.Coordinates.matrixVariables",
        "Matrix.of_apply", "Matrix.mul_apply", "Matrix.add_apply", "Matrix.sub_apply",
        "Matrix.transpose_apply", "Fin.sum_univ_succ",
    ]
    lines = [
        *input_append_fact(circuit),
        f"  have hIndex (i j : Fin {n}) : finProdFinEquiv (i, j) =",
        wrap(f"      (!![{indices}] : Matrix (Fin {n}) (Fin {n}) (Fin {width})) i j := by", 8),
        "    fin_cases i <;> fin_cases j <;> decide",
        f"  rw [{', '.join(definitions)}]",
        f"  refine Fin.addCases (m := {width}) (n := {width}) (fun q => ?_) (fun q => ?_) k",
    ]
    for side in ("left", "right"):
        lines += [
            f"  · simp only [Fin.append_{side}]",
            f"    obtain ⟨⟨i, j⟩, rfl⟩ := (@finProdFinEquiv {n} {n}).surjective q",
            "    simp only [OpenTanuki.vecOfMatrix, Equiv.symm_apply_apply]",
            "    fin_cases i <;> fin_cases j",
            wrap_list("    all_goals simp [", elements, "]", 6),
            "    all_goals ring",
        ]
    return lines


def coordinate_inverse_proof(inst, ring):
    """Check the signed transpose on each fixed coordinate by definitional equality."""
    circuit = inst.circuit
    x = circuit.args[0]
    if inst.name == "su2Inverse":
        return [
            "  fin_cases k",
            "  all_goals simp [su2Inverse, program, Matrix.mulVec_diagonal]",
        ]
    n = int(inst.values["n"])
    width = n * n
    blocks = 2 if inst.name == "unitaryGroupInverse" else 4
    if circuit.sizes != [blocks * width] * 2:
        raise GeneratorError(f"{circuit.key}: the inverse coordinates do not match the matrix blocks")
    lines = ["  fin_cases k"]
    for block, i, j in itertools.product(range(blocks), range(n), range(n)):
        dst = block * width + i * n + j
        src = block * width + j * n + i
        if blocks == 2:
            rhs = f"{x} {src}" if block == 0 else f"-{x} {src}"
        else:
            rhs = f"({1 if block == 0 else -1} : {ring}) * {x} {src}"
        lines += [f"  · change program {ring} {x} {dst} = {rhs}", "    simp [program]"]
    return lines


def strictly_upper_matrix_proof(inst, ring):
    """Use the library's values of the strict upper matrix units and their coordinates."""
    n = int(inst.values["n"])
    circuit = inst.circuit
    width = circuit.sizes[-1]
    if n < 2 or circuit.sizes != [n * (n - 1) // 2] * 3:
        raise GeneratorError(f"{circuit.key}: strict upper matrix coordinates have the wrong dimensions")
    positions = list(itertools.combinations(range(n), 2))
    indices = ", ".join(f"({i}, {j})" for i, j in positions)
    object_name = "StrictlyUpperTriangularMatrixAlgebras"
    matrix = f"Matrix (Fin {n}) (Fin {n}) {ring}"
    lines = [
        f"  let b := {object_name}.basis {n} {ring}",
        f"  let pairs : Fin {width} → Fin {n} × Fin {n} := ![{indices}]",
    ]
    position_names = {}
    for number, (i, j) in enumerate(positions):
        name = f"hPosition{number}"
        position_names[i, j] = name
        lines.append(f"  have {name} : strictCoord {n} {i} {j} (by decide) = {number} := by decide")
    lines += [
        f"  have hBasis (q : Fin {width}) : (b q : {matrix}) =",
        f"      Matrix.single (pairs q).1 (pairs q).2 (1 : {ring}) := by",
        "    fin_cases q",
    ]
    for (i, j), name in position_names.items():
        lines += [
            f"    · simpa [b, pairs, {name}] using",
            f"        {object_name}.basis_apply {n} {ring} {i} {j} (by decide)",
        ]
    numbering = {pair: i for i, pair in enumerate(positions)}
    entries = "; ".join(", ".join(f"u {numbering[i, j]}" if (i, j) in numbering else "0" for j in range(n))
                        for i in range(n))
    lines += [
        wrap(f"  let A (u : Fin {width} → {ring}) : {matrix} := !![{entries}]", 6),
        f"  have hInput (u : Fin {width} → {ring}) :",
        f"      ((∑ q, u q • b q : {object_name} {n} {ring}) : {matrix}) = A u := by",
        f"    change (strictlyUpperTriangularSubalgebra {n} {ring}).subtype (∑ q, u q • b q) = A u",
        "    rw [map_sum]",
        f"    trans ∑ q : Fin {width}, u q • Matrix.single (pairs q).1 (pairs q).2 (1 : {ring})",
        "    · apply Finset.sum_congr rfl",
        "      intro q _",
        f"      change u q • (b q : {matrix}) = _",
        "      rw [hBasis]",
        "    ext i j",
        "    fin_cases i <;> fin_cases j",
        "    all_goals simp [A, pairs, Matrix.single_apply, Fin.sum_univ_succ]",
        "  fin_cases k",
    ]
    for number, ((i, j), name) in enumerate(position_names.items()):
        lines += [
            f"  · change _ = b.repr _ {number}",
            f"    have hOutput (v : {object_name} {n} {ring}) : b.repr v {number} =",
            f"        (v : {matrix}) {i} {j} := by",
            f"      simpa only [b, {name}] using {object_name}.basis_repr {n} {ring} v {i} {j} (by decide)",
            f"    rw [hOutput]",
            wrap_list("    simp only [", [inst.name, "LinearMap.mul_apply'", "LinearMap.mk₂_apply",
                      "NonUnitalSubalgebra.coe_mul", "NonUnitalSubalgebra.coe_sub"], "]", 6),
            "    erw [hInput, hInput]",
            "    simp [program, A, Matrix.mul_apply, Matrix.sub_apply, Fin.sum_univ_succ]",
            "    all_goals ring",
        ]
    return lines


def jordan_trace_proof(inst, ring, closings):
    """The real trace in the catalogue bases reads the diagonal coordinates."""
    circuit = inst.circuit
    n = int(inst.values["n"])
    width = circuit.sizes[0]
    x = circuit.args[0]
    prefix = "JordanAlgebras"
    if inst.name == "symmetricMatrixJordanTrace":
        family, entry, projections = prefix + "SymmetricMatrices", ring, []
    elif inst.name == "hermitianMatrixJordanTrace":
        family, entry = prefix + "ComplexHermitianMatrices", f"QuadraticAlgebra {ring} (-1) 0"
        projections = ["QuadraticAlgebra.reₗ"]
    else:
        family, entry = prefix + "QuaternionHermitianMatrices", f"Quaternion {ring}"
        projections = ["QuaternionAlgebra.reₗ"]
    diagonal = ", ".join(str(i) for i in range(n))
    basis_names = [f"{family}.toMatrix", f"{family}.basisMatrix", "hermitianBasisMatrix",
                   "Fintype.linearCombination_apply", "Matrix.sum_apply", "Matrix.smul_apply",
                   "Fin.sum_univ_succ"]
    if projections:
        basis_names.append(f"{family}.unit")
    trace = f"Matrix.trace ({family}.toMatrix {n} {ring} {x})"
    simplifiers = ["Matrix.trace", "Matrix.diag_apply", "hDiagonal", "Fin.sum_univ_succ", "program"]
    if inst.name == "hermitianMatrixJordanTrace":
        simplifiers += ["QuadraticAlgebra.re_one"]
    if projections:
        trace = f"({trace}).re"
    return [
        f"  have hDiagonal (i : Fin {n}) : ({family}.toMatrix {n} {ring} {x}) i i =",
        f"      {x} ((![{diagonal}] : Fin {n} → Fin {width}) i) • (1 : {entry}) := by",
        "    fin_cases i",
        wrap_list("    all_goals simp +decide [", basis_names, "]", 6),
        f"  rw [{family}.basis, structAlg_sum_smul_basis]",
        f"  change program {ring} {x} k = {trace}",
        "  fin_cases k",
        wrap_list("  all_goals simp [", simplifiers, "]", 4),
        *closings,
    ]


def quotient_matrix_det_two_proof(inst, ring, modulus, d, closings):
    """Reduce the two products of a 2-by-2 determinant in the polynomial power basis."""
    x = inst.circuit.args[0]
    facts, names = quotient_power_facts([0] * d + [1], "B", range(2 * d - 1),
                                       ["G", "g", "Polynomial.map_pow", "Polynomial.map_X"])
    entries = ", ".join(f"!![{4 * q}, {4 * q + 1}; {4 * q + 2}, {4 * q + 3}]" for q in range(d))
    return [
        f"  let S := MvPolynomial (Fin ({d} * (2 * 2))) {ring}",
        f"  let g := {modulus}",
        f"  have hDegree : g.degree ≤ {d} := by dsimp [g]; quotient_side",
        f"  have hLead : g.coeff {d} = 1 := by dsimp [g]; quotient_side",
        "  let G : Polynomial S := g.map (algebraMap _ S)",
        f"  have hMappedLead : G.coeff {d} = 1 := by",
        f"    change (g.map (algebraMap {ring} S)).coeff {d} = 1",
        "    rw [Polynomial.coeff_map, hLead, map_one]",
        f"  let B := mapQuotientBasis S g {d} hDegree hLead",
        f"  let A := quotientMatrixOfCoords G {d} 2 MvPolynomial.X",
        f"  have hCoordinates (i j : Fin 2) (q : Fin {d}) : B.repr (A i j) q =",
        "      MvPolynomial.X (finProdFinEquiv (q, finProdFinEquiv (i, j))) := by",
        "    have h := quotientMatrixOfCoords_apply G _ 2 (Polynomial.degree_map_le.trans hDegree)",
        "      hMappedLead MvPolynomial.X i j",
        "    change A i j = B.equivFun.symm _ at h",
        "    rw [h, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]",
        f"  have hTensor (a b q : Fin {d}) : OpenTanuki.structureTensor B a b q =",
        "      basisPowCoord B ((a : ℕ) + b) q := by",
        "    exact structureTensor_monicQuotientBasis _ _ _ _ _ _ _",
        *facts,
        f"  have hIndex (q : Fin {d}) (i j : Fin 2) : finProdFinEquiv (q, finProdFinEquiv (i, j)) =",
        wrap(f"      (![{entries}] : Fin {d} → Matrix (Fin 2) (Fin 2) (Fin {4 * d})) q i j := by", 8),
        "    fin_cases q; fin_cases i <;> fin_cases j <;> decide" if d == 1 else
        "    fin_cases q <;> fin_cases i <;> fin_cases j <;> decide",
        f"  change program {ring} {x} k = eval {x} (B.repr A.det k)",
        "  rw [Matrix.det_fin_two]",
        "  simp only [map_sub, Finsupp.coe_sub, Pi.sub_apply, repr_mul_eq_structureTensor, hCoordinates, hTensor]",
        "  simp only [program]",
        "  fin_cases k",
        wrap_list("  all_goals simp +decide [", ["Fin.sum_univ_succ", "hIndex", *names], "]", 4),
        *closings,
    ]


def determinant_index_facts(d):
    lines, names = [], []
    for n in range(2, d + 1):
        for pivot in range(n):
            for column in range(n - 1):
                name = f"hAbove{n}_{pivot}_{column}"
                names.append(name)
                lines.append(f"  have {name} : ({pivot} : Fin {n}).succAbove ({column} : Fin {n - 1}) = "
                             f"{column + int(column >= pivot)} := by decide")
    return lines, names


def fomin_integer_tensor(inst):
    """Evaluate the deformation table at the recorded integer parameters."""
    key = inst.circuit.key
    a = inst.circuit.values.get("alpha1")
    b = inst.circuit.values.get("alpha2")
    if type(a) is not int or type(b) is not int:
        raise GeneratorError(f"{key}: the deformation table needs integer values for both parameters")
    namespace = "FominKirillovE3Deformations"
    source = inst.index.decls["Catalogue." + namespace + ".table"][1].split(":=", 1)[1]
    terms = ast.literal_eval(source.strip())
    if len(terms) != 12 or any(len(slab) != 12 for slab in terms):
        raise GeneratorError(f"{key}: the catalogue deformation table is not indexed by two Fin 12 coordinates")
    evaluated = []
    for slab in terms:
        rows = []
        for row in slab:
            if len(row) % 5:
                raise GeneratorError(f"{key}: deformation terms must contain five natural numbers")
            values = [0] * 12
            for start in range(0, len(row), 5):
                output, ea, eb, sign, weight = row[start:start + 5]
                values[output] += (-1) ** sign * weight * a ** ea * b ** eb
            rows.append(values)
        evaluated.append(rows)
    return evaluated


def fomin_coordinate_table(inst, ring, tensor=None):
    """Let Lean check the integer table and lift it to the stated ring."""
    namespace = "FominKirillovE3Deformations"
    a, b = inst.circuit.values["alpha1"], inst.circuit.values["alpha2"]
    tensor = tensor if tensor is not None else fomin_integer_tensor(inst)
    evaluated = ["![" + ", ".join("![" + ", ".join(map(str, row)) + "]" for row in slab) + "]"
                 for slab in tensor]
    return [
        "  let values : Fin 12 → Fin 12 → Fin 12 → ℤ :=",
        "    ![" + ",\n      ".join(evaluated) + "]",
        "  let I : Fin 12 → Fin 12 → Fin 12 → ℤ := fun i j k =>",
        f"    ((({namespace}.terms i j).filter fun t => t.head? = some (k : ℕ)).map fun t =>",
        f"      (-1 : ℤ) ^ t.getD 3 0 * (t.getD 4 0 : ℤ) * ({a} : ℤ) ^ t.getD 1 0 *",
        f"        ({b} : ℤ) ^ t.getD 2 0).sum",
        "  have hValue : ∀ i j k, I i j k = values i j k := by decide +kernel",
        f"  have hTable (i j k : Fin 12) : {namespace}.tensor {ring} {inst.values['α₁']} {inst.values['α₂']} i j k =",
        f"      (values i j k : {ring}) := by",
        "    rw [← hValue i j k]",
        f"    simp only [I, {namespace}.tensor, Int.cast_list_sum, List.map_map, Function.comp_def,",
        "      Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_neg, Int.cast_ofNat, Int.cast_one]",
    ]


def quotient_norm_proof(inst, ring, lemmas, closings):
    """Evaluate the entries of the multiplication matrix before expanding its determinant."""
    circuit = inst.circuit
    obj = circuit.objects[0]
    if obj is None:
        raise GeneratorError(f"{circuit.key}: the norm rule needs a quotient with its power basis")
    tower = obj["id"] in inst.tower_cache
    if tower:
        g = univariate(without_type_ascription(inst.values["f"]))
        space = circuit.space_types[0]
        basis_rewrites = []
    else:
        g, space, basis_decl = inst.quotient_polynomial(obj)
        basis_rewrites = [short(basis_decl["name"])]
    basis = inst.basis(obj, space)
    d = len(g) - 1
    x = circuit.args[0]
    powers = [remainder(i, g)[1] for i in range(2 * d - 1)]
    fixed = re.fullmatch(r"ZMod (\d+)", inst.ring_type)
    modulus = int(fixed[1]) if fixed else None
    residue_facts, residues = [], []
    if modulus and not tower:
        residue_facts, residues = quotient_residue_facts(g, range(2 * d - 1), modulus)
    coefficients = [[[powers[i + j][o] % modulus if modulus else powers[i + j][o]
                      for i in range(d)] for j in range(d)] for o in range(d)]

    def entry(o, j):
        terms = []
        for i, c in enumerate(coefficients[o][j]):
            if c:
                factor = str(abs(c)) + " * " if abs(c) > 1 else ""
                sign = (" - " if c < 0 else " + ") if terms else ("-" if c < 0 else "")
                terms.append(f"{sign}{factor}{x} {i}")
        return "".join(terms) or "0"

    rows = [", ".join(entry(i, j) for j in range(d)) for i in range(d)]
    indices, index_names = determinant_index_facts(d)
    if modulus and not circuit.primes and modulus ** d <= 256:
        # Once the determinant is expanded, each side is an expression in the finite coefficient ring.
        # Keep the universal decision below the limit for small concrete quotient bases.
        closings = ["  all_goals first | ring1 |", f"    (clear hM M; revert {x}; decide +kernel)"]
    return [
        *residue_facts,
        wrap(f"  let M : Matrix (Fin {d}) (Fin {d}) {ring} := !![" + "; ".join(rows) + "]", 6),
        wrap(f"  have hM : (mulMatrixPolynomial ({basis})).map (eval {x}) = M := by", 6),
        "    ext i j",
        "    fin_cases i <;> fin_cases j",
        wrap_list("    all_goals simp [", unique(["M", "mulMatrixPolynomial", "MvPolynomial.eval_C",
                  "MvPolynomial.eval_X", "Fin.sum_univ_succ", *basis_rewrites, *lemmas, *residues]), "]", 6),
        ("    all_goals first | ring1 | (reduce_mod_char; all_goals ring1)" if modulus else "    all_goals ring"),
        f"  rw [{inst.name}, normPolynomial, RingHom.map_det, RingHom.mapMatrix_apply, hM]",
        *indices,
        "  rw [Subsingleton.elim k 0]",
        "  simp only [program, Matrix.cons_val_zero]",
        wrap_list("  all_goals conv_rhs => simp (config := { maxSteps := 2000000 }) [",
                  ["M", "Matrix.det_succ_row_zero", "Matrix.det_fin_zero", "Matrix.submatrix_apply",
                   "Fin.sum_univ_succ", *index_names], "]", 4),
        *closings,
    ]


def linearized_evaluation_proof(inst, closings):
    """Evaluate Frobenius on basis elements before applying linearity to the inputs."""
    circuit = inst.circuit
    modulus = inst.values["g"]
    degree = int(inst.values["m"])
    if degree > 4 or circuit.sizes != [degree * degree, degree, degree]:
        raise GeneratorError(f"{circuit.key}: the linearized evaluation rule requires degree at most four")
    coefficients = univariate(without_type_ascription(modulus))
    if not coefficients or len(coefficients) != degree + 1 or coefficients[-1] != 1:
        raise GeneratorError(f"{circuit.key}: the Frobenius evaluation rule needs a monic power basis")
    a, x = circuit.args
    basis = inst.basis(circuit.objects[1], circuit.space_types[1])
    powers = sorted({i + j * 2 ** k for i in range(degree) for j in range(degree) for k in range(degree)})
    more = [n for n in powers if n >= 2 * degree - 1]
    lines, extra_names = quotient_power_facts(coefficients, basis, more)
    names = [f"hX{n}" for n in powers if n < 2 * degree - 1] + extra_names
    indices = "; ".join(", ".join(str(i * degree + j) for j in range(degree)) for i in range(degree))
    lines.append(f"  simp only [FiniteFieldExtensions.basis] at {' '.join(extra_names)}")
    lines += [
        f"  have hIndex (i j : Fin {degree}) : finProdFinEquiv (i, j) =",
        f"      (!![{indices}] : Matrix (Fin {degree}) (Fin {degree}) (Fin {degree**2})) i j := by",
        "    fin_cases i <;> fin_cases j <;> decide",
        wrap(f"  let b := {basis}", 6),
        wrap(f"  let L := {inst.application}", 6),
        wrap(f"  let root := AdjoinRoot.root {modulus}", 6),
        wrap(f"  let sigma := (FiniteField.frobeniusAlgHom (ZMod 2) (AdjoinRoot {modulus})).toLinearMap", 6),
        f"  have hTerm (i s j o : Fin {degree}) :",
        "      b.repr (root ^ (s : ℕ) * ((sigma ^ (i : ℕ)) (b j))) o =",
        "        basisPowCoord b ((s : ℕ) + (j : ℕ) * 2 ^ (i : ℕ)) o := by",
        "    simp only [sigma, frobenius_pow_apply, b, FiniteFieldExtensions.basis, monicQuotientBasis_apply,",
        "      root, ZMod.card, ← pow_mul, ← AdjoinRoot.mk_X, ← map_pow, ← map_mul, ← pow_add, basisPowCoord]",
        "  dsimp only [root, sigma] at hTerm",
        wrap(f"  have hEval (A : LinearizedPolynomialAlgebras {degree} (ZMod 2) {modulus}) "
             f"(j o : Fin {degree}) :", 6),
        "      b.repr (L A (b j)) o =",
        f"        ∑ i : Fin {degree}, ∑ s : Fin {degree}, A (finProdFinEquiv (i, s)) *",
        "          basisPowCoord b ((s : ℕ) + (j : ℕ) * 2 ^ (i : ℕ)) o := by",
        "    simp only [L, linearizedPolynomialEvaluation, LinearMap.sum_apply, LinearMap.compl₁₂_apply,",
        "      LinearMap.smul_apply, LinearMap.mul_apply', LinearizedPolynomialAlgebras.coeff,",
        "      LinearMap.coe_mk, AddHom.coe_mk,",
        "      Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,",
        "      Finsupp.smul_apply, smul_eq_mul, hTerm]",
        f"  change program (ZMod 2) {a} {x} k = b.repr",
        f"    (L (∑ i, {a} i • LinearizedPolynomialAlgebras.basis {degree} (ZMod 2) {modulus} i)",
        f"       (∑ i, {x} i • b i)) k",
        "  simp only [program, LinearizedPolynomialAlgebras.basis, structAlg_sum_smul_basis,",
        "    map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul, hEval]",
        "  fin_cases k",
        wrap_list("  all_goals simp [", ["b", "FiniteFieldExtensions.basis", "Fin.sum_univ_succ", "hIndex",
                  "Fin.val_natCast", *names], "]", 4),
        *closings,
    ]
    return lines


_LEAN_INDEX = []


def lean_index():
    """The index of the catalogue's Lean definitions, read once."""
    if not _LEAN_INDEX:
        _LEAN_INDEX.append(LeanIndex())
    return _LEAN_INDEX[0]


def check_dimensions(circuit, d, n):
    """The output and the variables of a map's Lean type have the program's numbers of coordinates."""
    if nat_value(d) != len(circuit.program.outputs):
        raise GeneratorError(f"{circuit.key}: the map's Lean type has {nat_value(d)} outputs, and the program has "
                             f"{len(circuit.program.outputs)}")
    if nat_value(n) != sum(circuit.sizes[:-1]):
        raise GeneratorError(f"{circuit.key}: the map's Lean type has {nat_value(n)} variables, and the program has "
                             f"{sum(circuit.sizes[:-1])} input coordinates")


def output_type(d, ring):
    return f"Fin {d} → {ring}"


def module_header(circuit, imports, description):
    out = [f"import {m}" for m in imports]
    out += ["", wrap_doc(description), "",
            wrap_doc(f"{SIGNATURE} from the circuit file: change the circuit file and rerun the script "
                     f"rather than editing this file. -/"), ""]
    return out


def map_helpers(circuit):
    """The declarations of the catalogue that the map's definition uses, directly or through one another, other than
    types."""
    formal = circuit.mapping["formalization"]
    decls = formal["declarations"]
    main = short(decls[0]["name"])
    return circuit.db.referenced([d["source"] for d in decls], {main}, circuit.db.imports(formal["module"]))


def polynomial_module(circuit, cls, d, n):
    """The module of a circuit for a polynomial map, `Fin d → MvPolynomial (Fin n) R`."""
    check_dimensions(circuit, d, n)
    key, mapping, ring, program = circuit.key, circuit.mapping, circuit.ring, circuit.program
    certificates = circuit.certificates()
    map_decl = short(declaration(mapping, "the statement")["name"])
    imports = sorted({mapping["formalization"]["module"]}) + support_imports(circuit)
    field = cls == "Field"
    scope = "field" if field else "commutative ring"
    domain = ""
    if circuit.equations:
        domain = (f", at the inputs that satisfy {listing(circuit.equations)}, the equation"
                  f"{'s' if len(circuit.equations) > 1 else ''} of its input domain")
    out = module_header(circuit, imports,
        f"/-! The circuit {key} ({circuit.record['name']}) computes the map {mapping['id']} ({mapping['name']}) "
        f"over every {scope}{primes_phrase(circuit.primes)}{domain}. The definition `program` transcribes the "
        f"circuit file `{circuit.file_path}` of the catalogue database line by line, and the theorem `correct` "
        f"compares its outputs with `{map_decl}`, the catalogue's Lean definition of the map, evaluated at the "
        f"input coordinates. The proof evaluates each coordinate of the map with `simp` and "
        f"{circuit.summary(certificates)}")
    out += [f"namespace Circuits.{key}", "", "open Catalogue MvPolynomial", ""]
    out += circuit.program_lines(False, output_type(d, ring))
    out.append("")
    args = circuit.args
    if len(args) == 1:
        point, at = args[0], f"`{args[0]}`"
    else:
        point = "![" + ", ".join(circuit.labels) + "]"
        at = "the coordinates of " + " followed by those of ".join(f"`{a}`" for a in args)
    lets_text = circuit.lets_text()
    out += circuit.options()
    out.append(wrap_doc(
        f"/-- Let `{ring}` be a {scope}{primes_phrase(circuit.primes)}, and let {lets_text}. Then output `k` of "
        f"`program {ring} {' '.join(args)}` is the polynomial `{map_decl} {ring} k` evaluated at {at}. -/"))
    binders = [*circuit.binders(cls), *circuit.input_binders(), *circuit.domain_binders(), f"(k : Fin {d})"]
    out.append(header("theorem correct", binders, ":"))
    out.append(wrap(f"    program {ring} {' '.join(args)} k = eval {point} ({map_decl} {ring} k) := by", 6))
    out += circuit.inverse_haves(certificates)
    out.append("  simp only [program]")
    out.append("  fin_cases k")
    out.append("  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]")
    unfold, evaluate = algebra_lemmas(circuit, optional=True)
    out.append(wrap_list("  all_goals conv_rhs => simp only [", [map_decl, *map_helpers(circuit), *UNFOLD, *unfold],
                         "]", 4))
    out.append(wrap_list("  all_goals conv_rhs => simp [", unique([*EVALUATE, *evaluate, *UNFOLD, *unfold]), "]", 4))
    out += circuit.closings(certificates)
    out += ["", f"end Circuits.{key}", ""]
    return "\n".join(out)


def unique(items):
    return list(dict.fromkeys(items))


def algebra_lemmas(circuit, optional=False):
    """The lemmas that write the elements of the map's objects in coordinates, for the first stage with `simp only`
    and for the evaluation with `simp`. Without optional, every object must have such lemmas."""
    unfold, evaluate = [], []
    for obj in circuit.objects:
        if obj is None:
            continue
        name = short(declaration(obj, "the statement")["name"])
        if name not in ALGEBRAS:
            if optional:
                continue
            raise GeneratorError(f"{circuit.key}: the generator has no coordinate lemmas for the elements of "
                                 f"{obj['id']}, whose Lean type is {name}")
        _, first, second = ALGEBRAS[name]
        unfold += [lemma for lemma in first if lemma not in unfold]
        evaluate += [lemma for lemma in second if lemma not in evaluate]
    return unfold, evaluate


def support_imports(circuit):
    """The support modules of the generated proofs, which hold the lemmas that read maps in coordinates."""
    return [SUPPORT]


def rational_matrix_coordinates(circuit, name, ring, variables):
    """Check the row-major index tables used by structured rational matrix maps."""
    order, columns = circuit.values.get("n"), circuit.values.get("p", 1)
    if type(order) is not int or not 1 <= order <= 4 or type(columns) is not int or columns < 1:
        raise GeneratorError(f"{circuit.key}: the rational matrix coordinate rule needs concrete small dimensions")
    width = order * (order + 1) // 2
    entry = f"RatFun {variables} {ring}"
    upper = [(i, j) for i in range(order) for j in range(i, order)]
    numbers = {position: k for k, position in enumerate(upper)}
    lines = []
    lemmas = ["Matrix.det_fin_zero", "Matrix.det_fin_one", "Matrix.det_fin_two", "Matrix.det_fin_three",
              "Matrix.of_apply", "Matrix.cons_val", "Fin.reduceFinMk", "div_eq_mul_inv"]
    if order == 4:
        facts, names = determinant_index_facts(order)
        lines += facts
        lemmas += [*NORM_LEMMAS[1], *names]
    if name in ("upperTriangularMatrixInverse", "triangularSolve", "ldlFactorization"):
        symmetric = name == "ldlFactorization"
        matrix_of = "symmetricOfCoords" if symmetric else "upperOfCoords"
        entries = "; ".join(", ".join(f"v {numbers[min(i,j), max(i,j)]}" if i <= j or symmetric else "0"
                                      for j in range(order)) for i in range(order))
        lines += [
            f"  have hUpper (v : Fin {width} → {entry}) : {matrix_of} {order} v =",
            wrap(f"      !![{entries}] := by", 8),
            "    ext i j",
            f"    fin_cases i <;> fin_cases j <;> simp [{matrix_of}] <;> congr 1",
        ]
        lemmas.append("hUpper")
    if name in ("upperTriangularMatrixInverse", "ldlFactorization"):
        shape = "upper" if name == "upperTriangularMatrixInverse" else "lower"
        positions = upper if shape == "upper" else [(i, j) for i in range(order) for j in range(i + 1)]
        for index, (i, j) in enumerate(positions):
            lines += [
                f"  have hOutput{index} (M : Matrix (Fin {order}) (Fin {order}) ({entry})) :",
                f"      {shape}Entries {order} M {index} = M {i} {j} := by",
                f"    have hc : {shape}Coord {order} {i} {j} (by decide) = {index} := by decide",
                f"    simpa only [hc] using {shape}Entries_{shape}Coord {order} M {i} {j} (by decide)",
            ]
            lemmas.append(f"hOutput{index}")
    if name in ("triangularSolve", "luFactorization"):
        columns = columns if name == "triangularSolve" else order
        dim = order * columns
        entries = "; ".join(", ".join(str(i * columns + j) for j in range(columns)) for i in range(order))
        positions = ", ".join(f"({i}, {j})" for i in range(order) for j in range(columns))
        lines += [
            f"  have hIndex (i : Fin {order}) (j : Fin {columns}) : finProdFinEquiv (i, j) =",
            wrap(f"      (!![{entries}] : Matrix (Fin {order}) (Fin {columns}) (Fin {dim})) i j := by", 8),
            "    fin_cases i <;> fin_cases j <;> decide",
            f"  have hParts (k : Fin {dim}) : (@finProdFinEquiv {order} {columns}).symm k =",
            wrap(f"      (![{positions}] : Fin {dim} → Fin {order} × Fin {columns}) k := by", 8),
            "    fin_cases k <;> decide",
        ]
        lemmas += ["vecOfMatrix", "hIndex", "hParts"]
    if name == "triangularSolve":
        for part, offsets, conversion in (("Left", range(width), f"Fin.castAdd {dim}"),
                                          ("Right", range(width, width + dim), f"Fin.natAdd {width}")):
            indices = ", ".join(map(str, offsets))
            lines += [
                f"  have h{part} (k : Fin {len(offsets)}) : {conversion} k =",
                f"      (![{indices}] : Fin {len(offsets)} → Fin {variables}) k := by",
                "    fin_cases k <;> decide",
            ]
        lemmas += ["denseOfCoords", "hLeft", "hRight", "Matrix.mul_apply", "Matrix.inv_def", "Ring.inverse_eq_inv",
                   "Matrix.vecHead", "Matrix.vecTail", "Fin.succ_zero_eq_one"]
    if name in ("upperTriangularMatrixInverse", "triangularSolve"):
        lemmas += ["Matrix.smul_apply", "smul_eq_mul", "Matrix.adjugate_fin_three",
                   "Matrix.adjugate_fin_two", "Matrix.adjugate_fin_one"]
    else:
        lemmas += ["leadingMinor", "borderedMinor", "Matrix.submatrix_apply", "Fin.castLE"]
    return lines, lemmas


def additional_units(assumed, map_units, required=()):
    """A unit already required by the map appears once in its theorem. Only a factor of a
    divisor needs it again in the separate theorem about the program's divisions."""
    return [p for p in assumed if p not in map_units or p in required]


def rational_module(circuit, d, n, application=None, imports_extra=(), inverse=None, ring_type=None,
                    hypotheses=(), map_units=()):
    """The module of a circuit for a rational map over a field, `Fin d → RatFun n F`, whose program divides. The
    general rule passes the application of the map at the circuit's parameter values."""
    tolerant = application is not None
    check_dimensions(circuit, d, n)
    key, mapping, ring, program = circuit.key, circuit.mapping, circuit.ring, circuit.program
    fixed = ring_type is not None and ring_type != ring
    target_ring = f"({ring_type})" if fixed else ring
    modulus = re.fullmatch(r"ZMod (\d+)", ring_type or "")
    characteristic = int(modulus[1]) if modulus else None
    units = additional_units(circuit.assumed, map_units)
    field_scope = f"over `{ring_type}`" if fixed else f"over every field{primes_phrase(units)}"
    if hypotheses:
        field_scope += f" with {listing(hypotheses)}"
    if circuit.primes:
        raise GeneratorError(f"{key}: the program divides and has a fractional coefficient, which the generator's "
                             f"rule for rational maps does not cover")
    if circuit.domain:
        raise GeneratorError(f"{key}: the program divides and has an input domain, which the generator's rule for "
                             f"rational maps does not cover")
    map_decl = short(declaration(mapping, "the statement")["name"])
    matrix_inverse_width = nat_value(d) if map_decl == "matrixInverse" else 0
    applied = application or f"{map_decl} {ring}"
    imports = sorted({mapping["formalization"]["module"]}) + (list(imports_extra) or ["Circuits.Support"])
    if fixed:
        imports.extend(["Mathlib.Algebra.Field.ZMod", "Mathlib.Tactic.ReduceModChar"])
    elif any(h.startswith("CharP ") for h in hypotheses):
        imports.append("Mathlib.Algebra.Field.ZMod")
    if application and ("quotient_side" in application or "isPrimitiveRoot_neg_one_two" in application) and \
            SUPPORT_EVALUATION not in imports:
        imports.append(SUPPORT_EVALUATION)
    size = nat_value(n)
    texts = circuit.record["nonvanishing"]["polynomials"]
    rows = None
    blocks = load_rule("circuit_block_inverse")
    block_lemmas = []
    common = load_rule("circuit_shared_inverse")
    certificate = common.cut(circuit, map_decl) if inverse is not None else None
    exterior = load_rule("circuit_exterior_inverse")
    triangular = inverse is not None and exterior.supported(circuit, map_decl)
    quaternion_group = (inverse is not None and map_decl == "groupAlgebraInverseForTheQuaternionGroup"
                        and size == 8 and len(texts) == 5 and
                        [line.name for line in program.lines if line.divides] == ["u", "v"])
    nichols = None
    if inverse is not None and inverse.get("nichols"):
        divisions = [line.args[-1] for line in program.lines if line.divides]
        if (texts != ["a0"] or divisions != ["a0"] * 72 or ring != "R" or
                len(program.inputs) != 1 or program.inputs[0][0] != "a0"):
            raise GeneratorError(f"{key}: expected scalar division at every homogeneous coordinate")
        nichols = load_rule("circuit_indexed_nichols")
        haves, closings = [], []
    elif certificate or triangular or quaternion_group:
        haves, closings = [], []
    elif inverse is not None and blocks.matches(circuit):
        block_lemmas, inverse["block_proof"] = blocks.block_certificate(circuit, inverse, line_text, wrap, ring)
        haves, closings = [], []
    elif inverse is not None:
        haves, closings = inverse_closings(circuit, n, target_ring, texts, inverse, characteristic)
        if map_decl == "binaryFieldInverse" and characteristic == 2:
            rows = load_rule("circuit_residue_coordinates").binary_inverse_rows(sys.modules[__name__], circuit, inverse)
            if rows is not None:
                _, haves, closings = rows
    elif map_decl == "polynomialInterpolation" and circuit.values.get("n") == 4:
        # Normalize each Lagrange summand separately, without clearing the global Vandermonde.
        haves, closings = [], []
    else:
        haves, closings = rational_closings(circuit, n, ring, texts)
    closing_phrase = ("closes each output with `ring`, or with `linear_combination` and a combination of the "
                      "relations `P * P⁻¹ = 1` for the divisors, the nonvanishing polynomials, and the denominators "
                      "that the script computes." if haves else "closes each output with `ring`.")
    if inverse is not None:
        closing_phrase = ("closes each coordinate with `linear_combination` and a combination of the relations "
                          "`P * P⁻¹ = 1` for the divisors that the script computes.")
    if block_lemmas:
        closing_phrase = ("checks the three stages of block substitution using the four residual coordinates "
                          "of each stage and the common nonzero denominator.")
    if rows:
        closing_phrase = ("clears the common divisor, checks each coordinate of the product over fields of "
                          "characteristic two, and applies the identities at the generic point.")
    cayley_inverse = (map_decl == "trigintaduonionInverse" and not haves and
                      load_rule("circuit_indexed_cayley").direct_norm(program, inverse=True))
    blade_inverse = load_rule("circuit_clifford_inverse").build(sys.modules[__name__], circuit,
                                                               map_decl, size, inverse, haves, closings)
    shared_blade = (blade_inverse is not None and
                    map_decl in ("diracAlgebraInverse", "projectiveGeometricAlgebraInverse") and
                    len({line.args[-1] for line in program.lines if line.divides}) == 1)
    if blade_inverse:
        closing_phrase = ("checks the signed product coordinates and the intermediate expressions "
                          "of the inverse formula over the coefficient field.")
        haves = []
    transcription = "transcribes"
    method = "line by line over a field"
    if quaternion_group:
        closing_phrase = ("checks the product in the Klein four quotient and the correction "
                          "in the remaining four coordinates.")
    if triangular:
        closing_phrase = ("uses the signed disjoint union of basis indices to check the triangular "
                          "equation for each output.")
    if certificate:
        closing_phrase = ("checks the product of the input with the numerator vector before "
                          "cancelling the common denominator.")
    if nichols:
        closing_phrase = ("uses the degree filtration to verify the triangular solve and then applies "
                          "the inverse of the generic multiplication matrix.")
        transcription = "indexes the gates of"
        method = "by degree and coordinate over a field"
    if cayley_inverse:
        closing_phrase = "identifies the common denominator with the sum of the coordinate squares."
        transcription = "indexes the gates of"
        method = "by coordinate over a field"
    generic = {name: f"x {j}" for j, name in enumerate(program.input_names())}
    plural = len(texts) > 1
    out = module_header(circuit, imports,
        f"/-! The circuit {key} ({circuit.record['name']}) computes the map {mapping['id']} ({mapping['name']}) "
        f"as rational functions {field_scope}, and it divides only by values "
        f"that are nonzero wherever the polynomial{'s' if plural else ''} of its nonvanishing hypothesis "
        f"{'are' if plural else 'is'} nonzero. The definition `program` {transcription} the circuit file "
        f"`{circuit.file_path}` of the "
        f"catalogue database {method}. The theorem `correct` compares the outputs at the generic "
        f"point, the variables `vars {n} {ring}` of the field `RatFun {n} {ring}` of rational functions, with "
        f"`{applied if application else map_decl}`, the catalogue's Lean definition of the map. The theorem "
        f"`nonvanishing` shows that the "
        f"polynomial{'s' if plural else ''} of the circuit's nonvanishing hypothesis "
        f"{'are' if plural else 'is'} nonzero at the generic point. The definition `divisors` repeats the lines of "
        f"`program` and lists the divisor of each of its divisions. The theorem `divisors_eq` writes each divisor "
        f"as a constant times a product of powers of the nonvanishing polynomial{'s' if plural else ''} at every "
        f"point of every field. Each constant is a product of primes that the records assume invertible, up to "
        f"sign, so that `divisors_ne_zero` shows that no divisor vanishes at a point where the "
        f"polynomial{'s' if plural else ''} {'do' if plural else 'does'} not. The proof of `correct` evaluates each "
        f"coordinate of the map with `simp` and {closing_phrase}")
    # The structured proofs also use the tensor and matrix operations from OpenTanuki.
    tensor_facts = inverse is not None and (inverse.get("facts") or "tensor_facts" in inverse or "structure" in inverse)
    matrix_coordinates = map_decl in ("upperTriangularMatrixInverse", "triangularSolve", "luFactorization",
                                      "ldlFactorization")
    structured = (certificate or triangular or nichols or cayley_inverse or blade_inverse or quaternion_group or
                  rows or block_lemmas or fixed or hypotheses or len(program.inputs) != 1 or tensor_facts or
                  matrix_coordinates or map_decl == "multicomplexInverse")
    divisions = "OpenTanuki.StraightLine.Division"
    namespaces = "open Catalogue " + ("OpenTanuki " if structured else "") + divisions
    out += [f"namespace Circuits.{key}", "", namespaces, ""]
    matrix_rules = load_rule("circuit_matrix_instances")
    jordan_entries = matrix_rules.coordinates(map_decl, circuit.values.get("n"))
    if jordan_entries:
        out += jordan_entries[2]
    if characteristic and circuit.db.checker._is_prime(characteristic):
        out.extend([f"local instance : Fact (Nat.Prime {characteristic}) := ⟨by decide⟩", ""])
    if map_decl == "greenAlgebraInverseForCyclicGroupsOfPrimeOrder" and circuit.values.get("p") == 5:
        out.extend(["local instance : Fact (Nat.Prime 5) := ⟨by decide⟩", ""])
    dihedral = certificate and map_decl == "groupAlgebraInverseForTheDihedralGroups"
    if dihedral:
        out += ["set_option maxRecDepth 32768", "set_option maxHeartbeats 8000000",
                "set_option Elab.async false", ""]
    elif shared_blade:
        out += ["set_option maxRecDepth 8192", "set_option maxHeartbeats 8000000", ""]
    elif cayley_inverse or structured and (len(program.lines) >= 512 or inverse is not None and size >= 5):
        out += ["set_option maxRecDepth 8192", f"set_option maxHeartbeats {HEARTBEATS}", ""]
    if rows:
        out += ["-- Check the large coordinate identities one at a time.", "set_option Elab.async false", ""]

    if nichols:
        out += nichols.inverse_lines(ROOT)
    elif cayley_inverse:
        out += load_rule("circuit_indexed_cayley").norm_program(inverse=True)
    else:
        out += circuit.program_lines(True, output_type(d, ring))
    out.append("")
    polys = [lean_polynomial(text, generic, [], ring) for text in texts]
    expanded_quartic = (shared_blade and map_decl == "projectiveGeometricAlgebraInverse" and
                        len(texts) == 1 and size == 16 and
                        evaluation_point(circuit.hypotheses[0], size) == [1] + [0]*15)
    if expanded_quartic:
        out += load_rule("circuit_clifford_inverse").polynomial_certificate(sys.modules[__name__], polys[0])
    out.append("-- one list of lemmas serves every polynomial, and not every polynomial needs all of them")
    out.append("set_option linter.unusedSimpArgs false in")
    out.append(wrap_doc(
        f"/-- Let `{ring}` be a field. At the generic point `x := vars {n} {ring}` of the field of rational functions, "
        f"the polynomial{'s' if plural else ''} {listing(polys)} of the circuit's nonvanishing hypothesis "
        f"{'are' if plural else 'is'} nonzero. -/"))
    out.append(f"theorem nonvanishing ({ring} : Type*) [Field {ring}] :")
    out.append(f"    let x := vars {n} {ring}")
    out.append(wrap("    " + " ∧ ".join(f"{p} ≠ 0" for p in polys) + " := by", 6))
    out.append("  intro x")
    if expanded_quartic:
        out.append("  exact genericQuartic R")
    else:
        generic_poly = {name: f"MvPolynomial.X {j}" for j, name in enumerate(program.input_names())}
        for j, (text, poly) in enumerate(zip(texts, circuit.hypotheses), 1):
            point = evaluation_point(poly, size)
            if point is None:
                raise GeneratorError(f"{key}: nonvanishing polynomial {j} takes neither 1 nor -1 at a point with "
                                     f"coordinates 0, 1, and -1")
            polynomial = lean_polynomial(text, generic_poly, [], ring)
            name = f"h{j}" if plural else "h"
            out.append(wrap(f"  have {name} : ({polynomial} : MvPolynomial (Fin {n}) {ring}) ≠ 0 := by", 6))
            out.append("    intro h0")
            out.append(f"    simpa using congrArg (MvPolynomial.eval ![{', '.join(map(str, point))}]) h0")
            out.append(f"  have {name}' := (IsFractionRing.injective (MvPolynomial (Fin {n}) {ring}) "
                       f"(RatFun {n} {ring})).ne {name}")
            out.append(f"  simp only [{', '.join(RING_HOM)}] at {name}'")
        facts = [f"h{j}'" for j in range(1, len(texts) + 1)] if plural else ["h'"]
        out.append(f"  exact {'⟨' + ', '.join(facts) + '⟩' if plural else facts[0]}")
    out.append("")
    doubled = certificate and map_decl == "elementaryAbelian2GroupAlgebraInverse"
    if dihedral:
        out += load_rule("circuit_dihedral_inverse").den_lemma(circuit)
    if doubled:
        out += load_rule("circuit_doubled_inverse").stages(program, line_text, wrap)
    out += nichols.divisors() if nichols else divisor_theorems(
        circuit, d, texts, tolerant, shared=bool(rows or certificate), factored=bool(certificate),
        shared_ring=shared_blade, expanded_quartic=expanded_quartic, map_units=map_units)
    if quaternion_group:
        out += load_rule("circuit_doubled_inverse").quaternion_lemmas()
    if triangular:
        out += exterior.lemmas(wrap)
    if dihedral:
        out += load_rule("circuit_dihedral_inverse").lemmas(circuit)
    elif doubled:
        out += load_rule("circuit_doubled_inverse").product()
    elif certificate:
        out += common.lemmas(certificate, circuit, line_text, wrap, lean_name)
    if rows:
        out += rows[0]
    if blade_inverse:
        out += blade_inverse[0]
    out += block_lemmas
    out += circuit.options()
    if block_lemmas:
        out.append(f"set_option maxHeartbeats {8 * HEARTBEATS} in")
    if map_decl == "polynomialInterpolation" and circuit.values.get("n") == 4:
        out.append(f"set_option maxHeartbeats {2 * HEARTBEATS} in")
    if jordan_entries or matrix_inverse_width >= 9 or map_decl == "luFactorization" and size == 16:
        out.append(f"set_option maxHeartbeats {4 * HEARTBEATS} in")
    if matrix_inverse_width == 16 or map_decl == "luFactorization" and size == 16:
        out.append("set_option maxRecDepth 4096 in")
    introduction = (f"Output `k` of `program` {field_scope}" if structured else
                    f"Let `{ring}` be a field{primes_phrase(circuit.assumed)}. Then output `k` of `program`")
    out.append(wrap_doc(
        f"/-- {introduction} at the generic point `vars {n} {target_ring}` "
        f"of the field `RatFun {n} {target_ring}` of rational functions is the rational function "
        f"`{applied} k`. -/"))
    if certificate:
        out.insert(len(out) - 3, f"set_option maxHeartbeats {4 * HEARTBEATS} in")
    if haves:
        out.insert(len(out) - 3, "-- each output uses the inverse relations of its own certificate")
        out.insert(len(out) - 3, "set_option linter.unusedVariables false in")
        out.insert(len(out) - 3, "-- the certificates are long polynomials in the coordinates and the inverses")
        out.insert(len(out) - 3, f"set_option maxHeartbeats {HEARTBEATS} in")
    fields = [f"[Invertible ({p} : {target_ring})]" for p in units]
    fields += [f"[{h}]" for h in hypotheses]
    binders = [*([] if fixed else [f"({ring} : Type*)", f"[Field {ring}]"]), *unique(fields), f"(k : Fin {d})"]
    out.append(header("theorem correct", binders, ":"))
    generic_inputs = []
    next_coordinate = 0
    for group in program.inputs:
        if len(program.inputs) == 1:
            generic_inputs.append(f"(vars {n} {target_ring})")
        else:
            entries = ", ".join(f"vars {n} {target_ring} {j}"
                                for j in range(next_coordinate, next_coordinate + len(group)))
            generic_inputs.append(f"(![{entries}])")
        next_coordinate += len(group)
    evaluated = f"program (RatFun {n} {target_ring}) {' '.join(generic_inputs)}"
    out.append(wrap(f"    {evaluated} k = {applied} k := by", 6))
    if blade_inverse:
        out += blade_inverse[1]
        return "\n".join([*out, "", f"end Circuits.{key}", ""])
    if nichols:
        out += nichols.inverse_proof()
        return "\n".join([*out, "", f"end Circuits.{key}", ""])
    if cayley_inverse:
        out += load_rule("circuit_indexed_cayley").inverse_proof()
        return "\n".join([*out, "", f"end Circuits.{key}", ""])
    if characteristic and inverse is not None:
        out.append(wrap(f"  have : CharP (RatFun {n} {target_ring}) {characteristic} :="
                        f" charP_of_injective_algebraMap (algebraMap {target_ring}"
                        f" (RatFun {n} {target_ring})).injective {characteristic}", 6))
    out += haves
    special_inverse = load_rule("circuit_special_inverses").proof(circuit, map_decl, target_ring)
    if quaternion_group:
        special_inverse = load_rule("circuit_doubled_inverse").quaternion_proof(target_ring)
    if triangular:
        special_inverse = exterior.proof(target_ring)
    if certificate:
        special_inverse = common.proof(certificate, len(texts), target_ring)
    if map_decl == "multicomplexInverse" and circuit.values.get("n") == 2:
        special_inverse = load_rule("circuit_small_tensor_inverses").multicomplex(target_ring)
    if special_inverse:
        return "\n".join([*out, *special_inverse, "", f"end Circuits.{key}", ""])
    if jordan_entries:
        out += matrix_rules.inverse(map_decl, circuit.values["n"], *jordan_entries[:2], ring)
        return "\n".join([*out, "", f"end Circuits.{key}", ""])
    if inverse is not None:
        if "unit_tensor" in inverse:
            out += unit_tensor_proof(inverse, str(d), target_ring, applied, map_decl, closings)
            return "\n".join([*out, "", f"end Circuits.{key}", ""])
        out += inverse.get("facts", [])
        vector = "![" + ", ".join(str(int(c)) for c in inverse["identity"]) + "]"
        basis = "_"
        if "taft_tensor" in inverse:
            tensor = inverse["taft_tensor"]
            out += [
                wrap(f"  let b := {inverse['basis']}", 6),
                wrap(f"  have hStructure : structureTensor b = {tensor} := by", 6),
                wrap(f"    exact StructAlg.structureTensor_basis (R := {target_ring}) (T := {tensor})", 8),
                f"  have he (o : Fin {d}) : b.repr 1 o = {vector} o := by",
                f"    change TaftAlgebras.one 2 {target_ring} o = {vector} o",
                "    fin_cases o",
                "    all_goals simp [TaftAlgebras.one, hPos]",
            ]
            basis = "b"
        else:
            if "structure" in inverse:
                basis = "b"
                out.extend([
                    wrap(f"  let b := {inverse['basis']}", 6),
                    wrap(f"  have hStructure : structureTensor b = {inverse['structure']} := by", 6),
                    wrap(f"    exact StructAlg.structureTensor_basis (R := {target_ring}) (T := {inverse['structure']})", 8),
                ])
            basis_repr = "b" if "structure" in inverse else f"({inverse['basis']})"
            out.append(wrap(f"  have he : ∀ o, {basis_repr}.repr 1 o = {vector} o := repr_one_eq _ _ (by", 6))
            out.append("    intro j o")
            if "structure" in inverse:
                out.append("    simp only [hStructure]")
            out.append("    fin_cases j <;> fin_cases o")
            out.append(wrap_list("    all_goals simp +decide [", ["Fin.sum_univ_succ", *inverse["evaluate"]], "])", 6))
        out.append(f"  have key : {applied} = {evaluated} := by")
        out.append(wrap_list("    simp only [", [map_decl, *inverse["unfold"]], "]", 6))
        out.append(f"    refine inverseRational_eq_of_mul {basis} _ fun o => ?_")
        out.append("    simp only [he]" if rows else "    simp only [program, he" + (", hStructure" if basis == "b" else "") + "]")
        out.append("    fin_cases o")
        out.append("    all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]")
        out.append(wrap_list("    all_goals simp +decide [", ["Fin.sum_univ_succ", *inverse["evaluate"]], "]", 6))
        out += ["  " + re.sub(r"^  case «", "  try case «", line) for line in closings]
        out.append("  exact (congrFun key k).symm")
        out += ["", f"end Circuits.{key}", ""]
        return "\n".join(out)
    helpers = map_helpers(circuit)
    rational_group = load_rule("circuit_group_instances").rational(circuit, map_decl, target_ring, n)
    if rational_group:
        out += rational_group[0]
        helpers = rational_group[1]
    if matrix_coordinates:
        facts, matrix_lemmas = rational_matrix_coordinates(circuit, map_decl, target_ring, n)
        out += facts
        helpers = matrix_lemmas
    if matrix_inverse_width in (4, 9, 16):
        rows = math.isqrt(matrix_inverse_width)
        indices = "; ".join(", ".join(str(i * rows + j) for j in range(rows)) for i in range(rows))
        positions = ", ".join(f"({i}, {j})" for i, j in itertools.product(range(rows), repeat=2))
        out += [
            f"  have hIndex (i j : Fin {rows}) : finProdFinEquiv (i, j) =",
            wrap(f"      (!![{indices}] : Matrix (Fin {rows}) (Fin {rows}) (Fin {matrix_inverse_width})) i j := by", 8),
            "    fin_cases i <;> fin_cases j <;> decide",
            f"  have hParts (i : Fin {matrix_inverse_width}) : (@finProdFinEquiv {rows} {rows}).symm i =",
            wrap(f"      (![{positions}] : Fin {matrix_inverse_width} → Fin {rows} × Fin {rows}) i := by", 8),
            "    fin_cases i <;> decide",
        ]
        helpers = [*helpers, "OpenTanuki.vecOfMatrix", "hIndex", "hParts", "Matrix.of_apply",
                   "Matrix.smul_apply", "smul_eq_mul", "div_eq_mul_inv"]
        if matrix_inverse_width == 16:
            facts, names = determinant_index_facts(4)
            out += facts
            helpers += ["Matrix.adjugate_fin_succ_eq_det_submatrix", *NORM_LEMMAS[1], *SIGN_LEMMAS, *names]
        else:
            size = "two" if matrix_inverse_width == 4 else "three"
            helpers += [f"Matrix.det_fin_{size}", f"Matrix.adjugate_fin_{size}"]
    out.append("  simp only [program]")
    out.append("  all_goals try fin_cases k" if tolerant else "  fin_cases k")
    out.append("  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]")
    coordinate_matrix = bool(rational_group) or map_decl in ("upperTriangularMatrixInverse", "triangularSolve", "luFactorization", "ldlFactorization")
    out.append(wrap_list(f"  all_goals conv_rhs => simp{' +decide' if coordinate_matrix else ''} [",
                         [map_decl, *helpers, "Fin.sum_univ_succ"], "]", 4))
    if map_decl == "triangularSolve" and haves:
        out += ["  all_goals field_simp <;> ring"]
    else:
        out += [re.sub(r"^  case «", "  try case «", c) for c in closings] if tolerant else closings
    out += ["", f"end Circuits.{key}", ""]
    return "\n".join(out)


def rational_closings(circuit, n, ring, texts):
    """The hypotheses and the tactics that close the outputs of a program with divisions at the generic point.

    The program is evaluated with an atom for the inverse of each divisor, and the map's coordinate is written in
    two ways: as the numerator of the output times the inverse of its denominator, and as the numerator times the
    inverses of the nonvanishing polynomials whose powers make up that denominator. For each way, the difference of
    the two sides is a combination of the relations `P * P⁻¹ = 1` for the atoms, whose coefficients the script
    computes. The Lean definition of the map takes one of these forms after `simp`, and each output tries `ring` and
    then the combinations in turn."""
    key, program, checker = circuit.key, circuit.program, circuit.db.checker
    wires = checker.rational_values(program)
    hyps = [integral(h, key, f"nonvanishing polynomial {i + 1}") for i, h in enumerate(circuit.hypotheses)]
    pairs = [reduced(wires[name], circuit.hypotheses, checker, key, name) for name in program.outputs]
    # one atom for each distinct polynomial, with room for every divisor, nonvanishing polynomial, and denominator
    width = sum(line.divides for line in program.lines) + len(hyps) + len(pairs)
    slots = []

    def slot(poly):
        if poly not in slots:
            slots.append(poly)
        return slots.index(poly)

    zero = (0,) * width
    values = {}
    for index, name in enumerate(program.input_names()):
        values[name] = {((index,), zero): 1}
    for name, c in program.constants.items():
        values[name] = {((), zero): int(c)}
    for line in program.lines:
        if line.is_product:
            left, right = (values[a] for a in line.factors)
            values[line.name] = poly_add((int(line.coefficient), poly_mul(left, right)))
        elif line.is_fma:
            x, y, w = (values[a] for a in line.args)
            values[line.name] = poly_add((1, poly_mul(x, y)), (1, w))
        elif line.divides:
            divisor = values[line.args[-1]]
            if any(any(e) for _, e in divisor):
                raise GeneratorError(f"{key}: line {line.number} divides by a value that depends on an earlier "
                                     f"inverse")
            j = slot({m: c for (m, _), c in divisor.items()})
            atom = {((), tuple(int(i == j) for i in range(width))): 1}
            values[line.name] = poly_mul(values[line.args[0]], atom) if line.is_quotient else atom
        else:
            values[line.name] = poly_add(*((int(c), values[a]) for c, a in line.terms))
    hyp_slot = [slot(h) for h in hyps]
    targets = []
    for num, den in pairs:
        numerator = {(m, zero): c for m, c in num.items()}
        candidates = [numerator if den == {(): 1} else
                      poly_mul(numerator, {((), tuple(int(i == slot(den)) for i in range(width))): 1})]
        found = factor_by(den, hyps, checker)
        if found is not None:
            exponents, sign = found
            powers = [0] * width
            for i, e in zip(hyp_slot, exponents):
                powers[i] += e
            candidates.append(poly_add((sign, poly_mul(numerator, {((), tuple(powers)): 1}))))
        targets.append(candidates)
    slots += [{(): 1}] * (width - len(slots))
    labels = [f"vars {n} {ring} {j}" for j in range(len(program.input_names()))]
    atom_texts = [f"({poly_text({(m, ()): c for m, c in poly.items()}, labels, [], ring)})⁻¹" for poly in slots]
    used, closings = set(), []
    for k, (name, candidates) in enumerate(zip(program.outputs, targets)):
        tactics = []
        for target in candidates:
            difference = poly_add((1, values[name]), (-1, target))
            parts = atom_certificate(difference, slots)
            if parts is None:
                continue
            check_atom_certificate(difference, parts, slots)
            terms, prefix = [], []
            for j, (g, top) in enumerate(parts):
                if g:
                    used.add(j)
                    factor = atom_poly_text(g, labels, atom_texts)
                    scale = " * ".join(prefix)
                    terms.append(f"({scale} * ({factor})) * hd{j}" if scale else f"({factor}) * hd{j}")
                if top:
                    prefix.append(atom_texts[j] + (f" ^ {top}" if top > 1 else ""))
            tactic = "linear_combination " + " + ".join(terms) if terms else "ring"
            if tactic not in tactics:
                tactics.append(tactic)
        if not tactics:
            raise GeneratorError(f"{key}: the output {name} has no certificate in the atoms of the divisions")
        if "ring" in tactics:
            tactics.remove("ring")
        tactics.insert(0, "ring")
        if len(tactics) == 1:
            closings.append(f"  case «{k}» => ring")
        else:
            # ring1 fails when it cannot close the goal, where ring would leave it normalized and open
            closings.append(wrap(f"  case «{k}» => first | " + " | ".join(
                f"({'ring1' if t == 'ring' else t})" for t in tactics), 6))
    haves, needed, constants = [], set(), set()
    for j in sorted(used):
        found = factor_by(slots[j], hyps, checker, circuit.assumed)
        if found is None:
            raise GeneratorError(f"{key}: an atom of the certificate is not a product of the nonvanishing polynomials "
                                 f"and of primes that the records assume invertible, up to sign")
        exponents, c = found
        needed |= {i for i, e in enumerate(exponents) if e}
        poly = atom_texts[j].removesuffix("⁻¹")
        constants |= {p for p in circuit.assumed if abs(c) % p == 0}
        product, proof = nonzero_product(c, exponents, circuit.assumed,
                                         [lean_polynomial(t, dict(zip(program.input_names(), labels)), [], ring)
                                          for t in texts], "hp", "hn")
        haves.append(wrap(f"  have hd{j} : {poly} * {atom_texts[j]} = 1 := by", 6))
        haves.append("    refine mul_inv_cancel₀ ?_")
        haves.append(wrap(f"    rw [show {poly} = {product} by ring]", 8))
        haves.append(f"    exact {proof}")
    generic = dict(zip(program.input_names(), labels))
    hn = []
    for i in sorted(needed):
        projection = "" if len(texts) == 1 else (".2" * i + (".1" if i < len(texts) - 1 else ""))
        statement = lean_polynomial(texts[i], generic, [], ring)
        hn.append(wrap(f"  have hn{i + 1} : {statement} ≠ 0 := (nonvanishing {ring}){projection}", 6))
    hp = [f"  have hp{p} : ({p} : RatFun {n} {ring}) ≠ 0 := by\n"
          f"    have h := (map_ne_zero (algebraMap {ring} (RatFun {n} {ring}))).mpr "
          f"(Invertible.ne_zero ({p} : {ring}))\n"
          f"    rwa [map_ofNat] at h"
          for p in sorted(constants)]
    return hn + hp + haves, closings


def nonzero_product(c, exponents, assumed, polys, prime_fact, poly_fact):
    """The product c * P_1^e_1 * ... of a constant c, a product of assumed primes up to sign, and powers of the
    polynomials P_i, as Lean text, with a proof that it is nonzero from the facts `<prime_fact>p` that each prime p is
    nonzero and `<poly_fact>i` that P_i is nonzero."""
    pieces = [(f"{p}", f"{prime_fact}{p}", prime_exponents(abs(c), [p])[0]) for p in assumed if abs(c) % p == 0]
    pieces += [(f"({poly})", f"{poly_fact}{i + 1}", e) for i, (poly, e) in enumerate(zip(polys, exponents)) if e]
    if not pieces:
        raise GeneratorError("a divisor is a constant")
    product = " * ".join(base + (f" ^ {e}" if e > 1 else "") for base, _, e in pieces)
    proof = None
    for _, fact, e in pieces:
        term = fact if e == 1 else f"pow_ne_zero {e} {fact}"
        proof = term if proof is None else f"mul_ne_zero ({proof}) ({term})"
    if c < 0:
        product, proof = f"-({product})", f"neg_ne_zero.mpr ({proof})"
    return product, proof


def divisor_theorems(circuit, d, texts, tolerant=False, shared=False, factored=False,
                     shared_ring=False, expanded_quartic=False, map_units=()):
    """The definition `divisors`, which repeats the lines of `program` up to its last division and lists the divisor
    of each division, and the theorems that each divisor is an invertible constant times a product of powers of the
    nonvanishing polynomials at every point of every field, and so nonzero wherever they are."""
    key, program, ring, checker = circuit.key, circuit.program, circuit.ring, circuit.db.checker
    wires = checker.rational_values(program)
    hyps = [integral(h, key, f"nonvanishing polynomial {i + 1}") for i, h in enumerate(circuit.hypotheses)]
    divisions = [line for line in program.lines if line.divides]
    last = max(program.lines.index(line) for line in divisions)
    polys = [lean_polynomial(t, circuit.label_of, [], ring) for t in texts]
    entries, proofs, constants = [], [], set()
    for line in divisions:
        num, den = wires[line.args[-1]]
        if den != {(): 1}:
            raise GeneratorError(f"{key}: line {line.number} divides by a value that is not a polynomial")
        found = factor_by(integral(num, key, f"the divisor of line {line.number}"), hyps, checker, circuit.assumed)
        if found is None:
            raise GeneratorError(f"{key}: the divisor of line {line.number} is not a product of the nonvanishing "
                                 f"polynomials and of primes that the records assume invertible, up to sign")
        exponents, c = found
        constants.update(p for p in circuit.assumed if c % p == 0)
        entries.append(nonzero_product(c, exponents, circuit.assumed, polys, "hp", "h")[0])
        proofs.append(nonzero_product(c, exponents, circuit.assumed, polys, "hp", "h")[1])
    m = len(divisions)
    plural = len(texts) > 1
    out = []
    kept = program.lines[:last + 1]
    used = {name for line in kept for name in line.operands()} | {line.args[-1] for line in divisions}
    names = set(program.input_names()) | set(program.constants) | {line.name for line in kept}
    if names - used:
        out.append("-- the divisors need only some of the lines before the last division")
        out.append("set_option linter.unusedVariables false in")
    out.append(wrap_doc(
        f"/-- The divisors of the program over the field `{ring}`: the lines of `program` up to its last division, "
        f"followed by the list of the divisor of each division in the order of the lines. -/"))
    binders = [f"({ring} : Type*)", f"[Field {ring}]", *circuit.input_binders()]
    out.append(header("def divisors", binders, f": Fin {m} → {ring} :="))
    for g, group in enumerate(program.inputs):
        for j, name in enumerate(group):
            out.append(f"  let {lean_name(name)} := {circuit.args[g]} {j}")
    for name, c in program.constants.items():
        out.append(f"  let {lean_name(name)} : {ring} := {coefficient_text(c, circuit.primes, ring) or '1'}")
    for line in kept:
        out.append(wrap(f"  let {lean_name(line.name)} := {line_text(line, circuit.primes, ring)}", 6))
    out.append(wrap("  ![" + ", ".join(lean_name(line.args[-1]) for line in divisions) + "]", 4))
    out.append("")
    if expanded_quartic:
        out += load_rule("circuit_clifford_inverse").common_quartic()
    args = " ".join(circuit.args)
    points = f"{listing(circuit.args)} be {'a point' if len(circuit.args) == 1 else 'points'} of " \
             f"`Fin {circuit.sizes[0]} → {ring}`"
    out.append("-- one list of simp arguments serves every divisor, and not every divisor needs all of them")
    out.append("set_option linter.unusedSimpArgs false in")
    out.append(wrap_doc(
        f"/-- Let `{ring}` be a field, and let {points}. Then each divisor of the "
        f"program at {'this point' if len(circuit.args) == 1 else 'these points'} is a constant times a product of "
        f"powers of the polynomial{'s' if plural else ''} {listing(polys)} of the circuit's nonvanishing "
        f"hypothesis. -/"))
    out.append(header("theorem divisors_eq", binders, ":"))
    if expanded_quartic:
        # Elaborate the quartic once. The +zeta option immediately substitutes
        # that value at each entry, preserving the expanded theorem type.
        if len(set(entries)) != 1:
            raise GeneratorError(f"{key}: expected equal entries for one common divisor")
        out.append(wrap(f"    let +zeta common : {ring} := {entries[0]}", 6))
        out.append(wrap(f"    divisors {ring} {args} = ![" + ", ".join(["common"] * m) + "] := by", 6))
    else:
        out.append(wrap(f"    divisors {ring} {args} = ![" + ", ".join(entries) + "] := by", 6))
    if not shared and not shared_ring:
        out += ["  funext j", "  simp only [divisors]"]
    if expanded_quartic:
        out.append(wrap(f"  exact congrArg (fun a : {ring} => ![" + ", ".join(["a"] * m) +
                        f"]) (firstDivisor {ring} {args})", 6))
    elif shared_ring:
        out.append(wrap(f"  have h : divisors {ring} {args} 0 = {entries[0]} := by", 6))
        out += ["    simp only [divisors, Matrix.cons_val]", "    ring"]
        out.append(wrap(f"  exact congrArg (fun a : {ring} => ![" + ", ".join(["a"] * m) + "]) h", 6))
    elif shared:
        # Use the common denominator once, before splitting on the output coordinate.
        out.append(wrap(f"  have h : divisors {ring} {args} 0 = {entries[0]} := by", 6))
        if factored and circuit.mapping["id"] == "M003638":
            out += load_rule("circuit_dihedral_inverse").factor(ring, args, polys, wrap)
        elif factored and circuit.mapping["id"] == "M003610":
            out += load_rule("circuit_doubled_inverse").factor(ring, args, polys, wrap)
        elif factored:
            out += ["    simp only [divisors, Matrix.cons_val_zero]", "    grind only"]
        else:
            out += ["    simp only [divisors, Matrix.cons_val, pow_succ, pow_zero, mul_one, one_mul, mul_assoc]"]
        out += ["  funext j", *(["  fin_cases j", "  exact h"] if m == 1 else ["  fin_cases j <;> exact h"])]
    elif tolerant:
        # simp may close every case at once when a divisor is one of the polynomials itself
        at = len(out) - out[::-1].index("set_option linter.unusedSimpArgs false in")
        out[at:at] = ["set_option linter.unusedTactic false in", "set_option linter.unreachableTactic false in"]
        out.append("  all_goals try fin_cases j")
        out.append("  all_goals try simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]")
        out.append("  all_goals try ring")
    else:
        out.append("  fin_cases j")
        out.append("  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]")
        out.append("  all_goals ring")
    out.append("")
    facts = [f"(h{i + 1} : {p} ≠ 0)" for i, p in enumerate(polys)]
    divisor_units = additional_units(circuit.assumed, map_units, constants)
    out.append("-- one list of simp arguments serves every divisor, and not every divisor needs all of them")
    out.append("set_option linter.unusedSimpArgs false in")
    out.append(wrap_doc(
        f"/-- Let `{ring}` be a field{primes_phrase(divisor_units)}, and let {points} at which the "
        f"polynomial{'s' if plural else ''} of the circuit's nonvanishing hypothesis "
        f"{'are' if plural else 'is'} nonzero. Then no divisor of the program vanishes there. -/"))
    binders_ne = [f"({ring} : Type*)", f"[Field {ring}]", *(f"[Invertible ({p} : {ring})]" for p in divisor_units),
                  *circuit.input_binders(), *facts, f"(j : Fin {m})"]
    out.append(header("theorem divisors_ne_zero", binders_ne, ":"))
    out.append(f"    divisors {ring} {args} j ≠ 0 := by")
    for p in sorted(constants):
        out.append(f"  have hp{p} : ({p} : {ring}) ≠ 0 := Invertible.ne_zero ({p} : {ring})")
    if expanded_quartic:
        out += [f"  have h : divisors {ring} {args} 0 ≠ 0 := by",
                "    rw [firstDivisor]", f"    exact {proofs[0]}",
                "  fin_cases j <;> exact h", ""]
        return out
    out.append(f"  rw [divisors_eq]")
    if shared_ring:
        out += [wrap(f"  fin_cases j <;> exact {proofs[0]}", 6), ""]
        return out
    out.append("  fin_cases j")
    out.append("  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]")
    for proof in proofs:
        out.append(wrap(f"  · exact {proof}", 6))
    out.append("")
    return out


def inverse_closings(circuit, n, ring, texts, inverse, characteristic=None):
    """The hypotheses and the tactics that show, for each coordinate o, that the generic element times the
    program's outputs at the generic point has the coordinate e_o of the identity: `∑ i j, c_ijo x_i y_j = e_o`.
    The program is evaluated with an atom for the inverse of each divisor, as for the rational rule, and the
    difference of the two sides is a combination of the relations `P * P⁻¹ = 1` of the atoms."""
    key, program, checker = circuit.key, circuit.program, circuit.db.checker
    tensor, identity = inverse["tensor"], inverse["identity"]
    hyps = [integral(h, key, f"nonvanishing polynomial {i + 1}") for i, h in enumerate(circuit.hypotheses)]
    width = sum(line.divides for line in program.lines)
    slots, values = [], {}

    def slot(poly):
        if poly not in slots:
            slots.append(poly)
        return slots.index(poly)

    zero = (0,) * width
    for index, name in enumerate(program.input_names()):
        values[name] = {((index,), zero): 1}
    for name, c in program.constants.items():
        values[name] = {((), zero): int(c)}
    for line in program.lines:
        if line.is_product:
            left, right = (values[a] for a in line.factors)
            values[line.name] = poly_add((int(line.coefficient), poly_mul(left, right)))
        elif line.is_fma:
            x, y, w = (values[a] for a in line.args)
            values[line.name] = poly_add((1, poly_mul(x, y)), (1, w))
        elif line.divides:
            divisor = values[line.args[-1]]
            if any(any(e) for _, e in divisor):
                raise GeneratorError(f"{key}: line {line.number} divides by a value that depends on an earlier "
                                     f"inverse")
            j = slot({m: c for (m, _), c in divisor.items()})
            atom = {((), tuple(int(i == j) for i in range(width))): 1}
            values[line.name] = poly_mul(values[line.args[0]], atom) if line.is_quotient else atom
        else:
            values[line.name] = poly_add(*((int(c), values[a]) for c, a in line.terms))
    slots += [{(): 1}] * (width - len(slots))
    d = len(program.outputs)
    labels = [f"vars {n} {ring} {j}" for j in range(len(program.input_names()))]
    atom_texts = [f"({poly_text({(m, ()): c for m, c in poly.items()}, labels, [], ring)})⁻¹" for poly in slots]
    used, closings = set(), []
    for o in range(d):
        total = {}
        for i in range(d):
            for j in range(d):
                c = tensor[i][j][o]
                if c:
                    if Fraction(c).denominator != 1:
                        raise GeneratorError(f"{key}: a structure constant is not an integer")
                    term = poly_mul({((i,), zero): int(c)}, values[program.outputs[j]])
                    total = poly_add((1, total), (1, term))
        if Fraction(identity[o]).denominator != 1:
            raise GeneratorError(f"{key}: a coordinate of the identity is not an integer")
        total = poly_add((1, total), (-int(identity[o]), {((), zero): 1}))
        parts = atom_certificate(total, slots, characteristic)
        if parts is None:
            raise GeneratorError(f"{key}: the generic element times the program's outputs is not the identity in "
                                 f"coordinate {o}")
        check_atom_certificate(total, parts, slots, characteristic)
        terms, prefix = [], []
        for j, (g, top) in enumerate(parts):
            if g:
                used.add(j)
                factor = atom_poly_text(g, labels, atom_texts)
                scale = " * ".join(prefix)
                terms.append(f"({scale} * ({factor})) * hd{j}" if scale else f"({factor}) * hd{j}")
            if top:
                prefix.append(atom_texts[j] + (f" ^ {top}" if top > 1 else ""))
        combination = " + ".join(terms)
        if characteristic and terms:
            tactic = (f"first | linear_combination {combination} | "
                      f"linear_combination (norm := (ring_nf; all_goals reduce_mod_char!; all_goals ring)) {combination}")
        elif terms:
            tactic = f"linear_combination {combination}"
        else:
            tactic = "first | ring1 | (ring_nf; all_goals reduce_mod_char!; all_goals ring)" if characteristic else "ring"
        closings.append(wrap(f"  case «{o}» => {tactic}", 8))
    haves, needed, constants = [], set(), set()
    generic = dict(zip(program.input_names(), labels))
    for j in sorted(used):
        found = factor_by(slots[j], hyps, checker, circuit.assumed)
        if found is None:
            raise GeneratorError(f"{key}: a divisor is not a product of the nonvanishing polynomials and of primes "
                                 f"that the records assume invertible, up to sign")
        exponents, c = found
        needed |= {i for i, e in enumerate(exponents) if e}
        poly = atom_texts[j].removesuffix("⁻¹")
        constants |= {p for p in circuit.assumed if abs(c) % p == 0}
        product, proof = nonzero_product(c, exponents, circuit.assumed,
                                         [lean_polynomial(t, generic, [], ring) for t in texts], "hp", "hn")
        haves.append(wrap(f"  have hd{j} : {poly} * {atom_texts[j]} = 1 := by", 6))
        haves.append("    refine mul_inv_cancel₀ ?_")
        haves.append(wrap(f"    rw [show {poly} = {product} by ring]", 8))
        haves.append(f"    exact {proof}")
    hn = []
    for i in sorted(needed):
        projection = "" if len(texts) == 1 else (".2" * i + (".1" if i < len(texts) - 1 else ""))
        statement = lean_polynomial(texts[i], generic, [], ring)
        hn.append(wrap(f"  have hn{i + 1} : {statement} ≠ 0 := (nonvanishing {ring}){projection}", 6))
    hp = [f"  have hp{p} : ({p} : RatFun {n} {ring}) ≠ 0 := by\n"
          f"    have h := (map_ne_zero (algebraMap {ring} (RatFun {n} {ring}))).mpr "
          f"(Invertible.ne_zero ({p} : {ring}))\n"
          f"    rwa [map_ofNat] at h"
          for p in sorted(constants)]
    return hn + hp + haves, closings


def structure_from_multiplication(circuit, obj):
    """The structure constants of an object and the coordinates of its identity, read from a circuit for the
    object's multiplication at the same parameter values, whose outputs are the bilinear forms
    `∑ i j, c_ijk x_i y_j`. Lean checks every consequence, so that a wrong table makes a proof fail."""
    db, checker = circuit.db, circuit.db.checker
    # a map whose definition names the operation and the object has both words in its text, so the other texts are
    # not parsed
    mult_maps = [m for m in (yaml.safe_load(t) for _, t in db.load("map") if "multiplication" in t and obj["id"] in t)
                 if (m.get("definition") or {}).get("operation") == "multiplication"
                 and (m.get("definition") or {}).get("object") == obj["id"] and len(m.get("inputs", [])) == 2]
    ids = {m["id"] for m in mult_maps}
    d = len(circuit.program.outputs)
    for record, directory in db.circuits_of_maps(ids):
        if record.get("input_domain") or record.get("nonvanishing"):
            continue
        try:
            algorithm = db.find("algorithm", record["algorithm"])
        except GeneratorError:
            continue
        if algorithm.get("map") not in ids:
            continue
        values = {**(algorithm.get("parameters") or {}), **(record.get("parameters") or {})}
        if values != circuit.values:
            continue
        try:
            program = checker.parse((directory / record["file"]).read_text(encoding="utf-8"))
            outputs = checker.evaluate(program)
        except Exception:
            continue
        if [len(g) for g in program.inputs] != [d, d] or len(program.outputs) != d:
            continue
        tensor = [[[Fraction(0)] * d for _ in range(d)] for _ in range(d)]
        good = True
        for k, poly in enumerate(outputs):
            for m, c in poly.items():
                if len(m) != 2 or not (m[0] < d <= m[1]):
                    good = False
                    break
                tensor[m[0]][m[1] - d][k] += c
        if not good:
            continue
        identity = solve_identity(tensor, d)
        if identity is None:
            continue
        return tensor, identity
    raise GeneratorError(f"{circuit.key}: no circuit for the multiplication of {obj['id']} at these parameters gives "
                         f"its structure constants")


def solve_identity(tensor, d):
    """The coordinates e of the two-sided identity, from `∑ i, e_i c_ijk = [j = k]` and `∑ j, e_j c_ijk = [i = k]`,
    by Gaussian elimination over the rationals, or None when there is none."""
    rows = []
    for j in range(d):
        for k in range(d):
            rows.append([tensor[i][j][k] for i in range(d)] + [Fraction(int(j == k))])
            rows.append([tensor[j][i][k] for i in range(d)] + [Fraction(int(j == k))])
    pivots, r = [], 0
    for col in range(d):
        pivot = next((i for i in range(r, len(rows)) if rows[i][col]), None)
        if pivot is None:
            continue
        rows[r], rows[pivot] = rows[pivot], rows[r]
        rows[r] = [v / rows[r][col] for v in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][col]:
                f = rows[i][col]
                rows[i] = [a - f * b for a, b in zip(rows[i], rows[r])]
        pivots.append(col)
        r += 1
    if any(not any(row[:d]) and row[d] for row in rows) or len(pivots) < d:
        return None
    e = [Fraction(0)] * d
    for i, col in enumerate(pivots):
        e[col] = rows[i][d]
    return e


def atom_poly_text(poly, labels, atom_texts):
    """A polynomial in the coordinates and the atoms as a Lean sum of terms such as `2 * x 1 * (P)⁻¹ ^ 2`."""
    out = []
    for (m, e), c in sorted(poly.items()):
        factors = [labels[i] for i in m]
        factors += [atom_texts[j] + (f" ^ {k}" if k > 1 else "") for j, k in enumerate(e) if k]
        if abs(c) != 1 or not factors:
            factors.insert(0, str(abs(c)))
        term = " * ".join(factors)
        out.append((" - " if c < 0 else " + ") + term if out else ("-" if c < 0 else "") + term)
    return "".join(out) or "0"


def split_linear(lean_type, ring):
    """The spaces of a multilinear map's Lean type `A₁ →ₗ[R] ... →ₗ[R] P`, split at the arrows outside parentheses,
    each without its outer parentheses."""
    arrows = (f" →ₗ[{ring}] ", f" →ₗ[({ring})] ")
    parts, depth, current, k = [], 0, "", 0
    while k < len(lean_type):
        arrow = next((a for a in arrows if depth == 0 and lean_type.startswith(a, k)), None)
        if arrow:
            parts.append(current)
            current, k = "", k + len(arrow)
            continue
        c = lean_type[k]
        depth += {"(": 1, ")": -1}.get(c, 0)
        current += c
        k += 1
    parts.append(current)
    return [re.sub(r"^\((.*)\)$", r"\1", part.strip()) for part in parts]


def multilinear_module(circuit, cls, spaces):
    """The module of a circuit for a multilinear map between objects and coordinate spaces, whose Lean type is
    `A₁ →ₗ[R] ... →ₗ[R] P`."""
    key, mapping, ring = circuit.key, circuit.mapping, circuit.ring
    args, labels = circuit.args, []
    for index, (space, obj, size) in enumerate(zip(spaces, circuit.objects, circuit.sizes)):
        vector = re.fullmatch(rf"Fin (\d+) → {re.escape(ring)}", space)
        if obj is None:
            if not vector or int(vector[1]) != size:
                raise GeneratorError(f"{key}: space {index + 1} of {mapping['id']} has the Lean type {space}, which is "
                                     f"not Fin {size} → {ring}")
            labels.append(None)
            continue
        type_name = short(declaration(obj, "the statement")["name"])
        if space != f"{type_name} {ring}":
            raise GeneratorError(f"{key}: space {index + 1} of {mapping['id']} has the Lean type {space}, which is not "
                                 f"{type_name} {ring}, the type of {obj['id']}")
        if obj["dimension"] != size:
            raise GeneratorError(f"{key}: {obj['id']} has dimension {obj['dimension']}, and the program has {size} "
                                 f"coordinates for it")
        labels.append(short(basis_declaration(obj)["name"]))
    unfold, evaluate = algebra_lemmas(circuit)
    certificates = circuit.certificates()
    map_decl = short(declaration(mapping, "the statement")["name"])
    imports = sorted({mapping["formalization"]["module"]}) + support_imports(circuit)
    d = circuit.sizes[-1]
    scope = "field" if cls == "Field" else "commutative ring"
    domain = ""
    if circuit.equations:
        domain = (f", at the inputs that satisfy {listing(circuit.equations)}, the equation"
                  f"{'s' if len(circuit.equations) > 1 else ''} of its input domain")
    basis_out = labels[-1]
    reading = f", read in the basis `{basis_out}`" if basis_out else ""
    out = module_header(circuit, imports,
        f"/-! The circuit {key} ({circuit.record['name']}) computes the map {mapping['id']} ({mapping['name']}) "
        f"over every {scope}{primes_phrase(circuit.primes)}{domain}. The definition `program` transcribes the "
        f"circuit file `{circuit.file_path}` of the catalogue database line by line, and the theorem `correct` "
        f"compares its outputs with `{map_decl}`, the catalogue's Lean definition of the map, at the inputs with "
        f"the input coordinates{reading}. The proof writes each coordinate of the map as a polynomial "
        f"with `simp` and {circuit.summary(certificates)}")
    out += [f"namespace Circuits.{key}", "", "open Catalogue", ""]
    out += circuit.program_lines(False, f"Fin {d} → {ring}")
    out.append("")
    inputs = [f"(∑ i, {a} i • {basis} {ring} i)" if basis else a for a, basis in zip(args, labels)]
    application = f"{map_decl} {ring} {' '.join(inputs)}"
    lets_text = circuit.lets_text()
    these = "this input" if len(args) == 1 else "these inputs"
    where = f", in the basis {circuit.basis_words(len(circuit.spaces) - 1)}" if basis_out else ""
    out += circuit.options()
    out.append(wrap_doc(
        f"/-- Let `{ring}` be a {scope}{primes_phrase(circuit.primes)}, and let {lets_text}. Then output `k` of "
        f"`program {ring} {' '.join(args)}` is coordinate `k` of the value of `{map_decl} {ring}` at "
        f"{these}{where}. -/"))
    binders = [*circuit.binders(cls), *circuit.input_binders(), *circuit.domain_binders(), f"(k : Fin {d})"]
    out.append(header("theorem correct", binders, ":"))
    if basis_out and any(labels[:-1]):
        out.append(f"    program {ring} {' '.join(args)} k = ({basis_out} {ring}).repr")
        out.append(f"      ({map_decl} {ring}" + "".join(f"\n        {i}" for i in inputs) + ") k := by")
    elif basis_out:
        out.append(wrap(f"    program {ring} {' '.join(args)} k = ({basis_out} {ring}).repr ({application}) k "
                        f":= by", 6))
    else:
        out.append(wrap(f"    program {ring} {' '.join(args)} k = {application} k := by", 6))
    out += circuit.inverse_haves(certificates)
    out.append("  simp only [program]")
    out.append("  fin_cases k")
    out.append("  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]")
    out.append(wrap_list("  all_goals conv_rhs => simp only [", [map_decl, *map_helpers(circuit), *UNFOLD, *unfold],
                         "]", 4))
    out.append(wrap_list("  all_goals conv_rhs => simp [", unique([*EVALUATE, *evaluate, *UNFOLD, *unfold]), "]", 4))
    out += circuit.closings(certificates)
    out += ["", f"end Circuits.{key}", ""]
    return "\n".join(out)


def product_module(circuit, helpers):
    """The module of a circuit for the product of an algebra given by structure constants."""
    key, mapping, ring, program = circuit.key, circuit.mapping, circuit.ring, circuit.program
    obj = circuit.objects[0]
    dimension, labels_of_basis = obj["dimension"], obj["basis"]
    if circuit.sizes != [dimension] * (len(mapping["inputs"]) + 1):
        raise GeneratorError(f"{key}: the program's inputs and outputs do not have {dimension} coordinates each")
    certificates = circuit.certificates()
    primes, args = circuit.primes, circuit.args

    map_decl = short(declaration(mapping, "the statement")["name"])
    type_name = short(declaration(obj, "the statement")["name"])
    basis_name = short(basis_declaration(obj)["name"])
    imports = sorted({mapping["formalization"]["module"], obj["formalization"]["module"]}) + ["Circuits.Support"]
    count = COUNTS.get(len(args), f"{len(args)} elements")
    these = "this element" if len(args) == 1 else "these elements"

    domain = ""
    if circuit.equations:
        domain = (f", at the inputs that satisfy {listing(circuit.equations)}, the equation"
                  f"{'s' if len(circuit.equations) > 1 else ''} of its input domain")
    out = module_header(circuit, imports,
        f"/-! The circuit {key} ({circuit.record['name']}) computes the map {mapping['id']} ({mapping['name']}) "
        f"over every commutative ring{primes_phrase(primes)}{domain}. The definition `program` transcribes the "
        f"circuit file `{circuit.file_path}` of the catalogue database line by line, and the theorem `correct` "
        f"compares its outputs with `{map_decl}`, the catalogue's Lean definition of the map, in the "
        f"basis `{basis_name}`. The proof writes each coordinate of the map as a polynomial with `simp` "
        f"and {circuit.summary(certificates)}")
    out += [f"namespace Circuits.{key}", "", "open Catalogue", ""]
    out += circuit.program_lines(False, f"Fin {dimension} → {ring}")
    out.append("")

    sums = [f"(∑ i, {a} i • {basis_name} {ring} i)" for a in args]
    application = f"      ({map_decl} {ring}" + "".join(f"\n        {s}" for s in sums) + f") k"
    out += circuit.heartbeats()
    out.append("-- one list of simp arguments serves every output, and not every output needs all of them")
    out.append("set_option linter.unusedSimpArgs false in")
    out.append(wrap_doc(
        f"/-- Let `{ring}` be a commutative ring{primes_phrase(primes)}, and let {listing(args)} in "
        f"`Fin {dimension} → {ring}` be the coordinates of {count} of `{type_name} {ring}` in the basis "
        f"`{', '.join(labels_of_basis)}`{circuit.domain_phrase()}. Then output `k` of "
        f"`program {ring} {' '.join(args)}` is coordinate `k` of the value of `{map_decl} {ring}` at {these}. -/"))
    binders = [*circuit.binders(), f"({' '.join(args)} : Fin {dimension} → {ring})", *circuit.domain_binders()]
    out.append(header("theorem correct", [*binders, f"(k : Fin {dimension})"], ":"))
    out.append(f"    program {ring} {' '.join(args)} k = ({basis_name} {ring}).repr")
    out.append(application + " := by")
    out += circuit.inverse_haves(certificates)
    first = [basis_name, "structAlg_sum_smul_basis", "StructAlg.basis_repr", map_decl, "LinearMap.mul_apply'",
             "StructAlg.mul_apply", "structAlg_equivFun_symm_apply_apply", "program"]
    out.append(wrap_list("  simp only [", first, "]", 4))
    out.append("  fin_cases k")
    out.append("  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]")
    out.append(wrap_list("  all_goals conv_rhs => simp [", ["Fin.sum_univ_succ", *helpers], "]", 4))
    for cofactor_list, parts in certificates:
        out.append(circuit.closing(cofactor_list, parts))
    out += ["", f"end Circuits.{key}", ""]
    return "\n".join(out)


def header(start, binders, end):
    """A declaration header broken between binders, with continuation lines indented by four."""
    lines, current = [], start
    for piece in [*binders, end]:
        if len(current) + 1 + len(piece) > WIDTH:
            lines.append(current)
            current = "    " + piece
        else:
            current += " " + piece
    lines.append(current)
    return "\n".join(lines)


def wrap_list(start, items, end, indent):
    """A bracketed list of names broken at commas."""
    lines, current = [], start
    for k, item in enumerate(items):
        piece = item + ("," if k < len(items) - 1 else end)
        if len(current) + len(piece) + 1 > WIDTH and current.strip():
            lines.append(current.rstrip())
            current = " " * indent + piece
        else:
            current += ("" if current.endswith("[") else " ") + piece
    lines.append(current)
    return "\n".join(lines)


def wrap_doc(text):
    """A docstring broken into lines of at most WIDTH characters, keeping code spans whole."""
    words, lines, current = [], [], ""
    for word in text.split(" "):
        # a word inside an open code span joins the previous one
        if words and words[-1].count("`") % 2:
            words[-1] += " " + word
        else:
            words.append(word)
    for word in words:
        if current and len(current) + 1 + len(word) > WIDTH:
            lines.append(current)
            current = word
        else:
            current = f"{current} {word}" if current else word
    lines.append(current)
    return "\n".join(lines)


def root_text(modules):
    imports = "\n".join(f"import Circuits.{m}" for m in modules)
    return imports + "\n\n" + wrap_doc(
        "/-! The root of the circuits library. It imports every module: one module `Circuits.<ID>` "
        "for each circuit of the catalogue, with the theorem that the circuit computes its map, and "
        "the support modules that these proofs use. " + SIGNATURE + ", which writes the circuit "
        "modules as well. -/") + "\n"


def expected_files(database, only=None):
    """Every file that the script owns, mapped to its text, and the errors of the circuits it cannot prove. With only,
    a set of circuit identifiers, the circuit modules are limited to those circuits."""
    db = Database(database)
    files, errors = {}, []
    for record, directory in db.circuits():
        if only is not None and record["id"] not in only:
            continue
        try:
            files[LIBRARY / "Circuits" / f"{record['id']}.lean"] = module_text(db, record, directory)
        except GeneratorError as error:
            errors.append(str(error))
    support = sorted(path.relative_to(LIBRARY / "Circuits").with_suffix("").as_posix().replace("/", ".")
                     for path in (LIBRARY / "Circuits").rglob("*.lean")
                     if not CIRCUIT_MODULE.fullmatch(path.stem) or path.parent != LIBRARY / "Circuits")
    modules = sorted(p.stem for p in files) + support
    files[LIBRARY / "Circuits.lean"] = root_text(modules)
    return files, errors


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--database", type=Path, default=ROOT.parent / "database",
                        help="checkout of the catalogue database (default: the one beside this repository)")
    parser.add_argument("--check", action="store_true",
                        help="write nothing, and fail when a module is missing, out of date, or stale")
    args = parser.parse_args()
    try:
        files, errors = expected_files(args.database.resolve())
    except (GeneratorError, OSError, yaml.YAMLError) as error:
        print(f"circuit_to_lean: {error}", file=sys.stderr)
        return 1
    stale = sorted(path for path in (LIBRARY / "Circuits").glob("C*.lean")
                   if CIRCUIT_MODULE.fullmatch(path.stem) and path not in files)
    changed = [path for path, text in files.items()
               if not path.is_file() or path.read_text(encoding="utf-8") != text]
    if args.check:
        for message in errors:
            print(f"circuit_to_lean: {message}", file=sys.stderr)
        for path in changed:
            state = "is out of date" if path.is_file() else "is missing"
            print(f"circuit_to_lean: {path.relative_to(ROOT)} {state}", file=sys.stderr)
        for path in stale:
            print(f"circuit_to_lean: {path.relative_to(ROOT)} belongs to no circuit", file=sys.stderr)
        if not (changed or stale or errors):
            print(f"All {len(files) - 1} circuit modules are up to date.")
        return int(bool(changed or stale or errors))
    for path in changed:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(files[path], encoding="utf-8")
    for path in stale:
        if SIGNATURE in path.read_text(encoding="utf-8"):
            path.unlink()
        else:
            errors.append(f"{path.relative_to(ROOT)} belongs to no circuit and was not written by this script")
    for message in errors:
        print(f"circuit_to_lean: {message}", file=sys.stderr)
    print(f"Wrote {len(changed)} of {len(files)} files and removed {len(stale)} stale modules.")
    return int(bool(errors))


if __name__ == "__main__":
    sys.exit(main())
