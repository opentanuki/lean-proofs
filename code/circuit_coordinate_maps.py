"""The proof rule of code/circuit_to_lean.py for circuits of maps on coordinate spaces and on matrices.

The maps of this rule are defined through matrices and coordinate spaces `Fin a → R`: products of band, Toeplitz,
and Kronecker-structured matrices, the Coppersmith-Winograd tensors, products in algebras of triangular and quaternion
matrices and in the Jordan algebra of matrices, permanents, determinants, adjugates, characteristic polynomials, and
Gram products. Their Lean definitions compute the index of every coordinate that they read: a place in a list of
matrix positions, a pair of indices numbered by `finProdFinEquiv`, or a shifted diagonal. The general rule of the
generator evaluates these maps at the input coordinates, where `simp` must bring each such index to a numeral, and it
often cannot. This rule reads every index through a condition instead, which `decide` settles whatever form the
definition gives the index.

* A multilinear map is evaluated at the basis vectors. A bilinear map `f` satisfies
  `f x y k = ∑ i j, x i * y j * f (e_i) (e_j) k` (`Circuits.bilinear_coord`), and at a basis vector every coordinate
  that the definition reads is `1` or `0`, as a condition on indices without variables. Maps between objects with bases,
  such as algebras of matrices, are read the same way in their bases (`Circuits.basis_bilinear_coord`), and so are
  linear and trilinear maps. The lemmas index the coordinates by numerals that `decide` shows equal to the sizes in the
  map's type, such as `2 * 2` or the length of a list of positions.
* A polynomial map `Fin d → MvPolynomial (Fin n) R` is evaluated at the input coordinates, and each variable `X t`
  becomes `∑ i, if t = i then x i else 0` (`Circuits.eval_X_eq_sum_ite`). The family's lemmas expand permanents
  (`Circuits.permanent_succ_column_zero`), determinants, adjugates, characteristic polynomials, and matrix products.
* A rational map given by an explicit formula keeps the statement and the theorems about the divisors of the general
  rule, and its evaluation adds the family's lemmas and the numbers of the matrix positions. No family uses this form
  yet.

The statement of the theorem `correct` is that of the general rule at the parameter values that the circuit record
fixes: output `k` of the program is coordinate `k` of the map at the input coordinates, read in the basis of the output
when it is an object, or the polynomial `k` evaluated at the input coordinates. Each output closes with `ring` or
`linear_combination`, whose coefficients the generator computes. When an earlier circuit of the same map and parameters
has a module whose proof evaluates the map, the proof of a new circuit rewrites the map with that circuit's theorem and
compares the two programs.

The table FAMILIES lists the Lean definitions that the rule proves, with the parameter values at which it applies where
the general rule proves the others. The script code/circuit_to_lean.py calls `applies` and `module_text` before its own
rules, and the support module Circuits.Support.CoordinateMaps holds the lemmas of the proofs.
"""

import itertools
import re
from pathlib import Path
from types import SimpleNamespace

ROOT = Path(__file__).resolve().parents[1]
SUPPORT = "Circuits.Support.CoordinateMaps"
# the comment that marks a module of this rule whose proof evaluates the map, which later circuits of the same map
# and parameters cite instead of evaluating the map again
MARK = "-- `decide` settles the indices that the map reads at the standard basis vectors"
# the lemmas that evaluate a map at basis vectors, besides the definitions that the map uses
EVALUATE = ["Fin.sum_univ_succ", "Fin.sum_univ_zero", "Pi.single_apply", "LinearMap.mk₂_apply", "tensorBilin_apply",
            "OpenTanuki.Tensor.eval", "Matrix.mul_apply", "Matrix.of_apply", "Matrix.mulVec", "dotProduct",
            "Matrix.kroneckerMap_apply", "Matrix.reindex_apply", "Matrix.submatrix_apply", "Matrix.transpose_apply",
            "Fin.snoc", "cast_eq", "OpenTanuki.vecOfMatrix", "LinearMap.compl₁₂_apply", "LinearMap.compr₂_apply",
            "LinearMap.coe_comp", "Function.comp_apply", "LinearMap.coe_mk", "AddHom.coe_mk",
            "finProdFinEquiv_symm_apply", "Fin.divNat", "Fin.modNat", "Fin.cast_eq_self",
            "Circuits.vecCons_apply_ite", "Matrix.single_apply", "Matrix.smul_apply", "Matrix.add_apply",
            "Matrix.sub_apply", "StructAlg.basis_apply", "StructAlg.mul_apply", "StructAlg.basis_repr",
            "StructAlg.smul_apply", "StructAlg.add_apply", "StructAlg.sub_apply", "OpenTanuki.structureTensor_apply",
            "LinearMap.pi_apply", "LinearMap.funLeft_apply", "Matrix.mulVecBilin_apply", "LinearEquiv.coe_coe",
            "Module.Basis.equivFun_symm_apply", "QuaternionAlgebra.basisOneIJK"]
# the lemmas that expand the sums of `bilinear_coord` over numerals
EXPAND = ["Fin.sum_univ_succ", "Fin.sum_univ_zero", "Fin.succ_zero_eq_one", "Fin.succ_one_eq_two", "Fin.isValue",
          "Fin.cast_eq_self"]
# the lemmas that evaluate the basis elements of objects and the coordinates of their products
BASES = ["Module.Basis.reindex_apply", "Module.Basis.repr_reindex_apply", "Module.Basis.coe_ofEquivFun",
         "Module.Basis.ofEquivFun_repr_apply", "Matrix.stdBasis_eq_single", "Matrix.single_apply",
         "Matrix.mul_apply", "Subalgebra.coe_mul", "Subalgebra.coe_sub", "Subalgebra.coe_add", "LinearMap.mul_apply'",
         "matrix_basis_repr_reindex", "finCongr_apply", "finCongr_symm", "LinearEquiv.coe_mk",
         "LinearEquiv.coe_symm_mk", "Module.Basis.equivFun_symm_apply", "QuaternionAlgebra.basisOneIJK"]
# the lemmas that evaluate polynomial maps at the input coordinates
POLYNOMIAL = ["Circuits.eval_X_eq_sum_ite", "Fin.sum_univ_succ", "Fin.sum_univ_zero", "Fin.prod_univ_succ",
              "Fin.prod_univ_zero", "map_sum", "map_prod", "map_mul", "map_add", "map_sub", "map_neg", "map_pow",
              "map_one", "map_zero", "MvPolynomial.eval_C", "Matrix.of_apply", "Matrix.mul_apply",
              "Matrix.transpose_apply", "Matrix.submatrix_apply", "Matrix.updateRow_apply", "Pi.single_apply",
              "Fin.succAbove", "OpenTanuki.vecOfMatrix", "finProdFinEquiv_symm_apply", "Fin.divNat", "Fin.modNat",
              "Fin.castAdd", "Fin.natAdd", "Circuits.vecCons_apply_ite", "Even.neg_one_pow", "Odd.neg_one_pow"]
# the lemmas that evaluate rational maps given by explicit formulas
RATIONAL = ["Fin.sum_univ_succ", "Fin.sum_univ_zero", "Fin.prod_univ_succ", "Fin.prod_univ_zero", "Matrix.of_apply",
            "Matrix.smul_apply", "smul_eq_mul", "Matrix.mul_apply", "Matrix.submatrix_apply", "Matrix.updateRow_apply",
            "Pi.single_apply", "Fin.succAbove", "OpenTanuki.vecOfMatrix", "finProdFinEquiv_symm_apply", "Fin.divNat",
            "Fin.modNat", "Fin.castAdd", "Fin.natAdd", "Even.neg_one_pow", "Odd.neg_one_pow"]
# the lemmas of the default simp set that the polynomial evaluation leaves out: they would read a variable `X t`
# directly and collapse the conditions on its index
POLYNOMIAL_DROPPED = ["-MvPolynomial.eval_X", "-Finset.sum_ite_eq", "-Finset.sum_ite_eq'", "-Finset.sum_boole"]
# the lemmas of the default simp set that the evaluation leaves out: a sum of the conditions that `decide` has not yet
# settled would become the size of a filter
DROPPED = ["-Finset.sum_boole"]
# the declarations that the evaluation reads through lemmas rather than unfolds
KEPT = frozenset({"Catalogue.tensorBilin", "OpenTanuki.Tensor"})
# the prefixes of the declarations whose lemmas read them, such as `StructAlg.basis_apply`, which the evaluation keeps
# folded
KEPT_PREFIXES = ("StructAlg.",)
# the result types of the definitions that compute indices, lists of positions, or conditions, which `decide`
# evaluates without unfolding them
COMBINATORIAL = re.compile(r"^\s*(?:List|Fin|ℕ|Nat|Bool|Prop|Finset|Set|ℤ|Int|Equiv|Option)\b|≃(?![ₗₐ+*])")
# the heartbeats of a proof per value `f (e_i) (e_j) k` that it evaluates, and their least number
PER_VALUE = 4000
LEAST = 2000000


class Family:
    """A Lean definition that the rule proves: its kind, multilinear or polynomial, the parameter values at which it
    applies, all if None, further lemmas for its evaluation, further definitions to unfold first, and the heartbeats
    of a polynomial evaluation."""

    def __init__(self, instances=None, lemmas=(), kind="multilinear", unfold=(), heartbeats=None):
        self.instances, self.lemmas, self.kind = instances, list(lemmas), kind
        self.unfold, self.heartbeats = list(unfold), heartbeats

    def accepts(self, values):
        return self.instances is None or self.instances(values)


FAMILIES = {
    "Catalogue.bandMatrixVectorProduct": Family(),
    "Catalogue.tridiagonalMatrixVectorProduct": Family(),
    "Catalogue.bandMatrixMultiplication": Family(),
    "Catalogue.tridiagonalMatrixMultiplication": Family(),
    "Catalogue.coppersmithWinogradTensors": Family(),
    "Catalogue.littleCoppersmithWinogradTensors": Family(),
    "Catalogue.kroneckerProduct": Family(),
    "Catalogue.toeplitzTimesDenseMatrixMultiplication": Family(),
    "Catalogue.outerProductAndIndependentInnerProduct": Family(),
    "Catalogue.matrixProductsWithARowSwappedFactor": Family(),
    "Catalogue.simultaneousMatrixMultiplication": Family(),
    "Catalogue.simultaneousMatrixMultiplicationPowerSide": Family(),
    "Catalogue.multivariatePolynomialMultiplication": Family(),
    "Catalogue.twoDimensionalFiniteImpulseResponseFiltering": Family(),
    "Catalogue.bicyclicMonoidAlgebraBoxProduct": Family(),
    "Catalogue.matrixMultiplicationOneLayerBoundary": Family(),
    "Catalogue.upperTriangularMatrixMultiplication": Family(),
    "Catalogue.upperTriangularMatrixCommutator": Family(),
    "Catalogue.twoBlockUpperTriangularMatrixMultiplication": Family(),
    "Catalogue.twoBlockUpperTriangularMatrixCommutator": Family(),
    "Catalogue.quaternionMatrixMultiplication": Family(),
    "Catalogue.quaternionMatrixConjugateTranspose": Family(),
    "Catalogue.matrixJordanProduct": Family(),
    "Catalogue.matrixPermanent": Family(kind="polynomial",
                                        lemmas=["Circuits.permanent_succ_column_zero", "Circuits.permanent_fin_zero"]),
    "Catalogue.matrixDeterminant": Family(kind="polynomial", instances=lambda v: v.get("n", 0) >= 4,
                                          lemmas=["Matrix.det_succ_row_zero", "Matrix.det_fin_zero"]),
    "Catalogue.matrixAdjugate": Family(kind="polynomial", instances=lambda v: v.get("n") != 3,
                                       lemmas=["Matrix.adjugate_apply", "Matrix.det_succ_row_zero",
                                               "Matrix.det_fin_zero"]),
    "Catalogue.gramProductOfADenseMatrix": Family(kind="polynomial"),
    "Catalogue.gramProductOfAnUpperTriangularMatrix": Family(kind="polynomial"),
    "Catalogue.gramProductOfASymmetricMatrix": Family(kind="polynomial"),
    "Catalogue.gramProductOfAZeroDiagonalSkewSymmetricMatrix": Family(kind="polynomial"),
    "Catalogue.gramProductOfADiagonalPlusSkewMatrix": Family(kind="polynomial"),
    "Catalogue.upperTriangularMatrixSquaring": Family(kind="polynomial"),
    "Catalogue.strictlyUpperTriangularMatrixSquaring": Family(kind="polynomial"),
    "Catalogue.twoBlockUpperTriangularMatrixSquaring": Family(kind="polynomial"),
    "Catalogue.characteristicPolynomial": Family(
        kind="polynomial", heartbeats=8000000,
        lemmas=["Circuits.eval_charpoly_coeff", "Matrix.charpoly", "Matrix.charmatrix_apply", "Matrix.diagonal_apply",
                "Matrix.map_apply", "Matrix.det_succ_row_zero", "Matrix.det_fin_zero", "Polynomial.coeff_add",
                "Polynomial.coeff_sub", "Polynomial.coeff_neg", "Polynomial.coeff_C_mul", "Polynomial.coeff_mul_C",
                "Polynomial.coeff_X_mul", "Polynomial.coeff_mul_X", "Polynomial.coeff_X_mul_zero",
                "Polynomial.coeff_mul_X_zero", "Polynomial.coeff_C", "Polynomial.coeff_X", "Polynomial.coeff_one",
                "mul_add", "add_mul", "mul_sub", "sub_mul"]),
}


def generator(db):
    """The namespace of code/circuit_to_lean.py, whichever way it was loaded, read from the class of its database."""
    return SimpleNamespace(**type(db).__init__.__globals__)


def declaration_name(mapping):
    return ((mapping.get("formalization") or {}).get("declarations") or [{}])[0].get("name")


def applies(db, record, directory):
    """Whether this rule proves the circuit of a record: its map is one of FAMILIES at parameter values that the
    family accepts, and its program parses, has no algebraic constants, and divides exactly when the family is one of
    rational maps."""
    if record.get("format", "circuit-text") != "circuit-text":
        return False
    try:
        algorithm = db.find("algorithm", record["algorithm"])
        mapping = db.find("map", algorithm["map"])
    except Exception:
        return False
    family = FAMILIES.get(declaration_name(mapping))
    if family is None:
        return False
    values = {**(algorithm.get("parameters") or {}), **(record.get("parameters") or {})}
    if not family.accepts(values):
        return False
    try:
        program = db.checker.parse((Path(directory) / record["file"]).read_text(encoding="utf-8"))
    except Exception:
        # the general rules report a file that does not parse
        return False
    if getattr(program, "algebraic", None):
        return False
    return db.checker.divides(program) == (family.kind == "rational")


# the definitions that a map uses ---------------------------------------------------------------------------------------

_INDEX = []


def index(g):
    """The declarations of the catalogue's definitions and of the framework under lean/OpenTanuki, read once, with a
    table of the full names that end in each name, for the names of dot notation."""
    if not _INDEX:
        found = g.LeanIndex()
        for path in sorted((ROOT / "lean" / "OpenTanuki").rglob("*.lean")):
            found.read(path.read_text(encoding="utf-8"))
        suffix = {}
        for full in found.decls:
            suffix.setdefault(full.rsplit(".", 1)[-1], []).append(full)
        found.suffix = suffix
        _INDEX.append(found)
    return _INDEX[0]


def codomain(text):
    """The codomain of a type: the part after the last arrow outside brackets."""
    depth, cut = 0, -1
    for i, ch in enumerate(text):
        if ch in "([{⦃":
            depth += 1
        elif ch in ")]}⦄":
            depth -= 1
        elif ch == "→" and depth == 0:
            cut = i
    return text[cut + 1:]


def result_type(source):
    """The type after the last colon outside brackets in the header of a declaration."""
    head = re.split(r":=|\bwhere\b", source, maxsplit=1)[0]
    depth, cut = 0, None
    for i, ch in enumerate(head):
        if ch in "([{⦃":
            depth += 1
        elif ch in ")]}⦄":
            depth -= 1
        elif ch == ":" and depth == 0:
            cut = i
    return head[cut + 1:] if cut is not None else ""


def closure(g, root):
    """The definitions that a map's definition uses, directly or through one another, among the catalogue's and the
    framework's, other than types and the definitions that compute indices, positions, or conditions."""
    idx = index(g)
    found, queue, seen = [], [root], {root}
    while queue:
        name = queue.pop(0)
        if name not in idx.decls:
            continue
        _, source, spaces, opened = idx.decls[name]
        body = re.split(r":=|\bwhere\b", source, maxsplit=1)[-1]
        for match in re.finditer(r"[A-Za-z_][\w.']*", body):
            token = match.group(0)
            full = idx.lookup(token, spaces, opened) or idx.lookup(token, ("OpenTanuki",), ())
            if full is None and match.start() > 0 and body[match.start() - 1] == ".":
                # dot notation, such as `(T).kronPow N`, names a declaration of the framework
                candidates = idx.suffix.get(token, [])
                tensors = [c for c in candidates if c.startswith("OpenTanuki.Tensor.")]
                full = tensors[0] if len(tensors) == 1 else candidates[0] if len(candidates) == 1 else None
            if full is None or full in seen or full in KEPT or g.short(full).startswith(KEPT_PREFIXES):
                continue
            seen.add(full)
            kind, source2, _, _ = idx.decls[full]
            if kind not in ("def", "abbrev") or re.search(r":\s*Type[\s_*u]*:=", source2) or \
                    COMBINATORIAL.search(codomain(result_type(source2))):
                continue
            found.append(full)
            queue.append(full)
    return found


def combinatorial(g, name):
    """Whether a declaration of the catalogue, by its short name, computes indices, positions, or conditions."""
    idx = index(g)
    full = name if name in idx.decls else f"Catalogue.{name}"
    return full in idx.decls and COMBINATORIAL.search(codomain(result_type(idx.decls[full][1]))) is not None


# references --------------------------------------------------------------------------------------------------------

def reference_circuit(g, circuit):
    """An earlier circuit of the same map at the same parameter values whose module proves its theorem `correct` by
    evaluating the map, with this rule or with the general rule, without an input domain or divisions, and whose
    denominators divide those of the circuit: its identifier and program, or None."""
    db, found = circuit.db, []
    for record, directory in db.circuits():
        if record["id"] == circuit.key or record.get("input_domain") or record.get("nonvanishing"):
            continue
        text = db.record_text("algorithm", record["algorithm"])
        if text is None or not re.search(rf"^map: {re.escape(circuit.mapping['id'])}\s*$", text, re.M):
            continue
        algorithm = db.find("algorithm", record["algorithm"])
        if algorithm.get("map") != circuit.mapping["id"]:
            continue
        values = {**(algorithm.get("parameters") or {}), **(record.get("parameters") or {})}
        if values != circuit.values:
            continue
        module = g.LIBRARY / "Circuits" / f"{record['id']}.lean"
        if not module.is_file():
            continue
        text = module.read_text(encoding="utf-8")
        if (MARK not in text and g.EVALUATION_MARK not in text) or "rw [← Circuits." in text:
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


# the module ----------------------------------------------------------------------------------------------------------

def module_text(db, record, directory, error):
    """The Lean module of one circuit record of a map in FAMILIES, with db a database of code/circuit_to_lean.py and
    error its exception for circuits that no rule proves."""
    g = generator(db)
    circuit = g.Circuit(db, record, Path(directory))
    family = FAMILIES.get(declaration_name(circuit.mapping))
    if family is None:
        raise error(f"{circuit.key}: the rule for maps on coordinate spaces has no reading of "
                    f"{declaration_name(circuit.mapping)}, the Lean definition of {circuit.mapping['id']}")
    if family.kind == "rational":
        return rational_module(g, circuit, family, error)
    if circuit.divides:
        raise error(f"{circuit.key}: the rule for maps on coordinate spaces has no form for divisions")
    if family.kind == "polynomial":
        return polynomial_module(g, circuit, family, error)
    return coordinate_module(g, circuit, family, error)


def rational_module(g, circuit, family, error):
    """The module of a circuit for a rational map given by an explicit formula over a field, such as the inverse of a
    matrix through its determinant and adjugate. The statement and the theorems about the divisors are those of the
    general rule; the evaluation of the map adds the family's lemmas, which expand determinants and adjugates, and the
    decided numbers of the matrix positions, which write every variable with a numeral."""
    if not circuit.divides:
        raise error(f"{circuit.key}: the rule for rational maps proves programs that divide")
    text = g.general_module(circuit)
    inst = g.Instance(circuit, g.lean_index())
    facts, names = inst.matrix_positions()
    lines = text.split("\n")
    start = next(i for i, l in enumerate(lines) if l.startswith("theorem correct"))
    by = next(i for i in range(start, len(lines)) if lines[i].rstrip().endswith(":= by"))
    first = next((i for i in range(by, len(lines)) if lines[i].startswith("  all_goals conv_rhs => simp [")), None)
    if first is None:
        raise error(f"{circuit.key}: the general rule's proof of {circuit.mapping['id']} has no evaluation to extend")
    last = first
    while not lines[last].rstrip().endswith("]"):
        last += 1
    found = g.unique([g.short(n) for n in closure(g, inst.decl["name"])])
    used = g.unique([inst.name, *found, *RATIONAL, *family.lemmas, *names,
                     *(["finProdFinEquiv_pair"] if names else [])])
    evaluation = g.wrap_list("  all_goals conv_rhs => simp +decide [", used, "]", 4).split("\n")
    out = lines[:by + 1] + facts + lines[by + 1:first] + evaluation + lines[last + 1:]
    if names:
        out.insert(start, "-- the numbers of the matrix positions serve every entry, and not every output needs them all")
        out.insert(start + 1, "set_option linter.unusedVariables false in")
    if family.heartbeats:
        out.insert(start, f"set_option maxHeartbeats {family.heartbeats} in")
    return "\n".join(out)


def polynomial_module(g, circuit, family, error):
    """The module of a circuit for a polynomial map `Fin d → MvPolynomial (Fin n) R`, such as a permanent or the entries
    of a Gram product. The proof evaluates the polynomials at the input coordinates: each variable `X t` becomes
    `∑ i, if t = i then x i else 0`, so that `decide` reads the index `t` whatever its form, and the family's lemmas
    expand the permanents, determinants, and matrix products of the definition."""
    key, mapping, ring = circuit.key, circuit.mapping, circuit.ring
    inst = g.Instance(circuit, g.lean_index())
    ring_type, cls = inst.ring_type, inst.cls
    polynomial = re.fullmatch(r"Fin (?P<d>.+?) → MvPolynomial \(Fin (?P<n>.+)\) (?P<r>.+)", inst.lean_type)
    if not polynomial:
        raise error(f"{key}: the rule for polynomial maps reads maps of type Fin d → MvPolynomial (Fin n) R, and "
                    f"{inst.decl['name']} has the type {inst.lean_type}")
    d_value, n_value = g.nat_expression(polynomial["d"]), g.nat_expression(polynomial["n"])
    if d_value != circuit.sizes[-1] or n_value != sum(circuit.sizes[:-1]):
        raise error(f"{key}: the Lean type {inst.lean_type} of {mapping['id']} does not have the program's numbers of "
                    f"outputs and input coordinates")
    circuit.basis_names = [None] * len(circuit.sizes)
    circuit.space_types = [None] * len(circuit.sizes)
    circuit.rational_field = cls == "Field"
    reference = reference_circuit(g, circuit)
    certificates = g.reference_certificates(circuit, reference[1]) if reference else circuit.certificates()
    args, sizes = circuit.args, circuit.sizes
    rt = f"({ring_type})" if " " in ring_type else ring_type
    fixed = ring_type != ring
    field = cls == "Field"
    scope = "field" if field else "commutative ring"
    where = g.instance_phrase(circuit.values)
    over = f"over `{ring_type}`" if fixed else f"over every {scope}{g.primes_phrase(circuit.primes)}"
    imports = [mapping["formalization"]["module"], g.SUPPORT_GENERAL, SUPPORT]
    compares = (f"compares its outputs with `{inst.application}`, the catalogue's Lean definition of the map"
                f"{' at these parameters' if circuit.values else ''}, evaluated at the input coordinates")
    if reference:
        imports.append(f"Circuits.{reference[0]}")
        method = (f"The proof rewrites the map with the theorem `Circuits.{reference[0]}.correct` of the circuit "
                  f"{reference[0]}, which states the same equation for its own program, and compares the two "
                  f"programs: it {circuit.summary(certificates)}")
    else:
        method = (f"The proof evaluates each coordinate of the map with `simp`, reading every variable through "
                  f"conditions on its index that `decide` settles, and {circuit.summary(certificates)}")
    out = g.module_header(circuit, imports,
        f"/-! The circuit {key} ({circuit.record['name']}) computes the map {mapping['id']} ({mapping['name']})"
        f"{where} {over}. The definition `program` transcribes the circuit file `{circuit.file_path}` of the catalogue "
        f"database line by line, and the theorem `correct` {compares}. {method}")
    out += [f"namespace Circuits.{key}", "", "open Catalogue MvPolynomial", ""]
    out += circuit.program_lines(False, f"Fin {sizes[-1]} → {ring}")
    out.append("")
    lets_text = circuit.lets_text().replace(f"→ {ring}`", f"→ {ring_type}`") if fixed else circuit.lets_text()
    if not circuit.heartbeats() and not reference:
        out.append("-- the evaluation of the polynomials takes many steps")
        out.append(f"set_option maxHeartbeats {family.heartbeats or LEAST} in")
    out += circuit.options()
    if not reference:
        out.append(MARK)
    if len(args) == 1:
        point, at = args[0], f"`{args[0]}`"
    else:
        point = "![" + ", ".join(circuit.labels) + "]"
        at = "the coordinates of " + " followed by those of ".join(f"`{a}`" for a in args)
    conclusion = (f"output `k` of `program {rt} {' '.join(args)}` is the polynomial `{inst.application} k` "
                  f"evaluated at {at}")
    hyp_words = f" with {g.listing(inst.hypotheses)}" if inst.hypotheses and not fixed else ""
    intro = f"Let {lets_text}" if fixed else \
        f"Let `{ring}` be a {scope}{g.primes_phrase(circuit.primes)}{hyp_words}, and let {lets_text}"
    if any(parts == g.RATIONAL for _, parts in certificates) or field_primes(circuit, cls):
        out.append("-- the facts that the primes are nonzero serve `field_simp`, which not every output needs")
        out.append("set_option linter.unusedVariables false in")
    out.append(g.wrap_doc(f"/-- {intro}. Then {conclusion}. -/"))
    element = ring_type if fixed else ring
    inputs_binders = [f"({' '.join(a for a, _ in items)} : Fin {size} → {element})"
                      for size, items in itertools.groupby(zip(args, sizes[:-1]), key=lambda item: item[1])]
    hypotheses = list(inst.hypotheses)
    binders = inputs_binders if fixed else g.unique([*circuit.binders(cls), *(f"[{h}]" for h in hypotheses),
                                                     *inputs_binders])
    binders.append(f"(k : Fin {sizes[-1]})")
    out.append(g.header("theorem correct", binders, ":"))
    out.append(g.wrap(f"    program {rt} {' '.join(args)} k = eval {point} ({inst.application} k) := by", 6))
    out += field_haves(circuit, cls, certificates)
    if reference:
        ring_arg = [] if fixed else [ring]
        out.append(f"  rw [← Circuits.{reference[0]}.correct {' '.join([*ring_arg, *args])} k]")
        out.append(f"  simp only [program, Circuits.{reference[0]}.program]")
        out.append("  fin_cases k")
        out.append("  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]")
        out += circuit.closings(certificates, tolerant=True)
        out += ["", f"end Circuits.{key}", ""]
        return "\n".join(out)
    out.append("  simp only [program]")
    out.append("  fin_cases k")
    out.append("  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]")
    found = g.unique([g.short(n) for n in closure(g, inst.decl["name"])])
    unfold = g.unique([inst.name, *found, *family.unfold])
    out.append(g.wrap_list("  all_goals conv_rhs => simp only [", unfold, "]", 4))
    _, second = inst.lemmas()
    out.append(g.wrap_list("  all_goals conv_rhs => simp +decide [",
                           g.unique([*POLYNOMIAL, *BASES, *second, *family.lemmas, *unfold, *POLYNOMIAL_DROPPED]),
                           "]", 4))
    # the variables of the polynomials are indexed by the size expression of the map's type, such as `3 * 3`, and
    # those of the program by its numeral, which `ring!` identifies
    for line in field_closings(circuit, cls, certificates):
        out.append(line.replace("linear_combination ", "linear_combination (norm := ring1!) ")
                   .replace("ring1", "ring1!").replace("all_goals ring\n", "all_goals ring!\n")
                   .replace("=> ring", "=> ring!"))
    out = [line + "!" if line == "  all_goals ring" else line for line in out]
    out += ["", f"end Circuits.{key}", ""]
    return "\n".join(out)


def field_primes(circuit, cls):
    """Over a field, the primes of the program's denominators and those that the map's definition assumes
    invertible, whose inverses `p⁻¹` the evaluation of the map may leave."""
    if cls != "Field":
        return []
    found = set(circuit.primes)
    decl = ((circuit.mapping.get("formalization") or {}).get("declarations") or [{}])[0].get("source", "")
    found |= {int(p) for p in re.findall(r"\[Invertible \((\d+) : \w+\)\]", decl)}
    return sorted(found)


def field_haves(circuit, cls, certificates):
    """The facts that the proof needs about the primes: `p * ⅟p = 1` for the certificates, and over a field `p ≠ 0`
    as well, which `field_simp` uses for the constants `p⁻¹` that the map's definition brings."""
    out = circuit.inverse_haves(certificates)
    primes = field_primes(circuit, cls)
    if primes and not any("≠ 0" in line for line in out):
        out += [f"  have hne{p} : ({p} : {circuit.ring}) ≠ 0 := Invertible.ne_zero _" for p in primes]
    return out


def field_closings(circuit, cls, certificates):
    """The closing tactics of the generator, where over a field the outputs that close with `ring` may also need
    `field_simp` for the constants `p⁻¹` of the map's definition."""
    out = circuit.closings(certificates, tolerant=True)
    if field_primes(circuit, cls):
        out = [line.replace("all_goals ring", "all_goals first | ring1 | (field_simp; done) | (field_simp; ring1)")
               for line in out]
    return out


def coordinate_module(g, circuit, family, error):
    """The module of a circuit for a linear or bilinear map whose spaces are all coordinate spaces `Fin a → R` or all
    objects of the catalogue with bases, such as algebras of matrices."""
    key, mapping, ring = circuit.key, circuit.mapping, circuit.ring
    inst = g.Instance(circuit, g.lean_index())
    ring_type, cls = inst.ring_type, inst.cls
    spaces = g.split_linear(inst.lean_type, ring_type)
    arity = len(mapping["inputs"])
    if len(spaces) != arity + 1 or arity not in (1, 2, 3):
        raise error(f"{key}: the rule for maps on coordinate spaces proves linear, bilinear, and trilinear maps, "
                    f"and {inst.decl['name']} has the type {inst.lean_type}")
    labels = []
    for index_, (space, obj, size) in enumerate(zip(spaces, circuit.objects, circuit.sizes)):
        vector = re.fullmatch(rf"Fin (.+) → {re.escape(ring_type)}", space)
        if vector and obj is None:
            value = g.nat_expression(vector[1])
            if value is not None and value != size:
                raise error(f"{key}: space {index_ + 1} of {mapping['id']} has {value} coordinates at these "
                            f"parameters, and the program gives it {size}")
            labels.append(None)
        elif obj is not None:
            labels.append(inst.basis(obj, space))
        else:
            raise error(f"{key}: space {index_ + 1} of {mapping['id']} has the Lean type {space}, which is neither a "
                        f"coordinate space nor an object with a basis")
    if any(labels) and not all(labels):
        raise error(f"{key}: the rule for maps on coordinate spaces reads maps whose spaces are all coordinate "
                    f"spaces or all objects with bases, and {mapping['id']} mixes them")
    if arity == 3 and not labels[0]:
        raise error(f"{key}: the rule for maps on coordinate spaces reads trilinear maps between objects with bases")
    circuit.basis_names = labels
    circuit.space_types = [sp if obj else None for sp, obj in zip(spaces, circuit.objects)]
    circuit.rational_field = cls == "Field"
    reference = reference_circuit(g, circuit)
    certificates = g.reference_certificates(circuit, reference[1]) if reference else circuit.certificates()
    args, sizes = circuit.args, circuit.sizes
    rt = f"({ring_type})" if " " in ring_type else ring_type
    fixed = ring_type != ring
    field = cls == "Field"
    scope = "field" if field else "commutative ring"
    where = g.instance_phrase(circuit.values)
    over = f"over `{ring_type}`" if fixed else f"over every {scope}{g.primes_phrase(circuit.primes)}"
    hypotheses = list(inst.hypotheses)
    if hypotheses and not fixed:
        over += f" with {g.listing(hypotheses)}"
    imports = g.unique([mapping["formalization"]["module"],
                        *sorted(o["formalization"]["module"] for o in circuit.objects if o), g.SUPPORT_GENERAL, SUPPORT])
    reading = f", read in the basis `{labels[-1]}`" if labels[-1] else ""
    compares = (f"compares its outputs with `{inst.application}`, the catalogue's Lean definition of the map"
                f"{' at these parameters' if circuit.values else ''}, at the inputs with the input coordinates"
                f"{reading}")
    if reference:
        imports.append(f"Circuits.{reference[0]}")
        method = (f"The proof rewrites the map with the theorem `Circuits.{reference[0]}.correct` of the circuit "
                  f"{reference[0]}, which states the same equation for its own program, and compares the two "
                  f"programs: it {circuit.summary(certificates)}")
    else:
        vectors = "elements" if labels[0] else "vectors"
        method = (f"The proof writes each coordinate of the map as a combination of its values at the basis "
                  f"{vectors}, evaluates these values with `simp` and `decide`, and {circuit.summary(certificates)}")
    out = g.module_header(circuit, imports,
        f"/-! The circuit {key} ({circuit.record['name']}) computes the map {mapping['id']} ({mapping['name']})"
        f"{where} {over}. The definition `program` transcribes the circuit file `{circuit.file_path}` of the catalogue "
        f"database line by line, and the theorem `correct` {compares}. {method}")
    out += [f"namespace Circuits.{key}", "", "open Catalogue", ""]
    out += circuit.program_lines(False, f"Fin {sizes[-1]} → {ring}")
    out.append("")
    lets_text = circuit.lets_text().replace(f"→ {ring}`", f"→ {ring_type}`") if fixed else circuit.lets_text()
    values = 1
    for size in sizes:
        values *= size
    options = circuit.options()
    if not circuit.heartbeats() and not reference:
        out.append("-- the evaluation of the map at the basis vectors takes many steps")
        out.append(f"set_option maxHeartbeats {family.heartbeats or max(LEAST, PER_VALUE * values)} in")
    if not reference:
        out.append("-- the values at the basis vectors are deep terms before `simp` evaluates them")
        out.append("set_option maxRecDepth 8192 in")
    out += options
    if not reference:
        out.append(MARK)
    these = "this input" if len(args) == 1 else "these inputs"
    in_basis = f", in the basis `{labels[-1]}`" if labels[-1] else ""
    conclusion = (f"output `k` of `program {rt} {' '.join(args)}` is coordinate `k` of the value of "
                  f"`{inst.application}` at {these}{in_basis}")
    if fixed:
        intro = f"Let {lets_text}"
    else:
        hyp_words = f" with {g.listing(hypotheses)}" if hypotheses else ""
        intro = f"Let `{ring}` be a {scope}{g.primes_phrase(circuit.primes)}{hyp_words}, and let {lets_text}"
    if any(parts == g.RATIONAL for _, parts in certificates) or field_primes(circuit, cls):
        out.append("-- the facts that the primes are nonzero serve `field_simp`, which not every output needs")
        out.append("set_option linter.unusedVariables false in")
    out.append(g.wrap_doc(f"/-- {intro}. Then {conclusion}. -/"))
    element = ring_type if fixed else ring
    inputs_binders = [f"({' '.join(a for a, _ in items)} : Fin {size} → {element})"
                      for size, items in itertools.groupby(zip(args, sizes[:-1]), key=lambda item: item[1])]
    binders = inputs_binders if fixed else g.unique([*circuit.binders(cls), *(f"[{h}]" for h in hypotheses),
                                                     *inputs_binders])
    binders.append(f"(k : Fin {sizes[-1]})")
    out.append(g.header("theorem correct", binders, ":"))
    inputs = [f"(∑ i, {a} i • {basis} i)" if basis else a for a, basis in zip(args, labels)]
    if labels[-1]:
        out.append(f"    program {rt} {' '.join(args)} k = ({labels[-1]}).repr")
        out.append(f"      ({inst.application}" + "".join(f"\n        {i}" for i in inputs) + ") k := by")
    else:
        out.append(g.wrap(f"    program {rt} {' '.join(args)} k = {inst.application} {' '.join(inputs)} k := by", 6))
    out += field_haves(circuit, cls, certificates)
    if reference:
        ring_arg = [] if fixed else [ring]
        out.append(f"  rw [← Circuits.{reference[0]}.correct {' '.join([*ring_arg, *args])} k]")
        out.append(f"  simp only [program, Circuits.{reference[0]}.program]")
        out.append("  fin_cases k")
        out.append("  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]")
        out += field_closings(circuit, cls, certificates)
        out += ["", f"end Circuits.{key}", ""]
        return "\n".join(out)
    # the lemma indexes the inputs and the outputs by numerals, which `decide` shows equal to the sizes in the
    # map's type, such as `2 * 2` or the length of a list of positions, so that every index inside the map has
    # the type that the map gives it
    names = {1: "ac", 2: "abc", 3: "abcd"}[arity]
    dims = " ".join(f"({n}' := {size})" for n, size in zip(names, sizes))
    proofs = " ".join("(by decide)" for _ in sizes)
    if labels[-1]:
        lemma = {1: "basis_linear_coord_cast", 2: "basis_bilinear_coord_cast", 3: "basis_trilinear_coord_cast"}[arity]
        bases = " ".join(f"({b})" for b in labels)
        out.append(f"  refine Eq.trans ?_ (Circuits.{lemma} {dims} {proofs}")
        out.append(f"    {bases}")
        out.append(f"    ({inst.application}) {' '.join(args)} k).symm")
    else:
        lemma = "bilinear_coord_cast" if arity == 2 else "linear_coord_cast"
        out.append(f"  refine Eq.trans ?_ (Circuits.{lemma} {dims}")
        out.append(f"    {proofs} ({inst.application}) {' '.join(args)} k).symm")
    out.append("  simp only [program]")
    out.append("  fin_cases k")
    out.append("  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]")
    out.append(g.wrap_list("  all_goals try simp only [", EXPAND, "]", 4))
    _, second = inst.lemmas()
    roots = [inst.decl["name"]] + [d["name"] for o in circuit.objects if o
                                   for d in o["formalization"]["declarations"]]
    found = g.unique([g.short(n) for r in roots for n in closure(g, r)])
    used = [inst.name, *found, *(n for n in inst.unfold() if not combinatorial(g, n)), *second, *family.lemmas]
    if labels[-1]:
        used += BASES
    out.append(g.wrap_list("  all_goals simp +decide [", g.unique([*EVALUATE, *used, *DROPPED]), "]", 4))
    out += field_closings(circuit, cls, certificates)
    out += ["", f"end Circuits.{key}", ""]
    return "\n".join(out)
