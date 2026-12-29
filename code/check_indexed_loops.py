"""Read compact loop programs back as ordered products and linear combinations.

The table comes from the Lean program, independently of the catalogue constants and
the generator. Directed entries contribute to sparse rows. Combining equal terms
before emitting the rows accounts for symmetric squares and commutator cancellations.
"""

import re


def read_rows(text, size):
    lines = iter(text.splitlines())
    table = []

    def visit(lower, upper, indent):
        line = next(lines, "")
        if upper - lower == 1:
            if not re.fullmatch(indent + r"(0|[1-9][0-9]{0,599})", line):
                return False
            packed = int(line)
            if packed.bit_length() > 8 * size:
                return False
            row = list(packed.to_bytes(size, byteorder="little"))
            if sorted(row) != list(range(size)):
                return False
            table.append(row)
            return True
        mid = (lower + upper) // 2
        return (line == f"{indent}if i < {mid} then" and visit(lower, mid, indent + "  ") and
                next(lines, "") == indent + "else" and visit(mid, upper, indent + "  "))

    if visit(0, size, "  ") and next(lines, None) is None:
        return table
    return None


def expand(source):
    """Parse a full wire definition and a canonical output expression."""
    match = re.search(
        r"^private def wireRows \(i : ℕ\) : ℕ :=\n(.*?)\n\n"
        r"/-- (?:Read the wire index at row i and column j|"
        r"The destination of the product with ordered indices i and j)\. -/\n"
        r"private def wire \(i j : Fin (96|240)\) : Fin \2 :=\n"
        r"  let p := finProdFinEquiv \(i, j\)\n"
        r"  ⟨\(wireRows \(p.val / \2\) >>> \(8 \* \(p.val % \2\)\)\) % 256 % \2, by omega⟩\n\n"
        r"/-- The direct circuit with its products routed by the byte table\. -/\n"
        r"def program \(R : Type\*\) \[CommRing R\] \((u|u v|u v w) : Fin \2 → R\) : Fin \2 → R :=\n"
        r"(.*?)(?=\n\n|\Z)", source, re.M | re.S)
    if not match:
        return None
    digits, n, params, expr = match.groups()
    size = int(n)
    table = read_rows(digits, size)
    if table is None:
        return None
    if params == "u v w":
        e = "  let e := product v w"
        f = "  let f := product (fun i => d[i]) w"
        middle = "\n".join([f, e] if size == 96 else [e, f])
        if expr != f"""  let product (a b : Fin {n} → R) := Vector.ofFn fun o : Fin {n} =>
    ∑ i : Fin {n}, a i * b (wire i o)
  let d := product u v
{middle}
  let g := product u (fun i => e[i])
  fun k =>
    f[k] - g[k]""":
            return None
        destinations = []
        for row in table:
            if len(set(row)) != size:
                return None
            direct = [None] * size
            for output, column in enumerate(row):
                direct[column] = output
            destinations.append(direct)
        return program(destinations, "associator")
    if not expr.startswith("  fun k =>\n"):
        return None
    expr = expr.removeprefix("  fun k =>\n")
    if params == "u v" and expr == f"    ∑ i : Fin {n}, ∑ j : Fin {n} with wire i j = k, u i * v j":
        return program(table, "product")
    if params == "u" and expr == f"""    ∑ i : Fin {n}, ∑ j : Fin {n} with i ≤ j,
      if i = j then if wire i j = k then u i * u j else 0
      else if wire i j = k then
        if wire j i = k then 2 * (u i * u j) else u i * u j
      else if wire j i = k then u i * u j else 0""":
        return program(table, "square")
    first = (2, 3) if size == 240 else (1, 28)
    if params == "u v" and expr == f"""    let p := u {first[0]} * v {first[1]}
    let copy := p
    let zero := p - copy
    ∑ i : Fin {n}, ∑ j : Fin {n},
      if wire i j = wire j i then zero
      else if wire i j = k then u i * v j
      else if wire j i = k then -(u i * v j) else zero""":
        return program(table, "bracket", first)
    return None


def program(table, operation, first=None):
    n = len(table)
    columns = "abc" if operation == "associator" else "a" if operation == "square" else "ab"
    groups = {p: [f"{p}{i}" for i in range(n)] for p in columns}
    for group in groups.values():
        yield "input " + " ".join(group)
    rows = [{} for _ in table]
    for i, row in enumerate(table):
        for j, dest in enumerate(row):
            a, b = sorted((i, j)) if operation == "square" else (i, j)
            p = a * n + b
            rows[dest][p] = rows[dest].get(p, 0) + 1
            if operation == "bracket":
                p = j * n + i
                rows[dest][p] = rows[dest].get(p, 0) - 1
    active = sorted({p for row in rows for p, weight in row.items() if weight})
    blocks = ["abpd", "bcqe", "dcrf", "aesg"] if operation == "associator" else [
        "aapo" if operation == "square" else "abpo"]
    if n == 96 and len(blocks) == 4:
        blocks[1], blocks[2] = blocks[2], blocks[1]
    count = len(blocks) * (len(active) + n)
    start = count if operation == "associator" else count - n + int(operation == "bracket")
    outputs = [f"w{start + i}" if n == 96 else f"o{i}" for i in range(n)]
    yield "output " + " ".join(outputs)
    seq = 0
    for left, right, prefix, result in blocks:
        labels = {}
        for p in active:
            a, b = divmod(p, n)
            labels[p] = f"w{seq}" if n == 96 else f"{prefix}{p}"
            yield f"{labels[p]} = {groups[left][a]} * {groups[right][b]}"
            seq += 1
        if operation == "bracket":
            label = labels[first[0] * n + first[1]]
            if n == 96:
                yield f"w{seq} = {label}"
                empty = f"{label} - w{seq}"
                seq += 1
            else:
                yield f"copy = {label}"
                yield f"zero = {label} - copy"
                empty = "zero"
        groups[result] = []
        for k, row in enumerate(rows):
            name = f"w{seq}" if n == 96 else f"{result}{k}"
            groups[result].append(name)
            seq += 1
            terms = []
            for p, weight in sorted(row.items()):
                if not weight:
                    continue
                sign = (" - " if weight < 0 else " + ") if terms else ("-" if weight < 0 else "")
                coeff = f"{abs(weight)}*" if abs(weight) != 1 else ""
                terms.append(sign + coeff + labels[p])
            yield name + " = " + ("".join(terms) if terms else empty)
    if operation == "associator":
        for name, left, right in zip(outputs, groups["f"], groups["g"]):
            yield f"{name} = {left} - {right}"
