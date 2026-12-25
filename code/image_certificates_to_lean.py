"""Generates the Lean certificates of the recurrence of restored images with split pair bounds.

The strip profiles of the modified cores (see profile_checks_to_lean.py) are covered by a
recurrence of restored images whose pair bound is the largest of four lower bounds. This script
evaluates the recurrence whose pair bound is the larger of two of them, started at the state
(0, 0, 0) from the projected tangent seed J(n, q) - prod n_i + prod f_i with J(n, q) = 1851:

  ordinary: the ordinary pair test with raw widths n_i and n_j, output widths f_i + a and f_j + b
            and budget f_i (p_i - a) + f_j (p_j - b);
  split:    the ordinary test with output widths f_i and f_j plus the larger of the ordinary tests
            with output widths (a, f_j) and (b, f_i) (see StripBounds/SplitImageCheck.lean).

For each strip profile whose value exceeds 26 (37 - 2) + D(p) it records a certificate: the
profile, the start state, the closure steps and the path steps, encoded as in
ProfileChecks/Certificate.lean. The certificates go to StripBounds/SplitImageData/Chunk*.lean and
the list of profiles to StripBounds/SplitImageData.lean.

Usage: python3 code/image_certificates_to_lean.py [--budget W]
"""
import argparse
import sys
from math import prod
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from profile_checks_to_lean import (JAC, N, NAMESPACE, Q, encode_strip, ordinary,  # noqa: E402
                                    strip_profiles, strips, threshold, wrap_list)

ROOT = Path(__file__).resolve().parent.parent
BOUNDS = ROOT / "lean/OpenTanuki/Additivity/ExplicitPair/StripBounds"
MODULE = "OpenTanuki.Additivity.ExplicitPair.StripBounds"


def ordinary_image_pair(p, i, j, a, b):
    f = tuple(n - r for n, r in zip(N, p))
    return ordinary(Q, N[i], N[j], f[i] + a, f[j] + b, f[i] * (p[i] - a) + f[j] * (p[j] - b))


def split_image_pair(p, i, j, a, b):
    f = tuple(n - r for n, r in zip(N, p))
    n, m = N[i], N[j]
    corner = ordinary(Q, n, m, f[i], f[j], f[i] * (n - f[i]) + f[j] * (m - f[j]))
    first = ordinary(Q, n, m, a, f[j], a * (n - a) + f[j] * (m - f[j]))
    second = ordinary(Q, m, n, b, f[i], b * (m - b) + f[i] * (n - f[i]))
    return max(ordinary_image_pair(p, i, j, a, b), corner + max(first, second))


def certify(p):
    """The certificate rows of profile p, or None if the recurrence does not exceed the
    threshold."""
    f = tuple(n - r for n, r in zip(N, p))
    nodes = tuple(tuple(range(r + 1)) for r in p)
    seed_value = max(0, JAC[N] + prod(f) - prod(N))
    value, start, closures, path = strips(
        nodes, lambda i, j, a, b: split_image_pair(p, i, j, a, b),
        lambda w: seed_value if w == (0, 0, 0) else 0)
    if not value > threshold(p):
        return None
    image = encode_strip(start, closures, path)
    return [[p[0], p[1], p[2]]] + list(image)


def cert_literal(rows):
    flat = "[" + ", ".join(wrap_list(row, 1000) for row in rows) + "]"
    if 4 + len(flat) + 1 <= 100:
        return flat
    return "[" + ",\n    ".join(wrap_list(row, 6) for row in rows) + "]"


def profile_list(certs):
    return wrap_list([f"({r[0][0]}, {r[0][1]}, {r[0][2]})" for r in certs], 3)


SPLIT_CHUNK = """import {module}.SplitImageCheck

/-! Certificates of the recurrence of restored images with split pair bounds, part {index} of
{total}: the profiles number {first} to {last} of `splitImageProfiles`. Each certificate gives the
profile, the start state, the closure steps and the path steps, encoded as in
`ProfileChecks/Certificate.lean`. -/

namespace {namespace}

/-- The certificates of the profiles number {first} to {last}. -/
noncomputable def splitImageChunk{index:02d} : List (List (List ℕ)) :=
  [{body}]

/-- The profiles of these certificates. -/
theorem splitImageChunk{index:02d}_profiles : splitImageChunk{index:02d}.map certProfile =
    {profiles} := by
  decide +kernel

/-- Every certificate of part {index} is accepted. -/
theorem splitImageChunk{index:02d}_check : splitImageChunk{index:02d}.all checkSplitImage = true := by
  decide +kernel

end {namespace}
"""

SPLIT_ASSEMBLY = """{imports}

/-!
# Strip bounds: certificates of the recurrence of restored images with split pair bounds

For `{count}` of the `1020` strip profiles, the recurrence of restored images with split pair
bounds, started from the projected tangent seed `1851 + ∏ f_i - ∏ n_i` at the state `(0, 0, 0)`,
exceeds `26 (37 - 2) + D(p)`. This module lists these profiles (`splitImageProfiles`). Their
certificates, encoded as in `StripBounds/SplitImageCheck.lean`, are checked in the kernel in the
modules `SplitImageData/Chunk*.lean`. Hence the value of the recurrence exceeds
`26 (37 - 2) + D(p)` for every seed at least the projected tangent seed
(`threshold_lt_value_of_mem_splitImageProfiles`).
-/

namespace {namespace}

/-- The strip profiles covered by the recurrence of restored images with split pair bounds. -/
def splitImageProfiles : List Profile :=
  {profiles}

/-- The certificates of the profiles of `splitImageProfiles`, in the same order. -/
noncomputable def splitImageCertificates : List (List (List ℕ)) :=
  {chunks}

/-- The certificates are those of the listed profiles, in order. -/
theorem splitImageCertificates_profiles :
    splitImageCertificates.map certProfile = splitImageProfiles := by
  simp only [splitImageCertificates, List.map_append,
    {profile_lemmas}]
  decide +kernel

/-- Every certificate is accepted. -/
theorem splitImageCertificates_check : splitImageCertificates.all checkSplitImage = true := by
  simp only [splitImageCertificates, List.all_append,
    {checks},
    Bool.and_self]

/-- The listed profiles are strip profiles. -/
theorem splitImageProfiles_subset : ∀ p ∈ splitImageProfiles, p ∈ stripProfiles := by
  decide +kernel

/-- For every listed profile `p`, the recurrence of restored images with split pair bounds and a
seed at least `1851 + ∏ f_i - ∏ n_i` has value greater than `26 (37 - 2) + D(p)`. -/
theorem threshold_lt_value_of_mem_splitImageProfiles {{p : Profile}}
    (hp : p ∈ splitImageProfiles) {{v₀ : ℕ}} (hv₀ : tangentSeed p ≤ v₀) :
    threshold p < (splitImageSystem p v₀).value := by
  rw [← splitImageCertificates_profiles] at hp
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hp
  exact checkSplitImage_sound (List.all_eq_true.1 splitImageCertificates_check c hc) hv₀

end {namespace}
"""


def join_wrapped(names, sep, indent):
    lines, line = [], ""
    for idx, name in enumerate(names):
        piece = name + (sep.rstrip() if idx + 1 < len(names) else "")
        if line and indent + len(line) + 1 + len(piece) > 100:
            lines.append(line)
            line = piece
        else:
            line = piece if not line else line + " " + piece
    lines.append(line)
    return ("\n" + " " * indent).join(lines)


def weight(rows):
    """The kernel cost of a certificate: its base entries and half its closure steps."""
    return sum(1 for c in rows[2] if c % 8 == 0) + len(rows[2]) / 2


def split_chunks(certs, budget):
    chunks, current, total = [], [], 0
    for cert in certs:
        w = weight(cert)
        if current and total + w > budget:
            chunks.append(current)
            current, total = [], 0
        current.append(cert)
        total += w
    chunks.append(current)
    return chunks


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--budget", type=float, default=700,
                        help="largest weight of the certificates of one split module")
    args = parser.parse_args()
    profiles = strip_profiles()
    assert len(profiles) == 1020
    certs = [c for c in (certify(p) for p in profiles) if c is not None]
    body = lambda cs: ",\n  ".join(cert_literal(rows) for rows in cs)  # noqa: E731
    outdir = BOUNDS / "SplitImageData"
    outdir.mkdir(exist_ok=True)
    for old in outdir.glob("Chunk*.lean"):
        old.unlink()
    chunks = split_chunks(certs, args.budget)
    first = 0
    for index, chunk in enumerate(chunks):
        (outdir / f"Chunk{index:02d}.lean").write_text(SPLIT_CHUNK.format(
            module=MODULE, namespace=NAMESPACE, index=index, total=len(chunks), first=first,
            last=first + len(chunk) - 1, body=body(chunk),
            profiles=wrap_list([f"({r[0][0]}, {r[0][1]}, {r[0][2]})" for r in chunk], 6)))
        first += len(chunk)
    names = [f"Chunk{i:02d}" for i in range(len(chunks))]
    (BOUNDS / "SplitImageData.lean").write_text(SPLIT_ASSEMBLY.format(
        imports="\n".join(f"import {MODULE}.SplitImageData.{name}" for name in names),
        namespace=NAMESPACE, count=len(certs), profiles=profile_list(certs),
        chunks=join_wrapped([f"splitImage{name}" for name in names], " ++", 2),
        profile_lemmas=join_wrapped([f"splitImage{name}_profiles" for name in names], ",", 4),
        checks=join_wrapped([f"splitImage{name}_check" for name in names], ",", 4)))
    print(f"wrote {len(certs)} certificates in {len(chunks)} modules")


if __name__ == "__main__":
    main()
