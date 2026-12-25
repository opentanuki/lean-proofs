"""Generates the Lean certificates of the recurrence of restored images with combined pair bounds.

The strip profiles of the modified cores (see profile_checks_to_lean.py) are covered by a
recurrence of restored images whose pair bound is the largest of four lower bounds. This script
evaluates the recurrence whose pair bound is the largest of three of them:

  ordinary:  the ordinary pair test with raw widths n_i and n_j, output widths f_i + a and f_j + b
             and budget f_i (p_i - a) + f_j (p_j - b);
  split:     the ordinary test with output widths f_i and f_j plus the larger of the ordinary tests
             with output widths (a, f_j) and (b, f_i) (see StripBounds/SplitImageCheck.lean);
  two-block: the ordinary test with output widths f_i and f_j plus the two-block test
             pairedDifference with output widths (a, f_j) and (b, f_i).

Its seed at a state w <= p is the seed bound of StripBounds/SeededRecurrence.lean: the largest of

  the projected tangent seed J(n, q) - prod n_i + prod f_i with J(n, q) = 1851, at (0, 0, 0);
  the bottom value without a retained mode at the widths f_i, at (0, 0, 0);
  the bottom value of the start of mode i with k restored directions, at the state k e_i, for
  every mode i and every k <= p_i.

The bottom values use J((8, 11, 25), q) = 2200 and J((10, 10, 22), q) = 2116.

For each strip profile whose value exceeds 26 (37 - 2) + D(p) it records a certificate (see
StripBounds/CombinedImageCheck.lean): the row [p_0, p_1, p_2, kind, i, k], where the kind of the
starting bound is 0 (zero), 1 (projected tangent seed), 2 (bottom value without a retained mode) or
3 (bottom value of the start of mode i with k restored directions), then the image start, the image
closure steps and the image path steps, and for the kinds 2 and 3 the bottom start, the bottom
closure steps and the bottom path steps, encoded as in ProfileChecks/Certificate.lean. The
certificates go to StripBounds/CombinedImageData/Chunk*.lean, and the list of profiles and the list
of strip profiles not covered go to StripBounds/CombinedImageData.lean.

The strip profiles not covered get certificates of the recurrence with the full pair bound, the
larger of the combined pair bound and the pair bound imagePair of profile_checks_to_lean.py, which
adds the joint bounds `augmented` (see StripBounds/FullRecurrence.lean), with the same seeds and the
same encoding. These certificates go to StripBounds/FullImageData/Chunk*.lean and
StripBounds/FullImageData.lean. The script stops with an error if some strip profile is covered by
neither recurrence.

Usage: python3 code/combined_certificates_to_lean.py [--budget W] [--full-budget W] [--dry-run]
"""
import argparse
import sys
from math import prod
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from profile_checks_to_lean import (JAC, N, NAMESPACE, Q, bottom, encode_strip,  # noqa: E402
                                    image_pair, ordinary, paired_difference, strip_profiles,
                                    strips, threshold, wrap_list)

ROOT = Path(__file__).resolve().parent.parent
BOUNDS = ROOT / "lean/OpenTanuki/Additivity/ExplicitPair/StripBounds"
MODULE = "OpenTanuki.Additivity.ExplicitPair.StripBounds"


def ordinary_image_pair(p, i, j, a, b):
    f = tuple(n - r for n, r in zip(N, p))
    return ordinary(Q, N[i], N[j], f[i] + a, f[j] + b, f[i] * (p[i] - a) + f[j] * (p[j] - b))


def corner_term(p, i, j):
    f = tuple(n - r for n, r in zip(N, p))
    n, m = N[i], N[j]
    return ordinary(Q, n, m, f[i], f[j], f[i] * (n - f[i]) + f[j] * (m - f[j]))


def split_image_pair(p, i, j, a, b):
    f = tuple(n - r for n, r in zip(N, p))
    n, m = N[i], N[j]
    first = ordinary(Q, n, m, a, f[j], a * (n - a) + f[j] * (m - f[j]))
    second = ordinary(Q, m, n, b, f[i], b * (m - b) + f[i] * (n - f[i]))
    return max(ordinary_image_pair(p, i, j, a, b), corner_term(p, i, j) + max(first, second))


def paired_image_term(p, i, j, a, b):
    f = tuple(n - r for n, r in zip(N, p))
    n, m = N[i], N[j]
    return corner_term(p, i, j) + paired_difference(n, m, m, n, a, f[j], b, f[i])


def combined_pair(p, i, j, a, b):
    """The pair bound combinedPair of StripBounds/CombinedImageCheck.lean."""
    return max(split_image_pair(p, i, j, a, b), paired_image_term(p, i, j, a, b))


def full_image_pair(p, i, j, a, b):
    """The pair bound fullImagePair of StripBounds/CombinedImageCheck.lean."""
    return max(combined_pair(p, i, j, a, b), image_pair(p, i, j, a, b))


def mode_start(p, i, k):
    """The start of mode i with k restored directions (modeStart): state, caps, widths, source."""
    f = tuple(n - r for n, r in zip(N, p))
    widths = tuple(f[m] + k if m == i else f[m] for m in range(3))
    caps = tuple(min(widths[i], p[i]) if m == i else p[m] for m in range(3))
    source = N[i] + p[i] - k if f[i] else N[i]
    state = tuple(k if m == i else 0 for m in range(3))
    return state, caps, widths, source


def seeds_of(p):
    """The seed bound of profile p as a map from states to (value, origin). An origin is
    ('tangent',), ('bottom',) or ('mode', i, k); among equal values the earlier origin is kept."""
    f = tuple(n - r for n, r in zip(N, p))
    seeds = {}

    def put(state, value, origin):
        if value > seeds.get(state, (0, None))[0]:
            seeds[state] = (value, origin)

    put((0, 0, 0), max(0, JAC[N] - prod(N) + prod(f)), ('tangent',))
    put((0, 0, 0), bottom(p, f, None, 0)[0], ('bottom',))
    for i in range(3):
        for k in range(p[i] + 1):
            state, caps, widths, source = mode_start(p, i, k)
            put(state, bottom(caps, widths, i, source)[0], ('mode', i, k))
    return seeds


def certify(p, pair=combined_pair):
    """The certificate rows of profile p for the pair bound `pair` and its value, or None if the
    recurrence does not exceed the threshold."""
    f = tuple(n - r for n, r in zip(N, p))
    nodes = tuple(tuple(range(r + 1)) for r in p)
    seeds = seeds_of(p)
    value, start, closures, path = strips(
        nodes, lambda i, j, a, b: pair(p, i, j, a, b),
        lambda w: seeds.get(w, (0, None))[0])
    if not value > threshold(p):
        return None
    image = list(encode_strip(start, closures, path))
    seed_value, origin = seeds.get(start, (0, None))
    if origin is None or seed_value == 0:
        head, tail = [0, 0, 0], []
    elif origin[0] == 'tangent':
        head, tail = [1, 0, 0], []
    elif origin[0] == 'bottom':
        b_start, b_closures, b_path = bottom(p, f, None, 0)[1:]
        head, tail = [2, 0, 0], list(encode_strip(b_start, b_closures, b_path))
    else:
        _, i, k = origin
        _, caps, widths, source = mode_start(p, i, k)
        b_start, b_closures, b_path = bottom(caps, widths, i, source)[1:]
        head, tail = [3, i, k], list(encode_strip(b_start, b_closures, b_path))
    return [[p[0], p[1], p[2]] + head] + image + tail, value


def wrap_row(values, indent, reserve):
    """A Lean list literal of natural numbers whose continuation lines start at column `indent`,
    wrapped so that every line, followed by `reserve` more characters, fits in 100 columns."""
    tokens = [str(v) + ("," if idx + 1 < len(values) else "]") for idx, v in enumerate(values)]
    if not tokens:
        return "[]"
    lines, line = [], "[" + tokens[0]
    for idx, token in enumerate(tokens[1:], start=1):
        extra = reserve if idx + 1 == len(tokens) else 0
        if indent + len(line) + 1 + len(token) + extra > 100:
            lines.append(line)
            line = token
        else:
            line += " " + token
    lines.append(line)
    return ("\n" + " " * indent).join(lines)


def cert_literal(rows):
    """A certificate on one line if it fits, and otherwise one row per line. Each row is followed
    by "," or by "]," at the end of the certificate."""
    flat = "[" + ", ".join(wrap_list(row, 1000) for row in rows) + "]"
    if 4 + len(flat) + 1 <= 100:
        return flat
    return "[" + ",\n    ".join(wrap_row(row, 6, 2) for row in rows) + "]"


def profile_list(profiles, indent):
    return wrap_list([f"({p[0]}, {p[1]}, {p[2]})" for p in profiles], indent)


CHUNK = """import {module}.CombinedImageCheck

/-! Certificates of the recurrence of restored images with combined pair bounds and seeds from the
quotient boxes, part {index} of {total}: the profiles number {first} to {last} of
`combinedImageProfiles`. Each certificate gives the profile and the kind of its starting bound, the
start state, the closure steps and the path steps of the recurrence of restored images, and, for a
starting bound from the quotient boxes, those of the recurrence in quotient boxes, encoded as in
`StripBounds/CombinedImageCheck.lean`. -/

namespace {namespace}

/-- The certificates of the profiles number {first} to {last}. -/
noncomputable def combinedImageChunk{index:02d} : List (List (List ℕ)) :=
  [{body}]

/-- The profiles of these certificates. -/
theorem combinedImageChunk{index:02d}_profiles : combinedImageChunk{index:02d}.map certProfile =
    {profiles} := by
  decide +kernel

/-- Every certificate of part {index} is accepted. -/
theorem combinedImageChunk{index:02d}_check :
    combinedImageChunk{index:02d}.all (checkSeededImage combinedPair) = true := by
  decide +kernel

end {namespace}
"""

ASSEMBLY = """import {module}.ProfileMerge
{imports}

/-!
# Strip bounds: certificates of the recurrence of restored images with combined pair bounds

For `{count}` of the `1020` strip profiles, the recurrence of restored images with the combined
pair bounds `combinedPair` and the seeds from the quotient boxes exceeds `26 (37 - 2) + D(p)`. This
module lists these profiles (`combinedImageProfiles`). Their certificates, encoded as in
`StripBounds/CombinedImageCheck.lean`, are checked in the kernel in the modules
`CombinedImageData/Chunk*.lean` (`combinedImageCertificates_check`).

The other `{rest}` strip profiles form the list `combinedUncoveredProfiles`. The list of strip
profiles is a merge of the two lists, hence a permutation of their concatenation
(`stripProfiles_perm_combined`). So every strip profile lies in one of the two lists
(`mem_combinedImageProfiles_or_mem_combinedUncoveredProfiles`), and both lists consist of strip
profiles (`combinedImageProfiles_subset`, `combinedUncoveredProfiles_subset`).
-/

namespace {namespace}

/-- The strip profiles covered by the recurrence of restored images with combined pair bounds and
seeds from the quotient boxes. -/
def combinedImageProfiles : List Profile :=
  {profiles}

/-- The strip profiles not covered by the recurrence of restored images with combined pair bounds
and seeds from the quotient boxes. -/
def combinedUncoveredProfiles : List Profile :=
  {uncovered}

/-- The certificates of the profiles of `combinedImageProfiles`, in the same order. -/
noncomputable def combinedImageCertificates : List (List (List ℕ)) :=
  {chunks}

/-- The certificates are those of the listed profiles, in order. -/
theorem combinedImageCertificates_profiles :
    combinedImageCertificates.map certProfile = combinedImageProfiles := by
  simp only [combinedImageCertificates, List.map_append,
    {profile_lemmas}]
  decide +kernel

/-- Every certificate is accepted. -/
theorem combinedImageCertificates_check :
    combinedImageCertificates.all (checkSeededImage combinedPair) = true := by
  simp only [combinedImageCertificates, List.all_append,
    {checks},
    Bool.and_self]

/-- The number of covered profiles. -/
theorem combinedImageProfiles_length : combinedImageProfiles.length = {count} := by
  decide +kernel

/-- The number of strip profiles not covered. -/
theorem combinedUncoveredProfiles_length : combinedUncoveredProfiles.length = {rest} := by
  decide +kernel

/-- The list of strip profiles is a merge of the covered profiles and of those not covered. -/
theorem combinedImageProfiles_mergeCheck :
    mergeCheck stripProfiles combinedImageProfiles combinedUncoveredProfiles = true := by
  decide +kernel

/-- The strip profiles are, up to order, the covered profiles followed by those not covered. -/
theorem stripProfiles_perm_combined :
    stripProfiles.Perm (combinedImageProfiles ++ combinedUncoveredProfiles) :=
  perm_of_mergeCheck combinedImageProfiles_mergeCheck

/-- The covered profiles are strip profiles. -/
theorem combinedImageProfiles_subset : ∀ p ∈ combinedImageProfiles, p ∈ stripProfiles :=
  fun _ hp => stripProfiles_perm_combined.mem_iff.2 (List.mem_append_left _ hp)

/-- The profiles not covered are strip profiles. -/
theorem combinedUncoveredProfiles_subset : ∀ p ∈ combinedUncoveredProfiles, p ∈ stripProfiles :=
  fun _ hp => stripProfiles_perm_combined.mem_iff.2 (List.mem_append_right _ hp)

/-- Every strip profile is covered or lies in the list of strip profiles not covered. -/
theorem mem_combinedImageProfiles_or_mem_combinedUncoveredProfiles {{p : Profile}}
    (hp : p ∈ stripProfiles) : p ∈ combinedImageProfiles ∨ p ∈ combinedUncoveredProfiles :=
  List.mem_append.1 (stripProfiles_perm_combined.mem_iff.1 hp)

/-- Every listed profile has an accepted certificate. -/
theorem exists_checkSeededImage_of_mem_combinedImageProfiles {{p : Profile}}
    (hp : p ∈ combinedImageProfiles) :
    ∃ cert, checkSeededImage combinedPair cert = true ∧ certProfile cert = p := by
  rw [← combinedImageCertificates_profiles] at hp
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hp
  exact ⟨c, List.all_eq_true.1 combinedImageCertificates_check c hc, rfl⟩

end {namespace}
"""


FULL_CHUNK = """import {module}.CombinedImageCheck

/-! Certificates of the recurrence of restored images with full pair bounds and seeds from the
quotient boxes, part {index} of {total}: the profiles number {first} to {last} of
`combinedUncoveredProfiles`. Each certificate gives the profile and the kind of its starting bound,
the start state, the closure steps and the path steps of the recurrence of restored images, and, for
a starting bound from the quotient boxes, those of the recurrence in quotient boxes, encoded as in
`StripBounds/CombinedImageCheck.lean`. -/

namespace {namespace}

/-- The certificates of the profiles number {first} to {last}. -/
noncomputable def fullImageChunk{index:02d} : List (List (List ℕ)) :=
  [{body}]

/-- The profiles of these certificates. -/
theorem fullImageChunk{index:02d}_profiles : fullImageChunk{index:02d}.map certProfile =
    {profiles} := by
  decide +kernel

/-- Every certificate of part {index} is accepted. -/
theorem fullImageChunk{index:02d}_check :
    fullImageChunk{index:02d}.all (checkSeededImage fullImagePair) = true := by
  decide +kernel

end {namespace}
"""

FULL_ASSEMBLY = """import {module}.CombinedImageData
{imports}

/-!
# Strip bounds: certificates of the recurrence of restored images with full pair bounds

For each of the `{count}` strip profiles of `combinedUncoveredProfiles`, the recurrence of restored
images with the full pair bounds `fullImagePair` and the seeds from the quotient boxes exceeds
`26 (37 - 2) + D(p)`. The certificates, encoded as in `StripBounds/CombinedImageCheck.lean`, are
checked in the kernel in the modules `FullImageData/Chunk*.lean` (`fullImageCertificates_check`).
-/

namespace {namespace}

/-- The certificates of the profiles of `combinedUncoveredProfiles`, in the same order. -/
noncomputable def fullImageCertificates : List (List (List ℕ)) :=
  {chunks}

/-- The certificates are those of the strip profiles not covered with combined pair bounds, in
order. -/
theorem fullImageCertificates_profiles :
    fullImageCertificates.map certProfile = combinedUncoveredProfiles := by
  simp only [fullImageCertificates, List.map_append,
    {profile_lemmas}]
  decide +kernel

/-- Every certificate is accepted. -/
theorem fullImageCertificates_check :
    fullImageCertificates.all (checkSeededImage fullImagePair) = true := by
  simp only [fullImageCertificates, List.all_append,
    {checks},
    Bool.and_self]

/-- Every strip profile not covered with combined pair bounds has an accepted certificate with full
pair bounds. -/
theorem exists_checkSeededImage_of_mem_combinedUncoveredProfiles {{p : Profile}}
    (hp : p ∈ combinedUncoveredProfiles) :
    ∃ cert, checkSeededImage fullImagePair cert = true ∧ certProfile cert = p := by
  rw [← fullImageCertificates_profiles] at hp
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hp
  exact ⟨c, List.all_eq_true.1 fullImageCertificates_check c hc, rfl⟩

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
    """The kernel cost of a certificate: the base entries of its image recurrence, half its image
    closure steps, and a quarter of the base entries of its recurrence in quotient boxes."""
    image_base = sum(1 for c in rows[2] if c % 8 == 0)
    bottom_base = sum(1 for c in rows[5] if c % 8 == 0) if len(rows) > 5 else 0
    return image_base + len(rows[2]) / 2 + bottom_base / 4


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
    parser.add_argument("--budget", type=float, default=600,
                        help="largest weight of the certificates of one module (see weight)")
    parser.add_argument("--full-budget", type=float, default=420,
                        help="largest weight of the certificates of one module with full pair "
                             "bounds (see weight)")
    parser.add_argument("--dry-run", action="store_true",
                        help="report the counts and chunk weights without writing files")
    args = parser.parse_args()
    profiles = strip_profiles()
    assert len(profiles) == 1020
    results = [(p, certify(p)) for p in profiles]
    certs = [r[0] for _, r in results if r is not None]
    covered = [p for p, r in results if r is not None]
    uncovered = [p for p, r in results if r is None]
    kinds = {}
    for rows in certs:
        kinds[rows[0][3]] = kinds.get(rows[0][3], 0) + 1
    margin = min(r[1] - threshold(p) for p, r in results if r is not None)
    chunks = split_chunks(certs, args.budget)
    print(f"{len(certs)} certificates, {len(uncovered)} profiles not covered; "
          f"starting kinds {dict(sorted(kinds.items()))}; minimum margin {margin}")
    print(f"{len(chunks)} modules of weights "
          f"{[round(sum(weight(c) for c in chunk)) for chunk in chunks]}")
    full = [(p, certify(p, full_image_pair)) for p in uncovered]
    failed = [p for p, r in full if r is None]
    if failed:
        raise SystemExit(f"not covered with full pair bounds either: {failed}")
    full_certs = [r[0] for _, r in full]
    full_kinds = {}
    for rows in full_certs:
        full_kinds[rows[0][3]] = full_kinds.get(rows[0][3], 0) + 1
    full_margin = min(r[1] - threshold(p) for p, r in full)
    full_chunks = split_chunks(full_certs, args.full_budget)
    print(f"{len(full_certs)} certificates with full pair bounds; starting kinds "
          f"{dict(sorted(full_kinds.items()))}; minimum margin {full_margin}")
    print(f"{len(full_chunks)} modules of weights "
          f"{[round(sum(weight(c) for c in chunk)) for chunk in full_chunks]}")
    if args.dry_run:
        return
    body = lambda cs: ",\n  ".join(cert_literal(rows) for rows in cs)  # noqa: E731
    outdir = BOUNDS / "CombinedImageData"
    outdir.mkdir(exist_ok=True)
    for old in outdir.glob("Chunk*.lean"):
        old.unlink()
    first = 0
    for index, chunk in enumerate(chunks):
        (outdir / f"Chunk{index:02d}.lean").write_text(CHUNK.format(
            module=MODULE, namespace=NAMESPACE, index=index, total=len(chunks), first=first,
            last=first + len(chunk) - 1, body=body(chunk),
            profiles=profile_list([r[0][:3] for r in chunk], 6)))
        first += len(chunk)
    names = [f"Chunk{i:02d}" for i in range(len(chunks))]
    (BOUNDS / "CombinedImageData.lean").write_text(ASSEMBLY.format(
        module=MODULE,
        imports="\n".join(f"import {MODULE}.CombinedImageData.{name}" for name in names),
        namespace=NAMESPACE, count=len(certs), rest=len(uncovered),
        profiles=profile_list(covered, 2), uncovered=profile_list(uncovered, 2),
        chunks=join_wrapped([f"combinedImage{name}" for name in names], " ++", 2),
        profile_lemmas=join_wrapped([f"combinedImage{name}_profiles" for name in names], ",", 4),
        checks=join_wrapped([f"combinedImage{name}_check" for name in names], ",", 4)))
    print(f"wrote {len(certs)} certificates in {len(chunks)} modules")
    fulldir = BOUNDS / "FullImageData"
    fulldir.mkdir(exist_ok=True)
    for old in fulldir.glob("Chunk*.lean"):
        old.unlink()
    first = 0
    for index, chunk in enumerate(full_chunks):
        (fulldir / f"Chunk{index:02d}.lean").write_text(FULL_CHUNK.format(
            module=MODULE, namespace=NAMESPACE, index=index, total=len(full_chunks), first=first,
            last=first + len(chunk) - 1, body=body(chunk),
            profiles=profile_list([r[0][:3] for r in chunk], 6)))
        first += len(chunk)
    names = [f"Chunk{i:02d}" for i in range(len(full_chunks))]
    (BOUNDS / "FullImageData.lean").write_text(FULL_ASSEMBLY.format(
        module=MODULE,
        imports="\n".join(f"import {MODULE}.FullImageData.{name}" for name in names),
        namespace=NAMESPACE, count=len(full_certs),
        chunks=join_wrapped([f"fullImage{name}" for name in names], " ++", 2),
        profile_lemmas=join_wrapped([f"fullImage{name}_profiles" for name in names], ",", 4),
        checks=join_wrapped([f"fullImage{name}_check" for name in names], ",", 4)))
    print(f"wrote {len(full_certs)} certificates with full pair bounds in {len(full_chunks)} modules")


if __name__ == "__main__":
    main()
