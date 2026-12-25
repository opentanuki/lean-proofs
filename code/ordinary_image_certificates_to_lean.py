"""Generates the Lean certificates of the recurrence of restored images with ordinary pair bounds.

The strip profiles of the modified cores (see profile_checks_to_lean.py) are covered by a
recurrence of restored images whose pair bound is the largest of four lower bounds. The first of
them is the ordinary pair test with raw widths n_i and n_j, output widths f_i + a and f_j + b and
budget f_i (p_i - a) + f_j (p_j - b). This script evaluates, for every strip profile, the
recurrence that keeps only this bound and starts at the state (0, 0, 0) from the projected tangent
seed J(n, q) - prod n_i + prod f_i with J(n, q) = 1851. For each profile whose value exceeds
26 (37 - 2) + D(p) it records a certificate: the profile, the start state, the closure steps and
the path steps, encoded as in ProfileChecks/Certificate.lean (see
StripBounds/OrdinaryImageCheck.lean for the check).

Usage: python3 code/ordinary_image_certificates_to_lean.py [--out FILE]
"""
import argparse
import sys
from math import prod
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from profile_checks_to_lean import (JAC, N, NAMESPACE, Q, encode_strip, ordinary,  # noqa: E402
                                    strip_profiles, strips, threshold, wrap_list)

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "lean/OpenTanuki/Additivity/ExplicitPair/StripBounds/OrdinaryImageData.lean"


def ordinary_image_pair(p, i, j, a, b):
    f = tuple(n - r for n, r in zip(N, p))
    return ordinary(Q, N[i], N[j], f[i] + a, f[j] + b, f[i] * (p[i] - a) + f[j] * (p[j] - b))


def certify(p):
    """The certificate rows of profile p, or None if the recurrence does not exceed the
    threshold."""
    f = tuple(n - r for n, r in zip(N, p))
    nodes = tuple(tuple(range(r + 1)) for r in p)
    seed_value = max(0, JAC[N] + prod(f) - prod(N))
    value, start, closures, path = strips(
        nodes, lambda i, j, a, b: ordinary_image_pair(p, i, j, a, b),
        lambda w: seed_value if w == (0, 0, 0) else 0)
    if not value > threshold(p):
        return None
    assert start == (0, 0, 0) and seed_value > 0, p
    image = encode_strip(start, closures, path)
    return [[p[0], p[1], p[2]]] + list(image)


def cert_literal(rows):
    flat = "[" + ", ".join(wrap_list(row, 1000) for row in rows) + "]"
    if 4 + len(flat) + 1 <= 100:
        return flat
    return "[" + ",\n    ".join(wrap_list(row, 6) for row in rows) + "]"


def module(certs):
    profiles = [f"({r[0][0]}, {r[0][1]}, {r[0][2]})" for r in certs]
    profile_lines = wrap_list(profiles, 3)
    body = ",\n  ".join(cert_literal(rows) for rows in certs)
    return f"""import OpenTanuki.Additivity.ExplicitPair.StripBounds.OrdinaryImageCheck

/-!
# Strip bounds: certificates of the recurrence of restored images with ordinary pair bounds

For `{len(certs)}` of the `1020` strip profiles, the recurrence of restored images with ordinary pair
bounds alone, started from the projected tangent seed `1851 + ∏ f_i - ∏ n_i` at the state
`(0, 0, 0)`, exceeds `26 (37 - 2) + D(p)`. This module lists these profiles
(`ordinaryImageProfiles`) with one certificate for each, encoded as in
`StripBounds/OrdinaryImageCheck.lean`, and checks every certificate in the kernel. Hence the value
of the recurrence exceeds `26 (37 - 2) + D(p)` for every seed at least the projected tangent seed
(`threshold_lt_value_of_mem_ordinaryImageProfiles`).
-/

namespace {NAMESPACE}

/-- The strip profiles covered by the recurrence of restored images with ordinary pair bounds. -/
def ordinaryImageProfiles : List Profile :=
  {profile_lines}

/-- The certificates of the profiles of `ordinaryImageProfiles`, in the same order. -/
noncomputable def ordinaryImageCertificates : List (List (List ℕ)) :=
  [{body}]

/-- The certificates are those of the listed profiles, in order. -/
theorem ordinaryImageCertificates_profiles :
    ordinaryImageCertificates.map certProfile = ordinaryImageProfiles := by
  decide +kernel

/-- Every certificate is accepted. -/
theorem ordinaryImageCertificates_check :
    ordinaryImageCertificates.all checkOrdinaryImage = true := by
  decide +kernel

/-- The listed profiles are strip profiles. -/
theorem ordinaryImageProfiles_subset : ∀ p ∈ ordinaryImageProfiles, p ∈ stripProfiles := by
  decide +kernel

/-- For every listed profile `p`, the recurrence of restored images with ordinary pair bounds and
a seed at least `1851 + ∏ f_i - ∏ n_i` has value greater than `26 (37 - 2) + D(p)`. -/
theorem threshold_lt_value_of_mem_ordinaryImageProfiles {{p : Profile}}
    (hp : p ∈ ordinaryImageProfiles) {{v₀ : ℕ}} (hv₀ : tangentSeed p ≤ v₀) :
    threshold p < (ordinaryImageSystem p v₀).value := by
  rw [← ordinaryImageCertificates_profiles] at hp
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hp
  exact checkOrdinaryImage_sound (List.all_eq_true.1 ordinaryImageCertificates_check c hc) hv₀

end {NAMESPACE}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--out", type=Path, default=OUT, help="the Lean module to write")
    args = parser.parse_args()
    profiles = strip_profiles()
    assert len(profiles) == 1020
    certs = [c for c in (certify(p) for p in profiles) if c is not None]
    args.out.write_text(module(certs))
    print(f"wrote {len(certs)} certificates to {args.out}")


if __name__ == "__main__":
    main()
