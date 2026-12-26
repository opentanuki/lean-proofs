# Instructions for automated contributors

This repository holds the Lean proofs of the Open TANUKI catalogue: the shared
library `OpenTanuki` in `lean/`, the catalogue's definitions in `definitions/`,
one directory per result in `results/`, the certificate tests in `tests/`, and
the generated circuit proofs in `circuits/`. Read [README.md](README.md) and the
docstrings of the modules you use before writing Lean.

## How contributions arrive

A new result reaches this repository through the maintainers' tooling, which
checks a single staged module on its own before it allocates the result's
identifier. The tooling then places the module at `results/<Object>/<Result>/`
with its `result.yml`, registers it, builds it, and audits its axioms. Hand your
module to that tooling rather than placing files here yourself, and leave
commits, pushes, and every other change to the Git history to the maintainers.

## What may and may not change

The rules below govern contributions made through the maintainers' submission
tooling. The maintainers themselves change the framework, the definitions, the
build configuration, the generators, and the root import files, so these rules
describe what a contribution may touch, not what the repository never changes.

- A contribution adds exactly one result directory, written by the tooling.
  Helper lemmas belong in the result's own module, inside its namespace.
- Never edit `lean/`, `definitions/`, `tests/`, `templates/`, `code/`,
  `lakefile.toml`, `lake-manifest.json`, or `lean-toolchain`. The framework and
  the definitions are imported by thousands of modules, so an edit forces a long
  rebuild for everyone, and a changed definition changes the meaning of every
  result stated about it.
- Never edit the root import files `lean/OpenTanuki.lean`,
  `results/Results.lean`, `tests/Tests.lean`, or `circuits/Circuits.lean`; the
  tooling registers new modules under a lock.
- Never hand-edit a generated file, such as a module in `circuits/Circuits/` or
  a certificate module that names its generator in its docstring. Change the
  input and rerun the generator instead.
- State every result about the catalogue's Lean definition of its map, imported
  from `definitions/`, so that the theorem is about the same object as the
  record. Never restate the map with a definition of your own.

## Proof rules

Every theorem must be complete and depend only on the axioms `propext`,
`Classical.choice`, and `Quot.sound`. Do not use `sorry`, `admit`,
`native_decide`, `axiom`, or `implemented_by`, and do not weaken a statement so
that it no longer says what the result claims. Finite checks use `decide` or
`decide +kernel`, which the kernel verifies.

## Build limits

Lean builds are heavy, and several run at once on shared machines. Every build
runs through the maintainers' capped build wrapper, which allows at most six
builds at a time, each with two Lean threads and an address-space limit of 10 GB
per process. Never run `lake update` or `lake clean`, and never delete anything
under `.lake`, since that discards hours of compiled modules. The full check of
the repository, which the maintainers run when no other build is running, is

```sh
python3 code/check_lean.py --jobs 1 --memory 14
```

and it builds every library and audits the axioms of every theorem that a
`result.yml` names.

## Writing in docstrings

Docstrings are public mathematics. State each theorem in words in
medium-length sentences, define notation before use, use the Oxford comma, and
cite only published sources. A result with no public source is an original
result of the catalogue, stated by its mathematics alone, with no mention of
private notes, drafts, or unpublished work.
