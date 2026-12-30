# Open TANUKI Machine Proofs

This repository holds the Lean proofs of Open TANUKI, an open database for
algebraic complexity theory and arithmetic algorithms. Most results on the Open
TANUKI website are proved here in [Lean](https://lean-lang.org/), together with
the Lean definitions of the objects and maps, generated proofs that circuits
compute their maps, and bounds on the floating-point error of kernels.

For the full picture of Open TANUKI, see the [main
repository](https://github.com/opentanuki/opentanuki), the
[database](https://github.com/opentanuki/database), and the
[API](https://github.com/opentanuki/api).

## Overview

The shared library `OpenTanuki` defines coordinate tensors, tensor rank, border
rank, Waring rank, and the rank of bilinear maps and algebras, together with the
standard tensors of Open TANUKI, the exponent of matrix multiplication, and
models of arithmetic complexity such as straight-line programs and dyadic
circuits. Its lemmas cover the common methods for bounds: restrictions, direct
sums, Kronecker products, degenerations, flattenings, Koszul flattenings,
catalecticants, and the substitution method.

Each result has its own directory `results/<Object>/<Result>/`, which holds the
Lean files of the proof and a `result.yml` that names the result in the database
and the theorems that state it. The script `code/check_lean.py` builds the
libraries and checks that every declaration depends only on the standard axioms
`propext`, `Classical.choice`, and `Quot.sound`, and with `--replay` it also
replays the proofs in Lean's kernel checker. A full build needs a lot of memory,
so `--jobs` and `--memory` bound the Lean processes:

```sh
python code/check_lean.py --jobs 4 --memory 10
```

The proofs use Lean 4.35.0 and Mathlib v4.35.0.

## Repository layout

- `lean/` holds the shared library `OpenTanuki`.
- `definitions/` holds the library `Catalogue`, the Lean definitions of the
  objects and maps of Open TANUKI, and `catalogue.yml` names the declarations of
  each record.
- `results/` holds the library `Results`, one directory per result, and
  `templates/result/` is the starting point for a new one.
- `circuits/` holds the library `Circuits`, the generated proofs that the
  circuits of the database compute their maps.
- `accuracy/` holds the library `Accuracy`, which bounds the floating-point
  error of kernels that evaluate circuits.
- `tests/` holds the library `Tests`, which applies the framework's certificates
  to concrete tensors.
- `code/` holds the scripts that generate and check the libraries.

## Licensing

Open TANUKI uses two licenses.

- **[Creative Commons Attribution 4.0 International (CC BY 4.0)](LICENSE-CONTENT)** covers original prose and mathematical content, including this README, the result records, and the documentation comments in the Lean files, to the extent protected by copyright or database rights.
- **[MIT](LICENSE)** covers the technical implementation, including the Lean definitions, statements, and proofs, the tools, and the configuration.

In files that combine both, the prose and mathematical content remain under CC BY 4.0 and the code remains under MIT. For example, the documentation comments in a Lean file use CC BY 4.0, while its definitions and proofs use MIT.

When reusing CC BY 4.0 material, credit Open TANUKI and the identified creators, retain supplied notices, link to the [source](https://opentanuki.com/) and [license](https://creativecommons.org/licenses/by/4.0/), and indicate any changes. Third-party materials, including Mathlib, retain their own licenses and attribution requirements.
