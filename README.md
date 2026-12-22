# Open TANUKI Machine Proofs

[Open TANUKI](https://opentanuki.com/) is a catalogue of the complexity of multilinear and
polynomial maps. This repository holds machine-checked proofs of its results in
[Lean](https://lean-lang.org/), together with the shared library that the proofs build on. The
library, `OpenTanuki` in `lean/`, defines coordinate tensors, tensor rank, border rank, Waring
rank, and the rank of bilinear maps and algebras. It also defines the standard tensors of the
catalogue, the exponent of matrix multiplication, and models of arithmetic complexity, including straight-line programs and dyadic
circuits. Its lemmas cover the common methods for bounds: restrictions, direct sums, Kronecker
products, degenerations, flattenings, Koszul flattenings, catalecticants, and the substitution
method.

Each result has its own directory `results/<Object>/<Result>/`. It holds the Lean files of the
proof and a `result.yml` that names the catalogue result and the theorems that state it. The
library `Results` imports every result through `results/Results.lean`, and the library `Tests`
applies the framework's certificates to concrete tensors through `tests/Tests.lean`. The script
`code/check_lean.py` builds the three libraries and checks that every declaration depends only on
the standard axioms. With `--replay` it also replays the proofs in Lean's kernel checker. The proofs
use Lean 4.35.0 and Mathlib v4.35.0.

## Results

No results are formalized yet.

## Licensing

Open TANUKI uses two licenses.

- **[Creative Commons Attribution 4.0 International (CC BY 4.0)](LICENSE-CONTENT)** covers original prose and mathematical content, including this README, the result records, and the documentation comments in the Lean files, to the extent protected by copyright or database rights.
- **[MIT](LICENSE)** covers the technical implementation, including the Lean definitions, statements, and proofs, the tools, and the configuration.

In files that combine both, the prose and mathematical content remain under CC BY 4.0 and the code remains under MIT. For example, the documentation comments in a Lean file use CC BY 4.0, while its definitions and proofs use MIT.

When reusing CC BY 4.0 material, credit Open TANUKI and the identified creators, retain supplied notices, link to the [source](https://opentanuki.com/) and [license](https://creativecommons.org/licenses/by/4.0/), and indicate any changes. Third-party materials, including Mathlib, retain their own licenses and attribution requirements.
