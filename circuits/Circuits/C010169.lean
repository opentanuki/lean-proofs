import Catalogue.Maps.DiscreteSineTransformIV
import Circuits.Support.Algebraic

/-! The circuit C010169 (Discrete sine transform of type IV with zero products for n = 8) computes
the map M001270 (Discrete sine transform of type IV) over the real numbers at n = 8. The definition
`program` transcribes the circuit file
`circuits/discrete-sine-transform-iv-0-products-n8-2/discrete-sine-transform-iv-0-products-n8-2.txt`
of the catalogue database line by line, and it gives the algebraic constants their real values
`theta := Real.cos (Real.pi / 32)`,
`k0 := -22 * theta + 952 * theta * theta * theta - 9632 * theta * theta * theta * theta * theta + 40960 * theta * theta * theta * theta * theta * theta * theta - 89600 * theta * theta * theta * theta * theta * theta * theta * theta * theta + 106496 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta - 65536 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta + 16384 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta`,
`k1 := -20 * theta + 952 * theta * theta * theta - 9632 * theta * theta * theta * theta * theta + 40960 * theta * theta * theta * theta * theta * theta * theta - 89600 * theta * theta * theta * theta * theta * theta * theta * theta * theta + 106496 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta - 65536 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta + 16384 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta`,
`k2 := -22 * theta + 568 * theta * theta * theta - 4128 * theta * theta * theta * theta * theta + 12800 * theta * theta * theta * theta * theta * theta * theta - 19456 * theta * theta * theta * theta * theta * theta * theta * theta * theta + 14336 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta - 4096 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta`,
`k3 := -46 * theta + 1104 * theta * theta * theta - 9888 * theta * theta * theta * theta * theta + 41088 * theta * theta * theta * theta * theta * theta * theta - 89600 * theta * theta * theta * theta * theta * theta * theta * theta * theta + 106496 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta - 65536 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta + 16384 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta`,
`k4 := 32 * theta - 992 * theta * theta * theta + 9664 * theta * theta * theta * theta * theta - 40960 * theta * theta * theta * theta * theta * theta * theta + 89600 * theta * theta * theta * theta * theta * theta * theta * theta * theta - 106496 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta + 65536 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta - 16384 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta`,
`k5 := -32 * theta + 608 * theta * theta * theta - 4160 * theta * theta * theta * theta * theta + 12800 * theta * theta * theta * theta * theta * theta * theta - 19456 * theta * theta * theta * theta * theta * theta * theta * theta * theta + 14336 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta - 4096 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta`,
`k6 := 32 * theta - 928 * theta * theta * theta + 8960 * theta * theta * theta * theta * theta - 38784 * theta * theta * theta * theta * theta * theta * theta + 87040 * theta * theta * theta * theta * theta * theta * theta * theta * theta - 105472 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta + 65536 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta - 16384 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta`,
`k7 := 192 * theta * theta * theta - 2368 * theta * theta * theta * theta * theta + 9344 * theta * theta * theta * theta * theta * theta * theta - 16384 * theta * theta * theta * theta * theta * theta * theta * theta * theta + 13312 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta - 4096 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta`,
`k8 := -16 * theta + 368 * theta * theta * theta - 2912 * theta * theta * theta * theta * theta + 9984 * theta * theta * theta * theta * theta * theta * theta - 16640 * theta * theta * theta * theta * theta * theta * theta * theta * theta + 13312 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta - 4096 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta`,
`k9 := 10 * theta + 24 * theta * theta * theta - 2208 * theta * theta * theta * theta * theta + 16512 * theta * theta * theta * theta * theta * theta * theta - 51200 * theta * theta * theta * theta * theta * theta * theta * theta * theta + 77824 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta - 57344 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta + 16384 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta`,
`k10 := 40 * theta - 1096 * theta * theta * theta + 9888 * theta * theta * theta * theta * theta - 41088 * theta * theta * theta * theta * theta * theta * theta + 89600 * theta * theta * theta * theta * theta * theta * theta * theta * theta - 106496 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta + 65536 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta - 16384 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta`,
`k11 := 26 * theta - 600 * theta * theta * theta + 4160 * theta * theta * theta * theta * theta - 12800 * theta * theta * theta * theta * theta * theta * theta + 19456 * theta * theta * theta * theta * theta * theta * theta * theta * theta - 14336 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta + 4096 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta`,
`k12 := 6 * theta + 224 * theta * theta * theta - 3808 * theta * theta * theta * theta * theta + 20992 * theta * theta * theta * theta * theta * theta * theta - 56320 * theta * theta * theta * theta * theta * theta * theta * theta * theta + 79872 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta - 57344 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta + 16384 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta`,
`k13 := -12 * theta + 464 * theta * theta * theta - 4672 * theta * theta * theta * theta * theta + 22144 * theta * theta * theta * theta * theta * theta * theta - 56832 * theta * theta * theta * theta * theta * theta * theta * theta * theta + 79872 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta - 57344 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta + 16384 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta`,
`k14 := 4 * theta - 160 * theta * theta * theta + 1696 * theta * theta * theta * theta * theta - 7168 * theta * theta * theta * theta * theta * theta * theta + 13824 * theta * theta * theta * theta * theta * theta * theta * theta * theta - 12288 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta + 4096 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta`,
`k15 := -4 * theta + 200 * theta * theta * theta - 3136 * theta * theta * theta * theta * theta + 18816 * theta * theta * theta * theta * theta * theta * theta - 53760 * theta * theta * theta * theta * theta * theta * theta * theta * theta + 78848 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta - 57344 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta + 16384 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta`,
`k16 := -8 * theta + 296 * theta * theta * theta - 2592 * theta * theta * theta * theta * theta + 9472 * theta * theta * theta * theta * theta * theta * theta - 16384 * theta * theta * theta * theta * theta * theta * theta * theta * theta + 13312 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta - 4096 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta`,
`k17 := 10 * theta - 360 * theta * theta * theta + 2912 * theta * theta * theta * theta * theta - 9984 * theta * theta * theta * theta * theta * theta * theta + 16640 * theta * theta * theta * theta * theta * theta * theta * theta * theta - 13312 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta + 4096 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta`,
`k18 := -6 * theta + 488 * theta * theta * theta - 5920 * theta * theta * theta * theta * theta + 28736 * theta * theta * theta * theta * theta * theta * theta - 70400 * theta * theta * theta * theta * theta * theta * theta * theta * theta + 92160 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta - 61440 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta + 16384 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta`,
`k19 := 10 * theta - 72 * theta * theta * theta + 128 * theta * theta * theta * theta * theta - 64 * theta * theta * theta * theta * theta * theta * theta`,
`k20 := 2 * theta - 16 * theta * theta * theta + 16 * theta * theta * theta * theta * theta`,
`k21 := -20 * theta + 664 * theta * theta * theta - 6848 * theta * theta * theta * theta * theta + 31040 * theta * theta * theta * theta * theta * theta * theta - 72960 * theta * theta * theta * theta * theta * theta * theta * theta * theta + 93184 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta - 61440 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta + 16384 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta`,
`k22 := -22 * theta + 728 * theta * theta * theta - 7168 * theta * theta * theta * theta * theta + 31552 * theta * theta * theta * theta * theta * theta * theta - 73216 * theta * theta * theta * theta * theta * theta * theta * theta * theta + 93184 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta - 61440 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta + 16384 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta`,
`k23 := -14 * theta + 224 * theta * theta * theta - 1232 * theta * theta * theta * theta * theta + 2816 * theta * theta * theta * theta * theta * theta * theta - 2816 * theta * theta * theta * theta * theta * theta * theta * theta * theta + 1024 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta`,
`k24 := -18 * theta + 564 * theta * theta * theta - 6048 * theta * theta * theta * theta * theta + 28800 * theta * theta * theta * theta * theta * theta * theta - 70400 * theta * theta * theta * theta * theta * theta * theta * theta * theta + 92160 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta - 61440 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta + 16384 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta`,
`k25 := 4 * theta - 52 * theta * theta * theta + 112 * theta * theta * theta * theta * theta - 64 * theta * theta * theta * theta * theta * theta * theta`,
`k26 := Real.cos (3 * Real.pi / 32)`. The theorem `correct` compares its outputs with
`discreteSineTransformIV 8`, the catalogue's Lean definition of the map. The proof writes the
coefficients of the map and the constants as polynomials in one cosine with the lemmas of
`Circuits.Support.Algebraic`, and it closes each output with `linear_combination`, whose
coefficients the script computes.

This file is generated by `code/circuit_to_lean.py` from the circuit file: change the circuit file
and rerun the script rather than editing this file. -/

namespace Circuits.C010169

open Catalogue

-- a constant that only defines later constants stays, as the circuit file declares it
set_option linter.unusedVariables false in
/-- The straight-line program of the circuit over the real numbers. The inputs `x0`, `x1`, `x2`, ...
are the entries of `x`, each algebraic constant holds its real value, and each further `let` is one
line of the circuit file. The result lists the outputs in order. -/
noncomputable def program (x : Fin 8 → ℝ) : Fin 8 → ℝ :=
  let x0 := x 0
  let x1 := x 1
  let x2 := x 2
  let x3 := x 3
  let x4 := x 4
  let x5 := x 5
  let x6 := x 6
  let x7 := x 7
  let theta : ℝ := Real.cos (Real.pi / 32)
  let k0 : ℝ := -22 * theta + 952 * theta * theta * theta -
    9632 * theta * theta * theta * theta * theta +
    40960 * theta * theta * theta * theta * theta * theta * theta -
    89600 * theta * theta * theta * theta * theta * theta * theta * theta * theta +
    106496 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta -
    65536 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta +
    16384 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta
  let k1 : ℝ := -20 * theta + 952 * theta * theta * theta -
    9632 * theta * theta * theta * theta * theta +
    40960 * theta * theta * theta * theta * theta * theta * theta -
    89600 * theta * theta * theta * theta * theta * theta * theta * theta * theta +
    106496 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta -
    65536 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta +
    16384 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta
  let k2 : ℝ := -22 * theta + 568 * theta * theta * theta -
    4128 * theta * theta * theta * theta * theta +
    12800 * theta * theta * theta * theta * theta * theta * theta -
    19456 * theta * theta * theta * theta * theta * theta * theta * theta * theta +
    14336 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta -
    4096 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta
  let k3 : ℝ := -46 * theta + 1104 * theta * theta * theta -
    9888 * theta * theta * theta * theta * theta +
    41088 * theta * theta * theta * theta * theta * theta * theta -
    89600 * theta * theta * theta * theta * theta * theta * theta * theta * theta +
    106496 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta -
    65536 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta +
    16384 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta
  let k4 : ℝ := 32 * theta - 992 * theta * theta * theta +
    9664 * theta * theta * theta * theta * theta -
    40960 * theta * theta * theta * theta * theta * theta * theta +
    89600 * theta * theta * theta * theta * theta * theta * theta * theta * theta -
    106496 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta +
    65536 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta -
    16384 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta
  let k5 : ℝ := -32 * theta + 608 * theta * theta * theta -
    4160 * theta * theta * theta * theta * theta +
    12800 * theta * theta * theta * theta * theta * theta * theta -
    19456 * theta * theta * theta * theta * theta * theta * theta * theta * theta +
    14336 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta -
    4096 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta
  let k6 : ℝ := 32 * theta - 928 * theta * theta * theta +
    8960 * theta * theta * theta * theta * theta -
    38784 * theta * theta * theta * theta * theta * theta * theta +
    87040 * theta * theta * theta * theta * theta * theta * theta * theta * theta -
    105472 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta +
    65536 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta -
    16384 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta
  let k7 : ℝ := 192 * theta * theta * theta - 2368 * theta * theta * theta * theta * theta +
    9344 * theta * theta * theta * theta * theta * theta * theta -
    16384 * theta * theta * theta * theta * theta * theta * theta * theta * theta +
    13312 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta -
    4096 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta
  let k8 : ℝ := -16 * theta + 368 * theta * theta * theta -
    2912 * theta * theta * theta * theta * theta +
    9984 * theta * theta * theta * theta * theta * theta * theta -
    16640 * theta * theta * theta * theta * theta * theta * theta * theta * theta +
    13312 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta -
    4096 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta
  let k9 : ℝ := 10 * theta + 24 * theta * theta * theta -
    2208 * theta * theta * theta * theta * theta +
    16512 * theta * theta * theta * theta * theta * theta * theta -
    51200 * theta * theta * theta * theta * theta * theta * theta * theta * theta +
    77824 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta -
    57344 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta +
    16384 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta
  let k10 : ℝ := 40 * theta - 1096 * theta * theta * theta +
    9888 * theta * theta * theta * theta * theta -
    41088 * theta * theta * theta * theta * theta * theta * theta +
    89600 * theta * theta * theta * theta * theta * theta * theta * theta * theta -
    106496 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta +
    65536 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta -
    16384 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta
  let k11 : ℝ := 26 * theta - 600 * theta * theta * theta +
    4160 * theta * theta * theta * theta * theta -
    12800 * theta * theta * theta * theta * theta * theta * theta +
    19456 * theta * theta * theta * theta * theta * theta * theta * theta * theta -
    14336 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta +
    4096 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta
  let k12 : ℝ := 6 * theta + 224 * theta * theta * theta -
    3808 * theta * theta * theta * theta * theta +
    20992 * theta * theta * theta * theta * theta * theta * theta -
    56320 * theta * theta * theta * theta * theta * theta * theta * theta * theta +
    79872 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta -
    57344 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta +
    16384 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta
  let k13 : ℝ := -12 * theta + 464 * theta * theta * theta -
    4672 * theta * theta * theta * theta * theta +
    22144 * theta * theta * theta * theta * theta * theta * theta -
    56832 * theta * theta * theta * theta * theta * theta * theta * theta * theta +
    79872 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta -
    57344 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta +
    16384 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta
  let k14 : ℝ := 4 * theta - 160 * theta * theta * theta +
    1696 * theta * theta * theta * theta * theta -
    7168 * theta * theta * theta * theta * theta * theta * theta +
    13824 * theta * theta * theta * theta * theta * theta * theta * theta * theta -
    12288 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta +
    4096 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta
  let k15 : ℝ := -4 * theta + 200 * theta * theta * theta -
    3136 * theta * theta * theta * theta * theta +
    18816 * theta * theta * theta * theta * theta * theta * theta -
    53760 * theta * theta * theta * theta * theta * theta * theta * theta * theta +
    78848 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta -
    57344 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta +
    16384 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta
  let k16 : ℝ := -8 * theta + 296 * theta * theta * theta -
    2592 * theta * theta * theta * theta * theta +
    9472 * theta * theta * theta * theta * theta * theta * theta -
    16384 * theta * theta * theta * theta * theta * theta * theta * theta * theta +
    13312 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta -
    4096 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta
  let k17 : ℝ := 10 * theta - 360 * theta * theta * theta +
    2912 * theta * theta * theta * theta * theta -
    9984 * theta * theta * theta * theta * theta * theta * theta +
    16640 * theta * theta * theta * theta * theta * theta * theta * theta * theta -
    13312 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta +
    4096 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta
  let k18 : ℝ := -6 * theta + 488 * theta * theta * theta -
    5920 * theta * theta * theta * theta * theta +
    28736 * theta * theta * theta * theta * theta * theta * theta -
    70400 * theta * theta * theta * theta * theta * theta * theta * theta * theta +
    92160 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta -
    61440 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta +
    16384 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta
  let k19 : ℝ := 10 * theta - 72 * theta * theta * theta +
    128 * theta * theta * theta * theta * theta -
    64 * theta * theta * theta * theta * theta * theta * theta
  let k20 : ℝ := 2 * theta - 16 * theta * theta * theta + 16 * theta * theta * theta * theta * theta
  let k21 : ℝ := -20 * theta + 664 * theta * theta * theta -
    6848 * theta * theta * theta * theta * theta +
    31040 * theta * theta * theta * theta * theta * theta * theta -
    72960 * theta * theta * theta * theta * theta * theta * theta * theta * theta +
    93184 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta -
    61440 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta +
    16384 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta
  let k22 : ℝ := -22 * theta + 728 * theta * theta * theta -
    7168 * theta * theta * theta * theta * theta +
    31552 * theta * theta * theta * theta * theta * theta * theta -
    73216 * theta * theta * theta * theta * theta * theta * theta * theta * theta +
    93184 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta -
    61440 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta +
    16384 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta
  let k23 : ℝ := -14 * theta + 224 * theta * theta * theta -
    1232 * theta * theta * theta * theta * theta +
    2816 * theta * theta * theta * theta * theta * theta * theta -
    2816 * theta * theta * theta * theta * theta * theta * theta * theta * theta +
    1024 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta
  let k24 : ℝ := -18 * theta + 564 * theta * theta * theta -
    6048 * theta * theta * theta * theta * theta +
    28800 * theta * theta * theta * theta * theta * theta * theta -
    70400 * theta * theta * theta * theta * theta * theta * theta * theta * theta +
    92160 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta -
    61440 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta +
    16384 * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta * theta
  let k25 : ℝ := 4 * theta - 52 * theta * theta * theta +
    112 * theta * theta * theta * theta * theta -
    64 * theta * theta * theta * theta * theta * theta * theta
  let k26 : ℝ := Real.cos (3 * Real.pi / 32)
  let w0 := x3 + x4
  let w1 := x1 + x6
  let w2 := x5 - x2
  let w3 := x7 - x0
  let w4 := x2 + x1
  let w5 := x3 - x0
  let w6 := x2 - x0
  let w7 := x3 + x1
  let w8 := w5 + w4
  let w9 := x5 - x6
  let w10 := x7 + x4
  let w11 := x7 - x5
  let w12 := x4 + x6
  let w13 := w10 - w9
  let w14 := w2 - w1
  let w15 := w3 + w0
  let w16 := w3 - w2
  let w17 := w0 + w1
  let w18 := w15 - w14
  let w19 := k0 * x2
  let w20 := k1 * x0
  let w21 := k2 * w6
  let w22 := k3 * x1
  let w23 := k4 * x3
  let w24 := k5 * w7
  let w25 := k6 * w4
  let w26 := k7 * w5
  let w27 := k8 * w8
  let w28 := k9 * x5
  let w29 := k10 * x7
  let w30 := k11 * w11
  let w31 := k12 * x6
  let w32 := k13 * x4
  let w33 := k14 * w12
  let w34 := k15 * w9
  let w35 := k16 * w10
  let w36 := k17 * w13
  let w37 := k18 * w2
  let w38 := k19 * w3
  let w39 := k20 * w16
  let w40 := k21 * w1
  let w41 := k22 * w0
  let w42 := k23 * w17
  let w43 := k24 * w14
  let w44 := k25 * w15
  let w45 := k26 * w18
  let w46 := w20 + w21
  let w47 := w19 - w21
  let w48 := w23 + w24
  let w49 := w22 - w24
  let w50 := w27 - w26
  let w51 := w25 + w27
  let w52 := w50 - w48
  let w53 := w49 + w51
  let w54 := w50 - w46
  let w55 := w47 + w51
  let w56 := w29 - w30
  let w57 := w28 + w30
  let w58 := w32 - w33
  let w59 := w31 - w33
  let w60 := w35 + w36
  let w61 := w34 + w36
  let w62 := w58 + w60
  let w63 := w59 + w61
  let w64 := w56 + w60
  let w65 := w61 - w57
  let w66 := w39 - w38
  let w67 := w37 + w39
  let w68 := w42 - w41
  let w69 := w42 - w40
  let w70 := w44 - w45
  let w71 := w43 + w45
  let w72 := w68 + w70
  let w73 := w69 - w71
  let w74 := w66 + w70
  let w75 := w67 - w71
  let w76 := w52 + w72
  let w77 := w53 + w73
  let w78 := w55 + w75
  let w79 := w54 + w74
  let w80 := w62 + w72
  let w81 := w63 + w73
  let w82 := w65 + w75
  let w83 := w64 + w74
  let w84 := -w79
  let w85 := -w82
  ![w84, w77, w78, w76, w80, w85, w81, w83]

-- one list of simp arguments serves every output, and not every output needs all of them
set_option linter.unusedSimpArgs false in
-- `ring_nf` closes an output whose two sides agree once their angles take one form
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- Let `x` in `Fin 8 → ℝ` be a real sequence of length 8. Then output `k` of `program x` is
coordinate `k` of `discreteSineTransformIV 8` at `x`. -/
theorem correct (x : Fin 8 → ℝ) (k : Fin 8) :
    program x k = discreteSineTransformIV 8 x k := by
  have a2 : Real.cos (2 * (Real.pi / 32)) = 2 * Real.cos (Real.pi / 32) ^ 2 -
      1 := Real.cos_two_mul (Real.pi / 32)
  have a3 : Real.cos (3 * (Real.pi / 32)) = 4 * Real.cos (Real.pi / 32) ^ 3 -
      3 * Real.cos (Real.pi / 32) := by
      rw [Circuits.Algebraic.cos_three_term (θ := (Real.pi / 32)) (x := Real.pi / 32)
        (y := 2 * (Real.pi / 32)) (z := 3 * (Real.pi / 32)) (by ring) (by ring),
        a2]
      ring
  have a4 : Real.cos (4 * (Real.pi / 32)) = 8 * Real.cos (Real.pi / 32) ^ 4 -
      8 * Real.cos (Real.pi / 32) ^ 2 + 1 := by
      rw [Circuits.Algebraic.cos_three_term (θ := (Real.pi / 32)) (x := 2 * (Real.pi / 32))
        (y := 3 * (Real.pi / 32)) (z := 4 * (Real.pi / 32)) (by ring) (by ring),
        a3, a2]
      ring
  have a5 : Real.cos (5 * (Real.pi / 32)) = 16 * Real.cos (Real.pi / 32) ^ 5 -
      20 * Real.cos (Real.pi / 32) ^ 3 + 5 * Real.cos (Real.pi / 32) := by
      rw [Circuits.Algebraic.cos_three_term (θ := (Real.pi / 32)) (x := 3 * (Real.pi / 32))
        (y := 4 * (Real.pi / 32)) (z := 5 * (Real.pi / 32)) (by ring) (by ring),
        a4, a3]
      ring
  have a6 : Real.cos (6 * (Real.pi / 32)) = 32 * Real.cos (Real.pi / 32) ^ 6 -
      48 * Real.cos (Real.pi / 32) ^ 4 + 18 * Real.cos (Real.pi / 32) ^ 2 - 1 := by
      rw [Circuits.Algebraic.cos_three_term (θ := (Real.pi / 32)) (x := 4 * (Real.pi / 32))
        (y := 5 * (Real.pi / 32)) (z := 6 * (Real.pi / 32)) (by ring) (by ring),
        a5, a4]
      ring
  have a7 : Real.cos (7 * (Real.pi / 32)) = 64 * Real.cos (Real.pi / 32) ^ 7 -
      112 * Real.cos (Real.pi / 32) ^ 5 + 56 * Real.cos (Real.pi / 32) ^ 3 -
      7 * Real.cos (Real.pi / 32) := by
      rw [Circuits.Algebraic.cos_three_term (θ := (Real.pi / 32)) (x := 5 * (Real.pi / 32))
        (y := 6 * (Real.pi / 32)) (z := 7 * (Real.pi / 32)) (by ring) (by ring),
        a6, a5]
      ring
  have a8 : Real.cos (8 * (Real.pi / 32)) = 128 * Real.cos (Real.pi / 32) ^ 8 -
      256 * Real.cos (Real.pi / 32) ^ 6 + 160 * Real.cos (Real.pi / 32) ^ 4 -
      32 * Real.cos (Real.pi / 32) ^ 2 + 1 := by
      rw [Circuits.Algebraic.cos_three_term (θ := (Real.pi / 32)) (x := 6 * (Real.pi / 32))
        (y := 7 * (Real.pi / 32)) (z := 8 * (Real.pi / 32)) (by ring) (by ring),
        a7, a6]
      ring
  have a9 : Real.cos (9 * (Real.pi / 32)) = 256 * Real.cos (Real.pi / 32) ^ 9 -
      576 * Real.cos (Real.pi / 32) ^ 7 + 432 * Real.cos (Real.pi / 32) ^ 5 -
      120 * Real.cos (Real.pi / 32) ^ 3 + 9 * Real.cos (Real.pi / 32) := by
      rw [Circuits.Algebraic.cos_three_term (θ := (Real.pi / 32)) (x := 7 * (Real.pi / 32))
        (y := 8 * (Real.pi / 32)) (z := 9 * (Real.pi / 32)) (by ring) (by ring),
        a8, a7]
      ring
  have a10 : Real.cos (10 * (Real.pi / 32)) = 512 * Real.cos (Real.pi / 32) ^ 10 -
      1280 * Real.cos (Real.pi / 32) ^ 8 + 1120 * Real.cos (Real.pi / 32) ^ 6 -
      400 * Real.cos (Real.pi / 32) ^ 4 + 50 * Real.cos (Real.pi / 32) ^ 2 - 1 := by
      rw [Circuits.Algebraic.cos_three_term (θ := (Real.pi / 32)) (x := 8 * (Real.pi / 32))
        (y := 9 * (Real.pi / 32)) (z := 10 * (Real.pi / 32)) (by ring) (by ring),
        a9, a8]
      ring
  have a11 : Real.cos (11 * (Real.pi / 32)) = 1024 * Real.cos (Real.pi / 32) ^ 11 -
      2816 * Real.cos (Real.pi / 32) ^ 9 + 2816 * Real.cos (Real.pi / 32) ^ 7 -
      1232 * Real.cos (Real.pi / 32) ^ 5 + 220 * Real.cos (Real.pi / 32) ^ 3 -
      11 * Real.cos (Real.pi / 32) := by
      rw [Circuits.Algebraic.cos_three_term (θ := (Real.pi / 32)) (x := 9 * (Real.pi / 32))
        (y := 10 * (Real.pi / 32)) (z := 11 * (Real.pi / 32)) (by ring) (by ring),
        a10, a9]
      ring
  have a12 : Real.cos (12 * (Real.pi / 32)) = 2048 * Real.cos (Real.pi / 32) ^ 12 -
      6144 * Real.cos (Real.pi / 32) ^ 10 + 6912 * Real.cos (Real.pi / 32) ^ 8 -
      3584 * Real.cos (Real.pi / 32) ^ 6 + 840 * Real.cos (Real.pi / 32) ^ 4 -
      72 * Real.cos (Real.pi / 32) ^ 2 + 1 := by
      rw [Circuits.Algebraic.cos_three_term (θ := (Real.pi / 32)) (x := 10 * (Real.pi / 32))
        (y := 11 * (Real.pi / 32)) (z := 12 * (Real.pi / 32)) (by ring) (by ring),
        a11, a10]
      ring
  have a13 : Real.cos (13 * (Real.pi / 32)) = 4096 * Real.cos (Real.pi / 32) ^ 13 -
      13312 * Real.cos (Real.pi / 32) ^ 11 + 16640 * Real.cos (Real.pi / 32) ^ 9 -
      9984 * Real.cos (Real.pi / 32) ^ 7 + 2912 * Real.cos (Real.pi / 32) ^ 5 -
      364 * Real.cos (Real.pi / 32) ^ 3 + 13 * Real.cos (Real.pi / 32) := by
      rw [Circuits.Algebraic.cos_three_term (θ := (Real.pi / 32)) (x := 11 * (Real.pi / 32))
        (y := 12 * (Real.pi / 32)) (z := 13 * (Real.pi / 32)) (by ring) (by ring),
        a12, a11]
      ring
  have a14 : Real.cos (14 * (Real.pi / 32)) = 8192 * Real.cos (Real.pi / 32) ^ 14 -
      28672 * Real.cos (Real.pi / 32) ^ 12 + 39424 * Real.cos (Real.pi / 32) ^ 10 -
      26880 * Real.cos (Real.pi / 32) ^ 8 + 9408 * Real.cos (Real.pi / 32) ^ 6 -
      1568 * Real.cos (Real.pi / 32) ^ 4 + 98 * Real.cos (Real.pi / 32) ^ 2 - 1 := by
      rw [Circuits.Algebraic.cos_three_term (θ := (Real.pi / 32)) (x := 12 * (Real.pi / 32))
        (y := 13 * (Real.pi / 32)) (z := 14 * (Real.pi / 32)) (by ring) (by ring),
        a13, a12]
      ring
  have a15 : Real.cos (15 * (Real.pi / 32)) = 16384 * Real.cos (Real.pi / 32) ^ 15 -
      61440 * Real.cos (Real.pi / 32) ^ 13 + 92160 * Real.cos (Real.pi / 32) ^ 11 -
      70400 * Real.cos (Real.pi / 32) ^ 9 + 28800 * Real.cos (Real.pi / 32) ^ 7 -
      6048 * Real.cos (Real.pi / 32) ^ 5 + 560 * Real.cos (Real.pi / 32) ^ 3 -
      15 * Real.cos (Real.pi / 32) := by
      rw [Circuits.Algebraic.cos_three_term (θ := (Real.pi / 32)) (x := 13 * (Real.pi / 32))
        (y := 14 * (Real.pi / 32)) (z := 15 * (Real.pi / 32)) (by ring) (by ring),
        a14, a13]
      ring
  have g15 : Real.sin (Real.pi * (1 / 32)) = Real.cos (15 * (Real.pi / 32)) := by
      rw [Circuits.Algebraic.sin_reduce (x := 15 * (Real.pi / 32)) 0 (by push_cast; ring)]
      norm_num
  have g16 : Real.sin (Real.pi * (3 / 32)) = Real.cos (13 * (Real.pi / 32)) := by
      rw [Circuits.Algebraic.sin_reduce (x := 13 * (Real.pi / 32)) 0 (by push_cast; ring)]
      norm_num
  have g17 : Real.sin (Real.pi * (5 / 32)) = Real.cos (11 * (Real.pi / 32)) := by
      rw [Circuits.Algebraic.sin_reduce (x := 11 * (Real.pi / 32)) 0 (by push_cast; ring)]
      norm_num
  have g18 : Real.sin (Real.pi * (7 / 32)) = Real.cos (9 * (Real.pi / 32)) := by
      rw [Circuits.Algebraic.sin_reduce (x := 9 * (Real.pi / 32)) 0 (by push_cast; ring)]
      norm_num
  have g19 : Real.sin (Real.pi * (9 / 32)) = Real.cos (7 * (Real.pi / 32)) := by
      rw [Circuits.Algebraic.sin_reduce (x := 7 * (Real.pi / 32)) 0 (by push_cast; ring)]
      norm_num
  have g20 : Real.sin (Real.pi * (11 / 32)) = Real.cos (5 * (Real.pi / 32)) := by
      rw [Circuits.Algebraic.sin_reduce (x := 5 * (Real.pi / 32)) 0 (by push_cast; ring)]
      norm_num
  have g21 : Real.sin (Real.pi * (13 / 32)) = Real.cos (3 * (Real.pi / 32)) := by
      rw [Circuits.Algebraic.sin_reduce (x := 3 * (Real.pi / 32)) 0 (by push_cast; ring)]
      norm_num
  have g22 : Real.sin (Real.pi * (15 / 32)) = Real.cos (Real.pi / 32) := by
      rw [Circuits.Algebraic.sin_reduce (x := Real.pi / 32) 0 (by push_cast; ring)]
      norm_num
  have g26 : Real.sin (Real.pi * (21 / 32)) = Real.cos (5 * (Real.pi / 32)) := by
      rw [Circuits.Algebraic.sin_reduce_neg (x := 5 * (Real.pi / 32)) 0 (by push_cast; ring)]
      norm_num
  have g27 : Real.sin (Real.pi * (27 / 32)) = Real.cos (11 * (Real.pi / 32)) := by
      rw [Circuits.Algebraic.sin_reduce_neg (x := 11 * (Real.pi / 32)) 0 (by push_cast; ring)]
      norm_num
  have g28 : Real.sin (Real.pi * (33 / 32)) = -Real.cos (15 * (Real.pi / 32)) := by
      rw [Circuits.Algebraic.sin_reduce (x := 15 * (Real.pi / 32)) (-1) (by push_cast; ring)]
      norm_num
  have g29 : Real.sin (Real.pi * (39 / 32)) = -Real.cos (9 * (Real.pi / 32)) := by
      rw [Circuits.Algebraic.sin_reduce (x := 9 * (Real.pi / 32)) (-1) (by push_cast; ring)]
      norm_num
  have g30 : Real.sin (Real.pi * (45 / 32)) = -Real.cos (3 * (Real.pi / 32)) := by
      rw [Circuits.Algebraic.sin_reduce (x := 3 * (Real.pi / 32)) (-1) (by push_cast; ring)]
      norm_num
  have g33 : Real.sin (Real.pi * (25 / 32)) = Real.cos (9 * (Real.pi / 32)) := by
      rw [Circuits.Algebraic.sin_reduce_neg (x := 9 * (Real.pi / 32)) 0 (by push_cast; ring)]
      norm_num
  have g34 : Real.sin (Real.pi * (35 / 32)) = -Real.cos (13 * (Real.pi / 32)) := by
      rw [Circuits.Algebraic.sin_reduce (x := 13 * (Real.pi / 32)) (-1) (by push_cast; ring)]
      norm_num
  have g36 : Real.sin (Real.pi * (55 / 32)) = -Real.cos (7 * (Real.pi / 32)) := by
      rw [Circuits.Algebraic.sin_reduce_neg (x := 7 * (Real.pi / 32)) (-1) (by push_cast; ring)]
      norm_num
  have g37 : Real.sin (Real.pi * (65 / 32)) = Real.cos (15 * (Real.pi / 32)) := by
      rw [Circuits.Algebraic.sin_reduce (x := 15 * (Real.pi / 32)) (-2) (by push_cast; ring)]
      norm_num
  have g38 : Real.sin (Real.pi * (75 / 32)) = Real.cos (5 * (Real.pi / 32)) := by
      rw [Circuits.Algebraic.sin_reduce (x := 5 * (Real.pi / 32)) (-2) (by push_cast; ring)]
      norm_num
  have g42 : Real.sin (Real.pi * (49 / 32)) = -Real.cos (Real.pi / 32) := by
      rw [Circuits.Algebraic.sin_reduce_neg (x := Real.pi / 32) (-1) (by push_cast; ring)]
      norm_num
  have g43 : Real.sin (Real.pi * (63 / 32)) = -Real.cos (15 * (Real.pi / 32)) := by
      rw [Circuits.Algebraic.sin_reduce_neg (x := 15 * (Real.pi / 32)) (-1) (by push_cast; ring)]
      norm_num
  have g44 : Real.sin (Real.pi * (77 / 32)) = Real.cos (3 * (Real.pi / 32)) := by
      rw [Circuits.Algebraic.sin_reduce (x := 3 * (Real.pi / 32)) (-2) (by push_cast; ring)]
      norm_num
  have g45 : Real.sin (Real.pi * (91 / 32)) = Real.cos (11 * (Real.pi / 32)) := by
      rw [Circuits.Algebraic.sin_reduce_neg (x := 11 * (Real.pi / 32)) (-2) (by push_cast; ring)]
      norm_num
  have g46 : Real.sin (Real.pi * (105 / 32)) = -Real.cos (7 * (Real.pi / 32)) := by
      rw [Circuits.Algebraic.sin_reduce (x := 7 * (Real.pi / 32)) (-3) (by push_cast; ring)]
      norm_num
  have g51 : Real.sin (Real.pi * (81 / 32)) = Real.cos (Real.pi / 32) := by
      rw [Circuits.Algebraic.sin_reduce_neg (x := Real.pi / 32) (-2) (by push_cast; ring)]
      norm_num
  have g52 : Real.sin (Real.pi * (99 / 32)) = -Real.cos (13 * (Real.pi / 32)) := by
      rw [Circuits.Algebraic.sin_reduce (x := 13 * (Real.pi / 32)) (-3) (by push_cast; ring)]
      norm_num
  have g53 : Real.sin (Real.pi * (117 / 32)) = -Real.cos (5 * (Real.pi / 32)) := by
      rw [Circuits.Algebraic.sin_reduce_neg (x := 5 * (Real.pi / 32)) (-3) (by push_cast; ring)]
      norm_num
  have g54 : Real.sin (Real.pi * (135 / 32)) = Real.cos (9 * (Real.pi / 32)) := by
      rw [Circuits.Algebraic.sin_reduce (x := 9 * (Real.pi / 32)) (-4) (by push_cast; ring)]
      norm_num
  have g60 : Real.sin (Real.pi * (121 / 32)) = -Real.cos (9 * (Real.pi / 32)) := by
      rw [Circuits.Algebraic.sin_reduce_neg (x := 9 * (Real.pi / 32)) (-3) (by push_cast; ring)]
      norm_num
  have g61 : Real.sin (Real.pi * (143 / 32)) = Real.cos (Real.pi / 32) := by
      rw [Circuits.Algebraic.sin_reduce (x := Real.pi / 32) (-4) (by push_cast; ring)]
      norm_num
  have g62 : Real.sin (Real.pi * (165 / 32)) = -Real.cos (11 * (Real.pi / 32)) := by
      rw [Circuits.Algebraic.sin_reduce (x := 11 * (Real.pi / 32)) (-5) (by push_cast; ring)]
      norm_num
  have g69 : Real.sin (Real.pi * (169 / 32)) = -Real.cos (7 * (Real.pi / 32)) := by
      rw [Circuits.Algebraic.sin_reduce (x := 7 * (Real.pi / 32)) (-5) (by push_cast; ring)]
      norm_num
  have g70 : Real.sin (Real.pi * (195 / 32)) = Real.cos (13 * (Real.pi / 32)) := by
      rw [Circuits.Algebraic.sin_reduce (x := 13 * (Real.pi / 32)) (-6) (by push_cast; ring)]
      norm_num
  have g78 : Real.sin (Real.pi * (225 / 32)) = -Real.cos (15 * (Real.pi / 32)) := by
      rw [Circuits.Algebraic.sin_reduce (x := 15 * (Real.pi / 32)) (-7) (by push_cast; ring)]
      norm_num
  simp only [program]
  fin_cases k
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
  all_goals conv_rhs => simp only [Catalogue.discreteSineTransformIV, Matrix.mulVecLin_apply,
    Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_eight, Fin.isValue, Fin.val_zero,
    Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.cast_ofNat, Nat.cast_zero,
    Nat.cast_one, CharP.cast_eq_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, Nat.reducePow,
    Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte, ↓reduceDIte, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk]
  case «0» => linear_combination (norm := ring_nf) (-x 2) * a11 + (-x 1) * a13 + (-x 0) * a15 +
      (x 7 - x 5 + x 4 + x 3 + x 2 + x 1 - x 0) * a3 + (-x 5) * a5 + (-x 4) * a7 + (-x 3) * a9 +
      (-x 0) * g15 + (-x 1) * g16 + (-x 2) * g17 + (-x 3) * g18 + (-x 4) * g19 + (-x 5) * g20 +
      (-x 6) * g21 + (-x 7) * g22
  case «1» => linear_combination (norm := ring_nf) (-x 4) * a11 + (-x 0) * a13 + (x 5) * a15 +
      (-x 6 + x 5 - x 4 - x 3 - x 2 - x 1 + x 0) * a3 + (-x 3) * a5 + (-x 1) * a7 + (x 6) * a9 +
      (-x 0) * g16 + (-x 1) * g19 + (-x 2) * g22 + (-x 3) * g26 + (-x 4) * g27 + (-x 5) * g28 +
      (-x 6) * g29 + (-x 7) * g30
  case «2» => linear_combination (norm := ring_nf) (-x 0) * a11 + (x 3) * a13 + (-x 6) * a15 +
      (-x 7 - x 6 + x 5 - x 3 - x 2 - x 1 + x 0) * a3 + (-x 7) * a5 + (x 5) * a7 + (-x 2) * a9 +
      (-x 0) * g17 + (-x 1) * g22 + (-x 4) * g30 + (-x 2) * g33 + (-x 3) * g34 + (-x 5) * g36 +
      (-x 6) * g37 + (-x 7) * g38
  case «3» => linear_combination (norm := ring_nf) (-x 6) * a11 + (x 2) * a13 + (x 4) * a15 +
      (-x 7 - x 6 - x 4 - x 3 - x 2 - x 1 + x 0) * a3 + (-x 1) * a5 + (x 7) * a7 + (-x 0) * a9 +
      (-x 0) * g18 + (-x 1) * g26 + (-x 2) * g34 + (-x 3) * g42 + (-x 4) * g43 + (-x 5) * g44 +
      (-x 6) * g45 + (-x 7) * g46
  case «4» => linear_combination (norm := ring_nf) (-x 1) * a11 + (x 5) * a13 + (x 3) * a15 +
      (-x 7 - x 6 + x 5 - x 4 - x 3 - x 1 + x 0) * a3 + (x 6) * a5 + (-x 0) * a7 + (-x 7) * a9 +
      (-x 0) * g19 + (-x 1) * g27 + (-x 2) * g30 + (-x 3) * g43 + (-x 4) * g51 + (-x 5) * g52 +
      (-x 6) * g53 + (-x 7) * g54
  case «5» => linear_combination (norm := ring_nf) (x 7) * a11 + (x 4) * a13 + (x 1) * a15 + (x 7 +
      x 6 - x 5 + x 4 + x 2 + x 1 - x 0) * a3 + (-x 0) * a5 + (x 2) * a7 + (x 5) * a9 +
      (-x 0) * g20 + (-x 1) * g28 + (-x 2) * g36 + (-x 3) * g44 + (-x 4) * g52 + (-x 5) * g60 +
      (-x 6) * g61 + (-x 7) * g62
  case «6» => linear_combination (norm := ring_nf) (-x 3) * a11 + (-x 7) * a13 + (-x 2) * a15 +
      (-x 7 - x 6 + x 5 - x 4 - x 3 - x 2 - x 1) * a3 + (x 4) * a5 + (x 6) * a7 + (x 1) * a9 +
      (-x 0) * g21 + (-x 1) * g29 + (-x 2) * g37 + (-x 3) * g45 + (-x 4) * g53 + (-x 5) * g61 +
      (-x 6) * g69 + (-x 7) * g70
  case «7» => linear_combination (norm := ring_nf) (x 5) * a11 + (-x 6) * a13 + (x 7) * a15 +
      (-x 7 - x 6 + x 5 - x 4 - x 3 - x 2 + x 0) * a3 + (-x 2) * a5 + (x 3) * a7 + (-x 4) * a9 +
      (-x 0) * g22 + (-x 1) * g30 + (-x 2) * g38 + (-x 3) * g46 + (-x 4) * g54 + (-x 5) * g62 +
      (-x 6) * g70 + (-x 7) * g78

end Circuits.C010169
