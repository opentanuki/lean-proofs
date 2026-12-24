import OpenTanuki.RepresentationTheory.Quasigroup
import OpenTanuki.RepresentationTheory.MultiplicationAlgebra
import OpenTanuki.Standard.CayleyDickson
import Catalogue.CayleyDicksonLoops

/-! The character tables of Johnson and Smith of the Cayley-Dickson loops `Q_n` of order `2^(n+1)`
for `n = 1, 2, 3`, and of the quasigroup of integers modulo `4` under subtraction. Each loop is the
carrier of the operation table of the catalogue's `Q_n`; the orbits of its multiplication group on
pairs are given by a labeling with paths to representatives, computed by a Python script and
checked here, the eigenmatrix and the table were computed by the same script with exact
arithmetic, and the degrees `√2` and `2√2` are coordinates in `CycModel 8`. For `n ≥ 2` there are
`2^n + 1` classes, `{e_0}`, `{-e_0}`, and `{±e_i}`, with `2^n` linear characters and one character
of multiplicity `2^n` and degree `2^(n/2)`, vanishing off the center; the octonion loop has the
character of degree `2√2`. For `n = 1` the loop is cyclic of order `4` with four classes. The
table of `(ℤ/4, -)` is the one given by Johnson and Smith, with the degree `√2`. The rational loop
algebra of the octonion loop is the product of the rational octonions and eight copies of `ℚ`, by a
factor decomposition certificate, and the copies of `ℚ` are minimal ideals. The tests are in the
modules `Tests.QuasigroupCharacters.*`. -/

