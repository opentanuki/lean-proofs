import OpenTanuki.Additivity.ExplicitPair.JacobianCertificates.Basic

/-! The binary point of the Jacobian rank certificates.

The coordinate `j` of the factor in mode `i` of term `t` is bit `j` of the little-endian integer
given by the SHAKE256 digest of the ASCII string `cp-jacobian/0/t/i`. The digest is an extendable
output, so a longer digest begins with a shorter one, and the point does not depend on how many
bytes are read. The masks below keep 32 bits of each factor for the first 53 terms,
which covers every format and number of terms in the certificates. -/

namespace OpenTanuki.Additivity.ExplicitPair.JacobianCertificate

/-- The first factors of the terms `0, ..., 52` of the binary point, as bit masks:
bit `j` of entry `t` is the coordinate `j` of the first factor of term `t`. Entry `t` is the
little-endian value of the first 4 bytes of the SHAKE256 digest of the ASCII string
`cp-jacobian/0/t/0`. -/
def pointX : List ℕ :=
  [2295658125, 1692289156, 1323907932, 983188142, 1972965495, 2087076594, 2102591346, 285028710,
    923155615, 2223778426, 1617045846, 1453479280, 749227547, 3071723758, 1986656056, 53167345,
    2980496771, 927457880, 1169012488, 1371944150, 1818294296, 729062218, 66963638, 533126699,
    3815811360, 2679028360, 551497353, 3290684064, 424018731, 2786701281, 472879562, 1699616806,
    2405767689, 2055856888, 2858508275, 1103189981, 140217482, 3377034120, 1536902546, 236942559,
    504912694, 818655734, 1676456306, 4107292353, 3183397571, 3355607923, 3403382708, 2111915451,
    2735885069, 1748596982, 491113338, 2496066347, 2010293163]

/-- The second factors of the terms `0, ..., 52` of the binary point, as bit masks:
bit `j` of entry `t` is the coordinate `j` of the second factor of term `t`. Entry `t` is the
little-endian value of the first 4 bytes of the SHAKE256 digest of the ASCII string
`cp-jacobian/0/t/1`. -/
def pointY : List ℕ :=
  [415008187, 4157538362, 1311262847, 198615087, 373618005, 3271373648, 3293042233, 2459646611,
    96397219, 3953931846, 3300362944, 3731453240, 2151978716, 1816495149, 1144893471, 3060944815,
    3035027439, 2065153968, 2026680514, 1858123060, 779949496, 80789149, 790081103, 3534842559,
    1266531069, 3092707513, 3792810323, 4248523280, 422032093, 1965681288, 1158498569, 1389437695,
    312969435, 4232237547, 40433057, 1458528971, 4267970388, 39781209, 1757568075, 4023795303,
    1165570171, 3565288838, 3527300300, 1204736350, 1934323632, 2567799436, 4087055092, 153201945,
    941863835, 3730538981, 2306853110, 316502146, 2842263911]

/-- The third factors of the terms `0, ..., 52` of the binary point, as bit masks:
bit `j` of entry `t` is the coordinate `j` of the third factor of term `t`. Entry `t` is the
little-endian value of the first 4 bytes of the SHAKE256 digest of the ASCII string
`cp-jacobian/0/t/2`. -/
def pointZ : List ℕ :=
  [2975983055, 297737144, 3016389713, 2804407375, 2497234655, 763923104, 840925439, 117688819,
    2849650375, 2757080069, 544899917, 1019273662, 2485890035, 4001712834, 3973294943, 2492108848,
    1447992051, 2103161103, 1756936467, 4094825628, 4031820122, 3438228283, 603053125, 2451898164,
    637134493, 303786143, 3065958144, 1699303262, 570872770, 3006190171, 2801603477, 614689298,
    815901168, 1906300588, 121319136, 102091353, 3418566622, 851744405, 4285756640, 2844177792,
    3384637651, 4006689478, 1946195482, 2290841554, 2759012846, 3204447233, 1701946776, 399941835,
    2425976730, 1976818531, 1265828105, 3774183252, 2042304017]

end OpenTanuki.Additivity.ExplicitPair.JacobianCertificate

namespace OpenTanuki.Additivity.ExplicitPair

open OpenTanuki.Additivity.ExplicitPair.JacobianCertificate

/-- The binary point of the Jacobian rank certificates, at the factor coordinates of a
decomposition with `h` terms in format `m × n × k`. The coordinate `j` of the factor in mode `i`
of term `t` is bit `j` of the little-endian integer given by the SHAKE256 digest of the ASCII
string `cp-jacobian/0/t/i`, for `t < 53` and `j < 32`. -/
def jacobianPoint {m n k h : ℕ} : FactorCoord m n k h → ZMod 2 :=
  binaryPoint (fun t => pointX.getD t 0) (fun t => pointY.getD t 0) (fun t => pointZ.getD t 0)

end OpenTanuki.Additivity.ExplicitPair
