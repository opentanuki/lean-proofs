"""Indexed transcriptions and coordinate proofs for large, regular direct circuits.

Select a transcription only if the input groups, outputs, and ordered gates match the
indices of the direct formula. The module checker expands the Lean source separately.
"""

from itertools import zip_longest


def gate_matches(line, gate):
    if line is None or gate is None or line.name != gate[0]:
        return False
    if len(gate) == 3:
        return line.factors == gate[1:] and line.coefficient == 1
    return line.kind == "combination" and line.terms == gate[1]


def root(q, index):
    base, width = (17, 7) if q == 3329 else (1753, 8)
    rev = sum(((index >> j) & 1) << (width - 1 - j) for j in range(width))
    return pow(base, 2 * rev + 1, q)


def transform_lines(q, inverse):
    stride = 2 if q == 3329 else 1
    size = 256 // stride
    scale = pow(size, -1, q) if inverse else 1
    roots = [root(q, j) for j in range(size)]
    for k in range(256):
        terms = []
        for j in range(k % stride, 256, stride):
            i, m = ((j, k) if inverse else (k, j))
            value = pow(roots[i // stride], (-1 if inverse else 1) * (m // stride), q)
            terms.append((scale * value % q, f"a{j}"))
        yield f"o{k}", tuple(terms)


def pair_lines():
    for i in range(128):
        k = 2 * i
        p = f"p{i}_"
        for j, (a, b) in enumerate(((k, k), (k + 1, k + 1), (k, k + 1), (k + 1, k))):
            yield p + str(j), f"a{a}", f"b{b}"
        yield f"o{k}", ((1, p + "0"), (root(3329, i), p + "1"))
        yield f"o{k + 1}", ((1, p + "2"), (1, p + "3"))


def theta_lines():
    for k in range(1600):
        x, z = k // 64 % 5, k % 64
        positions = [k]
        for a, c in (((x - 1) % 5, z), ((x + 1) % 5, (z - 1) % 64)):
            positions.extend(64 * (5 * y + a) + c for y in range(5))
        yield f"b{k}", tuple((1, f"a{i}") for i in positions)


def transform(inst, q, inverse):
    kem = q == 3329
    family = "MlKem" if kem else "MlDsa"
    basis = family + "PolynomialRing.basis"
    gamma = family + "PolynomialRing." + ("gamma" if kem else "root")
    i, j = ("j", "k") if inverse else ("k", "j")
    rev = "17 ^ (2 * bitRev 7 i + 1)" if kem else "1753 ^ (2 * bitRev 8 i + 1)"
    if kem:
        index, power = f"({i}.val / 2)", f"({j}.val / 2)"
        parity = f" with {j}.val % 2 = {i}.val % 2"
    else:
        index, power, parity = i + ".val", j + ".val", ""
    coeff = (f"({128 if kem else 256} : ZMod {q})⁻¹ * (z {index})⁻¹ ^ {power}" if inverse
             else f"z {index} ^ {power}")
    body = [f"    let z (i : ℕ) : ZMod {q} := {rev}",
            f"    ∑ j : Fin 256{parity},",
            f"      (({coeff}).val : R) * u j"]
    if inverse:
        proof = [f"  rw [← {basis}.equivFun_apply]"]
    else:
        x = inst.circuit.args[0]
        proof = [f"  rw [← {basis}.equivFun_symm_apply {x}]"]
    proof += [f"  simp only [program, {inst.name}, {gamma},",
              "    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,",
              "    Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,",
              "    ZMod.natCast_zmod_val" + (", Finset.sum_filter, ite_mul, zero_mul]" if kem else "]")]
    return body, proof


def pair():
    return (["    let z (i : ℕ) : ZMod 3329 := 17 ^ (2 * bitRev 7 i + 1)",
             "    if k.val % 2 = 0 then",
             "      u k * v k + ((z (k.val / 2)).val : R) * (u (k + 1) * v (k + 1))",
             "    else u (k - 1) * v k + u k * v (k - 1)"],
            ["  simp only [program, mlKemNttDomainMultiplication, MlKemPolynomialRing.gamma,",
             "    LinearMap.mk₂_apply, ZMod.natCast_zmod_val, mul_assoc]"])


def theta():
    return (["    let x : Fin 5 := ⟨k.val / 64 % 5, by omega⟩",
             "    let z : Fin 64 := ⟨k.val % 64, by omega⟩",
             "    u k + ∑ y : Fin 5, u (keccakPosition (x - 1) y z) +",
             "      ∑ y : Fin 5, u (keccakPosition (x + 1) y (z - 1))"],
            ["  have h : keccakPosition ⟨k.val / 64 % 5, by omega⟩ ⟨k.val / 320, by omega⟩",
             "      ⟨k.val % 64, by omega⟩ = k := by",
             "    apply Fin.ext",
             "    dsimp [keccakPosition]",
             "    omega",
             "  simp only [program, keccakTheta, LinearMap.coe_mk, AddHom.coe_mk, h]"])


def transcription(inst):
    """Return both parts of the rule together, so that only matching gates use the proof."""
    circuit, name = inst.circuit, inst.name
    program = circuit.program
    if circuit.ring != "R" or circuit.primes or circuit.domain or program.constants or program.field:
        return None
    if name in {"mlKemNtt", "mlDsaNtt", "mlKemInverseNtt", "mlDsaInverseNtt"}:
        q = 3329 if name.startswith("mlKem") else 8380417
        inverse = "Inverse" in name
        width, inputs, output = 256, "a", "o"
        gates = transform_lines(q, inverse)
        body, proof = transform(inst, q, inverse)
    elif name == "mlKemNttDomainMultiplication":
        width, inputs, output = 256, "ab", "o"
        gates = pair_lines()
        body, proof = pair()
    elif name in {"mlKemRingMultiplication", "mlDsaRingMultiplication"}:
        width, inputs, output = 256, "ab", "o"
        gates = negacyclic_lines()
        body, proof = negacyclic(inst)
    elif name in {"ghashFieldMultiplication", "ghashFieldSquaring"}:
        square = name == "ghashFieldSquaring"
        width, inputs, output = 128, "a" if square else "ab", "o"
        gates = ghash_lines(square)
        body, proof = ghash(inst, square)
    elif name in {"aesColumnRingMultiplication", "aesMixColumns", "aesInverseMixColumns"}:
        width, inputs, output = 32, "ab" if name == "aesColumnRingMultiplication" else "a", "o"
        gates, body, proof = aes(inst)
    elif name == "keccakTheta":
        width, inputs, output = 1600, "a", "b"
        gates = theta_lines()
        body, proof = theta()
    else:
        return None
    if program.inputs != [[f"{a}{j}" for j in range(width)] for a in inputs] or \
            program.outputs != [f"{output}{j}" for j in range(width)] or \
            not all(gate_matches(line, gate) for line, gate in zip_longest(program.lines, gates)):
        return None
    params = "u v" if len(inputs) == 2 else "u"
    lines = ["/-- The direct circuit with its gates indexed by coordinate. -/",
             f"def program (R : Type*) [CommRing R] ({params} : Fin {width} → R) : Fin {width} → R :=",
             "  fun k =>", *body]
    if name in {"ghashFieldMultiplication", "ghashFieldSquaring"}:
        lines += ghash_lemmas()
    return lines, proof


def negacyclic_lines():
    for k in range(256):
        terms = []
        for i in range(256):
            j = (k - i) % 256
            product = f"p{i}_{j}"
            yield product, f"a{i}", f"b{j}"
            terms.append((1 if i <= k else -1, product))
        yield f"o{k}", tuple(terms)


def negacyclic(inst):
    family, q = ("MlKem", 3329) if inst.name.startswith("mlKem") else ("MlDsa", 8380417)
    obj = family + "PolynomialRing"
    basis = obj + ".basis"
    g = f"(Polynomial.X ^ 256 + 1 : Polynomial (ZMod {q}))"
    body = ["    ∑ i : Fin 256,",
            "      if i.val ≤ k.val then u i * v (k - i) else -(u i * v (k - i))"]
    proof = [
        f"  let t : {obj} := AdjoinRoot.root {g}",
        "  have ht : t ^ 256 = -1 := by",
        f"    have e := AdjoinRoot.mk_self (f := {g})",
        "    rw [map_add, map_pow, AdjoinRoot.mk_X, map_one] at e",
        "    exact eq_neg_of_add_eq_zero_left e",
        f"  have hb (i : Fin 256) : {basis} i = t ^ i.val := by",
        f"    rw [{basis}, monicQuotientBasis_apply]",
        "  have hp (i j : Fin 256) :",
        f"      {basis} i * {basis} j =",
        f"      if i.val ≤ (i + j).val then {basis} (i + j)",
        f"      else -{basis} (i + j) := by",
        "    rw [hb, hb, hb, ← pow_add, Fin.val_add_eq_ite]",
        "    split",
        "    · rw [ite_eq_right (by omega)]",
        "      nth_rw 1 [show i.val + j.val = 256 + (i.val + j.val - 256) by omega]",
        "      rw [pow_add, ht, neg_one_mul]",
        "    · rw [ite_eq_left (by omega)]",
        f"  simp only [program, {inst.name}, LinearMap.mul_apply', repr_mul_eq_structureTensor,",
        "    Module.Basis.repr_sum_self]",
        "  refine Finset.sum_congr rfl fun i _ => ?_",
        "  rw [Finset.sum_eq_single (k - i)]",
        "  · have hk : i + (k - i) = k := by abel",
        "    rw [OpenTanuki.structureTensor_apply, hp, hk]",
        "    split_ifs <;> simp [Module.Basis.repr_self, Finsupp.single_apply]",
        "  · intro j _ hj",
        "    have hne : i + j ≠ k := fun e => hj (eq_sub_iff_add_eq.mpr ((add_comm j i).trans e))",
        "    rw [OpenTanuki.structureTensor_apply, hp]",
        "    split_ifs <;> simp [Module.Basis.repr_self, Finsupp.single_apply, hne]",
        "  · simp",
    ]
    return body, proof


def ghash_lines(square):
    for n in range(254, -1, -1):
        terms = []
        for i in range(max(0, n - 127), min(127, n) + 1):
            j = n - i
            if square and i > j:
                continue
            p = f"p{i}_{j}"
            yield p, f"a{i}", f"{'a' if square else 'b'}{j}"
            terms.append((2 if square and i < j else 1, p))
        for shift in (128, 127, 126, 121):
            if 128 <= n + shift <= 254:
                terms.append((-1, f"r{n + shift}"))
        yield ("o" if n < 128 else "r") + str(n), tuple(terms)


def convolution_body(square, scalar, u, v):
    filt = "i.val + j.val = n"
    if square:
        filt += " ∧ i.val ≤ j.val"
        term = f"if i = j then {u} i * {u} j else 2 * ({u} i * {u} j)"
    else:
        term = f"{u} i * {v} j"
    return [
        f"let raw (n : ℕ) : {scalar} :=",
        f"  ∑ i : Fin 128, ∑ j : Fin 128 with {filt},",
        f"    {term}",
        f"let high (n : ℕ) : {scalar} :=",
        "  if 128 ≤ n ∧ n < 255 then",
        "    raw n - (if n + 126 < 255 then raw (n + 126) else 0) -",
        "      (if n + 121 < 255 then raw (n + 121) else 0)",
        "  else 0",
    ]


def ghash_lemmas():
    """Handle convolution and reduction abstractly, before specializing to the large quotient."""
    return """
private theorem productExpansion {A : Type*} [CommRing A] [Algebra (ZMod 2) A] (t : A)
    (x y : Fin 128 → ZMod 2) (raw : ℕ → ZMod 2)
    (h : ∀ n, raw n = ∑ i : Fin 128, ∑ j : Fin 128,
      if i.val + j.val = n then x i * y j else 0) :
    (∑ n ∈ Finset.range 255, raw n • t ^ n) =
      (∑ i : Fin 128, x i • t ^ i.val) * ∑ j : Fin 128, y j • t ^ j.val := by
  simp only [h, Finset.sum_smul, ite_smul, zero_smul, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hm : i.val + j.val ∈ Finset.range 255 := by rw [Finset.mem_range]; omega
  rw [Finset.sum_ite_eq_of_mem _ _ _ hm, smul_mul_smul_comm, pow_add]

private theorem reduction {A : Type*} [CommRing A] [Algebra (ZMod 2) A] (t : A)
    (ht : t ^ 128 + t ^ 7 + t ^ 2 + t + 1 = 0) (raw : ℕ → ZMod 2) :
    let high (n : ℕ) : ZMod 2 :=
      if 128 ≤ n ∧ n < 255 then
        raw n - (if n + 126 < 255 then raw (n + 126) else 0) -
          (if n + 121 < 255 then raw (n + 121) else 0)
      else 0
    let r (n : ℕ) := raw n - high (n + 128) - high (n + 127) -
      high (n + 126) - high (n + 121)
    (∑ i : Fin 128, r i.val • t ^ i.val) = ∑ n ∈ Finset.range 255, raw n • t ^ n := by
  intro high r
  have hzero (n : ℕ) (h : n < 128 ∨ 255 ≤ n) : high n = 0 := by
    dsimp only [high]
    rw [ite_eq_right (show ¬(128 ≤ n ∧ n < 255) by omega)]
  have htop (n : ℕ) (h : 249 ≤ n) : high n = if n < 255 then raw n else 0 := by
    simp only [high, show 128 ≤ n by omega, true_and,
      ite_eq_right (show ¬(n + 126 < 255) by omega),
      ite_eq_right (show ¬(n + 121 < 255) by omega), sub_zero]
  have hhi (n : ℕ) (h : 128 ≤ n) (h' : n < 255) : r n = high n := by
    dsimp only [r]
    rw [hzero (n + 128) (by omega), hzero (n + 127) (by omega),
      htop (n + 126) (by omega), htop (n + 121) (by omega)]
    dsimp only [high]
    rw [ite_eq_left (And.intro h h'), sub_zero, sub_zero]
  let q := ∑ i ∈ Finset.range 127, high (i + 128) • t ^ i
  have hshift (a b : ℕ) (hab : a + b = 128) :
      (∑ n ∈ Finset.range 255, high (n + a) • t ^ n) = q * t ^ b := by
    have hs : Finset.Ico b (b + 127) ⊆ Finset.range 255 := by
      intro i hi
      rw [Finset.mem_Ico] at hi
      rw [Finset.mem_range]
      omega
    refine (Finset.sum_subset hs ?_).symm.trans ?_
    · intro i _ hi
      rw [Finset.mem_Ico] at hi
      rw [hzero (i + a) (by omega), zero_smul]
    · rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      dsimp only [q]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show b + i + a = i + 128 by omega, add_comm b i, pow_add, smul_mul_assoc]
  have hr : (∑ n ∈ Finset.range 255, r n • t ^ n) =
      (∑ i : Fin 128, r i.val • t ^ i.val) + q * t ^ 128 := by
    rw [show 255 = 128 + 127 by rfl, Finset.sum_range_add,
      Fin.sum_univ_eq_sum_range (fun i => r i • t ^ i) 128]
    apply congrArg (_ + ·)
    dsimp only [q]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [hhi (128 + i) (by omega) (by omega), add_comm 128 i, pow_add, smul_mul_assoc]
  have hfinal (a b : A)
      (h : a - q * t ^ 0 - q * t ^ 1 - q * t ^ 2 - q * t ^ 7 = b + q * t ^ 128) :
      b = a := by
    linear_combination -h - q * ht
  refine hfinal _ _ ?_
  conv_lhs at hr =>
    simp only [r, sub_smul, Finset.sum_sub_distrib]
    rw [hshift 128 0 rfl, hshift 127 1 rfl, hshift 126 2 rfl, hshift 121 7 rfl]
  exact hr
""".splitlines()


def ghash(inst, square):
    body = ["    " + line for line in convolution_body(square, "R", "u", "v")]
    body += ["    raw k.val - high (k.val + 128) - high (k.val + 127) -",
             "      high (k.val + 126) - high (k.val + 121)"]
    x, y = inst.circuit.args[0], inst.circuit.args[-1]
    args = " ".join(inst.circuit.args)
    proof = ["  " + line for line in convolution_body(square, "ZMod 2", x, y)[:3]]
    proof += [
        "  let g := (Polynomial.X ^ 128 + Polynomial.X ^ 7 + Polynomial.X ^ 2 +",
        "    Polynomial.X + 1 : Polynomial (ZMod 2))",
        "  let t : GhashField := AdjoinRoot.root g",
        "  have ht : t ^ 128 + t ^ 7 + t ^ 2 + t + 1 = 0 := by",
        "    have h := AdjoinRoot.mk_self (f := g)",
        "    dsimp only [g] at h",
        "    simp only [map_add, map_pow, AdjoinRoot.mk_X, map_one] at h",
        "    exact h",
        "  have hb (i : Fin 128) : GhashField.basis i = t ^ i.val := by",
        "    rw [GhashField.basis, monicQuotientBasis_apply]",
        "  have hraw (n : ℕ) : raw n =",
        f"      ∑ i : Fin 128, ∑ j : Fin 128, if i.val + j.val = n then {x} i * {y} j else 0 := by",
    ]
    if square:
        proof += [
            f"    let a (i j : Fin 128) : ZMod 2 := if i.val + j.val = n then {x} i * {x} j else 0",
            "    let e (i j : Fin 128) := if i.val < j.val then a i j else 0",
            "    have hpair (i j : Fin 128) :",
            "        (if i.val + j.val = n ∧ i.val ≤ j.val then",
            f"          if i = j then {x} i * {x} j else 2 * ({x} i * {x} j)",
            "        else 0) = a i j + e i j - e j i := by",
            "      have h : a j i = a i j := by simp [a, Nat.add_comm, mul_comm]",
            "      dsimp only [e]",
            "      rw [h]",
            "      dsimp only [a]",
            "      split_ifs <;> first | omega | ring",
            "    simp only [raw, Finset.sum_filter, hpair, Finset.sum_add_distrib, Finset.sum_sub_distrib]",
            "    rw [Finset.sum_comm (f := e), add_sub_cancel_right]",
        ]
    else:
        proof += ["    simp only [raw, Finset.sum_filter]"]
    proof += [
        f"  have hprod := productExpansion t {x} {y} raw hraw",
        "  have hr := reduction t ht raw",
        f"  change (∑ i : Fin 128, program (ZMod 2) {args} i • t ^ i.val) =",
        "    ∑ n ∈ Finset.range 255, raw n • t ^ n at hr",
        "  have hv := hr.trans hprod",
        "  simp only [← hb] at hv",
    ]
    if square:
        proof += ["  rw [ghashFieldSquaring, eval_diagonalPolynomial_sum, LinearMap.mul_apply', ← hv,",
                  "    Module.Basis.repr_sum_self]"]
    else:
        proof += ["  rw [ghashFieldMultiplication, LinearMap.mul_apply', ← hv, Module.Basis.repr_sum_self]"]
    return body, proof


def aes_powers(c, n):
    values = [c]
    for _ in range(n - 1):
        value = values[-1]
        values.append((value << 1) ^ (0x11b if value >= 128 else 0))
    return values


def aes_lines(byte_images):
    columns = not byte_images
    if columns:
        powers = aes_powers(1, 15)
        for i in range(32):
            for j in range(32):
                yield f"p{i}_{j}", f"a{i}", f"b{j}"
    for k in range(32):
        terms = []
        col, bit = divmod(k, 8)
        for i in range(32):
            b, a = divmod(i, 8)
            if columns:
                for j in range(32):
                    if (b + j // 8) % 4 == col and powers[a + j % 8] >> bit & 1:
                        terms.append((1, f"p{i}_{j}"))
            elif byte_images[(col - b) % 4][a] >> bit & 1:
                terms.append((1, f"a{i}"))
        yield f"o{k}", tuple(terms)


def aes(inst):
    """A byte is a binary polynomial coordinate vector in the prescribed basis."""
    powers = "![" + ", ".join(map(str, aes_powers(1, 15))) + "]"
    split = "    let pos := (@finProdFinEquiv 4 8).symm"
    proof, _, _ = inst.aes_column_facts()
    columns = inst.name == "aesColumnRingMultiplication"
    if not columns:
        proof = proof[:next(i for i, t in enumerate(proof) if t.startswith("  have hTower"))]
    proof += [
        f"  let powers : Fin 15 → ℕ := {powers}",
        "  have hp (n : Fin 15) (a : Fin 8) : basisPowCoord AesField.basis n.val a =",
        "      if (powers n).testBit a.val then 1 else 0 := by",
        "    simp only [AesField.basis]",
        "    fin_cases n",
        "    all_goals simp only [Fin.val_mk, hX0, hX1, hX2, hX3, hX4, hX5, hX6, hX7,",
        "      hX8, hX9, hX10, hX11, hX12, hX13, hX14]",
        "    all_goals unfold powers",
        "    all_goals revert a",
        "    all_goals decide +kernel",
        "  have hByte (i j a : Fin 8) : structureTensor AesField.basis i j a =",
        "      if (powers ⟨i.val + j.val, by omega⟩).testBit a.val then 1 else 0 := by",
        "    rw [AesField.basis, structureTensor_monicQuotientBasis]",
        "    exact hp ⟨i.val + j.val, by omega⟩ a",
    ]
    if columns:
        body = [split, f"    let powers : Fin 15 → ℕ := {powers}",
                "    ∑ i : Fin 32, ∑ j : Fin 32 with",
                "      (pos i).1 + (pos j).1 = (pos k).1 ∧",
                "      (powers ⟨(pos i).2.val + (pos j).2.val, by omega⟩).testBit (pos k).2.val,",
                "      u i * v j"]
        proof += [
            "  simp only [program, aesColumnRingMultiplication, LinearMap.mul_apply',",
            "    repr_mul_eq_structureTensor, Module.Basis.repr_sum_self, hTower, hByte, Finset.sum_filter]",
            "  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_",
            "  unfold powers",
            "  split_ifs <;> simp_all only [mul_zero, mul_one] <;> tauto",
        ]
        return aes_lines(None), body, proof
    values = [2, 1, 1, 3] if inst.name == "aesMixColumns" else [14, 9, 13, 11]
    cs = "![" + ", ".join(map(str, values)) + "]"
    image = [aes_powers(c, 8) for c in values]
    vectors = ["![" + ", ".join(map(str, row)) + "]" for row in image]
    mask = ["let image : Fin 4 → Fin 8 → ℕ :=", *[
        ("  ![" if i == 0 else "    ") + v + ("," if i < 3 else "]") for i, v in enumerate(vectors)]]
    body = [split, *["    " + line for line in mask],
            "    ∑ j : Fin 32 with",
            "      (image ((pos k).1 - (pos j).1) (pos j).2).testBit (pos k).2.val, u j"]
    proof += [
        f"  let c : Fin 4 → ℕ := {cs}",
        *["  " + line for line in mask],
        "  have hFixed (b : Fin 4) (d a : Fin 8) :",
        "      AesField.basis.repr (AesField.ofByte (c b) * AesField.basis d) a =",
        "      if (image b d).testBit a.val then 1 else 0 := by",
        "    rw [repr_mul_eq_structureTensor]",
        "    simp only [AesField.ofByte, Module.Basis.equivFun_symm_apply, Module.Basis.repr_sum_self,",
        "      Module.Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero, ite_mul,",
        "      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hByte]",
        "    unfold c image powers",
        "    revert b d a",
        "    decide +kernel",
        "  have hColumn (j o : Fin 4) (d : Fin 8) :",
        "      AesColumnRing.columnBasis.repr (AesColumnRing.ofBytes c *",
        "        AesColumnRing.basis (finProdFinEquiv (j, d))) o =",
        "      AesField.ofByte (c (o - j)) * AesField.basis d := by",
        "    simp only [AesColumnRing.ofBytes, Module.Basis.equivFun_symm_apply,",
        "      AesColumnRing.basis_apply, Finset.sum_mul, smul_mul_smul_comm, map_sum, map_smul,",
        "      Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul,",
        "      ← structureTensor_apply, hColumns, mul_ite, mul_one, mul_zero, ← eq_sub_iff_add_eq,",
        "      Finset.sum_ite_eq', Finset.mem_univ, ite_true]",
        "  let pos := (@finProdFinEquiv 4 8).symm",
        "  have hBit (j k : Fin 32) : AesColumnRing.basis.repr",
        "      (AesColumnRing.ofBytes c * AesColumnRing.basis j) k =",
        "      if (image ((pos k).1 - (pos j).1) (pos j).2).testBit (pos k).2.val then 1 else 0 := by",
        "    obtain ⟨⟨b, d⟩, rfl⟩ := (@finProdFinEquiv 4 8).surjective j",
        "    obtain ⟨⟨o, a⟩, rfl⟩ := (@finProdFinEquiv 4 8).surjective k",
        "    simp only [AesColumnRing.basis_repr, hColumn, hFixed, pos, Equiv.symm_apply_apply]",
        "  unfold c image pos at hBit",
        f"  simp only [program, {inst.name}, LinearMap.mulLeft_apply, Finset.mul_sum, mul_smul_comm,",
        "    map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,",
        "    smul_eq_mul, hBit, mul_ite, mul_one, mul_zero, Finset.sum_filter]",
    ]
    return aes_lines(image), body, proof
