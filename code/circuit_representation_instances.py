"""Clebsch-Gordan certificates and ordered direct-sum coordinates."""

from fractions import Fraction

DECOMPOSITIONS = ("so3TensorProductDecomposition", "su2TensorProductDecomposition")
NAMES = (*DECOMPOSITIONS, "so3ClebschGordanTensor", "su2ClebschGordanTensor", "gauntProduct",
         "so3CondonShortleyClebschGordanTensor", "su2CondonShortleyClebschGordanTensor",
         "realSphericalHarmonics", "so3WignerDMatrix")


def components(inst):
    v = inst.circuit.values
    if inst.name.startswith("so3"):
        return [(r, v["l"] + v["m"] - r, 2 * (v["l"] + v["m"] - r) + 1)
                for r in range(2 * min(v["l"], v["m"]) + 1)]
    return [(r, v["a"] + v["b"] - 2*r, v["a"] + v["b"] - 2*r + 1)
            for r in range(min(v["a"], v["b"]) + 1)]


def direct_sum(inst, size, space):
    return (inst.name in DECOMPOSITIONS and space.startswith("⨁ ") and
            sum(d for _, _, d in components(inst)) == size)


def coordinates(inst, ring, space, application, wrap):
    family = "So3" if inst.name.startswith("so3") else "Su2"
    basis = family + "IrreducibleRepresentations.basis"
    entries = [f"({basis} {ring} {degree}).repr (v ⟨{r}, by decide⟩) {j}"
               for r, degree, d in components(inst) for j in range(d)]
    args = " ".join(inst.circuit.args)
    return [wrap(f"    program {ring} {args} k = (fun v : ({space}) =>", 6),
            "      ![" + ",\n        ".join(entries) + "] k)",
            wrap("      (" + application + ") := by", 8)]


def certificate(circuit, su, a, b, c, start, label, wrap, factor=1):
    """Propose the tensor from the program. Kernel reduction checks equivariance and normalization."""
    m, n = circuit.sizes[:2]
    d = c + 1 if su else 2*c + 1
    polys = circuit.db.checker.evaluate(circuit.program)
    values = [Fraction(polys[start+o].get((i, m+j), 0)) * factor
              for i in range(m) for j in range(n) for o in range(d)]
    namespace = "SU2Rep" if su else "SO3Rep"
    tensor = "clebschGordanSU2" if su else "clebschGordan"
    name = f"t{label}"
    if all(x == 0 for x in values) and su:
        return [f"  have h{label} : {tensor} {a} {b} {c} = 0 := by",
                f"    have h : ¬ SU2Rep.Admissible {a} {b} {c} := by rw [SU2Rep.admissible_iff]; decide",
                "    simp [clebschGordanSU2, h]"], [f"h{label}"]
    check = "⟨by decide +kernel, by decide +kernel⟩"
    if not su:
        check = f"((SO3Rep.isEquivariantTensor_rat_iff _).mpr {check})"
    text = "[" + ", ".join(map(str, values)) + "]"
    return [
        f"  let {name} : Tensor {m} {n} {d} ℚ := fun i j o =>",
        wrap("    (" + text + " : List ℚ).getD", 6),
        f"      ((i.val * {n} + j.val) * {d} + o.val) 0",
        f"  have h{label} : {tensor} {a} {b} {c} = {name} :=",
        wrap(f"    ({namespace}.eq_{tensor} {check} (by decide +kernel)).symm", 6),
    ], [f"h{label}", name]


def gaunt(inst, wrap):
    if inst.circuit.values == {"l": 1, "m": 2, "k": 2}:
        return ["  have hG : SO3Rep.gaunt 1 2 2 = 0 := SO3Rep.gaunt_of_odd (by decide)"], ["hG"]
    if inst.circuit.values != {"l": 1, "m": 1, "k": 2}:
        return None
    lines, lemmas = certificate(inst.circuit, False, 1, 1, 2, 0, "CG", wrap, -6)
    lines += """  have hY : solidHarmonic (K := ℚ) 1 1 = X 2 := by
    simp [solidHarmonic, cosHarmonic, zonalPoly_one]
  have hZ : solidHarmonic (K := ℚ) 2 ⟨2, by decide⟩ =
      X 2 ^ 2 - C (1 / 2) * (X 0 ^ 2 + X 1 ^ 2) := by
    simp only [solidHarmonic, cosHarmonic, zonalPoly, Finset.sum_range_succ, map_add]
    norm_num [zonalCoeff, zsSubst_monomial]
    ring
  have hg : SO3Rep.gaunt 1 1 2 1 1 ⟨2, by decide⟩ = 2 / 15 := by
    rw [SO3Rep.gaunt, hY, hZ, SO3Rep.sphereMean_apply, show (1 + 1 + 2) / 2 = 2 from rfl,
      pow_two, Module.End.mul_apply]
    simp [laplacian_apply, Fin.sum_univ_three, pderiv_X, Nat.factorial, Pi.single_apply,
      ← constantCoeff_eq, map_ofNat]
    norm_num
  obtain ⟨t, ht⟩ := SO3Rep.gaunt_eq_smul 1 1 2
  have hu (i j : Fin 3) (o : Fin 5) :
      SO3Rep.gaunt 1 1 2 i j o = t * (SO3Rep.weight 2 o * tCG i j o) := by
    rw [ht, SO3Rep.gram_eq_diagonal, hCG]
    simp [Tensor.mapThird, Matrix.diagonal_apply]
  have hw : SO3Rep.weight 2 ⟨2, by decide⟩ = 1 / 5 := by decide +kernel
  have hc : tCG 1 1 ⟨2, by decide⟩ = -4 := by decide +kernel
  rw [hu, hw, hc] at hg
  have hs : t = -1 / 6 := by linarith
  have hG (i j : Fin 3) (o : Fin 5) :
      SO3Rep.gaunt 1 1 2 i j o / SO3Rep.weight 2 o = (-1 / 6 : ℚ) * tCG i j o := by
    rw [hu, hs]
    field_simp [(SO3Rep.weight_pos 2 o).ne']""".splitlines()
    return lines, ["hG", "tCG"]


def proof(inst, rt, wrap, wrap_list, closings):
    name, circuit, vals = inst.name, inst.circuit, inst.circuit.values
    if name not in NAMES:
        return None
    if name == "realSphericalHarmonics" and vals["l"] == 2:
        return [
            "  fin_cases k",
            "  all_goals simp only [program, realSphericalHarmonics, solidHarmonic, cosHarmonic,",
            "    sinHarmonic, zonalPoly, Finset.sum_range_succ, map_add]",
            "  all_goals norm_num [zonalCoeff, zsSubst_monomial, sinPoly_succ, cosPoly_succ,",
            "    sinPoly_zero, cosPoly_zero, invOf_eq_inv]",
            *closings,
        ]
    if name == "so3WignerDMatrix":
        return None
    su = name.startswith("su2")
    a, b, c = ((vals["a"], vals["b"], vals.get("c")) if su else
               (vals["l"], vals["m"], vals.get("k")))
    if "Condon" in name:
        u, v, w = (a, b, c) if su else (2*a, 2*b, 2*c)
        if w <= u + v and u <= v + w and v <= u + w and (u + v + w) % 2 == 0:
            return None
        return [
            f"  have h : ¬ SU2Rep.Admissible {u} {v} {w} := by rw [SU2Rep.admissible_iff]; decide",
            f"  simp [program, {name}, Catalogue.tensorBilin_apply, OpenTanuki.Tensor.eval,",
            "    CondonShortley.condonShortleySO3, condonShortley, CondonShortley.coeff, h]",
        ]
    lines, lemmas, project = [], [], []
    basis = ("Su2" if su else "So3") + "IrreducibleRepresentations.basis"
    if name in DECOMPOSITIONS:
        if not su:
            start = 0
            for r, degree, d in components(inst):
                proof_lines, names = certificate(circuit, False, a, b, degree, start, str(r), wrap)
                lines += proof_lines
                lemmas += names
                start += d
        ring = circuit.ring
        left, right = circuit.args
        lines += [f"  let X := ∑ i, {left} i • {basis} {ring} {a} i",
                  f"  let Y := ∑ i, {right} i • {basis} {ring} {b} i"]
        for r, degree, d in components(inst):
            if su:
                u = f"SU2Rep.transvectantBilin {r} {a} {b} (by decide) (by decide)"
                mb = f"SU2Rep.monomialBasis {ring}"
                lines += [
                    f"  have proj{r} (i : Fin {a+1}) (j : Fin {b+1}) (o : Fin {d}) :",
                    f"      ({mb} {degree}).repr",
                    f"        ({u} ({mb} {a} i) ({mb} {b} j)) o =",
                    f"        if o.val + {r} = i.val + j.val then",
                    f"          (transvectantCoeff {r} i ({a} - i) j ({b} - j) : {ring}) else 0 :=",
                    f"    SU2Rep.monomialBasis_repr_transvectant {r} {a} {b} (by decide) (by decide) i j o",
                ]
            else:
                u = f"SO3Rep.cgBilin {ring} {a} {b} {degree}"
            for j in range(d):
                project.append(wrap(f"  case' «{len(project)}» => change _ = ({basis} {ring} {degree}).repr ({u} X Y) {j}", 6))
        lines += [
            "  fin_cases k",
            f"  all_goals simp only [{name}, TensorProduct.curry_apply, LieModuleHom.coe_toLinearMap,",
            "    Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,",
            "    " + ("SU2Rep.transvectantSum_tmul" if su else "SO3Rep.cgSum_tmul") + "]",
        ]
    elif name == "gauntProduct":
        functions = gaunt(inst, wrap)
        if not functions:
            return None
        lines, lemmas = functions
        lines.append("  fin_cases k")
    else:
        lines, lemmas = certificate(circuit, su, a, b, c, 0, "CG", wrap)
        lines.append("  fin_cases k")
    unfold = [name, basis, "map_sum", "LinearMap.sum_apply", "map_smul", "LinearMap.smul_apply",
              "Finsupp.smul_apply", "Finsupp.coe_finsetSum", "Finset.sum_apply", "smul_eq_mul"]
    if name == "su2TensorProductDecomposition":
        unfold.extend(f"proj{r}" for r, _, _ in components(inst))
        lemmas.append("transvectantCoeff")
    else:
        unfold.extend(["OpenTanuki.RepresentationTheory.tensorBilin_basis", "Module.Basis.repr_self"])
        if not su:
            unfold.append("SO3Rep.cgBilin")
        lemmas.append("SO3Rep.castTensor")
    return [
        *lines, *project,
        *(["  all_goals unfold X Y"] if project else []),
        wrap_list("  all_goals simp only [", unfold, "]", 4),
        wrap_list("  all_goals simp +decide [", ["program", *lemmas, "Fin.sum_univ_succ",
                                                   "Finsupp.single_apply", "invOf_eq_inv"], "]", 4),
        *closings,
    ]
