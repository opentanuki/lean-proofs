import MatrixAlgebras.R017773.FlagWord
namespace MatrixAlgebras.R017773.Flags
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProductGrowth MatrixAlgebras.R017773.Joint
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {K : Type*} [Field K] {d : SquareAlgorithm K 21}
variable {v f z g : Vec 3 K}

abbrev coord (j : Fin 3) : Vec 3 K := Pi.single j 1

lemma all_pairs (d : SquareAlgorithm K 21) (M : Submodule K (Fin 21 → K))
    (orth : ∀ x f : Vec 3 K, f ⬝ᵥ x = 0 → ∀ T, pair d x f T ∈ M)
    (diag : (pair d (coord 0) (coord 0)).range ≤ M) (b c : Fin 3) (T : Mat K) :
    pair d (coord b) (coord c) T ∈ M := by
  have off (i j : Fin 3) (h : i ≠ j) : pair d (coord i) (coord j) T ∈ M :=
    orth _ _ (by simp [coord,h]) _
  by_cases bc : b = c
  swap
  · exact off b c bc
  subst c
  have base : pair d (coord 0) (coord 0) T ∈ M := diag ⟨T,rfl⟩
  by_cases b0 : b = 0
  · simpa [b0] using base
  have diff := orth (coord b + coord 0) (coord b - coord 0)
    (by simp [dotProduct_add,coord,b0,Ne.symm b0]) T
  have eq : pair d (coord b) (coord b) T =
      pair d (coord b + coord 0) (coord b - coord 0) T +
        pair d (coord b) (coord 0) T - pair d (coord 0) (coord b) T + pair d (coord 0) (coord 0) T := by
    funext i
    simp only [pair,LinearMap.coe_mk,AddHom.coe_mk,point,Pi.add_apply,Pi.sub_apply,
      mulVec_add,mulVec_sub,add_dotProduct,dotProduct_sub]
    ring
  rw [eq]
  exact M.add_mem (M.sub_mem (M.add_mem diff (off b 0 b0)) (off 0 b (Ne.symm b0))) base

lemma apply_pair (d : SquareAlgorithm K 21) (a b c e : Fin 3) (i : Fin 21) :
    pair d (coord b) (coord c) (vecMulVec (coord a) (coord e)) i =
      U d i a b * V d i c e := by
  change point d (coord b) i ⬝ᵥ (vecMulVec (coord a) (coord e) *ᵥ point (rev d) (coord c) i) = _
  rw [Frame.outer_mulVec,dotProduct_smul,smul_eq_mul,mul_comm]
  simp [point,coord]

lemma total (d : SquareAlgorithm K 21)
    (min : tensorRank (Tensor.matMul (R := K) 3 3 3) = 21)
    (M : Submodule K (Fin 21 → K))
    (h : ∀ b c T, pair d (coord b) (coord c) T ∈ M) :
    M = ⊤ := by
  by_contra ht
  obtain ⟨x,hx⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr ht)
  obtain ⟨φ,hφ,hz⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx.2 inferInstance
  let t := fun i => φ (Pi.single i 1)
  have eq (y : Fin 21 → K) : t ⬝ᵥ y = φ y := by
    have e : ∑ j, y j • (Pi.single j 1 : Fin 21 → K) = y := by
      funext i
      simp [Finset.sum_apply,Pi.single_apply]
    have a := congrArg φ e
    rw [map_sum] at a
    exact (sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]).trans a
  have van : ∑ i, t i • vecMulVec (d.a i) (d.b i) = 0 := by
    ext j k
    obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective j
    obtain ⟨⟨c,e⟩,rfl⟩ := finProdFinEquiv.surjective k
    simp only [Matrix.sum_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,smul_eq_mul,Matrix.zero_apply]
    let y := pair d (coord b) (coord c) (vecMulVec (coord a) (coord e))
    have ann : φ y = 0 := (show φ y ∈ (⊥ : Submodule K K) by
      rw [← hz]; exact ⟨y,h _ _ _,rfl⟩)
    have z := (eq y).trans ann
    simp only [dotProduct,y,apply_pair] at z
    exact z
  have z : t = 0 := funext (Fintype.linearIndependent_iff.mp (pair_independent d min) t van)
  exact hφ (by rw [← eq,z,zero_dotProduct])

end
end MatrixAlgebras.R017773.Flags

