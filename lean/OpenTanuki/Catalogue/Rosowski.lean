import OpenTanuki.Catalogue.QuadraticAlgorithm

/-! Rosowski's commutative algorithms for matrix multiplication over a commutative ring. For an
even inner dimension `n`, the product of an `l × n` and an `n × m` matrix needs
`n (l m + l + m - 1) / 2` products of linear forms without divisions. For an odd inner dimension
`n ≥ 3` and `m ≥ 3`, splitting off three inner indices gives `n (l m + l + m - 1) / 2` products
when `m` is odd and `(n (l m + l + m - 1) + l - 1) / 2` products when `m` is even. -/

namespace OpenTanuki.StraightLine

open MvPolynomial Finset

variable {F : Type*} [CommRing F] {σ : Type*}

/-- Every polynomial of `S` is a linear combination of `r` products of pairs of linear
forms. -/
def QuadraticSpan (S : Set (MvPolynomial σ F)) (r : ℕ) : Prop :=
  ∃ a b : Fin r → MvPolynomial σ F, (∀ t, (a t).IsHomogeneous 1) ∧
    (∀ t, (b t).IsHomogeneous 1) ∧ S ⊆ Submodule.span F (Set.range fun t => a t * b t)

namespace QuadraticSpan

variable {S T : Set (MvPolynomial σ F)} {r s : ℕ}

/-- The products may be indexed by any finite type with at most `r` elements. -/
theorem of_fintype {ι : Type*} [Fintype ι] (hr : Fintype.card ι ≤ r)
    (a b : ι → MvPolynomial σ F) (ha : ∀ t, (a t).IsHomogeneous 1)
    (hb : ∀ t, (b t).IsHomogeneous 1)
    (hS : S ⊆ Submodule.span F (Set.range fun t => a t * b t)) : QuadraticSpan S r := by
  classical
  let e := Fintype.equivFin ι
  let a' : Fin r → MvPolynomial σ F := fun t =>
    if h : (t : ℕ) < Fintype.card ι then a (e.symm ⟨t, h⟩) else 0
  let b' : Fin r → MvPolynomial σ F := fun t =>
    if h : (t : ℕ) < Fintype.card ι then b (e.symm ⟨t, h⟩) else 0
  refine ⟨a', b', fun t => ?_, fun t => ?_, hS.trans (Submodule.span_mono ?_)⟩
  · simp only [a']
    split_ifs
    exacts [ha _, isHomogeneous_zero _ _ 1]
  · simp only [b']
    split_ifs
    exacts [hb _, isHomogeneous_zero _ _ 1]
  · rintro _ ⟨t, rfl⟩
    refine ⟨⟨e t, (e t).2.trans_le hr⟩, ?_⟩
    simp [a', b']

/-- Quadratic spans combine by adding their numbers of products. -/
theorem union (hS : QuadraticSpan S r) (hT : QuadraticSpan T s) : QuadraticSpan (S ∪ T) (r + s) := by
  obtain ⟨a, b, ha, hb, hSab⟩ := hS
  obtain ⟨a', b', ha', hb', hTab⟩ := hT
  refine of_fintype (ι := Fin r ⊕ Fin s) (by simp) (Sum.elim a a') (Sum.elim b b')
    (by rintro (t | t) <;> simp [ha, ha']) (by rintro (t | t) <;> simp [hb, hb']) ?_
  rintro f (hf | hf)
  · refine Submodule.span_mono ?_ (hSab hf)
    rintro _ ⟨t, rfl⟩
    exact ⟨.inl t, rfl⟩
  · refine Submodule.span_mono ?_ (hTab hf)
    rintro _ ⟨t, rfl⟩
    exact ⟨.inr t, rfl⟩

/-- A quadratic span contains the linear span of its polynomials. -/
theorem span (hS : QuadraticSpan S r) {T : Set (MvPolynomial σ F)}
    (hT : T ⊆ Submodule.span F S) : QuadraticSpan T r := by
  obtain ⟨a, b, ha, hb, hSab⟩ := hS
  exact ⟨a, b, ha, hb, hT.trans (Submodule.span_le.mpr hSab)⟩

end QuadraticSpan

theorem quadraticWithin_of_quadraticSpan {n d : ℕ} {f : Fin d → MvPolynomial (Fin n) F} {r : ℕ}
    (h : QuadraticSpan (Set.range f) r) : QuadraticWithin f r := by
  obtain ⟨a, b, ha, hb, hf⟩ := h
  exact ⟨a, b, ha, hb, fun k => hf ⟨k, rfl⟩⟩

section Blocks

/-- The products of Rosowski's algorithm for an even inner dimension. -/
private abbrev EvenIdx (l m h : ℕ) := ((Fin l ⊕ Fin l) ⊕ Fin m ⊕ Fin l × Fin m) × Fin h

variable {l m h : ℕ} (x : Fin l → Fin (h * 2) → MvPolynomial σ F)
  (y : Fin (h * 2) → Fin (m + 1) → MvPolynomial σ F)

/-- The left factors of Rosowski's algorithm for an even inner dimension. -/
private noncomputable def evenA : EvenIdx l m h → MvPolynomial σ F
  | (.inl (.inl i), k) => x i (finProdFinEquiv (k, 0))
  | (.inl (.inr i), k) => x i (finProdFinEquiv (k, 1))
  | (.inr (.inl j), k) => y (finProdFinEquiv (k, 1)) j.succ
  | (.inr (.inr (i, j)), k) => x i (finProdFinEquiv (k, 0)) + y (finProdFinEquiv (k, 1)) j.succ

/-- The right factors of Rosowski's algorithm for an even inner dimension. -/
private noncomputable def evenB : EvenIdx l m h → MvPolynomial σ F
  | (.inl (.inl i), k) => y (finProdFinEquiv (k, 0)) 0 + x i (finProdFinEquiv (k, 1))
  | (.inl (.inr i), k) => y (finProdFinEquiv (k, 1)) 0 - x i (finProdFinEquiv (k, 0))
  | (.inr (.inl j), k) => y (finProdFinEquiv (k, 0)) 0 + y (finProdFinEquiv (k, 0)) j.succ
  | (.inr (.inr (i, j)), k) =>
    x i (finProdFinEquiv (k, 1)) + y (finProdFinEquiv (k, 0)) 0 + y (finProdFinEquiv (k, 0)) j.succ

/-- The product with index `t` of Rosowski's algorithm for an even inner dimension. -/
private noncomputable def evenP (t : EvenIdx l m h) : MvPolynomial σ F := evenA x y t * evenB x y t

/-- Rosowski's algorithm for an even inner dimension: the products `x y` of an `l × 2h` and a
`2h × (m + 1)` matrix of linear forms lie in a quadratic span of `(l (m + 1) + l + m) h`
products, without divisions. -/
theorem quadraticSpan_even (hx : ∀ i b, (x i b).IsHomogeneous 1)
    (hy : ∀ b j, (y b j).IsHomogeneous 1) :
    QuadraticSpan (Set.range fun q : Fin l × Fin (m + 1) => ∑ b, x q.1 b * y b q.2)
      ((l * (m + 1) + l + m) * h) := by
  classical
  refine QuadraticSpan.of_fintype (ι := EvenIdx l m h) (le_of_eq ?_) (evenA x y) (evenB x y)
    ?_ ?_ ?_
  · simp only [EvenIdx, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    ring
  · rintro ⟨((i | i) | j | ⟨i, j⟩), k⟩ <;> simp only [evenA]
    · exact hx _ _
    · exact hx _ _
    · exact hy _ _
    · exact (hx _ _).add (hy _ _)
  · rintro ⟨((i | i) | j | ⟨i, j⟩), k⟩ <;> simp only [evenB]
    · exact (hy _ _).add (hx _ _)
    · exact (hy _ _).sub (hx _ _)
    · exact (hy _ _).add (hy _ _)
    · exact ((hx _ _).add (hy _ _)).add (hy _ _)
  have hm (t : EvenIdx l m h) : evenP x y t ∈
      Submodule.span F (Set.range fun t => evenA x y t * evenB x y t) :=
    Submodule.subset_span ⟨t, rfl⟩
  rintro _ ⟨⟨i, j⟩, rfl⟩
  have hsum : ∑ b, x i b * y b j = ∑ k : Fin h,
      (x i (finProdFinEquiv (k, 0)) * y (finProdFinEquiv (k, 0)) j +
        x i (finProdFinEquiv (k, 1)) * y (finProdFinEquiv (k, 1)) j) := by
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two]
  simp only
  rw [hsum]
  refine Submodule.sum_mem _ fun k _ => ?_
  induction j using Fin.cases with
  | zero =>
    have he : x i (finProdFinEquiv (k, 0)) * y (finProdFinEquiv (k, 0)) 0 +
        x i (finProdFinEquiv (k, 1)) * y (finProdFinEquiv (k, 1)) 0 =
        evenP x y (.inl (.inl i), k) + evenP x y (.inl (.inr i), k) := by
      simp only [evenP, evenA, evenB]
      ring
    rw [he]
    exact Submodule.add_mem _ (hm _) (hm _)
  | succ j =>
    have he : x i (finProdFinEquiv (k, 0)) * y (finProdFinEquiv (k, 0)) j.succ +
        x i (finProdFinEquiv (k, 1)) * y (finProdFinEquiv (k, 1)) j.succ =
        evenP x y (.inr (.inr (i, j)), k) - evenP x y (.inl (.inl i), k) -
          evenP x y (.inr (.inl j), k) := by
      simp only [evenP, evenA, evenB]
      ring
    rw [he]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ (hm _) (hm _)) (hm _)

end Blocks

section Three

/-- The products of Rosowski's block for three inner indices and an odd number of columns. -/
private abbrev OddIdx (l g : ℕ) :=
  (Fin l ⊕ Fin l ⊕ Fin l ⊕ Fin l ⊕ Fin l ⊕ Fin l) ⊕ (Unit ⊕ Unit ⊕ Unit) ⊕
    (Fin l × Fin g ⊕ Fin l × Fin g ⊕ Fin l × Fin g) ⊕ (Fin g ⊕ Fin g ⊕ Fin g)

variable {l g : ℕ} (x : Fin l → Fin 3 → MvPolynomial σ F)
  (y : Fin 3 → Fin (3 + g * 2) → MvPolynomial σ F)

/-- An entry of one of the three base columns. -/
private abbrev yB (r c : Fin 3) : MvPolynomial σ F := y r (Fin.castAdd (g * 2) c)

/-- An entry of the first column of pair `t`. -/
private abbrev yJ (r : Fin 3) (t : Fin g) : MvPolynomial σ F :=
  y r (Fin.natAdd 3 (finProdFinEquiv (t, 0)))

/-- An entry of the second column of pair `t`. -/
private abbrev yK (r : Fin 3) (t : Fin g) : MvPolynomial σ F :=
  y r (Fin.natAdd 3 (finProdFinEquiv (t, 1)))

/-- The left factors of Rosowski's block. -/
private noncomputable def oddA : OddIdx l g → MvPolynomial σ F
  | .inl (.inl i) => x i 0 + yB y 1 0
  | .inl (.inr (.inl i)) => x i 0 + yB y 2 0
  | .inl (.inr (.inr (.inl i))) => x i 1 + yB y 2 1
  | .inl (.inr (.inr (.inr (.inl i)))) => x i 0
  | .inl (.inr (.inr (.inr (.inr (.inl i))))) => x i 1
  | .inl (.inr (.inr (.inr (.inr (.inr i))))) => x i 2
  | .inr (.inl (.inl _)) => yB y 0 1
  | .inr (.inl (.inr (.inl _))) => yB y 0 2
  | .inr (.inl (.inr (.inr _))) => yB y 1 2
  | .inr (.inr (.inl (.inl (i, t)))) => x i 0 + yB y 1 0 - yJ y 1 t
  | .inr (.inr (.inl (.inr (.inl (i, t))))) => x i 0 + yB y 2 0 - yJ y 2 t
  | .inr (.inr (.inl (.inr (.inr (i, t))))) => x i 1 + yB y 2 1 + yJ y 2 t - yK y 2 t
  | .inr (.inr (.inr (.inl t))) => yB y 1 0 - yJ y 1 t
  | .inr (.inr (.inr (.inr (.inl t)))) => yB y 2 0 - yJ y 2 t
  | .inr (.inr (.inr (.inr (.inr t)))) => yB y 2 1 + yJ y 2 t - yK y 2 t

/-- The right factors of Rosowski's block. -/
private noncomputable def oddB : OddIdx l g → MvPolynomial σ F
  | .inl (.inl i) => x i 1 + yB y 0 1
  | .inl (.inr (.inl i)) => x i 2 + yB y 0 2
  | .inl (.inr (.inr (.inl i))) => x i 2 + yB y 1 2
  | .inl (.inr (.inr (.inr (.inl i)))) => yB y 0 0 - yB y 0 1 - yB y 0 2 - x i 1 - x i 2
  | .inl (.inr (.inr (.inr (.inr (.inl i))))) => yB y 1 1 - yB y 1 0 - yB y 1 2 - x i 0 - x i 2
  | .inl (.inr (.inr (.inr (.inr (.inr i))))) => yB y 2 2 - yB y 2 0 - yB y 2 1 - x i 0 - x i 1
  | .inr (.inl (.inl _)) => yB y 1 0
  | .inr (.inl (.inr (.inl _))) => yB y 2 0
  | .inr (.inl (.inr (.inr _))) => yB y 2 1
  | .inr (.inr (.inl (.inl (i, t)))) => yJ y 0 t - x i 1 - yB y 0 1 - yK y 0 t
  | .inr (.inr (.inl (.inr (.inl (i, t))))) => yK y 0 t - x i 2 - yB y 0 2
  | .inr (.inr (.inl (.inr (.inr (i, t))))) => yK y 1 t - x i 2 - yB y 1 2
  | .inr (.inr (.inr (.inl t))) => yJ y 0 t - yB y 0 1 - yK y 0 t
  | .inr (.inr (.inr (.inr (.inl t)))) => yK y 0 t - yB y 0 2
  | .inr (.inr (.inr (.inr (.inr t)))) => yK y 1 t - yB y 1 2

/-- The product with index `t` of Rosowski's block. -/
private noncomputable def oddP (t : OddIdx l g) : MvPolynomial σ F := oddA x y t * oddB x y t

private theorem oddA_isHomogeneous (hx : ∀ i b, (x i b).IsHomogeneous 1)
    (hy : ∀ b j, (y b j).IsHomogeneous 1) (t : OddIdx l g) : (oddA x y t).IsHomogeneous 1 :=
  match t with
  | .inl (.inl i) => by simp only [oddA]; exact ((hx i 0).add (hy _ _))
  | .inl (.inr (.inl i)) => by simp only [oddA]; exact ((hx i 0).add (hy _ _))
  | .inl (.inr (.inr (.inl i))) => by simp only [oddA]; exact ((hx i 1).add (hy _ _))
  | .inl (.inr (.inr (.inr (.inl i)))) => by simp only [oddA]; exact (hx i 0)
  | .inl (.inr (.inr (.inr (.inr (.inl i))))) => by simp only [oddA]; exact (hx i 1)
  | .inl (.inr (.inr (.inr (.inr (.inr i))))) => by simp only [oddA]; exact (hx i 2)
  | .inr (.inl (.inl _)) => by simp only [oddA]; exact (hy _ _)
  | .inr (.inl (.inr (.inl _))) => by simp only [oddA]; exact (hy _ _)
  | .inr (.inl (.inr (.inr _))) => by simp only [oddA]; exact (hy _ _)
  | .inr (.inr (.inl (.inl (i, t)))) => by simp only [oddA]; exact (((hx i 0).add (hy _ _)).sub (hy _ _))
  | .inr (.inr (.inl (.inr (.inl (i, t))))) => by simp only [oddA]; exact (((hx i 0).add (hy _ _)).sub (hy _ _))
  | .inr (.inr (.inl (.inr (.inr (i, t))))) => by simp only [oddA]; exact ((((hx i 1).add (hy _ _)).add (hy _ _)).sub (hy _ _))
  | .inr (.inr (.inr (.inl t))) => by simp only [oddA]; exact ((hy _ _).sub (hy _ _))
  | .inr (.inr (.inr (.inr (.inl t)))) => by simp only [oddA]; exact ((hy _ _).sub (hy _ _))
  | .inr (.inr (.inr (.inr (.inr t)))) => by simp only [oddA]; exact (((hy _ _).add (hy _ _)).sub (hy _ _))

private theorem oddB_isHomogeneous (hx : ∀ i b, (x i b).IsHomogeneous 1)
    (hy : ∀ b j, (y b j).IsHomogeneous 1) (t : OddIdx l g) : (oddB x y t).IsHomogeneous 1 :=
  match t with
  | .inl (.inl i) => by simp only [oddB]; exact ((hx i 1).add (hy _ _))
  | .inl (.inr (.inl i)) => by simp only [oddB]; exact ((hx i 2).add (hy _ _))
  | .inl (.inr (.inr (.inl i))) => by simp only [oddB]; exact ((hx i 2).add (hy _ _))
  | .inl (.inr (.inr (.inr (.inl i)))) => by simp only [oddB]; exact (((((hy _ _).sub (hy _ _)).sub (hy _ _)).sub (hx i 1)).sub (hx i 2))
  | .inl (.inr (.inr (.inr (.inr (.inl i))))) => by simp only [oddB]; exact (((((hy _ _).sub (hy _ _)).sub (hy _ _)).sub (hx i 0)).sub (hx i 2))
  | .inl (.inr (.inr (.inr (.inr (.inr i))))) => by simp only [oddB]; exact (((((hy _ _).sub (hy _ _)).sub (hy _ _)).sub (hx i 0)).sub (hx i 1))
  | .inr (.inl (.inl _)) => by simp only [oddB]; exact (hy _ _)
  | .inr (.inl (.inr (.inl _))) => by simp only [oddB]; exact (hy _ _)
  | .inr (.inl (.inr (.inr _))) => by simp only [oddB]; exact (hy _ _)
  | .inr (.inr (.inl (.inl (i, t)))) => by simp only [oddB]; exact ((((hy _ _).sub (hx i 1)).sub (hy _ _)).sub (hy _ _))
  | .inr (.inr (.inl (.inr (.inl (i, t))))) => by simp only [oddB]; exact (((hy _ _).sub (hx i 2)).sub (hy _ _))
  | .inr (.inr (.inl (.inr (.inr (i, t))))) => by simp only [oddB]; exact (((hy _ _).sub (hx i 2)).sub (hy _ _))
  | .inr (.inr (.inr (.inl t))) => by simp only [oddB]; exact (((hy _ _).sub (hy _ _)).sub (hy _ _))
  | .inr (.inr (.inr (.inr (.inl t)))) => by simp only [oddB]; exact ((hy _ _).sub (hy _ _))
  | .inr (.inr (.inr (.inr (.inr t)))) => by simp only [oddB]; exact ((hy _ _).sub (hy _ _))

/-- Rosowski's block for three inner indices and an odd number `3 + 2g` of columns: the products
`x y` of an `l × 3` and a `3 × (3 + 2g)` matrix of linear forms, together with the polynomials
`(x i 0 + y 1 0) (x i 1 + y 0 1) - y 0 1 y 1 0`, lie in a quadratic span of
`6 l + 3 + 3 (l + 1) g` products. -/
theorem quadraticSpan_three_odd (hx : ∀ i b, (x i b).IsHomogeneous 1)
    (hy : ∀ b j, (y b j).IsHomogeneous 1) :
    QuadraticSpan (Set.range (fun q : Fin l × Fin (3 + g * 2) => ∑ b, x q.1 b * y b q.2) ∪
      Set.range fun i => (x i 0 + y 1 (Fin.castAdd (g * 2) 0)) * (x i 1 + y 0 (Fin.castAdd (g * 2) 1)) -
        y 0 (Fin.castAdd (g * 2) 1) * y 1 (Fin.castAdd (g * 2) 0))
      (6 * l + 3 + 3 * (l + 1) * g) := by
  classical
  refine QuadraticSpan.of_fintype (ι := OddIdx l g) (le_of_eq ?_) (oddA x y) (oddB x y)
    (oddA_isHomogeneous x y hx hy) (oddB_isHomogeneous x y hx hy) ?_
  · simp only [OddIdx, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    ring
  have hm (t : OddIdx l g) : oddP x y t ∈
      Submodule.span F (Set.range fun t => oddA x y t * oddB x y t) :=
    Submodule.subset_span ⟨t, rfl⟩
  rintro _ (⟨⟨i, j⟩, rfl⟩ | ⟨i, rfl⟩)
  swap
  · have he : (x i 0 + y 1 (Fin.castAdd (g * 2) 0)) * (x i 1 + y 0 (Fin.castAdd (g * 2) 1)) -
        y 0 (Fin.castAdd (g * 2) 1) * y 1 (Fin.castAdd (g * 2) 0) =
        oddP x y (.inl (.inl i)) - oddP x y (.inr (.inl (.inl ()))) := by
      simp only [oddP, oddA, oddB]
    beta_reduce
    rw [he]
    exact Submodule.sub_mem _ (hm _) (hm _)
  simp only [Fin.sum_univ_three]
  induction j using Fin.addCases with
  | left c =>
    rcases (by decide : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2) c with rfl | rfl | rfl
    · have he : x i 0 * yB y 0 0 + x i 1 * yB y 1 0 + x i 2 * yB y 2 0 =
          oddP x y (.inl (.inr (.inr (.inr (.inl i))))) + oddP x y (.inl (.inl i)) +
          oddP x y (.inl (.inr (.inl i))) - oddP x y (.inr (.inl (.inl ()))) -
          oddP x y (.inr (.inl (.inr (.inl ())))) := by
        simp only [oddP, oddA, oddB]
        ring
      rw [he]
      repeat' first | apply Submodule.add_mem | apply Submodule.sub_mem | exact hm _
    · have he : x i 0 * yB y 0 1 + x i 1 * yB y 1 1 + x i 2 * yB y 2 1 =
          oddP x y (.inl (.inr (.inr (.inr (.inr (.inl i)))))) + oddP x y (.inl (.inl i)) +
          oddP x y (.inl (.inr (.inr (.inl i)))) - oddP x y (.inr (.inl (.inl ()))) -
          oddP x y (.inr (.inl (.inr (.inr ())))) := by
        simp only [oddP, oddA, oddB]
        ring
      rw [he]
      repeat' first | apply Submodule.add_mem | apply Submodule.sub_mem | exact hm _
    · have he : x i 0 * yB y 0 2 + x i 1 * yB y 1 2 + x i 2 * yB y 2 2 =
          oddP x y (.inl (.inr (.inr (.inr (.inr (.inr i)))))) + oddP x y (.inl (.inr (.inl i))) +
          oddP x y (.inl (.inr (.inr (.inl i)))) - oddP x y (.inr (.inl (.inr (.inl ())))) -
          oddP x y (.inr (.inl (.inr (.inr ())))) := by
        simp only [oddP, oddA, oddB]
        ring
      rw [he]
      repeat' first | apply Submodule.add_mem | apply Submodule.sub_mem | exact hm _
  | right q =>
    obtain ⟨⟨t, e⟩, rfl⟩ := finProdFinEquiv.surjective q
    rcases (by decide : ∀ e : Fin 2, e = 0 ∨ e = 1) e with rfl | rfl
    · have he : x i 0 * yJ y 0 t + x i 1 * yJ y 1 t + x i 2 * yJ y 2 t =
          oddP x y (.inl (.inl i)) + oddP x y (.inl (.inr (.inl i))) +
          oddP x y (.inr (.inr (.inl (.inl (i, t))))) +
          oddP x y (.inr (.inr (.inl (.inr (.inl (i, t)))))) -
          oddP x y (.inr (.inl (.inl ()))) - oddP x y (.inr (.inl (.inr (.inl ())))) -
          oddP x y (.inr (.inr (.inr (.inl t)))) - oddP x y (.inr (.inr (.inr (.inr (.inl t))))) := by
        simp only [oddP, oddA, oddB]
        ring
      rw [he]
      repeat' first | apply Submodule.add_mem | apply Submodule.sub_mem | exact hm _
    · have he : x i 0 * yK y 0 t + x i 1 * yK y 1 t + x i 2 * yK y 2 t =
          oddP x y (.inl (.inr (.inl i))) + oddP x y (.inl (.inr (.inr (.inl i)))) +
          oddP x y (.inr (.inr (.inl (.inr (.inl (i, t)))))) +
          oddP x y (.inr (.inr (.inl (.inr (.inr (i, t)))))) -
          oddP x y (.inr (.inl (.inr (.inl ())))) - oddP x y (.inr (.inl (.inr (.inr ())))) -
          oddP x y (.inr (.inr (.inr (.inr (.inl t))))) -
          oddP x y (.inr (.inr (.inr (.inr (.inr t))))) := by
        simp only [oddP, oddA, oddB]
        ring
      rw [he]
      repeat' first | apply Submodule.add_mem | apply Submodule.sub_mem | exact hm _

end Three


section ThreeEven

variable {l g : ℕ} (x : Fin l → Fin 3 → MvPolynomial σ F)
  (y : Fin 3 → Fin (4 + g * 2) → MvPolynomial σ F)

/-- The `3 + 2g` columns other than column `3` among `4 + 2g` columns. -/
private def skipThree (g : ℕ) (j : Fin (3 + g * 2)) : Fin (4 + g * 2) :=
  Fin.addCases (motive := fun _ => Fin (4 + g * 2)) (fun c => Fin.castAdd (g * 2) c.castSucc)
    (fun q => Fin.natAdd 4 q) j

/-- The left factors of the three products added for column `3`. -/
private noncomputable def colA : Fin l ⊕ Fin l ⊕ Unit → MvPolynomial σ F
  | .inl i => x i 0 + y 1 (Fin.castAdd (g * 2) (Fin.castSucc 0)) - y 1 (Fin.castAdd (g * 2) (Fin.last 3))
  | .inr (.inl i) => x i 2
  | .inr (.inr _) => y 1 (Fin.castAdd (g * 2) (Fin.castSucc 0)) - y 1 (Fin.castAdd (g * 2) (Fin.last 3))

/-- The right factors of the three products added for column `3`. -/
private noncomputable def colB : Fin l ⊕ Fin l ⊕ Unit → MvPolynomial σ F
  | .inl i => y 0 (Fin.castAdd (g * 2) (Fin.last 3)) - x i 1 - y 0 (Fin.castAdd (g * 2) (Fin.castSucc 1))
  | .inr (.inl _) => y 2 (Fin.castAdd (g * 2) (Fin.last 3))
  | .inr (.inr _) => y 0 (Fin.castAdd (g * 2) (Fin.last 3)) - y 0 (Fin.castAdd (g * 2) (Fin.castSucc 1))

/-- Rosowski's block for three inner indices and an even number `4 + 2g` of columns: the
products `x y` of an `l × 3` and a `3 × (4 + 2g)` matrix of linear forms lie in a quadratic span
of `6 l + 3 + 3 (l + 1) g + 2 l + 1` products. -/
theorem quadraticSpan_three_even (hx : ∀ i b, (x i b).IsHomogeneous 1)
    (hy : ∀ b j, (y b j).IsHomogeneous 1) :
    QuadraticSpan (Set.range fun q : Fin l × Fin (4 + g * 2) => ∑ b, x q.1 b * y b q.2)
      (6 * l + 3 + 3 * (l + 1) * g + (2 * l + 1)) := by
  classical
  have h1 := quadraticSpan_three_odd x (fun r j => y r (skipThree g j)) hx (fun _ _ => hy _ _)
  have h3 : QuadraticSpan (Set.range fun t => colA x y t * colB x y t) (2 * l + 1) := by
    refine QuadraticSpan.of_fintype (le_of_eq ?_) _ _ ?_ ?_ Submodule.subset_span
    · simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
      ring
    · rintro (i | i | _) <;> simp only [colA]
      · exact ((hx i 0).add (hy _ _)).sub (hy _ _)
      · exact hx i 2
      · exact (hy _ _).sub (hy _ _)
    · rintro (i | i | _) <;> simp only [colB]
      · exact ((hy _ _).sub (hx i 1)).sub (hy _ _)
      · exact hy _ _
      · exact (hy _ _).sub (hy _ _)
  refine (h1.union h3).span ?_
  rintro _ ⟨⟨i, j⟩, rfl⟩
  induction j using Fin.addCases with
  | left c =>
    induction c using Fin.lastCases with
    | last =>
      show ∑ b, x i b * y b (Fin.castAdd (g * 2) (Fin.last 3)) ∈ _
      have he : ∑ b, x i b * y b (Fin.castAdd (g * 2) (Fin.last 3)) =
          ((x i 0 + y 1 (skipThree g (Fin.castAdd (g * 2) 0))) *
            (x i 1 + y 0 (skipThree g (Fin.castAdd (g * 2) 1))) -
            y 0 (skipThree g (Fin.castAdd (g * 2) 1)) * y 1 (skipThree g (Fin.castAdd (g * 2) 0))) +
          colA x y (.inl i) * colB x y (.inl i) +
          colA x y (.inr (.inl i)) * colB x y (.inr (.inl i)) -
          colA x y (.inr (.inr ())) * colB x y (.inr (.inr ())) := by
        simp only [Fin.sum_univ_three, colA, colB, skipThree, Fin.addCases_left]
        ring
      rw [he]
      refine Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.subset_span (Or.inl (Or.inr ⟨i, rfl⟩)))
        (Submodule.subset_span (Or.inr ⟨.inl i, rfl⟩)))
        (Submodule.subset_span (Or.inr ⟨.inr (.inl i), rfl⟩)))
        (Submodule.subset_span (Or.inr ⟨.inr (.inr ()), rfl⟩))
    | cast c =>
      exact Submodule.subset_span (Or.inl (Or.inl ⟨(i, Fin.castAdd (g * 2) c), by
        simp only [skipThree, Fin.addCases_left]⟩))
  | right q =>
    exact Submodule.subset_span (Or.inl (Or.inl ⟨(i, Fin.natAdd 3 q), by
      simp only [skipThree, Fin.addCases_right]⟩))

end ThreeEven

section MatMul

/-- Rosowski's algorithm for an odd inner dimension `3 + 2h` and an odd number `3 + 2g` of
columns: `⟨l, 3 + 2h, 3 + 2g⟩` has a quadratic algorithm with
`6 l + 3 + 3 (l + 1) g + (l (3 + 2g) + l + 2 + 2g) h` products over every commutative ring. -/
theorem quadraticWithin_matMul_rosowski_odd (l h g : ℕ) :
    QuadraticWithin (Tensor.matMul l (3 + h * 2) (3 + g * 2) : Tensor _ _ _ F).bilinearPolynomial
      (6 * l + 3 + 3 * (l + 1) * g + (l * (2 + g * 2 + 1) + l + (2 + g * 2)) * h) := by
  classical
  let N := l * (3 + h * 2) + (3 + h * 2) * (3 + g * 2)
  let x : Fin l → Fin (3 + h * 2) → MvPolynomial (Fin N) F := fun i b =>
    X (Fin.castAdd ((3 + h * 2) * (3 + g * 2)) (finProdFinEquiv (i, b)))
  let y : Fin (3 + h * 2) → Fin (3 + g * 2) → MvPolynomial (Fin N) F := fun b j =>
    X (Fin.natAdd (l * (3 + h * 2)) (finProdFinEquiv (b, j)))
  have hc : 3 + g * 2 = 2 + g * 2 + 1 := by omega
  have h1 := quadraticSpan_three_odd (fun i b => x i (Fin.castAdd (h * 2) b))
    (fun b j => y (Fin.castAdd (h * 2) b) j) (fun _ _ => isHomogeneous_X F _)
    (fun _ _ => isHomogeneous_X F _)
  have h2 := quadraticSpan_even (m := 2 + g * 2) (fun i b => x i (Fin.natAdd 3 b))
    (fun b j => y (Fin.natAdd 3 b) (Fin.cast hc.symm j)) (fun _ _ => isHomogeneous_X F _)
    (fun _ _ => isHomogeneous_X F _)
  refine quadraticWithin_of_quadraticSpan ((h1.union h2).span ?_)
  rintro _ ⟨o, rfl⟩
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective o
  rw [matMul_bilinearPolynomial, Fin.sum_univ_add]
  refine Submodule.add_mem _ (Submodule.subset_span (Or.inl (Or.inl ⟨(i, j), rfl⟩)))
    (Submodule.subset_span (Or.inr ⟨(i, Fin.cast hc j), ?_⟩))
  simp only [x, y, Fin.cast_cast, Fin.cast_eq_self]

/-- Rosowski's bound for an odd inner dimension and an odd number of columns: over every
commutative ring, `⟨l, n, m⟩` with `n, m ≥ 3` odd has a quadratic algorithm with
`n (l m + l + m - 1) / 2` products. -/
theorem quadraticComplexity_matMul_rosowski_odd_le (F : Type*) [CommRing F] (l n m c : ℕ)
    (hn : n % 2 = 1) (hn3 : 3 ≤ n) (hm : m % 2 = 1) (hm3 : 3 ≤ m)
    (hc : n * (l * m + l + m - 1) / 2 ≤ c) :
    quadraticComplexity (Tensor.matMul l n m : Tensor _ _ _ F).bilinearPolynomial ≤ c := by
  obtain ⟨h, rfl⟩ : ∃ h, n = 3 + h * 2 := ⟨(n - 3) / 2, by omega⟩
  obtain ⟨g, rfl⟩ : ∃ g, m = 3 + g * 2 := ⟨(m - 3) / 2, by omega⟩
  refine (quadraticComplexity_le (quadraticWithin_matMul_rosowski_odd l h g)).trans
    (le_trans (le_of_eq ?_) hc)
  have he : l * (3 + g * 2) + l + (3 + g * 2) - 1 = l * (3 + g * 2) + l + (2 + g * 2) := by
    generalize l * (3 + g * 2) = A
    omega
  rw [he]
  have hk : (3 + h * 2) * (l * (3 + g * 2) + l + (2 + g * 2)) =
      2 * (6 * l + 3 + 3 * (l + 1) * g + (l * (2 + g * 2 + 1) + l + (2 + g * 2)) * h) := by
    ring
  rw [hk, Nat.mul_div_cancel_left _ two_pos]

/-- Over every field, Rosowski's algorithm for an odd inner dimension and an odd number of
columns gives a program with divisions with `n (l m + l + m - 1) / 2` products and no
divisions. -/
theorem divisionComplexity_matMul_rosowski_odd_le (K : Type*) [Field K] (l n m c : ℕ)
    (hn : n % 2 = 1) (hn3 : 3 ≤ n) (hm : m % 2 = 1) (hm3 : 3 ≤ m)
    (hc : n * (l * m + l + m - 1) / 2 ≤ c) :
    Division.complexity Division.Costs.multiplicative
      (fun k => algebraMap (MvPolynomial (Fin (l * n + n * m)) K) (Division.RatFun (l * n + n * m) K)
        ((Tensor.matMul l n m : Tensor _ _ _ K).bilinearPolynomial k)) ≤ c := by
  obtain ⟨h, rfl⟩ : ∃ h, n = 3 + h * 2 := ⟨(n - 3) / 2, by omega⟩
  obtain ⟨g, rfl⟩ : ∃ g, m = 3 + g * 2 := ⟨(m - 3) / 2, by omega⟩
  refine (quadraticWithin_matMul_rosowski_odd l h g).divisionComplexity_le.trans
    (le_trans (le_of_eq ?_) hc)
  have he : l * (3 + g * 2) + l + (3 + g * 2) - 1 = l * (3 + g * 2) + l + (2 + g * 2) := by
    generalize l * (3 + g * 2) = A
    omega
  rw [he]
  have hk : (3 + h * 2) * (l * (3 + g * 2) + l + (2 + g * 2)) =
      2 * (6 * l + 3 + 3 * (l + 1) * g + (l * (2 + g * 2 + 1) + l + (2 + g * 2)) * h) := by
    ring
  rw [hk, Nat.mul_div_cancel_left _ two_pos]

/-- Rosowski's algorithm for an odd inner dimension `3 + 2h` and an even number `4 + 2g` of
columns: `⟨l, 3 + 2h, 4 + 2g⟩` has a quadratic algorithm with
`6 l + 3 + 3 (l + 1) g + 2 l + 1 + (l (4 + 2g) + l + 3 + 2g) h` products over every commutative
ring. -/
theorem quadraticWithin_matMul_rosowski_odd_even (l h g : ℕ) :
    QuadraticWithin (Tensor.matMul l (3 + h * 2) (4 + g * 2) : Tensor _ _ _ F).bilinearPolynomial
      (6 * l + 3 + 3 * (l + 1) * g + (2 * l + 1) +
        (l * (3 + g * 2 + 1) + l + (3 + g * 2)) * h) := by
  classical
  let N := l * (3 + h * 2) + (3 + h * 2) * (4 + g * 2)
  let x : Fin l → Fin (3 + h * 2) → MvPolynomial (Fin N) F := fun i b =>
    X (Fin.castAdd ((3 + h * 2) * (4 + g * 2)) (finProdFinEquiv (i, b)))
  let y : Fin (3 + h * 2) → Fin (4 + g * 2) → MvPolynomial (Fin N) F := fun b j =>
    X (Fin.natAdd (l * (3 + h * 2)) (finProdFinEquiv (b, j)))
  have hc : 4 + g * 2 = 3 + g * 2 + 1 := by omega
  have h1 := quadraticSpan_three_even (fun i b => x i (Fin.castAdd (h * 2) b))
    (fun b j => y (Fin.castAdd (h * 2) b) j) (fun _ _ => isHomogeneous_X F _)
    (fun _ _ => isHomogeneous_X F _)
  have h2 := quadraticSpan_even (m := 3 + g * 2) (fun i b => x i (Fin.natAdd 3 b))
    (fun b j => y (Fin.natAdd 3 b) (Fin.cast hc.symm j)) (fun _ _ => isHomogeneous_X F _)
    (fun _ _ => isHomogeneous_X F _)
  refine quadraticWithin_of_quadraticSpan ((h1.union h2).span ?_)
  rintro _ ⟨o, rfl⟩
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective o
  rw [matMul_bilinearPolynomial, Fin.sum_univ_add]
  refine Submodule.add_mem _ (Submodule.subset_span (Or.inl ⟨(i, j), rfl⟩))
    (Submodule.subset_span (Or.inr ⟨(i, Fin.cast hc j), ?_⟩))
  simp only [x, y, Fin.cast_cast, Fin.cast_eq_self]

private theorem rosowski_odd_even_count (l h g : ℕ) :
    6 * l + 3 + 3 * (l + 1) * g + (2 * l + 1) + (l * (3 + g * 2 + 1) + l + (3 + g * 2)) * h =
      ((3 + h * 2) * (l * (4 + g * 2) + l + (4 + g * 2) - 1) + l - 1) / 2 := by
  have he : l * (4 + g * 2) + l + (4 + g * 2) - 1 = l * (4 + g * 2) + l + (3 + g * 2) := by
    generalize l * (4 + g * 2) = A
    omega
  rw [he]
  have key : (3 + h * 2) * (l * (4 + g * 2) + l + (3 + g * 2)) + l =
      2 * (6 * l + 3 + 3 * (l + 1) * g + (2 * l + 1) +
        (l * (3 + g * 2 + 1) + l + (3 + g * 2)) * h) + 1 := by
    ring
  generalize (3 + h * 2) * (l * (4 + g * 2) + l + (3 + g * 2)) = P at key ⊢
  generalize 6 * l + 3 + 3 * (l + 1) * g + (2 * l + 1) +
    (l * (3 + g * 2 + 1) + l + (3 + g * 2)) * h = C at key ⊢
  omega

/-- Rosowski's bound for an odd inner dimension and an even number of columns: over every
commutative ring, `⟨l, n, m⟩` with `n ≥ 3` odd and `m ≥ 4` even has a quadratic algorithm with
`(n (l m + l + m - 1) + l - 1) / 2` products. -/
theorem quadraticComplexity_matMul_rosowski_odd_even_le (F : Type*) [CommRing F] (l n m c : ℕ)
    (hn : n % 2 = 1) (hn3 : 3 ≤ n) (hm : m % 2 = 0) (hm4 : 4 ≤ m)
    (hc : (n * (l * m + l + m - 1) + l - 1) / 2 ≤ c) :
    quadraticComplexity (Tensor.matMul l n m : Tensor _ _ _ F).bilinearPolynomial ≤ c := by
  obtain ⟨h, rfl⟩ : ∃ h, n = 3 + h * 2 := ⟨(n - 3) / 2, by omega⟩
  obtain ⟨g, rfl⟩ : ∃ g, m = 4 + g * 2 := ⟨(m - 4) / 2, by omega⟩
  exact (quadraticComplexity_le (quadraticWithin_matMul_rosowski_odd_even l h g)).trans
    (le_trans (le_of_eq (rosowski_odd_even_count l h g)) hc)

end MatMul

end OpenTanuki.StraightLine
