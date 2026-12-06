import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25549 : ∀ (n : ℕ) (Adj : Fin n → Fin n → Prop) (c : Fin n → ZMod 3) (K : Finset (Fin n)),
  (∀ x y, Adj x y → Adj y x) →
  (∀ x y, Adj x y → c x ≠ c y) →
  let c' : Fin n → ZMod 3 := fun z => if z ∈ K then c z - 1 else c z
  let δ : (Fin n → ZMod 3) → Fin n → Fin n → ℤ := fun d x y => if d y = d x + 1 then 1 else -1;
  ((∀ x y, Adj x y → c' x ≠ c' y) ↔ (∀ x y, Adj x y → x ∈ K → y ∉ K → c y = c x + 1)) ∧
  ((∀ x y, Adj x y → c' x ≠ c' y) →
    ∀ (L : ℕ) (w : ℕ → Fin n), w L = w 0 → (∀ i < L, Adj (w i) (w (i + 1))) →
      ∑ i ∈ Finset.range L, δ c' (w i) (w (i + 1)) = ∑ i ∈ Finset.range L, δ c (w i) (w (i + 1))) := by
  intro n Adj c K hsym hprop
  dsimp only
  have hz1 : ∀ a b : ZMod 3, a ≠ b → a - 1 ≠ b → b = a + 1 := by decide
  have hz2 : ∀ a : ZMod 3, a - 1 ≠ a + 1 := by decide
  have hz3 : ∀ a : ZMod 3, a + 1 ≠ a - 1 := by decide
  have hz4 : ∀ a b : ZMod 3, a ≠ b → a - 1 ≠ b - 1 := by decide
  have hz5 : ∀ a b : ZMod 3, (b - 1 = a - 1 + 1) ↔ (b = a + 1) := by decide
  have hz6 : ∀ a : ZMod 3, ¬(a + 1 = a - 1 + 1) := by decide
  have hz7 : ∀ a : ZMod 3, ¬(a = a + 1 + 1) := by decide
  have hz8 : ∀ a : ZMod 3, a - 1 = a + 1 + 1 := by decide
  have hiff : (∀ x y, Adj x y → (if x ∈ K then c x - 1 else c x) ≠ (if y ∈ K then c y - 1 else c y)) ↔
      (∀ x y, Adj x y → x ∈ K → y ∉ K → c y = c x + 1) := by
    constructor
    · intro hc' x y hxy hx hy
      have h1 := hc' x y hxy
      simp only [hx, hy, ↓reduceIte] at h1
      exact hz1 (c x) (c y) (hprop x y hxy) h1
    · intro hb x y hxy
      by_cases hx : x ∈ K <;> by_cases hy : y ∈ K
      · simp only [hx, hy, ↓reduceIte]
        exact hz4 (c x) (c y) (hprop x y hxy)
      · simp only [hx, hy, ↓reduceIte]
        rw [hb x y hxy hx hy]
        exact hz2 (c x)
      · simp only [hx, hy, ↓reduceIte]
        rw [hb y x (hsym x y hxy) hy hx]
        exact hz3 (c y)
      · simp only [hx, hy, ↓reduceIte]
        exact hprop x y hxy
  refine ⟨hiff, ?_⟩
  intro hc' L w hw hadj
  have hb := hiff.mp hc'
  let f : Fin n → ℤ := fun z => if z ∈ K then 2 else 0
  have hstep : ∀ x y, Adj x y →
      (if (if y ∈ K then c y - 1 else c y) = (if x ∈ K then c x - 1 else c x) + 1 then (1 : ℤ) else -1) -
      (if c y = c x + 1 then (1 : ℤ) else -1) = f y - f x := by
    intro x y hxy
    dsimp only [f]
    by_cases hx : x ∈ K <;> by_cases hy : y ∈ K
    · simp only [hx, hy, ↓reduceIte, hz5]
      ring
    · have hcy := hb x y hxy hx hy
      simp only [hx, hy, ↓reduceIte, hcy, hz6]
      norm_num
    · have hcx := hb y x (hsym x y hxy) hy hx
      simp only [hx, hy, ↓reduceIte, hcx, hz7, hz8]
      norm_num
    · simp only [hx, hy, ↓reduceIte]
      ring
  have hsum :
      (∑ i ∈ Finset.range L,
        if (if w (i + 1) ∈ K then c (w (i + 1)) - 1 else c (w (i + 1))) =
           (if w i ∈ K then c (w i) - 1 else c (w i)) + 1 then (1 : ℤ) else -1) -
      (∑ i ∈ Finset.range L,
        if c (w (i + 1)) = c (w i) + 1 then (1 : ℤ) else -1) = 0 := by
    rw [← Finset.sum_sub_distrib]
    have hcongr : ∀ i ∈ Finset.range L,
        ((if (if w (i + 1) ∈ K then c (w (i + 1)) - 1 else c (w (i + 1))) =
             (if w i ∈ K then c (w i) - 1 else c (w i)) + 1 then (1 : ℤ) else -1) -
         (if c (w (i + 1)) = c (w i) + 1 then (1 : ℤ) else -1)) =
        f (w (i + 1)) - f (w i) := by
      intro i hi
      exact hstep (w i) (w (i + 1)) (hadj i (Finset.mem_range.mp hi))
    rw [Finset.sum_congr rfl hcongr, Finset.sum_range_sub (fun i => f (w i)) L, hw, sub_self]
  exact sub_eq_zero.mp hsum
