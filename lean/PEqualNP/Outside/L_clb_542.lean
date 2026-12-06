import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_542 : ∀ (n e top : ℕ) (f : (Fin n → Bool) → Bool),
  e ≤ top → top ≤ n →
  (∀ x y : Fin n → Bool,
    e ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card →
    (Finset.univ.filter (fun i : Fin n => y i = true)).card ≤ top →
    (∀ i : Fin n, x i = true → y i = true) → f x = true → f y = true) →
  ∀ (l : ℕ) (M : PEqualNP.CircuitLowerBounds.Circuit),
  e ≤ l → l ≤ top → PEqualNP.MetaComplexity.Monotone2 M →
  (∀ x : Fin n → Bool,
    l ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card →
    (Finset.univ.filter (fun i : Fin n => x i = true)).card ≤ top →
    M.eval (List.ofFn x) = f x) →
  ∃ (Fm : PEqualNP.CircuitLowerBounds.Circuit) (o : Fin n → ℕ),
    PEqualNP.MetaComplexity.Monotone2 Fm ∧ Fm.size ≤ M.size ∧
    (∀ (i : Fin n) (x : Fin n → Bool),
      (Finset.univ.filter (fun p : Fin n => x p = true)).card = l → f x = true → x i = false →
      (Fm.wires (List.ofFn x)).getD (o i) false = true) ∧
    (∀ (i : Fin n) (y : Fin n → Bool),
      l + 1 ≤ (Finset.univ.filter (fun p : Fin n => y p = true)).card →
      (Finset.univ.filter (fun p : Fin n => y p = true)).card ≤ top → f y = false → y i = true →
      (Fm.wires (List.ofFn y)).getD (o i) false = false) := by
  intro n e top f het htn hmono l M hel hlt hM hMf
  refine ⟨M, fun _ => M.output, hM, le_refl _, ?_, ?_⟩
  · intro i x hx hfx _
    have h := hMf x (by omega) (by omega)
    exact h.trans hfx
  · intro i y hy1 hy2 hfy _
    have h := hMf y (by omega) hy2
    exact h.trans hfy
