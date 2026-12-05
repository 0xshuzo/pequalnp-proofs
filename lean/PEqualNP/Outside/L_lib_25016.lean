import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25016 : ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (u w x : Fin n),
  (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
  (¬ ∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v) →
  (∀ a b, adj a b = true → ∃ c : Fin n → Fin 3,
     ∀ u v, adj u v = true → ¬ (u = a ∧ v = b) → ¬ (u = b ∧ v = a) → c u ≠ c v) →
  adj u x = true → u ≠ w → adj u w = false →
  ∃ y, adj u y = true ∧ adj w y = false := by
  intro n adj u w x symm loopless impossible minimal ux uw _huw
  by_contra noWitness
  obtain ⟨c, proper⟩ := minimal u x ux
  have off (y : Fin n) (hy : adj u y = true) : y ≠ u := by
    intro e
    simpa [e, loopless] using hy
  have atU (y : Fin n) (hy : adj u y = true) : c w ≠ c y := by
    have wy : adj w y = true := by
      cases h : adj w y with
      | false => exact False.elim (noWitness ⟨y, hy, h⟩)
      | true => rfl
    exact proper w y wy (fun e => uw e.1.symm) (fun e => off y hy e.2)
  apply impossible
  refine ⟨fun v => if v = u then c w else c v, ?_⟩
  intro a b hab
  by_cases ha : a = u
  · subst a
    simpa [off b hab] using atU b hab
  by_cases hb : b = u
  · subst b
    have h : adj u a = true := (symm u a).trans hab
    simpa [ha] using (atU a h).symm
  simpa [ha, hb] using proper a b hab (fun e => ha e.1) (fun e => hb e.2)
