import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24629 : (
  ∀ C : (k : ℕ) → (Fin k → Fin k → Bool) → Prop,
    (∀ (n1 n2 m : ℕ) (adj1 : Fin n1 → Fin n1 → Bool) (adj2 : Fin n2 → Fin n2 → Bool)
        (adjH : Fin m → Fin m → Bool) (f1 : Fin n1 → Fin m) (f2 : Fin n2 → Fin m)
        (x1 y1 : Fin n1) (x2 y2 : Fin n2),
        C n1 adj1 → C n2 adj2 →
        (∀ u v, adjH u v = adjH v u) → (∀ u, adjH u u = false) →
        adj1 x1 y1 = true → adj2 x2 y2 = true → f1 x1 = f2 x2 →
        (∀ u v, adj1 u v = true → ¬ (u = x1 ∧ v = y1) → ¬ (u = y1 ∧ v = x1) → adjH (f1 u) (f1 v) = true) →
        (∀ u v, adj2 u v = true → ¬ (u = x2 ∧ v = y2) → ¬ (u = y2 ∧ v = x2) → adjH (f2 u) (f2 v) = true) →
        adjH (f1 y1) (f2 y2) = true →
        C m adjH) →
    ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (a b c : Fin n),
      (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
      adj a b = false → adj b c = false → adj a c = true →
      C n (fun u v => if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then true else adj u v) →
      C n (fun u v => if (u = b ∧ v = c) ∨ (u = c ∧ v = b) then true else adj u v) →
      C n adj
  ) := by
  intro C hJ n adj a b c hsym hirr _ _ hac h1 h2
  refine hJ n n n _ _ adj id id b a b c h1 h2 hsym hirr (by simp) (by simp) rfl ?_ ?_ hac
  · intro u v huv hn1 hn2
    simp only [id]
    rw [if_neg (by tauto)] at huv
    exact huv
  · intro u v huv hn1 hn2
    simp only [id]
    rw [if_neg (by tauto)] at huv
    exact huv
