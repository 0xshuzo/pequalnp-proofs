
import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24585 : (
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
    (∀ x y, adj x y = adj y x) → (∀ x, adj x x = false) →
    let adjX : (Fin n ⊕ Fin n ⊕ Unit) → (Fin n ⊕ Fin n ⊕ Unit) → Bool := fun a b =>
      Sum.elim
        (fun x : Fin n => Sum.elim (fun y : Fin n => adj x y)
          (Sum.elim (fun y : Fin n => decide (x = y)) (fun _ : Unit => false)) b)
        (Sum.elim
          (fun x : Fin n => Sum.elim (fun y : Fin n => decide (x = y))
            (Sum.elim (fun _ : Fin n => false) (fun _ : Unit => true)) b)
          (fun _ : Unit => Sum.elim (fun _ : Fin n => false)
            (Sum.elim (fun _ : Fin n => true) (fun _ : Unit => false)) b))
        a;
    (∃ c : Fin n → Fin 3, ∀ x y, adj x y = true → c x ≠ c y) ↔
    ∃ c : (Fin n ⊕ Fin n ⊕ Unit) → Fin 3, ∀ a b, adjX a b = true → c a ≠ c b
  ) := by
  intro n adj hs hl adjX
  obtain ⟨g, hg⟩ : ∃ g : Fin 3 → Fin 3, ∀ a, g a ≠ a ∧ g a ≠ 0 :=
    ⟨fun a => if a = 1 then 2 else 1, by decide⟩
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨Sum.elim c (Sum.elim (fun x => g (c x)) (fun _ => 0)), ?_⟩
    rintro (x | x | u) (y | y | v) h <;> simp [adjX] at h ⊢
    all_goals (try subst_vars)
    all_goals first
      | exact hc _ _ h
      | exact (hg _).1.symm
      | exact (hg _).1
      | exact (hg _).2.symm
      | exact (hg _).2
  · rintro ⟨c, hc⟩
    exact ⟨fun x => c (Sum.inl x), fun x y h => hc _ _ (by simp [adjX, h])⟩
