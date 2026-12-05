
import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24565 : (
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
    (∀ u v, adj u v = adj v u) →
    (∀ v : Fin n, ¬ Relation.ReflTransGen
      (fun (p q : Fin n × Bool) => adj p.1 q.1 = true ∧ q.2 = !p.2) (v, false) (v, true)) →
    ∃ b : Fin n → Bool, ∀ u v, adj u v = true → b u ≠ b v
  ) := by
  classical
  intro n adj hsymm hno
  have rsymm : ∀ {α : Type} (R : α → α → Prop), (∀ x y, R x y → R y x) →
      ∀ x y, Relation.ReflTransGen R x y → Relation.ReflTransGen R y x := by
    intro α R h x y hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact (Relation.ReflTransGen.single (h _ _ hbc)).trans ih
  have hAs : ∀ x y : Fin n, adj x y = true → adj y x = true := by
    intro x y h; simpa [hsymm x y] using h
  have hEs : ∀ p q : Fin n × Bool, (adj p.1 q.1 = true ∧ q.2 = !p.2) →
      (adj q.1 p.1 = true ∧ p.2 = !q.2) := by
    intro p q ⟨h1, h2⟩
    refine ⟨by simpa [hsymm p.1 q.1] using h1, ?_⟩
    rw [h2]; simp
  have rA : ∀ x y : Fin n, Relation.ReflTransGen (fun u v : Fin n => adj u v = true) x y →
      Relation.ReflTransGen (fun u v : Fin n => adj u v = true) y x :=
    rsymm (fun u v : Fin n => adj u v = true) hAs
  have rE : ∀ x y : Fin n × Bool,
      Relation.ReflTransGen (fun (p q : Fin n × Bool) => adj p.1 q.1 = true ∧ q.2 = !p.2) x y →
      Relation.ReflTransGen (fun (p q : Fin n × Bool) => adj p.1 q.1 = true ∧ q.2 = !p.2) y x :=
    rsymm (fun (p q : Fin n × Bool) => adj p.1 q.1 = true ∧ q.2 = !p.2) hEs
  obtain ⟨comp, hcomp⟩ : ∃ comp : Fin n → Finset (Fin n), ∀ u w, w ∈ comp u ↔
      Relation.ReflTransGen (fun u v : Fin n => adj u v = true) u w :=
    ⟨fun u => Finset.univ.filter (fun w => Relation.ReflTransGen (fun u v : Fin n => adj u v = true) u w),
      by intro u w; simp⟩
  have hne : ∀ u, (comp u).Nonempty := fun u => ⟨u, (hcomp u u).2 Relation.ReflTransGen.refl⟩
  obtain ⟨r, hr_mem, hr_eq⟩ : ∃ r : Fin n → Fin n,
      (∀ u, Relation.ReflTransGen (fun u v : Fin n => adj u v = true) u (r u)) ∧
      ∀ u v, adj u v = true → r u = r v := by
    refine ⟨fun u => (comp u).min' (hne u), ?_, ?_⟩
    · intro u; exact (hcomp u _).1 (Finset.min'_mem _ _)
    · intro u v huv
      have hc : ∀ w, w ∈ comp u ↔ w ∈ comp v := by
        intro w
        rw [hcomp, hcomp]
        constructor
        · intro h
          exact Relation.ReflTransGen.trans
            (Relation.ReflTransGen.single (hAs u v huv)) h
        · intro h
          exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single huv) h
      apply le_antisymm
      · apply Finset.min'_le
        exact (hc _).2 (Finset.min'_mem _ _)
      · apply Finset.min'_le
        exact (hc _).1 (Finset.min'_mem _ _)
  have par : ∀ w u : Fin n,
      Relation.ReflTransGen (fun u v : Fin n => adj u v = true) w u →
      Relation.ReflTransGen (fun (p q : Fin n × Bool) => adj p.1 q.1 = true ∧ q.2 = !p.2) (w, false) (u, false) ∨
      Relation.ReflTransGen (fun (p q : Fin n × Bool) => adj p.1 q.1 = true ∧ q.2 = !p.2) (w, false) (u, true) := by
    intro w u h
    induction h with
    | refl => exact Or.inl Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      rcases ih with ih | ih
      · exact Or.inr (Relation.ReflTransGen.tail ih ⟨hbc, rfl⟩)
      · exact Or.inl (Relation.ReflTransGen.tail ih ⟨hbc, rfl⟩)
  refine ⟨fun u => decide (Relation.ReflTransGen
    (fun (p q : Fin n × Bool) => adj p.1 q.1 = true ∧ q.2 = !p.2) (r u, false) (u, true)), ?_⟩
  intro u v huv heq
  have hr : r u = r v := hr_eq u v huv
  simp only [decide_eq_decide] at heq
  by_cases hP : Relation.ReflTransGen
    (fun (p q : Fin n × Bool) => adj p.1 q.1 = true ∧ q.2 = !p.2) (r u, false) (u, true)
  · have hQ := heq.1 hP
    rw [← hr] at hQ
    have h1 : Relation.ReflTransGen
        (fun (p q : Fin n × Bool) => adj p.1 q.1 = true ∧ q.2 = !p.2) (r u, false) (v, false) :=
      Relation.ReflTransGen.tail hP ⟨huv, by simp⟩
    exact hno v (Relation.ReflTransGen.trans (rE _ _ h1) hQ)
  · have hQ : ¬ Relation.ReflTransGen
        (fun (p q : Fin n × Bool) => adj p.1 q.1 = true ∧ q.2 = !p.2) (r u, false) (v, true) := by
      intro h
      apply hP
      apply heq.2
      rw [← hr]
      exact h
    rcases par (r u) u (rA _ _ (hr_mem u)) with h | h
    · exact hQ (Relation.ReflTransGen.tail h ⟨huv, by simp⟩)
    · exact hP h
