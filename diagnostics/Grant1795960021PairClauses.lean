import PEqualNP.Defs

namespace OneMoreRectangle

variable {P I R C : Type} [DecidableEq I]

def hit (chosen available : Finset I) : Prop := ∃ i ∈ chosen, i ∈ available

theorem hit_union (chosen a b : Finset I) :
    hit chosen (a ∪ b) ↔ hit chosen a ∨ hit chosen b := by
  constructor
  · rintro ⟨i, hi, hab⟩
    rcases Finset.mem_union.mp hab with ha | hb
    · exact Or.inl ⟨i, hi, ha⟩
    · exact Or.inr ⟨i, hi, hb⟩
  · rintro (⟨i, hi, ha⟩ | ⟨i, hi, hb⟩)
    · exact ⟨i, hi, Finset.mem_union.mpr (Or.inl ha)⟩
    · exact ⟨i, hi, Finset.mem_union.mpr (Or.inr hb)⟩

theorem lastRectangle [Fintype R] [Fintype C]
    (row : P → R) (col : P → C) (good : R → C → Prop)
    (offers : P → Finset I) (chosen : Finset I) :
    (∃ a : Finset R, ∃ b : Finset C,
      (∀ r ∈ a, ∀ c ∈ b, good r c) ∧
      ∀ p, hit chosen (offers p) ∨ (row p ∈ a ∧ col p ∈ b)) ↔
    ∀ p q, ¬ good (row p) (col q) → hit chosen (offers p ∪ offers q) := by
  classical
  constructor
  · rintro ⟨a, b, hab, cov⟩ p q bad
    apply (hit_union _ _ _).mpr
    rcases cov p with hp | hp
    · exact Or.inl hp
    rcases cov q with hq | hq
    · exact Or.inr hq
    exact False.elim (bad (hab _ hp.1 _ hq.2))
  · intro h
    let a := Finset.univ.filter (fun r => ∃ p, row p = r ∧ ¬ hit chosen (offers p))
    let b := Finset.univ.filter (fun c => ∃ q, col q = c ∧ ¬ hit chosen (offers q))
    refine ⟨a, b, ?_, ?_⟩
    · intro r hr c hc
      obtain ⟨p, hp, hn⟩ := (Finset.mem_filter.mp hr).2
      obtain ⟨q, hq, hm⟩ := (Finset.mem_filter.mp hc).2
      rw [← hp, ← hq]
      by_contra bad
      exact ((hit_union _ _ _).mp (h p q bad)).elim hn hm
    · intro p
      by_cases hp : hit chosen (offers p)
      · exact Or.inl hp
      · exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, rfl, hp⟩,
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, rfl, hp⟩⟩

theorem classes (row : P → R) (col : P → C) (good : R → C → Prop)
    (offers : P → Finset I) (chosen : Finset I) :
    (∀ p q, ¬ good (row p) (col q) → hit chosen (offers p ∪ offers q)) ↔
    ∀ a b : Finset I,
      (∃ p q, offers p = a ∧ offers q = b ∧ ¬ good (row p) (col q)) →
      hit chosen (a ∪ b) := by
  constructor
  · rintro h a b ⟨p, q, rfl, rfl, bad⟩
    exact h p q bad
  · intro h p q bad
    exact h _ _ ⟨p, q, rfl, rfl, bad⟩

theorem disjointOffers (row : P → R) (col : P → C) (good : R → C → Prop)
    (offers : P → Finset I)
    (legal : ∀ i p q, i ∈ offers p → i ∈ offers q → good (row p) (col q))
    (p q : P) (bad : ¬ good (row p) (col q)) : Disjoint (offers p) (offers q) := by
  apply Finset.disjoint_left.mpr
  intro i hp hq
  exact bad (legal i p q hp hq)

end OneMoreRectangle
