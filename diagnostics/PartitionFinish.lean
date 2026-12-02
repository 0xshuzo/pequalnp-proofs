import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_10025.PartitionFinish
open Finset

/-- A point coloring separates every residual point from every point on its forbidden line. -/
def Separates {P Q C : Type} (matrix : P → Q → Bool) (remaining : P → Q → Prop)
    (color : P → C) : Prop :=
  ∀ p q l, remaining p l → matrix q l = true → color p ≠ color q

/-- The selected point shores partition all points, and their legal rectangles cover the residual. -/
def PartitionCover {P Q C : Type} (matrix : P → Q → Bool) (remaining : P → Q → Prop)
    (rect : C → Finset P × Finset Q) : Prop :=
  (∀ p, ∃! c, p ∈ (rect c).1) ∧
  (∀ c p l, p ∈ (rect c).1 → l ∈ (rect c).2 → matrix p l = false) ∧
  (∀ p l, remaining p l → ∃ c, p ∈ (rect c).1 ∧ l ∈ (rect c).2)

theorem iff_coloring {P Q C : Type} [Fintype P] [Fintype Q]
    (matrix : P → Q → Bool) (remaining : P → Q → Prop) :
    (∃ rect : C → Finset P × Finset Q, PartitionCover matrix remaining rect) ↔
    ∃ color : P → C, Separates matrix remaining color := by
  classical
  constructor
  · rintro ⟨rect, part, legal, hits⟩
    let color (p : P) := Classical.choose (part p).exists
    have mem (p : P) : p ∈ (rect (color p)).1 := Classical.choose_spec (part p).exists
    refine ⟨color, ?_⟩
    intro p q l hr hline same
    obtain ⟨c, hp, hl⟩ := hits p l hr
    have hc : color p = c := (part p).unique (mem p) hp
    have hq : q ∈ (rect c).1 := by rw [← hc, same]; exact mem q
    have zero := legal c q l hq hl
    simp [hline] at zero
  · rintro ⟨color, sep⟩
    let points (c : C) := univ.filter fun p => color p = c
    let lines (c : C) := univ.filter fun l => ∀ p, color p = c → matrix p l = false
    refine ⟨fun c => (points c, lines c), ?_, ?_, ?_⟩
    · intro p
      refine ⟨color p, by simp [points], ?_⟩
      intro c hc
      exact ((mem_filter.mp hc).2).symm
    · intro c p l hp hl
      exact (mem_filter.mp hl).2 p (mem_filter.mp hp).2
    · intro p l hr
      refine ⟨color p, by simp [points], mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      intro q same
      cases h : matrix q l with
      | false => rfl
      | true => exact (sep p q l hr h same.symm).elim

end PEqualNP.Outside.L_meta_10025.PartitionFinish
