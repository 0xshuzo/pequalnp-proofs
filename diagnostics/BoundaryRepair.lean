import Mathlib

namespace BoundaryRepair
variable {X W : Type*} [Preorder X] [Preorder W]

theorem repair (goal : X → Prop) (low high : X → Prop)
    (ends : ∀ x, goal x → ∃ p, low p ∧ goal p ∧ p ≤ x)
    (caps : ∀ x, ¬goal x → ∃ n, high n ∧ ¬goal n ∧ x ≤ n)
    (original fixed : X → W) (read : W → Bool)
    (monoRead : Monotone read) (monoFixed : Monotone fixed)
    (realizes : ∀ x, read (original x) = true ↔ goal x)
    (onLow : ∀ p, low p → goal p → original p ≤ fixed p)
    (onHigh : ∀ n, high n → ¬goal n → fixed n ≤ original n) :
    ∀ x, read (fixed x) = true ↔ goal x := by
  intro x
  constructor
  · intro hg
    by_contra hn
    obtain ⟨n,hh,hno,hxn⟩ := caps x hn
    have h := monoRead ((monoFixed hxn).trans (onHigh n hh hno))
    rw [hg] at h
    exact hno ((realizes n).mp (top_unique h))
  · intro hg
    obtain ⟨p,hl,hp,hpx⟩ := ends x hg
    have h := monoRead ((onLow p hl hp).trans (monoFixed hpx))
    rw [(realizes p).mpr hp] at h
    exact top_unique h

theorem activeBits {T : Type*} (off on : T → Bool)
    (a b : Bool) (mono : ∀ t, off t ≤ on t)
    (need : (∃ t, off t ≠ on t) → a ≤ b) :
    (fun t => if a then on t else off t) ≤ (fun t => if b then on t else off t) := by
  intro t
  by_cases eq : off t = on t
  · cases a <;> cases b <;> simp [eq]
  · have le := need ⟨t,eq⟩
    cases a <;> cases b <;> simp_all

end BoundaryRepair
