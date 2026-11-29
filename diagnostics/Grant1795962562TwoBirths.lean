import PEqualNP.Defs

namespace TwoBirths9737

variable {V : Type}
def made (old : V → Prop) (op : Bool → V → V → V) (r : V) : Prop :=
  ∃ t a b, old a ∧ old b ∧ op t a b = r

theorem twoBirths (w : Nat → V) (old : V → Prop) (op : Bool → V → V → V)
    (p q : V) (hp : ¬ old p) (hq : ¬ old q)
    (sp : ∃ i, w i = p) (sq : ∃ i, w i = q)
    (palette : ∀ i, old (w i) ∨ w i = p ∨ w i = q)
    (producer : ∀ i, ¬ old (w i) → ∃ a b t, a < i ∧ b < i ∧ op t (w a) (w b) = w i) :
    (made old op p ∧ made (fun v => old v ∨ v = p) op q) ∨
    (made old op q ∧ made (fun v => old v ∨ v = q) op p) := by
  classical
  let i := Nat.find sp
  let j := Nat.find sq
  have ei : w i = p := Nat.find_spec sp
  have ej : w j = q := Nat.find_spec sq
  have di : ∀ x, x < i → w x ≠ p := fun x hx => Nat.find_min sp hx
  have dj : ∀ x, x < j → w x ≠ q := fun x hx => Nat.find_min sq hx
  have prior (x : Nat) (hi : x < i) (hj : x < j) : old (w x) := by
    rcases palette x with e | e | e
    · exact e
    · exact False.elim (di x hi e)
    · exact False.elim (dj x hj e)
  have onlyP (x : Nat) (hx : x < j) : old (w x) ∨ w x = p := by
    rcases palette x with e | e | e
    · exact Or.inl e
    · exact Or.inr e
    · exact False.elim (dj x hx e)
  have onlyQ (x : Nat) (hx : x < i) : old (w x) ∨ w x = q := by
    rcases palette x with e | e | e
    · exact Or.inl e
    · exact False.elim (di x hx e)
    · exact Or.inr e
  obtain ⟨a,b,t,ha,hb,ep⟩ := producer i (by simpa only [ei] using hp)
  obtain ⟨c,d,u,hc,hd,eq⟩ := producer j (by simpa only [ej] using hq)
  by_cases h : i ≤ j
  · left
    exact ⟨⟨t, w a, w b, prior a ha (lt_of_lt_of_le ha h),
      prior b hb (lt_of_lt_of_le hb h), ep.trans ei⟩,
      ⟨u, w c, w d, onlyP c hc, onlyP d hd, eq.trans ej⟩⟩
  · right
    have h' : j ≤ i := by omega
    exact ⟨⟨u, w c, w d, prior c (lt_of_lt_of_le hc h') hc,
      prior d (lt_of_lt_of_le hd h') hd, eq.trans ej⟩,
      ⟨t, w a, w b, onlyQ a ha, onlyQ b hb, ep.trans ei⟩⟩

end TwoBirths9737
