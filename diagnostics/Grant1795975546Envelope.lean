import PEqualNP.Defs
namespace ObservedEnvelope
variable {X W : Type*} [Preorder X] [Preorder W]

/-- A monotone replacement bank may dominate a different positive observation
at each positive boundary point. Dually it may lie under any negative observation. -/
theorem transfer (target P N : X → Prop) (old new : X → W) (suffix : W → Bool)
    (pos : ∀ x, target x → ∃ p, P p ∧ p ≤ x)
    (neg : ∀ x, ¬target x → ∃ n, N n ∧ x ≤ n)
    (hreal : ∀ x, suffix (old x) = true ↔ target x)
    (hs : Monotone suffix) (hm : Monotone new)
    (posBank : ∀ p, P p → ∃ u, target u ∧ old u ≤ new p)
    (negBank : ∀ n, N n → ∃ v, ¬target v ∧ new n ≤ old v) :
    ∀ x, suffix (new x) = true ↔ target x := by
  intro x
  constructor
  · intro h
    by_contra ht
    obtain ⟨n,hn,hxn⟩ := neg x ht
    obtain ⟨v,hv,hvn⟩ := negBank n hn
    have hh := hs ((hm hxn).trans hvn)
    rw [h] at hh
    exact hv ((hreal v).mp (top_unique hh))
  · intro ht
    obtain ⟨p,hp,hpx⟩ := pos x ht
    obtain ⟨u,hu,hup⟩ := posBank p hp
    have hh := hs (hup.trans (hm hpx))
    rw [(hreal u).mpr hu] at hh
    exact top_unique hh

/-- Universal acceptance among monotone predicates agreeing with the observations
is precisely membership in the upward closure of the positive observations. -/
theorem exactPositive (target : X → Prop) (old : X → W) (z : W)
    (consistent : ∀ p n, target p → ¬target n → ¬old p ≤ old n) :
    (∀ s : W → Prop, Monotone s → (∀ x, s (old x) ↔ target x) → s z) ↔
    ∃ p, target p ∧ old p ≤ z := by
  constructor
  · intro h
    apply h (fun w => ∃ p, target p ∧ old p ≤ w)
    · intro a b hab ha
      obtain ⟨p,hp,hle⟩ := ha
      exact ⟨p,hp,hle.trans hab⟩
    · intro x
      constructor
      · rintro ⟨p,hp,hpx⟩
        by_contra hn
        exact consistent p x hp hn hpx
      · intro hx
        exact ⟨x,hx,le_rfl⟩
  · rintro ⟨p,hp,hpz⟩ s hm hs
    exact hm hpz ((hs p).mpr hp)
end ObservedEnvelope
