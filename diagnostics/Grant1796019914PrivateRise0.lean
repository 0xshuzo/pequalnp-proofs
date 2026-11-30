import PEqualNP.Defs

namespace Grant1796019914.PrivateRise

variable {P : Type*}

/-- If every other input of a monotone receiver can only fall, its one
    private input must rise on any false-to-true transition. -/
theorem unique_rise (f : Set P → Prop)
    (hf : ∀ ⦃s t : Set P⦄, s ⊆ t → f s → f t)
    (p : P) (s t : Set P) (hs : ¬ f s) (ht : f t)
    (other : ∀ q, q ≠ p → q ∈ t → q ∈ s) :
    p ∉ s ∧ p ∈ t := by
  classical
  have no : ¬ t ⊆ s := fun h => hs (hf h ht)
  constructor
  · intro hp
    apply no
    intro q hq
    by_cases e : q = p
    · exact e.symm ▸ hp
    · exact other q e hq
  · by_contra hn
    apply no
    intro q hq
    have ne : q ≠ p := fun eq => hn (eq ▸ hq)
    exact other q ne hq

/-- The same port must rise twice. Antitonicity of its common inputs and
    equality of its local raw inputs give the middle comparison. -/
theorem incompatible (f : Set P → Prop)
    (hf : ∀ ⦃s t : Set P⦄, s ⊆ t → f s → f t)
    (p : P) (s₁ t₁ s₂ t₂ : Set P)
    (h₁ : ¬ f s₁) (h₂ : f t₁) (h₃ : ¬ f s₂) (h₄ : f t₂)
    (other₁ : ∀ q, q ≠ p → q ∈ t₁ → q ∈ s₁)
    (other₂ : ∀ q, q ≠ p → q ∈ t₂ → q ∈ s₂)
    (middle : p ∈ t₂ → p ∈ s₁) : False :=
  (unique_rise f hf p s₁ t₁ h₁ h₂ other₁).1
    (middle (unique_rise f hf p s₂ t₂ h₃ h₄ other₂).2)

theorem incidence_price {n : Nat} (inputs gates : Fin n → Nat)
    (direct tail producer : Nat)
    (hp : ∀ i, inputs i ≤ gates i + 1)
    (hd : n + direct ≤ tail + 1)
    (budget : (∑ i, gates i) + tail + producer + 1 ≤ 17) :
    (∑ i, inputs i) + direct + producer ≤ 17 := by
  have hs : (∑ i, inputs i) ≤ ∑ i, (gates i + 1) :=
    Finset.sum_le_sum (fun i _ => hp i)
  have hr : (∑ i : Fin n, (1 : Nat)) = n := by simp
  rw [Finset.sum_add_distrib, hr] at hs
  omega

end Grant1796019914.PrivateRise
