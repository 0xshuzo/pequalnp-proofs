import PEqualNP.Defs

namespace TwoReaders
variable {X W : Type*} [Preorder X] [Preorder W]

/-- A cut through two sites may be filled independently. On each witness row
the second site is forced only when its other Boolean choice fails. -/
theorem fill (test : X → Bool → Bool → Prop) (a b : X → Bool)
    (possible : ∀ x, test x (a x) false ∨ test x (a x) true)
    (lower : ∀ x, ¬test x (a x) false → b x = true)
    (upper : ∀ x, ¬test x (a x) true → b x = false) :
    ∀ x, test x (a x) (b x) := by
  intro x
  rcases possible x with h | h
  · cases hb : b x with
    | false => exact h
    | true =>
      by_contra hn
      have hf := upper x hn
      simp [hb] at hf
  · cases hb : b x with
    | true => exact h
    | false =>
      by_contra hn
      have ht := lower x hn
      simp [hb] at ht

/-- The two cuts stand for complete reader outputs, including their other operands,
and the comparison is on the entire bank available to the remaining circuit. -/
theorem twoReaderRepair (target P N : X → Prop) (old : X → W)
    (cut : X → Bool → Bool → W) (a b : X → Bool) (suffix : W → Bool)
    (positive : ∀ x, target x → ∃ p, P p ∧ target p ∧ p ≤ x)
    (negative : ∀ x, ¬target x → ∃ n, N n ∧ ¬target n ∧ x ≤ n)
    (original : ∀ x, suffix (old x) = true ↔ target x)
    (monoSuffix : Monotone suffix)
    (monoNew : Monotone (fun x => cut x (a x) (b x)))
    (pass : ∀ x, (P x → old x ≤ cut x (a x) (b x)) ∧
                  (N x → cut x (a x) (b x) ≤ old x)) :
    ∀ x, suffix (cut x (a x) (b x)) = true ↔ target x := by
  intro x
  constructor
  · intro hx
    by_contra hn
    obtain ⟨z,hz,ht,hxz⟩ := negative x hn
    have h := monoSuffix ((monoNew hxz).trans ((pass z).2 hz))
    rw [hx] at h
    exact ht ((original z).mp (top_unique h))
  · intro hx
    obtain ⟨p,hp,ht,hpx⟩ := positive x hx
    have h := monoSuffix (((pass p).1 hp).trans (monoNew hpx))
    rw [(original p).mpr ht] at h
    exact top_unique h

end TwoReaders
