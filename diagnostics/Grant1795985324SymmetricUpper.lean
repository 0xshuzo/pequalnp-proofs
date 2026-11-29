import PEqualNP.Defs

namespace SwapBoard9737
variable {X I : Type}
def envelope (target : X → Bool) (swap : X → X) (x : X) : Bool :=
  target x || target (swap x)

theorem symmetricEnvelope (target : X → Bool) (swap : X → X)
    (inv : ∀ x, swap (swap x) = x) (x : X) :
    envelope target swap (swap x) = envelope target swap x := by
  simp [envelope, inv, Bool.or_comm]

theorem minimalEnvelope (target tap : X → Bool) (swap : X → X)
    (upper : ∀ x, target x = true → tap x = true)
    (invariant : ∀ x, tap (swap x) = tap x) (x : X)
    (h : envelope target swap x = true) : tap x = true := by
  cases e : target x with
  | true => exact upper x e
  | false =>
    have v : target (swap x) = true := by simpa [envelope, e] using h
    exact (invariant x).symm.trans (upper _ v)

theorem decoderCollision (target : X → Bool) (swap : I → X → X)
    (tap : I → X → Bool) (decode : (I → Bool) → Bool)
    (upper : ∀ i x, target x = true → tap i x = true)
    (invariant : ∀ i x, tap i (swap i x) = tap i x)
    (correct : ∀ x, decode (fun i => tap i x) = target x)
    (on off : X) (yes : target on = true) (no : target off = false)
    (miss : ∀ i, target (swap i off) = true) : False := by
  have same : (fun i => tap i on) = (fun i => tap i off) := by
    funext i
    exact (upper i on yes).trans ((invariant i off).symm.trans (upper i _ (miss i))).symm
  have e := congrArg decode same
  change decode (fun i => tap i on) = decode (fun i => tap i off) at e
  rw [correct, correct, yes, no] at e
  contradiction

theorem envelopeCover (target : X → Bool) (swap : I → X → X)
    (clean : ∀ x, target x = false → ∃ i, target (swap i x) = false) (x : X) :
    (∀ i, envelope target (swap i) x = true) ↔ target x = true := by
  constructor
  · intro hs
    cases hx : target x with
    | true => rfl
    | false =>
      obtain ⟨i,hi⟩ := clean x hx
      have u := hs i
      simp [envelope,hx,hi] at u
  · intro h i
    simp [envelope,h]
end SwapBoard9737
