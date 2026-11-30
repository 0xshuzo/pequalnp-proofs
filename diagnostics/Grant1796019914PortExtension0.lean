import PEqualNP.Defs

namespace Grant1796019914.PortExtension

/-- A monotone extension of a partially specified one-bit output. -/
theorem extend {R K : Type*} (input : R → Set K) (positive : R → Prop) :
    (∃ f : Set K → Prop,
      (∀ ⦃s t : Set K⦄, s ⊆ t → f s → f t) ∧
      ∀ r, f (input r) ↔ positive r) ↔
    (∀ a b, positive a → input a ⊆ input b → positive b) := by
  constructor
  · rintro ⟨f, hf, he⟩ a b ha hab
    exact (he b).mp (hf hab ((he a).mpr ha))
  · intro h
    refine ⟨fun s => ∃ a, positive a ∧ input a ⊆ s, ?_, ?_⟩
    · intro s t hst
      rintro ⟨a, ha, has⟩
      exact ⟨a, ha, has.trans hst⟩
    · intro r
      constructor
      · rintro ⟨a, ha, har⟩
        exact h a r ha har
      · intro hr
        exact ⟨r, hr, fun _ hx => hx⟩

/-- Simultaneous exact interpolation on the observed rows, using one common
    antitone rail, arbitrary monotone local encoders, and a monotone receiver. -/
theorem realize {R V P K : Type*} (raw : R → Set V)
    (localPins : P → R → Set K) (decPins : R → Set P)
    (rail : R → Prop) (port : P → R → Prop) (target : R → Prop)
    (hRail : ∀ a b, raw a ⊆ raw b → rail b → rail a)
    (hEnc : ∀ p a b, port p a → localPins p a ⊆ localPins p b → port p b)
    (hDec : ∀ a b, target a → decPins a ⊆ decPins b → target b) :
    (∃ g : Set V → Prop,
      (∀ ⦃s t : Set V⦄, s ⊆ t → g t → g s) ∧ ∀ r, g (raw r) ↔ rail r) ∧
    (∀ p, ∃ f : Set K → Prop,
      (∀ ⦃s t : Set K⦄, s ⊆ t → f s → f t) ∧ ∀ r, f (localPins p r) ↔ port p r) ∧
    (∃ d : Set P → Prop,
      (∀ ⦃s t : Set P⦄, s ⊆ t → d s → d t) ∧ ∀ r, d (decPins r) ↔ target r) := by
  refine ⟨⟨fun s => ∃ a, rail a ∧ s ⊆ raw a, ?_, ?_⟩,
    fun p => (extend (localPins p) (port p)).mpr (hEnc p),
    (extend decPins target).mpr hDec⟩
  · intro s t hst
    rintro ⟨a, ha, hta⟩
    exact ⟨a, ha, hst.trans hta⟩
  · intro r
    constructor
    · rintro ⟨a, ha, hra⟩
      exact hRail r a hra ha
    · intro hr
      exact ⟨r, hr, fun _ hx => hx⟩

end Grant1796019914.PortExtension
