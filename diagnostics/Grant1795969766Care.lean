import PEqualNP.Defs
namespace SelectorPair9838
def standard (h u v x y : Bool) : Bool := h || (x && u) || (y && v)
def shifted (a b c x y : Bool) : Bool := ((x || a) && b) || (y && c)
theorem character (a b c h u v : Bool) :
    (∀ x y, shifted a b c x y = standard h u v x y) ↔
      (a && b) = h ∧ b = (h || u) ∧ (h = false → c = v) := by
  decide +revert
theorem split {X : Type} (a b c h u v : X → Bool) :
    (∀ r x y, shifted (a r) (b r) (c r) x y = standard (h r) (u r) (v r) x y) ↔
      (∀ r, (a r && b r) = h r) ∧ (∀ r, b r = (h r || u r)) ∧
      (∀ r, h r = false → c r = v r) := by
  constructor
  · intro real
    have cert (r : X) := (character (a r) (b r) (c r) (h r) (u r) (v r)).1 (real r)
    exact ⟨fun r => (cert r).1,fun r => (cert r).2.1,fun r => (cert r).2.2⟩
  · rintro ⟨h1,h2,h3⟩ r
    exact (character _ _ _ _ _ _).2 ⟨h1 r,h2 r,h3 r⟩
theorem envelope {X : Type} {I : Type} (a h u : X → Bool) (raise : X → I → X)
    (pins : ∀ r i, u (raise r i) = true)
    (monotoneA : ∀ r i, a r = true → a (raise r i) = true)
    (whole : ∀ r, (a r && (h r || u r)) = h r) (r : X) (on : a r = true) :
    ∀ i, h (raise r i) = true := by
  intro i
  have e := whole (raise r i)
  rw [monotoneA r i on,pins r i] at e
  simpa using e.symm
end SelectorPair9838
