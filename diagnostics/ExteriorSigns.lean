import PEqualNP.Defs
namespace ExteriorSigns9822
theorem unaryFlip (f : Bool → Bool) (a b : Bool) (h : f a≠f b) (z : Bool) :
    f z=xor z (f false) := by
  cases ha : f false <;> cases hb : f true <;> cases a <;> cases b <;> cases z <;> simp_all
/-- The sign of a visible raw derivative is the product (Boolean xor) of the
fixed sign at the unique occurrence and of a single sign for its exterior. -/
theorem edgeSigns {I O A : Type} (flip : I → Bool) (dec : O → Bool → Bool)
    (internal : I → O → A → Bool → Bool) (visible : I → O → A → Bool → Bool)
    (unate : ∀ i o a, internal i o a false≠internal i o a true → internal i o a true=flip i)
    (fact : ∀ i o a b, visible i o a b=dec o (internal i o a b)) :
    ∃ phase : O → Bool, ∀ i o a, visible i o a false≠visible i o a true →
      visible i o a true=xor (flip i) (phase o) := by
  refine ⟨fun o => dec o false,?_⟩
  intro i o a h
  have d : dec o (internal i o a false)≠dec o (internal i o a true) := by
    simpa only [fact] using h
  have e : internal i o a false≠internal i o a true := fun t => d (congrArg (dec o) t)
  rw [fact,unaryFlip (dec o) _ _ d,unate i o a e]
theorem fourParity (a b x y : Bool) :
    xor (xor a x) (xor b x) = xor (xor a y) (xor b y) := by
  decide +revert
end ExteriorSigns9822
