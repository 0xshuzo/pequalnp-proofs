import PEqualNP.Defs
namespace PhaseCut
inductive Proof where
  | done | flip (t : Proof) | branch (x : Nat) (l r : Proof)
  deriving Repr

def check (can : Nat → Bool) (row : Nat → Nat) (leaf : Nat → Nat → Bool) :
    Proof → Nat → Nat → Bool
  | .done,a,b => leaf a b
  | .flip t,a,b => check can row leaf t b a
  | .branch x l r,a,b =>
    (! can x) && check can row leaf l (a &&& row x) b &&
      check can row leaf r a (b &&& row x)

theorem sound (can : Nat → Bool) (row : Nat → Nat) (leaf : Nat → Nat → Bool)
    (K : Nat → Nat → Prop) (comm : ∀ i j, K i j → K j i)
    (terminal : ∀ a b, leaf a b = true → ∀ i j, a.testBit i = true →
      b.testBit j = true → K i j) (t : Proof) :
    ∀ a b, check can row leaf t a b = true → ∀ i j,
      a.testBit i = true → b.testBit j = true →
      (∀ x, can x = true ∨ (row x).testBit i = true ∨ (row x).testBit j = true) → K i j := by
  induction t with
  | done =>
    intro a b ok i j ha hb _
    exact terminal a b ok i j ha hb
  | flip t ih =>
    intro a b ok i j ai bj cover
    exact comm j i (ih b a ok j i bj ai (fun x => by
      rcases cover x with h|h|h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)))
  | branch x l r ihL ihR =>
    intro a b ok i j ai bj cover
    simp only [check,Bool.and_eq_true,Bool.not_eq_true'] at ok
    rcases cover x with root|left|right
    · simp_all
    · exact ihL _ _ ok.1.2 i j (by simp [Nat.testBit_and,ai,left]) bj cover
    · exact ihR _ _ ok.2 i j ai (by simp [Nat.testBit_and,bj,right]) cover

def emptyEnd (a b : Nat) := a == 0 || b == 0
theorem empty_ok (a b : Nat) (h : emptyEnd a b = true) (i j : Nat)
    (ha : a.testBit i = true) (hb : b.testBit j = true) : False := by
  simp only [emptyEnd,Bool.or_eq_true,beq_iff_eq] at h
  rcases h with rfl|rfl <;> simp_all

end PhaseCut
