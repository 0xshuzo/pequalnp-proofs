import Std

namespace TM0Accept

/-- After a machine halts, fill the remaining tableau rows with its final configuration. -/
def padded {C : Type} (step : C → Option C) (c : C) : Nat → C
  | 0 => c
  | n+1 => let d := padded step c n; (step d).getD d

/-- The state on which the transition is undefined is the halting state. -/
def haltsBy {C : Type} (step : C → Option C) (c : C) (P : C → Prop) (T : Nat) : Prop :=
  ∃ k, k ≤ T ∧ step (padded step c k) = none ∧ P (padded step c k)

private theorem stable {C : Type} (step : C → Option C) (c : C) {k : Nat}
    (halt : step (padded step c k) = none) (d : Nat) :
    padded step c (k+d) = padded step c k := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change (step (padded step c (k+d))).getD (padded step c (k+d)) = _
    rw [ih,halt]
    rfl

theorem haltsBy_iff_final {C : Type} (step : C → Option C) (c : C) (P : C → Prop) (T : Nat) :
    haltsBy step c P T ↔ step (padded step c T) = none ∧ P (padded step c T) := by
  constructor
  · intro ⟨k,le,halt,accept⟩
    have eq := stable step c halt (T-k)
    have add : k + (T-k) = T := by omega
    rw [add] at eq
    simpa only [eq] using And.intro halt accept
  · intro ⟨halt,accept⟩
    exact ⟨T,Nat.le_refl T,halt,accept⟩

/-- If the head is allowed to be marked P before the transition is undefined,
even checking the actual unique run for zero steps gives a false positive. -/
theorem zero_false_positive {C : Type} (step : C → Option C) (c : C) (P : C → Prop)
    (enabled : step c ≠ none) (accept : P c) :
    P (padded step c 0) ∧ ¬ haltsBy step c P 0 := by
  refine ⟨accept,?_⟩
  intro h
  exact enabled ((haltsBy_iff_final step c P 0).mp h).1

theorem haltsBy_iff_marked_of_accepting_halts {C : Type} (step : C → Option C)
    (c : C) (P : C → Prop) (T : Nat) (accepting_halts : ∀ d, P d → step d = none) :
    haltsBy step c P T ↔ P (padded step c T) := by
  rw [haltsBy_iff_final]
  exact ⟨And.right, fun h => ⟨accepting_halts _ h,h⟩⟩

/-- Explicit checks at the predecessor's head, its neighbors, and the rest of the
window are one deterministic width-three update at each real column.  The accessor
`read` supplies the constant, headless halo if the neighboring column is outside. -/
def windowRun {Row : Type} (next : Row → Row) (initial : Row) : Nat → Row
  | 0 => initial
  | k+1 => next (windowRun next initial k)

theorem rows_of_local_consistency {I B : Type} (initial : I → B) (left right : I → Option I)
    (lo hi : B) (rule : B → B → B → B) (grid : Nat → I → B) (T : Nat)
    (start : grid 0 = initial)
    (checked : ∀ k, k < T → ∀ i, grid (k+1) i =
      rule (((left i).map (grid k)).getD lo) (grid k i) (((right i).map (grid k)).getD hi)) :
    ∀ k, k ≤ T → grid k = windowRun (fun r i =>
      rule (((left i).map r).getD lo) (r i) (((right i).map r).getD hi)) initial k := by
  intro k
  induction k with
  | zero => exact fun _ => start
  | succ k ih =>
    intro hk
    funext i
    rw [checked k (by omega) i,ih (by omega)]
    rfl

end TM0Accept
