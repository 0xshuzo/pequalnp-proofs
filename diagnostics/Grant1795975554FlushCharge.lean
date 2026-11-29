import PEqualNP.Defs
namespace FlushCharge9737
variable {X : Type}
abbrev S (X : Type) := Set X

-- A tap is only removed from an interior OR if that tap alone already
-- suffices for the true target. The exterior may read the edited wire repeatedly.
theorem relocate (context : Bool → X → Bool) (a b f : X → Bool)
    (actual : ∀ x, f x = context (a x || b x) x)
    (mono : ∀ x, context false x = true → context true x = true)
    (safe : ∀ x, b x = true → f x = true) (x : X) :
    f x = (context (a x) x || b x) := by
  cases h : b x with
  | false => simpa [h] using actual x
  | true => simp [h,safe x h]

-- Each raw-OR label has a fixed projection. Positive dyads in its difference
-- have already been sent to one common final OR. Safe labels can overcover
-- other positive dyads; the invariant needs only this one-sided inclusion.
def Kept (live : Set Nat) (old projected : Nat → S X) (exits : S X) : Prop :=
  ∀ j ∈ live, old j ⊆ projected j ∪ exits

theorem discrepancies (live : Set Nat) (old projected : Nat → S X) (exits : S X)
    (ready : Kept live old projected exits) (anc : Set Nat) (earlier : anc ⊆ live)
    (x : X) (p : ∃ j ∈ anc, x ∈ old j ∧ x ∉ projected j) : x ∈ exits := by
  obtain ⟨j,hj,on,off⟩ := p
  exact (ready j (earlier hj) on).resolve_left off

theorem advance {live anc : Set Nat} {old projected : Nat → S X} {exits flush : S X}
    (ready : Kept live old projected exits) (earlier : anc ⊆ live) (site : Nat)
    (row : ∀ x ∈ old site, x ∈ projected site ∨ x ∈ flush ∨
      ∃ j ∈ anc, x ∈ old j ∧ x ∉ projected j) :
    Kept (insert site live) old projected (exits ∪ flush) := by
  intro j hj x hx
  rcases hj with eq|mem
  · subst j
    rcases row x hx with yes|yes|debt
    · exact Or.inl yes
    · exact Or.inr (Or.inr yes)
    · exact Or.inr (Or.inl (discrepancies _ _ _ _ ready anc earlier x debt))
  · rcases ready j mem hx with yes|yes
    · exact Or.inl yes
    · exact Or.inr (Or.inl yes)

theorem close {f signal exit : S X} (root : f ⊆ signal ∪ exit) (pos : signal ⊆ f)
    (safe : exit ⊆ f) : signal ∪ exit = f :=
  Set.Subset.antisymm (Set.union_subset pos safe) root

-- Every discarded gate pays for at most one distinct join to the final output.
theorem budget (old new unpaid paid : Nat) (before : new + unpaid ≤ old)
    (stage : paid ≤ 1) : new + (1-paid) + (unpaid+paid) ≤ old+1 := by omega
end FlushCharge9737
