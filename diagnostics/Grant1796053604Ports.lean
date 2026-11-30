import PEqualNP.Defs

namespace RestorePorts
-- The ports in physical order are [u,v,w,a,b,c,d,H].
abbrev Ports := Finset (Fin 8)

def Enough (s : Ports) : Prop :=
  0 ∈ s ∧ 1 ∈ s ∧
  (7 ∈ s ∨ ∀ i : Fin 8, i.val < 7 → i ∈ s) ∧
  (∀ i : Fin 8, 3 ≤ i.val → i.val ≤ 6 → 2 ∈ s ∨ i ∈ s) ∧
  (3 ∈ s ∨ 5 ∈ s) ∧ (3 ∈ s ∨ 6 ∈ s) ∧ (4 ∈ s ∨ 5 ∈ s) ∧ (4 ∈ s ∨ 6 ∈ s)

def keepLeft : Ports := {0,1,2,3,4,7}
def keepRight : Ports := {0,1,2,5,6,7}
theorem classified : ∀ s : Ports, s.card ≤ 6 → Enough s →
    s = keepLeft ∨ s = keepRight := by
  unfold Enough
  decide +kernel

theorem floor (s : Ports) (n : Nat) (hcount : s.card + n ≤ 6) (h : Enough s) :
    n = 0 ∧ (s = keepLeft ∨ s = keepRight) := by
  have blocks := classified s (by omega) h
  refine ⟨?_,blocks⟩
  have a : keepLeft.card = 6 := by decide
  have b : keepRight.card = 6 := by decide
  rcases blocks with rfl | rfl <;> omega
end RestorePorts
