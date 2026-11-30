import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_32577.Frontier

def adjacent (n i j : Nat) : Prop :=
  i+1 = j ∨ j+1 = i ∨ (i=0 ∧ j+1=n) ∨ (j=0 ∧ i+1=n)

def legalAt (n : Nat) (conflict : Nat → Nat → Prop) (bank : Nat → Prop) : Prop :=
  ∀ i j, i < n → j < n → conflict i j → bank i → bank j → False

def present (source dest : Nat → Prop) (conflict : Nat → Nat → Prop)
    (k : Nat) (pending : Nat → Prop) (i : Nat) : Prop :=
  (dest i ∧ i < k) ∨ (source i ∧ (∀ j, j < k → dest j → ¬conflict i j) ∧ ¬pending i)

def bad (n k : Nat) : Finset Nat := {k,k+1,n-1}

theorem three_positions (n k : Nat) (source dest pending : Nat → Prop)
    (conflict : Nat → Nat → Prop)
    (neighbors : ∀ i j, i < n → j < n → conflict i j → adjacent n i j)
    (covers : ∀ i < n, source i ∨ dest i) (hk : k < n)
    (hs : legalAt n conflict source) (hf : legalAt n conflict dest)
    (inflight : ∀ i, pending i → conflict i k) :
    legalAt n conflict (fun i => ¬present source dest conflict k pending i ∧ i ∉ bad n k) := by
  classical
  have earlier (i : Nat) (hi : i < n) (hlt : i < k)
      (hn : ¬present source dest conflict k pending i) : source i := by
    rcases covers i hi with a | b
    · exact a
    · exact False.elim (hn (Or.inl ⟨b,hlt⟩))
  have later (i : Nat) (hi : i < n) (hle : k ≤ i) (no : i ∉ bad n k)
      (hn : ¬present source dest conflict k pending i) : dest i := by
    have excluded : i ≠ k ∧ i ≠ k+1 ∧ i ≠ n-1 := by
      simpa [bad, not_or] using no
    rcases covers i hi with src | dst
    · have farther : ∀ j, j ≤ k → ¬conflict i j := by
        intro j hj hc
        have h := neighbors i j hi (by omega) hc
        unfold adjacent at h
        omega
      exact False.elim (hn (Or.inr ⟨src,fun j hj _ => farther j (by omega),
        fun hp => farther k le_rfl (inflight i hp)⟩))
    · exact dst
  have cut (i j : Nat) (hi : i < n) (hj : j < n) (edge : adjacent n i j)
      (low : i < k) (high : k ≤ j) (good : j ∉ bad n k) : False := by
    have excluded : j ≠ k ∧ j ≠ k+1 ∧ j ≠ n-1 := by simpa [bad, not_or] using good
    unfold adjacent at edge
    omega
  intro i j hi hj hc ii jj
  rcases ii with ⟨im,ig⟩
  rcases jj with ⟨jm,jg⟩
  by_cases ilt : i < k
  · by_cases jlt : j < k
    · exact hs i j hi hj hc (earlier i hi ilt im) (earlier j hj jlt jm)
    · exact cut i j hi hj (neighbors i j hi hj hc) ilt (by omega) jg
  · by_cases jlt : j < k
    · have edge := neighbors i j hi hj hc
      have reverse : adjacent n j i := by unfold adjacent at edge ⊢; omega
      exact cut j i hj hi reverse jlt (by omega) ig
    · exact hf i j hi hj hc (later i hi (by omega) ig im) (later j hj (by omega) jg jm)

theorem bad_card (n k : Nat) : (bad n k).card ≤ 3 := by
  calc
    (bad n k).card ≤ ({k+1,n-1} : Finset Nat).card + 1 := Finset.card_insert_le _ _
    _ ≤ (({n-1} : Finset Nat).card + 1) + 1 := by
      have h := Finset.card_insert_le (k+1) ({n-1} : Finset Nat)
      omega
    _ = 3 := by simp

end PEqualNP.Outside.L_meta_32577.Frontier
