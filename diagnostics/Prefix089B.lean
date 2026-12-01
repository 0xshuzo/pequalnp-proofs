import PEqualNP.Defs
import Mathlib.InformationTheory.Hamming

namespace PEqualNP.Outside.L_pcx_089

private def pref {n : Nat} (s : Finset (Fin n)) (t : Nat) : Nat :=
  (s.filter (fun i => i.val < t)).card

private abbrev crossing {n : Nat} (s : Finset (Fin n)) (t : Nat) :=
  2 ≤ t ∧ Odd (pref s (t - 1)) ∧ ¬ Odd (pref s t)

private def downs {n : Nat} (s : Finset (Fin n)) (t : Nat) : Nat :=
  ((Finset.range t).filter (crossing s)).card

private theorem prefStep {n : Nat} (s : Finset (Fin n)) (t : Nat) :
    pref s (t+1) = pref s t ∨ pref s (t+1) = pref s t + 1 := by
  classical
  by_cases h : ∃ i ∈ s, (i : Fin n).val = t
  · obtain ⟨i,hi,hit⟩ := h
    right
    have fresh : i ∉ s.filter (fun k => k.val < t) := by simp [hit]
    have step : s.filter (fun k => k.val < t+1) =
        insert i (s.filter (fun k => k.val < t)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hj,hv⟩
        by_cases eq : j.val = t
        · exact Or.inl (Fin.ext (eq.trans hit.symm))
        · exact Or.inr ⟨hj, by omega⟩
      · rintro (rfl | ⟨hj,hv⟩)
        · exact ⟨hi, by omega⟩
        · exact ⟨hj, by omega⟩
    unfold pref
    rw [step, Finset.card_insert_of_notMem fresh]
  · left
    have step : s.filter (fun k => k.val < t+1) = s.filter (fun k => k.val < t) := by
      ext j
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hj,hv⟩
        have hn : j.val ≠ t := fun he => h ⟨j,hj,he⟩
        exact ⟨hj,by omega⟩
      · rintro ⟨hj,hv⟩
        exact ⟨hj,by omega⟩
    unfold pref
    rw [step]

private theorem downsStep {n : Nat} (s : Finset (Fin n)) (t : Nat) :
    downs s (t+1) = downs s t + (if crossing s t then 1 else 0) := by
  classical
  have fresh : t ∉ (Finset.range t).filter (crossing s) := by simp
  unfold downs
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases h : crossing s t
  · rw [if_pos h, if_pos h, Finset.card_insert_of_notMem fresh]
  · rw [if_neg h, if_neg h, Nat.add_zero]

private theorem walk {n : Nat} (s : Finset (Fin n)) (t : Nat) :
    pref s t = 2 * downs s (t+1) + pref s t % 2 := by
  induction t with
  | zero => simp [pref, downs, crossing]
  | succ t ih =>
    rw [downsStep s (t+1)]
    have atZero : t = 0 → pref s t = 0 := by
      rintro rfl
      simp [pref]
    by_cases c : crossing s (t+1)
    · rw [if_pos c]
      simp only [crossing, Nat.add_sub_cancel, Nat.odd_iff] at c
      rcases prefStep s t with h | h <;> omega
    · rw [if_neg c]
      simp only [crossing, Nat.add_sub_cancel, Nat.odd_iff] at c
      rcases prefStep s t with h | h <;> omega

private theorem bitCounts {n : Nat} (x y : Fin n → Bool) (s : Finset (Fin n)) :
    (s.filter (fun i => x i = true)).card + (s.filter (fun i => y i = true)).card =
    (s.filter (fun i => x i ≠ y i)).card + 2 * (s.filter (fun i => x i = true ∧ y i = true)).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have fresh (p : Fin n → Prop) [DecidablePred p] : a ∉ s.filter p :=
      fun h => ha (Finset.mem_filter.mp h).1
    cases hx : x a <;> cases hy : y a <;>
      simp [Finset.filter_insert, hx, hy, fresh, ne_eq] at ih ⊢ <;> omega

end PEqualNP.Outside.L_pcx_089

open PEqualNP.Outside.L_pcx_089

theorem PEqualNP.Outside.L_pcx_089 : ∀ (n : ℕ) (x y : Fin n → Bool), Odd (Finset.univ.filter (fun k => x k = true)).card → Even (Finset.univ.filter (fun k => y k = true)).card → hammingDist x y = 2 * ((Finset.range n).filter (fun i => 2 ≤ i ∧ Odd (Finset.univ.filter (fun k : Fin n => k.val < i - 1 ∧ x k ≠ y k)).card ∧ ¬ Odd (Finset.univ.filter (fun k : Fin n => k.val < i ∧ x k ≠ y k)).card)).card + 1 := by
  intro n x y hx hy
  let s := Finset.univ.filter (fun i : Fin n => x i ≠ y i)
  have dist : hammingDist x y = s.card := by rfl
  have odd : Odd s.card := by
    have h := bitCounts x y Finset.univ
    change Odd (Finset.univ.filter (fun i : Fin n => x i ≠ y i)).card
    rw [Nat.odd_iff] at hx ⊢
    rw [Nat.even_iff] at hy
    omega
  have last : pref s n = s.card := by
    have h : s.filter (fun i => i.val < n) = s := by
      ext i
      simp
    exact congrArg Finset.card h
  have stop : ¬ crossing s n := fun h => h.2.2 (last.symm ▸ odd)
  have endCount : downs s (n+1) = downs s n := by simp [downsStep, stop]
  have h := walk s n
  rw [last, endCount, Nat.odd_iff.mp odd] at h
  have spelling (t : Nat) : pref s t =
      (Finset.univ.filter (fun k : Fin n => k.val < t ∧ x k ≠ y k)).card := by
    simp [pref, s, Finset.filter_filter, and_comm]
  rw [dist]
  simpa only [downs, crossing, spelling] using h
