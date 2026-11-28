import PEqualNP.Defs
import PEqualNP.Outside.L_meta_29768

namespace Probe60323
open Finset

def budget (t : Nat) : Nat :=
  if h : t = 0 then 0 else t + budget (t/2)
termination_by t
decreasing_by omega

private def wt {α C : Type*} (w : C → α → Bool) (s : Finset α) (c : C) : Nat :=
  (s.filter (fun x => w c x = true)).card

private theorem split_card {α : Type*} [DecidableEq α] (s : Finset α) (f : α → Bool) :
    (s.filter (fun x => f x = true)).card + (s.filter (fun x => f x = false)).card = s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    cases h : f a <;> simp [Finset.filter_insert,h,ha,Finset.mem_filter] <;> omega

private theorem weight_identity {α : Type*} [DecidableEq α] (s : Finset α) (f g : α → Bool) :
    (s.filter (fun x => g x = true)).card +
    (s.filter (fun x => xor (f x) (g x) = true)).card =
    (s.filter (fun x => f x = true)).card +
    2*((s.filter (fun x => f x = false)).filter (fun x => g x = true)).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    cases hf : f a <;> cases hg : g a <;>
      simp [Finset.filter_insert,hf,hg,ha,Finset.mem_filter] at ih ⊢ <;> omega

theorem code_bound {α C : Type*} [DecidableEq α] [Nonempty C] (w : C → α → Bool)
    (add : ∀ a b, ∃ c, ∀ x, w c x = xor (w a x) (w b x)) (t : Nat) (s : Finset α)
    (detect : ∀ x ∈ s, ∃ c, w c x = true) (small : ∀ c, (s.filter (fun x => w c x = true)).card ≤ t) :
    s.card ≤ budget t := by
  classical
  induction t using Nat.strong_induction_on generalizing s with
  | ind t ih =>
    by_cases ht : t=0
    · subst t
      have hs : s = ∅ := by
        by_contra hs
        obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr hs
        obtain ⟨c,hc⟩ := detect x hx
        have nn : (s.filter (fun x => w c x = true)).Nonempty := ⟨x,Finset.mem_filter.mpr ⟨hx,hc⟩⟩
        have := Finset.card_pos.mpr nn
        have := small c
        omega
      simp [hs]
    · let S := s.powerset.filter fun A => ∃ c, A = s.filter (fun x => w c x = true)
      have hm (c : C) : s.filter (fun x => w c x = true) ∈ S := by
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), c,rfl⟩
      obtain ⟨A,hA,large⟩ := S.exists_max_image Finset.card ⟨_,hm (Classical.arbitrary C)⟩
      obtain ⟨a,ha⟩ := (Finset.mem_filter.mp hA).2
      subst A
      let rest := s.filter (fun x => w a x = false)
      have resBound (b : C) : (rest.filter (fun x => w b x=true)).card ≤ t/2 := by
        obtain ⟨c,hc⟩ := add a b
        have id := weight_identity s (w a) (w b)
        have cmpb := large _ (hm b)
        have cmpc := large _ (hm c)
        have heq : (fun x => xor (w a x) (w b x)) = w c := funext (fun x => (hc x).symm)
        simp only [← heq] at cmpc
        have cap := small a
        dsimp [rest]
        omega
      have sub := ih (t/2) (by omega) rest (fun x hx => detect x (Finset.mem_filter.mp hx).1) resBound
      have hsum := split_card s (w a)
      have cap := small a
      change (s.filter (fun x => w a x = false)).card ≤ budget (t/2) at sub
      rw [budget]; simp only [ht, ↓reduceDIte, ↓reduceIte]
      omega
theorem score (t : Nat) : budget t + t.bitIndices.length = 2*t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases z : t=0
    · subst t
      simp [budget,Nat.bitIndices_zero]
    · have prev := ih (t/2) (by omega)
      have unfoldBudget : budget t = t+budget (t/2) := by rw [budget]; simp only [z, ↓reduceDIte, ↓reduceIte]
      rw [unfoldBudget]
      by_cases odd : t%2=0
      · have e : 2*(t/2)=t := by omega
        have bits := Nat.bitIndices_two_mul (t/2)
        rw [e] at bits
        rw [bits,List.length_map]
        omega
      · have e : 2*(t/2)+1=t := by omega
        have bits := Nat.bitIndices_two_mul_add_one (t/2)
        rw [e] at bits
        simp only [bits,List.length_cons,List.length_map]
        omega

theorem dims (L : List Nat) :
    (L.map (fun i => i+1)).sum ≤ (L.map (fun i => 2^i)).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons,List.sum_cons]
    have hi := Nat.lt_two_pow_self (n:=i)
    omega

theorem blockCard (L : List Nat) : (L.map (fun i => 2^(i+1)-1)).sum + L.length =
    2*(L.map (fun i => 2^i)).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,pow_succ] at ih ⊢
    have := Nat.two_pow_pos i
    omega

end Probe60323
