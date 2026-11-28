import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

namespace PEqualNP.Outside.L_meta_60338

noncomputable section
open Finset
open scoped BigOperators

def tally {X : Type*} [Fintype X] (w : X → ℕ) (f : X → Bool) := ∑ x, if f x then w x else 0

lemma twoDisjoint {X : Type*} [Fintype X] (w : X → ℕ) (f g : X → Bool) (D : ℕ)
    (hfg : ∀ x, ¬(f x = true ∧ g x = true))
    (hD : (∑ x, w x) ≤ 2*D) (hf : D ≤ tally w f) (hg : D ≤ tally w g) :
    (∑ x, w x) = 2*D ∧ tally w f = D ∧ tally w g = D ∧
      ∀ x, 0 < w x → g x = !(f x) := by
  classical
  let both := fun x => (if f x then w x else 0)+(if g x then w x else 0)
  have hpoint (x : X) : both x ≤ w x := by
    have lim := hfg x
    cases h : f x <;> cases k : g x <;> simp_all [both]
  have hs : tally w f + tally w g = ∑ x, both x := by
    simp only [tally,both,Finset.sum_add_distrib]
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun (x : X) _ => hpoint x)
  refine ⟨by omega,by omega,by omega,?_⟩
  intro x hx
  by_contra ne
  have hlt : both x < w x := by
    have lim := hfg x
    cases h : f x <;> cases k : g x <;> simp_all [both]
  have strict : (∑ x, both x) < ∑ x, w x :=
    Finset.sum_lt_sum (fun y _ => hpoint y) ⟨x,Finset.mem_univ _,hlt⟩
  omega

lemma tallyPair {X : Type*} [Fintype X] (w : X → ℕ) (f g : X → Bool) :
    tally w (fun x => xor (f x) (g x)) + 2*tally w (fun x => f x && g x) =
      tally w f+tally w g := by
  classical
  simp only [tally, Finset.mul_sum, ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  cases f x <;> cases g x <;> simp <;> omega

lemma weightedCongr {X : Type*} [Fintype X] (w : X → ℕ) {f g : X → Bool}
    (agree : ∀ x, 0 < w x → f x = g x) : tally w f = tally w g := by
  classical
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : 0 < w x
  · rw [agree x h]
  · have z : w x = 0 := by omega
    simp [z]

lemma doubleOverlap {X : Type*} [Fintype X] (w : X → ℕ) (f g ng : X → Bool) (D : ℕ)
    (total : (∑ x, w x) = 2*D) (hf : tally w f = D) (hg : tally w g = D)
    (hn : ∀ x, 0 < w x → ng x = !(g x))
    (dl : D ≤ tally w (fun x => xor (f x) (g x)))
    (dr : D ≤ tally w (fun x => xor (f x) (ng x))) :
    2*tally w (fun x => f x && g x) = D := by
  classical
  have eq : tally w (fun x => xor (f x) (ng x)) =
      tally w (fun x => !(xor (f x) (g x))) := by
    apply weightedCongr
    intro x hx
    rw [hn x hx]
    cases f x <;> cases g x <;> rfl
  have part : tally w (fun x => xor (f x) (g x)) + tally w (fun x => !(xor (f x) (g x))) = ∑ x, w x := by
    simp only [tally, ←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    cases xor (f x) (g x) <;> simp
  have ident := tallyPair w f g
  omega

end
end PEqualNP.Outside.L_meta_60338
