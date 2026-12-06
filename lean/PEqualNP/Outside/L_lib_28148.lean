import Mathlib.Data.Fintype.Perm
namespace PEqualNP.Outside.L_lib_28148_aux
-- SPDX-License-Identifier: Apache-2.0
-- bose317. L-lib-28148. Original bounded path checker for two infinite walks.
-- Keep one walk fixed when it repeats a vertex, and search for a collision.
abbrev Graph := List (List Nat)
def check (G : Graph) : Nat → Nat → Nat → List Nat → List Nat → Bool
  | 0,_,_,_,_ => false
  | n+1,a,b,x,y =>
    if a=b ∨ a ∈ y ∨ b ∈ x then true
    else if a ∉ x ∧ (b ∈ y ∨ x.length ≤ y.length) then
      (G.getD a []).all (fun k => check G n k b (a::x) y)
    else
      (G.getD b []).all (fun k => check G n a k x (b::y))
theorem sound (G : Graph) (p q : Nat → Nat)
    (next : ∀ i, p (i+1) ∈ G.getD (p i) [] ∧ q (i+1) ∈ G.getD (q i) [])
    (dis : ∀ i j, p i ≠ q j) (n i j : Nat) (x y : List Nat)
    (px : ∀ z ∈ x, ∃ k, p k = z) (qy : ∀ z ∈ y, ∃ k, q k = z)
    (cert : check G n (p i) (q j) x y = true) : False := by
  induction n generalizing i j x y with
  | zero => cases cert
  | succ n ih =>
    have ne : ¬(p i = q j ∨ p i ∈ y ∨ q j ∈ x) := by
      rintro (h|h|h)
      · exact dis i j h
      · obtain ⟨k,e⟩ := qy _ h;exact dis i k e.symm
      · obtain ⟨k,e⟩ := px _ h;exact dis k j e
    have add (r : Nat → Nat) (s : List Nat) (l : Nat) (rs : ∀ z ∈ s, ∃ k, r k = z) :
        ∀ z ∈ r l :: s, ∃ k, r k = z := by
      intro z hz
      rcases List.mem_cons.mp hz with e|t
      · exact ⟨l,e.symm⟩
      · exact rs z t
    rw [check,if_neg ne] at cert
    split at cert
    · exact ih (i+1) j _ _ (add p x i px) qy (List.all_eq_true.mp cert _ (next i).1)
    · exact ih i (j+1) _ _ px (add q y j qy) (List.all_eq_true.mp cert _ (next j).2)

def G : Graph := [[15, 21], [19, 20], [3, 8], [1, 4], [5, 10], [3, 6], [7, 12], [2, 3], [9, 14], [3, 10], [11, 16], [5, 12], [13, 18], [7, 8], [15, 20], [9, 16], [17, 21], [11, 18], [19, 23], [13, 14], [0, 15], [18, 22], [17, 23], [1, 19]]
theorem checking : check G 51 0 1 [] [] = true := by decide +kernel
end PEqualNP.Outside.L_lib_28148_aux
open PEqualNP.Outside.L_lib_28148_aux
theorem PEqualNP.Outside.L_lib_28148 : let N : List (List ℕ) := [[15, 21], [19, 20], [3, 8], [1, 4], [5, 10], [3, 6], [7, 12], [2, 3], [9, 14], [3, 10], [11, 16], [5, 12], [13, 18], [7, 8], [15, 20], [9, 16], [17, 21], [11, 18], [19, 23], [13, 14], [0, 15], [18, 22], [17, 23], [1, 19]]
¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  rintro N ⟨p,q,x,y,h,v⟩
  exact sound G p q h v 51 0 0 [] [] (by simp) (by simp) (by rw [x,y];exact checking)
