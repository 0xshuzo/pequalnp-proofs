import Mathlib.Data.List.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Basic

namespace PEqualNP.Outside.L_lib_28250_aux

def graph : List (List Nat) := [[1, 3], [2, 10], [0, 16], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 2], [2, 11], [0, 12], [2, 13], [0, 14], [2, 15], [0, 2], [0, 17], [1, 18], [0, 19], [1, 20], [0, 21], [0, 1]]

def ranks : List (List Nat) := [[12, 0, 0, 13, 14, 15, 16, 17, 18, 19, 0, 2, 4, 6, 8, 10, 1, 3, 5, 7, 9, 11], [0, 13, 0, 0, 2, 4, 6, 8, 10, 12, 14, 15, 16, 17, 18, 19, 1, 3, 5, 7, 9, 11], [0, 0, 13, 0, 2, 4, 6, 8, 10, 12, 1, 3, 5, 7, 9, 11, 14, 15, 16, 17, 18, 19]]

def rank (h : Fin 3) (u : Nat) : Nat := (ranks.getD h.val []).getD u 0

abbrev allowed (h : Fin 3) (u : Nat) : Prop := 3 ≤ u ∨ u = h.val

theorem boundCheck : ∀ (h : Fin 3) (u : Fin 22), rank h u.val < 20 := by decide

theorem edgeCheck : ∀ (h : Fin 3) (u v : Fin 22), allowed h u.val → allowed h v.val →
    v.val ∈ graph.getD u.val [] → rank h u.val < rank h v.val := by decide

theorem originBound {u v : Nat} (arc : v ∈ graph.getD u []) : u < 22 := by
  by_contra! late
  have outside : graph.length ≤ u := by simpa [graph] using late
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none outside] at arc
  exact List.not_mem_nil arc

theorem noWalk (h : Fin 3) (path : Nat → Nat) (arcs : ∀ i, path (i+1) ∈ graph.getD (path i) [])
    (stay : ∀ i, allowed h (path i)) : False := by
  have vert (i : Nat) : path i < 22 := originBound (arcs i)
  have strict (i : Nat) : rank h (path i) < rank h (path (i+1)) :=
    edgeCheck h ⟨path i,vert i⟩ ⟨path (i+1),vert (i+1)⟩ (stay i) (stay (i+1)) (arcs i)
  have bound (i : Nat) : i ≤ rank h (path i) := by
    induction i with
    | zero => omega
    | succ i ih => exact (Nat.succ_le_succ ih).trans (strict i)
  exact (Nat.not_lt_of_ge (bound 20)) (boundCheck h ⟨path 20,vert 20⟩)

theorem remaining : ∀ a b : Fin 3, a ≠ b → ∃ h : Fin 3, ∀ u : Fin 3, u ≠ a → u ≠ b → u = h := by
  decide

theorem hitsPair (path : Nat → Nat) (arcs : ∀ i, path (i+1) ∈ graph.getD (path i) [])
    (a b : Fin 3) (ne : a ≠ b) : ∃ i, path i = a.val ∨ path i = b.val := by
  by_contra avoid
  obtain ⟨h,other⟩ := remaining a b ne
  apply noWalk h path arcs
  intro i
  by_cases hh : path i < 3
  · let u : Fin 3 := ⟨path i,hh⟩
    have ea : u ≠ a := fun eq => avoid ⟨i,Or.inl (congrArg Fin.val eq)⟩
    have eb : u ≠ b := fun eq => avoid ⟨i,Or.inr (congrArg Fin.val eq)⟩
    exact Or.inr (congrArg Fin.val (other u ea eb))
  · exact Or.inl (Nat.le_of_not_gt hh)

theorem common : ∀ p q : Fin 3 → Bool,
    (∀ a b : Fin 3, a ≠ b → p a = true ∨ p b = true) →
    (∀ a b : Fin 3, a ≠ b → q a = true ∨ q b = true) →
    ∃ h, p h = true ∧ q h = true := by decide

theorem twoWalks (p q : Nat → Nat) (arcs : ∀ i, p (i+1) ∈ graph.getD (p i) [] ∧ q (i+1) ∈ graph.getD (q i) [])
    (avoid : ∀ i j, p i ≠ q j) : False := by
  classical
  let seen (path : Nat → Nat) (h : Fin 3) := decide (∃ i, path i = h.val)
  have seenTwo (path : Nat → Nat) (h : ∀ i, path (i+1) ∈ graph.getD (path i) []) (a b : Fin 3) (ne : a ≠ b) :
      seen path a = true ∨ seen path b = true := by
    obtain ⟨i,e | e⟩ := hitsPair path h a b ne
    · exact Or.inl (decide_eq_true ⟨i,e⟩)
    · exact Or.inr (decide_eq_true ⟨i,e⟩)
  obtain ⟨h,hp,hq⟩ := common (seen p) (seen q)
    (seenTwo p fun i => (arcs i).1) (seenTwo q fun i => (arcs i).2)
  obtain ⟨i,hi⟩ := of_decide_eq_true hp
  obtain ⟨j,hj⟩ := of_decide_eq_true hq
  exact avoid i j (hi.trans hj.symm)

end PEqualNP.Outside.L_lib_28250_aux

open PEqualNP.Outside.L_lib_28250_aux

theorem PEqualNP.Outside.L_lib_28250 : (
  let N : List (List ℕ) := [[1, 3], [2, 10], [0, 16], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 2], [2, 11], [0, 12], [2, 13], [0, 14], [2, 15], [0, 2], [0, 17], [1, 18], [0, 19], [1, 20], [0, 21], [0, 1]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 14 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j))
  ) := by
  dsimp only
  rintro ⟨p,q,_,_,arcs,avoid⟩
  exact twoWalks p q arcs avoid
