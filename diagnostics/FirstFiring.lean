import Mathlib
import PEqualNP.Defs

namespace CrownFirst17394
def applyGate {A : Type} [DecidableEq A] (left right : A) (deposit state : Finset A) :=
  if left ∈ state ∧ right ∈ state then state ∪ deposit else state

structure Gate (A : Type) where
  left : A
  right : A
  deposit : Finset A

def run {A : Type} [DecidableEq A] (gs : List (Gate A)) (s : Finset A) :=
  gs.foldl (fun state g => applyGate g.left g.right g.deposit state) s

theorem still {A : Type} [DecidableEq A] (gs : List (Gate A)) (s : Finset A)
    (cold : ∀ g ∈ gs, ¬(g.left ∈ s ∧ g.right ∈ s)) : run gs s = s := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have off := cold g (by simp)
    change run gs (applyGate g.left g.right g.deposit s) = s
    rw [applyGate,if_neg off]
    exact ih (fun h hh => cold h (by simp [hh]))

theorem first {A : Type} [DecidableEq A] (gs : List (Gate A)) (s : Finset A) (out : A)
    (absent : out ∉ s) (yes : out ∈ run gs s) : ∃ g ∈ gs, g.left ∈ s ∧ g.right ∈ s := by
  by_contra! h
  rw [still gs s (by
    intro g hg b
    exact h g hg b.1 b.2)] at yes
  exact absent yes

theorem cross {A : Type} [DecidableEq A] (gs : List (Gate A)) (r c : Finset A) (out : A) (dual : A → A)
    (sides : ∀ g ∈ gs, dual g.left = g.right ∧ dual g.right = g.left)
    (rc : ∀ g ∈ gs, ¬(g.left ∈ r ∧ g.right ∈ r))
    (cc : ∀ g ∈ gs, ¬(g.left ∈ c ∧ g.right ∈ c))
    (no : out ∉ r ∪ c) (yes : out ∈ run gs (r ∪ c)) :
    ∃ x ∈ r, dual x ∈ c := by
  obtain ⟨g,hg,l,h⟩ := first gs _ out no yes
  obtain ⟨lr,rl⟩ := sides g hg
  rcases Finset.mem_union.mp l with a|a <;> rcases Finset.mem_union.mp h with b|b
  · exact (rc g hg ⟨a,b⟩).elim
  · exact ⟨g.left,a,lr ▸ b⟩
  · exact ⟨g.right,b,rl ▸ a⟩
  · exact (cc g hg ⟨a,b⟩).elim

theorem allocate {I : Type} [Fintype I] (count : I → ℕ) (live : ∀ i, 1 ≤ count i)
    (m f : ℕ) (nodes : Fintype.card I = m + f + 16)
    (occurrences : ∑ i, count i = 2*m + 2*f + 1) (cap : m + f ≤ 20) :
    ∑ i, (count i - 1) ≤ 5 := by
  have each (i : I) : count i - 1 + 1 = count i := by have := live i; omega
  have eq : (∑ i, (count i - 1)) + Fintype.card I = ∑ i, count i := by
    simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one]
      using (Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => each i))
  omega
end CrownFirst17394
