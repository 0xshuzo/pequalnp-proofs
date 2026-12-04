import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9743.ExactPorts

abbrev V := Fin 21
def hop (p : V) : V := ⟨(p.val+2)%21,Nat.mod_lt _ (by decide)⟩
def walk (p : V) : ℕ → V
  | 0 => p
  | n+1 => hop (walk p n)
theorem cycle : ∀ p q : V, ∃ j : Fin 21, walk p j.val = q := by decide +kernel

/-- Orient one star per matched edge. The second matching forces the
same orientation around the twenty-one cycle. -/
theorem uniform (P : V → Prop) (step : ∀ i, P i → P (hop i)) :
    (∀ i, P i) ∨ (∀ i, ¬ P i) := by
  classical
  by_cases ex : ∃ i,P i
  · obtain ⟨i,pi⟩ := ex
    left
    have reach (k : ℕ) : P (walk i k) := by
      induction k with
      | zero => exact pi
      | succ k ih => exact step _ ih
    intro j
    obtain ⟨k,eq⟩ := cycle i j
    exact eq ▸ reach k.val
  · exact Or.inr (fun i p => ex ⟨i,p⟩)

/-- A bank which fixes every singleton and contains every input can be
removed before an arbitrary monotone decoder computing a linear target. -/
theorem bypass {α β : Type} [DecidableEq α] (A : Finset α → Finset α)
    (D : Finset α → β → Prop) (hit : α → β → Prop)
    (mon : ∀ X Y y, X ⊆ Y → D X y → D Y y)
    (extensive : ∀ X, X ⊆ A X) (singleton : ∀ a, A {a} = {a})
    (exactly : ∀ X y, D (A X) y ↔ ∃ a ∈ X, hit a y)
    (X : Finset α) (y : β) : D X y ↔ ∃ a ∈ X, hit a y := by
  constructor
  · intro d
    exact (exactly X y).mp (mon X (A X) y (extensive X) d)
  · rintro ⟨a,ha,hy⟩
    have minimal := (exactly {a} y).mpr ⟨a,Finset.mem_singleton_self a,hy⟩
    rw [singleton] at minimal
    exact mon {a} X y (Finset.singleton_subset_iff.mpr ha) minimal

/-- A monotone bit that accepts every positive singleton and rejects the
maximal input off its target is exactly the corresponding raw disjunction. -/
theorem identifies {α : Type} [Fintype α] [DecidableEq α] (v : Finset α → Prop) (T : Finset α)
    (mon : ∀ X Y, X ⊆ Y → v X → v Y) (inside : ∀ a ∈ T, v {a})
    (outside : ¬v (Finset.univ \ T)) (X : Finset α) :
    v X ↔ ∃ a ∈ X, a ∈ T := by
  classical
  constructor
  · intro h
    by_contra n
    apply outside (mon X _ _ h)
    intro a ha
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun t => n ⟨a,ha,t⟩⟩
  · rintro ⟨a,ha,ht⟩
    exact mon {a} X (Finset.singleton_subset_iff.mpr ha) (inside a ht)
end PEqualNP.Outside.L_meta_9743.ExactPorts
