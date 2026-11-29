import Mathlib
namespace BalancedExchange
open Finset
open scoped BigOperators
variable {V : Type*} [DecidableEq V]
def weight (s : Finset V) (i : V) : Nat := if i∈s then 1 else 0
def load (s b : Finset V) : Nat := ∑ i ∈ b, weight s i

theorem replaceCost (s b : Finset V) (i j : V) (hi : i∈b) (hj : j∉b) :
    load s (insert j (b.erase i)) + weight s i = load s b + weight s j := by
  have fresh : j ∉ b.erase i := fun h => hj (Finset.mem_of_mem_erase h)
  have same := Finset.sum_erase_add b (weight s) hi
  unfold load
  rw [Finset.sum_insert fresh]
  omega

theorem gain (s b c : Finset V) (n : Nat) (dis : Disjoint b c)
    (edge : V → V → Prop)
    (balanced : load s b + load s c = 2*n)
    (mixed : ∃ x ∈ b ∪ c, ∃ y ∈ b ∪ c, x∈s ∧ y∉s)
    (connected : ∀ P : V → Prop, (∀ x∈b, ∀ y∈c, edge x y → (P x ↔ P y)) →
      ∀ x∈b ∪ c, ∀ y∈b ∪ c, P x ↔ P y) :
    n < load s b ∨ n < load s c ∨
      ∃ x∈b, ∃ y∈c, edge x y ∧
        (n < load s (insert y (b.erase x)) ∨ n < load s (insert x (c.erase y))) := by
  by_contra! no
  have left := no.1
  have right := no.2.1
  have same : ∀ x∈b, ∀ y∈c, edge x y → (x∈s ↔ y∈s) := by
    intro x hx y hy e
    have o := no.2.2 x hx y hy e
    have yr : y ∉ b := fun h => Finset.disjoint_left.mp dis h hy
    have xr : x ∉ c := fun h => Finset.disjoint_left.mp dis hx h
    have t := replaceCost s b x y hx yr
    have u := replaceCost s c y x hy xr
    by_cases xx : x∈s <;> by_cases yy : y∈s <;> simp [xx,yy,weight] at t u ⊢ <;> omega
  obtain ⟨x,hx,y,hy,xs,ys⟩ := mixed
  exact ys ((connected (fun z => z∈s) same x hx y hy).mp xs)
end BalancedExchange
