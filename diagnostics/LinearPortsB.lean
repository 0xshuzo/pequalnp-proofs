import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9743.LinearPortsB
variable {α ι β : Type} [DecidableEq α]

/-- The scalar target is an OR on the first shore for each fixed
opposite-shore input, even when the decoder between the shores is arbitrary monotone. -/
theorem lowerPorts (A B : Finset α → ι → Prop)
    (decode : (ι → Prop) → β → Prop) (hit : α → β → Prop)
    (inc : ∀ X a, a∈X → ∀ j, B {a} j → B X j)
    (mono : ∀ p q y, (∀ j, p j → q j) → decode p y → decode q y)
    (small : ∀ X j, B X j → A X j)
    (single : ∀ a j, A {a} j → B {a} j)
    (correct : ∀ X y, decode (A X) y ↔ ∃ a∈X, hit a y)
    (X : Finset α) (y : β) : decode (B X) y ↔ ∃ a∈X, hit a y := by
  constructor
  · intro v
    exact (correct X y).mp (mono _ _ y (small X) v)
  · rintro ⟨a,ax,hy⟩
    have d := (correct {a} y).mpr ⟨a,Finset.mem_singleton_self a,hy⟩
    exact mono _ _ y (fun j h => inc X a ax j (single a j h)) d

def lin (A : Finset α → ι → Prop) (X : Finset α) (j : ι) :=
  ∃ a∈X, A {a} j

theorem all_linear (A : Finset α → ι → Prop)
    (decode : (ι → Prop) → β → Prop) (hit : α → β → Prop)
    (inc : ∀ X a, a∈X → ∀ j, A {a} j → A X j)
    (mono : ∀ p q y, (∀ j, p j → q j) → decode p y → decode q y)
    (correct : ∀ X y, decode (A X) y ↔ ∃ a∈X, hit a y)
    (X : Finset α) (y : β) : decode (lin A X) y ↔ ∃ a∈X, hit a y := by
  apply lowerPorts A (lin A) decode hit _ mono _ _ correct X y
  · rintro x a ax j ⟨b,ba,h⟩
    have eqb : b = a := Finset.mem_singleton.mp ba
    rw [eqb] at h
    exact ⟨a,ax,h⟩
  · rintro x j ⟨a,ax,aj⟩
    exact inc x a ax j aj
  · intro a j h
    exact ⟨a,Finset.mem_singleton_self a,h⟩
end PEqualNP.Outside.L_meta_9743.LinearPortsB
