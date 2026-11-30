import PEqualNP.Defs

namespace Shore9750

def leMask (x y : Nat) : Prop := x &&& y = x

def Panel (X Q : Type) (leX : X → X → Prop) (F : X → Q → Bool) (k : Nat) : Prop :=
  ∃ (pos : X → Fin k → Bool) (high : X → Bool)
    (read : (Fin k → Bool) → Bool → Q → Bool),
    (∀ x y, leX x y → ∀ i, pos x i = true → pos y i = true) ∧
    (∀ x y, leX x y → high x = true → high y = true) ∧
    (∀ a b s t q, (∀ i, a i = true → b i = true) →
      (s = true → t = true) → read a s q = true → read b t q = true) ∧
    (∀ x q, read (pos x) (!(high x)) q = F x q)

theorem separation {X Q : Type} {k : Nat} {leX : X → X → Prop} {F : X → Q → Bool}
    (H : Panel X Q leX F k) :
    ∃ (pos : X → Fin k → Bool) (high : X → Bool),
      (∀ x y, leX x y → ∀ i, pos x i = true → pos y i = true) ∧
      (∀ x y, leX x y → high x = true → high y = true) ∧
      ∀ x y q, F x q = true → F y q = false →
        (high x = true ∨ high y = false) → ∃ i, pos x i = true ∧ pos y i = false := by
  classical
  obtain ⟨p,h,read,pm,hm,rm,ev⟩ := H
  refine ⟨p,h,pm,hm,?_⟩
  intro x y q fx fy hh
  by_contra no
  have ord : ∀ i, p x i = true → p y i = true := by
    intro i hi
    cases e : p y i with
    | true => rfl
    | false => exact False.elim (no ⟨i,hi,e⟩)
  have sign : (!(h x)) = true → (!(h y)) = true := by
    rcases hh with a|b
    · simp [a]
    · simp [b]
  have t := rm (p x) (p y) (!(h x)) (!(h y)) q ord sign ((ev x q).trans fx)
  rw [ev,fy] at t
  contradiction

theorem noPacking {X : Type} {k d : Nat} {rel : X → X → Prop}
    (pos : X → Fin k → Bool)
    (pm : ∀ x y, rel x y → ∀ i, pos x i = true → pos y i = true)
    (left right : Fin d → X)
    (charged : ∀ j, ∃ i, pos (left j) i = true ∧ pos (right j) i = false)
    (cross : ∀ j l, j ≠ l → rel (left j) (right l) ∨ rel (left l) (right j)) :
    d ≤ k := by
  classical
  choose f live dead using charged
  have inject : Function.Injective f := by
    intro a b eq
    by_contra ne
    rcases cross a b ne with ab|ba
    · have t := pm _ _ ab _ (live a)
      rw [eq,dead b] at t
      contradiction
    · have t := pm _ _ ba _ (live b)
      rw [←eq,dead a] at t
      contradiction
  simpa using Fintype.card_le_of_injective f inject

end Shore9750
