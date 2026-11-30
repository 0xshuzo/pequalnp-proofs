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
namespace Shore9750

def readGraph (r : Fin 6) : Nat := ![34,49,24,44,22,11] r
def neigh (x : Finset (Fin 6)) (q : Fin 6) : Bool :=
  decide (∃ r ∈ x, (readGraph r).testBit q.val = true)
def seed (q : Fin 6) : Finset (Fin 6) := {(![1,0,4,5,2,3] q : Fin 6)}
def avoid (q : Fin 6) : Finset (Fin 6) :=
  Finset.univ.filter (fun r => (readGraph r).testBit q.val = false)

end Shore9750
namespace Shore9750

def words (i : Fin 23) : Nat :=
  ![0,11,22,24,27,30,31,34,43,44,46,47,49,51,54,55,57,58,59,60,61,62,63] i
def maskLe (a b : Nat) := a &&& b == a
def maximalRows (i : Fin 23) : Finset (Fin 6) :=
  Finset.univ.filter (fun r => maskLe (readGraph r) (words i))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem profileData :
    (∀ i j, maskLe (words i) (words j) = true ↔ maximalRows i ⊆ maximalRows j) ∧
    (∀ i q, neigh (maximalRows i) q = (words i).testBit q.val) ∧
    (∀ i j, maskLe (words i) (words j) = false →
      ∃ q : Fin 6, (words i).testBit q.val = true ∧ (words j).testBit q.val = false) := by
  decide +kernel

theorem embed {k : Nat}
    (candidate : Panel (Finset (Fin 6)) (Fin 6) (fun x y => x ⊆ y) neigh k) :
    ∃ (b : Fin 23 → Fin k → Bool) (h : Fin 23 → Bool),
      (∀ i j, maskLe (words i) (words j) = true →
        (∀ v, b i v = true → b j v = true) ∧ (h i = true → h j = true)) ∧
      (∀ i j, maskLe (words i) (words j) = false →
        (∃ v, b i v = true ∧ b j v = false) ∨ (h i = false ∧ h j = true)) := by
  obtain ⟨pos,high,pm,hm,sep⟩ := separation candidate
  refine ⟨fun i => pos (maximalRows i),fun i => high (maximalRows i),?_,?_⟩
  · intro i j le
    have s := (profileData.1 i j).1 le
    exact ⟨pm _ _ s,hm _ _ s⟩
  · intro i j no
    obtain ⟨q,one,zero⟩ := profileData.2.2 i j no
    have t := sep _ _ q ((profileData.2.1 i q).trans one) ((profileData.2.1 j q).trans zero)
    by_cases ei : high (maximalRows i) = true
    · exact Or.inl (t (Or.inl ei))
    · by_cases ej : high (maximalRows j) = false
      · exact Or.inl (t (Or.inr ej))
      · have a : high (maximalRows i) = false := by cases e : high (maximalRows i) <;> simp_all
        have b : high (maximalRows j) = true := by cases e : high (maximalRows j) <;> simp_all
        exact Or.inr ⟨a,b⟩

end Shore9750
