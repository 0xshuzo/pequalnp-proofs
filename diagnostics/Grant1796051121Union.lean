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

set_option maxRecDepth 12000 in
theorem packingData : (∀ q, neigh (seed q) q = true ∧ neigh (avoid q) q = false) ∧
    ∀ i j, i ≠ j → seed i ⊆ avoid j ∨ seed j ⊆ avoid i := by decide

theorem joinedSep {A Q I : Type} [DecidableEq A] {k : Nat}
    (F : Finset A → Q → Bool) (p : Finset A → Fin k → Bool)
    (minus : Finset A → Q → I → Bool)
    (read : (Fin k → Bool) → (I → Bool) → Q → Bool)
    (Fmono : ∀ {x y q}, x ⊆ y → F x q = true → F y q = true)
    (joins : ∀ x y i, p (x ∪ y) i = (p x i || p y i))
    (anti : ∀ {x y q i}, x ⊆ y → minus y q i = true → minus x q i = true)
    (rm : ∀ {a b u v q}, (∀ i, a i = true → b i = true) →
        (∀ i, u i = true → v i = true) → read a u q = true → read b v q = true)
    (eval : ∀ x q, read (p x) (minus x q) q = F x q)
    {x y q} (hx : F x q = true) (hy : F y q = false) :
    ∃ i, p x i = true ∧ p y i = false := by
  classical
  by_contra no
  have ord : ∀ i, p (x ∪ y) i = true → p y i = true := by
    intro i hi
    cases e : p y i with
    | true => rfl
    | false =>
      have l : p x i = true := by simpa [joins,e] using hi
      exact False.elim (no ⟨i,l,e⟩)
  have top : F (x ∪ y) q = true := Fmono Finset.subset_union_left hx
  have fall : ∀ i, minus (x ∪ y) q i = true → minus y q i = true :=
    fun _ t => anti Finset.subset_union_right t
  have impossible := rm ord fall ((eval (x ∪ y) q).trans top)
  rw [eval,hy] at impossible
  contradiction

theorem unionBank {k : Nat} {I : Type} (p : Finset (Fin 6) → Fin k → Bool)
    (minus : Finset (Fin 6) → Fin 6 → I → Bool)
    (read : (Fin k → Bool) → (I → Bool) → Fin 6 → Bool)
    (joins : ∀ x y i, p (x ∪ y) i = (p x i || p y i))
    (anti : ∀ {x y q i}, x ⊆ y → minus y q i = true → minus x q i = true)
    (rm : ∀ {a b u v q}, (∀ i, a i = true → b i = true) →
        (∀ i, u i = true → v i = true) → read a u q = true → read b v q = true)
    (eval : ∀ x q, read (p x) (minus x q) q = neigh x q) : 6 ≤ k := by
  have pm : ∀ (x y : Finset (Fin 6)), x ⊆ y → ∀ i, p x i = true → p y i = true := by
    intro x y sub i live
    have h := joins x y i
    simpa [Finset.union_eq_right.mpr sub,live] using h
  apply noPacking (rel := fun x y => x ⊆ y) p pm seed avoid _ packingData.2
  intro q
  apply joinedSep neigh p minus read _ joins (@anti) (@rm) eval (packingData.1 q).1 (packingData.1 q).2
  intro x y q sub hx
  obtain ⟨r,hr,b⟩ := of_decide_eq_true hx
  exact decide_eq_true ⟨r,sub hr,b⟩

end Shore9750
