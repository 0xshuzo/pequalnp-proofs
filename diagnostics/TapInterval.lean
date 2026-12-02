import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9755.TapInterval

inductive Core (α : Type)
  | raw (x : α)
  | both (left right : Core α)
  | either (left right : Core α)
  | tap (slot : ℕ) (old : Core α)

def Core.run {α} (S : Finset ℕ) (h : Bool) (env : α → Bool) : Core α → Bool
  | .raw v => env v
  | .both a b => a.run S h env && b.run S h env
  | .either a b => a.run S h env || b.run S h env
  | .tap i a => if i ∈ S then h else a.run S h env

theorem and_toward (c a b x y : Bool)
    (one : a=c → x=c) (two : b=c → y=c) : (a && b)=c → (x && y)=c := by
  cases c <;> cases a <;> cases b <;> cases x <;> cases y <;> decide +revert

theorem or_toward (c a b x y : Bool)
    (one : a=c → x=c) (two : b=c → y=c) : (a || b)=c → (x || y)=c := by
  cases c <;> cases a <;> cases b <;> cases x <;> cases y <;> decide +revert

theorem toward {α} (tree : Core α) {A B : Finset ℕ} (inc : A ⊆ B)
    (h : Bool) (env : α → Bool) : tree.run A h env = h → tree.run B h env = h := by
  induction tree with
  | raw v => exact id
  | both a b ra rb => exact and_toward h _ _ _ _ ra rb
  | either a b ra rb => exact or_toward h _ _ _ _ ra rb
  | tap i a rec =>
    by_cases hin : i ∈ B
    · simp [Core.run, hin]
    · have hout : i ∉ A := fun mem => hin (inc mem)
      simpa [Core.run, hin, hout] using rec

def Fits {α Y : Type} (T : Core α) (S : Finset ℕ) (env : Y → α → Bool)
    (helper target : Y → Bool) := ∀ y, T.run S (helper y) (env y) = target y

def Safe {α Y : Type} (T : Core α) (S : Finset ℕ) (env : Y → α → Bool)
    (helper target : Y → Bool) := ∀ y, helper y ≠ target y → T.run S (helper y) (env y) = target y

def Reaches {α Y : Type} (T : Core α) (S : Finset ℕ) (env : Y → α → Bool)
    (helper target : Y → Bool) := ∀ y, helper y = target y → T.run S (helper y) (env y) = target y

theorem smaller_safe {α Y : Type} {T : Core α} {A S : Finset ℕ}
    {env : Y → α → Bool} {H F : Y → Bool} (sub : A ⊆ S) (fit : Fits T S env H F) :
    Safe T A env H F := by
  intro y diff
  by_contra wrong
  have eq : T.run A (H y) (env y) = H y := by
    cases ex : T.run A (H y) (env y) <;> cases eh : H y <;> cases ef : F y <;> simp_all
  exact diff ((toward T sub _ _ eq).symm.trans (fit y))

theorem larger_reaches {α Y : Type} {T : Core α} {S B : Finset ℕ}
    {env : Y → α → Bool} {H F : Y → Bool} (sub : S ⊆ B) (fit : Fits T S env H F) :
    Reaches T B env H F := by
  intro y eq
  exact (toward T sub _ _ ((fit y).trans eq.symm)).trans eq

theorem all_singletons {α Y : Type} {T : Core α} {S : Finset ℕ}
    {env : Y → α → Bool} {H F : Y → Bool} (fit : Fits T S env H F) :
    ∀ i ∈ S, Safe T {i} env H F := by
  intro i hi
  apply smaller_safe _ fit
  simpa using hi

theorem fits_iff {α Y : Type} (T : Core α) (S : Finset ℕ) (env : Y → α → Bool)
    (H F : Y → Bool) : Fits T S env H F ↔ Safe T S env H F ∧ Reaches T S env H F := by
  constructor
  · intro fit
    exact ⟨fun y _ => fit y, fun y _ => fit y⟩
  · rintro ⟨safe, reaches⟩ y
    by_cases eq : H y = F y
    · exact reaches y eq
    · exact safe y eq

end PEqualNP.Outside.L_meta_9755.TapInterval
