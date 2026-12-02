import Mathlib
import PEqualNP.Defs

namespace CrownReverse17394
variable {A I : Type} [DecidableEq A] [DecidableEq I]

def Emits (active : I → Prop) (ports : I → Finset A) (p : A) := ∃ i, active i ∧ p ∈ ports i

def push (left right : I) (toPort : Finset A) (before : I → Finset A) (i : I) :=
  if i = left ∨ i = right then before i ∪ toPort else before i

theorem reverse_or (active : I → Prop) (ports : I → Finset A) (left right : I) (toPort : Finset A) (p : A) :
    Emits active (push left right toPort ports) p ↔
    Emits active ports p ∨ ((active left ∨ active right) ∧ p ∈ toPort) := by
  classical
  constructor
  · rintro ⟨i,hi,hp⟩
    by_cases used : i = left ∨ i = right
    · rw [push,if_pos used,Finset.mem_union] at hp
      rcases hp with old|new
      · exact Or.inl ⟨i,hi,old⟩
      · exact Or.inr ⟨used.elim (fun e => Or.inl (e ▸ hi)) (fun e => Or.inr (e ▸ hi)),new⟩
    · rw [push,if_neg used] at hp
      exact Or.inl ⟨i,hi,hp⟩
  · rintro (⟨i,a,b⟩|⟨h,hp⟩)
    · refine ⟨i,a,?_⟩
      by_cases used : i = left ∨ i = right <;> simp [push,used,b]
    · rcases h with hl|hr
      · exact ⟨left,hl,by simp [push,hp]⟩
      · exact ⟨right,hr,by simp [push,hp]⟩

def mergePart (residual : I → Finset A) (use : I → Bool) (Y : Finset A) (i : I) :=
  if use i then residual i ∪ Y else residual i

theorem shared_occurrence (active : I → Prop) (residual : I → Finset A) (use : I → Bool) (Y : Finset A) (p : A) :
    Emits active (mergePart residual use Y) p ↔
    Emits active residual p ∨ ((∃ i, active i ∧ use i = true) ∧ p ∈ Y) := by
  constructor
  · rintro ⟨i,hi,hp⟩
    cases h : use i with
    | false =>
      exact Or.inl ⟨i,hi,by simpa [mergePart,h] using hp⟩
    | true =>
      rw [mergePart,h,if_pos rfl,Finset.mem_union] at hp
      rcases hp with old|new
      · exact Or.inl ⟨i,hi,old⟩
      · exact Or.inr ⟨⟨i,hi,h⟩,new⟩
  · rintro (⟨i,hi,hp⟩|⟨⟨i,hi,h⟩,hp⟩)
    · refine ⟨i,hi,?_⟩
      cases h : use i <;> simp [mergePart,h,hp]
    · exact ⟨i,hi,by simp [mergePart,h,hp]⟩

inductive Expr (A : Type) where
  | atom : A → Expr A
  | hole : Expr A
  | join : Expr A → Expr A → Expr A

def Expr.eval (Y : Finset A) : Expr A → Finset A
  | .atom a => {a}
  | .hole => Y
  | .join e f => e.eval Y ∪ f.eval Y

def Expr.used : Expr A → Bool
  | .atom _ => false
  | .hole => true
  | .join e f => e.used || f.used

theorem Expr.factor (e : Expr A) (Y : Finset A) :
    e.eval Y = if e.used then e.eval ∅ ∪ Y else e.eval ∅ := by
  induction e with
  | atom a => simp [eval,used]
  | hole => simp [eval,used]
  | join e f ie ih =>
    simp only [eval,used]
    rw [ie,ih]
    by_cases he : e.used = true <;> by_cases hf : f.used = true <;>
      simp [he,hf,Bool.or_eq_true,Finset.union_assoc,Finset.union_comm,Finset.union_left_comm]
end CrownReverse17394
