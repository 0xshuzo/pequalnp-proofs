import PEqualNP.Defs

namespace Grant1796022446.TreePaths

def step (isAnd sibling x : Bool) : Bool :=
  if isAnd then x && sibling else x || sibling

def value (path : List (Bool × Bool)) (x : Bool) : Bool :=
  match path with
  | [] => x
  | (op,sibling)::rest => step op sibling (value rest x)

def guards : List (Bool × Bool) → Bool
  | [] => true
  | (op,sibling)::rest => guards rest && (!op || sibling)

theorem value_split (path : List (Bool × Bool)) (x : Bool) :
    value path x = (value path false || (x && guards path)) := by
  induction path with
  | nil => cases x <;> rfl
  | cons g path ih =>
    rcases g with ⟨op,sib⟩
    change step op sib (value path x) =
      (step op sib (value path false) || (x && (guards path && (!op || sib))))
    rw [ih]
    cases op <;> cases sib <;> cases x <;> cases value path false <;>
      cases guards path <;> rfl

theorem row_guard (path : List (Bool × Bool)) (empty : value path false = false) :
    value path true = guards path := by
  calc
    value path true = (value path false || (true && guards path)) := value_split path true
    _ = guards path := by simp [empty]

/-- A common ancestor of two positive singleton coordinates cannot be AND
    when toggling either coordinate changes the whole formula from 0 to 1. -/
theorem no_and (context : Bool → Bool) (a b a' b' : Bool)
    (ha : a ≤ a') (hb : b ≤ b')
    (base : context (a && b) = false)
    (one : context (a' && b) = true)
    (two : context (a && b') = true) : False := by
  cases a <;> cases b <;> cases a' <;> cases b' <;> simp_all
  exact (by decide : ¬ (true ≤ false)) hb

end Grant1796022446.TreePaths
