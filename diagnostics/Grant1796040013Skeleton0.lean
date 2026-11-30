import PEqualNP.Defs

namespace Grant1796040013.Skeleton

/-- After setting every unique input low, only an external OR port can start
    a true branch. The other input of each port already has its probe value. -/
inductive Tree where
  | raw
  | join (a b : Tree)
  | andPort (a : Tree) (ext : Bool)
  | orPort (a : Tree) (ext : Bool)

def fired : Tree → Bool
  | .raw => false
  | .join a b => fired a || fired b
  | .andPort a b => fired a && b
  | .orPort a b => fired a || b

def ports : Tree → Nat
  | .raw => 0
  | .join a b => ports a + ports b
  | .andPort a _ => ports a
  | .orPort a _ => ports a + 1

def weight (b : Bool) : Nat := if b then 1 else 0

def merges : Tree → Nat
  | .raw => 0
  | .join a b => merges a + merges b + weight (fired a && fired b)
  | .andPort a _ => merges a
  | .orPort a b => merges a + weight (fired a && b)

theorem accounting (t : Tree) : merges t + weight (fired t) ≤ ports t := by
  induction t with
  | raw => decide
  | join a b ha hb =>
      simp only [merges,fired,ports]
      cases ea : fired a <;> cases eb : fired b <;>
        simp [ea,eb,weight] at ha hb ⊢ <;> omega
  | andPort a b ha =>
      simp only [merges,fired,ports]
      cases ea : fired a <;> cases b <;> simp [ea,weight] at ha ⊢ <;> omega
  | orPort a b ha =>
      simp only [merges,fired,ports]
      cases ea : fired a <;> cases b <;> simp [ea,weight] at ha ⊢ <;> omega

/-- Counts for ten unique lines of degree four and one exceptional line. -/
theorem tight (r e inside extOR extAND total : Nat)
    (readCount : inside = 19 + r + e)
    (extPrice : 30 ≤ extOR)
    (exceptionPrice : 33 ≤ extOR + (r-1))
    (active : 1 ≤ r) (bill : inside + extOR + extAND ≤ total)
    (cap : total ≤ 53) : e = 0 ∧ extAND = 0 := by omega

end Grant1796040013.Skeleton
