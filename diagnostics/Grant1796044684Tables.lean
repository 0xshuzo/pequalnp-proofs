import PEqualNP.Defs
namespace Board18963
abbrev I := Fin 3
abbrev R := Fin 5
abbrev Word := Fin 64
def coord (i j:I) : Nat := match i.val,j.val with
  | 0,1=>0 | 0,2=>1 | 1,0=>2 | 1,2=>3 | 2,0=>4 | _,_=>5
def cell (w:Word) (i j:I) : Prop := i=j ∨ w.val.testBit (coord i j)=true
instance (w:Word) (i j:I) : Decidable (cell w i j) := by unfold cell; infer_instance
def squareFree (w:Word) : Prop := ∀i j k l:I,i≠j→k≠l→cell w i k→cell w i l→cell w j k→¬cell w j l
instance (w:Word) : Decidable (squareFree w) := by unfold squareFree; infer_instance
def tests : List (List Nat) := [
  [7, 14, 21, 28, 35],
  [7, 14, 28, 35, 42],
  [7, 14, 21, 28, 42],
  [7, 14, 28, 42, 56],
  [7, 21, 28, 35, 49],
  [0, 0, 0, 0, 0],
  [7, 21, 28, 56, 34],
  [0, 0, 0, 0, 0],
  [7, 14, 21, 28, 49],
  [7, 14, 28, 56, 33],
  [7, 14, 21, 28, 56],
  [0, 0, 0, 0, 0],
  [7, 21, 28, 49, 56],
  [0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0],
  [7, 21, 35, 42, 49],
  [7, 35, 42, 56, 20],
  [0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0],
  [7, 21, 35, 49, 56],
  [0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0],
  [7, 21, 49, 56, 10],
  [7, 56, 10, 20, 33],
  [0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0],
  [7, 14, 35, 42, 49],
  [7, 14, 35, 42, 56],
  [7, 14, 42, 56, 17],
  [0, 0, 0, 0, 0],
  [7, 35, 49, 56, 12],
  [0, 0, 0, 0, 0],
  [7, 56, 12, 17, 34],
  [0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0],
  [7, 35, 42, 49, 56],
  [0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0]]

def chooseRow (w:Word) (r:R) := (tests.getD w.val []).getD r.val 0
def left (w:Word) (r:R) (i:I) := (chooseRow w r).testBit i.val
def right (w:Word) (r:R) (i:I) := (chooseRow w r).testBit (3+i.val)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked : ∀ w:Word,squareFree w →
    (∀r:R,∀i j:I,cell w i j → left w r i=true → right w r j=false) ∧
    (∀r t:R,r≠t → ∃i:I,(left w r i=true ∨ left w t i=true) ∧ (right w r i=true ∨ right w t i=true)) := by
  decide +kernel

def encode (a b c d e f:Bool) : Word :=
  ⟨a.toNat+2*b.toNat+4*c.toNat+8*d.toNat+16*e.toNat+32*f.toNat,by
    have h (t:Bool) : t.toNat≤1 := by cases t <;> decide
    have:=h a;have:=h b;have:=h c;have:=h d;have:=h e;have:=h f;omega⟩
def wordOf (M:I→I→Bool) : Word := encode (M 0 1) (M 0 2) (M 1 0) (M 1 2) (M 2 0) (M 2 1)
def testBitAt (a b c d e f:Bool) (k:Fin 6) := (![a,b,c,d,e,f] : Fin 6→Bool) k
set_option maxHeartbeats 0 in
theorem bits : ∀a b c d e f:Bool,∀k:Fin 6,(encode a b c d e f).val.testBit k.val = testBitAt a b c d e f k := by
  decide +kernel
lemma correct (M:I→I→Bool) (diag:∀i,M i i=true) (i j:I) : cell (wordOf M) i j ↔ M i j=true := by
  fin_cases i <;> fin_cases j
  · exact ⟨fun _=>diag _,fun _=>Or.inl rfl⟩
  · have eq := bits (M 0 1) (M 0 2) (M 1 0) (M 1 2) (M 2 0) (M 2 1) 0
    change ((0 : I) = 1 ∨ (wordOf M).val.testBit 0 = true) ↔ M 0 1=true
    change (wordOf M).val.testBit 0 = M 0 1 at eq
    rw [eq]
    exact ⟨fun z=>z.resolve_left (by decide),Or.inr⟩
  · have eq := bits (M 0 1) (M 0 2) (M 1 0) (M 1 2) (M 2 0) (M 2 1) 1
    change ((0 : I) = 2 ∨ (wordOf M).val.testBit 1 = true) ↔ M 0 2=true
    change (wordOf M).val.testBit 1 = M 0 2 at eq
    rw [eq]
    exact ⟨fun z=>z.resolve_left (by decide),Or.inr⟩
  · have eq := bits (M 0 1) (M 0 2) (M 1 0) (M 1 2) (M 2 0) (M 2 1) 2
    change ((1 : I) = 0 ∨ (wordOf M).val.testBit 2 = true) ↔ M 1 0=true
    change (wordOf M).val.testBit 2 = M 1 0 at eq
    rw [eq]
    exact ⟨fun z=>z.resolve_left (by decide),Or.inr⟩
  · exact ⟨fun _=>diag _,fun _=>Or.inl rfl⟩
  · have eq := bits (M 0 1) (M 0 2) (M 1 0) (M 1 2) (M 2 0) (M 2 1) 3
    change ((1 : I) = 2 ∨ (wordOf M).val.testBit 3 = true) ↔ M 1 2=true
    change (wordOf M).val.testBit 3 = M 1 2 at eq
    rw [eq]
    exact ⟨fun z=>z.resolve_left (by decide),Or.inr⟩
  · have eq := bits (M 0 1) (M 0 2) (M 1 0) (M 1 2) (M 2 0) (M 2 1) 4
    change ((2 : I) = 0 ∨ (wordOf M).val.testBit 4 = true) ↔ M 2 0=true
    change (wordOf M).val.testBit 4 = M 2 0 at eq
    rw [eq]
    exact ⟨fun z=>z.resolve_left (by decide),Or.inr⟩
  · have eq := bits (M 0 1) (M 0 2) (M 1 0) (M 1 2) (M 2 0) (M 2 1) 5
    change ((2 : I) = 1 ∨ (wordOf M).val.testBit 5 = true) ↔ M 2 1=true
    change (wordOf M).val.testBit 5 = M 2 1 at eq
    rw [eq]
    exact ⟨fun z=>z.resolve_left (by decide),Or.inr⟩
  · exact ⟨fun _=>diag _,fun _=>Or.inl rfl⟩
end Board18963
