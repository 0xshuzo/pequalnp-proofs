import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_119_aux.Partial

abbrev Row := Fin 4
abbrev Hole := Fin 3
abbrev Slot := Fin 5
abbrev Mask := Fin 16

def bit (m : Mask) (r : Row) : Bool := m.val.testBit r.val
def supplied (s : Slot) (r : Row) : Bool := decide (s.val = r.val + 1)
def fill (d : Row) (s : Slot) : Row :=
  if s.val = 0 then d else ⟨s.val-1, by omega⟩
def dot (m : Row → Bool) (x : Row → Bool) : Bool :=
  ((m 0 && x 0) ^^ (m 1 && x 1)) ^^ ((m 2 && x 2) ^^ (m 3 && x 3))
def liftColumn (m : Mask) (d : Row) (s : Slot) : Bool :=
  bit m d ^^ dot (fun r => bit m r ^^ bit m d) (supplied s)

theorem column_identity : ∀ (m : Mask) (d : Row) (s : Slot),
    liftColumn m d s = bit m (fill d s) := by decide +kernel

theorem point_preserved : ∀ (d : Row) (s : Slot) (r : Row),
    supplied s r = true → fill d s = r := by decide +kernel

def triple (a b c : Mask) : Hole → Mask := fun j =>
  if j = 0 then a else if j = 1 then b else c
def signedQuery (d : Hole → Row) (s : Hole → Slot) (m : Hole → Mask) : Bool :=
  liftColumn (m 0) (d 0) (s 0) ^^ liftColumn (m 1) (d 1) (s 1) ^^
    liftColumn (m 2) (d 2) (s 2)
def query (x : Hole → Row) (m : Hole → Mask) : Bool :=
  bit (m 0) (x 0) ^^ bit (m 1) (x 1) ^^ bit (m 2) (x 2)

theorem affinely_completed (d : Hole → Row) (s : Hole → Slot) (m : Hole → Mask) :
    signedQuery d s m = query (fun j => fill (d j) (s j)) m := by
  simp only [signedQuery, query, column_identity]

def classify (q : (Hole → Mask) → Bool) : Row :=
  if q (triple 12 12 0) then
    if q (triple 0 0 12) then
      if q (triple 2 2 0) then 0 else 1
    else
      if q (triple 8 8 0) then 2 else 3
  else
    if q (triple 12 0 0) then
      if q (triple 0 0 10) then 0 else 1
    else
      if q (triple 0 0 10) then 2 else 3

def vec (a b c : Row) : Hole → Row := fun j =>
  if j = 0 then a else if j = 1 then b else c

theorem missing_full : ∀ (a b c : Row) (j : Hole),
    classify (query (vec a b c)) ≠ vec a b c j := by decide +kernel

theorem missing_partial (d : Hole → Row) (s : Hole → Slot) (j : Hole) :
    supplied (s j) (classify (signedQuery d s)) = false := by
  let x := fun k : Hole => fill (d k) (s k)
  have he : signedQuery d s = query x := funext (affinely_completed d s)
  rw [he]
  have hx : x = vec (x 0) (x 1) (x 2) := by
    funext k
    fin_cases k <;> rfl
  cases h : supplied (s j) (classify (query x)) with
  | false => rfl
  | true =>
    have eq : x j = classify (query x) := point_preserved (d j) _ _ h
    have ne : classify (query x) ≠ x j := by
      conv_lhs => rw [hx]
      conv_rhs => rw [hx]
      exact missing_full (x 0) (x 1) (x 2) j
    exact (ne eq.symm).elim

end PEqualNP.Outside.L_pcx_119_aux.Partial
