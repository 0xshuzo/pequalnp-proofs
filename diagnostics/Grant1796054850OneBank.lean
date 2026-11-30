import PEqualNP.Defs
namespace MarkedTwelve
abbrev V := Fin 5 × Fin 4
abbrev Xt := V → Bool
def Twin (x : Xt) (p : Fin 5) (h : Fin 4) : Prop :=
  ∃ q : Fin 5, q≠p ∧ x (q,h)=true

def Absent (x : Xt) (p : Fin 5) : Prop := ∀ h : Fin 4,x (p,h) ≠ true

def Eligible (b : Bool) (v : V) (x : Xt) : Prop :=
  if b then x v=true else ∀ j,x (v.1,j)=true → j=v.2
def Marked : List (Bool × V) → Xt → Prop
  | [],x => ∃ p, Absent x p
  | (b,(p,h))::rest,x => Eligible b (p,h) x ∧
    (Absent x p ∨ (x (p,h)=true ∧ (Twin x p h ∨ Marked rest x)))


theorem four (q : Fin 4 → Prop) : (∀ h,q h) ↔ q 0 ∧ q 1 ∧ q 2 ∧ q 3 := by
  constructor
  · intro h
    exact ⟨h 0,h 1,h 2,h 3⟩
  · rintro ⟨a,b,c,d⟩ h
    fin_cases h <;> assumption
theorem five (q : Fin 5 → Prop) : (∃ i,q i) ↔ q 0 ∨ q 1 ∨ q 2 ∨ q 3 ∨ q 4 := by
  constructor
  · rintro ⟨i,hi⟩
    fin_cases i <;> tauto
  · rintro (a|b|c|d|e)
    · exact ⟨0,a⟩
    · exact ⟨1,b⟩
    · exact ⟨2,c⟩
    · exact ⟨3,d⟩
    · exact ⟨4,e⟩
def word0 : List (Bool × V) := [(false,(1,0)),(true,(3,2)),(false,(4,1)),(false,(0,3))]
def word1 : List (Bool × V) := [(true,(1,1)),(false,(0,3)),(false,(0,2)),(false,(0,0))]
def word2 : List (Bool × V) := [(false,(2,0)),(false,(3,2)),(false,(0,3)),(false,(0,1))]
def word3 : List (Bool × V) := [(true,(2,2)),(false,(0,3)),(false,(0,0)),(false,(0,1))]
def word4 : List (Bool × V) := [(false,(3,0)),(false,(0,2)),(true,(4,1)),(false,(1,3))]
def word5 : List (Bool × V) := [(true,(3,1)),(false,(2,3)),(false,(0,2)),(false,(0,0))]
def word6 : List (Bool × V) := [(true,(3,3)),(true,(2,1)),(false,(0,2)),(false,(0,0))]
def word7 : List (Bool × V) := [(true,(4,0)),(false,(3,2)),(true,(1,3)),(false,(0,1))]
def word8 : List (Bool × V) := [(true,(4,1)),(true,(2,3)),(true,(1,2)),(false,(0,0))]
def word9 : List (Bool × V) := [(false,(4,2)),(false,(1,3)),(false,(0,1)),(true,(2,0))]
def word10 : List (Bool × V) := [(true,(4,3)),(true,(2,1)),(true,(3,2)),(false,(0,0))]
def word11 : List (Bool × V) := [(true,(2,0)),(false,(1,2)),(false,(0,1)),(false,(0,3))]
theorem physicalChartCover (x : Xt) :
  Marked word0 x ∨
  Marked word1 x ∨
  (x (2,2)=false ∧ Marked word2 x) ∨
  (x (2,2)=true ∧ Marked word3 x) ∨
  Marked word4 x ∨
  Marked word5 x ∨
  Marked word6 x ∨
  Marked word7 x ∨
  Marked word8 x ∨
  Marked word9 x ∨
  Marked word10 x ∨
  Marked word11 x := by
  simp [word0,word1,word2,word3,word4,word5,word6,word7,word8,word9,word10,word11,Marked,Eligible,Absent,Twin,four,five] <;> bv_decide
end MarkedTwelve
