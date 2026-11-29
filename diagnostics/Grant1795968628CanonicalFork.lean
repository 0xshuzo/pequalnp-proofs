import PEqualNP.Defs
namespace CanonicalFork9829
abbrev V := Fin 24
abbrev X := V → Bool
def goal (x : X) : Bool := (x 0 && x 15) || (x 0 && x 21) || (x 0 && x 23) || (x 1 && x 16) || (x 1 && x 22) || (x 2 && x 13) || (x 2 && x 17) || (x 2 && x 23) || (x 3 && x 13) || (x 3 && x 14) || (x 3 && x 18) || (x 4 && x 14) || (x 4 && x 15) || (x 4 && x 19) || (x 5 && x 13) || (x 5 && x 15) || (x 5 && x 16) || (x 5 && x 20) || (x 6 && x 14) || (x 6 && x 16) || (x 6 && x 17) || (x 6 && x 21) || (x 7 && x 15) || (x 7 && x 17) || (x 7 && x 18) || (x 7 && x 22) || (x 8 && x 16) || (x 8 && x 18) || (x 8 && x 19) || (x 8 && x 23) || (x 9 && x 17) || (x 9 && x 19) || (x 9 && x 20) || (x 10 && x 18) || (x 10 && x 20) || (x 10 && x 21) || (x 11 && x 13) || (x 11 && x 19) || (x 11 && x 21) || (x 11 && x 22) || (x 12 && x 14) || (x 12 && x 20) || (x 12 && x 22) || (x 12 && x 23)
def high (r : X) (i : V) : X := fun j => if j=i then true else r j
def misses (a : X → Bool) (i : V) : Prop := ∀ r, a (high r i) = a r

def setAt (r : X) (i : V) (b : Bool) : X := fun j => if j=i then b else r j
def plug (r : X) (x a b : Bool) : X :=
  setAt (setAt (setAt r 1 x) 16 a) 22 b
def rest (r : X) : Bool := (r 0 && r 15) || (r 0 && r 21) || (r 0 && r 23) || (r 2 && r 13) || (r 2 && r 17) || (r 2 && r 23) || (r 3 && r 13) || (r 3 && r 14) || (r 3 && r 18) || (r 4 && r 14) || (r 4 && r 15) || (r 4 && r 19) || (r 5 && r 13) || (r 5 && r 15) || (r 5 && r 20) || (r 6 && r 14) || (r 6 && r 17) || (r 6 && r 21) || (r 7 && r 15) || (r 7 && r 17) || (r 7 && r 18) || (r 8 && r 18) || (r 8 && r 19) || (r 8 && r 23) || (r 9 && r 17) || (r 9 && r 19) || (r 9 && r 20) || (r 10 && r 18) || (r 10 && r 20) || (r 10 && r 21) || (r 11 && r 13) || (r 11 && r 19) || (r 11 && r 21) || (r 12 && r 14) || (r 12 && r 20) || (r 12 && r 23)
def U (r : X) : Bool := r 5 || r 6 || r 8
def Vv (r : X) : Bool := r 7 || r 11 || r 12

theorem armA (r : X) : goal (high (high r 1) 16) = true := by simp [goal,high]
theorem armB (r : X) : goal (high (high r 1) 22) = true := by simp [goal,high]
theorem canonical {a b c : X → Bool}
    (correct : ∀ r, (a r && b r && c r) = goal r)
    (ma : misses a 1) (mb : misses b 16) (mc : misses c 22) (r : X) :
    a r = goal (high r 1) := by
  have sb := correct (high (high r 1) 16)
  rw [armA,mb] at sb
  have b1 : b (high r 1) = true := by cases hh : b (high r 1) <;> simp_all
  have sc := correct (high (high r 1) 22)
  rw [armB,mc] at sc
  have c1 : c (high r 1) = true := by cases hh : c (high r 1) <;> simp_all
  simpa only [ma r,b1,c1,Bool.and_true] using correct (high r 1)

def exterior (r : X) := (rest r, U r, Vv r)
def edge3 (h u v x a b : Bool) := h || (a && (x || u)) || (b && (x || v))
end CanonicalFork9829
