import PEqualNP.Defs
namespace GuardedCode
open PEqualNP.CircuitLowerBounds
abbrev S := Fin 128
abbrev J := Fin 7
def gates : List Gate := [⟨.not,[0]⟩,⟨.or,[2, 1]⟩,⟨.or,[6, 3]⟩,⟨.or,[6, 2]⟩,⟨.or,[3, 2]⟩,⟨.and,[6, 11]⟩,⟨.and,[1, 11]⟩,⟨.or,[12, 13]⟩,⟨.or,[14, 5]⟩,⟨.and,[7, 10]⟩,⟨.and,[0, 15]⟩,⟨.or,[16, 17]⟩,⟨.and,[2, 6]⟩,⟨.and,[3, 6]⟩,⟨.and,[2, 9]⟩,⟨.or,[20, 21]⟩,⟨.and,[1, 22]⟩,⟨.or,[19, 23]⟩,⟨.or,[24, 5]⟩,⟨.and,[4, 15]⟩,⟨.or,[25, 26]⟩,⟨.and,[1, 9]⟩,⟨.or,[21, 28]⟩,⟨.or,[29, 4]⟩,⟨.and,[7, 27]⟩,⟨.and,[0, 30]⟩,⟨.or,[31, 32]⟩,⟨.and,[5, 29]⟩,⟨.or,[34, 4]⟩,⟨.or,[6, 4]⟩,⟨.or,[36, 1]⟩,⟨.and,[5, 37]⟩,⟨.or,[38, 3]⟩,⟨.or,[39, 2]⟩,⟨.and,[7, 35]⟩,⟨.and,[0, 40]⟩,⟨.or,[41, 42]⟩,⟨.and,[5, 10]⟩,⟨.or,[6, 44]⟩,⟨.and,[3, 45]⟩,⟨.and,[1, 10]⟩,⟨.or,[46, 47]⟩,⟨.or,[48, 0]⟩]
def taps : Array Nat := #[8, 9, 33, 18, 43, 49]
def decode : Array Nat := #[0, 69, 49, 117, 44, 109, 61, 0, 0, 98, 22, 115, 0, 110, 62, 118, 88, 93, 121, 0, 124, 125, 125, 125, 0, 122, 94, 123, 0, 126, 126, 126, 11, 79, 31, 0, 91, 95, 95, 95, 47, 103, 55, 87, 0, 111, 63, 119, 0, 107, 59, 0, 0, 123, 123, 123, 0, 111, 63, 95, 127, 127, 127, 127]
def value (v : S) (i : Fin 6) := (Circuit.mk gates taps[i.val]!).eval (List.ofFn (fun j : J => v.val.testBit j.val))
def label (v : S) : Nat := ((List.finRange 6).map (fun i => if value v i then 2^i.val else 0)).sum
abbrev I := Fin 14
def board (x : I → Bool) : Bool := (x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11)
def atRow (s : Bool) (a : Nat) (j : J) : I → Bool := fun i =>
  if i.val < 7 then if s then decide (i.val=j.val) else a.testBit i.val
  else if s then a.testBit (i.val-7) else decide (i.val-7 = j.val)
def table : Array Nat := #[0, 32, 1, 33, 9, 49, 41, 57, 2, 50, 3, 63, 11, 55, 47, 63, 16, 36, 17, 37, 25, 53, 61, 61, 18, 54, 23, 63, 27, 55, 63, 63, 4, 40, 5, 57, 13, 57, 45, 57, 6, 58, 23, 63, 63, 63, 63, 63, 20, 60, 21, 61, 29, 61, 61, 61, 22, 62, 23, 63, 63, 63, 63, 63, 10, 34, 43, 39, 15, 63, 47, 63, 42, 58, 47, 63, 47, 63, 47, 63, 26, 38, 59, 39, 31, 63, 63, 63, 62, 62, 63, 63, 63, 63, 63, 63, 14, 58, 63, 63, 31, 63, 63, 63, 46, 58, 63, 63, 63, 63, 63, 63, 30, 62, 63, 63, 31, 63, 63, 63, 62, 62, 63, 63, 63, 63, 63, 63]
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
theorem physical (v : S) : label v = table[v.val]! := by
  fin_cases v <;> decide +kernel
theorem behavior : ∀ (v : S) (l : J), decode[table[v.val]!]!.testBit l.val =
    board (atRow false v.val l) := by decide +kernel
theorem encoded (v : S) (l : J) : decode[label v]!.testBit l.val = board (atRow false v.val l) := by
  rw [physical]; exact behavior v l
theorem price : gates.length=43 ∧ gates.countP (fun g => g.op == .not)=1 := by decide +kernel
end GuardedCode
