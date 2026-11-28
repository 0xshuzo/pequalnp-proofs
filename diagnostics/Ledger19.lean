import PEqualNP.Outside.L_meta_9752
namespace Moves9815
open PEqualNP.Outside.L_meta_9752.Engine
abbrev V := Fin 14
abbrev X := V → Bool
def raw (i : V) : Wire X := fun x => x i
def ports := List.ofFn raw
def atBit (i : V) (b : Bool) (x : X) : X := Function.update x i b
def atom (v : Nat) : X := fun i => v.testBit i.val
def P (f : Wire X) (n : Nat) := ∀ k bank, Reach true ports k bank → Available true bank f → n ≤ k
def Origin (f : Wire X) := f (fun _ => false)=false
def flip (f : Wire X) (p : V) (z : Nat) : Bool :=
  f (atBit p false (atom z)) != f (atBit p true (atom z))
end Moves9815
namespace PEqualNP.Outside.L_meta_9815.SeedDeck
open PEqualNP.Outside.L_meta_9752.Engine
abbrev X := Fin 14 → Bool
def raw (v : Fin 14) : Wire X := fun x => x v
def roots := List.ofFn raw
def edges : List (Fin 14 × Fin 14) := [(0,8),(0,10),(1,7),(1,9),(1,13),(2,8),(2,13),(3,7),(3,11),(3,12),(4,10),(4,11),(4,13),(5,9),(5,10),(5,12),(6,8),(6,9),(6,11)]
def goal (m : Nat) (x : X) :=
  edges.any (fun e => m.testBit e.1.val && m.testBit e.2.val && x e.1 && x e.2)
def Bound (mask k : Nat) := ∀ p bank, Reach true roots p bank → Available true bank (goal mask) → k≤p

end PEqualNP.Outside.L_meta_9815.SeedDeck
namespace Init9815
open PEqualNP.Outside.L_meta_9752.Engine
open Moves9815
abbrev Goal := PEqualNP.Outside.L_meta_9815.SeedDeck.goal
def e0 (x : X) : Bool := (x 1 && x 7) || (x 1 && x 9) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 5 && x 9) || (x 5 && x 12) || (x 6 && x 9) || (x 6 && x 11) || false
def e1 (x : X) : Bool := (x 1 && x 7) || (x 1 && x 9) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 9) || (x 6 && x 11) || false
def e2 (x : X) : Bool := (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 5 && x 9) || (x 5 && x 12) || (x 6 && x 9) || (x 6 && x 11) || false
def e3 (x : X) : Bool := (x 0 && x 8) || (x 0 && x 10) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11) || false
def e4 (x : X) : Bool := (x 0 && x 8) || (x 0 && x 10) || (x 2 && x 8) || (x 2 && x 13) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11) || false
def e5 (x : X) : Bool := (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 5 && x 9) || (x 5 && x 12) || (x 6 && x 9) || (x 6 && x 11) || false
def e6 (x : X) : Bool := (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 5 && x 9) || (x 5 && x 12) || (x 6 && x 9) || (x 6 && x 11) || false
def e7 (x : X) : Bool := (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || false
def e8 (x : X) : Bool := (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 9) || (x 6 && x 11) || false
def e9 (x : X) : Bool := (x 0 && x 8) || (x 0 && x 10) || (x 2 && x 8) || (x 2 && x 13) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11) || false
def e10 (x : X) : Bool := (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 13) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11) || false
def e11 (x : X) : Bool := (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11) || false
def e12 (x : X) : Bool := (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 9) || (x 6 && x 11) || false
def e13 (x : X) : Bool := (x 0 && x 8) || (x 0 && x 10) || (x 2 && x 8) || (x 2 && x 13) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11) || false
def e14 (x : X) : Bool := (x 0 && x 8) || (x 0 && x 10) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11) || false
def e15 (x : X) : Bool := (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11) || false
def e16 (x : X) : Bool := (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 9) || (x 6 && x 11) || false
def e17 (x : X) : Bool := (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 8) || (x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11) || false
def e18 (x : X) : Bool := (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || false
def e19 (x : X) : Bool := (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || false
def e20 (x : X) : Bool := (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11) || false
def e21 (x : X) : Bool := (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11) || false
def e22 (x : X) : Bool := (x 0 && x 8) || (x 0 && x 10) || (x 2 && x 8) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11) || false
def e23 (x : X) : Bool := (x 0 && x 8) || (x 0 && x 10) || (x 2 && x 8) || (x 2 && x 13) || (x 3) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11) || false
def e24 (x : X) : Bool := (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 13) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11) || false
def e25 (x : X) : Bool := (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 13) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11) || false
def e26 (x : X) : Bool := (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11) || false
def e27 (x : X) : Bool := (x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 9) || (x 6 && x 11) || false
def e28 (x : X) : Bool := (x 8) || (x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11) || false
def e29 (x : X) : Bool := (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || false
def e30 (x : X) : Bool := (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || false
def e31 (x : X) : Bool := (x 0) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || false
structure Rules : Prop where
  one : ∀ (f : Wire X) (p : V) (b : Bool) (n z hi lo zt : Nat)
    (orig : Origin f) (hit : f (atom hi)=true) (sens : flip f p z=true)
    (off : f (atBit p b (atom lo))=false) (onv : f (atBit p b (atom zt))=true)
    (minor : P (restrictRows (atBit p b) f) n), P f (n+1)
  two : ∀ (f : Wire X) (p : V) (n z hi lo zt : Nat)
    (orig : Origin f) (hit : f (atom hi)=true) (sens : flip f p z=true)
    (off : ∀ b, f (atBit p b (atom lo))=false) (onv : ∀ b, f (atBit p b (atom zt))=true)
    (minor : ∀ b, P (restrictRows (atBit p b) f) n), P f (n+2)
  s6890 : P (Goal 6890) 12
  s7914 : P (Goal 7914) 13
  s15082 : P (Goal 15082) 13
  s8057 : P (Goal 8057) 15
  s12149 : P (Goal 12149) 15
  s16058 : P (Goal 16058) 15
  s16122 : P (Goal 16122) 17
  s12151 : P (Goal 12151) 17

private theorem p6890 (norm : Rules) : P e0 12 := by
  have e : e0 = Goal 6890 := by
    funext x
    simp [Goal,PEqualNP.Outside.L_meta_9815.SeedDeck.goal,PEqualNP.Outside.L_meta_9815.SeedDeck.edges,e0,List.any, Nat.testBit]
  rw [e]
  exact norm.s6890
private theorem p7914 (norm : Rules) : P e1 13 := by
  have e : e1 = Goal 7914 := by
    funext x
    simp [Goal,PEqualNP.Outside.L_meta_9815.SeedDeck.goal,PEqualNP.Outside.L_meta_9815.SeedDeck.edges,e1,List.any, Nat.testBit]
  rw [e]
  exact norm.s7914
private theorem p15082 (norm : Rules) : P e2 13 := by
  have e : e2 = Goal 15082 := by
    funext x
    simp [Goal,PEqualNP.Outside.L_meta_9815.SeedDeck.goal,PEqualNP.Outside.L_meta_9815.SeedDeck.edges,e2,List.any, Nat.testBit]
  rw [e]
  exact norm.s15082
private theorem p8057 (norm : Rules) : P e3 15 := by
  have e : e3 = Goal 8057 := by
    funext x
    simp [Goal,PEqualNP.Outside.L_meta_9815.SeedDeck.goal,PEqualNP.Outside.L_meta_9815.SeedDeck.edges,e3,List.any, Nat.testBit]
  rw [e]
  exact norm.s8057
private theorem p12149 (norm : Rules) : P e4 15 := by
  have e : e4 = Goal 12149 := by
    funext x
    simp [Goal,PEqualNP.Outside.L_meta_9815.SeedDeck.goal,PEqualNP.Outside.L_meta_9815.SeedDeck.edges,e4,List.any, Nat.testBit]
  rw [e]
  exact norm.s12149
private theorem b0 (norm : Rules) : P e6 13 := by
  apply norm.one e6 13 false 12 0 130 0 130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e : restrictRows (atBit 13 false) e6 = e0 := (by funext x; simp [restrictRows,atBit,e6,e0,Function.update] <;> ac_rfl)
  rw [e]
  exact p6890 norm
private theorem p15086 (norm : Rules) : P e5 15 := by
  apply norm.two e5 2 13 8192 130 0 130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by intro b; cases b <;> decide +kernel) (by intro b; cases b <;> decide +kernel)
  intro b
  cases b
  · have e : restrictRows (atBit 2 false) e5 = e2 := (by funext x; simp [restrictRows,atBit,e5,e2,Function.update] <;> ac_rfl)
    rw [e]
    exact p15082 norm
  · have e : restrictRows (atBit 2 true) e5 = e6 := (by funext x; simp [restrictRows,atBit,e5,e6,Function.update] <;> ac_rfl)
    rw [e]
    exact b0 norm
private theorem p16058 (norm : Rules) : P e7 15 := by
  have e : e7 = Goal 16058 := by
    funext x
    simp [Goal,PEqualNP.Outside.L_meta_9815.SeedDeck.goal,PEqualNP.Outside.L_meta_9815.SeedDeck.edges,e7,List.any, Nat.testBit]
  rw [e]
  exact norm.s16058
private theorem p16122 (norm : Rules) : P e8 17 := by
  have e : e8 = Goal 16122 := by
    funext x
    simp [Goal,PEqualNP.Outside.L_meta_9815.SeedDeck.goal,PEqualNP.Outside.L_meta_9815.SeedDeck.edges,e8,List.any, Nat.testBit]
  rw [e]
  exact norm.s16122
private theorem b1 (norm : Rules) : P e9 16 := by
  apply norm.one e9 12 false 15 32 257 0 257 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e : restrictRows (atBit 12 false) e9 = e4 := (by funext x; simp [restrictRows,atBit,e9,e4,Function.update] <;> ac_rfl)
  rw [e]
  exact p12149 norm
private theorem p16245 (norm : Rules) : P e9 16 := b1 norm
private theorem p12151 (norm : Rules) : P e10 17 := by
  have e : e10 = Goal 12151 := by
    funext x
    simp [Goal,PEqualNP.Outside.L_meta_9815.SeedDeck.goal,PEqualNP.Outside.L_meta_9815.SeedDeck.edges,e10,List.any, Nat.testBit]
  rw [e]
  exact norm.s12151
private theorem b2 (norm : Rules) : P e2 13 := by
  apply norm.one e2 13 false 12 2 130 0 130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e : restrictRows (atBit 13 false) e2 = e0 := (by funext x; simp [restrictRows,atBit,e2,e0,Function.update] <;> ac_rfl)
  rw [e]
  exact p6890 norm
private theorem b3 (norm : Rules) : P e12 14 := by
  apply norm.one e12 10 false 13 32 130 0 130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e : restrictRows (atBit 10 false) e12 = e2 := (by funext x; simp [restrictRows,atBit,e12,e2,Function.update] <;> ac_rfl)
  rw [e]
  exact b2 norm
private theorem b4 (norm : Rules) : P e11 15 := by
  apply norm.one e11 8 false 14 64 130 0 130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e : restrictRows (atBit 8 false) e11 = e12 := (by funext x; simp [restrictRows,atBit,e11,e12,Function.update] <;> ac_rfl)
  rw [e]
  exact b3 norm
private theorem p16362 (norm : Rules) : P e11 15 := b4 norm
private theorem b5 (norm : Rules) : P e14 16 := by
  apply norm.one e14 13 false 15 16 257 0 257 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e : restrictRows (atBit 13 false) e14 = e3 := (by funext x; simp [restrictRows,atBit,e14,e3,Function.update] <;> ac_rfl)
  rw [e]
  exact p8057 norm
private theorem b6 (norm : Rules) : P e13 17 := by
  apply norm.one e13 2 false 16 256 257 0 257 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e : restrictRows (atBit 2 false) e13 = e14 := (by funext x; simp [restrictRows,atBit,e13,e14,Function.update] <;> ac_rfl)
  rw [e]
  exact b5 norm
private theorem p16253 (norm : Rules) : P e13 17 := b6 norm
private theorem b7 (norm : Rules) : P e16 14 := by
  apply norm.one e16 13 false 13 0 130 0 130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e : restrictRows (atBit 13 false) e16 = e1 := (by funext x; simp [restrictRows,atBit,e16,e1,Function.update] <;> ac_rfl)
  rw [e]
  exact p7914 norm
private theorem b8 (norm : Rules) : P e17 15 := by
  apply norm.one e17 8 false 14 0 130 0 8192 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e : restrictRows (atBit 8 false) e17 = e16 := (by funext x; simp [restrictRows,atBit,e17,e16,Function.update] <;> ac_rfl)
  rw [e]
  exact b7 norm
private theorem p16366 (norm : Rules) : P e15 17 := by
  apply norm.two e15 2 15 256 130 0 130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by intro b; cases b <;> decide +kernel) (by intro b; cases b <;> decide +kernel)
  intro b
  cases b
  · have e : restrictRows (atBit 2 false) e15 = e11 := (by funext x; simp [restrictRows,atBit,e15,e11,Function.update] <;> ac_rfl)
    rw [e]
    exact p16362 norm
  · have e : restrictRows (atBit 2 true) e15 = e17 := (by funext x; simp [restrictRows,atBit,e15,e17,Function.update] <;> ac_rfl)
    rw [e]
    exact b8 norm
private theorem b9 (norm : Rules) : P e19 16 := by
  apply norm.one e19 2 false 15 8192 130 0 130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e : restrictRows (atBit 2 false) e19 = e7 := (by funext x; simp [restrictRows,atBit,e19,e7,Function.update] <;> ac_rfl)
  rw [e]
  exact p16058 norm
private theorem b10 (norm : Rules) : P e18 17 := by
  apply norm.one e18 0 false 16 1024 1025 0 130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e : restrictRows (atBit 0 false) e18 = e19 := (by funext x; simp [restrictRows,atBit,e18,e19,Function.update] <;> ac_rfl)
  rw [e]
  exact b9 norm
private theorem p16063 (norm : Rules) : P e18 17 := b10 norm
private theorem b11 (norm : Rules) : P e21 18 := by
  apply norm.one e21 8 false 17 64 130 0 130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e : restrictRows (atBit 8 false) e21 = e8 := (by funext x; simp [restrictRows,atBit,e21,e8,Function.update] <;> ac_rfl)
  rw [e]
  exact p16122 norm
private theorem b12 (norm : Rules) : P e20 19 := by
  apply norm.one e20 2 false 18 256 130 0 130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e : restrictRows (atBit 2 false) e20 = e21 := (by funext x; simp [restrictRows,atBit,e20,e21,Function.update] <;> ac_rfl)
  rw [e]
  exact b11 norm
private theorem p16382 (norm : Rules) : P e20 19 := b12 norm
private theorem b13 (norm : Rules) : P e23 17 := by
  apply norm.one e23 3 false 16 0 257 0 257 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e : restrictRows (atBit 3 false) e23 = e9 := (by funext x; simp [restrictRows,atBit,e23,e9,Function.update] <;> ac_rfl)
  rw [e]
  exact p16245 norm
private theorem p16381 (norm : Rules) : P e22 19 := by
  apply norm.two e22 7 17 8 257 0 257 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by intro b; cases b <;> decide +kernel) (by intro b; cases b <;> decide +kernel)
  intro b
  cases b
  · have e : restrictRows (atBit 7 false) e22 = e13 := (by funext x; simp [restrictRows,atBit,e22,e13,Function.update] <;> ac_rfl)
    rw [e]
    exact p16253 norm
  · have e : restrictRows (atBit 7 true) e22 = e23 := (by funext x; simp [restrictRows,atBit,e22,e23,Function.update] <;> ac_rfl)
    rw [e]
    exact b13 norm
private theorem b14 (norm : Rules) : P e25 18 := by
  apply norm.one e25 12 false 17 32 257 0 257 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e : restrictRows (atBit 12 false) e25 = e10 := (by funext x; simp [restrictRows,atBit,e25,e10,Function.update] <;> ac_rfl)
  rw [e]
  exact p12151 norm
private theorem b15 (norm : Rules) : P e24 19 := by
  apply norm.one e24 7 false 18 2 257 0 257 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e : restrictRows (atBit 7 false) e24 = e25 := (by funext x; simp [restrictRows,atBit,e24,e25,Function.update] <;> ac_rfl)
  rw [e]
  exact b14 norm
private theorem p16375 (norm : Rules) : P e24 19 := b15 norm
private theorem b16 (norm : Rules) : P e27 16 := by
  apply norm.one e27 10 false 15 0 1024 0 130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e : restrictRows (atBit 10 false) e27 = e5 := (by funext x; simp [restrictRows,atBit,e27,e5,Function.update] <;> ac_rfl)
  rw [e]
  exact p15086 norm
private theorem b17 (norm : Rules) : P e28 17 := by
  apply norm.one e28 8 false 16 0 256 0 1024 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e : restrictRows (atBit 8 false) e28 = e27 := (by funext x; simp [restrictRows,atBit,e28,e27,Function.update] <;> ac_rfl)
  rw [e]
  exact b16 norm
private theorem p16367 (norm : Rules) : P e26 19 := by
  apply norm.two e26 0 17 256 257 0 130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by intro b; cases b <;> decide +kernel) (by intro b; cases b <;> decide +kernel)
  intro b
  cases b
  · have e : restrictRows (atBit 0 false) e26 = e15 := (by funext x; simp [restrictRows,atBit,e26,e15,Function.update] <;> ac_rfl)
    rw [e]
    exact p16366 norm
  · have e : restrictRows (atBit 0 true) e26 = e28 := (by funext x; simp [restrictRows,atBit,e26,e28,Function.update] <;> ac_rfl)
    rw [e]
    exact b17 norm
private theorem b18 (norm : Rules) : P e30 16 := by
  apply norm.one e30 2 false 15 0 130 0 130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e : restrictRows (atBit 2 false) e30 = e7 := (by funext x; simp [restrictRows,atBit,e30,e7,Function.update] <;> ac_rfl)
  rw [e]
  exact p16058 norm
private theorem b19 (norm : Rules) : P e31 17 := by
  apply norm.one e31 0 false 16 0 1 0 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e : restrictRows (atBit 0 false) e31 = e30 := (by funext x; simp [restrictRows,atBit,e31,e30,Function.update] <;> ac_rfl)
  rw [e]
  exact b18 norm
private theorem p16319 (norm : Rules) : P e29 19 := by
  apply norm.two e29 8 17 1 257 0 1025 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by intro b; cases b <;> decide +kernel) (by intro b; cases b <;> decide +kernel)
  intro b
  cases b
  · have e : restrictRows (atBit 8 false) e29 = e18 := (by funext x; simp [restrictRows,atBit,e29,e18,Function.update] <;> ac_rfl)
    rw [e]
    exact p16063 norm
  · have e : restrictRows (atBit 8 true) e29 = e31 := (by funext x; simp [restrictRows,atBit,e29,e31,Function.update] <;> ac_rfl)
    rw [e]
    exact b19 norm
theorem rep0 (norm : Rules) : P e20 19 := p16382 norm
theorem rep1 (norm : Rules) : P e22 19 := p16381 norm
theorem rep3 (norm : Rules) : P e24 19 := p16375 norm
theorem rep4 (norm : Rules) : P e26 19 := p16367 norm
theorem rep6 (norm : Rules) : P e29 19 := p16319 norm
end Init9815
