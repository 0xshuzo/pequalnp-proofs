import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_133_aux.LocalPrice
-- State 0 is free. States 1-6 expose the three possible affine tests with a sign.
-- States 7-14 encode a fixed word, with two raw coordinates exposed at odd tags
-- and only one exposed at even tags.
def ins (t : Nat) : List Nat → List Nat
  | [] => [t]
  | h :: z => if t ≤ h then t :: h :: z else h :: ins t z

def canon : List Nat → List Nat
  | [] => []
  | t :: ts => ins t (canon ts)

def options : Nat → List (Nat × Nat)
  | 0 => [(1, 2), (3, 4), (5, 6)]
  | 1 => [(7, 11), (8, 12)]
  | 2 => [(9, 13), (14, 10)]
  | 3 => [(7, 9), (8, 10)]
  | 4 => [(11, 13), (14, 12)]
  | 5 => [(8, 14), (8, 14)]
  | 6 => [(12, 10), (10, 12)]
  | _ => []
def saturated (t : Nat) : Nat := if t ≥ 8 && t % 2 == 0 then t-1 else t

def terminal : List Nat → Bool
  | [] => false
  | t :: ts => (t ≥ 7 && t % 2 == 1 && ts.contains t) || terminal ts

def moves : List Nat → List (List Nat × List Nat)
  | [] => []
  | t :: ts =>
    (options t).map (fun ab => (ab.1 :: ts, ab.2 :: ts)) ++
    (moves ts).map (fun ab => (t :: ab.1, t :: ab.2))

def Valid (s : List Nat) : Prop := ∃ a b c d e : Nat,
  a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ d ≤ e ∧ e < 15 ∧ s = [a,b,c,d,e]

inductive Tree : List Nat → Nat → Prop where
  | leaf {s} (v : Valid s) (h : terminal s = true) : Tree s 0
  | close {s n} (v : Valid s) (h : s.map saturated ≠ s)
      (child : Tree (canon (s.map saturated)) n) : Tree s (1+n)
  | split {s l r x y} (v : Valid s) (mv : (l,r) ∈ moves s)
      (lc : Tree (canon l) x) (rc : Tree (canon r) y) : Tree s (1+x+y)

theorem w0 : Tree [0,0,1,7,7] 0 := by
  exact .leaf ⟨0,0,1,7,7,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w1 : Tree [0,0,7,7,11] 0 := by
  exact .leaf ⟨0,0,7,7,11,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w2 : Tree [0,0,7,11,11] 0 := by
  exact .leaf ⟨0,0,7,11,11,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w3 : Tree [0,0,1,7,11] 1 := by
  exact Tree.split (l := [0,0,7,7,11]) (r := [0,0,11,7,11]) ⟨0,0,1,7,11,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w1 w2

theorem w4 : Tree [0,0,1,1,7] 2 := by
  exact Tree.split (l := [0,0,7,1,7]) (r := [0,0,11,1,7]) ⟨0,0,1,1,7,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w0 w3

theorem w5 : Tree [0,0,1,11,11] 0 := by
  exact .leaf ⟨0,0,1,11,11,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w6 : Tree [0,0,1,1,11] 2 := by
  exact Tree.split (l := [0,0,7,1,11]) (r := [0,0,11,1,11]) ⟨0,0,1,1,11,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w3 w5

theorem w7 : Tree [0,0,1,1,1] 5 := by
  exact Tree.split (l := [0,0,7,1,1]) (r := [0,0,11,1,1]) ⟨0,0,1,1,1,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w4 w6

theorem w8 : Tree [0,1,2,7,7] 0 := by
  exact .leaf ⟨0,1,2,7,7,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w9 : Tree [0,2,7,7,11] 0 := by
  exact .leaf ⟨0,2,7,7,11,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w10 : Tree [0,2,7,11,11] 0 := by
  exact .leaf ⟨0,2,7,11,11,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w11 : Tree [0,1,2,7,11] 1 := by
  exact Tree.split (l := [0,7,2,7,11]) (r := [0,11,2,7,11]) ⟨0,1,2,7,11,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w9 w10

theorem w12 : Tree [0,1,1,2,7] 2 := by
  exact Tree.split (l := [0,7,1,2,7]) (r := [0,11,1,2,7]) ⟨0,1,1,2,7,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w8 w11

theorem w13 : Tree [0,1,2,11,11] 0 := by
  exact .leaf ⟨0,1,2,11,11,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w14 : Tree [0,1,1,2,11] 2 := by
  exact Tree.split (l := [0,7,1,2,11]) (r := [0,11,1,2,11]) ⟨0,1,1,2,11,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w11 w13

theorem w15 : Tree [0,1,1,1,2] 5 := by
  exact Tree.split (l := [0,7,1,1,2]) (r := [0,11,1,1,2]) ⟨0,1,1,1,2,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w12 w14

theorem w16 : Tree [1,2,2,7,7] 0 := by
  exact .leaf ⟨1,2,2,7,7,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w17 : Tree [2,2,7,7,11] 0 := by
  exact .leaf ⟨2,2,7,7,11,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w18 : Tree [2,2,7,11,11] 0 := by
  exact .leaf ⟨2,2,7,11,11,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w19 : Tree [1,2,2,7,11] 1 := by
  exact Tree.split (l := [7,2,2,7,11]) (r := [11,2,2,7,11]) ⟨1,2,2,7,11,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w17 w18

theorem w20 : Tree [1,1,2,2,7] 2 := by
  exact Tree.split (l := [7,1,2,2,7]) (r := [11,1,2,2,7]) ⟨1,1,2,2,7,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w16 w19

theorem w21 : Tree [1,2,2,11,11] 0 := by
  exact .leaf ⟨1,2,2,11,11,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w22 : Tree [1,1,2,2,11] 2 := by
  exact Tree.split (l := [7,1,2,2,11]) (r := [11,1,2,2,11]) ⟨1,1,2,2,11,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w19 w21

theorem w23 : Tree [1,1,1,2,2] 5 := by
  exact Tree.split (l := [7,1,1,2,2]) (r := [11,1,1,2,2]) ⟨1,1,1,2,2,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w20 w22

theorem w24 : Tree [1,1,2,9,9] 0 := by
  exact .leaf ⟨1,1,2,9,9,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w25 : Tree [1,1,9,9,13] 0 := by
  exact .leaf ⟨1,1,9,9,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w26 : Tree [1,1,9,13,13] 0 := by
  exact .leaf ⟨1,1,9,13,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w27 : Tree [1,1,2,9,13] 1 := by
  exact Tree.split (l := [1,1,9,9,13]) (r := [1,1,13,9,13]) ⟨1,1,2,9,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w25 w26

theorem w28 : Tree [1,1,2,2,9] 2 := by
  exact Tree.split (l := [1,1,9,2,9]) (r := [1,1,13,2,9]) ⟨1,1,2,2,9,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w24 w27

theorem w29 : Tree [1,1,2,13,13] 0 := by
  exact .leaf ⟨1,1,2,13,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w30 : Tree [1,1,2,2,13] 2 := by
  exact Tree.split (l := [1,1,9,2,13]) (r := [1,1,13,2,13]) ⟨1,1,2,2,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w27 w29

theorem w31 : Tree [1,1,2,2,2] 5 := by
  exact Tree.split (l := [1,1,9,2,2]) (r := [1,1,13,2,2]) ⟨1,1,2,2,2,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w28 w30

theorem w32 : Tree [0,1,1,2,2] 11 := by
  exact Tree.split (l := [1,1,1,2,2]) (r := [2,1,1,2,2]) ⟨0,1,1,2,2,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w23 w31

theorem w33 : Tree [0,0,1,1,2] 17 := by
  exact Tree.split (l := [1,0,1,1,2]) (r := [2,0,1,1,2]) ⟨0,0,1,1,2,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w15 w32

theorem w34 : Tree [0,0,0,1,1] 23 := by
  exact Tree.split (l := [1,0,0,1,1]) (r := [2,0,0,1,1]) ⟨0,0,0,1,1,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w7 w33

theorem w35 : Tree [0,1,2,9,9] 0 := by
  exact .leaf ⟨0,1,2,9,9,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w36 : Tree [0,1,9,9,13] 0 := by
  exact .leaf ⟨0,1,9,9,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w37 : Tree [0,1,9,13,13] 0 := by
  exact .leaf ⟨0,1,9,13,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w38 : Tree [0,1,2,9,13] 1 := by
  exact Tree.split (l := [0,1,9,9,13]) (r := [0,1,13,9,13]) ⟨0,1,2,9,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w36 w37

theorem w39 : Tree [0,1,2,2,9] 2 := by
  exact Tree.split (l := [0,1,9,2,9]) (r := [0,1,13,2,9]) ⟨0,1,2,2,9,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w35 w38

theorem w40 : Tree [0,1,2,13,13] 0 := by
  exact .leaf ⟨0,1,2,13,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w41 : Tree [0,1,2,2,13] 2 := by
  exact Tree.split (l := [0,1,9,2,13]) (r := [0,1,13,2,13]) ⟨0,1,2,2,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w38 w40

theorem w42 : Tree [0,1,2,2,2] 5 := by
  exact Tree.split (l := [0,1,9,2,2]) (r := [0,1,13,2,2]) ⟨0,1,2,2,2,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w39 w41

theorem w43 : Tree [0,0,1,2,2] 17 := by
  exact Tree.split (l := [1,0,1,2,2]) (r := [2,0,1,2,2]) ⟨0,0,1,2,2,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w32 w42

theorem w44 : Tree [0,0,0,1,2] 35 := by
  exact Tree.split (l := [1,0,0,1,2]) (r := [2,0,0,1,2]) ⟨0,0,0,1,2,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w33 w43

theorem w45 : Tree [0,0,0,0,1] 59 := by
  exact Tree.split (l := [1,0,0,0,1]) (r := [2,0,0,0,1]) ⟨0,0,0,0,1,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w34 w44

theorem w46 : Tree [0,0,2,9,9] 0 := by
  exact .leaf ⟨0,0,2,9,9,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w47 : Tree [0,0,9,9,13] 0 := by
  exact .leaf ⟨0,0,9,9,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w48 : Tree [0,0,9,13,13] 0 := by
  exact .leaf ⟨0,0,9,13,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w49 : Tree [0,0,2,9,13] 1 := by
  exact Tree.split (l := [0,0,9,9,13]) (r := [0,0,13,9,13]) ⟨0,0,2,9,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w47 w48

theorem w50 : Tree [0,0,2,2,9] 2 := by
  exact Tree.split (l := [0,0,9,2,9]) (r := [0,0,13,2,9]) ⟨0,0,2,2,9,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w46 w49

theorem w51 : Tree [0,0,2,13,13] 0 := by
  exact .leaf ⟨0,0,2,13,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w52 : Tree [0,0,2,2,13] 2 := by
  exact Tree.split (l := [0,0,9,2,13]) (r := [0,0,13,2,13]) ⟨0,0,2,2,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w49 w51

theorem w53 : Tree [0,0,2,2,2] 5 := by
  exact Tree.split (l := [0,0,9,2,2]) (r := [0,0,13,2,2]) ⟨0,0,2,2,2,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w50 w52

theorem w54 : Tree [0,0,0,2,2] 23 := by
  exact Tree.split (l := [1,0,0,2,2]) (r := [2,0,0,2,2]) ⟨0,0,0,2,2,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w43 w53

theorem w55 : Tree [0,0,0,0,2] 59 := by
  exact Tree.split (l := [1,0,0,0,2]) (r := [2,0,0,0,2]) ⟨0,0,0,0,2,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w44 w54

theorem w56 : Tree [0,0,0,7,7] 0 := by
  exact .leaf ⟨0,0,0,7,7,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w57 : Tree [2,7,9,9,11] 0 := by
  exact .leaf ⟨2,7,9,9,11,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w58 : Tree [7,9,9,11,13] 0 := by
  exact .leaf ⟨7,9,9,11,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w59 : Tree [7,9,11,13,13] 0 := by
  exact .leaf ⟨7,9,11,13,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w60 : Tree [2,7,9,11,13] 1 := by
  exact Tree.split (l := [9,7,9,11,13]) (r := [13,7,9,11,13]) ⟨2,7,9,11,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w58 w59

theorem w61 : Tree [2,2,7,9,11] 2 := by
  exact Tree.split (l := [9,2,7,9,11]) (r := [13,2,7,9,11]) ⟨2,2,7,9,11,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w57 w60

theorem w62 : Tree [2,7,11,13,13] 0 := by
  exact .leaf ⟨2,7,11,13,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w63 : Tree [2,2,7,11,13] 2 := by
  exact Tree.split (l := [9,2,7,11,13]) (r := [13,2,7,11,13]) ⟨2,2,7,11,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w60 w62

theorem w64 : Tree [2,2,2,7,11] 5 := by
  exact Tree.split (l := [9,2,2,7,11]) (r := [13,2,2,7,11]) ⟨2,2,2,7,11,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w61 w63

theorem w65 : Tree [0,2,2,7,11] 7 := by
  exact Tree.split (l := [1,2,2,7,11]) (r := [2,2,2,7,11]) ⟨0,2,2,7,11,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w19 w64

theorem w66 : Tree [0,0,2,7,11] 9 := by
  exact Tree.split (l := [1,0,2,7,11]) (r := [2,0,2,7,11]) ⟨0,0,2,7,11,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w11 w65

theorem w67 : Tree [0,0,0,7,11] 11 := by
  exact Tree.split (l := [1,0,0,7,11]) (r := [2,0,0,7,11]) ⟨0,0,0,7,11,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w3 w66

theorem w68 : Tree [0,0,0,1,7] 12 := by
  exact Tree.split (l := [0,0,0,7,7]) (r := [0,0,0,11,7]) ⟨0,0,0,1,7,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w56 w67

theorem w69 : Tree [0,0,2,7,7] 0 := by
  exact .leaf ⟨0,0,2,7,7,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w70 : Tree [0,0,1,2,7] 10 := by
  exact Tree.split (l := [0,0,7,2,7]) (r := [0,0,11,2,7]) ⟨0,0,1,2,7,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w69 w66

theorem w71 : Tree [1,2,7,9,9] 0 := by
  exact .leaf ⟨1,2,7,9,9,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w72 : Tree [1,7,9,9,13] 0 := by
  exact .leaf ⟨1,7,9,9,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w73 : Tree [1,7,9,13,13] 0 := by
  exact .leaf ⟨1,7,9,13,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w74 : Tree [1,2,7,9,13] 1 := by
  exact Tree.split (l := [1,9,7,9,13]) (r := [1,13,7,9,13]) ⟨1,2,7,9,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w72 w73

theorem w75 : Tree [1,2,2,7,9] 2 := by
  exact Tree.split (l := [1,9,2,7,9]) (r := [1,13,2,7,9]) ⟨1,2,2,7,9,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w71 w74

theorem w76 : Tree [1,2,7,13,13] 0 := by
  exact .leaf ⟨1,2,7,13,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w77 : Tree [1,2,2,7,13] 2 := by
  exact Tree.split (l := [1,9,2,7,13]) (r := [1,13,2,7,13]) ⟨1,2,2,7,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w74 w76

theorem w78 : Tree [1,2,2,2,7] 5 := by
  exact Tree.split (l := [1,9,2,2,7]) (r := [1,13,2,2,7]) ⟨1,2,2,2,7,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w75 w77

theorem w79 : Tree [0,1,2,2,7] 8 := by
  exact Tree.split (l := [1,1,2,2,7]) (r := [2,1,2,2,7]) ⟨0,1,2,2,7,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w20 w78

theorem w80 : Tree [0,2,7,9,9] 0 := by
  exact .leaf ⟨0,2,7,9,9,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w81 : Tree [0,7,9,9,13] 0 := by
  exact .leaf ⟨0,7,9,9,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w82 : Tree [0,7,9,13,13] 0 := by
  exact .leaf ⟨0,7,9,13,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w83 : Tree [0,2,7,9,13] 1 := by
  exact Tree.split (l := [0,9,7,9,13]) (r := [0,13,7,9,13]) ⟨0,2,7,9,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w81 w82

theorem w84 : Tree [0,2,2,7,9] 2 := by
  exact Tree.split (l := [0,9,2,7,9]) (r := [0,13,2,7,9]) ⟨0,2,2,7,9,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w80 w83

theorem w85 : Tree [0,2,7,13,13] 0 := by
  exact .leaf ⟨0,2,7,13,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w86 : Tree [0,2,2,7,13] 2 := by
  exact Tree.split (l := [0,9,2,7,13]) (r := [0,13,2,7,13]) ⟨0,2,2,7,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w83 w85

theorem w87 : Tree [0,2,2,2,7] 5 := by
  exact Tree.split (l := [0,9,2,2,7]) (r := [0,13,2,2,7]) ⟨0,2,2,2,7,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w84 w86

theorem w88 : Tree [0,0,2,2,7] 14 := by
  exact Tree.split (l := [1,0,2,2,7]) (r := [2,0,2,2,7]) ⟨0,0,2,2,7,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w79 w87

theorem w89 : Tree [0,0,0,2,7] 25 := by
  exact Tree.split (l := [1,0,0,2,7]) (r := [2,0,0,2,7]) ⟨0,0,0,2,7,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w70 w88

theorem w90 : Tree [0,0,0,0,7] 38 := by
  exact Tree.split (l := [1,0,0,0,7]) (r := [2,0,0,0,7]) ⟨0,0,0,0,7,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w68 w89

theorem w91 : Tree [0,0,0,0,8] 39 := by
  exact .close ⟨0,0,0,0,8,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w90

theorem w92 : Tree [0,1,7,7,13] 0 := by
  exact .leaf ⟨0,1,7,7,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w93 : Tree [0,7,7,11,13] 0 := by
  exact .leaf ⟨0,7,7,11,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w94 : Tree [0,7,11,11,13] 0 := by
  exact .leaf ⟨0,7,11,11,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w95 : Tree [0,1,7,11,13] 1 := by
  exact Tree.split (l := [0,7,7,11,13]) (r := [0,11,7,11,13]) ⟨0,1,7,11,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w93 w94

theorem w96 : Tree [0,1,1,7,13] 2 := by
  exact Tree.split (l := [0,7,1,7,13]) (r := [0,11,1,7,13]) ⟨0,1,1,7,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w92 w95

theorem w97 : Tree [0,1,11,11,13] 0 := by
  exact .leaf ⟨0,1,11,11,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w98 : Tree [0,1,1,11,13] 2 := by
  exact Tree.split (l := [0,7,1,11,13]) (r := [0,11,1,11,13]) ⟨0,1,1,11,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w95 w97

theorem w99 : Tree [0,1,1,1,13] 5 := by
  exact Tree.split (l := [0,7,1,1,13]) (r := [0,11,1,1,13]) ⟨0,1,1,1,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w96 w98

theorem w100 : Tree [1,2,7,7,13] 0 := by
  exact .leaf ⟨1,2,7,7,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w101 : Tree [2,7,7,11,13] 0 := by
  exact .leaf ⟨2,7,7,11,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w102 : Tree [2,7,11,11,13] 0 := by
  exact .leaf ⟨2,7,11,11,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w103 : Tree [1,2,7,11,13] 1 := by
  exact Tree.split (l := [7,2,7,11,13]) (r := [11,2,7,11,13]) ⟨1,2,7,11,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w101 w102

theorem w104 : Tree [1,1,2,7,13] 2 := by
  exact Tree.split (l := [7,1,2,7,13]) (r := [11,1,2,7,13]) ⟨1,1,2,7,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w100 w103

theorem w105 : Tree [1,2,11,11,13] 0 := by
  exact .leaf ⟨1,2,11,11,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w106 : Tree [1,1,2,11,13] 2 := by
  exact Tree.split (l := [7,1,2,11,13]) (r := [11,1,2,11,13]) ⟨1,1,2,11,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w103 w105

theorem w107 : Tree [1,1,1,2,13] 5 := by
  exact Tree.split (l := [7,1,1,2,13]) (r := [11,1,1,2,13]) ⟨1,1,1,2,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w104 w106

theorem w108 : Tree [0,1,1,2,13] 8 := by
  exact Tree.split (l := [1,1,1,2,13]) (r := [2,1,1,2,13]) ⟨0,1,1,2,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w107 w30

theorem w109 : Tree [0,0,1,1,13] 14 := by
  exact Tree.split (l := [1,0,1,1,13]) (r := [2,0,1,1,13]) ⟨0,0,1,1,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w99 w108

theorem w110 : Tree [1,7,7,9,13] 0 := by
  exact .leaf ⟨1,7,7,9,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w111 : Tree [7,7,9,11,13] 0 := by
  exact .leaf ⟨7,7,9,11,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w112 : Tree [7,9,11,11,13] 0 := by
  exact .leaf ⟨7,9,11,11,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w113 : Tree [1,7,9,11,13] 1 := by
  exact Tree.split (l := [7,7,9,11,13]) (r := [11,7,9,11,13]) ⟨1,7,9,11,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w111 w112

theorem w114 : Tree [1,1,7,9,13] 2 := by
  exact Tree.split (l := [7,1,7,9,13]) (r := [11,1,7,9,13]) ⟨1,1,7,9,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w110 w113

theorem w115 : Tree [1,9,11,11,13] 0 := by
  exact .leaf ⟨1,9,11,11,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w116 : Tree [1,1,9,11,13] 2 := by
  exact Tree.split (l := [7,1,9,11,13]) (r := [11,1,9,11,13]) ⟨1,1,9,11,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w113 w115

theorem w117 : Tree [1,1,1,9,13] 5 := by
  exact Tree.split (l := [7,1,1,9,13]) (r := [11,1,1,9,13]) ⟨1,1,1,9,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w114 w116

theorem w118 : Tree [0,1,1,9,13] 7 := by
  exact Tree.split (l := [1,1,1,9,13]) (r := [2,1,1,9,13]) ⟨0,1,1,9,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w117 w27

theorem w119 : Tree [0,0,1,9,13] 9 := by
  exact Tree.split (l := [1,0,1,9,13]) (r := [2,0,1,9,13]) ⟨0,0,1,9,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w118 w38

theorem w120 : Tree [0,0,1,13,13] 0 := by
  exact .leaf ⟨0,0,1,13,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w121 : Tree [0,0,1,2,13] 10 := by
  exact Tree.split (l := [0,0,1,9,13]) (r := [0,0,1,13,13]) ⟨0,0,1,2,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w119 w120

theorem w122 : Tree [0,0,0,1,13] 25 := by
  exact Tree.split (l := [1,0,0,1,13]) (r := [2,0,0,1,13]) ⟨0,0,0,1,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w109 w121

theorem w123 : Tree [0,0,0,9,13] 11 := by
  exact Tree.split (l := [1,0,0,9,13]) (r := [2,0,0,9,13]) ⟨0,0,0,9,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w119 w49

theorem w124 : Tree [0,0,0,13,13] 0 := by
  exact .leaf ⟨0,0,0,13,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w125 : Tree [0,0,0,2,13] 12 := by
  exact Tree.split (l := [0,0,0,9,13]) (r := [0,0,0,13,13]) ⟨0,0,0,2,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w123 w124

theorem w126 : Tree [0,0,0,0,13] 38 := by
  exact Tree.split (l := [1,0,0,0,13]) (r := [2,0,0,0,13]) ⟨0,0,0,0,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w122 w125

theorem w127 : Tree [0,0,0,0,14] 39 := by
  exact .close ⟨0,0,0,0,14,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w126

theorem w128 : Tree [0,0,0,0,5] 79 := by
  exact Tree.split (l := [0,0,0,0,8]) (r := [0,0,0,0,14]) ⟨0,0,0,0,5,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w91 w127

theorem w129 : Tree [0,0,0,11,11] 0 := by
  exact .leaf ⟨0,0,0,11,11,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w130 : Tree [0,0,0,1,11] 12 := by
  exact Tree.split (l := [0,0,0,7,11]) (r := [0,0,0,11,11]) ⟨0,0,0,1,11,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w67 w129

theorem w131 : Tree [0,0,2,11,11] 0 := by
  exact .leaf ⟨0,0,2,11,11,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w132 : Tree [0,0,1,2,11] 10 := by
  exact Tree.split (l := [0,0,7,2,11]) (r := [0,0,11,2,11]) ⟨0,0,1,2,11,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w66 w131

theorem w133 : Tree [1,2,9,9,11] 0 := by
  exact .leaf ⟨1,2,9,9,11,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w134 : Tree [1,9,9,11,13] 0 := by
  exact .leaf ⟨1,9,9,11,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w135 : Tree [1,9,11,13,13] 0 := by
  exact .leaf ⟨1,9,11,13,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w136 : Tree [1,2,9,11,13] 1 := by
  exact Tree.split (l := [1,9,9,11,13]) (r := [1,13,9,11,13]) ⟨1,2,9,11,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w134 w135

theorem w137 : Tree [1,2,2,9,11] 2 := by
  exact Tree.split (l := [1,9,2,9,11]) (r := [1,13,2,9,11]) ⟨1,2,2,9,11,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w133 w136

theorem w138 : Tree [1,2,11,13,13] 0 := by
  exact .leaf ⟨1,2,11,13,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w139 : Tree [1,2,2,11,13] 2 := by
  exact Tree.split (l := [1,9,2,11,13]) (r := [1,13,2,11,13]) ⟨1,2,2,11,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w136 w138

theorem w140 : Tree [1,2,2,2,11] 5 := by
  exact Tree.split (l := [1,9,2,2,11]) (r := [1,13,2,2,11]) ⟨1,2,2,2,11,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w137 w139

theorem w141 : Tree [0,1,2,2,11] 8 := by
  exact Tree.split (l := [1,1,2,2,11]) (r := [2,1,2,2,11]) ⟨0,1,2,2,11,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w22 w140

theorem w142 : Tree [0,2,9,9,11] 0 := by
  exact .leaf ⟨0,2,9,9,11,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w143 : Tree [0,9,9,11,13] 0 := by
  exact .leaf ⟨0,9,9,11,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w144 : Tree [0,9,11,13,13] 0 := by
  exact .leaf ⟨0,9,11,13,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w145 : Tree [0,2,9,11,13] 1 := by
  exact Tree.split (l := [0,9,9,11,13]) (r := [0,13,9,11,13]) ⟨0,2,9,11,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w143 w144

theorem w146 : Tree [0,2,2,9,11] 2 := by
  exact Tree.split (l := [0,9,2,9,11]) (r := [0,13,2,9,11]) ⟨0,2,2,9,11,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w142 w145

theorem w147 : Tree [0,2,11,13,13] 0 := by
  exact .leaf ⟨0,2,11,13,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w148 : Tree [0,2,2,11,13] 2 := by
  exact Tree.split (l := [0,9,2,11,13]) (r := [0,13,2,11,13]) ⟨0,2,2,11,13,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w145 w147

theorem w149 : Tree [0,2,2,2,11] 5 := by
  exact Tree.split (l := [0,9,2,2,11]) (r := [0,13,2,2,11]) ⟨0,2,2,2,11,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w146 w148

theorem w150 : Tree [0,0,2,2,11] 14 := by
  exact Tree.split (l := [1,0,2,2,11]) (r := [2,0,2,2,11]) ⟨0,0,2,2,11,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w141 w149

theorem w151 : Tree [0,0,0,2,11] 25 := by
  exact Tree.split (l := [1,0,0,2,11]) (r := [2,0,0,2,11]) ⟨0,0,0,2,11,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w132 w150

theorem w152 : Tree [0,0,0,0,11] 38 := by
  exact Tree.split (l := [1,0,0,0,11]) (r := [2,0,0,0,11]) ⟨0,0,0,0,11,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w130 w151

theorem w153 : Tree [0,0,0,0,12] 39 := by
  exact .close ⟨0,0,0,0,12,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w152

theorem w154 : Tree [0,1,7,7,9] 0 := by
  exact .leaf ⟨0,1,7,7,9,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w155 : Tree [0,7,7,9,11] 0 := by
  exact .leaf ⟨0,7,7,9,11,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w156 : Tree [0,7,9,11,11] 0 := by
  exact .leaf ⟨0,7,9,11,11,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w157 : Tree [0,1,7,9,11] 1 := by
  exact Tree.split (l := [0,7,7,9,11]) (r := [0,11,7,9,11]) ⟨0,1,7,9,11,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w155 w156

theorem w158 : Tree [0,1,1,7,9] 2 := by
  exact Tree.split (l := [0,7,1,7,9]) (r := [0,11,1,7,9]) ⟨0,1,1,7,9,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w154 w157

theorem w159 : Tree [0,1,9,11,11] 0 := by
  exact .leaf ⟨0,1,9,11,11,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w160 : Tree [0,1,1,9,11] 2 := by
  exact Tree.split (l := [0,7,1,9,11]) (r := [0,11,1,9,11]) ⟨0,1,1,9,11,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w157 w159

theorem w161 : Tree [0,1,1,1,9] 5 := by
  exact Tree.split (l := [0,7,1,1,9]) (r := [0,11,1,1,9]) ⟨0,1,1,1,9,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w158 w160

theorem w162 : Tree [1,2,7,7,9] 0 := by
  exact .leaf ⟨1,2,7,7,9,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w163 : Tree [2,7,7,9,11] 0 := by
  exact .leaf ⟨2,7,7,9,11,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w164 : Tree [2,7,9,11,11] 0 := by
  exact .leaf ⟨2,7,9,11,11,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w165 : Tree [1,2,7,9,11] 1 := by
  exact Tree.split (l := [7,2,7,9,11]) (r := [11,2,7,9,11]) ⟨1,2,7,9,11,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w163 w164

theorem w166 : Tree [1,1,2,7,9] 2 := by
  exact Tree.split (l := [7,1,2,7,9]) (r := [11,1,2,7,9]) ⟨1,1,2,7,9,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w162 w165

theorem w167 : Tree [1,2,9,11,11] 0 := by
  exact .leaf ⟨1,2,9,11,11,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w168 : Tree [1,1,2,9,11] 2 := by
  exact Tree.split (l := [7,1,2,9,11]) (r := [11,1,2,9,11]) ⟨1,1,2,9,11,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w165 w167

theorem w169 : Tree [1,1,1,2,9] 5 := by
  exact Tree.split (l := [7,1,1,2,9]) (r := [11,1,1,2,9]) ⟨1,1,1,2,9,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w166 w168

theorem w170 : Tree [0,1,1,2,9] 8 := by
  exact Tree.split (l := [1,1,1,2,9]) (r := [2,1,1,2,9]) ⟨0,1,1,2,9,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w169 w28

theorem w171 : Tree [0,0,1,1,9] 14 := by
  exact Tree.split (l := [1,0,1,1,9]) (r := [2,0,1,1,9]) ⟨0,0,1,1,9,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w161 w170

theorem w172 : Tree [0,0,1,9,9] 0 := by
  exact .leaf ⟨0,0,1,9,9,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w173 : Tree [0,0,1,2,9] 10 := by
  exact Tree.split (l := [0,0,1,9,9]) (r := [0,0,1,13,9]) ⟨0,0,1,2,9,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w172 w119

theorem w174 : Tree [0,0,0,1,9] 25 := by
  exact Tree.split (l := [1,0,0,1,9]) (r := [2,0,0,1,9]) ⟨0,0,0,1,9,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w171 w173

theorem w175 : Tree [0,0,0,9,9] 0 := by
  exact .leaf ⟨0,0,0,9,9,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide)

theorem w176 : Tree [0,0,0,2,9] 12 := by
  exact Tree.split (l := [0,0,0,9,9]) (r := [0,0,0,13,9]) ⟨0,0,0,2,9,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w175 w123

theorem w177 : Tree [0,0,0,0,9] 38 := by
  exact Tree.split (l := [1,0,0,0,9]) (r := [2,0,0,0,9]) ⟨0,0,0,0,9,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w174 w176

theorem w178 : Tree [0,0,0,0,10] 39 := by
  exact .close ⟨0,0,0,0,10,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w177

theorem w179 : Tree [0,0,0,0,6] 79 := by
  exact Tree.split (l := [0,0,0,0,12]) (r := [0,0,0,0,10]) ⟨0,0,0,0,6,by decide,by decide,by decide,by decide,by decide,rfl⟩ (by decide) w153 w178

theorem attainXOR : Tree [0,0,0,0,5] 79 ∧ Tree [0,0,0,0,6] 79 := ⟨w128,w179⟩
end PEqualNP.Outside.L_pcx_133_aux.LocalPrice
