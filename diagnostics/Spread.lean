import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9743.Spread
abbrev V := Fin 42
abbrev Block := Fin 3
abbrev Point := Fin 7
def actual : List (Nat × Nat) := [(0, 26), (0, 28), (0, 38), (0, 41), (1, 21), (1, 22), (1, 27), (1, 29), (1, 39), (2, 22), (2, 23), (2, 28), (2, 30), (2, 40), (3, 23), (3, 24), (3, 29), (3, 31), (3, 41), (4, 21), (4, 24), (4, 25), (4, 30), (4, 32), (5, 22), (5, 25), (5, 26), (5, 31), (5, 33), (6, 23), (6, 26), (6, 27), (6, 32), (6, 34), (7, 24), (7, 27), (7, 28), (7, 33), (7, 35), (8, 25), (8, 28), (8, 29), (8, 34), (8, 36), (9, 26), (9, 29), (9, 30), (9, 35), (9, 37), (10, 27), (10, 30), (10, 31), (10, 36), (10, 38), (11, 28), (11, 31), (11, 32), (11, 37), (11, 39), (12, 29), (12, 32), (12, 33), (12, 38), (12, 40), (13, 30), (13, 33), (13, 34), (13, 39), (13, 41), (14, 21), (14, 31), (14, 34), (14, 35), (14, 40), (15, 22), (15, 32), (15, 35), (15, 36), (15, 41), (16, 21), (16, 23), (16, 33), (16, 36), (16, 37), (17, 22), (17, 24), (17, 34), (17, 37), (17, 38), (18, 23), (18, 25), (18, 35), (18, 38), (18, 39), (19, 24), (19, 26), (19, 36), (19, 39), (19, 40), (20, 25), (20, 27), (20, 37), (20, 40), (20, 41)]
def points (r : Block) : List Nat := ([[9, 18, 6, 15, 3, 12, 0], [1, 10, 19, 7, 16, 4, 13], [2, 11, 20, 8, 17, 5, 14]] : List (List Nat))[r.val]!
def index (r : Block) (v : V) : Nat := (([[6, 28, 28, 4, 28, 28, 2, 28, 28, 0, 28, 28, 5, 28, 28, 3, 28, 28, 1, 28, 28, 28, 20, 8, 22, 16, 13, 18, 26, 11, 14, 23, 9, 24, 19, 7, 21, 15, 12, 17, 25, 10], [28, 0, 28, 28, 5, 28, 28, 3, 28, 28, 1, 28, 28, 6, 28, 28, 4, 28, 28, 2, 28, 11, 14, 22, 9, 24, 18, 7, 20, 15, 12, 16, 25, 10, 26, 21, 8, 23, 17, 13, 19, 27], [28, 28, 0, 28, 28, 5, 28, 28, 3, 28, 28, 1, 28, 28, 6, 28, 28, 4, 28, 28, 2, 26, 11, 14, 22, 9, 24, 18, 7, 20, 15, 12, 16, 25, 10, 27, 21, 8, 23, 17, 13, 19]] : List (List Nat))[r.val]!).getD v.val 28
def adj (r : Block) (p : Point) (v : V) : Bool :=
  decide (((points r).getD p.val 42,v.val) ∈ actual)
def localEdge (r : Block) (i j : Nat) : Bool :=
  decide (i<7 ∧ ((7≤j ∧ j<14 ∧ ((i+14-(j-7))%7=0 ∨ (i+14-(j-7))%7=1 ∨ (i+14-(j-7))%7=3)) ∨
    (14≤j ∧ j<28 ∧ (j-14)/2=i ∧ (r.val≠0 ∨ j<27))))
def costly (r : Block) (isAnd : Bool) (a b : V) : Bool :=
  let i := index r a
  let j := index r b
  decide (i<28 ∧ j<28 ∧ i≠j) &&
    (decide (a.val<21 ∨ b.val<21 ∨ (i<14 ∧ j<14)) ||
      (!isAnd && (List.finRange 7).any (fun p => adj r p a && adj r p b)))
def charge (op : Bool) (a b : V) : Nat :=
  (if costly 0 op a b then 1 else 0)+(if costly 1 op a b then 1 else 0)+(if costly 2 op a b then 1 else 0)

set_option maxRecDepth 100000
set_option maxHeartbeats 1600000
theorem cost0 : ∀ op b, charge op 0 b ≤ 1 := by decide +kernel
theorem cost1 : ∀ op b, charge op 1 b ≤ 1 := by decide +kernel
theorem cost2 : ∀ op b, charge op 2 b ≤ 1 := by decide +kernel
theorem cost3 : ∀ op b, charge op 3 b ≤ 1 := by decide +kernel
theorem cost4 : ∀ op b, charge op 4 b ≤ 1 := by decide +kernel
theorem cost5 : ∀ op b, charge op 5 b ≤ 1 := by decide +kernel
theorem cost6 : ∀ op b, charge op 6 b ≤ 1 := by decide +kernel
theorem cost7 : ∀ op b, charge op 7 b ≤ 1 := by decide +kernel
theorem cost8 : ∀ op b, charge op 8 b ≤ 1 := by decide +kernel
theorem cost9 : ∀ op b, charge op 9 b ≤ 1 := by decide +kernel
theorem cost10 : ∀ op b, charge op 10 b ≤ 1 := by decide +kernel
theorem cost11 : ∀ op b, charge op 11 b ≤ 1 := by decide +kernel
theorem cost12 : ∀ op b, charge op 12 b ≤ 1 := by decide +kernel
theorem cost13 : ∀ op b, charge op 13 b ≤ 1 := by decide +kernel
theorem cost14 : ∀ op b, charge op 14 b ≤ 1 := by decide +kernel
theorem cost15 : ∀ op b, charge op 15 b ≤ 1 := by decide +kernel
theorem cost16 : ∀ op b, charge op 16 b ≤ 1 := by decide +kernel
theorem cost17 : ∀ op b, charge op 17 b ≤ 1 := by decide +kernel
theorem cost18 : ∀ op b, charge op 18 b ≤ 1 := by decide +kernel
theorem cost19 : ∀ op b, charge op 19 b ≤ 1 := by decide +kernel
theorem cost20 : ∀ op b, charge op 20 b ≤ 1 := by decide +kernel
theorem cost21 : ∀ op b, charge op 21 b ≤ 1 := by decide +kernel
theorem cost22 : ∀ op b, charge op 22 b ≤ 1 := by decide +kernel
theorem cost23 : ∀ op b, charge op 23 b ≤ 1 := by decide +kernel
theorem cost24 : ∀ op b, charge op 24 b ≤ 1 := by decide +kernel
theorem cost25 : ∀ op b, charge op 25 b ≤ 1 := by decide +kernel
theorem cost26 : ∀ op b, charge op 26 b ≤ 1 := by decide +kernel
theorem cost27 : ∀ op b, charge op 27 b ≤ 1 := by decide +kernel
theorem cost28 : ∀ op b, charge op 28 b ≤ 1 := by decide +kernel
theorem cost29 : ∀ op b, charge op 29 b ≤ 1 := by decide +kernel
theorem cost30 : ∀ op b, charge op 30 b ≤ 1 := by decide +kernel
theorem cost31 : ∀ op b, charge op 31 b ≤ 1 := by decide +kernel
theorem cost32 : ∀ op b, charge op 32 b ≤ 1 := by decide +kernel
theorem cost33 : ∀ op b, charge op 33 b ≤ 1 := by decide +kernel
theorem cost34 : ∀ op b, charge op 34 b ≤ 1 := by decide +kernel
theorem cost35 : ∀ op b, charge op 35 b ≤ 1 := by decide +kernel
theorem cost36 : ∀ op b, charge op 36 b ≤ 1 := by decide +kernel
theorem cost37 : ∀ op b, charge op 37 b ≤ 1 := by decide +kernel
theorem cost38 : ∀ op b, charge op 38 b ≤ 1 := by decide +kernel
theorem cost39 : ∀ op b, charge op 39 b ≤ 1 := by decide +kernel
theorem cost40 : ∀ op b, charge op 40 b ≤ 1 := by decide +kernel
theorem cost41 : ∀ op b, charge op 41 b ≤ 1 := by decide +kernel
theorem atMostOne (op : Bool) (a b : V) : charge op a b ≤ 1 := by
  fin_cases a
  · exact cost0 op b
  · exact cost1 op b
  · exact cost2 op b
  · exact cost3 op b
  · exact cost4 op b
  · exact cost5 op b
  · exact cost6 op b
  · exact cost7 op b
  · exact cost8 op b
  · exact cost9 op b
  · exact cost10 op b
  · exact cost11 op b
  · exact cost12 op b
  · exact cost13 op b
  · exact cost14 op b
  · exact cost15 op b
  · exact cost16 op b
  · exact cost17 op b
  · exact cost18 op b
  · exact cost19 op b
  · exact cost20 op b
  · exact cost21 op b
  · exact cost22 op b
  · exact cost23 op b
  · exact cost24 op b
  · exact cost25 op b
  · exact cost26 op b
  · exact cost27 op b
  · exact cost28 op b
  · exact cost29 op b
  · exact cost30 op b
  · exact cost31 op b
  · exact cost32 op b
  · exact cost33 op b
  · exact cost34 op b
  · exact cost35 op b
  · exact cost36 op b
  · exact cost37 op b
  · exact cost38 op b
  · exact cost39 op b
  · exact cost40 op b
  · exact cost41 op b
theorem board0 : ∀ p : Point, ∀ v : V, adj 0 p v = localEdge 0 p.val (index 0 v) := by decide +kernel
theorem board1 : ∀ p : Point, ∀ v : V, adj 1 p v = localEdge 1 p.val (index 1 v) := by decide +kernel
theorem board2 : ∀ p : Point, ∀ v : V, adj 2 p v = localEdge 2 p.val (index 2 v) := by decide +kernel
theorem coordinates (r : Block) (p : Point) (v : V) : adj r p v = localEdge r p.val (index r v) := by
  fin_cases r
  · exact board0 p v
  · exact board1 p v
  · exact board2 p v
end PEqualNP.Outside.L_meta_9743.Spread
