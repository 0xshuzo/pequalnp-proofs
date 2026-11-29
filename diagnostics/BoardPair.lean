import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9829.RawPair
abbrev Pin := Fin 24
abbrev State := Bool × Bool
def edges := ([(0, 15), (0, 21), (0, 23), (1, 16), (1, 22), (2, 13), (2, 17), (2, 23), (3, 13), (3, 14), (3, 18), (4, 14), (4, 15), (4, 19), (5, 13), (5, 15), (5, 16), (5, 20), (6, 14), (6, 16), (6, 17), (6, 21), (7, 15), (7, 17), (7, 18), (7, 22), (8, 16), (8, 18), (8, 19), (8, 23), (9, 17), (9, 19), (9, 20), (10, 18), (10, 20), (10, 21), (11, 13), (11, 19), (11, 21), (11, 22), (12, 14), (12, 20), (12, 22), (12, 23)] : List (Pin × Pin))
def hit (x : Pin → Bool) := edges.any fun e => x e.1 && x e.2
def patch (p q : Pin) (s : State) (x : Pin → Bool) (i : Pin) : Bool :=
  if i = p then s.1 else if i = q then s.2 else x i
def one (i j : Pin) := decide (j = i)
def roots : List (List Pin) := [[0, 15, 15, 15, 21, 21, 15, 21, 15, 15, 15, 15, 15, 15, 15, 21, 15, 15, 15, 15, 15, 15, 15, 15], [16, 0, 16, 16, 16, 22, 22, 16, 22, 16, 16, 16, 16, 16, 16, 16, 22, 16, 16, 16, 16, 16, 16, 16], [13, 13, 0, 17, 13, 17, 13, 13, 13, 13, 13, 17, 13, 17, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [13, 13, 14, 0, 13, 14, 13, 13, 13, 13, 13, 14, 13, 14, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [14, 14, 14, 15, 0, 14, 15, 14, 14, 14, 14, 14, 15, 14, 15, 14, 14, 14, 14, 14, 14, 14, 14, 14], [13, 13, 15, 15, 13, 0, 13, 13, 13, 13, 13, 15, 13, 15, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [14, 14, 14, 16, 16, 14, 0, 14, 14, 14, 14, 14, 16, 14, 16, 14, 14, 14, 14, 14, 14, 14, 14, 14], [17, 15, 15, 15, 17, 17, 15, 0, 15, 15, 15, 15, 15, 15, 15, 17, 15, 15, 15, 15, 15, 15, 15, 15], [16, 18, 16, 16, 16, 18, 18, 16, 0, 16, 16, 16, 16, 16, 16, 16, 18, 16, 16, 16, 16, 16, 16, 16], [17, 17, 19, 17, 17, 17, 19, 19, 17, 0, 17, 17, 17, 17, 17, 17, 17, 19, 17, 17, 17, 17, 17, 17], [18, 18, 18, 20, 18, 18, 18, 20, 20, 18, 0, 18, 18, 18, 18, 18, 18, 18, 20, 18, 18, 18, 18, 18], [13, 13, 19, 19, 13, 19, 13, 13, 13, 13, 13, 0, 13, 19, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [14, 14, 14, 20, 20, 14, 20, 14, 14, 14, 14, 14, 0, 14, 20, 14, 14, 14, 14, 14, 14, 14, 14, 14], [2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 3, 2, 2, 2, 2, 2, 3], [3, 3, 3, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 0, 3, 3, 3, 4, 3, 3, 3, 3, 3], [4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 4], [1, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 5, 1], [2, 2, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 6, 2, 2, 2, 0, 2, 2, 2, 2, 2, 6], [3, 3, 3, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 7, 7, 3, 3, 3, 0, 3, 3, 3, 3, 3], [4, 4, 4, 4, 8, 4, 4, 4, 4, 4, 4, 4, 4, 4, 8, 8, 4, 4, 4, 0, 4, 4, 4, 4], [5, 5, 5, 5, 5, 9, 5, 5, 5, 5, 5, 5, 5, 9, 5, 9, 9, 5, 5, 5, 0, 5, 5, 5], [6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 6], [1, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 7, 1, 1, 1, 1, 1, 0, 1], [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0]]
def probe (p q : Pin) : Pin := ((roots.getD p.val []).getD q.val 0)

set_option maxRecDepth 7000
set_option maxHeartbeats 1200000
private theorem row_0 : ∀ q : Pin, (0 : Pin) ≠ q → ∀ a b : Bool,
    hit (patch 0 q (a,b) (one (probe 0 q))) = a := by decide +kernel
private theorem row_1 : ∀ q : Pin, (1 : Pin) ≠ q → ∀ a b : Bool,
    hit (patch 1 q (a,b) (one (probe 1 q))) = a := by decide +kernel
private theorem row_2 : ∀ q : Pin, (2 : Pin) ≠ q → ∀ a b : Bool,
    hit (patch 2 q (a,b) (one (probe 2 q))) = a := by decide +kernel
private theorem row_3 : ∀ q : Pin, (3 : Pin) ≠ q → ∀ a b : Bool,
    hit (patch 3 q (a,b) (one (probe 3 q))) = a := by decide +kernel
private theorem row_4 : ∀ q : Pin, (4 : Pin) ≠ q → ∀ a b : Bool,
    hit (patch 4 q (a,b) (one (probe 4 q))) = a := by decide +kernel
private theorem row_5 : ∀ q : Pin, (5 : Pin) ≠ q → ∀ a b : Bool,
    hit (patch 5 q (a,b) (one (probe 5 q))) = a := by decide +kernel
private theorem row_6 : ∀ q : Pin, (6 : Pin) ≠ q → ∀ a b : Bool,
    hit (patch 6 q (a,b) (one (probe 6 q))) = a := by decide +kernel
private theorem row_7 : ∀ q : Pin, (7 : Pin) ≠ q → ∀ a b : Bool,
    hit (patch 7 q (a,b) (one (probe 7 q))) = a := by decide +kernel
private theorem row_8 : ∀ q : Pin, (8 : Pin) ≠ q → ∀ a b : Bool,
    hit (patch 8 q (a,b) (one (probe 8 q))) = a := by decide +kernel
private theorem row_9 : ∀ q : Pin, (9 : Pin) ≠ q → ∀ a b : Bool,
    hit (patch 9 q (a,b) (one (probe 9 q))) = a := by decide +kernel
private theorem row_10 : ∀ q : Pin, (10 : Pin) ≠ q → ∀ a b : Bool,
    hit (patch 10 q (a,b) (one (probe 10 q))) = a := by decide +kernel
private theorem row_11 : ∀ q : Pin, (11 : Pin) ≠ q → ∀ a b : Bool,
    hit (patch 11 q (a,b) (one (probe 11 q))) = a := by decide +kernel
private theorem row_12 : ∀ q : Pin, (12 : Pin) ≠ q → ∀ a b : Bool,
    hit (patch 12 q (a,b) (one (probe 12 q))) = a := by decide +kernel
private theorem row_13 : ∀ q : Pin, (13 : Pin) ≠ q → ∀ a b : Bool,
    hit (patch 13 q (a,b) (one (probe 13 q))) = a := by decide +kernel
private theorem row_14 : ∀ q : Pin, (14 : Pin) ≠ q → ∀ a b : Bool,
    hit (patch 14 q (a,b) (one (probe 14 q))) = a := by decide +kernel
private theorem row_15 : ∀ q : Pin, (15 : Pin) ≠ q → ∀ a b : Bool,
    hit (patch 15 q (a,b) (one (probe 15 q))) = a := by decide +kernel
private theorem row_16 : ∀ q : Pin, (16 : Pin) ≠ q → ∀ a b : Bool,
    hit (patch 16 q (a,b) (one (probe 16 q))) = a := by decide +kernel
private theorem row_17 : ∀ q : Pin, (17 : Pin) ≠ q → ∀ a b : Bool,
    hit (patch 17 q (a,b) (one (probe 17 q))) = a := by decide +kernel
private theorem row_18 : ∀ q : Pin, (18 : Pin) ≠ q → ∀ a b : Bool,
    hit (patch 18 q (a,b) (one (probe 18 q))) = a := by decide +kernel
private theorem row_19 : ∀ q : Pin, (19 : Pin) ≠ q → ∀ a b : Bool,
    hit (patch 19 q (a,b) (one (probe 19 q))) = a := by decide +kernel
private theorem row_20 : ∀ q : Pin, (20 : Pin) ≠ q → ∀ a b : Bool,
    hit (patch 20 q (a,b) (one (probe 20 q))) = a := by decide +kernel
private theorem row_21 : ∀ q : Pin, (21 : Pin) ≠ q → ∀ a b : Bool,
    hit (patch 21 q (a,b) (one (probe 21 q))) = a := by decide +kernel
private theorem row_22 : ∀ q : Pin, (22 : Pin) ≠ q → ∀ a b : Bool,
    hit (patch 22 q (a,b) (one (probe 22 q))) = a := by decide +kernel
private theorem row_23 : ∀ q : Pin, (23 : Pin) ≠ q → ∀ a b : Bool,
    hit (patch 23 q (a,b) (one (probe 23 q))) = a := by decide +kernel
theorem first_bit (p q : Pin) (distinct : p ≠ q) (s : State) :
    hit (patch p q s (one (probe p q))) = s.1 := by
  fin_cases p
  · exact row_0 q distinct s.1 s.2
  · exact row_1 q distinct s.1 s.2
  · exact row_2 q distinct s.1 s.2
  · exact row_3 q distinct s.1 s.2
  · exact row_4 q distinct s.1 s.2
  · exact row_5 q distinct s.1 s.2
  · exact row_6 q distinct s.1 s.2
  · exact row_7 q distinct s.1 s.2
  · exact row_8 q distinct s.1 s.2
  · exact row_9 q distinct s.1 s.2
  · exact row_10 q distinct s.1 s.2
  · exact row_11 q distinct s.1 s.2
  · exact row_12 q distinct s.1 s.2
  · exact row_13 q distinct s.1 s.2
  · exact row_14 q distinct s.1 s.2
  · exact row_15 q distinct s.1 s.2
  · exact row_16 q distinct s.1 s.2
  · exact row_17 q distinct s.1 s.2
  · exact row_18 q distinct s.1 s.2
  · exact row_19 q distinct s.1 s.2
  · exact row_20 q distinct s.1 s.2
  · exact row_21 q distinct s.1 s.2
  · exact row_22 q distinct s.1 s.2
  · exact row_23 q distinct s.1 s.2

theorem swapped (p q : Pin) (h : p ≠ q) (s : State) (x : Pin → Bool) :
    patch p q s x = patch q p (s.2,s.1) x := by
  funext i
  by_cases hi : i=p
  · subst i; simp [patch,h]
  · by_cases hj : i=q
    · subst i; simp [patch,hi]
    · simp [patch,hi,hj]

theorem recover (p q : Pin) (h : p ≠ q) (s t : State)
    (same : ∀ x : Pin → Bool, hit (patch p q s x) = hit (patch p q t x)) : s=t := by
  apply Prod.ext
  · exact (first_bit p q h s).symm.trans
      ((same _).trans (first_bit p q h t))
  · have oneRow := same (one (probe q p))
    rw [swapped p q h s,swapped p q h t] at oneRow
    exact (first_bit q p h.symm (s.2,s.1)).symm.trans
      (oneRow.trans (first_bit q p h.symm (t.2,t.1)))

end PEqualNP.Outside.L_meta_9829.RawPair
