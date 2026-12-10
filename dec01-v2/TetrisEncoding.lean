import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Relation

/-!
# Offline Tetris: board, pieces, legal drops, row clearing

* A cell is `(column, row)` in `ℕ × ℕ`; row `0` is the bottom. A board is a `Finset (ℕ × ℕ)` of
  occupied cells; the width `w` is a parameter and every placed cell has column `< w`.
* `Piece` names the 7 tetrominoes. `shape p r` lists the cells of `p` in orientation `r : Fin 4`,
  each turn a quarter turn counterclockwise of the previous, shifted so that its bounding box has
  lowest row `0` and leftmost column `0`.
* A piece in flight is an orientation and an anchor `(x, y)`: the shape shifted by `(x, y)`. It
  enters at height `h` in any orientation and column where it fits, then makes moves (left, right,
  down, or a quarter turn that keeps the anchor), each to a position where it fits, and stops in a
  resting position (on the floor, or blocked from moving down). This rotation rule is a stand-in:
  the source's rotation model can replace `Step` without touching the rest.
* After a piece locks, every full row is removed and the rows above it fall by the number of full
  rows below them.
* `Play w h B ps B'`: the piece sequence `ps`, dropped legally one by one, turns `B` into `B'`.
  `Clears w h B ps` is `Play w h B ps ∅`.
-/

namespace PEqualNP.Tetris

/-- A cell `(column, row)`; row `0` is the bottom. -/
abbrev Cell := ℕ × ℕ

/-- A board: the set of occupied cells. -/
abbrev Board := Finset Cell

/-- The seven tetrominoes. -/
inductive Piece
  | I | O | T | S | Z | J | L
  deriving DecidableEq, Repr

/-- The cells of each piece in each of its four orientations (quarter turns counterclockwise). -/
def shape : Piece → Fin 4 → Finset Cell
  | .I => ![{(0, 0), (1, 0), (2, 0), (3, 0)}, {(0, 0), (0, 1), (0, 2), (0, 3)},
            {(0, 0), (1, 0), (2, 0), (3, 0)}, {(0, 0), (0, 1), (0, 2), (0, 3)}]
  | .O => ![{(0, 0), (1, 0), (0, 1), (1, 1)}, {(0, 0), (1, 0), (0, 1), (1, 1)},
            {(0, 0), (1, 0), (0, 1), (1, 1)}, {(0, 0), (1, 0), (0, 1), (1, 1)}]
  | .T => ![{(0, 0), (1, 0), (2, 0), (1, 1)}, {(1, 0), (1, 1), (1, 2), (0, 1)},
            {(1, 0), (0, 1), (1, 1), (2, 1)}, {(0, 0), (0, 1), (0, 2), (1, 1)}]
  | .S => ![{(0, 0), (1, 0), (1, 1), (2, 1)}, {(1, 0), (1, 1), (0, 1), (0, 2)},
            {(0, 0), (1, 0), (1, 1), (2, 1)}, {(1, 0), (1, 1), (0, 1), (0, 2)}]
  | .Z => ![{(1, 0), (2, 0), (0, 1), (1, 1)}, {(0, 0), (0, 1), (1, 1), (1, 2)},
            {(1, 0), (2, 0), (0, 1), (1, 1)}, {(0, 0), (0, 1), (1, 1), (1, 2)}]
  | .J => ![{(0, 0), (1, 0), (2, 0), (0, 1)}, {(0, 0), (1, 0), (1, 1), (1, 2)},
            {(2, 0), (0, 1), (1, 1), (2, 1)}, {(0, 0), (0, 1), (0, 2), (1, 2)}]
  | .L => ![{(0, 0), (1, 0), (2, 0), (2, 1)}, {(1, 0), (1, 1), (1, 2), (0, 2)},
            {(0, 0), (0, 1), (1, 1), (2, 1)}, {(0, 0), (1, 0), (0, 1), (0, 2)}]

/-- A piece in flight: orientation and anchor (column, row). -/
structure Pos where
  r : Fin 4
  x : ℕ
  y : ℕ
  deriving DecidableEq, Repr

/-- The cells a piece covers at a position. -/
def cellsAt (p : Piece) (q : Pos) : Finset Cell :=
  (shape p q.r).image fun c => (c.1 + q.x, c.2 + q.y)

/-- The piece fits at `q`: inside the width and on free cells. -/
def Fits (w : ℕ) (B : Board) (p : Piece) (q : Pos) : Prop :=
  (∀ c ∈ cellsAt p q, c.1 < w) ∧ Disjoint (cellsAt p q) B

instance (w : ℕ) (B : Board) (p : Piece) (q : Pos) : Decidable (Fits w B p q) := by
  unfold Fits; infer_instance

/-- One move to a position where the piece fits: left, right, down, or a quarter turn in place. -/
def Step (w : ℕ) (B : Board) (p : Piece) (q q' : Pos) : Prop :=
  Fits w B p q' ∧
    ((q'.r = q.r ∧ q'.y = q.y ∧ (q'.x + 1 = q.x ∨ q'.x = q.x + 1)) ∨
      (q'.r = q.r ∧ q'.x = q.x ∧ q'.y + 1 = q.y) ∨
      (q'.r = q.r + 1 ∧ q'.x = q.x ∧ q'.y = q.y))

/-- A resting position: the piece fits and cannot move down. -/
def Rests (w : ℕ) (B : Board) (p : Piece) (q : Pos) : Prop :=
  Fits w B p q ∧ (q.y = 0 ∨ ¬ Fits w B p ⟨q.r, q.x, q.y - 1⟩)

instance (w : ℕ) (B : Board) (p : Piece) (q : Pos) : Decidable (Rests w B p q) := by
  unfold Rests; infer_instance

/-- A legal drop: enter at height `h` where the piece fits, move, and come to rest at `q`. -/
def LegalDrop (w h : ℕ) (B : Board) (p : Piece) (q : Pos) : Prop :=
  ∃ q₀ : Pos, q₀.y = h ∧ Fits w B p q₀ ∧ Relation.ReflTransGen (Step w B p) q₀ q ∧
    Rests w B p q

/-- The full rows of a board of width `w`. -/
def fullRows (w : ℕ) (B : Board) : Finset ℕ :=
  (B.image Prod.snd).filter fun y => ∀ x < w, (x, y) ∈ B

/-- Remove the full rows; each remaining cell falls by the number of full rows below it. -/
def clearRows (w : ℕ) (B : Board) : Board :=
  (B.filter fun c => c.2 ∉ fullRows w B).image
    fun c => (c.1, c.2 - ((fullRows w B).filter (· < c.2)).card)

/-- Lock the piece at `q`, then clear full rows. -/
def lock (w : ℕ) (B : Board) (p : Piece) (q : Pos) : Board :=
  clearRows w (B ∪ cellsAt p q)

/-- Dropping the pieces `ps` legally, one by one, turns `B` into `B'`. -/
inductive Play (w h : ℕ) : Board → List Piece → Board → Prop
  | nil (B : Board) : Play w h B [] B
  | cons (B : Board) (p : Piece) (ps : List Piece) (q : Pos) (B' : Board) :
      LegalDrop w h B p q → Play w h (lock w B p q) ps B' → Play w h B (p :: ps) B'

/-- Offline Tetris, clearing version: the known sequence `ps` can empty the board. -/
def Clears (w h : ℕ) (B : Board) (ps : List Piece) : Prop :=
  Play w h B ps ∅
/-- Check: on a width-4 board whose bottom row holds 3 cells, a vertical I piece in the last
column rests on the floor, and locking it clears the bottom row; its top three cells fall by one. -/
example : Rests 4 {(0, 0), (1, 0), (2, 0)} .I ⟨1, 3, 0⟩ ∧
    lock 4 {(0, 0), (1, 0), (2, 0)} .I ⟨1, 3, 0⟩ = {(3, 0), (3, 1), (3, 2)} := by
  decide

end PEqualNP.Tetris