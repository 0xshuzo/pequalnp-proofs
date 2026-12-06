import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fin.Basic

namespace PEqualNP.Outside.L_lib_27947

abbrev Edge := ℕ × ℕ
abbrev Square := ℕ × ℕ × ℕ × ℕ

def turn (x y : Fin 3) : ℤ :=
  if x = y then 0 else if (x.val + 1) % 3 = y.val then 1 else -1

theorem reverseTurn : ∀ x y : Fin 3, turn y x = -turn x y := by decide

theorem oddTurn : ∀ x y : Fin 3, x ≠ y → turn x y % 2 = 1 := by decide

theorem fourTurns : ∀ a b c d : Fin 3, a ≠ b → b ≠ c → c ≠ d → d ≠ a →
    turn a b + (turn b c + (turn c d + turn d a)) = 0 := by decide

def cost (col : ℕ → Fin 3) (e : Edge) : ℤ := turn (col e.1) (col e.2)

def flux (col : ℕ → Fin 3) (es : List Edge) : ℤ := (es.map (cost col)).sum

theorem fluxAppend (col : ℕ → Fin 3) (xs ys : List Edge) :
    flux col (xs ++ ys) = flux col xs + flux col ys := by simp [flux]

def forward : List Edge → List Edge
  | [] => []
  | e :: es => if e.1 < e.2 then e :: forward es else forward es

def backward : List Edge → List Edge
  | [] => []
  | e :: es => if e.1 < e.2 then backward es else e.swap :: backward es

theorem splitFlux (col : ℕ → Fin 3) (es : List Edge) :
    flux col es = flux col (forward es) - flux col (backward es) := by
  induction es with
  | nil => simp [flux, forward, backward]
  | cons e es ih =>
    have flip : cost col e.swap = -cost col e := reverseTurn _ _
    have cons (u : Edge) (us : List Edge) : flux col (u :: us) = cost col u + flux col us := rfl
    by_cases h : e.1 < e.2
    · simp only [forward, backward, ite_eq_left h, cons]
      omega
    · simp only [forward, backward, ite_eq_right h, cons, flip]
      omega

theorem sameFlux (col : ℕ → Fin 3) (xs ys : List Edge)
    (h : (forward xs ++ backward ys).Perm (backward xs ++ forward ys)) :
    flux col xs = flux col ys := by
  have eqSums := (h.map (cost col)).sum_eq
  change flux col (forward xs ++ backward ys) = flux col (backward xs ++ forward ys) at eqSums
  rw [fluxAppend, fluxAppend] at eqSums
  have hx := splitFlux col xs
  have hy := splitFlux col ys
  omega

def boundary : Square → List Edge
  | (a, b, c, d) => [(a,b), (b,c), (c,d), (d,a)]

theorem squareFlux (col : ℕ → Fin 3) (q : Square)
    (h : ∀ e ∈ boundary q, col e.1 ≠ col e.2) : flux col (boundary q) = 0 := by
  rcases q with ⟨a,b,c,d⟩
  simpa [flux, boundary, cost] using fourTurns (col a) (col b) (col c) (col d)
    (h (a,b) (by simp [boundary])) (h (b,c) (by simp [boundary]))
    (h (c,d) (by simp [boundary])) (h (d,a) (by simp [boundary]))

theorem squaresFlux (col : ℕ → Fin 3) (qs : List Square)
    (h : ∀ e ∈ qs.flatMap boundary, col e.1 ≠ col e.2) :
    flux col (qs.flatMap boundary) = 0 := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.flatMap_cons, List.mem_append] at h
    rw [List.flatMap_cons, fluxAppend, squareFlux col q (fun e he => h e (Or.inl he)),
      ih (fun e he => h e (Or.inr he)), add_zero]

theorem fluxParity (col : ℕ → Fin 3) (es : List Edge)
    (h : ∀ e ∈ es, col e.1 ≠ col e.2) : flux col es % 2 = (es.length : ℤ) % 2 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have edgeParity := oddTurn _ _ (h e (by simp))
    have tailParity := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    change (turn (col e.1) (col e.2) + flux col es) % 2 = ((es.length : ℤ) + 1) % 2
    omega

def edges : List Edge :=
  [(0, 12), (0, 61), (0, 68), (1, 15), (1, 25), (1, 38), (1, 78), (2, 6), (2, 10), (2, 36), (2, 62), (2, 73), (3, 8), (3, 16), (3, 71), (3, 72), (4, 6), (4, 10), (4, 35), (4, 59), (4, 62), (5, 42), (5, 43), (5, 57), (5, 65), (6, 16), (6, 72), (7, 18), (7, 24), (7, 37), (7, 76), (8, 17), (8, 64), (8, 67), (9, 12), (9, 33), (9, 68), (10, 28), (10, 48), (11, 36), (11, 55), (11, 63), (11, 73), (12, 15), (12, 25), (13, 25), (13, 37), (13, 50), (13, 78), (14, 40), (14, 51), (14, 64), (14, 67), (15, 49), (15, 61), (16, 27), (16, 36), (17, 43), (17, 71), (17, 75), (18, 28), (18, 39), (18, 41), (19, 42), (19, 60), (19, 68), (20, 54), (20, 56), (20, 68), (21, 42), (21, 60), (21, 68), (22, 42), (22, 57), (22, 68), (23, 26), (23, 31), (23, 35), (23, 59), (24, 41), (24, 68), (25, 33), (26, 68), (26, 69), (27, 38), (27, 66), (27, 71), (28, 32), (28, 59), (29, 32), (29, 46), (29, 50), (29, 74), (30, 46), (30, 53), (30, 65), (30, 74), (31, 41), (31, 68), (32, 39), (32, 48), (33, 37), (33, 76), (34, 54), (34, 55), (34, 56), (34, 63), (35, 69), (35, 72), (36, 66), (37, 39), (38, 49), (38, 80), (39, 50), (40, 68), (40, 69), (41, 59), (42, 70), (43, 67), (43, 79), (44, 56), (44, 61), (44, 68), (45, 53), (45, 54), (45, 60), (45, 63), (46, 47), (46, 79), (47, 50), (47, 75), (47, 78), (48, 73), (48, 74), (49, 52), (49, 66), (51, 57), (51, 68), (52, 55), (52, 56), (52, 61), (53, 70), (53, 77), (54, 58), (55, 66), (57, 67), (58, 60), (58, 68), (60, 70), (62, 72), (63, 77), (64, 69), (64, 72), (65, 70), (65, 79), (68, 76), (71, 80), (73, 77), (74, 77), (75, 79), (75, 80), (78, 80)]

def squares : List Square :=
  [(0, 12, 9, 68), (0, 12, 15, 61), (0, 68, 44, 61), (1, 15, 12, 25),
   (1, 38, 49, 15), (1, 25, 13, 78), (1, 78, 80, 38), (2, 6, 4, 10),
   (2, 36, 16, 6), (2, 10, 48, 73), (2, 73, 11, 36), (3, 71, 17, 8),
   (3, 8, 64, 72), (3, 72, 6, 16), (3, 16, 27, 71), (4, 6, 72, 35),
   (4, 59, 28, 10), (4, 35, 23, 59), (5, 42, 22, 57), (5, 65, 70, 42),
   (5, 57, 67, 43), (5, 43, 79, 65), (7, 37, 39, 18), (7, 18, 41, 24),
   (7, 24, 68, 76), (7, 76, 33, 37), (8, 17, 43, 67), (8, 67, 14, 64),
   (9, 33, 25, 12), (9, 33, 76, 68), (10, 28, 32, 48), (11, 55, 66, 36),
   (11, 55, 34, 63), (11, 63, 77, 73), (13, 25, 33, 37), (13, 37, 39, 50),
   (13, 50, 47, 78), (14, 51, 68, 40), (14, 40, 69, 64), (14, 67, 57, 51),
   (15, 49, 52, 61), (16, 36, 66, 27), (17, 75, 79, 43), (17, 71, 80, 75),
   (18, 39, 32, 28), (18, 28, 59, 41), (19, 68, 22, 42), (19, 42, 70, 60),
   (19, 60, 58, 68), (20, 54, 34, 56), (20, 68, 58, 54), (20, 56, 44, 68),
   (22, 68, 51, 57), (23, 26, 68, 31), (23, 35, 69, 26), (23, 31, 41, 59),
   (24, 41, 31, 68), (26, 69, 40, 68), (27, 66, 49, 38), (27, 38, 80, 71),
   (29, 50, 39, 32), (29, 32, 48, 74), (29, 74, 30, 46), (29, 46, 47, 50),
   (30, 65, 79, 46), (30, 53, 70, 65), (30, 74, 77, 53), (34, 54, 45, 63),
   (34, 55, 52, 56), (35, 72, 64, 69), (44, 56, 52, 61), (45, 60, 70, 53),
   (45, 53, 77, 63), (45, 54, 58, 60), (46, 79, 75, 47), (47, 75, 80, 78),
   (48, 73, 77, 74), (49, 66, 55, 52)]

def oddCycle : List Edge :=
  [(0, 12), (12, 9), (9, 33), (33, 37), (37, 39),
   (39, 32), (32, 48), (48, 73), (73, 11), (11, 55),
   (55, 52), (52, 61), (61, 0)]

abbrev inGraph (e : Edge) : Prop := e ∈ edges ∨ e.swap ∈ edges

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem squaresInGraph : ∀ e ∈ squares.flatMap boundary, inGraph e := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem cycleInGraph : ∀ e ∈ oddCycle, inGraph e := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem boundaryCount :
    (forward (squares.flatMap boundary) ++ backward (oddCycle ++ oddCycle)).Perm
      (backward (squares.flatMap boundary) ++ forward (oddCycle ++ oddCycle)) := by decide

theorem cycleParity : (oddCycle.length : ℤ) % 2 = 1 := by decide

end PEqualNP.Outside.L_lib_27947

open PEqualNP.Outside.L_lib_27947

theorem PEqualNP.Outside.L_lib_27947 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 12), (0, 61), (0, 68), (1, 15), (1, 25), (1, 38), (1, 78), (2, 6), (2, 10), (2, 36), (2, 62), (2, 73), (3, 8), (3, 16), (3, 71), (3, 72), (4, 6), (4, 10), (4, 35), (4, 59), (4, 62), (5, 42), (5, 43), (5, 57), (5, 65), (6, 16), (6, 72), (7, 18), (7, 24), (7, 37), (7, 76), (8, 17), (8, 64), (8, 67), (9, 12), (9, 33), (9, 68), (10, 28), (10, 48), (11, 36), (11, 55), (11, 63), (11, 73), (12, 15), (12, 25), (13, 25), (13, 37), (13, 50), (13, 78), (14, 40), (14, 51), (14, 64), (14, 67), (15, 49), (15, 61), (16, 27), (16, 36), (17, 43), (17, 71), (17, 75), (18, 28), (18, 39), (18, 41), (19, 42), (19, 60), (19, 68), (20, 54), (20, 56), (20, 68), (21, 42), (21, 60), (21, 68), (22, 42), (22, 57), (22, 68), (23, 26), (23, 31), (23, 35), (23, 59), (24, 41), (24, 68), (25, 33), (26, 68), (26, 69), (27, 38), (27, 66), (27, 71), (28, 32), (28, 59), (29, 32), (29, 46), (29, 50), (29, 74), (30, 46), (30, 53), (30, 65), (30, 74), (31, 41), (31, 68), (32, 39), (32, 48), (33, 37), (33, 76), (34, 54), (34, 55), (34, 56), (34, 63), (35, 69), (35, 72), (36, 66), (37, 39), (38, 49), (38, 80), (39, 50), (40, 68), (40, 69), (41, 59), (42, 70), (43, 67), (43, 79), (44, 56), (44, 61), (44, 68), (45, 53), (45, 54), (45, 60), (45, 63), (46, 47), (46, 79), (47, 50), (47, 75), (47, 78), (48, 73), (48, 74), (49, 52), (49, 66), (51, 57), (51, 68), (52, 55), (52, 56), (52, 61), (53, 70), (53, 77), (54, 58), (55, 66), (57, 67), (58, 60), (58, 68), (60, 70), (62, 72), (63, 77), (64, 69), (64, 72), (65, 70), (65, 79), (68, 76), (71, 80), (73, 77), (74, 77), (75, 79), (75, 80), (78, 80)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst E
  rintro ⟨col, proper⟩
  have different (e : Edge) (he : inGraph e) : col e.1 ≠ col e.2 := by
    rcases he with h | h
    · exact proper e h
    · exact (proper e.swap h).symm
  have hz := squaresFlux col squares (fun e he => different e (squaresInGraph e he))
  have hb := sameFlux col (squares.flatMap boundary) (oddCycle ++ oddCycle) boundaryCount
  rw [fluxAppend] at hb
  have hp := fluxParity col oddCycle (fun e he => different e (cycleInGraph e he))
  rw [cycleParity] at hp
  omega
