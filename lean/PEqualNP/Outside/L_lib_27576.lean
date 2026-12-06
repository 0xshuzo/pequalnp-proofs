import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27576

abbrev Edge := ℕ × ℕ
abbrev Face := ℕ × ℕ × ℕ × ℕ

def faces : List Face := [
  (0,2,32,3), (0,2,20,17), (0,3,7,26), (0,17,33,26), (2,32,8,38),
  (2,20,22,38), (3,7,9,31), (3,31,35,32), (4,8,14,29), (4,8,38,46),
  (4,13,19,29), (4,13,39,46), (6,44,9,47), (6,24,10,34), (6,24,42,47),
  (6,34,40,44), (7,9,12,26), (8,14,35,32), (9,11,35,31), (9,11,42,47),
  (9,12,45,23), (9,28,18,41), (9,23,21,28), (9,41,40,44), (10,34,15,43),
  (10,19,29,24), (10,19,25,43), (11,35,14,42), (12,26,33,45), (13,19,25,30),
  (13,30,37,39), (14,29,24,42), (15,22,16,36), (15,22,20,43), (15,34,40,36),
  (16,27,18,36), (16,22,38,46), (16,27,39,46), (17,20,43,25), (17,25,30,33),
  (18,27,21,28), (18,36,40,41), (21,23,45,37), (21,27,39,37), (30,33,45,37)]

def boundary : Face → List Edge
  | (a,b,c,d) => [(a,b), (b,c), (c,d), (d,a)]

def walk := faces.flatMap boundary

def canon (e : Edge) := if e.1 ≤ e.2 then e else e.swap
def flipBit (e : Edge) : Fin 2 := if e.1 ≤ e.2 then 0 else 1
def rise (a b : Fin 3) : Fin 2 := if a < b then 1 else 0
def bit (col : ℕ → Fin 3) (e : Edge) := rise (col e.1) (col e.2)

theorem reverseBit : ∀ a b : Fin 3, a ≠ b → rise b a + 1 = rise a b := by
  decide

theorem squareBit : ∀ a b c d : Fin 3, a ≠ b → b ≠ c → c ≠ d → d ≠ a →
    rise a b + (rise b c + (rise c d + rise d a)) = 0 := by
  decide

theorem faceSum (col : ℕ → Fin 3) (fs : List Face)
    (h : ∀ e ∈ fs.flatMap boundary, col e.1 ≠ col e.2) :
    ((fs.flatMap boundary).map (bit col)).sum = 0 := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rcases f with ⟨a,b,c,d⟩
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih]
    · simp only [boundary, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      apply squareBit
      all_goals apply h (_, _); simp [List.flatMap_cons, boundary]
    · intro e he
      exact h e (List.mem_append_right _ he)

theorem doubled : (walk.map canon).Perm
    ((walk.map canon).eraseDups ++ (walk.map canon).eraseDups) := by
  decide +kernel

theorem parity (col : ℕ → Fin 3) (h : ∀ e ∈ walk, col (canon e).1 ≠ col (canon e).2) :
    False := by
  have proper (e : Edge) (he : e ∈ walk) : col e.1 ≠ col e.2 := by
    have p := h e he
    unfold canon at p
    split at p
    · exact p
    · exact Ne.symm p
  have eqn (e : Edge) (he : e ∈ walk) :
      bit col e = bit col (canon e) + flipBit e := by
    by_cases le : e.1 ≤ e.2
    · simp [canon, flipBit, le]
    · simpa [bit, canon, flipBit, le] using (reverseBit _ _ (proper e he)).symm
  have zero := faceSum col faces proper
  change (walk.map (bit col)).sum = 0 at zero
  rw [List.map_congr_left eqn, List.sum_map_add] at zero
  have twice := (doubled.map (bit col)).sum_eq
  rw [List.map_map, List.map_append, List.sum_append] at twice
  have cancel : ∀ x : Fin 2, x + x = 0 := by decide
  rw [cancel] at twice
  have odd : (walk.map flipBit).sum = 1 := by decide +kernel
  rw [show (walk.map (fun e => bit col (canon e))).sum = 0 from twice, odd] at zero
  exact (by decide : (0 : Fin 2) + 1 ≠ 0) zero

end PEqualNP.Outside.L_lib_27576

open PEqualNP.Outside.L_lib_27576 in
theorem PEqualNP.Outside.L_lib_27576 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 2), (0, 3), (0, 17), (0, 26), (1, 5), (1, 31), (2, 20), (2, 32), (2, 38), (3, 7), (3, 31), (3, 32), (4, 8), (4, 13), (4, 29), (4, 46), (5, 31), (6, 24), (6, 34), (6, 44), (6, 47), (7, 9), (7, 26), (8, 14), (8, 32), (8, 38), (9, 11), (9, 12), (9, 23), (9, 28), (9, 31), (9, 41), (9, 44), (9, 47), (10, 19), (10, 24), (10, 34), (10, 43), (11, 35), (11, 42), (12, 26), (12, 45), (13, 19), (13, 30), (13, 39), (14, 29), (14, 35), (14, 42), (15, 22), (15, 34), (15, 36), (15, 43), (16, 22), (16, 27), (16, 36), (16, 46), (17, 20), (17, 25), (17, 33), (18, 27), (18, 28), (18, 36), (18, 41), (19, 25), (19, 29), (20, 22), (20, 43), (21, 23), (21, 27), (21, 28), (21, 37), (22, 38), (23, 45), (24, 29), (24, 42), (25, 30), (25, 43), (26, 33), (27, 39), (30, 33), (30, 37), (31, 35), (32, 35), (33, 45), (34, 40), (36, 40), (37, 39), (37, 45), (38, 46), (39, 46), (40, 41), (40, 44), (42, 47)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE ⟨col, hc⟩
  apply parity col
  have covered : ∀ e ∈ walk, canon e ∈ E := by
    subst E
    decide +kernel
  exact fun e he => hc _ (covered e he)
