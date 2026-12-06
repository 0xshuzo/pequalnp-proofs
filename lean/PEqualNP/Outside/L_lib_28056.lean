import PEqualNP.Defs


namespace PEqualNP.Outside.L_lib_28056

open scoped BigOperators

/-- The signed step around the three colours, with zero on equal colours. -/
def turn (a b : Fin 3) : ℤ :=
  if a = b then 0 else if (a.val + 1) % 3 = b.val then 1 else -1

theorem turn_swap (a b : Fin 3) : turn a b = -turn b a := by
  fin_cases a <;> fin_cases b <;> decide

theorem turn_odd (a b : Fin 3) (hne : a ≠ b) :
    turn a b = 2 * (if turn a b = 1 then 0 else -1) + 1 := by
  unfold turn
  simp only [ite_eq_right hne]
  split <;> decide

theorem replace_middle (a b u v : Fin 3) (hua : u ≠ a) (hub : u ≠ b)
    (hva : v ≠ a) (hvb : v ≠ b) :
    turn a u + turn u b = turn a v + turn v b := by
  by_cases hab : a = b
  · subst b
    rw [turn_swap u a, turn_swap v a]
    ring
  · have h₁ : a.val ≠ b.val := fun h => hab (Fin.ext h)
    have h₂ : u.val ≠ a.val := fun h => hua (Fin.ext h)
    have h₃ : u.val ≠ b.val := fun h => hub (Fin.ext h)
    have h₄ : v.val ≠ a.val := fun h => hva (Fin.ext h)
    have h₅ : v.val ≠ b.val := fun h => hvb (Fin.ext h)
    have ha := a.isLt
    have hb := b.isLt
    have hu := u.isLt
    have hv := v.isLt
    have he : u = v := Fin.ext (by omega)
    subst v
    rfl

abbrev Row (ι : Type) := ι → Fin 3

def Linked {ι : Type} (s : Equiv.Perm ι) (u v : Row ι) : Prop :=
  ∀ i, u i ≠ v (s i) ∧ u i ≠ v (s.symm i)

theorem Linked.symm {ι : Type} {s : Equiv.Perm ι} {u v : Row ι} (h : Linked s u v) :
    Linked s v u := by
  intro i
  exact ⟨by simpa using (h (s i)).2.symm, by simpa using (h (s.symm i)).1.symm⟩

/-- Sum the signed steps through a row of common neighbours. -/
def winding {ι : Type} [Fintype ι] (s : Equiv.Perm ι) (u v : Row ι) : ℤ :=
  ∑ i, (turn (v (s.symm i)) (u i) + turn (u i) (v (s i)))

theorem winding_swap {ι : Type} [Fintype ι] (s : Equiv.Perm ι) (u v : Row ι) :
    winding s u v = winding s v u := by
  unfold winding
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h₁ : (∑ i, turn (v (s.symm i)) (u i)) = ∑ i, turn (v i) (u (s i)) := by
    simpa using (Equiv.sum_comp s (fun i => turn (v (s.symm i)) (u i))).symm
  have h₂ : (∑ i, turn (u i) (v (s i))) = ∑ i, turn (u (s.symm i)) (v i) := by
    simpa using Equiv.sum_comp s (fun i => turn (u (s.symm i)) (v i))
  rw [h₁, h₂, add_comm]

theorem winding_replace {ι : Type} [Fintype ι] (s : Equiv.Perm ι) {u v w : Row ι}
    (hu : Linked s u v) (hw : Linked s w v) : winding s u v = winding s w v := by
  unfold winding
  apply Finset.sum_congr rfl
  intro i _
  exact replace_middle _ _ _ _ (hu i).2 (hu i).1 (hw i).2 (hw i).1

theorem winding_constant {ι : Type} [Fintype ι] (s : Equiv.Perm ι) (a : Fin 3) (v : Row ι) :
    winding s (fun _ => a) v = 0 := by
  unfold winding
  rw [Finset.sum_add_distrib]
  have h₁ : (∑ i, turn (v (s.symm i)) a) = ∑ i, turn (v i) a :=
    Equiv.sum_comp s.symm (fun i => turn (v i) a)
  have h₂ : (∑ i, turn a (v (s i))) = ∑ i, turn a (v i) :=
    Equiv.sum_comp s (fun i => turn a (v i))
  rw [h₁, h₂, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  rw [turn_swap (v i) a]
  ring

theorem winding_bottom {ι : Type} [Fintype ι] (s : Equiv.Perm ι)
    (hOdd : Fintype.card ι % 2 = 1) (u : Row ι) (h : ∀ i, u i ≠ u (s i)) :
    winding s u u ≠ 0 := by
  unfold winding
  rw [Finset.sum_add_distrib]
  have h₁ : (∑ i, turn (u (s.symm i)) (u i)) = ∑ i, turn (u i) (u (s i)) := by
    simpa using (Equiv.sum_comp s (fun i => turn (u (s.symm i)) (u i))).symm
  rw [h₁]
  let k : ι → ℤ := fun i => if turn (u i) (u (s i)) = 1 then 0 else -1
  have hs : (∑ i, turn (u i) (u (s i))) = 2 * (∑ i, k i) + (Fintype.card ι : ℤ) := by
    calc
      _ = ∑ i, (2 * k i + 1) := Finset.sum_congr rfl (fun i _ => turn_odd _ _ (h i))
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
  rw [hs]
  omega

theorem layered_impossible {ι : Type} [Fintype ι] (s : Equiv.Perm ι)
    (hOdd : Fintype.card ι % 2 = 1) (k : ℕ) (u : ℕ → Row ι) (apex : Fin 3)
    (bottom : ∀ i, u 0 i ≠ u 0 (s i))
    (links : ∀ j ≤ k, Linked s (u j) (u (j + 1)))
    (top : ∀ i, apex ≠ u (k + 1) i) : False := by
  have hbase : Linked s (u 0) (u 0) := by
    intro i
    exact ⟨bottom i, by simpa using (bottom (s.symm i)).symm⟩
  have hstart : winding s (u 0) (u 0) = winding s (u 0) (u 1) := by
    rw [winding_swap s (u 0) (u 1)]
    exact winding_replace s hbase (links 0 (Nat.zero_le k)).symm
  have hprop : ∀ j ≤ k, winding s (u 0) (u 1) = winding s (u j) (u (j + 1)) := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro h
      calc
        winding s (u 0) (u 1) = winding s (u j) (u (j + 1)) := ih (by omega)
        _ = winding s (u (j + 2)) (u (j + 1)) :=
          winding_replace s (links j (by omega)) (links (j + 1) h).symm
        _ = winding s (u (j + 1)) (u (j + 2)) := winding_swap s _ _
  have hl : Linked s (fun _ => apex) (u (k + 1)) := fun i => ⟨top _, top _⟩
  have hzero : winding s (u k) (u (k + 1)) = 0 :=
    (winding_replace s (links k le_rfl) hl).trans (winding_constant s apex _)
  exact winding_bottom s hOdd _ bottom (hstart.trans ((hprop k le_rfl).trans hzero))


end PEqualNP.Outside.L_lib_28056


namespace PEqualNP.Outside.L_lib_28056

abbrev Edges := List (ℕ × ℕ)

def proper (E : Edges) (col : ℕ → Fin 3) : Prop :=
  ∀ e ∈ E, col e.1 ≠ col e.2

def noColor (E : Edges) : Prop := ¬ ∃ col : ℕ → Fin 3, proper E col

def edge (a b : ℕ) : ℕ × ℕ := (min a b, max a b)

theorem edge_proper (col : ℕ → Fin 3) (a b : ℕ) :
    col (edge a b).1 ≠ col (edge a b).2 ↔ col a ≠ col b := by
  rcases le_total a b with h | h
  · simp [edge, min_eq_left h, max_eq_right h]
  · simp [edge, min_eq_right h, max_eq_left h, ne_comm]

def vertex {c : ℕ} (rows : List (List ℕ)) (r : ℕ) (i : Fin c) : ℕ :=
  (rows.getD r []).getD i.val 0

def bottomEdges {c : ℕ} (s : Equiv.Perm (Fin c)) (rows : List (List ℕ)) : Edges :=
  List.ofFn (fun i => edge (vertex rows 0 i) (vertex rows 0 (s i)))

def linkEdges {c : ℕ} (s : Equiv.Perm (Fin c)) (j : ℕ) (rows : List (List ℕ)) : Edges :=
  (List.ofFn fun i : Fin c =>
    [edge (vertex rows j i) (vertex rows (j + 1) (s i)),
     edge (vertex rows j i) (vertex rows (j + 1) (s.symm i))]).flatten

def topEdges {c : ℕ} (count : Fin c → ℕ) (hub : ℕ) : Edges :=
  List.ofFn fun i => edge hub (count i)

def layeredEdges {c : ℕ} (s : Equiv.Perm (Fin c)) (k : ℕ)
    (rows : List (List ℕ)) (hub : ℕ) : Edges :=
  bottomEdges s rows ++ (List.ofFn fun j : Fin (k + 1) => linkEdges s j.val rows).flatten ++
    topEdges (vertex (c := c) rows (k + 1)) hub

theorem layered_noColor {c : ℕ} (s : Equiv.Perm (Fin c)) (hOdd : c % 2 = 1)
    (k : ℕ) (rows : List (List ℕ)) (hub : ℕ) :
    noColor (layeredEdges s k rows hub) := by
  rintro ⟨col, hc⟩
  have hprop a b (h : edge a b ∈ layeredEdges s k rows hub) : col a ≠ col b :=
    (edge_proper col a b).mp (hc _ h)
  apply layered_impossible s (by simpa using hOdd) k (fun r i => col (vertex rows r i)) (col hub)
  · intro i
    exact hprop _ _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_ofFn.mpr ⟨i, rfl⟩)))
  · intro j hj i
    let F := fun l : Fin (k + 1) => linkEdges s l.val rows
    let l : Fin (k + 1) := ⟨j, by omega⟩
    have hmem (a : ℕ × ℕ) (ha : a ∈ linkEdges s j rows) :
        a ∈ layeredEdges s k rows hub :=
      List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatten.mpr ⟨F l, List.mem_ofFn.mpr ⟨l, rfl⟩, ha⟩))
    constructor <;> apply hprop _ _ <;> apply hmem
    · exact List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, by simp⟩
    · exact List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, by simp⟩
  · intro i
    exact hprop _ _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i, rfl⟩))

def withoutEdge (E : Edges) (a b : ℕ) : Edges := E.filter (fun e => e != edge a b)

def joinGraphs (A B : Edges) (x y z : ℕ) : Edges :=
  edge y z :: (withoutEdge A x y ++ withoutEdge B x z)

/-- In a three-colouring of a Hajós join, each deleted edge must have equal colours. -/
theorem join_noColor {A B : Edges} (x y z : ℕ) (ha : noColor A) (hb : noColor B) :
    noColor (joinGraphs A B x y z) := by
  rintro ⟨col, hc⟩
  have he₁ : col x = col y := by
    by_contra! h
    apply ha
    refine ⟨col, ?_⟩
    intro e he
    by_cases heq : e = edge x y
    · simpa [heq] using (edge_proper col x y).mpr h
    · exact hc e (List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_filter.mpr ⟨he, by simp [heq]⟩)))
  have he₂ : col x = col z := by
    by_contra! h
    apply hb
    refine ⟨col, ?_⟩
    intro e he
    by_cases heq : e = edge x z
    · simpa [heq] using (edge_proper col x z).mpr h
    · exact hc e (List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_filter.mpr ⟨he, by simp [heq]⟩)))
  exact (edge_proper col y z).mp (hc _ List.mem_cons_self) (he₁.symm.trans he₂)

theorem perm_noColor {E F : Edges} (h : noColor E) (perm : E.Perm F) : noColor F := by
  rintro ⟨col, hp⟩
  exact h ⟨col, fun e he => hp e (perm.mem_iff.mp he)⟩

end PEqualNP.Outside.L_lib_28056


namespace PEqualNP.Outside.L_lib_28056

def firstRows : List (List ℕ) :=
  [[63, 49, 5, 58, 37, 21, 90], [0, 42, 78, 53, 41, 50, 60], [23, 30, 57, 45, 95, 6, 70], [38, 67, 31, 79, 54, 48, 7], [8, 80, 65, 33, 74, 89, 71]]

def firstEdges : Edges :=
  layeredEdges (Equiv.addRight (1 : Fin 7)) 3 firstRows 73

theorem firstImpossible : noColor firstEdges :=
  layered_noColor _ (by decide) _ _ _

def secondRows : List (List ℕ) :=
  [[12, 19, 28, 16, 22, 82, 20, 92, 91], [2, 15, 44, 81, 61, 52, 43, 26, 10], [24, 11, 39, 40, 56, 97, 72, 9, 32], [13, 18, 75, 59, 14, 25, 96, 29, 94]]

def secondEdges : Edges :=
  layeredEdges (Equiv.addRight (1 : Fin 9)) 2 secondRows 45

theorem secondImpossible : noColor secondEdges :=
  layered_noColor _ (by decide) _ _ _

def thirdRows : List (List ℕ) :=
  [[87, 98, 46, 64, 42, 85, 66, 47, 27], [17, 3, 76, 51, 93, 34, 86, 69, 4], [1, 77, 68, 84, 62, 88, 36, 55, 35]]

def thirdEdges : Edges :=
  layeredEdges (Equiv.addRight (1 : Fin 9)) 1 thirdRows 83

theorem thirdImpossible : noColor thirdEdges :=
  layered_noColor _ (by decide) _ _ _

def innerEdges : Edges := joinGraphs firstEdges secondEdges 45 41 96

theorem innerImpossible : noColor innerEdges :=
  join_noColor 45 41 96 firstImpossible secondImpossible

def outerEdges : Edges := joinGraphs innerEdges thirdEdges 42 63 34

theorem outerImpossible : noColor outerEdges :=
  join_noColor 42 63 34 innerImpossible thirdImpossible

def masterEdges : Edges :=
  [(0, 30), (0, 49), (0, 70), (0, 90), (1, 3), (1, 4), (1, 83), (2, 11), (2, 19), (2, 32), (2, 91), (3,
    46), (3, 68), (3, 87), (4, 47), (4, 55), (4, 87), (5, 42), (5, 49), (5, 53), (5, 58), (6, 7), (6,
    41), (6, 54), (6, 60), (7, 8), (7, 23), (7, 89), (8, 67), (8, 73), (9, 10), (9, 43), (9, 94), (9,
    96), (10, 12), (10, 24), (10, 92), (11, 13), (11, 44), (11, 75), (12, 15), (12, 19), (12, 91), (13,
    32), (13, 45), (14, 40), (14, 45), (14, 97), (15, 24), (15, 28), (15, 39), (16, 22), (16, 28), (16,
    44), (16, 61), (17, 27), (17, 35), (17, 77), (17, 98), (18, 24), (18, 39), (18, 45), (19, 28), (19,
    44), (20, 26), (20, 52), (20, 82), (20, 92), (21, 37), (21, 41), (21, 60), (21, 90), (22, 52), (22,
    81), (22, 82), (23, 42), (23, 60), (23, 67), (24, 94), (25, 45), (25, 56), (25, 72), (26, 32), (26,
    72), (26, 91), (27, 47), (27, 69), (27, 87), (28, 81), (29, 32), (29, 45), (29, 72), (30, 31), (30,
    38), (30, 78), (31, 33), (31, 45), (31, 80), (33, 54), (33, 73), (34, 36), (34, 62), (34, 63), (34,
    66), (35, 69), (35, 83), (36, 69), (36, 83), (37, 50), (37, 53), (37, 58), (38, 70), (38, 71), (38,
    80), (39, 59), (39, 81), (40, 44), (40, 61), (40, 75), (41, 58), (41, 96), (42, 51), (42, 57), (42,
    64), (42, 85), (43, 82), (43, 92), (43, 97), (45, 54), (45, 59), (45, 75), (45, 78), (45, 94), (46,
    51), (46, 64), (46, 98), (47, 66), (47, 86), (48, 70), (48, 71), (48, 74), (48, 95), (49, 63), (49,
    78), (50, 70), (50, 90), (50, 95), (51, 62), (51, 68), (52, 56), (52, 72), (53, 57), (53, 95), (54,
    89), (55, 83), (55, 86), (56, 59), (56, 81), (57, 67), (57, 79), (58, 78), (60, 63), (61, 82), (61,
    97), (62, 83), (63, 90), (64, 76), (64, 93), (65, 67), (65, 73), (65, 79), (66, 69), (66, 85), (68,
    83), (71, 73), (73, 74), (73, 80), (73, 89), (74, 79), (76, 77), (76, 84), (76, 98), (77, 83), (79,
    95), (83, 84), (83, 88), (84, 93), (85, 86), (85, 93), (86, 88), (87, 98), (88, 93), (91, 92), (96,
    97)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem perm_edges : outerEdges.Perm masterEdges := by
  apply List.isPerm_iff.mp
  rfl

end PEqualNP.Outside.L_lib_28056

theorem PEqualNP.Outside.L_lib_28056 :
∀ (E : List (ℕ × ℕ)),
  E = [(0, 30), (0, 49), (0, 70), (0, 90), (1, 3), (1, 4), (1, 83), (2, 11), (2, 19), (2, 32), (2, 91),
    (3, 46), (3, 68), (3, 87), (4, 47), (4, 55), (4, 87), (5, 42), (5, 49), (5, 53), (5, 58), (6, 7), (6,
    41), (6, 54), (6, 60), (7, 8), (7, 23), (7, 89), (8, 67), (8, 73), (9, 10), (9, 43), (9, 94), (9,
    96), (10, 12), (10, 24), (10, 92), (11, 13), (11, 44), (11, 75), (12, 15), (12, 19), (12, 91), (13,
    32), (13, 45), (14, 40), (14, 45), (14, 97), (15, 24), (15, 28), (15, 39), (16, 22), (16, 28), (16,
    44), (16, 61), (17, 27), (17, 35), (17, 77), (17, 98), (18, 24), (18, 39), (18, 45), (19, 28), (19,
    44), (20, 26), (20, 52), (20, 82), (20, 92), (21, 37), (21, 41), (21, 60), (21, 90), (22, 52), (22,
    81), (22, 82), (23, 42), (23, 60), (23, 67), (24, 94), (25, 45), (25, 56), (25, 72), (26, 32), (26,
    72), (26, 91), (27, 47), (27, 69), (27, 87), (28, 81), (29, 32), (29, 45), (29, 72), (30, 31), (30,
    38), (30, 78), (31, 33), (31, 45), (31, 80), (33, 54), (33, 73), (34, 36), (34, 62), (34, 63), (34,
    66), (35, 69), (35, 83), (36, 69), (36, 83), (37, 50), (37, 53), (37, 58), (38, 70), (38, 71), (38,
    80), (39, 59), (39, 81), (40, 44), (40, 61), (40, 75), (41, 58), (41, 96), (42, 51), (42, 57), (42,
    64), (42, 85), (43, 82), (43, 92), (43, 97), (45, 54), (45, 59), (45, 75), (45, 78), (45, 94), (46,
    51), (46, 64), (46, 98), (47, 66), (47, 86), (48, 70), (48, 71), (48, 74), (48, 95), (49, 63), (49,
    78), (50, 70), (50, 90), (50, 95), (51, 62), (51, 68), (52, 56), (52, 72), (53, 57), (53, 95), (54,
    89), (55, 83), (55, 86), (56, 59), (56, 81), (57, 67), (57, 79), (58, 78), (60, 63), (61, 82), (61,
    97), (62, 83), (63, 90), (64, 76), (64, 93), (65, 67), (65, 73), (65, 79), (66, 69), (66, 85), (68,
    83), (71, 73), (73, 74), (73, 80), (73, 89), (74, 79), (76, 77), (76, 84), (76, 98), (77, 83), (79,
    95), (83, 84), (83, 88), (84, 93), (85, 86), (85, 93), (86, 88), (87, 98), (88, 93), (91, 92), (96,
    97)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst E
  change PEqualNP.Outside.L_lib_28056.noColor PEqualNP.Outside.L_lib_28056.masterEdges
  exact PEqualNP.Outside.L_lib_28056.perm_noColor PEqualNP.Outside.L_lib_28056.outerImpossible PEqualNP.Outside.L_lib_28056.perm_edges
