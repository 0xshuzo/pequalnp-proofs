import Mathlib.Data.Finset.Card

namespace PEqualNP.Outside.L_lib_28737

def baseN : List (List ℕ) :=
  [[1, 5], [2, 7], [3, 9], [0, 4], [0, 10], [1, 6], [1, 2], [2, 8], [2, 3], [3, 4], [0, 1]]

def hasEdge (E : List (ℕ × ℕ)) (u w : ℕ) : Bool :=
  (baseN.getD u []).contains w || E.contains (u, w)

def lookupNext (L : List (ℕ × ℕ)) (u : ℕ) : ℕ :=
  match L with
  | [] => 0
  | (a, b) :: rest => if a == u then b else lookupNext rest u

def walk (start : ℕ) (L : List (ℕ × ℕ)) : ℕ → ℕ
  | 0 => start
  | n + 1 => lookupNext L (walk start L n)

def checkSide (E : List (ℕ × ℕ)) (start : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  let verts := L.map Prod.fst
  verts.contains start &&
  L.all (fun p => p.1 < 11 && verts.contains p.2 && hasEdge E p.1 p.2)

def checkWitness (E : List (ℕ × ℕ)) (P Q : List (ℕ × ℕ)) : Bool :=
  checkSide E 0 P && checkSide E 7 Q &&
  (P.map Prod.fst).all (fun x => !(Q.map Prod.fst).contains x)

lemma lookupNext_mem (L : List (ℕ × ℕ)) (u : ℕ) (hu : u ∈ L.map Prod.fst) :
    (u, lookupNext L u) ∈ L := by
  induction L with
  | nil => simp at hu
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [lookupNext]
    by_cases h : a = u
    · subst h
      simp
    · have hne : (a == u) = false := beq_false_of_ne h
      rw [hne]
      simp only [List.map_cons, List.mem_cons] at hu
      rcases hu with rfl | htl
      · exact absurd rfl h
      · exact List.mem_cons_of_mem _ (ih htl)

lemma edge_mem_of_hasEdge (M : List (List ℕ)) (E : List (ℕ × ℕ))
    (hN : ∀ v : ℕ, v < 11 → ∀ w ∈ baseN.getD v [], w ∈ M.getD v [])
    (hE : ∀ e ∈ E, e.2 ∈ M.getD e.1 [])
    (u w : ℕ) (hu : u < 11) (h : hasEdge E u w = true) : w ∈ M.getD u [] := by
  simp only [hasEdge, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
  rcases h with h1 | h2
  · exact hN u hu w h1
  · exact hE (u, w) h2

lemma walk_of_checkSide (M : List (List ℕ)) (E : List (ℕ × ℕ)) (start : ℕ) (L : List (ℕ × ℕ))
    (hN : ∀ v : ℕ, v < 11 → ∀ w ∈ baseN.getD v [], w ∈ M.getD v [])
    (hE : ∀ e ∈ E, e.2 ∈ M.getD e.1 [])
    (hchk : checkSide E start L = true) :
    walk start L 0 = start ∧ (∀ i : ℕ, walk start L i ∈ L.map Prod.fst) ∧
      (∀ i : ℕ, walk start L (i + 1) ∈ M.getD (walk start L i) []) := by
  simp only [checkSide, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, List.all_eq_true] at hchk
  rcases hchk with ⟨hstart, hall⟩
  have hmem : ∀ i : ℕ, walk start L i ∈ L.map Prod.fst := by
    intro i
    induction i with
    | zero => exact hstart
    | succ k ih =>
      have hpair := lookupNext_mem L (walk start L k) ih
      exact (hall _ hpair).1.2
  refine ⟨rfl, hmem, ?_⟩
  intro i
  have hpair := lookupNext_mem L (walk start L i) (hmem i)
  have hp := hall _ hpair
  exact edge_mem_of_hasEdge M E hN hE _ _ hp.1.1 hp.2

lemma win_of_checkWitness (M : List (List ℕ)) (E P Q : List (ℕ × ℕ))
    (hN : ∀ v : ℕ, v < 11 → ∀ w ∈ baseN.getD v [], w ∈ M.getD v [])
    (hE : ∀ e ∈ E, e.2 ∈ M.getD e.1 [])
    (hchk : checkWitness E P Q = true) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 7 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  simp only [checkWitness, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not] at hchk
  rcases hchk with ⟨⟨hP, hQ⟩, hdisj⟩
  obtain ⟨hp0, hpmem, hpstep⟩ := walk_of_checkSide M E 0 P hN hE hP
  obtain ⟨hq0, hqmem, hqstep⟩ := walk_of_checkSide M E 7 Q hN hE hQ
  refine ⟨walk 0 P, walk 7 Q, hp0, hq0, fun i => ⟨hpstep i, hqstep i⟩, fun i j heq => ?_⟩
  have h1 := hdisj _ (hpmem i)
  rw [heq] at h1
  exact h1 (hqmem j)

lemma exists_extra (s : List ℕ) (v a b : ℕ)
    (hvalid : ∀ w ∈ s, w < 11 ∧ w ≠ v)
    (hcard : 3 ≤ s.toFinset.card) :
    ∃ w ∈ s, w < 11 ∧ w ≠ v ∧ w ≠ a ∧ w ≠ b := by
  by_contra h
  push Not at h
  have hsub : s.toFinset ⊆ ({a, b} : Finset ℕ) := by
    intro w hw
    have hws : w ∈ s := List.mem_toFinset.mp hw
    obtain ⟨hlt, hne⟩ := hvalid w hws
    by_cases ha : w = a
    · simp [ha]
    · have hb : w = b := h w hws hlt hne ha
      simp [hb]
  have hle : s.toFinset.card ≤ ({a, b} : Finset ℕ).card := Finset.card_le_card hsub
  have h2 : ({a, b} : Finset ℕ).card ≤ 2 := Finset.card_le_two
  omega

lemma branch_8_0 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 11 → (∀ w ∈ baseN.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (hw8 : 0 ∈ M.getD 8 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 7 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  have hN : ∀ v : ℕ, v < 11 → ∀ w ∈ baseN.getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  obtain ⟨w3, hw3, hlt3, hne3, hna3, hnb3⟩ := exists_extra (M.getD 3 []) 3 0 4 (hM 3 (by decide)).2.1 (hM 3 (by decide)).2.2
  have hcs3 : w3 = 1 ∨ w3 = 2 ∨ w3 = 5 ∨ w3 = 6 ∨ w3 = 7 ∨ w3 = 8 ∨ w3 = 9 ∨ w3 = 10 := by omega
  rcases hcs3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  ·
    exact win_of_checkWitness M [(8, 0), (3, 1)] [(0, 5), (5, 6), (6, 2), (2, 9), (9, 4), (4, 0)] [(7, 8), (8, 3), (3, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  ·
    obtain ⟨w1, hw1, hlt1, hne1, hna1, hnb1⟩ := exists_extra (M.getD 1 []) 1 2 7 (hM 1 (by decide)).2.1 (hM 1 (by decide)).2.2
    have hcs1 : w1 = 0 ∨ w1 = 3 ∨ w1 = 4 ∨ w1 = 5 ∨ w1 = 6 ∨ w1 = 8 ∨ w1 = 9 ∨ w1 = 10 := by omega
    rcases hcs1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      exact win_of_checkWitness M [(8, 0), (3, 2), (1, 0)] [(0, 1), (1, 0)] [(7, 2), (2, 3), (3, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    ·
      obtain ⟨w6, hw6, hlt6, hne6, hna6, hnb6⟩ := exists_extra (M.getD 6 []) 6 1 2 (hM 6 (by decide)).2.1 (hM 6 (by decide)).2.2
      have hcs6 : w6 = 0 ∨ w6 = 3 ∨ w6 = 4 ∨ w6 = 5 ∨ w6 = 7 ∨ w6 = 8 ∨ w6 = 9 ∨ w6 = 10 := by omega
      rcases hcs6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      ·
        exact win_of_checkWitness M [(8, 0), (3, 2), (1, 3), (6, 0)] [(0, 5), (5, 6), (6, 0)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        exact win_of_checkWitness M [(8, 0), (3, 2), (1, 3), (6, 3)] [(0, 5), (5, 6), (6, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        exact win_of_checkWitness M [(8, 0), (3, 2), (1, 3), (6, 4)] [(0, 5), (5, 6), (6, 4), (4, 0)] [(7, 2), (2, 3), (3, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        exact win_of_checkWitness M [(8, 0), (3, 2), (1, 3), (6, 5)] [(0, 5), (5, 6), (6, 5)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        obtain ⟨w10, hw10, hlt10, hne10, hna10, hnb10⟩ := exists_extra (M.getD 10 []) 10 0 1 (hM 10 (by decide)).2.1 (hM 10 (by decide)).2.2
        have hcs10 : w10 = 2 ∨ w10 = 3 ∨ w10 = 4 ∨ w10 = 5 ∨ w10 = 6 ∨ w10 = 7 ∨ w10 = 8 ∨ w10 = 9 := by omega
        rcases hcs10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        ·
          exact win_of_checkWitness M [(8, 0), (3, 2), (1, 3), (6, 7), (10, 2)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          obtain ⟨w9, hw9, hlt9, hne9, hna9, hnb9⟩ := exists_extra (M.getD 9 []) 9 3 4 (hM 9 (by decide)).2.1 (hM 9 (by decide)).2.2
          have hcs9 : w9 = 0 ∨ w9 = 1 ∨ w9 = 2 ∨ w9 = 5 ∨ w9 = 6 ∨ w9 = 7 ∨ w9 = 8 ∨ w9 = 10 := by omega
          rcases hcs9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          ·
            exact win_of_checkWitness M [(8, 0), (3, 2), (1, 3), (6, 7), (10, 3), (9, 0)] [(0, 1), (1, 2), (2, 9), (9, 0)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 0), (3, 2), (1, 3), (6, 7), (10, 3), (9, 1)] [(0, 1), (1, 2), (2, 9), (9, 1)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 0), (3, 2), (1, 3), (6, 7), (10, 3), (9, 2)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 0), (3, 2), (1, 3), (6, 7), (10, 3), (9, 5)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 5), (5, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 0), (3, 2), (1, 3), (6, 7), (10, 3), (9, 6)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 0), (3, 2), (1, 3), (6, 7), (10, 3), (9, 7)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 0), (3, 2), (1, 3), (6, 7), (10, 3), (9, 8)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 8), (8, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            obtain ⟨w4, hw4, hlt4, hne4, hna4, hnb4⟩ := exists_extra (M.getD 4 []) 4 0 10 (hM 4 (by decide)).2.1 (hM 4 (by decide)).2.2
            have hcs4 : w4 = 1 ∨ w4 = 2 ∨ w4 = 3 ∨ w4 = 5 ∨ w4 = 6 ∨ w4 = 7 ∨ w4 = 8 ∨ w4 = 9 := by omega
            rcases hcs4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            ·
              exact win_of_checkWitness M [(8, 0), (3, 2), (1, 3), (6, 7), (10, 3), (9, 10), (4, 1)] [(0, 5), (5, 6), (6, 2), (2, 9), (9, 10), (10, 0)] [(7, 8), (8, 3), (3, 4), (4, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 0), (3, 2), (1, 3), (6, 7), (10, 3), (9, 10), (4, 2)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 0), (3, 2), (1, 3), (6, 7), (10, 3), (9, 10), (4, 3)] [(0, 1), (1, 2), (2, 9), (9, 10), (10, 0)] [(7, 8), (8, 3), (3, 4), (4, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 0), (3, 2), (1, 3), (6, 7), (10, 3), (9, 10), (4, 5)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 5), (5, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 0), (3, 2), (1, 3), (6, 7), (10, 3), (9, 10), (4, 6)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 0), (3, 2), (1, 3), (6, 7), (10, 3), (9, 10), (4, 7)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 0), (3, 2), (1, 3), (6, 7), (10, 3), (9, 10), (4, 8)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 8), (8, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 0), (3, 2), (1, 3), (6, 7), (10, 3), (9, 10), (4, 9)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 9)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 0), (3, 2), (1, 3), (6, 7), (10, 4)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 4)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 0), (3, 2), (1, 3), (6, 7), (10, 5)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 5), (5, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 0), (3, 2), (1, 3), (6, 7), (10, 6)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 0), (3, 2), (1, 3), (6, 7), (10, 7)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 0), (3, 2), (1, 3), (6, 7), (10, 8)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 8), (8, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 0), (3, 2), (1, 3), (6, 7), (10, 9)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 9)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        exact win_of_checkWitness M [(8, 0), (3, 2), (1, 3), (6, 8)] [(0, 5), (5, 6), (6, 8), (8, 0)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        exact win_of_checkWitness M [(8, 0), (3, 2), (1, 3), (6, 9)] [(0, 5), (5, 6), (6, 9), (9, 4), (4, 0)] [(7, 2), (2, 3), (3, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        exact win_of_checkWitness M [(8, 0), (3, 2), (1, 3), (6, 10)] [(0, 5), (5, 6), (6, 10), (10, 0)] [(7, 2), (2, 3), (3, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
    ·
      exact win_of_checkWitness M [(8, 0), (3, 2), (1, 4)] [(0, 1), (1, 4), (4, 0)] [(7, 2), (2, 3), (3, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    ·
      exact win_of_checkWitness M [(8, 0), (3, 2), (1, 5)] [(0, 1), (1, 5), (5, 1)] [(7, 2), (2, 3), (3, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    ·
      exact win_of_checkWitness M [(8, 0), (3, 2), (1, 6)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 3), (3, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    ·
      exact win_of_checkWitness M [(8, 0), (3, 2), (1, 8)] [(0, 1), (1, 8), (8, 0)] [(7, 2), (2, 3), (3, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    ·
      exact win_of_checkWitness M [(8, 0), (3, 2), (1, 9)] [(0, 1), (1, 9), (9, 4), (4, 0)] [(7, 2), (2, 3), (3, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    ·
      exact win_of_checkWitness M [(8, 0), (3, 2), (1, 10)] [(0, 1), (1, 10), (10, 0)] [(7, 2), (2, 3), (3, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
  ·
    obtain ⟨w0, hw0, hlt0, hne0, hna0, hnb0⟩ := exists_extra (M.getD 0 []) 0 1 5 (hM 0 (by decide)).2.1 (hM 0 (by decide)).2.2
    have hcs0 : w0 = 2 ∨ w0 = 3 ∨ w0 = 4 ∨ w0 = 6 ∨ w0 = 7 ∨ w0 = 8 ∨ w0 = 9 ∨ w0 = 10 := by omega
    rcases hcs0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      exact win_of_checkWitness M [(8, 0), (3, 5), (0, 2)] [(0, 2), (2, 9), (9, 4), (4, 0)] [(7, 8), (8, 3), (3, 5), (5, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    ·
      exact win_of_checkWitness M [(8, 0), (3, 5), (0, 3)] [(0, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    ·
      exact win_of_checkWitness M [(8, 0), (3, 5), (0, 4)] [(0, 4), (4, 0)] [(7, 2), (2, 3), (3, 5), (5, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    ·
      exact win_of_checkWitness M [(8, 0), (3, 5), (0, 6)] [(0, 6), (6, 2), (2, 9), (9, 4), (4, 0)] [(7, 8), (8, 3), (3, 5), (5, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    ·
      obtain ⟨w1, hw1, hlt1, hne1, hna1, hnb1⟩ := exists_extra (M.getD 1 []) 1 2 7 (hM 1 (by decide)).2.1 (hM 1 (by decide)).2.2
      have hcs1 : w1 = 0 ∨ w1 = 3 ∨ w1 = 4 ∨ w1 = 5 ∨ w1 = 6 ∨ w1 = 8 ∨ w1 = 9 ∨ w1 = 10 := by omega
      rcases hcs1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      ·
        exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 0)] [(0, 1), (1, 0)] [(7, 2), (2, 3), (3, 5), (5, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        obtain ⟨w10, hw10, hlt10, hne10, hna10, hnb10⟩ := exists_extra (M.getD 10 []) 10 0 1 (hM 10 (by decide)).2.1 (hM 10 (by decide)).2.2
        have hcs10 : w10 = 2 ∨ w10 = 3 ∨ w10 = 4 ∨ w10 = 5 ∨ w10 = 6 ∨ w10 = 7 ∨ w10 = 8 ∨ w10 = 9 := by omega
        rcases hcs10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        ·
          exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 3), (10, 2)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          obtain ⟨w9, hw9, hlt9, hne9, hna9, hnb9⟩ := exists_extra (M.getD 9 []) 9 3 4 (hM 9 (by decide)).2.1 (hM 9 (by decide)).2.2
          have hcs9 : w9 = 0 ∨ w9 = 1 ∨ w9 = 2 ∨ w9 = 5 ∨ w9 = 6 ∨ w9 = 7 ∨ w9 = 8 ∨ w9 = 10 := by omega
          rcases hcs9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          ·
            exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 3), (10, 3), (9, 0)] [(0, 1), (1, 2), (2, 9), (9, 0)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 3), (10, 3), (9, 1)] [(0, 1), (1, 2), (2, 9), (9, 1)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 3), (10, 3), (9, 2)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 3), (10, 3), (9, 5)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 5), (5, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 3), (10, 3), (9, 6)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 3), (10, 3), (9, 7)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 3), (10, 3), (9, 8)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 8), (8, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            obtain ⟨w4, hw4, hlt4, hne4, hna4, hnb4⟩ := exists_extra (M.getD 4 []) 4 0 10 (hM 4 (by decide)).2.1 (hM 4 (by decide)).2.2
            have hcs4 : w4 = 1 ∨ w4 = 2 ∨ w4 = 3 ∨ w4 = 5 ∨ w4 = 6 ∨ w4 = 7 ∨ w4 = 8 ∨ w4 = 9 := by omega
            rcases hcs4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            ·
              exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 3), (10, 3), (9, 10), (4, 1)] [(0, 5), (5, 6), (6, 2), (2, 9), (9, 10), (10, 0)] [(7, 8), (8, 3), (3, 4), (4, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 3), (10, 3), (9, 10), (4, 2)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 3), (10, 3), (9, 10), (4, 3)] [(0, 1), (1, 2), (2, 9), (9, 10), (10, 0)] [(7, 8), (8, 3), (3, 4), (4, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 3), (10, 3), (9, 10), (4, 5)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 5), (5, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 3), (10, 3), (9, 10), (4, 6)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 3), (10, 3), (9, 10), (4, 7)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 3), (10, 3), (9, 10), (4, 8)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 8), (8, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 3), (10, 3), (9, 10), (4, 9)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 9)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 3), (10, 4)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 4)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 3), (10, 5)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 5), (5, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 3), (10, 6)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 3), (10, 7)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 3), (10, 8)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 8), (8, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 3), (10, 9)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 9)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 4)] [(0, 1), (1, 4), (4, 0)] [(7, 2), (2, 3), (3, 5), (5, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        obtain ⟨w10, hw10, hlt10, hne10, hna10, hnb10⟩ := exists_extra (M.getD 10 []) 10 0 1 (hM 10 (by decide)).2.1 (hM 10 (by decide)).2.2
        have hcs10 : w10 = 2 ∨ w10 = 3 ∨ w10 = 4 ∨ w10 = 5 ∨ w10 = 6 ∨ w10 = 7 ∨ w10 = 8 ∨ w10 = 9 := by omega
        rcases hcs10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        ·
          exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 5), (10, 2)] [(0, 1), (1, 5), (5, 1)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 5), (10, 3)] [(0, 1), (1, 5), (5, 1)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 5), (10, 4)] [(0, 1), (1, 5), (5, 1)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 4)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          obtain ⟨w4, hw4, hlt4, hne4, hna4, hnb4⟩ := exists_extra (M.getD 4 []) 4 0 10 (hM 4 (by decide)).2.1 (hM 4 (by decide)).2.2
          have hcs4 : w4 = 1 ∨ w4 = 2 ∨ w4 = 3 ∨ w4 = 5 ∨ w4 = 6 ∨ w4 = 7 ∨ w4 = 8 ∨ w4 = 9 := by omega
          rcases hcs4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          ·
            obtain ⟨w9, hw9, hlt9, hne9, hna9, hnb9⟩ := exists_extra (M.getD 9 []) 9 3 4 (hM 9 (by decide)).2.1 (hM 9 (by decide)).2.2
            have hcs9 : w9 = 0 ∨ w9 = 1 ∨ w9 = 2 ∨ w9 = 5 ∨ w9 = 6 ∨ w9 = 7 ∨ w9 = 8 ∨ w9 = 10 := by omega
            rcases hcs9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            ·
              exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 5), (10, 5), (4, 1), (9, 0)] [(0, 5), (5, 6), (6, 2), (2, 9), (9, 0)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              obtain ⟨w6, hw6, hlt6, hne6, hna6, hnb6⟩ := exists_extra (M.getD 6 []) 6 1 2 (hM 6 (by decide)).2.1 (hM 6 (by decide)).2.2
              have hcs6 : w6 = 0 ∨ w6 = 3 ∨ w6 = 4 ∨ w6 = 5 ∨ w6 = 7 ∨ w6 = 8 ∨ w6 = 9 ∨ w6 = 10 := by omega
              rcases hcs6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              ·
                exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 5), (10, 5), (4, 1), (9, 1), (6, 0)] [(0, 5), (5, 6), (6, 0)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 5), (10, 5), (4, 1), (9, 1), (6, 3)] [(0, 5), (5, 6), (6, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 5), (10, 5), (4, 1), (9, 1), (6, 4)] [(0, 5), (5, 6), (6, 4), (4, 0)] [(7, 2), (2, 9), (9, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 5), (10, 5), (4, 1), (9, 1), (6, 5)] [(0, 5), (5, 6), (6, 5)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 5), (10, 5), (4, 1), (9, 1), (6, 7)] [(0, 1), (1, 2), (2, 9), (9, 1)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 5), (5, 6), (6, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 5), (10, 5), (4, 1), (9, 1), (6, 8)] [(0, 5), (5, 6), (6, 8), (8, 0)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                obtain ⟨w2, hw2, hlt2, hne2, hna2, hnb2⟩ := exists_extra (M.getD 2 []) 2 3 9 (hM 2 (by decide)).2.1 (hM 2 (by decide)).2.2
                have hcs2 : w2 = 0 ∨ w2 = 1 ∨ w2 = 4 ∨ w2 = 5 ∨ w2 = 6 ∨ w2 = 7 ∨ w2 = 8 ∨ w2 = 10 := by omega
                rcases hcs2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                ·
                  exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 5), (10, 5), (4, 1), (9, 1), (6, 9), (2, 0)] [(0, 1), (1, 2), (2, 0)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 5), (5, 6), (6, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                ·
                  exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 5), (10, 5), (4, 1), (9, 1), (6, 9), (2, 1)] [(0, 1), (1, 2), (2, 1)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 5), (5, 6), (6, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                ·
                  exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 5), (10, 5), (4, 1), (9, 1), (6, 9), (2, 4)] [(0, 1), (1, 2), (2, 4), (4, 0)] [(7, 8), (8, 3), (3, 5), (5, 6), (6, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                ·
                  exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 5), (10, 5), (4, 1), (9, 1), (6, 9), (2, 5)] [(0, 5), (5, 6), (6, 2), (2, 5)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                ·
                  exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 5), (10, 5), (4, 1), (9, 1), (6, 9), (2, 6)] [(0, 1), (1, 5), (5, 1)] [(7, 2), (2, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                ·
                  exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 5), (10, 5), (4, 1), (9, 1), (6, 9), (2, 7)] [(0, 1), (1, 5), (5, 1)] [(7, 2), (2, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                ·
                  exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 5), (10, 5), (4, 1), (9, 1), (6, 9), (2, 8)] [(0, 1), (1, 5), (5, 1)] [(7, 2), (2, 8), (8, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                ·
                  exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 5), (10, 5), (4, 1), (9, 1), (6, 9), (2, 10)] [(0, 5), (5, 6), (6, 9), (9, 3), (3, 0)] [(7, 2), (2, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 5), (10, 5), (4, 1), (9, 1), (6, 10)] [(0, 1), (1, 2), (2, 9), (9, 1)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 5), (5, 6), (6, 10)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 5), (10, 5), (4, 1), (9, 2)] [(0, 1), (1, 5), (5, 1)] [(7, 2), (2, 9), (9, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 5), (10, 5), (4, 1), (9, 5)] [(0, 5), (5, 6), (6, 2), (2, 9), (9, 5)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 5), (10, 5), (4, 1), (9, 6)] [(0, 1), (1, 5), (5, 1)] [(7, 2), (2, 9), (9, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 5), (10, 5), (4, 1), (9, 7)] [(0, 1), (1, 5), (5, 1)] [(7, 2), (2, 9), (9, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 5), (10, 5), (4, 1), (9, 8)] [(0, 1), (1, 5), (5, 1)] [(7, 2), (2, 9), (9, 8), (8, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 5), (10, 5), (4, 1), (9, 10)] [(0, 5), (5, 6), (6, 2), (2, 9), (9, 10), (10, 0)] [(7, 8), (8, 3), (3, 4), (4, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 5), (10, 5), (4, 2)] [(0, 1), (1, 5), (5, 1)] [(7, 2), (2, 3), (3, 4), (4, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 5), (10, 5), (4, 3)] [(0, 1), (1, 5), (5, 1)] [(7, 2), (2, 3), (3, 4), (4, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            obtain ⟨w6, hw6, hlt6, hne6, hna6, hnb6⟩ := exists_extra (M.getD 6 []) 6 1 2 (hM 6 (by decide)).2.1 (hM 6 (by decide)).2.2
            have hcs6 : w6 = 0 ∨ w6 = 3 ∨ w6 = 4 ∨ w6 = 5 ∨ w6 = 7 ∨ w6 = 8 ∨ w6 = 9 ∨ w6 = 10 := by omega
            rcases hcs6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            ·
              exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 5), (10, 5), (4, 5), (6, 0)] [(0, 5), (5, 6), (6, 0)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 5), (10, 5), (4, 5), (6, 3)] [(0, 5), (5, 6), (6, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              obtain ⟨w9, hw9, hlt9, hne9, hna9, hnb9⟩ := exists_extra (M.getD 9 []) 9 3 4 (hM 9 (by decide)).2.1 (hM 9 (by decide)).2.2
              have hcs9 : w9 = 0 ∨ w9 = 1 ∨ w9 = 2 ∨ w9 = 5 ∨ w9 = 6 ∨ w9 = 7 ∨ w9 = 8 ∨ w9 = 10 := by omega
              rcases hcs9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              ·
                exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 5), (10, 5), (4, 5), (6, 4), (9, 0)] [(0, 1), (1, 2), (2, 9), (9, 0)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 5), (5, 6), (6, 4)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 5), (10, 5), (4, 5), (6, 4), (9, 1)] [(0, 5), (5, 6), (6, 4), (4, 0)] [(7, 2), (2, 9), (9, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 5), (10, 5), (4, 5), (6, 4), (9, 2)] [(0, 1), (1, 5), (5, 1)] [(7, 2), (2, 9), (9, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 5), (10, 5), (4, 5), (6, 4), (9, 5)] [(0, 5), (5, 6), (6, 2), (2, 9), (9, 5)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 5), (10, 5), (4, 5), (6, 4), (9, 6)] [(0, 1), (1, 5), (5, 1)] [(7, 2), (2, 9), (9, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 5), (10, 5), (4, 5), (6, 4), (9, 7)] [(0, 1), (1, 5), (5, 1)] [(7, 2), (2, 9), (9, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 5), (10, 5), (4, 5), (6, 4), (9, 8)] [(0, 1), (1, 5), (5, 1)] [(7, 2), (2, 9), (9, 8), (8, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 5), (10, 5), (4, 5), (6, 4), (9, 10)] [(0, 5), (5, 6), (6, 4), (4, 0)] [(7, 2), (2, 9), (9, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 5), (10, 5), (4, 5), (6, 5)] [(0, 5), (5, 6), (6, 5)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 5), (10, 5), (4, 5), (6, 7)] [(0, 1), (1, 2), (2, 9), (9, 4), (4, 0)] [(7, 8), (8, 3), (3, 5), (5, 6), (6, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 5), (10, 5), (4, 5), (6, 8)] [(0, 5), (5, 6), (6, 8), (8, 0)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              obtain ⟨w2, hw2, hlt2, hne2, hna2, hnb2⟩ := exists_extra (M.getD 2 []) 2 3 9 (hM 2 (by decide)).2.1 (hM 2 (by decide)).2.2
              have hcs2 : w2 = 0 ∨ w2 = 1 ∨ w2 = 4 ∨ w2 = 5 ∨ w2 = 6 ∨ w2 = 7 ∨ w2 = 8 ∨ w2 = 10 := by omega
              rcases hcs2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              ·
                exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 5), (10, 5), (4, 5), (6, 9), (2, 0)] [(0, 1), (1, 2), (2, 0)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 5), (5, 6), (6, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 5), (10, 5), (4, 5), (6, 9), (2, 1)] [(0, 1), (1, 2), (2, 1)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 5), (5, 6), (6, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 5), (10, 5), (4, 5), (6, 9), (2, 4)] [(0, 1), (1, 2), (2, 4), (4, 0)] [(7, 8), (8, 3), (3, 5), (5, 6), (6, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 5), (10, 5), (4, 5), (6, 9), (2, 5)] [(0, 5), (5, 6), (6, 2), (2, 5)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 5), (10, 5), (4, 5), (6, 9), (2, 6)] [(0, 1), (1, 5), (5, 1)] [(7, 2), (2, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 5), (10, 5), (4, 5), (6, 9), (2, 7)] [(0, 1), (1, 5), (5, 1)] [(7, 2), (2, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 5), (10, 5), (4, 5), (6, 9), (2, 8)] [(0, 1), (1, 5), (5, 1)] [(7, 2), (2, 8), (8, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 5), (10, 5), (4, 5), (6, 9), (2, 10)] [(0, 5), (5, 6), (6, 9), (9, 3), (3, 0)] [(7, 2), (2, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 5), (10, 5), (4, 5), (6, 10)] [(0, 1), (1, 2), (2, 9), (9, 4), (4, 0)] [(7, 8), (8, 3), (3, 5), (5, 6), (6, 10), (10, 5)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 5), (10, 5), (4, 6)] [(0, 1), (1, 5), (5, 1)] [(7, 2), (2, 3), (3, 4), (4, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 5), (10, 5), (4, 7)] [(0, 1), (1, 5), (5, 1)] [(7, 2), (2, 3), (3, 4), (4, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 5), (10, 5), (4, 8)] [(0, 1), (1, 5), (5, 1)] [(7, 2), (2, 3), (3, 4), (4, 8), (8, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 5), (10, 5), (4, 9)] [(0, 1), (1, 5), (5, 1)] [(7, 2), (2, 3), (3, 4), (4, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 5), (10, 6)] [(0, 1), (1, 5), (5, 1)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 5), (10, 7)] [(0, 1), (1, 5), (5, 1)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 5), (10, 8)] [(0, 1), (1, 5), (5, 1)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 8), (8, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 5), (10, 9)] [(0, 1), (1, 5), (5, 1)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        obtain ⟨w5, hw5, hlt5, hne5, hna5, hnb5⟩ := exists_extra (M.getD 5 []) 5 1 6 (hM 5 (by decide)).2.1 (hM 5 (by decide)).2.2
        have hcs5 : w5 = 0 ∨ w5 = 2 ∨ w5 = 3 ∨ w5 = 4 ∨ w5 = 7 ∨ w5 = 8 ∨ w5 = 9 ∨ w5 = 10 := by omega
        rcases hcs5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        ·
          exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 6), (5, 0)] [(0, 5), (5, 0)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 6), (5, 2)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 3), (3, 5), (5, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 6), (5, 3)] [(0, 5), (5, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          obtain ⟨w9, hw9, hlt9, hne9, hna9, hnb9⟩ := exists_extra (M.getD 9 []) 9 3 4 (hM 9 (by decide)).2.1 (hM 9 (by decide)).2.2
          have hcs9 : w9 = 0 ∨ w9 = 1 ∨ w9 = 2 ∨ w9 = 5 ∨ w9 = 6 ∨ w9 = 7 ∨ w9 = 8 ∨ w9 = 10 := by omega
          rcases hcs9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          ·
            exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 6), (5, 4), (9, 0)] [(0, 5), (5, 6), (6, 2), (2, 9), (9, 0)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 6), (5, 4), (9, 1)] [(0, 5), (5, 4), (4, 0)] [(7, 2), (2, 9), (9, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 6), (5, 4), (9, 2)] [(0, 5), (5, 4), (4, 0)] [(7, 2), (2, 9), (9, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 6), (5, 4), (9, 5)] [(0, 5), (5, 6), (6, 2), (2, 9), (9, 5)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 6), (5, 4), (9, 6)] [(0, 5), (5, 4), (4, 0)] [(7, 2), (2, 9), (9, 6), (6, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 6), (5, 4), (9, 7)] [(0, 5), (5, 4), (4, 0)] [(7, 2), (2, 9), (9, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 6), (5, 4), (9, 8)] [(0, 5), (5, 4), (4, 0)] [(7, 2), (2, 9), (9, 8), (8, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 6), (5, 4), (9, 10)] [(0, 5), (5, 4), (4, 0)] [(7, 2), (2, 9), (9, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 6), (5, 7)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 3), (3, 5), (5, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 6), (5, 8)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 3), (3, 5), (5, 8), (8, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 6), (5, 9)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 3), (3, 5), (5, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          obtain ⟨w4, hw4, hlt4, hne4, hna4, hnb4⟩ := exists_extra (M.getD 4 []) 4 0 10 (hM 4 (by decide)).2.1 (hM 4 (by decide)).2.2
          have hcs4 : w4 = 1 ∨ w4 = 2 ∨ w4 = 3 ∨ w4 = 5 ∨ w4 = 6 ∨ w4 = 7 ∨ w4 = 8 ∨ w4 = 9 := by omega
          rcases hcs4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          ·
            exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 6), (5, 10), (4, 1)] [(0, 5), (5, 10), (10, 0)] [(7, 2), (2, 3), (3, 4), (4, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 6), (5, 10), (4, 2)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 3), (3, 4), (4, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 6), (5, 10), (4, 3)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 3), (3, 4), (4, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            obtain ⟨w9, hw9, hlt9, hne9, hna9, hnb9⟩ := exists_extra (M.getD 9 []) 9 3 4 (hM 9 (by decide)).2.1 (hM 9 (by decide)).2.2
            have hcs9 : w9 = 0 ∨ w9 = 1 ∨ w9 = 2 ∨ w9 = 5 ∨ w9 = 6 ∨ w9 = 7 ∨ w9 = 8 ∨ w9 = 10 := by omega
            rcases hcs9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            ·
              exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 6), (5, 10), (4, 5), (9, 0)] [(0, 5), (5, 6), (6, 2), (2, 9), (9, 0)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 6), (5, 10), (4, 5), (9, 1)] [(0, 5), (5, 10), (10, 0)] [(7, 2), (2, 9), (9, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 6), (5, 10), (4, 5), (9, 2)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 9), (9, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 6), (5, 10), (4, 5), (9, 5)] [(0, 5), (5, 6), (6, 2), (2, 9), (9, 5)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 6), (5, 10), (4, 5), (9, 6)] [(0, 5), (5, 6), (6, 2), (2, 9), (9, 6)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 6), (5, 10), (4, 5), (9, 7)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 9), (9, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 6), (5, 10), (4, 5), (9, 8)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 9), (9, 8), (8, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              obtain ⟨w10, hw10, hlt10, hne10, hna10, hnb10⟩ := exists_extra (M.getD 10 []) 10 0 1 (hM 10 (by decide)).2.1 (hM 10 (by decide)).2.2
              have hcs10 : w10 = 2 ∨ w10 = 3 ∨ w10 = 4 ∨ w10 = 5 ∨ w10 = 6 ∨ w10 = 7 ∨ w10 = 8 ∨ w10 = 9 := by omega
              rcases hcs10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              ·
                exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 6), (5, 10), (4, 5), (9, 10), (10, 2)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 6), (5, 10), (4, 5), (9, 10), (10, 3)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 6), (5, 10), (4, 5), (9, 10), (10, 4)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 4)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 6), (5, 10), (4, 5), (9, 10), (10, 5)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 5), (5, 10)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                obtain ⟨w6, hw6, hlt6, hne6, hna6, hnb6⟩ := exists_extra (M.getD 6 []) 6 1 2 (hM 6 (by decide)).2.1 (hM 6 (by decide)).2.2
                have hcs6 : w6 = 0 ∨ w6 = 3 ∨ w6 = 4 ∨ w6 = 5 ∨ w6 = 7 ∨ w6 = 8 ∨ w6 = 9 ∨ w6 = 10 := by omega
                rcases hcs6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                ·
                  exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 6), (5, 10), (4, 5), (9, 10), (10, 6), (6, 0)] [(0, 5), (5, 6), (6, 0)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                ·
                  exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 6), (5, 10), (4, 5), (9, 10), (10, 6), (6, 3)] [(0, 5), (5, 6), (6, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                ·
                  exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 6), (5, 10), (4, 5), (9, 10), (10, 6), (6, 4)] [(0, 5), (5, 6), (6, 4), (4, 0)] [(7, 2), (2, 9), (9, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                ·
                  exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 6), (5, 10), (4, 5), (9, 10), (10, 6), (6, 5)] [(0, 5), (5, 6), (6, 5)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                ·
                  exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 6), (5, 10), (4, 5), (9, 10), (10, 6), (6, 7)] [(0, 1), (1, 2), (2, 9), (9, 4), (4, 0)] [(7, 8), (8, 3), (3, 5), (5, 6), (6, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                ·
                  exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 6), (5, 10), (4, 5), (9, 10), (10, 6), (6, 8)] [(0, 5), (5, 6), (6, 8), (8, 0)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                ·
                  obtain ⟨w2, hw2, hlt2, hne2, hna2, hnb2⟩ := exists_extra (M.getD 2 []) 2 3 9 (hM 2 (by decide)).2.1 (hM 2 (by decide)).2.2
                  have hcs2 : w2 = 0 ∨ w2 = 1 ∨ w2 = 4 ∨ w2 = 5 ∨ w2 = 6 ∨ w2 = 7 ∨ w2 = 8 ∨ w2 = 10 := by omega
                  rcases hcs2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  ·
                    exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 6), (5, 10), (4, 5), (9, 10), (10, 6), (6, 9), (2, 0)] [(0, 1), (1, 2), (2, 0)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 6), (6, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                  ·
                    exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 6), (5, 10), (4, 5), (9, 10), (10, 6), (6, 9), (2, 1)] [(0, 1), (1, 2), (2, 1)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 6), (6, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                  ·
                    exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 6), (5, 10), (4, 5), (9, 10), (10, 6), (6, 9), (2, 4)] [(0, 1), (1, 2), (2, 4), (4, 0)] [(7, 8), (8, 3), (3, 5), (5, 6), (6, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                  ·
                    exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 6), (5, 10), (4, 5), (9, 10), (10, 6), (6, 9), (2, 5)] [(0, 1), (1, 2), (2, 5), (5, 1)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 6), (6, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                  ·
                    exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 6), (5, 10), (4, 5), (9, 10), (10, 6), (6, 9), (2, 6)] [(0, 5), (5, 6), (6, 2), (2, 6)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                  ·
                    exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 6), (5, 10), (4, 5), (9, 10), (10, 6), (6, 9), (2, 7)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                  ·
                    exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 6), (5, 10), (4, 5), (9, 10), (10, 6), (6, 9), (2, 8)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 8), (8, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                  ·
                    exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 6), (5, 10), (4, 5), (9, 10), (10, 6), (6, 9), (2, 10)] [(0, 5), (5, 6), (6, 9), (9, 3), (3, 0)] [(7, 2), (2, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                ·
                  exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 6), (5, 10), (4, 5), (9, 10), (10, 6), (6, 10)] [(0, 1), (1, 2), (2, 9), (9, 4), (4, 0)] [(7, 8), (8, 3), (3, 5), (5, 6), (6, 10), (10, 6)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 6), (5, 10), (4, 5), (9, 10), (10, 7)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 6), (5, 10), (4, 5), (9, 10), (10, 8)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 8), (8, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 6), (5, 10), (4, 5), (9, 10), (10, 9)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 6), (5, 10), (4, 6)] [(0, 5), (5, 10), (10, 0)] [(7, 2), (2, 3), (3, 4), (4, 6), (6, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 6), (5, 10), (4, 7)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 3), (3, 4), (4, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 6), (5, 10), (4, 8)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 3), (3, 4), (4, 8), (8, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 6), (5, 10), (4, 9)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 3), (3, 4), (4, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 8)] [(0, 1), (1, 8), (8, 0)] [(7, 2), (2, 3), (3, 5), (5, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 9)] [(0, 1), (1, 9), (9, 4), (4, 0)] [(7, 2), (2, 3), (3, 5), (5, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        exact win_of_checkWitness M [(8, 0), (3, 5), (0, 7), (1, 10)] [(0, 1), (1, 10), (10, 0)] [(7, 2), (2, 3), (3, 5), (5, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
    ·
      exact win_of_checkWitness M [(8, 0), (3, 5), (0, 8)] [(0, 8), (8, 0)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    ·
      exact win_of_checkWitness M [(8, 0), (3, 5), (0, 9)] [(0, 9), (9, 4), (4, 0)] [(7, 2), (2, 3), (3, 5), (5, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    ·
      exact win_of_checkWitness M [(8, 0), (3, 5), (0, 10)] [(0, 10), (10, 0)] [(7, 2), (2, 3), (3, 5), (5, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
  ·
    obtain ⟨w5, hw5, hlt5, hne5, hna5, hnb5⟩ := exists_extra (M.getD 5 []) 5 1 6 (hM 5 (by decide)).2.1 (hM 5 (by decide)).2.2
    have hcs5 : w5 = 0 ∨ w5 = 2 ∨ w5 = 3 ∨ w5 = 4 ∨ w5 = 7 ∨ w5 = 8 ∨ w5 = 9 ∨ w5 = 10 := by omega
    rcases hcs5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      exact win_of_checkWitness M [(8, 0), (3, 6), (5, 0)] [(0, 5), (5, 0)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    ·
      exact win_of_checkWitness M [(8, 0), (3, 6), (5, 2)] [(0, 5), (5, 2), (2, 9), (9, 4), (4, 0)] [(7, 8), (8, 3), (3, 6), (6, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    ·
      exact win_of_checkWitness M [(8, 0), (3, 6), (5, 3)] [(0, 5), (5, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    ·
      exact win_of_checkWitness M [(8, 0), (3, 6), (5, 4)] [(0, 5), (5, 4), (4, 0)] [(7, 2), (2, 3), (3, 6), (6, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    ·
      obtain ⟨w0, hw0, hlt0, hne0, hna0, hnb0⟩ := exists_extra (M.getD 0 []) 0 1 5 (hM 0 (by decide)).2.1 (hM 0 (by decide)).2.2
      have hcs0 : w0 = 2 ∨ w0 = 3 ∨ w0 = 4 ∨ w0 = 6 ∨ w0 = 7 ∨ w0 = 8 ∨ w0 = 9 ∨ w0 = 10 := by omega
      rcases hcs0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      ·
        exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 2)] [(0, 2), (2, 9), (9, 4), (4, 0)] [(7, 8), (8, 3), (3, 6), (6, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 3)] [(0, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 4)] [(0, 4), (4, 0)] [(7, 2), (2, 3), (3, 6), (6, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        obtain ⟨w1, hw1, hlt1, hne1, hna1, hnb1⟩ := exists_extra (M.getD 1 []) 1 2 7 (hM 1 (by decide)).2.1 (hM 1 (by decide)).2.2
        have hcs1 : w1 = 0 ∨ w1 = 3 ∨ w1 = 4 ∨ w1 = 5 ∨ w1 = 6 ∨ w1 = 8 ∨ w1 = 9 ∨ w1 = 10 := by omega
        rcases hcs1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        ·
          exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 0)] [(0, 1), (1, 0)] [(7, 2), (2, 3), (3, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          obtain ⟨w10, hw10, hlt10, hne10, hna10, hnb10⟩ := exists_extra (M.getD 10 []) 10 0 1 (hM 10 (by decide)).2.1 (hM 10 (by decide)).2.2
          have hcs10 : w10 = 2 ∨ w10 = 3 ∨ w10 = 4 ∨ w10 = 5 ∨ w10 = 6 ∨ w10 = 7 ∨ w10 = 8 ∨ w10 = 9 := by omega
          rcases hcs10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          ·
            exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 3), (10, 2)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            obtain ⟨w9, hw9, hlt9, hne9, hna9, hnb9⟩ := exists_extra (M.getD 9 []) 9 3 4 (hM 9 (by decide)).2.1 (hM 9 (by decide)).2.2
            have hcs9 : w9 = 0 ∨ w9 = 1 ∨ w9 = 2 ∨ w9 = 5 ∨ w9 = 6 ∨ w9 = 7 ∨ w9 = 8 ∨ w9 = 10 := by omega
            rcases hcs9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            ·
              exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 3), (10, 3), (9, 0)] [(0, 1), (1, 2), (2, 9), (9, 0)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 3), (10, 3), (9, 1)] [(0, 1), (1, 2), (2, 9), (9, 1)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 3), (10, 3), (9, 2)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 3), (10, 3), (9, 5)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 5), (5, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 3), (10, 3), (9, 6)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 3), (10, 3), (9, 7)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 3), (10, 3), (9, 8)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 8), (8, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              obtain ⟨w4, hw4, hlt4, hne4, hna4, hnb4⟩ := exists_extra (M.getD 4 []) 4 0 10 (hM 4 (by decide)).2.1 (hM 4 (by decide)).2.2
              have hcs4 : w4 = 1 ∨ w4 = 2 ∨ w4 = 3 ∨ w4 = 5 ∨ w4 = 6 ∨ w4 = 7 ∨ w4 = 8 ∨ w4 = 9 := by omega
              rcases hcs4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              ·
                exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 3), (10, 3), (9, 10), (4, 1)] [(0, 6), (6, 2), (2, 9), (9, 10), (10, 0)] [(7, 8), (8, 3), (3, 4), (4, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 3), (10, 3), (9, 10), (4, 2)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 3), (10, 3), (9, 10), (4, 3)] [(0, 1), (1, 2), (2, 9), (9, 10), (10, 0)] [(7, 8), (8, 3), (3, 4), (4, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 3), (10, 3), (9, 10), (4, 5)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 5), (5, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 3), (10, 3), (9, 10), (4, 6)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 3), (10, 3), (9, 10), (4, 7)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 3), (10, 3), (9, 10), (4, 8)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 8), (8, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 3), (10, 3), (9, 10), (4, 9)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 9)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 3), (10, 4)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 4)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 3), (10, 5)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 5), (5, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 3), (10, 6)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 3), (10, 7)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 3), (10, 8)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 8), (8, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 3), (10, 9)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 9)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 4)] [(0, 1), (1, 4), (4, 0)] [(7, 2), (2, 3), (3, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 5)] [(0, 1), (1, 5), (5, 1)] [(7, 2), (2, 3), (3, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          obtain ⟨w10, hw10, hlt10, hne10, hna10, hnb10⟩ := exists_extra (M.getD 10 []) 10 0 1 (hM 10 (by decide)).2.1 (hM 10 (by decide)).2.2
          have hcs10 : w10 = 2 ∨ w10 = 3 ∨ w10 = 4 ∨ w10 = 5 ∨ w10 = 6 ∨ w10 = 7 ∨ w10 = 8 ∨ w10 = 9 := by omega
          rcases hcs10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          ·
            exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 6), (10, 2)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 6), (10, 3)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 6), (10, 4)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 4)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 6), (10, 5)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 5), (5, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            obtain ⟨w4, hw4, hlt4, hne4, hna4, hnb4⟩ := exists_extra (M.getD 4 []) 4 0 10 (hM 4 (by decide)).2.1 (hM 4 (by decide)).2.2
            have hcs4 : w4 = 1 ∨ w4 = 2 ∨ w4 = 3 ∨ w4 = 5 ∨ w4 = 6 ∨ w4 = 7 ∨ w4 = 8 ∨ w4 = 9 := by omega
            rcases hcs4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            ·
              obtain ⟨w9, hw9, hlt9, hne9, hna9, hnb9⟩ := exists_extra (M.getD 9 []) 9 3 4 (hM 9 (by decide)).2.1 (hM 9 (by decide)).2.2
              have hcs9 : w9 = 0 ∨ w9 = 1 ∨ w9 = 2 ∨ w9 = 5 ∨ w9 = 6 ∨ w9 = 7 ∨ w9 = 8 ∨ w9 = 10 := by omega
              rcases hcs9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              ·
                exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 6), (10, 6), (4, 1), (9, 0)] [(0, 6), (6, 2), (2, 9), (9, 0)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                obtain ⟨w6, hw6, hlt6, hne6, hna6, hnb6⟩ := exists_extra (M.getD 6 []) 6 1 2 (hM 6 (by decide)).2.1 (hM 6 (by decide)).2.2
                have hcs6 : w6 = 0 ∨ w6 = 3 ∨ w6 = 4 ∨ w6 = 5 ∨ w6 = 7 ∨ w6 = 8 ∨ w6 = 9 ∨ w6 = 10 := by omega
                rcases hcs6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                ·
                  exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 6), (10, 6), (4, 1), (9, 1), (6, 0)] [(0, 6), (6, 0)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                ·
                  exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 6), (10, 6), (4, 1), (9, 1), (6, 3)] [(0, 6), (6, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                ·
                  exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 6), (10, 6), (4, 1), (9, 1), (6, 4)] [(0, 6), (6, 4), (4, 0)] [(7, 2), (2, 9), (9, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                ·
                  exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 6), (10, 6), (4, 1), (9, 1), (6, 5)] [(0, 5), (5, 6), (6, 5)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                ·
                  exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 6), (10, 6), (4, 1), (9, 1), (6, 7)] [(0, 1), (1, 2), (2, 9), (9, 1)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 6), (6, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                ·
                  exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 6), (10, 6), (4, 1), (9, 1), (6, 8)] [(0, 6), (6, 8), (8, 0)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                ·
                  obtain ⟨w2, hw2, hlt2, hne2, hna2, hnb2⟩ := exists_extra (M.getD 2 []) 2 3 9 (hM 2 (by decide)).2.1 (hM 2 (by decide)).2.2
                  have hcs2 : w2 = 0 ∨ w2 = 1 ∨ w2 = 4 ∨ w2 = 5 ∨ w2 = 6 ∨ w2 = 7 ∨ w2 = 8 ∨ w2 = 10 := by omega
                  rcases hcs2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  ·
                    exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 6), (10, 6), (4, 1), (9, 1), (6, 9), (2, 0)] [(0, 1), (1, 2), (2, 0)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 6), (6, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                  ·
                    exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 6), (10, 6), (4, 1), (9, 1), (6, 9), (2, 1)] [(0, 1), (1, 2), (2, 1)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 6), (6, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                  ·
                    exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 6), (10, 6), (4, 1), (9, 1), (6, 9), (2, 4)] [(0, 1), (1, 2), (2, 4), (4, 0)] [(7, 8), (8, 3), (3, 6), (6, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                  ·
                    exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 6), (10, 6), (4, 1), (9, 1), (6, 9), (2, 5)] [(0, 1), (1, 2), (2, 5), (5, 1)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 6), (6, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                  ·
                    exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 6), (10, 6), (4, 1), (9, 1), (6, 9), (2, 6)] [(0, 6), (6, 2), (2, 6)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                  ·
                    exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 6), (10, 6), (4, 1), (9, 1), (6, 9), (2, 7)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                  ·
                    exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 6), (10, 6), (4, 1), (9, 1), (6, 9), (2, 8)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 8), (8, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                  ·
                    exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 6), (10, 6), (4, 1), (9, 1), (6, 9), (2, 10)] [(0, 6), (6, 9), (9, 3), (3, 0)] [(7, 2), (2, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                ·
                  exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 6), (10, 6), (4, 1), (9, 1), (6, 10)] [(0, 1), (1, 2), (2, 9), (9, 1)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 6), (6, 10)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 6), (10, 6), (4, 1), (9, 2)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 9), (9, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 6), (10, 6), (4, 1), (9, 5)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 9), (9, 5), (5, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 6), (10, 6), (4, 1), (9, 6)] [(0, 6), (6, 2), (2, 9), (9, 6)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 6), (10, 6), (4, 1), (9, 7)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 9), (9, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 6), (10, 6), (4, 1), (9, 8)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 9), (9, 8), (8, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 6), (10, 6), (4, 1), (9, 10)] [(0, 6), (6, 2), (2, 9), (9, 10), (10, 0)] [(7, 8), (8, 3), (3, 4), (4, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 6), (10, 6), (4, 2)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 3), (3, 4), (4, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 6), (10, 6), (4, 3)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 3), (3, 4), (4, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 6), (10, 6), (4, 5)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 3), (3, 4), (4, 5), (5, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              obtain ⟨w6, hw6, hlt6, hne6, hna6, hnb6⟩ := exists_extra (M.getD 6 []) 6 1 2 (hM 6 (by decide)).2.1 (hM 6 (by decide)).2.2
              have hcs6 : w6 = 0 ∨ w6 = 3 ∨ w6 = 4 ∨ w6 = 5 ∨ w6 = 7 ∨ w6 = 8 ∨ w6 = 9 ∨ w6 = 10 := by omega
              rcases hcs6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              ·
                exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 6), (10, 6), (4, 6), (6, 0)] [(0, 6), (6, 0)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 6), (10, 6), (4, 6), (6, 3)] [(0, 6), (6, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                obtain ⟨w9, hw9, hlt9, hne9, hna9, hnb9⟩ := exists_extra (M.getD 9 []) 9 3 4 (hM 9 (by decide)).2.1 (hM 9 (by decide)).2.2
                have hcs9 : w9 = 0 ∨ w9 = 1 ∨ w9 = 2 ∨ w9 = 5 ∨ w9 = 6 ∨ w9 = 7 ∨ w9 = 8 ∨ w9 = 10 := by omega
                rcases hcs9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                ·
                  exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 6), (10, 6), (4, 6), (6, 4), (9, 0)] [(0, 1), (1, 2), (2, 9), (9, 0)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 6), (6, 4)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                ·
                  exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 6), (10, 6), (4, 6), (6, 4), (9, 1)] [(0, 6), (6, 4), (4, 0)] [(7, 2), (2, 9), (9, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                ·
                  exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 6), (10, 6), (4, 6), (6, 4), (9, 2)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 9), (9, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                ·
                  exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 6), (10, 6), (4, 6), (6, 4), (9, 5)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 9), (9, 5), (5, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                ·
                  exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 6), (10, 6), (4, 6), (6, 4), (9, 6)] [(0, 6), (6, 2), (2, 9), (9, 6)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                ·
                  exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 6), (10, 6), (4, 6), (6, 4), (9, 7)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 9), (9, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                ·
                  exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 6), (10, 6), (4, 6), (6, 4), (9, 8)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 9), (9, 8), (8, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                ·
                  exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 6), (10, 6), (4, 6), (6, 4), (9, 10)] [(0, 6), (6, 4), (4, 0)] [(7, 2), (2, 9), (9, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 6), (10, 6), (4, 6), (6, 5)] [(0, 5), (5, 6), (6, 5)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 6), (10, 6), (4, 6), (6, 7)] [(0, 1), (1, 2), (2, 9), (9, 4), (4, 0)] [(7, 8), (8, 3), (3, 6), (6, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 6), (10, 6), (4, 6), (6, 8)] [(0, 6), (6, 8), (8, 0)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                obtain ⟨w2, hw2, hlt2, hne2, hna2, hnb2⟩ := exists_extra (M.getD 2 []) 2 3 9 (hM 2 (by decide)).2.1 (hM 2 (by decide)).2.2
                have hcs2 : w2 = 0 ∨ w2 = 1 ∨ w2 = 4 ∨ w2 = 5 ∨ w2 = 6 ∨ w2 = 7 ∨ w2 = 8 ∨ w2 = 10 := by omega
                rcases hcs2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                ·
                  exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 6), (10, 6), (4, 6), (6, 9), (2, 0)] [(0, 1), (1, 2), (2, 0)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 6), (6, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                ·
                  exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 6), (10, 6), (4, 6), (6, 9), (2, 1)] [(0, 1), (1, 2), (2, 1)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 6), (6, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                ·
                  exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 6), (10, 6), (4, 6), (6, 9), (2, 4)] [(0, 1), (1, 2), (2, 4), (4, 0)] [(7, 8), (8, 3), (3, 6), (6, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                ·
                  exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 6), (10, 6), (4, 6), (6, 9), (2, 5)] [(0, 1), (1, 2), (2, 5), (5, 1)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 6), (6, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                ·
                  exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 6), (10, 6), (4, 6), (6, 9), (2, 6)] [(0, 6), (6, 2), (2, 6)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                ·
                  exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 6), (10, 6), (4, 6), (6, 9), (2, 7)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                ·
                  exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 6), (10, 6), (4, 6), (6, 9), (2, 8)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 8), (8, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                ·
                  exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 6), (10, 6), (4, 6), (6, 9), (2, 10)] [(0, 6), (6, 9), (9, 3), (3, 0)] [(7, 2), (2, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 6), (10, 6), (4, 6), (6, 10)] [(0, 1), (1, 2), (2, 9), (9, 4), (4, 0)] [(7, 8), (8, 3), (3, 6), (6, 10), (10, 6)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 6), (10, 6), (4, 7)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 3), (3, 4), (4, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 6), (10, 6), (4, 8)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 3), (3, 4), (4, 8), (8, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 6), (10, 6), (4, 9)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 3), (3, 4), (4, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 6), (10, 7)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 6), (10, 8)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 8), (8, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 6), (10, 9)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 8)] [(0, 1), (1, 8), (8, 0)] [(7, 2), (2, 3), (3, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 9)] [(0, 1), (1, 9), (9, 4), (4, 0)] [(7, 2), (2, 3), (3, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 6), (1, 10)] [(0, 1), (1, 10), (10, 0)] [(7, 2), (2, 3), (3, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        obtain ⟨w1, hw1, hlt1, hne1, hna1, hnb1⟩ := exists_extra (M.getD 1 []) 1 2 7 (hM 1 (by decide)).2.1 (hM 1 (by decide)).2.2
        have hcs1 : w1 = 0 ∨ w1 = 3 ∨ w1 = 4 ∨ w1 = 5 ∨ w1 = 6 ∨ w1 = 8 ∨ w1 = 9 ∨ w1 = 10 := by omega
        rcases hcs1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        ·
          exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 0)] [(0, 1), (1, 0)] [(7, 2), (2, 3), (3, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          obtain ⟨w10, hw10, hlt10, hne10, hna10, hnb10⟩ := exists_extra (M.getD 10 []) 10 0 1 (hM 10 (by decide)).2.1 (hM 10 (by decide)).2.2
          have hcs10 : w10 = 2 ∨ w10 = 3 ∨ w10 = 4 ∨ w10 = 5 ∨ w10 = 6 ∨ w10 = 7 ∨ w10 = 8 ∨ w10 = 9 := by omega
          rcases hcs10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          ·
            exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 3), (10, 2)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            obtain ⟨w9, hw9, hlt9, hne9, hna9, hnb9⟩ := exists_extra (M.getD 9 []) 9 3 4 (hM 9 (by decide)).2.1 (hM 9 (by decide)).2.2
            have hcs9 : w9 = 0 ∨ w9 = 1 ∨ w9 = 2 ∨ w9 = 5 ∨ w9 = 6 ∨ w9 = 7 ∨ w9 = 8 ∨ w9 = 10 := by omega
            rcases hcs9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            ·
              exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 3), (10, 3), (9, 0)] [(0, 1), (1, 2), (2, 9), (9, 0)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 3), (10, 3), (9, 1)] [(0, 1), (1, 2), (2, 9), (9, 1)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 3), (10, 3), (9, 2)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 3), (10, 3), (9, 5)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 5), (5, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 3), (10, 3), (9, 6)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 3), (10, 3), (9, 7)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 3), (10, 3), (9, 8)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 8), (8, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              obtain ⟨w4, hw4, hlt4, hne4, hna4, hnb4⟩ := exists_extra (M.getD 4 []) 4 0 10 (hM 4 (by decide)).2.1 (hM 4 (by decide)).2.2
              have hcs4 : w4 = 1 ∨ w4 = 2 ∨ w4 = 3 ∨ w4 = 5 ∨ w4 = 6 ∨ w4 = 7 ∨ w4 = 8 ∨ w4 = 9 := by omega
              rcases hcs4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              ·
                exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 3), (10, 3), (9, 10), (4, 1)] [(0, 5), (5, 6), (6, 2), (2, 9), (9, 10), (10, 0)] [(7, 8), (8, 3), (3, 4), (4, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 3), (10, 3), (9, 10), (4, 2)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 3), (10, 3), (9, 10), (4, 3)] [(0, 1), (1, 2), (2, 9), (9, 10), (10, 0)] [(7, 8), (8, 3), (3, 4), (4, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 3), (10, 3), (9, 10), (4, 5)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 5), (5, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 3), (10, 3), (9, 10), (4, 6)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 3), (10, 3), (9, 10), (4, 7)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 3), (10, 3), (9, 10), (4, 8)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 8), (8, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 3), (10, 3), (9, 10), (4, 9)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 9)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 3), (10, 4)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 4)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 3), (10, 5)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 5), (5, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 3), (10, 6)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 3), (10, 7)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 3), (10, 8)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 8), (8, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 3), (10, 9)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 9)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 4)] [(0, 1), (1, 4), (4, 0)] [(7, 2), (2, 3), (3, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 5)] [(0, 1), (1, 5), (5, 1)] [(7, 2), (2, 3), (3, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          obtain ⟨w10, hw10, hlt10, hne10, hna10, hnb10⟩ := exists_extra (M.getD 10 []) 10 0 1 (hM 10 (by decide)).2.1 (hM 10 (by decide)).2.2
          have hcs10 : w10 = 2 ∨ w10 = 3 ∨ w10 = 4 ∨ w10 = 5 ∨ w10 = 6 ∨ w10 = 7 ∨ w10 = 8 ∨ w10 = 9 := by omega
          rcases hcs10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          ·
            exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 6), (10, 2)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 6), (10, 3)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 6), (10, 4)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 4)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 6), (10, 5)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 5), (5, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            obtain ⟨w4, hw4, hlt4, hne4, hna4, hnb4⟩ := exists_extra (M.getD 4 []) 4 0 10 (hM 4 (by decide)).2.1 (hM 4 (by decide)).2.2
            have hcs4 : w4 = 1 ∨ w4 = 2 ∨ w4 = 3 ∨ w4 = 5 ∨ w4 = 6 ∨ w4 = 7 ∨ w4 = 8 ∨ w4 = 9 := by omega
            rcases hcs4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            ·
              obtain ⟨w9, hw9, hlt9, hne9, hna9, hnb9⟩ := exists_extra (M.getD 9 []) 9 3 4 (hM 9 (by decide)).2.1 (hM 9 (by decide)).2.2
              have hcs9 : w9 = 0 ∨ w9 = 1 ∨ w9 = 2 ∨ w9 = 5 ∨ w9 = 6 ∨ w9 = 7 ∨ w9 = 8 ∨ w9 = 10 := by omega
              rcases hcs9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              ·
                exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 6), (10, 6), (4, 1), (9, 0)] [(0, 5), (5, 6), (6, 2), (2, 9), (9, 0)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                obtain ⟨w6, hw6, hlt6, hne6, hna6, hnb6⟩ := exists_extra (M.getD 6 []) 6 1 2 (hM 6 (by decide)).2.1 (hM 6 (by decide)).2.2
                have hcs6 : w6 = 0 ∨ w6 = 3 ∨ w6 = 4 ∨ w6 = 5 ∨ w6 = 7 ∨ w6 = 8 ∨ w6 = 9 ∨ w6 = 10 := by omega
                rcases hcs6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                ·
                  exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 6), (10, 6), (4, 1), (9, 1), (6, 0)] [(0, 5), (5, 6), (6, 0)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                ·
                  exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 6), (10, 6), (4, 1), (9, 1), (6, 3)] [(0, 5), (5, 6), (6, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                ·
                  exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 6), (10, 6), (4, 1), (9, 1), (6, 4)] [(0, 5), (5, 6), (6, 4), (4, 0)] [(7, 2), (2, 9), (9, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                ·
                  exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 6), (10, 6), (4, 1), (9, 1), (6, 5)] [(0, 5), (5, 6), (6, 5)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                ·
                  exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 6), (10, 6), (4, 1), (9, 1), (6, 7)] [(0, 1), (1, 2), (2, 9), (9, 1)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 6), (6, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                ·
                  exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 6), (10, 6), (4, 1), (9, 1), (6, 8)] [(0, 5), (5, 6), (6, 8), (8, 0)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                ·
                  obtain ⟨w2, hw2, hlt2, hne2, hna2, hnb2⟩ := exists_extra (M.getD 2 []) 2 3 9 (hM 2 (by decide)).2.1 (hM 2 (by decide)).2.2
                  have hcs2 : w2 = 0 ∨ w2 = 1 ∨ w2 = 4 ∨ w2 = 5 ∨ w2 = 6 ∨ w2 = 7 ∨ w2 = 8 ∨ w2 = 10 := by omega
                  rcases hcs2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  ·
                    exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 6), (10, 6), (4, 1), (9, 1), (6, 9), (2, 0)] [(0, 1), (1, 2), (2, 0)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 6), (6, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                  ·
                    exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 6), (10, 6), (4, 1), (9, 1), (6, 9), (2, 1)] [(0, 1), (1, 2), (2, 1)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 6), (6, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                  ·
                    exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 6), (10, 6), (4, 1), (9, 1), (6, 9), (2, 4)] [(0, 1), (1, 2), (2, 4), (4, 0)] [(7, 8), (8, 3), (3, 6), (6, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                  ·
                    exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 6), (10, 6), (4, 1), (9, 1), (6, 9), (2, 5)] [(0, 1), (1, 2), (2, 5), (5, 1)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 6), (6, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                  ·
                    exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 6), (10, 6), (4, 1), (9, 1), (6, 9), (2, 6)] [(0, 5), (5, 6), (6, 2), (2, 6)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                  ·
                    exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 6), (10, 6), (4, 1), (9, 1), (6, 9), (2, 7)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                  ·
                    exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 6), (10, 6), (4, 1), (9, 1), (6, 9), (2, 8)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 8), (8, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                  ·
                    exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 6), (10, 6), (4, 1), (9, 1), (6, 9), (2, 10)] [(0, 5), (5, 6), (6, 9), (9, 3), (3, 0)] [(7, 2), (2, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                ·
                  exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 6), (10, 6), (4, 1), (9, 1), (6, 10)] [(0, 1), (1, 2), (2, 9), (9, 1)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 6), (6, 10)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 6), (10, 6), (4, 1), (9, 2)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 9), (9, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 6), (10, 6), (4, 1), (9, 5)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 9), (9, 5), (5, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 6), (10, 6), (4, 1), (9, 6)] [(0, 5), (5, 6), (6, 2), (2, 9), (9, 6)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 6), (10, 6), (4, 1), (9, 7)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 9), (9, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 6), (10, 6), (4, 1), (9, 8)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 9), (9, 8), (8, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 6), (10, 6), (4, 1), (9, 10)] [(0, 5), (5, 6), (6, 2), (2, 9), (9, 10), (10, 0)] [(7, 8), (8, 3), (3, 4), (4, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 6), (10, 6), (4, 2)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 3), (3, 4), (4, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 6), (10, 6), (4, 3)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 3), (3, 4), (4, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 6), (10, 6), (4, 5)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 3), (3, 4), (4, 5), (5, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              obtain ⟨w6, hw6, hlt6, hne6, hna6, hnb6⟩ := exists_extra (M.getD 6 []) 6 1 2 (hM 6 (by decide)).2.1 (hM 6 (by decide)).2.2
              have hcs6 : w6 = 0 ∨ w6 = 3 ∨ w6 = 4 ∨ w6 = 5 ∨ w6 = 7 ∨ w6 = 8 ∨ w6 = 9 ∨ w6 = 10 := by omega
              rcases hcs6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              ·
                exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 6), (10, 6), (4, 6), (6, 0)] [(0, 5), (5, 6), (6, 0)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 6), (10, 6), (4, 6), (6, 3)] [(0, 5), (5, 6), (6, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                obtain ⟨w9, hw9, hlt9, hne9, hna9, hnb9⟩ := exists_extra (M.getD 9 []) 9 3 4 (hM 9 (by decide)).2.1 (hM 9 (by decide)).2.2
                have hcs9 : w9 = 0 ∨ w9 = 1 ∨ w9 = 2 ∨ w9 = 5 ∨ w9 = 6 ∨ w9 = 7 ∨ w9 = 8 ∨ w9 = 10 := by omega
                rcases hcs9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                ·
                  exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 6), (10, 6), (4, 6), (6, 4), (9, 0)] [(0, 1), (1, 2), (2, 9), (9, 0)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 6), (6, 4)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                ·
                  exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 6), (10, 6), (4, 6), (6, 4), (9, 1)] [(0, 5), (5, 6), (6, 4), (4, 0)] [(7, 2), (2, 9), (9, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                ·
                  exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 6), (10, 6), (4, 6), (6, 4), (9, 2)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 9), (9, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                ·
                  exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 6), (10, 6), (4, 6), (6, 4), (9, 5)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 9), (9, 5), (5, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                ·
                  exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 6), (10, 6), (4, 6), (6, 4), (9, 6)] [(0, 5), (5, 6), (6, 2), (2, 9), (9, 6)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                ·
                  exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 6), (10, 6), (4, 6), (6, 4), (9, 7)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 9), (9, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                ·
                  exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 6), (10, 6), (4, 6), (6, 4), (9, 8)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 9), (9, 8), (8, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                ·
                  exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 6), (10, 6), (4, 6), (6, 4), (9, 10)] [(0, 5), (5, 6), (6, 4), (4, 0)] [(7, 2), (2, 9), (9, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 6), (10, 6), (4, 6), (6, 5)] [(0, 5), (5, 6), (6, 5)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 6), (10, 6), (4, 6), (6, 7)] [(0, 1), (1, 2), (2, 9), (9, 4), (4, 0)] [(7, 8), (8, 3), (3, 6), (6, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 6), (10, 6), (4, 6), (6, 8)] [(0, 5), (5, 6), (6, 8), (8, 0)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                obtain ⟨w2, hw2, hlt2, hne2, hna2, hnb2⟩ := exists_extra (M.getD 2 []) 2 3 9 (hM 2 (by decide)).2.1 (hM 2 (by decide)).2.2
                have hcs2 : w2 = 0 ∨ w2 = 1 ∨ w2 = 4 ∨ w2 = 5 ∨ w2 = 6 ∨ w2 = 7 ∨ w2 = 8 ∨ w2 = 10 := by omega
                rcases hcs2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                ·
                  exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 6), (10, 6), (4, 6), (6, 9), (2, 0)] [(0, 1), (1, 2), (2, 0)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 6), (6, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                ·
                  exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 6), (10, 6), (4, 6), (6, 9), (2, 1)] [(0, 1), (1, 2), (2, 1)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 6), (6, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                ·
                  exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 6), (10, 6), (4, 6), (6, 9), (2, 4)] [(0, 1), (1, 2), (2, 4), (4, 0)] [(7, 8), (8, 3), (3, 6), (6, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                ·
                  exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 6), (10, 6), (4, 6), (6, 9), (2, 5)] [(0, 1), (1, 2), (2, 5), (5, 1)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 6), (6, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                ·
                  exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 6), (10, 6), (4, 6), (6, 9), (2, 6)] [(0, 5), (5, 6), (6, 2), (2, 6)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                ·
                  exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 6), (10, 6), (4, 6), (6, 9), (2, 7)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                ·
                  exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 6), (10, 6), (4, 6), (6, 9), (2, 8)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 8), (8, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
                ·
                  exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 6), (10, 6), (4, 6), (6, 9), (2, 10)] [(0, 5), (5, 6), (6, 9), (9, 3), (3, 0)] [(7, 2), (2, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 6), (10, 6), (4, 6), (6, 10)] [(0, 1), (1, 2), (2, 9), (9, 4), (4, 0)] [(7, 8), (8, 3), (3, 6), (6, 10), (10, 6)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 6), (10, 6), (4, 7)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 3), (3, 4), (4, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 6), (10, 6), (4, 8)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 3), (3, 4), (4, 8), (8, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 6), (10, 6), (4, 9)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 3), (3, 4), (4, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 6), (10, 7)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 6), (10, 8)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 8), (8, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 6), (10, 9)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 8)] [(0, 1), (1, 8), (8, 0)] [(7, 2), (2, 3), (3, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 9)] [(0, 1), (1, 9), (9, 4), (4, 0)] [(7, 2), (2, 3), (3, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 7), (1, 10)] [(0, 1), (1, 10), (10, 0)] [(7, 2), (2, 3), (3, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 8)] [(0, 8), (8, 0)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 9)] [(0, 9), (9, 4), (4, 0)] [(7, 2), (2, 3), (3, 6), (6, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        exact win_of_checkWitness M [(8, 0), (3, 6), (5, 7), (0, 10)] [(0, 10), (10, 0)] [(7, 2), (2, 3), (3, 6), (6, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
    ·
      exact win_of_checkWitness M [(8, 0), (3, 6), (5, 8)] [(0, 5), (5, 8), (8, 0)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    ·
      exact win_of_checkWitness M [(8, 0), (3, 6), (5, 9)] [(0, 5), (5, 9), (9, 4), (4, 0)] [(7, 2), (2, 3), (3, 6), (6, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    ·
      exact win_of_checkWitness M [(8, 0), (3, 6), (5, 10)] [(0, 5), (5, 10), (10, 0)] [(7, 2), (2, 3), (3, 6), (6, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
  ·
    exact win_of_checkWitness M [(8, 0), (3, 7)] [(0, 1), (1, 2), (2, 9), (9, 4), (4, 0)] [(7, 8), (8, 3), (3, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  ·
    exact win_of_checkWitness M [(8, 0), (3, 8)] [(0, 1), (1, 2), (2, 9), (9, 4), (4, 0)] [(7, 8), (8, 3), (3, 8)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  ·
    obtain ⟨w1, hw1, hlt1, hne1, hna1, hnb1⟩ := exists_extra (M.getD 1 []) 1 2 7 (hM 1 (by decide)).2.1 (hM 1 (by decide)).2.2
    have hcs1 : w1 = 0 ∨ w1 = 3 ∨ w1 = 4 ∨ w1 = 5 ∨ w1 = 6 ∨ w1 = 8 ∨ w1 = 9 ∨ w1 = 10 := by omega
    rcases hcs1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      exact win_of_checkWitness M [(8, 0), (3, 9), (1, 0)] [(0, 1), (1, 0)] [(7, 2), (2, 3), (3, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    ·
      obtain ⟨w2, hw2, hlt2, hne2, hna2, hnb2⟩ := exists_extra (M.getD 2 []) 2 3 9 (hM 2 (by decide)).2.1 (hM 2 (by decide)).2.2
      have hcs2 : w2 = 0 ∨ w2 = 1 ∨ w2 = 4 ∨ w2 = 5 ∨ w2 = 6 ∨ w2 = 7 ∨ w2 = 8 ∨ w2 = 10 := by omega
      rcases hcs2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      ·
        exact win_of_checkWitness M [(8, 0), (3, 9), (1, 3), (2, 0)] [(0, 1), (1, 2), (2, 0)] [(7, 8), (8, 3), (3, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        exact win_of_checkWitness M [(8, 0), (3, 9), (1, 3), (2, 1)] [(0, 1), (1, 2), (2, 1)] [(7, 8), (8, 3), (3, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        exact win_of_checkWitness M [(8, 0), (3, 9), (1, 3), (2, 4)] [(0, 1), (1, 2), (2, 4), (4, 0)] [(7, 8), (8, 3), (3, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        exact win_of_checkWitness M [(8, 0), (3, 9), (1, 3), (2, 5)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 5), (5, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        exact win_of_checkWitness M [(8, 0), (3, 9), (1, 3), (2, 6)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        exact win_of_checkWitness M [(8, 0), (3, 9), (1, 3), (2, 7)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        exact win_of_checkWitness M [(8, 0), (3, 9), (1, 3), (2, 8)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 8), (8, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        exact win_of_checkWitness M [(8, 0), (3, 9), (1, 3), (2, 10)] [(0, 1), (1, 2), (2, 10), (10, 0)] [(7, 8), (8, 3), (3, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
    ·
      exact win_of_checkWitness M [(8, 0), (3, 9), (1, 4)] [(0, 1), (1, 4), (4, 0)] [(7, 2), (2, 3), (3, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    ·
      exact win_of_checkWitness M [(8, 0), (3, 9), (1, 5)] [(0, 1), (1, 5), (5, 1)] [(7, 2), (2, 3), (3, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    ·
      exact win_of_checkWitness M [(8, 0), (3, 9), (1, 6)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 3), (3, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    ·
      exact win_of_checkWitness M [(8, 0), (3, 9), (1, 8)] [(0, 1), (1, 8), (8, 0)] [(7, 2), (2, 3), (3, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    ·
      obtain ⟨w2, hw2, hlt2, hne2, hna2, hnb2⟩ := exists_extra (M.getD 2 []) 2 3 9 (hM 2 (by decide)).2.1 (hM 2 (by decide)).2.2
      have hcs2 : w2 = 0 ∨ w2 = 1 ∨ w2 = 4 ∨ w2 = 5 ∨ w2 = 6 ∨ w2 = 7 ∨ w2 = 8 ∨ w2 = 10 := by omega
      rcases hcs2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      ·
        exact win_of_checkWitness M [(8, 0), (3, 9), (1, 9), (2, 0)] [(0, 1), (1, 2), (2, 0)] [(7, 8), (8, 3), (3, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        exact win_of_checkWitness M [(8, 0), (3, 9), (1, 9), (2, 1)] [(0, 1), (1, 2), (2, 1)] [(7, 8), (8, 3), (3, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        exact win_of_checkWitness M [(8, 0), (3, 9), (1, 9), (2, 4)] [(0, 1), (1, 2), (2, 4), (4, 0)] [(7, 8), (8, 3), (3, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        exact win_of_checkWitness M [(8, 0), (3, 9), (1, 9), (2, 5)] [(0, 1), (1, 2), (2, 5), (5, 1)] [(7, 8), (8, 3), (3, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        exact win_of_checkWitness M [(8, 0), (3, 9), (1, 9), (2, 6)] [(0, 1), (1, 2), (2, 6), (6, 1)] [(7, 8), (8, 3), (3, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        exact win_of_checkWitness M [(8, 0), (3, 9), (1, 9), (2, 7)] [(0, 1), (1, 9), (9, 3), (3, 0)] [(7, 2), (2, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        exact win_of_checkWitness M [(8, 0), (3, 9), (1, 9), (2, 8)] [(0, 1), (1, 9), (9, 3), (3, 0)] [(7, 2), (2, 8), (8, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        exact win_of_checkWitness M [(8, 0), (3, 9), (1, 9), (2, 10)] [(0, 1), (1, 2), (2, 10), (10, 0)] [(7, 8), (8, 3), (3, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
    ·
      exact win_of_checkWitness M [(8, 0), (3, 9), (1, 10)] [(0, 1), (1, 10), (10, 0)] [(7, 2), (2, 3), (3, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
  ·
    exact win_of_checkWitness M [(8, 0), (3, 10)] [(0, 5), (5, 6), (6, 2), (2, 9), (9, 4), (4, 0)] [(7, 8), (8, 3), (3, 10), (10, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)

lemma branch_8_5 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 11 → (∀ w ∈ baseN.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (hw8 : 5 ∈ M.getD 8 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 7 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  have hN : ∀ v : ℕ, v < 11 → ∀ w ∈ baseN.getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  obtain ⟨w0, hw0, hlt0, hne0, hna0, hnb0⟩ := exists_extra (M.getD 0 []) 0 1 5 (hM 0 (by decide)).2.1 (hM 0 (by decide)).2.2
  have hcs0 : w0 = 2 ∨ w0 = 3 ∨ w0 = 4 ∨ w0 = 6 ∨ w0 = 7 ∨ w0 = 8 ∨ w0 = 9 ∨ w0 = 10 := by omega
  rcases hcs0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  ·
    exact win_of_checkWitness M [(8, 5), (0, 2)] [(0, 2), (2, 3), (3, 0)] [(7, 8), (8, 5), (5, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  ·
    exact win_of_checkWitness M [(8, 5), (0, 3)] [(0, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  ·
    exact win_of_checkWitness M [(8, 5), (0, 4)] [(0, 4), (4, 0)] [(7, 8), (8, 5), (5, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  ·
    exact win_of_checkWitness M [(8, 5), (0, 6)] [(0, 6), (6, 2), (2, 3), (3, 0)] [(7, 8), (8, 5), (5, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  ·
    obtain ⟨w6, hw6, hlt6, hne6, hna6, hnb6⟩ := exists_extra (M.getD 6 []) 6 1 2 (hM 6 (by decide)).2.1 (hM 6 (by decide)).2.2
    have hcs6 : w6 = 0 ∨ w6 = 3 ∨ w6 = 4 ∨ w6 = 5 ∨ w6 = 7 ∨ w6 = 8 ∨ w6 = 9 ∨ w6 = 10 := by omega
    rcases hcs6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      exact win_of_checkWitness M [(8, 5), (0, 7), (6, 0)] [(0, 5), (5, 6), (6, 0)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    ·
      exact win_of_checkWitness M [(8, 5), (0, 7), (6, 3)] [(0, 5), (5, 6), (6, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    ·
      obtain ⟨w9, hw9, hlt9, hne9, hna9, hnb9⟩ := exists_extra (M.getD 9 []) 9 3 4 (hM 9 (by decide)).2.1 (hM 9 (by decide)).2.2
      have hcs9 : w9 = 0 ∨ w9 = 1 ∨ w9 = 2 ∨ w9 = 5 ∨ w9 = 6 ∨ w9 = 7 ∨ w9 = 8 ∨ w9 = 10 := by omega
      rcases hcs9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      ·
        exact win_of_checkWitness M [(8, 5), (0, 7), (6, 4), (9, 0)] [(0, 5), (5, 6), (6, 2), (2, 9), (9, 0)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        exact win_of_checkWitness M [(8, 5), (0, 7), (6, 4), (9, 1)] [(0, 5), (5, 6), (6, 4), (4, 0)] [(7, 2), (2, 9), (9, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        exact win_of_checkWitness M [(8, 5), (0, 7), (6, 4), (9, 2)] [(0, 5), (5, 6), (6, 4), (4, 0)] [(7, 2), (2, 9), (9, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        exact win_of_checkWitness M [(8, 5), (0, 7), (6, 4), (9, 5)] [(0, 5), (5, 6), (6, 2), (2, 9), (9, 5)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        exact win_of_checkWitness M [(8, 5), (0, 7), (6, 4), (9, 6)] [(0, 5), (5, 6), (6, 2), (2, 9), (9, 6)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        exact win_of_checkWitness M [(8, 5), (0, 7), (6, 4), (9, 7)] [(0, 5), (5, 6), (6, 4), (4, 0)] [(7, 2), (2, 9), (9, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        exact win_of_checkWitness M [(8, 5), (0, 7), (6, 4), (9, 8)] [(0, 5), (5, 6), (6, 4), (4, 0)] [(7, 2), (2, 9), (9, 8), (8, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        exact win_of_checkWitness M [(8, 5), (0, 7), (6, 4), (9, 10)] [(0, 5), (5, 6), (6, 4), (4, 0)] [(7, 2), (2, 9), (9, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
    ·
      exact win_of_checkWitness M [(8, 5), (0, 7), (6, 5)] [(0, 1), (1, 2), (2, 3), (3, 0)] [(7, 8), (8, 5), (5, 6), (6, 5)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    ·
      exact win_of_checkWitness M [(8, 5), (0, 7), (6, 7)] [(0, 1), (1, 2), (2, 3), (3, 0)] [(7, 8), (8, 5), (5, 6), (6, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    ·
      exact win_of_checkWitness M [(8, 5), (0, 7), (6, 8)] [(0, 1), (1, 2), (2, 3), (3, 0)] [(7, 8), (8, 5), (5, 6), (6, 8)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    ·
      obtain ⟨w2, hw2, hlt2, hne2, hna2, hnb2⟩ := exists_extra (M.getD 2 []) 2 3 9 (hM 2 (by decide)).2.1 (hM 2 (by decide)).2.2
      have hcs2 : w2 = 0 ∨ w2 = 1 ∨ w2 = 4 ∨ w2 = 5 ∨ w2 = 6 ∨ w2 = 7 ∨ w2 = 8 ∨ w2 = 10 := by omega
      rcases hcs2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      ·
        exact win_of_checkWitness M [(8, 5), (0, 7), (6, 9), (2, 0)] [(0, 5), (5, 6), (6, 2), (2, 0)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        exact win_of_checkWitness M [(8, 5), (0, 7), (6, 9), (2, 1)] [(0, 5), (5, 6), (6, 9), (9, 3), (3, 0)] [(7, 2), (2, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        exact win_of_checkWitness M [(8, 5), (0, 7), (6, 9), (2, 4)] [(0, 5), (5, 6), (6, 9), (9, 3), (3, 0)] [(7, 2), (2, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        exact win_of_checkWitness M [(8, 5), (0, 7), (6, 9), (2, 5)] [(0, 5), (5, 6), (6, 2), (2, 5)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        exact win_of_checkWitness M [(8, 5), (0, 7), (6, 9), (2, 6)] [(0, 5), (5, 6), (6, 2), (2, 6)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        exact win_of_checkWitness M [(8, 5), (0, 7), (6, 9), (2, 7)] [(0, 5), (5, 6), (6, 9), (9, 3), (3, 0)] [(7, 2), (2, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        exact win_of_checkWitness M [(8, 5), (0, 7), (6, 9), (2, 8)] [(0, 5), (5, 6), (6, 9), (9, 3), (3, 0)] [(7, 2), (2, 8), (8, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        exact win_of_checkWitness M [(8, 5), (0, 7), (6, 9), (2, 10)] [(0, 5), (5, 6), (6, 9), (9, 3), (3, 0)] [(7, 2), (2, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
    ·
      obtain ⟨w9, hw9, hlt9, hne9, hna9, hnb9⟩ := exists_extra (M.getD 9 []) 9 3 4 (hM 9 (by decide)).2.1 (hM 9 (by decide)).2.2
      have hcs9 : w9 = 0 ∨ w9 = 1 ∨ w9 = 2 ∨ w9 = 5 ∨ w9 = 6 ∨ w9 = 7 ∨ w9 = 8 ∨ w9 = 10 := by omega
      rcases hcs9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      ·
        exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 0)] [(0, 5), (5, 6), (6, 2), (2, 9), (9, 0)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 1)] [(0, 5), (5, 6), (6, 10), (10, 0)] [(7, 2), (2, 9), (9, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 2)] [(0, 5), (5, 6), (6, 2), (2, 9), (9, 2)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 5)] [(0, 5), (5, 6), (6, 2), (2, 9), (9, 5)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 6)] [(0, 5), (5, 6), (6, 2), (2, 9), (9, 6)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 7)] [(0, 5), (5, 6), (6, 10), (10, 0)] [(7, 2), (2, 9), (9, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 8)] [(0, 5), (5, 6), (6, 10), (10, 0)] [(7, 2), (2, 9), (9, 8), (8, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        obtain ⟨w2, hw2, hlt2, hne2, hna2, hnb2⟩ := exists_extra (M.getD 2 []) 2 3 9 (hM 2 (by decide)).2.1 (hM 2 (by decide)).2.2
        have hcs2 : w2 = 0 ∨ w2 = 1 ∨ w2 = 4 ∨ w2 = 5 ∨ w2 = 6 ∨ w2 = 7 ∨ w2 = 8 ∨ w2 = 10 := by omega
        rcases hcs2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        ·
          exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 0)] [(0, 5), (5, 6), (6, 2), (2, 0)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 1)] [(0, 5), (5, 6), (6, 10), (10, 0)] [(7, 2), (2, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          obtain ⟨w3, hw3, hlt3, hne3, hna3, hnb3⟩ := exists_extra (M.getD 3 []) 3 0 4 (hM 3 (by decide)).2.1 (hM 3 (by decide)).2.2
          have hcs3 : w3 = 1 ∨ w3 = 2 ∨ w3 = 5 ∨ w3 = 6 ∨ w3 = 7 ∨ w3 = 8 ∨ w3 = 9 ∨ w3 = 10 := by omega
          rcases hcs3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          ·
            exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 4), (3, 1)] [(0, 5), (5, 6), (6, 2), (2, 4), (4, 0)] [(7, 8), (8, 3), (3, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 4), (3, 2)] [(0, 5), (5, 6), (6, 10), (10, 0)] [(7, 2), (2, 3), (3, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            obtain ⟨w10, hw10, hlt10, hne10, hna10, hnb10⟩ := exists_extra (M.getD 10 []) 10 0 1 (hM 10 (by decide)).2.1 (hM 10 (by decide)).2.2
            have hcs10 : w10 = 2 ∨ w10 = 3 ∨ w10 = 4 ∨ w10 = 5 ∨ w10 = 6 ∨ w10 = 7 ∨ w10 = 8 ∨ w10 = 9 := by omega
            rcases hcs10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            ·
              obtain ⟨w1, hw1, hlt1, hne1, hna1, hnb1⟩ := exists_extra (M.getD 1 []) 1 2 7 (hM 1 (by decide)).2.1 (hM 1 (by decide)).2.2
              have hcs1 : w1 = 0 ∨ w1 = 3 ∨ w1 = 4 ∨ w1 = 5 ∨ w1 = 6 ∨ w1 = 8 ∨ w1 = 9 ∨ w1 = 10 := by omega
              rcases hcs1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              ·
                exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 4), (3, 5), (10, 2), (1, 0)] [(0, 1), (1, 0)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 4), (3, 5), (10, 2), (1, 3)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 4), (3, 5), (10, 2), (1, 4)] [(0, 1), (1, 4), (4, 0)] [(7, 2), (2, 3), (3, 5), (5, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 4), (3, 5), (10, 2), (1, 5)] [(0, 1), (1, 5), (5, 1)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 4), (3, 5), (10, 2), (1, 6)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 4), (3, 5), (10, 2), (1, 8)] [(0, 1), (1, 8), (8, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 4), (3, 5), (10, 2), (1, 9)] [(0, 1), (1, 9), (9, 3), (3, 0)] [(7, 2), (2, 4), (4, 10), (10, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 4), (3, 5), (10, 2), (1, 10)] [(0, 1), (1, 10), (10, 0)] [(7, 2), (2, 3), (3, 5), (5, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 4), (3, 5), (10, 3)] [(0, 1), (1, 2), (2, 4), (4, 0)] [(7, 8), (8, 3), (3, 5), (5, 6), (6, 10), (10, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 4), (3, 5), (10, 4)] [(0, 1), (1, 2), (2, 3), (3, 0)] [(7, 8), (8, 5), (5, 6), (6, 10), (10, 4), (4, 10)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 4), (3, 5), (10, 5)] [(0, 1), (1, 2), (2, 3), (3, 0)] [(7, 8), (8, 5), (5, 6), (6, 10), (10, 5)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 4), (3, 5), (10, 6)] [(0, 1), (1, 2), (2, 3), (3, 0)] [(7, 8), (8, 5), (5, 6), (6, 10), (10, 6)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 4), (3, 5), (10, 7)] [(0, 1), (1, 2), (2, 3), (3, 0)] [(7, 8), (8, 5), (5, 6), (6, 10), (10, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 4), (3, 5), (10, 8)] [(0, 1), (1, 2), (2, 3), (3, 0)] [(7, 8), (8, 5), (5, 6), (6, 10), (10, 8)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 4), (3, 5), (10, 9)] [(0, 1), (1, 2), (2, 3), (3, 0)] [(7, 8), (8, 5), (5, 6), (6, 10), (10, 9), (9, 4), (4, 10)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            obtain ⟨w5, hw5, hlt5, hne5, hna5, hnb5⟩ := exists_extra (M.getD 5 []) 5 1 6 (hM 5 (by decide)).2.1 (hM 5 (by decide)).2.2
            have hcs5 : w5 = 0 ∨ w5 = 2 ∨ w5 = 3 ∨ w5 = 4 ∨ w5 = 7 ∨ w5 = 8 ∨ w5 = 9 ∨ w5 = 10 := by omega
            rcases hcs5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            ·
              exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 4), (3, 6), (5, 0)] [(0, 5), (5, 0)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 4), (3, 6), (5, 2)] [(0, 5), (5, 2), (2, 4), (4, 0)] [(7, 8), (8, 3), (3, 6), (6, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 4), (3, 6), (5, 3)] [(0, 5), (5, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 4), (3, 6), (5, 4)] [(0, 5), (5, 4), (4, 0)] [(7, 2), (2, 3), (3, 6), (6, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 4), (3, 6), (5, 7)] [(0, 1), (1, 2), (2, 3), (3, 0)] [(7, 8), (8, 5), (5, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 4), (3, 6), (5, 8)] [(0, 1), (1, 2), (2, 3), (3, 0)] [(7, 8), (8, 5), (5, 8)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 4), (3, 6), (5, 9)] [(0, 5), (5, 9), (9, 3), (3, 0)] [(7, 2), (2, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 4), (3, 6), (5, 10)] [(0, 5), (5, 10), (10, 0)] [(7, 2), (2, 3), (3, 6), (6, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 4), (3, 7)] [(0, 1), (1, 2), (2, 4), (4, 0)] [(7, 8), (8, 3), (3, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 4), (3, 8)] [(0, 1), (1, 2), (2, 4), (4, 0)] [(7, 8), (8, 3), (3, 8)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 4), (3, 9)] [(0, 1), (1, 2), (2, 4), (4, 0)] [(7, 8), (8, 3), (3, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 4), (3, 10)] [(0, 5), (5, 6), (6, 2), (2, 4), (4, 0)] [(7, 8), (8, 3), (3, 10), (10, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 5)] [(0, 5), (5, 6), (6, 2), (2, 5)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 6)] [(0, 5), (5, 6), (6, 2), (2, 6)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 7)] [(0, 5), (5, 6), (6, 10), (10, 0)] [(7, 2), (2, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 8)] [(0, 5), (5, 6), (6, 10), (10, 0)] [(7, 2), (2, 8), (8, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          obtain ⟨w3, hw3, hlt3, hne3, hna3, hnb3⟩ := exists_extra (M.getD 3 []) 3 0 4 (hM 3 (by decide)).2.1 (hM 3 (by decide)).2.2
          have hcs3 : w3 = 1 ∨ w3 = 2 ∨ w3 = 5 ∨ w3 = 6 ∨ w3 = 7 ∨ w3 = 8 ∨ w3 = 9 ∨ w3 = 10 := by omega
          rcases hcs3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          ·
            exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 10), (3, 1)] [(0, 5), (5, 6), (6, 2), (2, 9), (9, 4), (4, 0)] [(7, 8), (8, 3), (3, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 10), (3, 2)] [(0, 5), (5, 6), (6, 10), (10, 0)] [(7, 2), (2, 3), (3, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            obtain ⟨w10, hw10, hlt10, hne10, hna10, hnb10⟩ := exists_extra (M.getD 10 []) 10 0 1 (hM 10 (by decide)).2.1 (hM 10 (by decide)).2.2
            have hcs10 : w10 = 2 ∨ w10 = 3 ∨ w10 = 4 ∨ w10 = 5 ∨ w10 = 6 ∨ w10 = 7 ∨ w10 = 8 ∨ w10 = 9 := by omega
            rcases hcs10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            ·
              obtain ⟨w1, hw1, hlt1, hne1, hna1, hnb1⟩ := exists_extra (M.getD 1 []) 1 2 7 (hM 1 (by decide)).2.1 (hM 1 (by decide)).2.2
              have hcs1 : w1 = 0 ∨ w1 = 3 ∨ w1 = 4 ∨ w1 = 5 ∨ w1 = 6 ∨ w1 = 8 ∨ w1 = 9 ∨ w1 = 10 := by omega
              rcases hcs1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              ·
                exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 10), (3, 5), (10, 2), (1, 0)] [(0, 1), (1, 0)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 10), (3, 5), (10, 2), (1, 3)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 10), (3, 5), (10, 2), (1, 4)] [(0, 1), (1, 4), (4, 0)] [(7, 2), (2, 3), (3, 5), (5, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 10), (3, 5), (10, 2), (1, 5)] [(0, 1), (1, 5), (5, 1)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 10), (3, 5), (10, 2), (1, 6)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 10), (3, 5), (10, 2), (1, 8)] [(0, 1), (1, 8), (8, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 10), (3, 5), (10, 2), (1, 9)] [(0, 1), (1, 9), (9, 3), (3, 0)] [(7, 2), (2, 10), (10, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 10), (3, 5), (10, 2), (1, 10)] [(0, 1), (1, 10), (10, 0)] [(7, 2), (2, 3), (3, 5), (5, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 10), (3, 5), (10, 3)] [(0, 1), (1, 2), (2, 9), (9, 4), (4, 0)] [(7, 8), (8, 3), (3, 5), (5, 6), (6, 10), (10, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 10), (3, 5), (10, 4)] [(0, 1), (1, 2), (2, 3), (3, 0)] [(7, 8), (8, 5), (5, 6), (6, 10), (10, 4), (4, 10)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 10), (3, 5), (10, 5)] [(0, 1), (1, 2), (2, 3), (3, 0)] [(7, 8), (8, 5), (5, 6), (6, 10), (10, 5)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 10), (3, 5), (10, 6)] [(0, 1), (1, 2), (2, 3), (3, 0)] [(7, 8), (8, 5), (5, 6), (6, 10), (10, 6)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 10), (3, 5), (10, 7)] [(0, 1), (1, 2), (2, 3), (3, 0)] [(7, 8), (8, 5), (5, 6), (6, 10), (10, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 10), (3, 5), (10, 8)] [(0, 1), (1, 2), (2, 3), (3, 0)] [(7, 8), (8, 5), (5, 6), (6, 10), (10, 8)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 10), (3, 5), (10, 9)] [(0, 1), (1, 2), (2, 3), (3, 0)] [(7, 8), (8, 5), (5, 6), (6, 10), (10, 9), (9, 4), (4, 10)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            obtain ⟨w5, hw5, hlt5, hne5, hna5, hnb5⟩ := exists_extra (M.getD 5 []) 5 1 6 (hM 5 (by decide)).2.1 (hM 5 (by decide)).2.2
            have hcs5 : w5 = 0 ∨ w5 = 2 ∨ w5 = 3 ∨ w5 = 4 ∨ w5 = 7 ∨ w5 = 8 ∨ w5 = 9 ∨ w5 = 10 := by omega
            rcases hcs5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            ·
              exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 10), (3, 6), (5, 0)] [(0, 5), (5, 0)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 10), (3, 6), (5, 2)] [(0, 5), (5, 2), (2, 9), (9, 4), (4, 0)] [(7, 8), (8, 3), (3, 6), (6, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 10), (3, 6), (5, 3)] [(0, 5), (5, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 10), (3, 6), (5, 4)] [(0, 5), (5, 4), (4, 0)] [(7, 2), (2, 3), (3, 6), (6, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 10), (3, 6), (5, 7)] [(0, 1), (1, 2), (2, 3), (3, 0)] [(7, 8), (8, 5), (5, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 10), (3, 6), (5, 8)] [(0, 1), (1, 2), (2, 3), (3, 0)] [(7, 8), (8, 5), (5, 8)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 10), (3, 6), (5, 9)] [(0, 5), (5, 9), (9, 3), (3, 0)] [(7, 2), (2, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 10), (3, 6), (5, 10)] [(0, 5), (5, 10), (10, 0)] [(7, 2), (2, 3), (3, 6), (6, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 10), (3, 7)] [(0, 1), (1, 2), (2, 9), (9, 4), (4, 0)] [(7, 8), (8, 3), (3, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 10), (3, 8)] [(0, 1), (1, 2), (2, 9), (9, 4), (4, 0)] [(7, 8), (8, 3), (3, 8)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 10), (3, 9)] [(0, 1), (1, 2), (2, 10), (10, 0)] [(7, 8), (8, 3), (3, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 5), (0, 7), (6, 10), (9, 10), (2, 10), (3, 10)] [(0, 5), (5, 6), (6, 2), (2, 9), (9, 4), (4, 0)] [(7, 8), (8, 3), (3, 10), (10, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
  ·
    exact win_of_checkWitness M [(8, 5), (0, 8)] [(0, 8), (8, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  ·
    exact win_of_checkWitness M [(8, 5), (0, 9)] [(0, 9), (9, 3), (3, 0)] [(7, 8), (8, 5), (5, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  ·
    exact win_of_checkWitness M [(8, 5), (0, 10)] [(0, 10), (10, 0)] [(7, 8), (8, 5), (5, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)

lemma branch_8_6 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 11 → (∀ w ∈ baseN.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (hw8 : 6 ∈ M.getD 8 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 7 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  have hN : ∀ v : ℕ, v < 11 → ∀ w ∈ baseN.getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  obtain ⟨w5, hw5, hlt5, hne5, hna5, hnb5⟩ := exists_extra (M.getD 5 []) 5 1 6 (hM 5 (by decide)).2.1 (hM 5 (by decide)).2.2
  have hcs5 : w5 = 0 ∨ w5 = 2 ∨ w5 = 3 ∨ w5 = 4 ∨ w5 = 7 ∨ w5 = 8 ∨ w5 = 9 ∨ w5 = 10 := by omega
  rcases hcs5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  ·
    exact win_of_checkWitness M [(8, 6), (5, 0)] [(0, 5), (5, 0)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  ·
    exact win_of_checkWitness M [(8, 6), (5, 2)] [(0, 5), (5, 2), (2, 3), (3, 0)] [(7, 8), (8, 6), (6, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  ·
    exact win_of_checkWitness M [(8, 6), (5, 3)] [(0, 5), (5, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  ·
    exact win_of_checkWitness M [(8, 6), (5, 4)] [(0, 5), (5, 4), (4, 0)] [(7, 8), (8, 6), (6, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  ·
    obtain ⟨w0, hw0, hlt0, hne0, hna0, hnb0⟩ := exists_extra (M.getD 0 []) 0 1 5 (hM 0 (by decide)).2.1 (hM 0 (by decide)).2.2
    have hcs0 : w0 = 2 ∨ w0 = 3 ∨ w0 = 4 ∨ w0 = 6 ∨ w0 = 7 ∨ w0 = 8 ∨ w0 = 9 ∨ w0 = 10 := by omega
    rcases hcs0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      exact win_of_checkWitness M [(8, 6), (5, 7), (0, 2)] [(0, 2), (2, 3), (3, 0)] [(7, 8), (8, 6), (6, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    ·
      exact win_of_checkWitness M [(8, 6), (5, 7), (0, 3)] [(0, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    ·
      exact win_of_checkWitness M [(8, 6), (5, 7), (0, 4)] [(0, 4), (4, 0)] [(7, 8), (8, 6), (6, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    ·
      obtain ⟨w3, hw3, hlt3, hne3, hna3, hnb3⟩ := exists_extra (M.getD 3 []) 3 0 4 (hM 3 (by decide)).2.1 (hM 3 (by decide)).2.2
      have hcs3 : w3 = 1 ∨ w3 = 2 ∨ w3 = 5 ∨ w3 = 6 ∨ w3 = 7 ∨ w3 = 8 ∨ w3 = 9 ∨ w3 = 10 := by omega
      rcases hcs3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      ·
        exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 1)] [(0, 6), (6, 2), (2, 9), (9, 4), (4, 0)] [(7, 8), (8, 3), (3, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        obtain ⟨w6, hw6, hlt6, hne6, hna6, hnb6⟩ := exists_extra (M.getD 6 []) 6 1 2 (hM 6 (by decide)).2.1 (hM 6 (by decide)).2.2
        have hcs6 : w6 = 0 ∨ w6 = 3 ∨ w6 = 4 ∨ w6 = 5 ∨ w6 = 7 ∨ w6 = 8 ∨ w6 = 9 ∨ w6 = 10 := by omega
        rcases hcs6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        ·
          exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 2), (6, 0)] [(0, 6), (6, 0)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 2), (6, 3)] [(0, 6), (6, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 2), (6, 4)] [(0, 6), (6, 4), (4, 0)] [(7, 2), (2, 3), (3, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 2), (6, 5)] [(0, 1), (1, 2), (2, 3), (3, 0)] [(7, 8), (8, 6), (6, 5), (5, 6)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 2), (6, 7)] [(0, 1), (1, 2), (2, 3), (3, 0)] [(7, 8), (8, 6), (6, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 2), (6, 8)] [(0, 1), (1, 2), (2, 3), (3, 0)] [(7, 8), (8, 6), (6, 8)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 2), (6, 9)] [(0, 6), (6, 9), (9, 4), (4, 0)] [(7, 2), (2, 3), (3, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 2), (6, 10)] [(0, 6), (6, 10), (10, 0)] [(7, 2), (2, 3), (3, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 5)] [(0, 1), (1, 2), (2, 9), (9, 4), (4, 0)] [(7, 8), (8, 3), (3, 5), (5, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        obtain ⟨w1, hw1, hlt1, hne1, hna1, hnb1⟩ := exists_extra (M.getD 1 []) 1 2 7 (hM 1 (by decide)).2.1 (hM 1 (by decide)).2.2
        have hcs1 : w1 = 0 ∨ w1 = 3 ∨ w1 = 4 ∨ w1 = 5 ∨ w1 = 6 ∨ w1 = 8 ∨ w1 = 9 ∨ w1 = 10 := by omega
        rcases hcs1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        ·
          exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 6), (1, 0)] [(0, 1), (1, 0)] [(7, 2), (2, 3), (3, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          obtain ⟨w10, hw10, hlt10, hne10, hna10, hnb10⟩ := exists_extra (M.getD 10 []) 10 0 1 (hM 10 (by decide)).2.1 (hM 10 (by decide)).2.2
          have hcs10 : w10 = 2 ∨ w10 = 3 ∨ w10 = 4 ∨ w10 = 5 ∨ w10 = 6 ∨ w10 = 7 ∨ w10 = 8 ∨ w10 = 9 := by omega
          rcases hcs10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          ·
            exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 6), (1, 3), (10, 2)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            obtain ⟨w9, hw9, hlt9, hne9, hna9, hnb9⟩ := exists_extra (M.getD 9 []) 9 3 4 (hM 9 (by decide)).2.1 (hM 9 (by decide)).2.2
            have hcs9 : w9 = 0 ∨ w9 = 1 ∨ w9 = 2 ∨ w9 = 5 ∨ w9 = 6 ∨ w9 = 7 ∨ w9 = 8 ∨ w9 = 10 := by omega
            rcases hcs9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            ·
              exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 6), (1, 3), (10, 3), (9, 0)] [(0, 1), (1, 2), (2, 9), (9, 0)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 6), (1, 3), (10, 3), (9, 1)] [(0, 1), (1, 2), (2, 9), (9, 1)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 6), (1, 3), (10, 3), (9, 2)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 6), (1, 3), (10, 3), (9, 5)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 5), (5, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 6), (1, 3), (10, 3), (9, 6)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 6), (1, 3), (10, 3), (9, 7)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 6), (1, 3), (10, 3), (9, 8)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 8), (8, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              obtain ⟨w4, hw4, hlt4, hne4, hna4, hnb4⟩ := exists_extra (M.getD 4 []) 4 0 10 (hM 4 (by decide)).2.1 (hM 4 (by decide)).2.2
              have hcs4 : w4 = 1 ∨ w4 = 2 ∨ w4 = 3 ∨ w4 = 5 ∨ w4 = 6 ∨ w4 = 7 ∨ w4 = 8 ∨ w4 = 9 := by omega
              rcases hcs4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              ·
                exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 6), (1, 3), (10, 3), (9, 10), (4, 1)] [(0, 6), (6, 2), (2, 9), (9, 10), (10, 0)] [(7, 8), (8, 3), (3, 4), (4, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 6), (1, 3), (10, 3), (9, 10), (4, 2)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 6), (1, 3), (10, 3), (9, 10), (4, 3)] [(0, 1), (1, 2), (2, 9), (9, 10), (10, 0)] [(7, 8), (8, 3), (3, 4), (4, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 6), (1, 3), (10, 3), (9, 10), (4, 5)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 5), (5, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 6), (1, 3), (10, 3), (9, 10), (4, 6)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 6), (1, 3), (10, 3), (9, 10), (4, 7)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 6), (1, 3), (10, 3), (9, 10), (4, 8)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 8), (8, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 6), (1, 3), (10, 3), (9, 10), (4, 9)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 9)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 6), (1, 3), (10, 4)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 4)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 6), (1, 3), (10, 5)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 5), (5, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 6), (1, 3), (10, 6)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 6), (1, 3), (10, 7)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 6), (1, 3), (10, 8)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 8), (8, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 6), (1, 3), (10, 9)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 9)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 6), (1, 4)] [(0, 1), (1, 4), (4, 0)] [(7, 2), (2, 3), (3, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 6), (1, 5)] [(0, 1), (1, 5), (5, 1)] [(7, 2), (2, 3), (3, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          obtain ⟨w10, hw10, hlt10, hne10, hna10, hnb10⟩ := exists_extra (M.getD 10 []) 10 0 1 (hM 10 (by decide)).2.1 (hM 10 (by decide)).2.2
          have hcs10 : w10 = 2 ∨ w10 = 3 ∨ w10 = 4 ∨ w10 = 5 ∨ w10 = 6 ∨ w10 = 7 ∨ w10 = 8 ∨ w10 = 9 := by omega
          rcases hcs10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          ·
            exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 6), (1, 6), (10, 2)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 6), (1, 6), (10, 3)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 6), (1, 6), (10, 4)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 4)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 6), (1, 6), (10, 5)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 5), (5, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            obtain ⟨w6, hw6, hlt6, hne6, hna6, hnb6⟩ := exists_extra (M.getD 6 []) 6 1 2 (hM 6 (by decide)).2.1 (hM 6 (by decide)).2.2
            have hcs6 : w6 = 0 ∨ w6 = 3 ∨ w6 = 4 ∨ w6 = 5 ∨ w6 = 7 ∨ w6 = 8 ∨ w6 = 9 ∨ w6 = 10 := by omega
            rcases hcs6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            ·
              exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 6), (1, 6), (10, 6), (6, 0)] [(0, 6), (6, 0)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 6), (1, 6), (10, 6), (6, 3)] [(0, 6), (6, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 6), (1, 6), (10, 6), (6, 4)] [(0, 1), (1, 2), (2, 3), (3, 0)] [(7, 8), (8, 6), (6, 4), (4, 10), (10, 6)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 6), (1, 6), (10, 6), (6, 5)] [(0, 1), (1, 2), (2, 3), (3, 0)] [(7, 8), (8, 6), (6, 5), (5, 6)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 6), (1, 6), (10, 6), (6, 7)] [(0, 1), (1, 2), (2, 3), (3, 0)] [(7, 8), (8, 6), (6, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 6), (1, 6), (10, 6), (6, 8)] [(0, 1), (1, 2), (2, 3), (3, 0)] [(7, 8), (8, 6), (6, 8)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 6), (1, 6), (10, 6), (6, 9)] [(0, 1), (1, 2), (2, 3), (3, 0)] [(7, 8), (8, 6), (6, 9), (9, 4), (4, 10), (10, 6)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 6), (1, 6), (10, 6), (6, 10)] [(0, 1), (1, 2), (2, 3), (3, 0)] [(7, 8), (8, 6), (6, 10), (10, 6)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 6), (1, 6), (10, 7)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 6), (1, 6), (10, 8)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 8), (8, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 6), (1, 6), (10, 9)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          obtain ⟨w10, hw10, hlt10, hne10, hna10, hnb10⟩ := exists_extra (M.getD 10 []) 10 0 1 (hM 10 (by decide)).2.1 (hM 10 (by decide)).2.2
          have hcs10 : w10 = 2 ∨ w10 = 3 ∨ w10 = 4 ∨ w10 = 5 ∨ w10 = 6 ∨ w10 = 7 ∨ w10 = 8 ∨ w10 = 9 := by omega
          rcases hcs10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          ·
            exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 6), (1, 8), (10, 2)] [(0, 1), (1, 8), (8, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 6), (1, 8), (10, 3)] [(0, 1), (1, 8), (8, 6), (6, 1)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 6), (1, 8), (10, 4)] [(0, 1), (1, 8), (8, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 4)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 6), (1, 8), (10, 5)] [(0, 1), (1, 8), (8, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 5), (5, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 6), (1, 8), (10, 6)] [(0, 1), (1, 8), (8, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 6), (1, 8), (10, 7)] [(0, 1), (1, 8), (8, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            obtain ⟨w6, hw6, hlt6, hne6, hna6, hnb6⟩ := exists_extra (M.getD 6 []) 6 1 2 (hM 6 (by decide)).2.1 (hM 6 (by decide)).2.2
            have hcs6 : w6 = 0 ∨ w6 = 3 ∨ w6 = 4 ∨ w6 = 5 ∨ w6 = 7 ∨ w6 = 8 ∨ w6 = 9 ∨ w6 = 10 := by omega
            rcases hcs6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            ·
              exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 6), (1, 8), (10, 8), (6, 0)] [(0, 6), (6, 0)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 6), (1, 8), (10, 8), (6, 3)] [(0, 6), (6, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 6), (1, 8), (10, 8), (6, 4)] [(0, 1), (1, 2), (2, 3), (3, 0)] [(7, 8), (8, 6), (6, 4), (4, 10), (10, 8)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 6), (1, 8), (10, 8), (6, 5)] [(0, 1), (1, 2), (2, 3), (3, 0)] [(7, 8), (8, 6), (6, 5), (5, 6)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 6), (1, 8), (10, 8), (6, 7)] [(0, 1), (1, 2), (2, 3), (3, 0)] [(7, 8), (8, 6), (6, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 6), (1, 8), (10, 8), (6, 8)] [(0, 1), (1, 2), (2, 3), (3, 0)] [(7, 8), (8, 6), (6, 8)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 6), (1, 8), (10, 8), (6, 9)] [(0, 1), (1, 2), (2, 3), (3, 0)] [(7, 8), (8, 6), (6, 9), (9, 4), (4, 10), (10, 8)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 6), (1, 8), (10, 8), (6, 10)] [(0, 1), (1, 2), (2, 3), (3, 0)] [(7, 8), (8, 6), (6, 10), (10, 8)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 6), (1, 8), (10, 9)] [(0, 1), (1, 8), (8, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 9)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 6), (1, 9)] [(0, 1), (1, 9), (9, 4), (4, 0)] [(7, 2), (2, 3), (3, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 6), (1, 10)] [(0, 1), (1, 10), (10, 0)] [(7, 2), (2, 3), (3, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 7)] [(0, 1), (1, 2), (2, 9), (9, 4), (4, 0)] [(7, 8), (8, 3), (3, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 8)] [(0, 1), (1, 2), (2, 9), (9, 4), (4, 0)] [(7, 8), (8, 3), (3, 8)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        obtain ⟨w6, hw6, hlt6, hne6, hna6, hnb6⟩ := exists_extra (M.getD 6 []) 6 1 2 (hM 6 (by decide)).2.1 (hM 6 (by decide)).2.2
        have hcs6 : w6 = 0 ∨ w6 = 3 ∨ w6 = 4 ∨ w6 = 5 ∨ w6 = 7 ∨ w6 = 8 ∨ w6 = 9 ∨ w6 = 10 := by omega
        rcases hcs6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        ·
          exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 9), (6, 0)] [(0, 6), (6, 0)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 9), (6, 3)] [(0, 6), (6, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 9), (6, 4)] [(0, 6), (6, 4), (4, 0)] [(7, 2), (2, 3), (3, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 9), (6, 5)] [(0, 1), (1, 2), (2, 3), (3, 0)] [(7, 8), (8, 6), (6, 5), (5, 6)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 9), (6, 7)] [(0, 1), (1, 2), (2, 3), (3, 0)] [(7, 8), (8, 6), (6, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 9), (6, 8)] [(0, 1), (1, 2), (2, 3), (3, 0)] [(7, 8), (8, 6), (6, 8)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          obtain ⟨w2, hw2, hlt2, hne2, hna2, hnb2⟩ := exists_extra (M.getD 2 []) 2 3 9 (hM 2 (by decide)).2.1 (hM 2 (by decide)).2.2
          have hcs2 : w2 = 0 ∨ w2 = 1 ∨ w2 = 4 ∨ w2 = 5 ∨ w2 = 6 ∨ w2 = 7 ∨ w2 = 8 ∨ w2 = 10 := by omega
          rcases hcs2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          ·
            exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 9), (6, 9), (2, 0)] [(0, 1), (1, 2), (2, 0)] [(7, 8), (8, 3), (3, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 9), (6, 9), (2, 1)] [(0, 1), (1, 2), (2, 1)] [(7, 8), (8, 3), (3, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 9), (6, 9), (2, 4)] [(0, 1), (1, 2), (2, 4), (4, 0)] [(7, 8), (8, 3), (3, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 9), (6, 9), (2, 5)] [(0, 1), (1, 2), (2, 5), (5, 1)] [(7, 8), (8, 3), (3, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 9), (6, 9), (2, 6)] [(0, 6), (6, 2), (2, 6)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 9), (6, 9), (2, 7)] [(0, 6), (6, 9), (9, 3), (3, 0)] [(7, 2), (2, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 9), (6, 9), (2, 8)] [(0, 6), (6, 9), (9, 3), (3, 0)] [(7, 2), (2, 8), (8, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 9), (6, 9), (2, 10)] [(0, 6), (6, 9), (9, 3), (3, 0)] [(7, 2), (2, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 9), (6, 10)] [(0, 6), (6, 10), (10, 0)] [(7, 2), (2, 3), (3, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        exact win_of_checkWitness M [(8, 6), (5, 7), (0, 6), (3, 10)] [(0, 6), (6, 2), (2, 9), (9, 4), (4, 0)] [(7, 8), (8, 3), (3, 10), (10, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
    ·
      obtain ⟨w3, hw3, hlt3, hne3, hna3, hnb3⟩ := exists_extra (M.getD 3 []) 3 0 4 (hM 3 (by decide)).2.1 (hM 3 (by decide)).2.2
      have hcs3 : w3 = 1 ∨ w3 = 2 ∨ w3 = 5 ∨ w3 = 6 ∨ w3 = 7 ∨ w3 = 8 ∨ w3 = 9 ∨ w3 = 10 := by omega
      rcases hcs3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      ·
        exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 1)] [(0, 5), (5, 6), (6, 2), (2, 9), (9, 4), (4, 0)] [(7, 8), (8, 3), (3, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        obtain ⟨w6, hw6, hlt6, hne6, hna6, hnb6⟩ := exists_extra (M.getD 6 []) 6 1 2 (hM 6 (by decide)).2.1 (hM 6 (by decide)).2.2
        have hcs6 : w6 = 0 ∨ w6 = 3 ∨ w6 = 4 ∨ w6 = 5 ∨ w6 = 7 ∨ w6 = 8 ∨ w6 = 9 ∨ w6 = 10 := by omega
        rcases hcs6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        ·
          exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 2), (6, 0)] [(0, 5), (5, 6), (6, 0)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 2), (6, 3)] [(0, 5), (5, 6), (6, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 2), (6, 4)] [(0, 5), (5, 6), (6, 4), (4, 0)] [(7, 2), (2, 3), (3, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 2), (6, 5)] [(0, 1), (1, 2), (2, 3), (3, 0)] [(7, 8), (8, 6), (6, 5), (5, 6)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 2), (6, 7)] [(0, 1), (1, 2), (2, 3), (3, 0)] [(7, 8), (8, 6), (6, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 2), (6, 8)] [(0, 1), (1, 2), (2, 3), (3, 0)] [(7, 8), (8, 6), (6, 8)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 2), (6, 9)] [(0, 5), (5, 6), (6, 9), (9, 4), (4, 0)] [(7, 2), (2, 3), (3, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 2), (6, 10)] [(0, 5), (5, 6), (6, 10), (10, 0)] [(7, 2), (2, 3), (3, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 5)] [(0, 1), (1, 2), (2, 9), (9, 4), (4, 0)] [(7, 8), (8, 3), (3, 5), (5, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        obtain ⟨w1, hw1, hlt1, hne1, hna1, hnb1⟩ := exists_extra (M.getD 1 []) 1 2 7 (hM 1 (by decide)).2.1 (hM 1 (by decide)).2.2
        have hcs1 : w1 = 0 ∨ w1 = 3 ∨ w1 = 4 ∨ w1 = 5 ∨ w1 = 6 ∨ w1 = 8 ∨ w1 = 9 ∨ w1 = 10 := by omega
        rcases hcs1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        ·
          exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 6), (1, 0)] [(0, 1), (1, 0)] [(7, 2), (2, 3), (3, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          obtain ⟨w10, hw10, hlt10, hne10, hna10, hnb10⟩ := exists_extra (M.getD 10 []) 10 0 1 (hM 10 (by decide)).2.1 (hM 10 (by decide)).2.2
          have hcs10 : w10 = 2 ∨ w10 = 3 ∨ w10 = 4 ∨ w10 = 5 ∨ w10 = 6 ∨ w10 = 7 ∨ w10 = 8 ∨ w10 = 9 := by omega
          rcases hcs10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          ·
            exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 6), (1, 3), (10, 2)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            obtain ⟨w9, hw9, hlt9, hne9, hna9, hnb9⟩ := exists_extra (M.getD 9 []) 9 3 4 (hM 9 (by decide)).2.1 (hM 9 (by decide)).2.2
            have hcs9 : w9 = 0 ∨ w9 = 1 ∨ w9 = 2 ∨ w9 = 5 ∨ w9 = 6 ∨ w9 = 7 ∨ w9 = 8 ∨ w9 = 10 := by omega
            rcases hcs9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            ·
              exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 6), (1, 3), (10, 3), (9, 0)] [(0, 1), (1, 2), (2, 9), (9, 0)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 6), (1, 3), (10, 3), (9, 1)] [(0, 1), (1, 2), (2, 9), (9, 1)] [(7, 8), (8, 3), (3, 4), (4, 10), (10, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 6), (1, 3), (10, 3), (9, 2)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 6), (1, 3), (10, 3), (9, 5)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 5), (5, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 6), (1, 3), (10, 3), (9, 6)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 6), (1, 3), (10, 3), (9, 7)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 6), (1, 3), (10, 3), (9, 8)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 8), (8, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              obtain ⟨w4, hw4, hlt4, hne4, hna4, hnb4⟩ := exists_extra (M.getD 4 []) 4 0 10 (hM 4 (by decide)).2.1 (hM 4 (by decide)).2.2
              have hcs4 : w4 = 1 ∨ w4 = 2 ∨ w4 = 3 ∨ w4 = 5 ∨ w4 = 6 ∨ w4 = 7 ∨ w4 = 8 ∨ w4 = 9 := by omega
              rcases hcs4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              ·
                exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 6), (1, 3), (10, 3), (9, 10), (4, 1)] [(0, 5), (5, 6), (6, 2), (2, 9), (9, 10), (10, 0)] [(7, 8), (8, 3), (3, 4), (4, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 6), (1, 3), (10, 3), (9, 10), (4, 2)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 6), (1, 3), (10, 3), (9, 10), (4, 3)] [(0, 1), (1, 2), (2, 9), (9, 10), (10, 0)] [(7, 8), (8, 3), (3, 4), (4, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 6), (1, 3), (10, 3), (9, 10), (4, 5)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 5), (5, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 6), (1, 3), (10, 3), (9, 10), (4, 6)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 6), (1, 3), (10, 3), (9, 10), (4, 7)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 6), (1, 3), (10, 3), (9, 10), (4, 8)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 8), (8, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
              ·
                exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 6), (1, 3), (10, 3), (9, 10), (4, 9)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 9)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 6), (1, 3), (10, 4)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 4)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 6), (1, 3), (10, 5)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 5), (5, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 6), (1, 3), (10, 6)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 6), (1, 3), (10, 7)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 6), (1, 3), (10, 8)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 8), (8, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 6), (1, 3), (10, 9)] [(0, 1), (1, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 9)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 6), (1, 4)] [(0, 1), (1, 4), (4, 0)] [(7, 2), (2, 3), (3, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 6), (1, 5)] [(0, 1), (1, 5), (5, 1)] [(7, 2), (2, 3), (3, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          obtain ⟨w10, hw10, hlt10, hne10, hna10, hnb10⟩ := exists_extra (M.getD 10 []) 10 0 1 (hM 10 (by decide)).2.1 (hM 10 (by decide)).2.2
          have hcs10 : w10 = 2 ∨ w10 = 3 ∨ w10 = 4 ∨ w10 = 5 ∨ w10 = 6 ∨ w10 = 7 ∨ w10 = 8 ∨ w10 = 9 := by omega
          rcases hcs10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          ·
            exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 6), (1, 6), (10, 2)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 6), (1, 6), (10, 3)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 6), (1, 6), (10, 4)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 4)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 6), (1, 6), (10, 5)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 5), (5, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            obtain ⟨w6, hw6, hlt6, hne6, hna6, hnb6⟩ := exists_extra (M.getD 6 []) 6 1 2 (hM 6 (by decide)).2.1 (hM 6 (by decide)).2.2
            have hcs6 : w6 = 0 ∨ w6 = 3 ∨ w6 = 4 ∨ w6 = 5 ∨ w6 = 7 ∨ w6 = 8 ∨ w6 = 9 ∨ w6 = 10 := by omega
            rcases hcs6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            ·
              exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 6), (1, 6), (10, 6), (6, 0)] [(0, 5), (5, 6), (6, 0)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 6), (1, 6), (10, 6), (6, 3)] [(0, 5), (5, 6), (6, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 6), (1, 6), (10, 6), (6, 4)] [(0, 1), (1, 2), (2, 3), (3, 0)] [(7, 8), (8, 6), (6, 4), (4, 10), (10, 6)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 6), (1, 6), (10, 6), (6, 5)] [(0, 1), (1, 2), (2, 3), (3, 0)] [(7, 8), (8, 6), (6, 5), (5, 6)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 6), (1, 6), (10, 6), (6, 7)] [(0, 1), (1, 2), (2, 3), (3, 0)] [(7, 8), (8, 6), (6, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 6), (1, 6), (10, 6), (6, 8)] [(0, 1), (1, 2), (2, 3), (3, 0)] [(7, 8), (8, 6), (6, 8)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 6), (1, 6), (10, 6), (6, 9)] [(0, 1), (1, 2), (2, 3), (3, 0)] [(7, 8), (8, 6), (6, 9), (9, 4), (4, 10), (10, 6)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 6), (1, 6), (10, 6), (6, 10)] [(0, 1), (1, 2), (2, 3), (3, 0)] [(7, 8), (8, 6), (6, 10), (10, 6)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 6), (1, 6), (10, 7)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 6), (1, 6), (10, 8)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 8), (8, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 6), (1, 6), (10, 9)] [(0, 1), (1, 6), (6, 1)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          obtain ⟨w10, hw10, hlt10, hne10, hna10, hnb10⟩ := exists_extra (M.getD 10 []) 10 0 1 (hM 10 (by decide)).2.1 (hM 10 (by decide)).2.2
          have hcs10 : w10 = 2 ∨ w10 = 3 ∨ w10 = 4 ∨ w10 = 5 ∨ w10 = 6 ∨ w10 = 7 ∨ w10 = 8 ∨ w10 = 9 := by omega
          rcases hcs10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          ·
            exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 6), (1, 8), (10, 2)] [(0, 1), (1, 8), (8, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 6), (1, 8), (10, 3)] [(0, 1), (1, 8), (8, 6), (6, 1)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 6), (1, 8), (10, 4)] [(0, 1), (1, 8), (8, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 4)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 6), (1, 8), (10, 5)] [(0, 1), (1, 8), (8, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 5), (5, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 6), (1, 8), (10, 6)] [(0, 1), (1, 8), (8, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 6), (1, 8), (10, 7)] [(0, 1), (1, 8), (8, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            obtain ⟨w6, hw6, hlt6, hne6, hna6, hnb6⟩ := exists_extra (M.getD 6 []) 6 1 2 (hM 6 (by decide)).2.1 (hM 6 (by decide)).2.2
            have hcs6 : w6 = 0 ∨ w6 = 3 ∨ w6 = 4 ∨ w6 = 5 ∨ w6 = 7 ∨ w6 = 8 ∨ w6 = 9 ∨ w6 = 10 := by omega
            rcases hcs6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            ·
              exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 6), (1, 8), (10, 8), (6, 0)] [(0, 5), (5, 6), (6, 0)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 6), (1, 8), (10, 8), (6, 3)] [(0, 5), (5, 6), (6, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 6), (1, 8), (10, 8), (6, 4)] [(0, 1), (1, 2), (2, 3), (3, 0)] [(7, 8), (8, 6), (6, 4), (4, 10), (10, 8)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 6), (1, 8), (10, 8), (6, 5)] [(0, 1), (1, 2), (2, 3), (3, 0)] [(7, 8), (8, 6), (6, 5), (5, 6)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 6), (1, 8), (10, 8), (6, 7)] [(0, 1), (1, 2), (2, 3), (3, 0)] [(7, 8), (8, 6), (6, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 6), (1, 8), (10, 8), (6, 8)] [(0, 1), (1, 2), (2, 3), (3, 0)] [(7, 8), (8, 6), (6, 8)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 6), (1, 8), (10, 8), (6, 9)] [(0, 1), (1, 2), (2, 3), (3, 0)] [(7, 8), (8, 6), (6, 9), (9, 4), (4, 10), (10, 8)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
            ·
              exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 6), (1, 8), (10, 8), (6, 10)] [(0, 1), (1, 2), (2, 3), (3, 0)] [(7, 8), (8, 6), (6, 10), (10, 8)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 6), (1, 8), (10, 9)] [(0, 1), (1, 8), (8, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 9)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 6), (1, 9)] [(0, 1), (1, 9), (9, 4), (4, 0)] [(7, 2), (2, 3), (3, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 6), (1, 10)] [(0, 1), (1, 10), (10, 0)] [(7, 2), (2, 3), (3, 6), (6, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 7)] [(0, 1), (1, 2), (2, 9), (9, 4), (4, 0)] [(7, 8), (8, 3), (3, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 8)] [(0, 1), (1, 2), (2, 9), (9, 4), (4, 0)] [(7, 8), (8, 3), (3, 8)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        obtain ⟨w6, hw6, hlt6, hne6, hna6, hnb6⟩ := exists_extra (M.getD 6 []) 6 1 2 (hM 6 (by decide)).2.1 (hM 6 (by decide)).2.2
        have hcs6 : w6 = 0 ∨ w6 = 3 ∨ w6 = 4 ∨ w6 = 5 ∨ w6 = 7 ∨ w6 = 8 ∨ w6 = 9 ∨ w6 = 10 := by omega
        rcases hcs6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        ·
          exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 9), (6, 0)] [(0, 5), (5, 6), (6, 0)] [(7, 2), (2, 3), (3, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 9), (6, 3)] [(0, 5), (5, 6), (6, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 9), (6, 4)] [(0, 5), (5, 6), (6, 4), (4, 0)] [(7, 2), (2, 3), (3, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 9), (6, 5)] [(0, 1), (1, 2), (2, 3), (3, 0)] [(7, 8), (8, 6), (6, 5), (5, 6)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 9), (6, 7)] [(0, 1), (1, 2), (2, 3), (3, 0)] [(7, 8), (8, 6), (6, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 9), (6, 8)] [(0, 1), (1, 2), (2, 3), (3, 0)] [(7, 8), (8, 6), (6, 8)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          obtain ⟨w2, hw2, hlt2, hne2, hna2, hnb2⟩ := exists_extra (M.getD 2 []) 2 3 9 (hM 2 (by decide)).2.1 (hM 2 (by decide)).2.2
          have hcs2 : w2 = 0 ∨ w2 = 1 ∨ w2 = 4 ∨ w2 = 5 ∨ w2 = 6 ∨ w2 = 7 ∨ w2 = 8 ∨ w2 = 10 := by omega
          rcases hcs2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          ·
            exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 9), (6, 9), (2, 0)] [(0, 1), (1, 2), (2, 0)] [(7, 8), (8, 3), (3, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 9), (6, 9), (2, 1)] [(0, 1), (1, 2), (2, 1)] [(7, 8), (8, 3), (3, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 9), (6, 9), (2, 4)] [(0, 1), (1, 2), (2, 4), (4, 0)] [(7, 8), (8, 3), (3, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 9), (6, 9), (2, 5)] [(0, 1), (1, 2), (2, 5), (5, 1)] [(7, 8), (8, 3), (3, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 9), (6, 9), (2, 6)] [(0, 1), (1, 2), (2, 6), (6, 1)] [(7, 8), (8, 3), (3, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 9), (6, 9), (2, 7)] [(0, 5), (5, 6), (6, 9), (9, 3), (3, 0)] [(7, 2), (2, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 9), (6, 9), (2, 8)] [(0, 5), (5, 6), (6, 9), (9, 3), (3, 0)] [(7, 2), (2, 8), (8, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
          ·
            exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 9), (6, 9), (2, 10)] [(0, 5), (5, 6), (6, 9), (9, 3), (3, 0)] [(7, 2), (2, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
        ·
          exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 9), (6, 10)] [(0, 5), (5, 6), (6, 10), (10, 0)] [(7, 2), (2, 3), (3, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide)
      ·
        exact win_of_checkWitness M [(8, 6), (5, 7), (0, 7), (3, 10)] [(0, 5), (5, 6), (6, 2), (2, 9), (9, 4), (4, 0)] [(7, 8), (8, 3), (3, 10), (10, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
    ·
      exact win_of_checkWitness M [(8, 6), (5, 7), (0, 8)] [(0, 8), (8, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    ·
      exact win_of_checkWitness M [(8, 6), (5, 7), (0, 9)] [(0, 9), (9, 3), (3, 0)] [(7, 8), (8, 6), (6, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    ·
      exact win_of_checkWitness M [(8, 6), (5, 7), (0, 10)] [(0, 10), (10, 0)] [(7, 8), (8, 6), (6, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
  ·
    exact win_of_checkWitness M [(8, 6), (5, 8)] [(0, 5), (5, 8), (8, 3), (3, 0)] [(7, 2), (2, 9), (9, 4), (4, 10), (10, 1), (1, 2)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  ·
    exact win_of_checkWitness M [(8, 6), (5, 9)] [(0, 5), (5, 9), (9, 3), (3, 0)] [(7, 8), (8, 6), (6, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  ·
    exact win_of_checkWitness M [(8, 6), (5, 10)] [(0, 5), (5, 10), (10, 0)] [(7, 8), (8, 6), (6, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)

end PEqualNP.Outside.L_lib_28737

theorem PEqualNP.Outside.L_lib_28737 : (
  let N : List (List ℕ) := [[1, 5], [2, 7], [3, 9], [0, 4], [0, 10], [1, 6], [1, 2], [2, 8], [2, 3], [3, 4], [0, 1]]
  ∀ M : List (List ℕ), M.length = 11 →
    (∀ v : ℕ, v < 11 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 7 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M _ hM
  have hN : ∀ v : ℕ, v < 11 → ∀ w ∈ PEqualNP.Outside.L_lib_28737.baseN.getD v [], w ∈ M.getD v [] :=
    fun v hv => (hM v hv).1
  obtain ⟨w8, hw8, hlt8, hne8, hna8, hnb8⟩ := PEqualNP.Outside.L_lib_28737.exists_extra (M.getD 8 []) 8 2 3 (hM 8 (by decide)).2.1 (hM 8 (by decide)).2.2
  have hcs8 : w8 = 0 ∨ w8 = 1 ∨ w8 = 4 ∨ w8 = 5 ∨ w8 = 6 ∨ w8 = 7 ∨ w8 = 9 ∨ w8 = 10 := by omega
  rcases hcs8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact PEqualNP.Outside.L_lib_28737.branch_8_0 M hM hw8
  · exact PEqualNP.Outside.L_lib_28737.win_of_checkWitness M [(8, 1)] [(0, 5), (5, 6), (6, 2), (2, 3), (3, 0)] [(7, 8), (8, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he; exact hw8) (by decide)
  · exact PEqualNP.Outside.L_lib_28737.win_of_checkWitness M [(8, 4)] [(0, 5), (5, 6), (6, 2), (2, 3), (3, 0)] [(7, 8), (8, 4), (4, 10), (10, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he; exact hw8) (by decide)
  · exact PEqualNP.Outside.L_lib_28737.branch_8_5 M hM hw8
  · exact PEqualNP.Outside.L_lib_28737.branch_8_6 M hM hw8
  · exact PEqualNP.Outside.L_lib_28737.win_of_checkWitness M [(8, 7)] [(0, 1), (1, 2), (2, 3), (3, 0)] [(7, 8), (8, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he; exact hw8) (by decide)
  · exact PEqualNP.Outside.L_lib_28737.win_of_checkWitness M [(8, 9)] [(0, 5), (5, 6), (6, 2), (2, 3), (3, 0)] [(7, 8), (8, 9), (9, 4), (4, 10), (10, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he; exact hw8) (by decide)
  · exact PEqualNP.Outside.L_lib_28737.win_of_checkWitness M [(8, 10)] [(0, 5), (5, 6), (6, 2), (2, 3), (3, 0)] [(7, 8), (8, 10), (10, 1), (1, 7)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he; exact hw8) (by decide)
