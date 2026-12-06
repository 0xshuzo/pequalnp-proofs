import Mathlib.Data.Finset.Card

namespace PEqualNP.Outside.L_lib_28893

def baseN : List (List ℕ) := [[1, 6], [2, 6, 7], [4, 7], [2, 4], [5, 8, 9], [0, 9], [2, 3, 7], [3, 8], [3, 9], [0, 3, 8]]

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
  L.all (fun p => p.1 < 10 && verts.contains p.2 && hasEdge E p.1 p.2)

def checkWitness (E : List (ℕ × ℕ)) (P Q : List (ℕ × ℕ)) : Bool :=
  checkSide E 0 P && checkSide E 3 Q &&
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
    (hN : ∀ v : ℕ, v < 10 → ∀ w ∈ baseN.getD v [], w ∈ M.getD v [])
    (hE : ∀ e ∈ E, e.2 ∈ M.getD e.1 [])
    (u w : ℕ) (hu : u < 10) (h : hasEdge E u w = true) : w ∈ M.getD u [] := by
  simp only [hasEdge, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
  rcases h with h1 | h2
  · exact hN u hu w h1
  · exact hE (u, w) h2

lemma walk_of_checkSide (M : List (List ℕ)) (E : List (ℕ × ℕ)) (start : ℕ) (L : List (ℕ × ℕ))
    (hN : ∀ v : ℕ, v < 10 → ∀ w ∈ baseN.getD v [], w ∈ M.getD v [])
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
    (hN : ∀ v : ℕ, v < 10 → ∀ w ∈ baseN.getD v [], w ∈ M.getD v [])
    (hE : ∀ e ∈ E, e.2 ∈ M.getD e.1 [])
    (hchk : checkWitness E P Q = true) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 3 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  simp only [checkWitness, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not] at hchk
  rcases hchk with ⟨⟨hP, hQ⟩, hdisj⟩
  obtain ⟨hp0, hpmem, hpstep⟩ := walk_of_checkSide M E 0 P hN hE hP
  obtain ⟨hq0, hqmem, hqstep⟩ := walk_of_checkSide M E 3 Q hN hE hQ
  refine ⟨walk 0 P, walk 3 Q, hp0, hq0, fun i => ⟨hpstep i, hqstep i⟩, fun i j heq => ?_⟩
  have h1 := hdisj _ (hpmem i)
  rw [heq] at h1
  exact h1 (hqmem j)

lemma exists_extra (s : List ℕ) (v a b : ℕ)
    (hvalid : ∀ w ∈ s, w < 10 ∧ w ≠ v)
    (hcard : 3 ≤ s.toFinset.card) :
    ∃ w ∈ s, w < 10 ∧ w ≠ v ∧ w ≠ a ∧ w ≠ b := by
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

lemma branch_2_8 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 10 → (∀ w ∈ baseN.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (hw2 : 8 ∈ M.getD 2 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 3 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  have hN : ∀ v : ℕ, v < 10 → ∀ w ∈ baseN.getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  obtain ⟨w7, hw7, hlt7, hne7, hna7, hnb7⟩ := exists_extra (M.getD 7 []) 7 3 8 (hM 7 (by decide)).2.1 (hM 7 (by decide)).2.2
  have hcs7 : w7 = 0 ∨ w7 = 1 ∨ w7 = 2 ∨ w7 = 4 ∨ w7 = 5 ∨ w7 = 6 ∨ w7 = 9 := by omega
  rcases hcs7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  ·
    exact win_of_checkWitness M [(2, 8), (7, 0)] [(0, 1), (1, 7), (7, 0)] [(3, 2), (2, 4), (4, 5), (5, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  ·
    exact win_of_checkWitness M [(2, 8), (7, 1)] [(0, 1), (1, 7), (7, 1)] [(3, 2), (2, 4), (4, 5), (5, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  ·
    exact win_of_checkWitness M [(2, 8), (7, 2)] [(0, 1), (1, 2), (2, 7), (7, 2)] [(3, 4), (4, 5), (5, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  ·
    exact win_of_checkWitness M [(2, 8), (7, 4)] [(0, 1), (1, 7), (7, 4), (4, 5), (5, 0)] [(3, 2), (2, 8), (8, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  ·
    exact win_of_checkWitness M [(2, 8), (7, 5)] [(0, 1), (1, 7), (7, 5), (5, 0)] [(3, 2), (2, 4), (4, 8), (8, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  ·
    exact win_of_checkWitness M [(2, 8), (7, 6)] [(0, 6), (6, 7), (7, 6)] [(3, 2), (2, 4), (4, 5), (5, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  ·
    exact win_of_checkWitness M [(2, 8), (7, 9)] [(0, 1), (1, 7), (7, 9), (9, 0)] [(3, 2), (2, 4), (4, 8), (8, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)

end PEqualNP.Outside.L_lib_28893

theorem PEqualNP.Outside.L_lib_28893 : (
  let N : List (List ℕ) := [[1, 6], [2, 6, 7], [4, 7], [2, 4], [5, 8, 9], [0, 9], [2, 3, 7], [3, 8], [3, 9], [0, 3, 8]]
  ∀ M : List (List ℕ), M.length = 10 →
    (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 3 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M _ hM
  have hN : ∀ v : ℕ, v < 10 → ∀ w ∈ PEqualNP.Outside.L_lib_28893.baseN.getD v [], w ∈ M.getD v [] :=
    fun v hv => (hM v hv).1
  obtain ⟨w2, hw2, hlt2, hne2, hna2, hnb2⟩ := PEqualNP.Outside.L_lib_28893.exists_extra (M.getD 2 []) 2 4 7 (hM 2 (by decide)).2.1 (hM 2 (by decide)).2.2
  have hcs2 : w2 = 0 ∨ w2 = 1 ∨ w2 = 3 ∨ w2 = 5 ∨ w2 = 6 ∨ w2 = 8 ∨ w2 = 9 := by omega
  rcases hcs2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact PEqualNP.Outside.L_lib_28893.win_of_checkWitness M [(2, 0)] [(0, 1), (1, 2), (2, 0)] [(3, 4), (4, 5), (5, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he; exact hw2) (by decide)
  · exact PEqualNP.Outside.L_lib_28893.win_of_checkWitness M [(2, 1)] [(0, 1), (1, 2), (2, 1)] [(3, 4), (4, 5), (5, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he; exact hw2) (by decide)
  · exact PEqualNP.Outside.L_lib_28893.win_of_checkWitness M [(2, 3)] [(0, 1), (1, 7), (7, 8), (8, 9), (9, 0)] [(3, 2), (2, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he; exact hw2) (by decide)
  · exact PEqualNP.Outside.L_lib_28893.win_of_checkWitness M [(2, 5)] [(0, 1), (1, 2), (2, 5), (5, 0)] [(3, 4), (4, 8), (8, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he; exact hw2) (by decide)
  · exact PEqualNP.Outside.L_lib_28893.win_of_checkWitness M [(2, 6)] [(0, 6), (6, 2), (2, 6)] [(3, 4), (4, 5), (5, 9), (9, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he; exact hw2) (by decide)
  · exact PEqualNP.Outside.L_lib_28893.branch_2_8 M hM hw2
  · exact PEqualNP.Outside.L_lib_28893.win_of_checkWitness M [(2, 9)] [(0, 1), (1, 2), (2, 9), (9, 0)] [(3, 4), (4, 8), (8, 3)] hN (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he; exact hw2) (by decide)
