import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29827_aux

def Nd : List (List ℕ) := [[1,7],[2,3],[3,9],[4,5],[5,10],[6,11],[0,12],[1,8],[1,2],[3,4],[5,6],[0,6],[0,1]]

def step (L a k : ℕ) : ℕ := if k + 1 < L then k + 1 else a

def idx (L a : ℕ) (i : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun _ k => step L a k) i

def walk (s : List ℕ) (a : ℕ) (i : ℕ) : ℕ := s.getD (idx s.length a i) 0

theorem idx_lt (L a : ℕ) (ha : a < L) : ∀ i, idx L a i < L
  | 0 => by show 0 < L; omega
  | i + 1 => by
    show step L a (idx L a i) < L
    have := idx_lt L a ha i
    unfold step; split_ifs <;> omega

def known (M : List (List ℕ)) (K : List (ℕ × ℕ)) : Prop := ∀ e ∈ K, e.2 ∈ M.getD e.1 []

def okW (K : List (ℕ × ℕ)) (s : List ℕ) (a : ℕ) : Bool :=
  decide (a < s.length) && (List.range s.length).all (fun k => K.contains (s.getD k 0, s.getD (step s.length a k) 0))

theorem walk_ok (M : List (List ℕ)) (K : List (ℕ × ℕ)) (s : List ℕ) (a : ℕ) (hK : known M K)
    (h : okW K s a = true) : ∀ i, walk s a (i + 1) ∈ M.getD (walk s a i) [] := by
  intro i
  unfold okW at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  have hi := idx_lt s.length a h.1 i
  have := h.2 _ hi
  exact hK (s.getD (idx s.length a i) 0, s.getD (step s.length a (idx s.length a i)) 0) (by simpa using this)

theorem walk_mem (s : List ℕ) (a : ℕ) (ha : a < s.length) (i : ℕ) : walk s a i ∈ s := by
  unfold walk
  rw [List.getD_eq_getElem _ _ (idx_lt _ _ ha i)]
  exact List.getElem_mem _

def disj (s t : List ℕ) : Bool := s.all (fun x => !t.contains x)

theorem win {K : List (ℕ × ℕ)} {M : List (List ℕ)} (s1 : List ℕ) (a1 : ℕ) (s2 : List ℕ) (a2 : ℕ)
    (hK : known M K)
    (h : (okW K s1 a1 && okW K s2 a2 && s1.getD 0 0 == 2 && s2.getD 0 0 == 9 && disj s1 s2) = true) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 9 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have ha1 : a1 < s1.length := by unfold okW at h1; simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1.1
  have ha2 : a2 < s2.length := by unfold okW at h2; simp only [Bool.and_eq_true, decide_eq_true_eq] at h2; exact h2.1
  refine ⟨walk s1 a1, walk s2 a2, h3, h4, fun i => ⟨walk_ok M K s1 a1 hK h1 i, walk_ok M K s2 a2 hK h2 i⟩, ?_⟩
  intro i j hij
  have m1 := walk_mem s1 a1 ha1 i
  have m2 := walk_mem s2 a2 ha2 j
  unfold disj at h5
  rw [List.all_eq_true] at h5
  have := h5 _ m1
  rw [hij] at this
  simp [List.contains_iff_mem] at this
  exact this m2

theorem consK {M : List (List ℕ)} {K : List (ℕ × ℕ)} {v w : ℕ} (hK : known M K) (hw : w ∈ M.getD v []) :
    known M ((v, w) :: K) := by
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact hw
  · exact hK e he

theorem nlen : ∀ v, v < 13 → (Nd.getD v []).toFinset.card ≤ 2 := by decide

theorem ext {M : List (List ℕ)}
    (hM : ∀ v : ℕ, v < 13 → (∀ w ∈ Nd.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧
      3 ≤ (M.getD v []).toFinset.card) (v : ℕ) (hv : v < 13) :
    ∃ w, w ∈ M.getD v [] ∧ w < 13 ∧ w ≠ v ∧ w ∉ Nd.getD v [] := by
  by_contra hc
  push_neg at hc
  have hsub : (M.getD v []).toFinset ⊆ (Nd.getD v []).toFinset := by
    intro w hw
    rw [List.mem_toFinset] at hw ⊢
    have := (hM v hv).2.1 w hw
    exact hc w hw this.1 this.2
  have := Finset.card_le_card hsub
  have := nlen v hv
  have := (hM v hv).2.2
  omega

def K0 : List (ℕ × ℕ) := (List.range 13).flatMap (fun v => (Nd.getD v []).map (fun w => (v, w)))

theorem known0 {M : List (List ℕ)}
    (hM : ∀ v : ℕ, v < 13 → (∀ w ∈ Nd.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧
      3 ≤ (M.getD v []).toFinset.card) : known M K0 := by
  intro e he
  unfold K0 at he
  simp only [List.mem_flatMap, List.mem_range, List.mem_map] at he
  obtain ⟨v, hv, w, hw, rfl⟩ := he
  exact (hM v hv).1 w hw

set_option maxHeartbeats 0 in
theorem main (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 13 → (∀ w ∈ Nd.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧
      3 ≤ (M.getD v []).toFinset.card) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 9 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  have hK := known0 hM
  obtain ⟨w1, hw1, hl1, hn1, hN1⟩ := ext hM 1 (by decide)
  interval_cases w1
  · have hK := consK hK hw1
    obtain ⟨w2, hw2, hl2, hn2, hN2⟩ := ext hM 2 (by decide)
    interval_cases w2
    · have hK := consK hK hw2
      exact win [2,0,7,8] 0 [9,3,4,5,6,12,1] 1 hK (by decide)
    · have hK := consK hK hw2
      obtain ⟨w8, hw8, hl8, hn8, hN8⟩ := ext hM 8 (by decide)
      interval_cases w8
      · have hK := consK hK hw8
        exact win [2,1] 0 [9,3,4,5,6,0,7,8] 5 hK (by decide)
      · exact absurd (by decide) hN8
      · exact absurd (by decide) hN8
      · have hK := consK hK hw8
        exact win [2,1] 0 [9,3,4,5,6,0,7,8] 1 hK (by decide)
      · have hK := consK hK hw8
        exact win [2,1] 0 [9,3,4,5,6,0,7,8] 2 hK (by decide)
      · have hK := consK hK hw8
        exact win [2,1] 0 [9,3,4,5,6,0,7,8] 3 hK (by decide)
      · have hK := consK hK hw8
        exact win [2,1] 0 [9,3,4,5,6,0,7,8] 4 hK (by decide)
      · have hK := consK hK hw8
        exact win [2,1] 0 [9,3,4,5,6,0,7,8] 6 hK (by decide)
      · exact absurd rfl hn8
      · have hK := consK hK hw8
        exact win [2,1] 0 [9,3,4,5,6,0,7,8] 0 hK (by decide)
      · have hK := consK hK hw8
        exact win [2,1] 0 [9,3,4,5,6,0,7,8,10] 3 hK (by decide)
      · have hK := consK hK hw8
        exact win [2,1] 0 [9,3,4,5,6,0,7,8,11] 5 hK (by decide)
      · have hK := consK hK hw8
        exact win [2,1] 0 [9,3,4,5,6,0,7,8,12] 5 hK (by decide)
    · exact absurd rfl hn2
    · exact absurd (by decide) hN2
    · have hK := consK hK hw2
      obtain ⟨w3, hw3, hl3, hn3, hN3⟩ := ext hM 3 (by decide)
      interval_cases w3
      · have hK := consK hK hw3
        obtain ⟨w11, hw11, hl11, hn11, hN11⟩ := ext hM 11 (by decide)
        interval_cases w11
        · exact absurd (by decide) hN11
        · have hK := consK hK hw11
          exact win [2,4,10,6,0,7,8] 0 [9,3,5,11,1] 1 hK (by decide)
        · have hK := consK hK hw11
          exact win [2,3,5,11] 0 [9,4,10,6,0,1] 4 hK (by decide)
        · have hK := consK hK hw11
          exact win [2,3,5,11] 1 [9,4,10,6,0,1] 4 hK (by decide)
        · have hK := consK hK hw11
          exact win [2,3,0,1] 0 [9,4,5,11] 1 hK (by decide)
        · have hK := consK hK hw11
          exact win [2,3,5,11] 2 [9,4,10,6,0,1] 4 hK (by decide)
        · exact absurd (by decide) hN11
        · have hK := consK hK hw11
          exact win [2,3,5,11,7,8] 0 [9,4,10,6,0,1] 4 hK (by decide)
        · have hK := consK hK hw11
          exact win [2,3,5,11,8] 0 [9,4,10,6,0,1] 4 hK (by decide)
        · have hK := consK hK hw11
          exact win [2,3,0,1] 0 [9,4,5,11] 0 hK (by decide)
        · have hK := consK hK hw11
          exact win [2,3,0,1] 0 [9,4,5,11,10] 2 hK (by decide)
        · exact absurd rfl hn11
        · have hK := consK hK hw11
          exact win [2,4,10,6,0,7,8] 0 [9,3,5,11,12,1] 1 hK (by decide)
      · have hK := consK hK hw3
        exact win [2,4,5,6,0,7,8] 0 [9,3,1] 1 hK (by decide)
      · have hK := consK hK hw3
        exact win [2,3] 0 [9,4,5,6,0,1] 4 hK (by decide)
      · exact absurd rfl hn3
      · exact absurd (by decide) hN3
      · exact absurd (by decide) hN3
      · have hK := consK hK hw3
        exact win [2,4,5,11,0,7,8] 0 [9,3,6,12,1] 1 hK (by decide)
      · have hK := consK hK hw3
        exact win [2,3,7,8] 0 [9,4,5,6,0,1] 4 hK (by decide)
      · have hK := consK hK hw3
        exact win [2,3,8] 0 [9,4,5,6,0,1] 4 hK (by decide)
      · have hK := consK hK hw3
        exact win [2,4,5,6,0,1] 0 [9,3] 0 hK (by decide)
      · have hK := consK hK hw3
        exact win [2,4,5,11,0,7,8] 0 [9,3,10,6,12,1] 1 hK (by decide)
      · have hK := consK hK hw3
        obtain ⟨w5, hw5, hl5, hn5, hN5⟩ := ext hM 5 (by decide)
        interval_cases w5
        · have hK := consK hK hw5
          exact win [2,4,5,0,7,8] 0 [9,3,11,6,12,1] 1 hK (by decide)
        · have hK := consK hK hw5
          exact win [2,4,10,6,0,7,8] 0 [9,3,5,1] 1 hK (by decide)
        · have hK := consK hK hw5
          exact win [2,3,5] 0 [9,4,10,6,0,1] 4 hK (by decide)
        · have hK := consK hK hw5
          exact win [2,3,5] 1 [9,4,10,6,0,1] 4 hK (by decide)
        · have hK := consK hK hw5
          exact win [2,3,11,0,1] 0 [9,4,5] 1 hK (by decide)
        · exact absurd rfl hn5
        · exact absurd (by decide) hN5
        · have hK := consK hK hw5
          exact win [2,3,5,7,8] 0 [9,4,10,6,0,1] 4 hK (by decide)
        · have hK := consK hK hw5
          exact win [2,3,5,8] 0 [9,4,10,6,0,1] 4 hK (by decide)
        · have hK := consK hK hw5
          exact win [2,3,11,0,1] 0 [9,4,5] 0 hK (by decide)
        · have hK := consK hK hw5
          exact win [2,3,11,0,1] 0 [9,4,5,10] 2 hK (by decide)
        · exact absurd (by decide) hN5
        · have hK := consK hK hw5
          exact win [2,4,10,6,0,7,8] 0 [9,3,5,12,1] 1 hK (by decide)
      · have hK := consK hK hw3
        exact win [2,4,5,6,0,7,8] 0 [9,3,12,1] 1 hK (by decide)
    · have hK := consK hK hw2
      exact win [2,5,11,0,7,8] 0 [9,3,4,10,6,12,1] 1 hK (by decide)
    · have hK := consK hK hw2
      obtain ⟨w11, hw11, hl11, hn11, hN11⟩ := ext hM 11 (by decide)
      interval_cases w11
      · exact absurd (by decide) hN11
      · have hK := consK hK hw11
        exact win [2,6,0,7,8] 0 [9,3,4,5,11,1] 1 hK (by decide)
      · have hK := consK hK hw11
        exact win [2,3,5,11] 0 [9,4,10,6,0,1] 4 hK (by decide)
      · have hK := consK hK hw11
        exact win [2,3,5,11] 1 [9,4,10,6,0,1] 4 hK (by decide)
      · have hK := consK hK hw11
        exact win [2,6,0,1] 0 [9,3,4,5,11] 2 hK (by decide)
      · have hK := consK hK hw11
        exact win [2,3,5,11] 2 [9,4,10,6,0,1] 4 hK (by decide)
      · exact absurd (by decide) hN11
      · have hK := consK hK hw11
        exact win [2,3,5,11,7,8] 0 [9,4,10,6,0,1] 4 hK (by decide)
      · have hK := consK hK hw11
        exact win [2,3,5,11,8] 0 [9,4,10,6,0,1] 4 hK (by decide)
      · have hK := consK hK hw11
        exact win [2,6,0,1] 0 [9,3,4,5,11] 0 hK (by decide)
      · have hK := consK hK hw11
        exact win [2,6,0,1] 0 [9,3,4,5,11,10] 3 hK (by decide)
      · exact absurd rfl hn11
      · have hK := consK hK hw11
        exact win [2,6,0,7,8] 0 [9,3,4,5,11,12,1] 1 hK (by decide)
    · have hK := consK hK hw2
      exact win [2,7,8] 0 [9,3,4,5,6,0,1] 1 hK (by decide)
    · have hK := consK hK hw2
      exact win [2,8] 0 [9,3,4,5,6,0,1] 1 hK (by decide)
    · exact absurd (by decide) hN2
    · have hK := consK hK hw2
      obtain ⟨w11, hw11, hl11, hn11, hN11⟩ := ext hM 11 (by decide)
      interval_cases w11
      · exact absurd (by decide) hN11
      · have hK := consK hK hw11
        exact win [2,10,6,0,7,8] 0 [9,3,4,5,11,1] 1 hK (by decide)
      · have hK := consK hK hw11
        exact win [2,3,5,11] 0 [9,4,10,6,0,1] 4 hK (by decide)
      · have hK := consK hK hw11
        exact win [2,3,5,11] 1 [9,4,10,6,0,1] 4 hK (by decide)
      · have hK := consK hK hw11
        exact win [2,10,6,0,1] 0 [9,3,4,5,11] 2 hK (by decide)
      · have hK := consK hK hw11
        exact win [2,3,5,11] 2 [9,4,10,6,0,1] 4 hK (by decide)
      · exact absurd (by decide) hN11
      · have hK := consK hK hw11
        exact win [2,3,5,11,7,8] 0 [9,4,10,6,0,1] 4 hK (by decide)
      · have hK := consK hK hw11
        exact win [2,3,5,11,8] 0 [9,4,10,6,0,1] 4 hK (by decide)
      · have hK := consK hK hw11
        exact win [2,10,6,0,1] 0 [9,3,4,5,11] 0 hK (by decide)
      · have hK := consK hK hw11
        obtain ⟨w3, hw3, hl3, hn3, hN3⟩ := ext hM 3 (by decide)
        interval_cases w3
        · have hK := consK hK hw3
          exact win [2,3,0,1] 0 [9,4,5,11,10] 2 hK (by decide)
        · have hK := consK hK hw3
          exact win [2,3,1] 0 [9,4,5,11,10] 2 hK (by decide)
        · have hK := consK hK hw3
          exact win [2,3] 0 [9,4,5,6,0,1] 4 hK (by decide)
        · exact absurd rfl hn3
        · exact absurd (by decide) hN3
        · exact absurd (by decide) hN3
        · have hK := consK hK hw3
          exact win [2,3,6,0,1] 0 [9,4,5,11,10] 2 hK (by decide)
        · have hK := consK hK hw3
          exact win [2,3,7,1] 0 [9,4,5,11,10] 2 hK (by decide)
        · have hK := consK hK hw3
          exact win [2,3,8,1] 0 [9,4,5,11,10] 2 hK (by decide)
        · have hK := consK hK hw3
          exact win [2,10,5,6,0,1] 0 [9,3] 0 hK (by decide)
        · have hK := consK hK hw3
          obtain ⟨w4, hw4, hl4, hn4, hN4⟩ := ext hM 4 (by decide)
          interval_cases w4
          · have hK := consK hK hw4
            exact win [2,3,5,11,10] 2 [9,4,0,1] 2 hK (by decide)
          · have hK := consK hK hw4
            exact win [2,3,5,11,10] 2 [9,4,1,0] 2 hK (by decide)
          · have hK := consK hK hw4
            obtain ⟨w9, hw9, hl9, hn9, hN9⟩ := ext hM 9 (by decide)
            interval_cases w9
            · have hK := consK hK hw9
              exact win [2,3,4,5,11,10] 3 [9,0,1] 1 hK (by decide)
            · have hK := consK hK hw9
              exact win [2,3,4,5,11,10] 3 [9,1,0] 1 hK (by decide)
            · have hK := consK hK hw9
              obtain ⟨w5, hw5, hl5, hn5, hN5⟩ := ext hM 5 (by decide)
              interval_cases w5
              · have hK := consK hK hw5
                obtain ⟨w12, hw12, hl12, hn12, hN12⟩ := ext hM 12 (by decide)
                interval_cases w12
                · exact absurd (by decide) hN12
                · exact absurd (by decide) hN12
                · have hK := consK hK hw12
                  exact win [2,3,10,6,12] 0 [9,4,5,11,0,1] 4 hK (by decide)
                · have hK := consK hK hw12
                  exact win [2,3,10,6,12] 1 [9,4,5,11,0,1] 4 hK (by decide)
                · have hK := consK hK hw12
                  exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 1 hK (by decide)
                · have hK := consK hK hw12
                  obtain ⟨w10, hw10, hl10, hn10, hN10⟩ := ext hM 10 (by decide)
                  interval_cases w10
                  · have hK := consK hK hw10
                    exact win [2,3,5,6,12] 2 [9,4,10,0,1] 3 hK (by decide)
                  · have hK := consK hK hw10
                    exact win [2,3,5,6,12] 2 [9,4,10,1,0] 3 hK (by decide)
                  · have hK := consK hK hw10
                    exact win [2,3,10] 0 [9,4,5,6,0,1] 4 hK (by decide)
                  · have hK := consK hK hw10
                    exact win [2,3,10] 1 [9,4,5,6,0,1] 4 hK (by decide)
                  · have hK := consK hK hw10
                    exact win [2,3,5,6,0,1] 0 [9,4,10] 1 hK (by decide)
                  · exact absurd (by decide) hN10
                  · exact absurd (by decide) hN10
                  · have hK := consK hK hw10
                    exact win [2,3,5,6,12] 2 [9,4,10,7,1,0] 4 hK (by decide)
                  · have hK := consK hK hw10
                    exact win [2,3,5,6,12] 2 [9,4,10,8,1,0] 4 hK (by decide)
                  · have hK := consK hK hw10
                    exact win [2,3,5,6,0,1] 0 [9,4,10] 0 hK (by decide)
                  · exact absurd rfl hn10
                  · have hK := consK hK hw10
                    exact win [2,3,5,6,0,1] 0 [9,4,10,11] 2 hK (by decide)
                  · have hK := consK hK hw10
                    obtain ⟨w6, hw6, hl6, hn6, hN6⟩ := ext hM 6 (by decide)
                    interval_cases w6
                    · exact absurd (by decide) hN6
                    · have hK := consK hK hw6
                      exact win [2,10,12,0,7,8] 0 [9,3,4,5,6,1] 1 hK (by decide)
                    · have hK := consK hK hw6
                      exact win [2,3,5,6] 0 [9,4,10,12,0,1] 4 hK (by decide)
                    · have hK := consK hK hw6
                      exact win [2,3,5,6] 1 [9,4,10,12,0,1] 4 hK (by decide)
                    · have hK := consK hK hw6
                      exact win [2,3,5,11,0,1] 0 [9,4,10,6] 1 hK (by decide)
                    · have hK := consK hK hw6
                      exact win [2,3,5,6] 2 [9,4,10,12,0,1] 4 hK (by decide)
                    · exact absurd rfl hn6
                    · have hK := consK hK hw6
                      exact win [2,3,5,6,7,8] 0 [9,4,10,12,0,1] 4 hK (by decide)
                    · have hK := consK hK hw6
                      exact win [2,3,5,6,8] 0 [9,4,10,12,0,1] 4 hK (by decide)
                    · have hK := consK hK hw6
                      exact win [2,3,5,11,0,1] 0 [9,4,10,6] 0 hK (by decide)
                    · have hK := consK hK hw6
                      exact win [2,3,5,11,0,1] 0 [9,4,10,6] 2 hK (by decide)
                    · have hK := consK hK hw6
                      exact win [2,3,5,6,11] 3 [9,4,10,12,0,1] 4 hK (by decide)
                    · exact absurd (by decide) hN6
                · have hK := consK hK hw12
                  exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 3 hK (by decide)
                · have hK := consK hK hw12
                  exact win [2,3,10,6,12,7,8] 0 [9,4,5,11,0,1] 4 hK (by decide)
                · have hK := consK hK hw12
                  exact win [2,3,10,6,12,8] 0 [9,4,5,11,0,1] 4 hK (by decide)
                · have hK := consK hK hw12
                  exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 0 hK (by decide)
                · have hK := consK hK hw12
                  exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 2 hK (by decide)
                · have hK := consK hK hw12
                  exact win [2,3,5,0,1] 0 [9,4,10,6,12,11] 3 hK (by decide)
                · exact absurd rfl hn12
              · have hK := consK hK hw5
                exact win [2,10,6,0,7,8] 0 [9,3,4,5,1] 1 hK (by decide)
              · have hK := consK hK hw5
                exact win [2,3,5] 0 [9,4,10,6,0,1] 4 hK (by decide)
              · have hK := consK hK hw5
                exact win [2,3,5] 1 [9,4,10,6,0,1] 4 hK (by decide)
              · have hK := consK hK hw5
                exact win [2,3,10,6,0,1] 0 [9,4,5] 1 hK (by decide)
              · exact absurd rfl hn5
              · exact absurd (by decide) hN5
              · have hK := consK hK hw5
                exact win [2,3,5,7,8] 0 [9,4,10,6,0,1] 4 hK (by decide)
              · have hK := consK hK hw5
                exact win [2,3,5,8] 0 [9,4,10,6,0,1] 4 hK (by decide)
              · have hK := consK hK hw5
                exact win [2,3,10,6,0,1] 0 [9,4,5] 0 hK (by decide)
              · have hK := consK hK hw5
                obtain ⟨w10, hw10, hl10, hn10, hN10⟩ := ext hM 10 (by decide)
                interval_cases w10
                · have hK := consK hK hw10
                  exact win [2,10,0,7,8] 0 [9,3,4,5,6,12,1] 1 hK (by decide)
                · have hK := consK hK hw10
                  obtain ⟨w12, hw12, hl12, hn12, hN12⟩ := ext hM 12 (by decide)
                  interval_cases w12
                  · exact absurd (by decide) hN12
                  · exact absurd (by decide) hN12
                  · have hK := consK hK hw12
                    exact win [2,3,5,6,12] 0 [9,4,10,1,0] 3 hK (by decide)
                  · have hK := consK hK hw12
                    exact win [2,3,5,6,12] 1 [9,4,10,1,0] 3 hK (by decide)
                  · have hK := consK hK hw12
                    exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 1 hK (by decide)
                  · have hK := consK hK hw12
                    exact win [2,3,5,6,12] 2 [9,4,10,1,0] 3 hK (by decide)
                  · have hK := consK hK hw12
                    exact win [2,3,5,6,12] 3 [9,4,10,1,0] 3 hK (by decide)
                  · have hK := consK hK hw12
                    exact win [2,3,5,6,12,7,8] 0 [9,4,10,1,0] 3 hK (by decide)
                  · have hK := consK hK hw12
                    exact win [2,3,5,6,12,8] 0 [9,4,10,1,0] 3 hK (by decide)
                  · have hK := consK hK hw12
                    exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 0 hK (by decide)
                  · have hK := consK hK hw12
                    exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 2 hK (by decide)
                  · have hK := consK hK hw12
                    exact win [2,3,5,6,12,11] 3 [9,4,10,1,0] 3 hK (by decide)
                  · exact absurd rfl hn12
                · have hK := consK hK hw10
                  exact win [2,3,10] 0 [9,4,5,6,0,1] 4 hK (by decide)
                · have hK := consK hK hw10
                  exact win [2,3,10] 1 [9,4,5,6,0,1] 4 hK (by decide)
                · have hK := consK hK hw10
                  exact win [2,3,5,6,0,1] 0 [9,4,10] 1 hK (by decide)
                · exact absurd (by decide) hN10
                · exact absurd (by decide) hN10
                · have hK := consK hK hw10
                  exact win [2,3,10,7,8] 0 [9,4,5,6,0,1] 4 hK (by decide)
                · have hK := consK hK hw10
                  exact win [2,3,10,8] 0 [9,4,5,6,0,1] 4 hK (by decide)
                · have hK := consK hK hw10
                  exact win [2,3,5,6,0,1] 0 [9,4,10] 0 hK (by decide)
                · exact absurd rfl hn10
                · have hK := consK hK hw10
                  exact win [2,3,5,6,0,1] 0 [9,4,10,11] 2 hK (by decide)
                · have hK := consK hK hw10
                  obtain ⟨w6, hw6, hl6, hn6, hN6⟩ := ext hM 6 (by decide)
                  interval_cases w6
                  · exact absurd (by decide) hN6
                  · have hK := consK hK hw6
                    exact win [2,10,12,0,7,8] 0 [9,3,4,5,6,1] 1 hK (by decide)
                  · have hK := consK hK hw6
                    exact win [2,3,5,6] 0 [9,4,10,12,0,1] 4 hK (by decide)
                  · have hK := consK hK hw6
                    exact win [2,3,5,6] 1 [9,4,10,12,0,1] 4 hK (by decide)
                  · have hK := consK hK hw6
                    exact win [2,3,5,11,0,1] 0 [9,4,10,6] 1 hK (by decide)
                  · have hK := consK hK hw6
                    exact win [2,3,5,6] 2 [9,4,10,12,0,1] 4 hK (by decide)
                  · exact absurd rfl hn6
                  · have hK := consK hK hw6
                    exact win [2,3,5,6,7,8] 0 [9,4,10,12,0,1] 4 hK (by decide)
                  · have hK := consK hK hw6
                    exact win [2,3,5,6,8] 0 [9,4,10,12,0,1] 4 hK (by decide)
                  · have hK := consK hK hw6
                    exact win [2,3,5,11,0,1] 0 [9,4,10,6] 0 hK (by decide)
                  · have hK := consK hK hw6
                    exact win [2,3,5,11,0,1] 0 [9,4,10,6] 2 hK (by decide)
                  · have hK := consK hK hw6
                    exact win [2,3,5,6,11] 3 [9,4,10,12,0,1] 4 hK (by decide)
                  · exact absurd (by decide) hN6
              · exact absurd (by decide) hN5
              · have hK := consK hK hw5
                exact win [2,10,6,0,7,8] 0 [9,3,4,5,12,1] 1 hK (by decide)
            · exact absurd (by decide) hN9
            · exact absurd (by decide) hN9
            · have hK := consK hK hw9
              exact win [2,3,4] 0 [9,5,6,0,1] 3 hK (by decide)
            · have hK := consK hK hw9
              exact win [2,3,4,5,11,10] 3 [9,6,0,1] 2 hK (by decide)
            · have hK := consK hK hw9
              exact win [2,3,4,5,11,10] 3 [9,7,1,0] 2 hK (by decide)
            · have hK := consK hK hw9
              exact win [2,3,4,5,11,10] 3 [9,8,1,0] 2 hK (by decide)
            · exact absurd rfl hn9
            · have hK := consK hK hw9
              exact win [2,3,4] 0 [9,10,5,6,0,1] 4 hK (by decide)
            · have hK := consK hK hw9
              exact win [2,3,4] 0 [9,11,0,1] 2 hK (by decide)
            · have hK := consK hK hw9
              exact win [2,3,4,5,11,10] 3 [9,12,0,1] 2 hK (by decide)
          · have hK := consK hK hw4
            exact win [2,10,5,6,0,1] 0 [9,3,4] 1 hK (by decide)
          · exact absurd rfl hn4
          · exact absurd (by decide) hN4
          · have hK := consK hK hw4
            exact win [2,3,5,11,10] 2 [9,4,6,0,1] 3 hK (by decide)
          · have hK := consK hK hw4
            exact win [2,3,5,11,10] 2 [9,4,7,1,0] 3 hK (by decide)
          · have hK := consK hK hw4
            exact win [2,3,5,11,10] 2 [9,4,8,1,0] 3 hK (by decide)
          · have hK := consK hK hw4
            exact win [2,3,5,6,0,1] 0 [9,4] 0 hK (by decide)
          · exact absurd (by decide) hN4
          · have hK := consK hK hw4
            obtain ⟨w5, hw5, hl5, hn5, hN5⟩ := ext hM 5 (by decide)
            interval_cases w5
            · have hK := consK hK hw5
              exact win [2,10,5,0,7,8] 0 [9,3,4,11,6,12,1] 1 hK (by decide)
            · have hK := consK hK hw5
              exact win [2,10,6,0,7,8] 0 [9,3,4,5,1] 1 hK (by decide)
            · have hK := consK hK hw5
              exact win [2,3,5] 0 [9,4,10,6,0,1] 4 hK (by decide)
            · have hK := consK hK hw5
              exact win [2,3,5] 1 [9,4,10,6,0,1] 4 hK (by decide)
            · have hK := consK hK hw5
              exact win [2,3,10,6,0,1] 0 [9,4,5] 1 hK (by decide)
            · exact absurd rfl hn5
            · exact absurd (by decide) hN5
            · have hK := consK hK hw5
              exact win [2,3,5,7,8] 0 [9,4,10,6,0,1] 4 hK (by decide)
            · have hK := consK hK hw5
              exact win [2,3,5,8] 0 [9,4,10,6,0,1] 4 hK (by decide)
            · have hK := consK hK hw5
              exact win [2,3,10,6,0,1] 0 [9,4,5] 0 hK (by decide)
            · have hK := consK hK hw5
              exact win [2,3,5,10] 2 [9,4,11,0,1] 3 hK (by decide)
            · exact absurd (by decide) hN5
            · have hK := consK hK hw5
              exact win [2,10,6,0,7,8] 0 [9,3,4,5,12,1] 1 hK (by decide)
          · have hK := consK hK hw4
            exact win [2,3,5,11,10] 2 [9,4,12,0,1] 3 hK (by decide)
        · have hK := consK hK hw3
          obtain ⟨w5, hw5, hl5, hn5, hN5⟩ := ext hM 5 (by decide)
          interval_cases w5
          · have hK := consK hK hw5
            exact win [2,10,5,0,7,8] 0 [9,3,11,6,12,1] 1 hK (by decide)
          · have hK := consK hK hw5
            exact win [2,10,6,0,7,8] 0 [9,3,4,5,1] 1 hK (by decide)
          · have hK := consK hK hw5
            exact win [2,3,5] 0 [9,4,10,6,0,1] 4 hK (by decide)
          · have hK := consK hK hw5
            exact win [2,3,5] 1 [9,4,10,6,0,1] 4 hK (by decide)
          · have hK := consK hK hw5
            exact win [2,3,11,0,1] 0 [9,4,5] 1 hK (by decide)
          · exact absurd rfl hn5
          · exact absurd (by decide) hN5
          · have hK := consK hK hw5
            exact win [2,3,5,7,8] 0 [9,4,10,6,0,1] 4 hK (by decide)
          · have hK := consK hK hw5
            exact win [2,3,5,8] 0 [9,4,10,6,0,1] 4 hK (by decide)
          · have hK := consK hK hw5
            exact win [2,3,11,0,1] 0 [9,4,5] 0 hK (by decide)
          · have hK := consK hK hw5
            exact win [2,3,11,0,1] 0 [9,4,5,10] 2 hK (by decide)
          · exact absurd (by decide) hN5
          · have hK := consK hK hw5
            exact win [2,10,6,0,7,8] 0 [9,3,4,5,12,1] 1 hK (by decide)
        · have hK := consK hK hw3
          exact win [2,3,12,0,1] 0 [9,4,5,11,10] 2 hK (by decide)
      · exact absurd rfl hn11
      · have hK := consK hK hw11
        exact win [2,10,6,0,7,8] 0 [9,3,4,5,11,12,1] 1 hK (by decide)
    · have hK := consK hK hw2
      exact win [2,11,0,7,8] 0 [9,3,4,5,6,12,1] 1 hK (by decide)
    · have hK := consK hK hw2
      obtain ⟨w8, hw8, hl8, hn8, hN8⟩ := ext hM 8 (by decide)
      interval_cases w8
      · have hK := consK hK hw8
        exact win [2,12,1] 0 [9,3,4,5,6,0,7,8] 5 hK (by decide)
      · exact absurd (by decide) hN8
      · exact absurd (by decide) hN8
      · have hK := consK hK hw8
        exact win [2,12,1] 0 [9,3,4,5,6,0,7,8] 1 hK (by decide)
      · have hK := consK hK hw8
        exact win [2,12,1] 0 [9,3,4,5,6,0,7,8] 2 hK (by decide)
      · have hK := consK hK hw8
        exact win [2,12,1] 0 [9,3,4,5,6,0,7,8] 3 hK (by decide)
      · have hK := consK hK hw8
        exact win [2,12,1] 0 [9,3,4,5,6,0,7,8] 4 hK (by decide)
      · have hK := consK hK hw8
        exact win [2,12,1] 0 [9,3,4,5,6,0,7,8] 6 hK (by decide)
      · exact absurd rfl hn8
      · have hK := consK hK hw8
        exact win [2,12,1] 0 [9,3,4,5,6,0,7,8] 0 hK (by decide)
      · have hK := consK hK hw8
        exact win [2,12,1] 0 [9,3,4,5,6,0,7,8,10] 3 hK (by decide)
      · have hK := consK hK hw8
        exact win [2,12,1] 0 [9,3,4,5,6,0,7,8,11] 5 hK (by decide)
      · have hK := consK hK hw8
        obtain ⟨w11, hw11, hl11, hn11, hN11⟩ := ext hM 11 (by decide)
        interval_cases w11
        · exact absurd (by decide) hN11
        · have hK := consK hK hw11
          exact win [2,3,5,11,1] 0 [9,4,10,6,0,7,8,12] 4 hK (by decide)
        · have hK := consK hK hw11
          exact win [2,3,5,11] 0 [9,4,10,6,0,1] 4 hK (by decide)
        · have hK := consK hK hw11
          exact win [2,3,5,11] 1 [9,4,10,6,0,1] 4 hK (by decide)
        · have hK := consK hK hw11
          exact win [2,12,0,1] 0 [9,3,4,5,11] 2 hK (by decide)
        · have hK := consK hK hw11
          exact win [2,3,5,11] 2 [9,4,10,6,0,1] 4 hK (by decide)
        · exact absurd (by decide) hN11
        · have hK := consK hK hw11
          exact win [2,3,5,11,7,8] 0 [9,4,10,6,0,1] 4 hK (by decide)
        · have hK := consK hK hw11
          exact win [2,3,5,11,8] 0 [9,4,10,6,0,1] 4 hK (by decide)
        · have hK := consK hK hw11
          exact win [2,12,0,1] 0 [9,3,4,5,11] 0 hK (by decide)
        · have hK := consK hK hw11
          exact win [2,12,0,1] 0 [9,3,4,5,11,10] 3 hK (by decide)
        · exact absurd rfl hn11
        · have hK := consK hK hw11
          obtain ⟨w12, hw12, hl12, hn12, hN12⟩ := ext hM 12 (by decide)
          interval_cases w12
          · exact absurd (by decide) hN12
          · exact absurd (by decide) hN12
          · have hK := consK hK hw12
            exact win [2,3,5,11,12] 0 [9,4,10,6,0,1] 4 hK (by decide)
          · have hK := consK hK hw12
            exact win [2,3,5,11,12] 1 [9,4,10,6,0,1] 4 hK (by decide)
          · have hK := consK hK hw12
            exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 1 hK (by decide)
          · have hK := consK hK hw12
            exact win [2,3,5,11,12] 2 [9,4,10,6,0,1] 4 hK (by decide)
          · have hK := consK hK hw12
            exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 3 hK (by decide)
          · have hK := consK hK hw12
            exact win [2,3,5,11,0,1] 0 [9,4,10,6,12,7,8] 4 hK (by decide)
          · have hK := consK hK hw12
            exact win [2,3,5,11,0,1] 0 [9,4,10,6,12,8] 4 hK (by decide)
          · have hK := consK hK hw12
            exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 0 hK (by decide)
          · have hK := consK hK hw12
            exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 2 hK (by decide)
          · have hK := consK hK hw12
            exact win [2,3,5,11,12] 3 [9,4,10,6,0,1] 4 hK (by decide)
          · exact absurd rfl hn12
  · exact absurd rfl hn1
  · exact absurd (by decide) hN1
  · exact absurd (by decide) hN1
  · have hK := consK hK hw1
    exact win [2,3,5,11,0,7,8] 0 [9,4,10,6,12,1] 1 hK (by decide)
  · have hK := consK hK hw1
    obtain ⟨w2, hw2, hl2, hn2, hN2⟩ := ext hM 2 (by decide)
    interval_cases w2
    · have hK := consK hK hw2
      exact win [2,0,7,8] 0 [9,3,4,5,6,12,1] 1 hK (by decide)
    · have hK := consK hK hw2
      obtain ⟨w8, hw8, hl8, hn8, hN8⟩ := ext hM 8 (by decide)
      interval_cases w8
      · have hK := consK hK hw8
        exact win [2,1] 0 [9,3,4,5,6,0,7,8] 5 hK (by decide)
      · exact absurd (by decide) hN8
      · exact absurd (by decide) hN8
      · have hK := consK hK hw8
        exact win [2,1] 0 [9,3,4,5,6,0,7,8] 1 hK (by decide)
      · have hK := consK hK hw8
        exact win [2,1] 0 [9,3,4,5,6,0,7,8] 2 hK (by decide)
      · have hK := consK hK hw8
        exact win [2,1] 0 [9,3,4,5,6,0,7,8] 3 hK (by decide)
      · have hK := consK hK hw8
        exact win [2,1] 0 [9,3,4,5,6,0,7,8] 4 hK (by decide)
      · have hK := consK hK hw8
        exact win [2,1] 0 [9,3,4,5,6,0,7,8] 6 hK (by decide)
      · exact absurd rfl hn8
      · have hK := consK hK hw8
        exact win [2,1] 0 [9,3,4,5,6,0,7,8] 0 hK (by decide)
      · have hK := consK hK hw8
        exact win [2,1] 0 [9,3,4,5,6,0,7,8,10] 3 hK (by decide)
      · have hK := consK hK hw8
        exact win [2,1] 0 [9,3,4,5,6,0,7,8,11] 5 hK (by decide)
      · have hK := consK hK hw8
        exact win [2,1] 0 [9,3,4,5,6,0,7,8,12] 5 hK (by decide)
    · exact absurd rfl hn2
    · exact absurd (by decide) hN2
    · have hK := consK hK hw2
      obtain ⟨w3, hw3, hl3, hn3, hN3⟩ := ext hM 3 (by decide)
      interval_cases w3
      · have hK := consK hK hw3
        exact win [2,3,0,7,8] 0 [9,4,5,6,12,1] 2 hK (by decide)
      · have hK := consK hK hw3
        exact win [2,4,5,6,0,7,8] 0 [9,3,1] 1 hK (by decide)
      · have hK := consK hK hw3
        exact win [2,3] 0 [9,4,5,6,0,1] 2 hK (by decide)
      · exact absurd rfl hn3
      · exact absurd (by decide) hN3
      · exact absurd (by decide) hN3
      · have hK := consK hK hw3
        exact win [2,4,5,11,0,7,8] 0 [9,3,6,12,1] 1 hK (by decide)
      · have hK := consK hK hw3
        exact win [2,3,7,8] 0 [9,4,5,6,0,1] 2 hK (by decide)
      · have hK := consK hK hw3
        exact win [2,3,8] 0 [9,4,5,6,0,1] 2 hK (by decide)
      · have hK := consK hK hw3
        exact win [2,4,5,6,0,1] 0 [9,3] 0 hK (by decide)
      · have hK := consK hK hw3
        exact win [2,4,5,11,0,7,8] 0 [9,3,10,6,12,1] 1 hK (by decide)
      · have hK := consK hK hw3
        exact win [2,3,11,0,7,8] 0 [9,4,5,6,12,1] 2 hK (by decide)
      · have hK := consK hK hw3
        exact win [2,4,5,6,0,7,8] 0 [9,3,12,1] 1 hK (by decide)
    · have hK := consK hK hw2
      exact win [2,5,11,0,7,8] 0 [9,3,4,10,6,12,1] 1 hK (by decide)
    · have hK := consK hK hw2
      obtain ⟨w3, hw3, hl3, hn3, hN3⟩ := ext hM 3 (by decide)
      interval_cases w3
      · have hK := consK hK hw3
        exact win [2,3,0,7,8] 0 [9,4,5,6,12,1] 2 hK (by decide)
      · have hK := consK hK hw3
        exact win [2,6,0,7,8] 0 [9,3,1] 1 hK (by decide)
      · have hK := consK hK hw3
        exact win [2,3] 0 [9,4,5,6,0,1] 2 hK (by decide)
      · exact absurd rfl hn3
      · exact absurd (by decide) hN3
      · exact absurd (by decide) hN3
      · have hK := consK hK hw3
        obtain ⟨w8, hw8, hl8, hn8, hN8⟩ := ext hM 8 (by decide)
        interval_cases w8
        · have hK := consK hK hw8
          exact win [2,3,6,12,1] 0 [9,4,5,11,0,7,8] 4 hK (by decide)
        · exact absurd (by decide) hN8
        · exact absurd (by decide) hN8
        · have hK := consK hK hw8
          exact win [2,6,12,1] 0 [9,3,4,5,11,0,7,8] 1 hK (by decide)
        · have hK := consK hK hw8
          exact win [2,3,6,12,1] 0 [9,4,5,11,0,7,8] 1 hK (by decide)
        · have hK := consK hK hw8
          exact win [2,3,6,12,1] 0 [9,4,5,11,0,7,8] 2 hK (by decide)
        · have hK := consK hK hw8
          obtain ⟨w11, hw11, hl11, hn11, hN11⟩ := ext hM 11 (by decide)
          interval_cases w11
          · exact absurd (by decide) hN11
          · have hK := consK hK hw11
            exact win [2,3,5,11,1] 0 [9,4,10,6,0,7,8] 3 hK (by decide)
          · have hK := consK hK hw11
            exact win [2,3,5,11] 0 [9,4,10,6,0,7,8] 3 hK (by decide)
          · have hK := consK hK hw11
            exact win [2,3,5,11] 1 [9,4,10,6,0,7,8] 3 hK (by decide)
          · have hK := consK hK hw11
            exact win [2,3,6,0,1] 0 [9,4,5,11] 1 hK (by decide)
          · have hK := consK hK hw11
            exact win [2,3,5,11] 2 [9,4,10,6,0,7,8] 3 hK (by decide)
          · exact absurd (by decide) hN11
          · have hK := consK hK hw11
            obtain ⟨w0, hw0, hl0, hn0, hN0⟩ := ext hM 0 (by decide)
            interval_cases w0
            · exact absurd rfl hn0
            · exact absurd (by decide) hN0
            · have hK := consK hK hw0
              exact win [2,3,6,0] 0 [9,4,5,11,7,1] 2 hK (by decide)
            · have hK := consK hK hw0
              exact win [2,3,6,0] 1 [9,4,5,11,7,1] 2 hK (by decide)
            · have hK := consK hK hw0
              exact win [2,3,5,11,7,1] 0 [9,4,10,6,0] 1 hK (by decide)
            · have hK := consK hK hw0
              exact win [2,3,6,12,1] 0 [9,4,5,11,0] 2 hK (by decide)
            · have hK := consK hK hw0
              exact win [2,3,5,11,7,1] 0 [9,4,10,6,0] 3 hK (by decide)
            · exact absurd (by decide) hN0
            · have hK := consK hK hw0
              exact win [2,3,5,11,7,1] 0 [9,4,10,6,0,8] 3 hK (by decide)
            · have hK := consK hK hw0
              exact win [2,3,5,11,7,1] 0 [9,4,10,6,0] 0 hK (by decide)
            · have hK := consK hK hw0
              exact win [2,3,5,11,7,1] 0 [9,4,10,6,0] 2 hK (by decide)
            · have hK := consK hK hw0
              exact win [2,3,6,12,1] 0 [9,4,5,11,0] 3 hK (by decide)
            · have hK := consK hK hw0
              exact win [2,3,5,11,7,1] 0 [9,4,10,6,0,12] 4 hK (by decide)
          · have hK := consK hK hw11
            obtain ⟨w7, hw7, hl7, hn7, hN7⟩ := ext hM 7 (by decide)
            interval_cases w7
            · have hK := consK hK hw7
              exact win [2,3,5,11,8,1] 0 [9,4,10,6,0,7] 4 hK (by decide)
            · exact absurd (by decide) hN7
            · have hK := consK hK hw7
              exact win [2,3,6,0,7] 0 [9,4,5,11,8,1] 2 hK (by decide)
            · have hK := consK hK hw7
              exact win [2,3,6,0,7] 1 [9,4,5,11,8,1] 2 hK (by decide)
            · have hK := consK hK hw7
              exact win [2,3,5,11,8,1] 0 [9,4,10,6,0,7] 1 hK (by decide)
            · have hK := consK hK hw7
              exact win [2,3,6,12,1] 0 [9,4,5,11,0,7] 2 hK (by decide)
            · have hK := consK hK hw7
              exact win [2,3,5,11,8,1] 0 [9,4,10,6,0,7] 3 hK (by decide)
            · exact absurd rfl hn7
            · exact absurd (by decide) hN7
            · have hK := consK hK hw7
              exact win [2,3,5,11,8,1] 0 [9,4,10,6,0,7] 0 hK (by decide)
            · have hK := consK hK hw7
              exact win [2,3,5,11,8,1] 0 [9,4,10,6,0,7] 2 hK (by decide)
            · have hK := consK hK hw7
              exact win [2,3,6,12,1] 0 [9,4,5,11,0,7] 3 hK (by decide)
            · have hK := consK hK hw7
              exact win [2,3,5,11,8,1] 0 [9,4,10,6,0,7,12] 4 hK (by decide)
          · have hK := consK hK hw11
            exact win [2,3,6,0,1] 0 [9,4,5,11] 0 hK (by decide)
          · have hK := consK hK hw11
            exact win [2,3,6,0,1] 0 [9,4,5,11,10] 2 hK (by decide)
          · exact absurd rfl hn11
          · have hK := consK hK hw11
            exact win [2,3,5,11,12,1] 0 [9,4,10,6,0,7,8] 3 hK (by decide)
        · have hK := consK hK hw8
          exact win [2,3,6,12,1] 0 [9,4,5,11,0,7,8] 5 hK (by decide)
        · exact absurd rfl hn8
        · have hK := consK hK hw8
          exact win [2,3,6,12,1] 0 [9,4,5,11,0,7,8] 0 hK (by decide)
        · have hK := consK hK hw8
          exact win [2,3,6,12,1] 0 [9,4,5,11,0,7,8,10] 2 hK (by decide)
        · have hK := consK hK hw8
          exact win [2,3,6,12,1] 0 [9,4,5,11,0,7,8] 3 hK (by decide)
        · have hK := consK hK hw8
          obtain ⟨w6, hw6, hl6, hn6, hN6⟩ := ext hM 6 (by decide)
          interval_cases w6
          · exact absurd (by decide) hN6
          · have hK := consK hK hw6
            exact win [2,3,6,1] 0 [9,4,5,11,0,7,8,12] 4 hK (by decide)
          · have hK := consK hK hw6
            exact win [2,3,6] 0 [9,4,5,11,0,1] 2 hK (by decide)
          · have hK := consK hK hw6
            exact win [2,3,6] 1 [9,4,5,11,0,1] 2 hK (by decide)
          · have hK := consK hK hw6
            exact win [2,3,5,11,0,1] 0 [9,4,10,6] 1 hK (by decide)
          · have hK := consK hK hw6
            obtain ⟨w10, hw10, hl10, hn10, hN10⟩ := ext hM 10 (by decide)
            interval_cases w10
            · have hK := consK hK hw10
              exact win [2,3,5,6] 2 [9,4,10,0,7,8,12] 3 hK (by decide)
            · have hK := consK hK hw10
              exact win [2,6,0,7,8] 0 [9,3,4,10,1] 1 hK (by decide)
            · have hK := consK hK hw10
              obtain ⟨w4, hw4, hl4, hn4, hN4⟩ := ext hM 4 (by decide)
              interval_cases w4
              · have hK := consK hK hw4
                exact win [2,3,5,6] 2 [9,4,0,7,8,12] 2 hK (by decide)
              · have hK := consK hK hw4
                exact win [2,6,0,7,8] 0 [9,3,4,1] 1 hK (by decide)
              · have hK := consK hK hw4
                obtain ⟨w9, hw9, hl9, hn9, hN9⟩ := ext hM 9 (by decide)
                interval_cases w9
                · have hK := consK hK hw9
                  exact win [2,3,4,5,6] 3 [9,0,7,8,12] 1 hK (by decide)
                · have hK := consK hK hw9
                  exact win [2,3,4,10] 0 [9,1,5,6,0] 1 hK (by decide)
                · have hK := consK hK hw9
                  obtain ⟨w11, hw11, hl11, hn11, hN11⟩ := ext hM 11 (by decide)
                  interval_cases w11
                  · exact absurd (by decide) hN11
                  · have hK := consK hK hw11
                    exact win [2,3,5,11,1] 0 [9,4,10,6,0,7,8,12] 4 hK (by decide)
                  · have hK := consK hK hw11
                    exact win [2,3,5,11] 0 [9,4,10,6,0,7,8,12] 4 hK (by decide)
                  · have hK := consK hK hw11
                    exact win [2,3,5,11] 1 [9,4,10,6,0,7,8,12] 4 hK (by decide)
                  · have hK := consK hK hw11
                    exact win [2,3,6,0,1] 0 [9,4,5,11] 1 hK (by decide)
                  · have hK := consK hK hw11
                    exact win [2,3,5,11] 2 [9,4,10,6,0,7,8,12] 4 hK (by decide)
                  · exact absurd (by decide) hN11
                  · have hK := consK hK hw11
                    obtain ⟨w0, hw0, hl0, hn0, hN0⟩ := ext hM 0 (by decide)
                    interval_cases w0
                    · exact absurd rfl hn0
                    · exact absurd (by decide) hN0
                    · have hK := consK hK hw0
                      exact win [2,3,6,0] 0 [9,4,5,11,7,1] 2 hK (by decide)
                    · have hK := consK hK hw0
                      exact win [2,3,6,0] 1 [9,4,5,11,7,1] 2 hK (by decide)
                    · have hK := consK hK hw0
                      exact win [2,3,5,11,7,1] 0 [9,4,10,6,0] 1 hK (by decide)
                    · have hK := consK hK hw0
                      exact win [2,3,6,12,1] 0 [9,4,5,11,0] 2 hK (by decide)
                    · have hK := consK hK hw0
                      exact win [2,3,5,11,7,1] 0 [9,4,10,6,0] 3 hK (by decide)
                    · exact absurd (by decide) hN0
                    · have hK := consK hK hw0
                      exact win [2,3,5,11,7,1] 0 [9,4,10,6,0,8,12] 4 hK (by decide)
                    · have hK := consK hK hw0
                      exact win [2,3,5,11,7,1] 0 [9,4,10,6,0] 0 hK (by decide)
                    · have hK := consK hK hw0
                      exact win [2,3,5,11,7,1] 0 [9,4,10,6,0] 2 hK (by decide)
                    · have hK := consK hK hw0
                      exact win [2,3,6,12,1] 0 [9,4,5,11,0] 3 hK (by decide)
                    · have hK := consK hK hw0
                      exact win [2,3,5,11,7,1] 0 [9,4,10,6,0,12] 4 hK (by decide)
                  · have hK := consK hK hw11
                    obtain ⟨w7, hw7, hl7, hn7, hN7⟩ := ext hM 7 (by decide)
                    interval_cases w7
                    · have hK := consK hK hw7
                      exact win [2,3,5,11,8,1] 0 [9,4,10,6,0,7] 4 hK (by decide)
                    · exact absurd (by decide) hN7
                    · have hK := consK hK hw7
                      exact win [2,3,6,0,7] 0 [9,4,5,11,8,1] 2 hK (by decide)
                    · have hK := consK hK hw7
                      exact win [2,3,6,0,7] 1 [9,4,5,11,8,1] 2 hK (by decide)
                    · have hK := consK hK hw7
                      exact win [2,3,5,11,8,1] 0 [9,4,10,6,0,7] 1 hK (by decide)
                    · have hK := consK hK hw7
                      exact win [2,3,6,12,1] 0 [9,4,5,11,0,7] 2 hK (by decide)
                    · have hK := consK hK hw7
                      exact win [2,3,5,11,8,1] 0 [9,4,10,6,0,7] 3 hK (by decide)
                    · exact absurd rfl hn7
                    · exact absurd (by decide) hN7
                    · have hK := consK hK hw7
                      exact win [2,3,5,11,8,1] 0 [9,4,10,6,0,7] 0 hK (by decide)
                    · have hK := consK hK hw7
                      exact win [2,3,5,11,8,1] 0 [9,4,10,6,0,7] 2 hK (by decide)
                    · have hK := consK hK hw7
                      exact win [2,3,6,12,1] 0 [9,4,5,11,0,7] 3 hK (by decide)
                    · have hK := consK hK hw7
                      exact win [2,3,5,11,8,1] 0 [9,4,10,6,0,7,12] 4 hK (by decide)
                  · have hK := consK hK hw11
                    exact win [2,3,6,0,1] 0 [9,4,5,11] 0 hK (by decide)
                  · have hK := consK hK hw11
                    exact win [2,3,6,0,1] 0 [9,4,5,11,10] 2 hK (by decide)
                  · exact absurd rfl hn11
                  · have hK := consK hK hw11
                    exact win [2,3,6,0,7,8] 0 [9,4,5,11,12,1] 2 hK (by decide)
                · exact absurd (by decide) hN9
                · exact absurd (by decide) hN9
                · have hK := consK hK hw9
                  exact win [2,3,4,10] 0 [9,5,6,0,1] 1 hK (by decide)
                · have hK := consK hK hw9
                  exact win [2,3,4,10] 0 [9,6,0,1,5] 1 hK (by decide)
                · have hK := consK hK hw9
                  exact win [2,3,4,5,6] 3 [9,7,8,12,0] 1 hK (by decide)
                · have hK := consK hK hw9
                  exact win [2,3,4,5,6] 3 [9,8,12,0,7] 1 hK (by decide)
                · exact absurd rfl hn9
                · have hK := consK hK hw9
                  exact win [2,3,4] 0 [9,10,5,6,0,1] 2 hK (by decide)
                · have hK := consK hK hw9
                  exact win [2,3,4,5,6] 3 [9,11,0,7,8,12] 2 hK (by decide)
                · have hK := consK hK hw9
                  exact win [2,3,4,5,6] 3 [9,12,0,7,8] 1 hK (by decide)
              · have hK := consK hK hw4
                exact win [2,6,0,1] 0 [9,3,4] 1 hK (by decide)
              · exact absurd rfl hn4
              · exact absurd (by decide) hN4
              · have hK := consK hK hw4
                obtain ⟨w9, hw9, hl9, hn9, hN9⟩ := ext hM 9 (by decide)
                interval_cases w9
                · have hK := consK hK hw9
                  exact win [2,3,4,5,6] 3 [9,0,7,8,12] 1 hK (by decide)
                · have hK := consK hK hw9
                  exact win [2,3,4,10] 0 [9,1,5,6,0] 1 hK (by decide)
                · have hK := consK hK hw9
                  obtain ⟨w11, hw11, hl11, hn11, hN11⟩ := ext hM 11 (by decide)
                  interval_cases w11
                  · exact absurd (by decide) hN11
                  · have hK := consK hK hw11
                    exact win [2,3,5,11,1] 0 [9,4,10,6,0,7,8,12] 4 hK (by decide)
                  · have hK := consK hK hw11
                    exact win [2,3,5,11] 0 [9,4,10,6,0,7,8,12] 4 hK (by decide)
                  · have hK := consK hK hw11
                    exact win [2,3,5,11] 1 [9,4,10,6,0,7,8,12] 4 hK (by decide)
                  · have hK := consK hK hw11
                    exact win [2,3,6,0,1] 0 [9,4,5,11] 1 hK (by decide)
                  · have hK := consK hK hw11
                    exact win [2,3,5,11] 2 [9,4,10,6,0,7,8,12] 4 hK (by decide)
                  · exact absurd (by decide) hN11
                  · have hK := consK hK hw11
                    obtain ⟨w0, hw0, hl0, hn0, hN0⟩ := ext hM 0 (by decide)
                    interval_cases w0
                    · exact absurd rfl hn0
                    · exact absurd (by decide) hN0
                    · have hK := consK hK hw0
                      exact win [2,3,6,0] 0 [9,4,5,11,7,1] 2 hK (by decide)
                    · have hK := consK hK hw0
                      exact win [2,3,6,0] 1 [9,4,5,11,7,1] 2 hK (by decide)
                    · have hK := consK hK hw0
                      exact win [2,3,5,11,7,1] 0 [9,4,10,6,0] 1 hK (by decide)
                    · have hK := consK hK hw0
                      exact win [2,3,6,12,1] 0 [9,4,5,11,0] 2 hK (by decide)
                    · have hK := consK hK hw0
                      exact win [2,3,5,11,7,1] 0 [9,4,10,6,0] 3 hK (by decide)
                    · exact absurd (by decide) hN0
                    · have hK := consK hK hw0
                      exact win [2,3,5,11,7,1] 0 [9,4,10,6,0,8,12] 4 hK (by decide)
                    · have hK := consK hK hw0
                      exact win [2,3,5,11,7,1] 0 [9,4,10,6,0] 0 hK (by decide)
                    · have hK := consK hK hw0
                      exact win [2,3,5,11,7,1] 0 [9,4,10,6,0] 2 hK (by decide)
                    · have hK := consK hK hw0
                      exact win [2,3,6,12,1] 0 [9,4,5,11,0] 3 hK (by decide)
                    · have hK := consK hK hw0
                      exact win [2,3,5,11,7,1] 0 [9,4,10,6,0,12] 4 hK (by decide)
                  · have hK := consK hK hw11
                    obtain ⟨w7, hw7, hl7, hn7, hN7⟩ := ext hM 7 (by decide)
                    interval_cases w7
                    · have hK := consK hK hw7
                      exact win [2,3,5,11,8,1] 0 [9,4,10,6,0,7] 4 hK (by decide)
                    · exact absurd (by decide) hN7
                    · have hK := consK hK hw7
                      exact win [2,3,6,0,7] 0 [9,4,5,11,8,1] 2 hK (by decide)
                    · have hK := consK hK hw7
                      exact win [2,3,6,0,7] 1 [9,4,5,11,8,1] 2 hK (by decide)
                    · have hK := consK hK hw7
                      exact win [2,3,5,11,8,1] 0 [9,4,10,6,0,7] 1 hK (by decide)
                    · have hK := consK hK hw7
                      exact win [2,3,6,12,1] 0 [9,4,5,11,0,7] 2 hK (by decide)
                    · have hK := consK hK hw7
                      exact win [2,3,5,11,8,1] 0 [9,4,10,6,0,7] 3 hK (by decide)
                    · exact absurd rfl hn7
                    · exact absurd (by decide) hN7
                    · have hK := consK hK hw7
                      exact win [2,3,5,11,8,1] 0 [9,4,10,6,0,7] 0 hK (by decide)
                    · have hK := consK hK hw7
                      exact win [2,3,5,11,8,1] 0 [9,4,10,6,0,7] 2 hK (by decide)
                    · have hK := consK hK hw7
                      exact win [2,3,6,12,1] 0 [9,4,5,11,0,7] 3 hK (by decide)
                    · have hK := consK hK hw7
                      exact win [2,3,5,11,8,1] 0 [9,4,10,6,0,7,12] 4 hK (by decide)
                  · have hK := consK hK hw11
                    exact win [2,3,6,0,1] 0 [9,4,5,11] 0 hK (by decide)
                  · have hK := consK hK hw11
                    exact win [2,3,5,11,10] 2 [9,4,6,0,7,8,12] 3 hK (by decide)
                  · exact absurd rfl hn11
                  · have hK := consK hK hw11
                    exact win [2,3,6,0,7,8] 0 [9,4,5,11,12,1] 2 hK (by decide)
                · exact absurd (by decide) hN9
                · exact absurd (by decide) hN9
                · have hK := consK hK hw9
                  exact win [2,3,4,10] 0 [9,5,6,0,1] 1 hK (by decide)
                · have hK := consK hK hw9
                  exact win [2,3,4,10] 0 [9,6,0,1,5] 1 hK (by decide)
                · have hK := consK hK hw9
                  exact win [2,3,4,5,6] 3 [9,7,8,12,0] 1 hK (by decide)
                · have hK := consK hK hw9
                  exact win [2,3,4,5,6] 3 [9,8,12,0,7] 1 hK (by decide)
                · exact absurd rfl hn9
                · have hK := consK hK hw9
                  obtain ⟨w11, hw11, hl11, hn11, hN11⟩ := ext hM 11 (by decide)
                  interval_cases w11
                  · exact absurd (by decide) hN11
                  · have hK := consK hK hw11
                    exact win [2,3,4,5,11,1] 0 [9,10,6,0,7,8,12] 3 hK (by decide)
                  · have hK := consK hK hw11
                    exact win [2,3,4,5,11] 0 [9,10,6,0,7,8,12] 3 hK (by decide)
                  · have hK := consK hK hw11
                    exact win [2,3,4,5,11] 1 [9,10,6,0,7,8,12] 3 hK (by decide)
                  · have hK := consK hK hw11
                    exact win [2,3,4,5,11] 2 [9,10,6,0,7,8,12] 3 hK (by decide)
                  · have hK := consK hK hw11
                    exact win [2,3,4,5,11] 3 [9,10,6,0,7,8,12] 3 hK (by decide)
                  · exact absurd (by decide) hN11
                  · have hK := consK hK hw11
                    obtain ⟨w0, hw0, hl0, hn0, hN0⟩ := ext hM 0 (by decide)
                    interval_cases w0
                    · exact absurd rfl hn0
                    · exact absurd (by decide) hN0
                    · have hK := consK hK hw0
                      exact win [2,3,4,6,0] 0 [9,10,5,11,7,1] 2 hK (by decide)
                    · have hK := consK hK hw0
                      exact win [2,3,4,6,0] 1 [9,10,5,11,7,1] 2 hK (by decide)
                    · have hK := consK hK hw0
                      exact win [2,3,4,6,0] 2 [9,10,5,11,7,1] 2 hK (by decide)
                    · have hK := consK hK hw0
                      exact win [2,3,4,6,12,1] 0 [9,10,5,11,0] 2 hK (by decide)
                    · have hK := consK hK hw0
                      exact win [2,3,4,5,11,7,1] 0 [9,10,6,0] 2 hK (by decide)
                    · exact absurd (by decide) hN0
                    · have hK := consK hK hw0
                      exact win [2,3,4,5,11,7,1] 0 [9,10,6,0,8,12] 3 hK (by decide)
                    · have hK := consK hK hw0
                      exact win [2,3,4,5,11,7,1] 0 [9,10,6,0] 0 hK (by decide)
                    · have hK := consK hK hw0
                      exact win [2,3,4,5,11,7,1] 0 [9,10,6,0] 1 hK (by decide)
                    · have hK := consK hK hw0
                      exact win [2,3,4,6,12,1] 0 [9,10,5,11,0] 3 hK (by decide)
                    · have hK := consK hK hw0
                      exact win [2,3,4,5,11,7,1] 0 [9,10,6,0,12] 3 hK (by decide)
                  · have hK := consK hK hw11
                    obtain ⟨w7, hw7, hl7, hn7, hN7⟩ := ext hM 7 (by decide)
                    interval_cases w7
                    · have hK := consK hK hw7
                      exact win [2,3,4,5,11,8,1] 0 [9,10,6,0,7] 3 hK (by decide)
                    · exact absurd (by decide) hN7
                    · have hK := consK hK hw7
                      exact win [2,3,4,6,0,7] 0 [9,10,5,11,8,1] 2 hK (by decide)
                    · have hK := consK hK hw7
                      exact win [2,3,4,6,0,7] 1 [9,10,5,11,8,1] 2 hK (by decide)
                    · have hK := consK hK hw7
                      exact win [2,3,4,6,0,7] 2 [9,10,5,11,8,1] 2 hK (by decide)
                    · have hK := consK hK hw7
                      exact win [2,3,4,6,12,1] 0 [9,10,5,11,0,7] 2 hK (by decide)
                    · have hK := consK hK hw7
                      exact win [2,3,4,5,11,8,1] 0 [9,10,6,0,7] 2 hK (by decide)
                    · exact absurd rfl hn7
                    · exact absurd (by decide) hN7
                    · have hK := consK hK hw7
                      exact win [2,3,4,5,11,8,1] 0 [9,10,6,0,7] 0 hK (by decide)
                    · have hK := consK hK hw7
                      exact win [2,3,4,5,11,8,1] 0 [9,10,6,0,7] 1 hK (by decide)
                    · have hK := consK hK hw7
                      exact win [2,3,4,6,12,1] 0 [9,10,5,11,0,7] 3 hK (by decide)
                    · have hK := consK hK hw7
                      exact win [2,3,4,5,11,8,1] 0 [9,10,6,0,7,12] 3 hK (by decide)
                  · have hK := consK hK hw11
                    exact win [2,3,4,6,0,1] 0 [9,10,5,11] 0 hK (by decide)
                  · have hK := consK hK hw11
                    exact win [2,3,4,6,0,1] 0 [9,10,5,11] 1 hK (by decide)
                  · exact absurd rfl hn11
                  · have hK := consK hK hw11
                    exact win [2,3,4,6,0,7,8] 0 [9,10,5,11,12,1] 2 hK (by decide)
                · have hK := consK hK hw9
                  exact win [2,3,4,5,6] 3 [9,11,0,7,8,12] 2 hK (by decide)
                · have hK := consK hK hw9
                  exact win [2,3,4,5,6] 3 [9,12,0,7,8] 1 hK (by decide)
              · have hK := consK hK hw4
                exact win [2,3,5,6] 2 [9,4,7,8,12,0] 2 hK (by decide)
              · have hK := consK hK hw4
                exact win [2,3,5,6] 2 [9,4,8,12,0,7] 2 hK (by decide)
              · have hK := consK hK hw4
                exact win [2,3,5,6,0,1] 0 [9,4] 0 hK (by decide)
              · exact absurd (by decide) hN4
              · have hK := consK hK hw4
                exact win [2,3,5,6] 2 [9,4,11,0,7,8,12] 3 hK (by decide)
              · have hK := consK hK hw4
                exact win [2,3,5,6] 2 [9,4,12,0,7,8] 2 hK (by decide)
            · have hK := consK hK hw10
              exact win [2,6,0,1] 0 [9,3,4,10] 1 hK (by decide)
            · have hK := consK hK hw10
              exact win [2,3,5,6,0,1] 0 [9,4,10] 1 hK (by decide)
            · exact absurd (by decide) hN10
            · exact absurd (by decide) hN10
            · have hK := consK hK hw10
              exact win [2,3,5,6] 2 [9,4,10,7,8,12,0] 3 hK (by decide)
            · have hK := consK hK hw10
              exact win [2,3,5,6] 2 [9,4,10,8,12,0,7] 3 hK (by decide)
            · have hK := consK hK hw10
              exact win [2,3,5,6,0,1] 0 [9,4,10] 0 hK (by decide)
            · exact absurd rfl hn10
            · have hK := consK hK hw10
              exact win [2,3,5,6] 2 [9,4,10,11,0,7,8,12] 4 hK (by decide)
            · have hK := consK hK hw10
              exact win [2,3,5,6] 2 [9,4,10,12,0,7,8] 3 hK (by decide)
          · exact absurd rfl hn6
          · have hK := consK hK hw6
            exact win [2,3,6,7,8] 0 [9,4,5,11,0,1] 2 hK (by decide)
          · have hK := consK hK hw6
            exact win [2,3,6,8] 0 [9,4,5,11,0,1] 2 hK (by decide)
          · have hK := consK hK hw6
            exact win [2,3,5,11,0,1] 0 [9,4,10,6] 0 hK (by decide)
          · have hK := consK hK hw6
            exact win [2,3,5,11,0,1] 0 [9,4,10,6] 2 hK (by decide)
          · have hK := consK hK hw6
            obtain ⟨w5, hw5, hl5, hn5, hN5⟩ := ext hM 5 (by decide)
            interval_cases w5
            · have hK := consK hK hw5
              exact win [2,3,5,0,1] 0 [9,4,10,6,11] 3 hK (by decide)
            · have hK := consK hK hw5
              exact win [2,3,5,1] 0 [9,4,10,6,0,7,8,12] 4 hK (by decide)
            · have hK := consK hK hw5
              exact win [2,3,5] 0 [9,4,10,6,0,7,8,12] 4 hK (by decide)
            · have hK := consK hK hw5
              exact win [2,3,5] 1 [9,4,10,6,0,7,8,12] 4 hK (by decide)
            · have hK := consK hK hw5
              exact win [2,3,6,0,1] 0 [9,4,5] 1 hK (by decide)
            · exact absurd rfl hn5
            · exact absurd (by decide) hN5
            · have hK := consK hK hw5
              exact win [2,3,5,7,1] 0 [9,4,10,6,11] 3 hK (by decide)
            · have hK := consK hK hw5
              exact win [2,3,5,8,1] 0 [9,4,10,6,11] 3 hK (by decide)
            · have hK := consK hK hw5
              exact win [2,3,6,0,1] 0 [9,4,5] 0 hK (by decide)
            · have hK := consK hK hw5
              exact win [2,3,6,0,1] 0 [9,4,5,10] 2 hK (by decide)
            · exact absurd (by decide) hN5
            · have hK := consK hK hw5
              exact win [2,3,5,12,0,1] 0 [9,4,10,6,11] 3 hK (by decide)
          · exact absurd (by decide) hN6
      · have hK := consK hK hw3
        exact win [2,3,7,8] 0 [9,4,5,6,0,1] 2 hK (by decide)
      · have hK := consK hK hw3
        exact win [2,3,8] 0 [9,4,5,6,0,1] 2 hK (by decide)
      · have hK := consK hK hw3
        exact win [2,6,0,1] 0 [9,3] 0 hK (by decide)
      · have hK := consK hK hw3
        obtain ⟨w10, hw10, hl10, hn10, hN10⟩ := ext hM 10 (by decide)
        interval_cases w10
        · have hK := consK hK hw10
          exact win [2,3,10,0,7,8] 0 [9,4,5,6,12,1] 2 hK (by decide)
        · have hK := consK hK hw10
          exact win [2,6,0,7,8] 0 [9,3,4,10,1] 1 hK (by decide)
        · have hK := consK hK hw10
          exact win [2,3,10] 0 [9,4,5,6,0,1] 2 hK (by decide)
        · have hK := consK hK hw10
          exact win [2,3,10] 1 [9,4,5,6,0,1] 2 hK (by decide)
        · have hK := consK hK hw10
          exact win [2,3,5,6,0,1] 0 [9,4,10] 1 hK (by decide)
        · exact absurd (by decide) hN10
        · exact absurd (by decide) hN10
        · have hK := consK hK hw10
          exact win [2,3,10,7,8] 0 [9,4,5,6,0,1] 2 hK (by decide)
        · have hK := consK hK hw10
          exact win [2,3,10,8] 0 [9,4,5,6,0,1] 2 hK (by decide)
        · have hK := consK hK hw10
          exact win [2,3,5,6,0,1] 0 [9,4,10] 0 hK (by decide)
        · exact absurd rfl hn10
        · have hK := consK hK hw10
          exact win [2,3,10,11,0,7,8] 0 [9,4,5,6,12,1] 2 hK (by decide)
        · have hK := consK hK hw10
          exact win [2,6,0,7,8] 0 [9,3,4,10,12,1] 1 hK (by decide)
      · have hK := consK hK hw3
        exact win [2,3,11,0,7,8] 0 [9,4,5,6,12,1] 2 hK (by decide)
      · have hK := consK hK hw3
        exact win [2,6,0,7,8] 0 [9,3,12,1] 1 hK (by decide)
    · have hK := consK hK hw2
      exact win [2,7,8] 0 [9,3,4,5,6,0,1] 1 hK (by decide)
    · have hK := consK hK hw2
      exact win [2,8] 0 [9,3,4,5,6,0,1] 1 hK (by decide)
    · exact absurd (by decide) hN2
    · have hK := consK hK hw2
      obtain ⟨w3, hw3, hl3, hn3, hN3⟩ := ext hM 3 (by decide)
      interval_cases w3
      · have hK := consK hK hw3
        exact win [2,3,0,7,8] 0 [9,4,5,6,12,1] 2 hK (by decide)
      · have hK := consK hK hw3
        exact win [2,10,5,6,0,7,8] 0 [9,3,1] 1 hK (by decide)
      · have hK := consK hK hw3
        exact win [2,3] 0 [9,4,5,6,0,1] 2 hK (by decide)
      · exact absurd rfl hn3
      · exact absurd (by decide) hN3
      · exact absurd (by decide) hN3
      · have hK := consK hK hw3
        exact win [2,10,5,11,0,7,8] 0 [9,3,6,12,1] 1 hK (by decide)
      · have hK := consK hK hw3
        exact win [2,3,7,8] 0 [9,4,5,6,0,1] 2 hK (by decide)
      · have hK := consK hK hw3
        exact win [2,3,8] 0 [9,4,5,6,0,1] 2 hK (by decide)
      · have hK := consK hK hw3
        exact win [2,10,5,6,0,1] 0 [9,3] 0 hK (by decide)
      · have hK := consK hK hw3
        obtain ⟨w10, hw10, hl10, hn10, hN10⟩ := ext hM 10 (by decide)
        interval_cases w10
        · have hK := consK hK hw10
          exact win [2,3,10,0,7,8] 0 [9,4,5,6,12,1] 2 hK (by decide)
        · have hK := consK hK hw10
          obtain ⟨w12, hw12, hl12, hn12, hN12⟩ := ext hM 12 (by decide)
          interval_cases w12
          · exact absurd (by decide) hN12
          · exact absurd (by decide) hN12
          · have hK := consK hK hw12
            exact win [2,3,10,6,12] 0 [9,4,5,11,0,1] 2 hK (by decide)
          · have hK := consK hK hw12
            exact win [2,3,10,6,12] 1 [9,4,5,11,0,1] 2 hK (by decide)
          · have hK := consK hK hw12
            exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 1 hK (by decide)
          · have hK := consK hK hw12
            exact win [2,3,10,1] 0 [9,4,5,6,12] 2 hK (by decide)
          · have hK := consK hK hw12
            exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 3 hK (by decide)
          · have hK := consK hK hw12
            exact win [2,3,10,6,12,7,8] 0 [9,4,5,11,0,1] 2 hK (by decide)
          · have hK := consK hK hw12
            exact win [2,3,10,6,12,8] 0 [9,4,5,11,0,1] 2 hK (by decide)
          · have hK := consK hK hw12
            exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 0 hK (by decide)
          · have hK := consK hK hw12
            exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 2 hK (by decide)
          · have hK := consK hK hw12
            exact win [2,3,10,1] 0 [9,4,5,6,12,11] 3 hK (by decide)
          · exact absurd rfl hn12
        · have hK := consK hK hw10
          exact win [2,3,10] 0 [9,4,5,6,0,1] 2 hK (by decide)
        · have hK := consK hK hw10
          exact win [2,3,10] 1 [9,4,5,6,0,1] 2 hK (by decide)
        · have hK := consK hK hw10
          exact win [2,3,5,6,0,1] 0 [9,4,10] 1 hK (by decide)
        · exact absurd (by decide) hN10
        · exact absurd (by decide) hN10
        · have hK := consK hK hw10
          exact win [2,3,10,7,8] 0 [9,4,5,6,0,1] 2 hK (by decide)
        · have hK := consK hK hw10
          exact win [2,3,10,8] 0 [9,4,5,6,0,1] 2 hK (by decide)
        · have hK := consK hK hw10
          exact win [2,3,5,6,0,1] 0 [9,4,10] 0 hK (by decide)
        · exact absurd rfl hn10
        · have hK := consK hK hw10
          exact win [2,3,10,11,0,7,8] 0 [9,4,5,6,12,1] 2 hK (by decide)
        · have hK := consK hK hw10
          obtain ⟨w6, hw6, hl6, hn6, hN6⟩ := ext hM 6 (by decide)
          interval_cases w6
          · exact absurd (by decide) hN6
          · have hK := consK hK hw6
            exact win [2,3,10,12,0,7,8] 0 [9,4,5,6,1] 2 hK (by decide)
          · have hK := consK hK hw6
            exact win [2,3,10,6] 0 [9,4,5,11,0,1] 2 hK (by decide)
          · have hK := consK hK hw6
            exact win [2,3,10,6] 1 [9,4,5,11,0,1] 2 hK (by decide)
          · have hK := consK hK hw6
            exact win [2,3,5,11,0,1] 0 [9,4,10,6] 1 hK (by decide)
          · have hK := consK hK hw6
            exact win [2,3,10,12,0,1] 0 [9,4,5,6] 2 hK (by decide)
          · exact absurd rfl hn6
          · have hK := consK hK hw6
            exact win [2,3,10,6,7,8] 0 [9,4,5,11,0,1] 2 hK (by decide)
          · have hK := consK hK hw6
            exact win [2,3,10,6,8] 0 [9,4,5,11,0,1] 2 hK (by decide)
          · have hK := consK hK hw6
            exact win [2,3,5,11,0,1] 0 [9,4,10,6] 0 hK (by decide)
          · have hK := consK hK hw6
            exact win [2,3,5,11,0,1] 0 [9,4,10,6] 2 hK (by decide)
          · have hK := consK hK hw6
            exact win [2,3,10,12,0,1] 0 [9,4,5,6,11] 3 hK (by decide)
          · exact absurd (by decide) hN6
      · have hK := consK hK hw3
        exact win [2,3,11,0,7,8] 0 [9,4,5,6,12,1] 2 hK (by decide)
      · have hK := consK hK hw3
        exact win [2,10,5,6,0,7,8] 0 [9,3,12,1] 1 hK (by decide)
    · have hK := consK hK hw2
      exact win [2,11,0,7,8] 0 [9,3,4,5,6,12,1] 1 hK (by decide)
    · have hK := consK hK hw2
      obtain ⟨w8, hw8, hl8, hn8, hN8⟩ := ext hM 8 (by decide)
      interval_cases w8
      · have hK := consK hK hw8
        exact win [2,12,1] 0 [9,3,4,5,6,0,7,8] 5 hK (by decide)
      · exact absurd (by decide) hN8
      · exact absurd (by decide) hN8
      · have hK := consK hK hw8
        exact win [2,12,1] 0 [9,3,4,5,6,0,7,8] 1 hK (by decide)
      · have hK := consK hK hw8
        exact win [2,12,1] 0 [9,3,4,5,6,0,7,8] 2 hK (by decide)
      · have hK := consK hK hw8
        exact win [2,12,1] 0 [9,3,4,5,6,0,7,8] 3 hK (by decide)
      · have hK := consK hK hw8
        exact win [2,12,1] 0 [9,3,4,5,6,0,7,8] 4 hK (by decide)
      · have hK := consK hK hw8
        exact win [2,12,1] 0 [9,3,4,5,6,0,7,8] 6 hK (by decide)
      · exact absurd rfl hn8
      · have hK := consK hK hw8
        exact win [2,12,1] 0 [9,3,4,5,6,0,7,8] 0 hK (by decide)
      · have hK := consK hK hw8
        exact win [2,12,1] 0 [9,3,4,5,6,0,7,8,10] 3 hK (by decide)
      · have hK := consK hK hw8
        exact win [2,12,1] 0 [9,3,4,5,6,0,7,8,11] 5 hK (by decide)
      · have hK := consK hK hw8
        obtain ⟨w7, hw7, hl7, hn7, hN7⟩ := ext hM 7 (by decide)
        interval_cases w7
        · have hK := consK hK hw7
          exact win [2,12,1] 0 [9,3,4,5,6,0,7] 5 hK (by decide)
        · exact absurd (by decide) hN7
        · have hK := consK hK hw7
          obtain ⟨w6, hw6, hl6, hn6, hN6⟩ := ext hM 6 (by decide)
          interval_cases w6
          · exact absurd (by decide) hN6
          · have hK := consK hK hw6
            exact win [2,12,0,7,8] 0 [9,3,4,5,6,1] 1 hK (by decide)
          · have hK := consK hK hw6
            obtain ⟨w3, hw3, hl3, hn3, hN3⟩ := ext hM 3 (by decide)
            interval_cases w3
            · have hK := consK hK hw3
              exact win [2,3,0,7,8] 0 [9,4,5,6,12,1] 2 hK (by decide)
            · have hK := consK hK hw3
              exact win [2,3,1] 0 [9,4,5,6,0,7,8,12] 4 hK (by decide)
            · have hK := consK hK hw3
              exact win [2,3] 0 [9,4,5,6,0,1] 2 hK (by decide)
            · exact absurd rfl hn3
            · exact absurd (by decide) hN3
            · exact absurd (by decide) hN3
            · have hK := consK hK hw3
              exact win [2,3,6] 0 [9,4,5,11,0,1] 2 hK (by decide)
            · have hK := consK hK hw3
              exact win [2,3,7,8] 0 [9,4,5,6,0,1] 2 hK (by decide)
            · have hK := consK hK hw3
              exact win [2,3,8] 0 [9,4,5,6,0,1] 2 hK (by decide)
            · have hK := consK hK hw3
              exact win [2,12,0,1] 0 [9,3] 0 hK (by decide)
            · have hK := consK hK hw3
              exact win [2,3,10,6] 0 [9,4,5,11,0,1] 2 hK (by decide)
            · have hK := consK hK hw3
              exact win [2,3,11,0,7,8] 0 [9,4,5,6,12,1] 2 hK (by decide)
            · have hK := consK hK hw3
              obtain ⟨w10, hw10, hl10, hn10, hN10⟩ := ext hM 10 (by decide)
              interval_cases w10
              · have hK := consK hK hw10
                exact win [2,3,5,6] 0 [9,4,10,0,7,8,12] 3 hK (by decide)
              · have hK := consK hK hw10
                exact win [2,12,0,7,8] 0 [9,3,4,10,1] 1 hK (by decide)
              · have hK := consK hK hw10
                obtain ⟨w4, hw4, hl4, hn4, hN4⟩ := ext hM 4 (by decide)
                interval_cases w4
                · have hK := consK hK hw4
                  exact win [2,3,5,6] 0 [9,4,0,7,8,12] 2 hK (by decide)
                · have hK := consK hK hw4
                  exact win [2,12,0,7,8] 0 [9,3,4,1] 1 hK (by decide)
                · have hK := consK hK hw4
                  obtain ⟨w9, hw9, hl9, hn9, hN9⟩ := ext hM 9 (by decide)
                  interval_cases w9
                  · have hK := consK hK hw9
                    exact win [2,3,4,5,6] 0 [9,0,7,8,12] 1 hK (by decide)
                  · have hK := consK hK hw9
                    exact win [2,3,4,10,6] 0 [9,1,5,11,0] 1 hK (by decide)
                  · have hK := consK hK hw9
                    obtain ⟨w11, hw11, hl11, hn11, hN11⟩ := ext hM 11 (by decide)
                    interval_cases w11
                    · exact absurd (by decide) hN11
                    · have hK := consK hK hw11
                      exact win [2,3,5,11,1] 0 [9,4,10,6,0,7,8,12] 4 hK (by decide)
                    · have hK := consK hK hw11
                      exact win [2,3,5,11] 0 [9,4,10,6,0,7,8,12] 4 hK (by decide)
                    · have hK := consK hK hw11
                      exact win [2,3,5,11] 1 [9,4,10,6,0,7,8,12] 4 hK (by decide)
                    · have hK := consK hK hw11
                      exact win [2,3,12,0,1] 0 [9,4,5,11] 1 hK (by decide)
                    · have hK := consK hK hw11
                      exact win [2,3,5,11] 2 [9,4,10,6,0,7,8,12] 4 hK (by decide)
                    · exact absurd (by decide) hN11
                    · have hK := consK hK hw11
                      obtain ⟨w0, hw0, hl0, hn0, hN0⟩ := ext hM 0 (by decide)
                      interval_cases w0
                      · exact absurd rfl hn0
                      · exact absurd (by decide) hN0
                      · have hK := consK hK hw0
                        exact win [2,3,12,0] 0 [9,4,5,11,7,1] 2 hK (by decide)
                      · have hK := consK hK hw0
                        exact win [2,3,12,0] 1 [9,4,5,11,7,1] 2 hK (by decide)
                      · have hK := consK hK hw0
                        exact win [2,3,5,11,7,1] 0 [9,4,10,6,0] 1 hK (by decide)
                      · have hK := consK hK hw0
                        exact win [2,3,12,1] 0 [9,4,5,6,0] 2 hK (by decide)
                      · have hK := consK hK hw0
                        exact win [2,3,5,11,7,1] 0 [9,4,10,6,0] 3 hK (by decide)
                      · exact absurd (by decide) hN0
                      · have hK := consK hK hw0
                        exact win [2,3,5,11,7,1] 0 [9,4,10,6,0,8,12] 4 hK (by decide)
                      · have hK := consK hK hw0
                        exact win [2,3,5,11,7,1] 0 [9,4,10,6,0] 0 hK (by decide)
                      · have hK := consK hK hw0
                        exact win [2,3,5,11,7,1] 0 [9,4,10,6,0] 2 hK (by decide)
                      · have hK := consK hK hw0
                        exact win [2,3,12,1] 0 [9,4,5,6,0,11] 4 hK (by decide)
                      · have hK := consK hK hw0
                        exact win [2,3,5,11,7,1] 0 [9,4,10,6,0,12] 4 hK (by decide)
                    · have hK := consK hK hw11
                      exact win [2,3,12,0,7] 0 [9,4,5,11,8,1] 2 hK (by decide)
                    · have hK := consK hK hw11
                      exact win [2,3,12,0,1] 0 [9,4,5,11] 0 hK (by decide)
                    · have hK := consK hK hw11
                      exact win [2,3,12,0,1] 0 [9,4,5,11,10] 2 hK (by decide)
                    · exact absurd rfl hn11
                    · have hK := consK hK hw11
                      obtain ⟨w12, hw12, hl12, hn12, hN12⟩ := ext hM 12 (by decide)
                      interval_cases w12
                      · exact absurd (by decide) hN12
                      · exact absurd (by decide) hN12
                      · have hK := consK hK hw12
                        exact win [2,3,12] 0 [9,4,5,6,0,1] 2 hK (by decide)
                      · have hK := consK hK hw12
                        exact win [2,3,12] 1 [9,4,5,6,0,1] 2 hK (by decide)
                      · have hK := consK hK hw12
                        exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 1 hK (by decide)
                      · have hK := consK hK hw12
                        exact win [2,12,5,11] 1 [9,3,4,10,6,0,1] 1 hK (by decide)
                      · have hK := consK hK hw12
                        exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 3 hK (by decide)
                      · have hK := consK hK hw12
                        exact win [2,3,5,11,0,1] 0 [9,4,10,6,12,7,8] 4 hK (by decide)
                      · have hK := consK hK hw12
                        exact win [2,3,5,11,0,1] 0 [9,4,10,6,12,8] 4 hK (by decide)
                      · have hK := consK hK hw12
                        exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 0 hK (by decide)
                      · have hK := consK hK hw12
                        exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 2 hK (by decide)
                      · have hK := consK hK hw12
                        exact win [2,3,12,11] 2 [9,4,5,6,0,1] 2 hK (by decide)
                      · exact absurd rfl hn12
                  · exact absurd (by decide) hN9
                  · exact absurd (by decide) hN9
                  · have hK := consK hK hw9
                    exact win [2,3,4,10,6] 0 [9,5,11,0,1] 1 hK (by decide)
                  · have hK := consK hK hw9
                    exact win [2,3,4,10] 0 [9,6,0,1,5] 1 hK (by decide)
                  · have hK := consK hK hw9
                    exact win [2,3,4,5,6] 0 [9,7,8,12,0] 1 hK (by decide)
                  · have hK := consK hK hw9
                    exact win [2,3,4,5,6] 0 [9,8,12,0,7] 1 hK (by decide)
                  · exact absurd rfl hn9
                  · have hK := consK hK hw9
                    exact win [2,3,4] 0 [9,10,5,6,0,1] 2 hK (by decide)
                  · have hK := consK hK hw9
                    exact win [2,3,4,5,6] 0 [9,11,0,7,8,12] 2 hK (by decide)
                  · have hK := consK hK hw9
                    exact win [2,3,4,5,6] 0 [9,12,0,7,8] 1 hK (by decide)
                · have hK := consK hK hw4
                  exact win [2,12,0,1] 0 [9,3,4] 1 hK (by decide)
                · exact absurd rfl hn4
                · exact absurd (by decide) hN4
                · have hK := consK hK hw4
                  obtain ⟨w9, hw9, hl9, hn9, hN9⟩ := ext hM 9 (by decide)
                  interval_cases w9
                  · have hK := consK hK hw9
                    exact win [2,3,4,5,6] 0 [9,0,7,8,12] 1 hK (by decide)
                  · have hK := consK hK hw9
                    exact win [2,3,4,10,6] 0 [9,1,5,11,0] 1 hK (by decide)
                  · have hK := consK hK hw9
                    obtain ⟨w11, hw11, hl11, hn11, hN11⟩ := ext hM 11 (by decide)
                    interval_cases w11
                    · exact absurd (by decide) hN11
                    · have hK := consK hK hw11
                      exact win [2,3,5,11,1] 0 [9,4,10,6,0,7,8,12] 4 hK (by decide)
                    · have hK := consK hK hw11
                      exact win [2,3,5,11] 0 [9,4,10,6,0,7,8,12] 4 hK (by decide)
                    · have hK := consK hK hw11
                      exact win [2,3,5,11] 1 [9,4,10,6,0,7,8,12] 4 hK (by decide)
                    · have hK := consK hK hw11
                      exact win [2,3,12,0,1] 0 [9,4,5,11] 1 hK (by decide)
                    · have hK := consK hK hw11
                      exact win [2,3,5,11] 2 [9,4,10,6,0,7,8,12] 4 hK (by decide)
                    · exact absurd (by decide) hN11
                    · have hK := consK hK hw11
                      obtain ⟨w0, hw0, hl0, hn0, hN0⟩ := ext hM 0 (by decide)
                      interval_cases w0
                      · exact absurd rfl hn0
                      · exact absurd (by decide) hN0
                      · have hK := consK hK hw0
                        exact win [2,3,12,0] 0 [9,4,5,11,7,1] 2 hK (by decide)
                      · have hK := consK hK hw0
                        exact win [2,3,12,0] 1 [9,4,5,11,7,1] 2 hK (by decide)
                      · have hK := consK hK hw0
                        exact win [2,3,5,11,7,1] 0 [9,4,10,6,0] 1 hK (by decide)
                      · have hK := consK hK hw0
                        exact win [2,3,12,1] 0 [9,4,5,6,0] 2 hK (by decide)
                      · have hK := consK hK hw0
                        exact win [2,3,5,11,7,1] 0 [9,4,10,6,0] 3 hK (by decide)
                      · exact absurd (by decide) hN0
                      · have hK := consK hK hw0
                        exact win [2,3,5,11,7,1] 0 [9,4,10,6,0,8,12] 4 hK (by decide)
                      · have hK := consK hK hw0
                        exact win [2,3,5,11,7,1] 0 [9,4,10,6,0] 0 hK (by decide)
                      · have hK := consK hK hw0
                        exact win [2,3,5,11,7,1] 0 [9,4,10,6,0] 2 hK (by decide)
                      · have hK := consK hK hw0
                        exact win [2,3,12,1] 0 [9,4,5,6,0,11] 4 hK (by decide)
                      · have hK := consK hK hw0
                        exact win [2,3,5,11,7,1] 0 [9,4,10,6,0,12] 4 hK (by decide)
                    · have hK := consK hK hw11
                      exact win [2,3,12,0,7] 0 [9,4,5,11,8,1] 2 hK (by decide)
                    · have hK := consK hK hw11
                      exact win [2,3,12,0,1] 0 [9,4,5,11] 0 hK (by decide)
                    · have hK := consK hK hw11
                      exact win [2,3,5,11,10] 2 [9,4,6,0,7,8,12] 3 hK (by decide)
                    · exact absurd rfl hn11
                    · have hK := consK hK hw11
                      obtain ⟨w12, hw12, hl12, hn12, hN12⟩ := ext hM 12 (by decide)
                      interval_cases w12
                      · exact absurd (by decide) hN12
                      · exact absurd (by decide) hN12
                      · have hK := consK hK hw12
                        exact win [2,3,12] 0 [9,4,5,6,0,1] 2 hK (by decide)
                      · have hK := consK hK hw12
                        exact win [2,3,12] 1 [9,4,5,6,0,1] 2 hK (by decide)
                      · have hK := consK hK hw12
                        exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 1 hK (by decide)
                      · have hK := consK hK hw12
                        exact win [2,12,5,11] 1 [9,3,4,10,6,0,1] 1 hK (by decide)
                      · have hK := consK hK hw12
                        exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 3 hK (by decide)
                      · have hK := consK hK hw12
                        exact win [2,3,5,11,0,1] 0 [9,4,10,6,12,7,8] 4 hK (by decide)
                      · have hK := consK hK hw12
                        exact win [2,3,5,11,0,1] 0 [9,4,10,6,12,8] 4 hK (by decide)
                      · have hK := consK hK hw12
                        exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 0 hK (by decide)
                      · have hK := consK hK hw12
                        exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 2 hK (by decide)
                      · have hK := consK hK hw12
                        exact win [2,3,12,11] 2 [9,4,5,6,0,1] 2 hK (by decide)
                      · exact absurd rfl hn12
                  · exact absurd (by decide) hN9
                  · exact absurd (by decide) hN9
                  · have hK := consK hK hw9
                    exact win [2,3,4,10,6] 0 [9,5,11,0,1] 1 hK (by decide)
                  · have hK := consK hK hw9
                    exact win [2,3,4,10] 0 [9,6,0,1,5] 1 hK (by decide)
                  · have hK := consK hK hw9
                    exact win [2,3,4,5,6] 0 [9,7,8,12,0] 1 hK (by decide)
                  · have hK := consK hK hw9
                    exact win [2,3,4,5,6] 0 [9,8,12,0,7] 1 hK (by decide)
                  · exact absurd rfl hn9
                  · have hK := consK hK hw9
                    exact win [2,3,4,6] 0 [9,10,5,11,0,1] 2 hK (by decide)
                  · have hK := consK hK hw9
                    exact win [2,3,4,5,6] 0 [9,11,0,7,8,12] 2 hK (by decide)
                  · have hK := consK hK hw9
                    exact win [2,3,4,5,6] 0 [9,12,0,7,8] 1 hK (by decide)
                · have hK := consK hK hw4
                  exact win [2,3,5,6] 0 [9,4,7,8,12,0] 2 hK (by decide)
                · have hK := consK hK hw4
                  exact win [2,3,5,6] 0 [9,4,8,12,0,7] 2 hK (by decide)
                · have hK := consK hK hw4
                  exact win [2,3,5,6,0,1] 0 [9,4] 0 hK (by decide)
                · exact absurd (by decide) hN4
                · have hK := consK hK hw4
                  exact win [2,3,5,6] 0 [9,4,11,0,7,8,12] 3 hK (by decide)
                · have hK := consK hK hw4
                  exact win [2,3,5,6] 0 [9,4,12,0,7,8] 2 hK (by decide)
              · have hK := consK hK hw10
                exact win [2,12,0,1] 0 [9,3,4,10] 1 hK (by decide)
              · have hK := consK hK hw10
                exact win [2,3,5,6,0,1] 0 [9,4,10] 1 hK (by decide)
              · exact absurd (by decide) hN10
              · exact absurd (by decide) hN10
              · have hK := consK hK hw10
                exact win [2,3,5,6] 0 [9,4,10,7,8,12,0] 3 hK (by decide)
              · have hK := consK hK hw10
                exact win [2,3,5,6] 0 [9,4,10,8,12,0,7] 3 hK (by decide)
              · have hK := consK hK hw10
                exact win [2,3,5,6,0,1] 0 [9,4,10] 0 hK (by decide)
              · exact absurd rfl hn10
              · have hK := consK hK hw10
                exact win [2,3,5,6] 0 [9,4,10,11,0,7,8,12] 4 hK (by decide)
              · have hK := consK hK hw10
                exact win [2,3,5,6] 0 [9,4,10,12,0,7,8] 3 hK (by decide)
          · have hK := consK hK hw6
            exact win [2,12,0,1] 0 [9,3,4,5,6] 1 hK (by decide)
          · have hK := consK hK hw6
            exact win [2,3,5,11,0,1] 0 [9,4,10,6] 1 hK (by decide)
          · have hK := consK hK hw6
            exact win [2,12,0,1] 0 [9,3,4,5,6] 3 hK (by decide)
          · exact absurd rfl hn6
          · have hK := consK hK hw6
            obtain ⟨w0, hw0, hl0, hn0, hN0⟩ := ext hM 0 (by decide)
            interval_cases w0
            · exact absurd rfl hn0
            · exact absurd (by decide) hN0
            · have hK := consK hK hw0
              exact win [2,12,0] 0 [9,3,4,5,6,7,1] 1 hK (by decide)
            · have hK := consK hK hw0
              exact win [2,12,1] 0 [9,3,4,5,6,0] 1 hK (by decide)
            · have hK := consK hK hw0
              exact win [2,12,1] 0 [9,3,4,5,6,0] 2 hK (by decide)
            · have hK := consK hK hw0
              exact win [2,12,0,5,11] 2 [9,3,4,10,6,7,1] 1 hK (by decide)
            · have hK := consK hK hw0
              exact win [2,12,1] 0 [9,3,4,5,6,0] 4 hK (by decide)
            · exact absurd (by decide) hN0
            · have hK := consK hK hw0
              exact win [2,12,0,8] 0 [9,3,4,5,6,7,1] 1 hK (by decide)
            · have hK := consK hK hw0
              exact win [2,12,1] 0 [9,3,4,5,6,0] 0 hK (by decide)
            · have hK := consK hK hw0
              exact win [2,12,1] 0 [9,3,4,5,6,0,10] 3 hK (by decide)
            · have hK := consK hK hw0
              exact win [2,12,0,11] 2 [9,3,4,5,6,7,1] 1 hK (by decide)
            · have hK := consK hK hw0
              exact win [2,12,0] 1 [9,3,4,5,6,7,1] 1 hK (by decide)
          · have hK := consK hK hw6
            exact win [2,12,0,7] 0 [9,3,4,5,6,8,1] 1 hK (by decide)
          · have hK := consK hK hw6
            exact win [2,3,5,11,0,1] 0 [9,4,10,6] 0 hK (by decide)
          · have hK := consK hK hw6
            exact win [2,3,5,11,0,1] 0 [9,4,10,6] 2 hK (by decide)
          · have hK := consK hK hw6
            exact win [2,12,0,1] 0 [9,3,4,5,6,11] 4 hK (by decide)
          · exact absurd (by decide) hN6
        · have hK := consK hK hw7
          exact win [2,12,1] 0 [9,3,4,5,6,0,7] 1 hK (by decide)
        · have hK := consK hK hw7
          exact win [2,12,1] 0 [9,3,4,5,6,0,7] 2 hK (by decide)
        · have hK := consK hK hw7
          exact win [2,12,1] 0 [9,3,4,5,6,0,7] 3 hK (by decide)
        · have hK := consK hK hw7
          exact win [2,12,1] 0 [9,3,4,5,6,0,7] 4 hK (by decide)
        · exact absurd rfl hn7
        · exact absurd (by decide) hN7
        · have hK := consK hK hw7
          exact win [2,12,1] 0 [9,3,4,5,6,0,7] 0 hK (by decide)
        · have hK := consK hK hw7
          exact win [2,12,1] 0 [9,3,4,5,6,0,7,10] 3 hK (by decide)
        · have hK := consK hK hw7
          exact win [2,12,1] 0 [9,3,4,5,6,0,7,11] 5 hK (by decide)
        · have hK := consK hK hw7
          obtain ⟨w6, hw6, hl6, hn6, hN6⟩ := ext hM 6 (by decide)
          interval_cases w6
          · exact absurd (by decide) hN6
          · have hK := consK hK hw6
            exact win [2,12,0,7,8] 0 [9,3,4,5,6,1] 1 hK (by decide)
          · have hK := consK hK hw6
            obtain ⟨w3, hw3, hl3, hn3, hN3⟩ := ext hM 3 (by decide)
            interval_cases w3
            · have hK := consK hK hw3
              exact win [2,3,0,7,8] 0 [9,4,5,6,12,1] 2 hK (by decide)
            · have hK := consK hK hw3
              exact win [2,3,1] 0 [9,4,5,6,0,7,8,12] 4 hK (by decide)
            · have hK := consK hK hw3
              exact win [2,3] 0 [9,4,5,6,0,1] 2 hK (by decide)
            · exact absurd rfl hn3
            · exact absurd (by decide) hN3
            · exact absurd (by decide) hN3
            · have hK := consK hK hw3
              exact win [2,3,6] 0 [9,4,5,11,0,1] 2 hK (by decide)
            · have hK := consK hK hw3
              exact win [2,3,7,8] 0 [9,4,5,6,0,1] 2 hK (by decide)
            · have hK := consK hK hw3
              exact win [2,3,8,1] 0 [9,4,5,6,0,7,12] 4 hK (by decide)
            · have hK := consK hK hw3
              exact win [2,12,0,1] 0 [9,3] 0 hK (by decide)
            · have hK := consK hK hw3
              exact win [2,3,10,6] 0 [9,4,5,11,0,1] 2 hK (by decide)
            · have hK := consK hK hw3
              exact win [2,3,11,0,7,8] 0 [9,4,5,6,12,1] 2 hK (by decide)
            · have hK := consK hK hw3
              obtain ⟨w10, hw10, hl10, hn10, hN10⟩ := ext hM 10 (by decide)
              interval_cases w10
              · have hK := consK hK hw10
                exact win [2,3,5,6] 0 [9,4,10,0,7,8,12] 3 hK (by decide)
              · have hK := consK hK hw10
                exact win [2,12,0,7,8] 0 [9,3,4,10,1] 1 hK (by decide)
              · have hK := consK hK hw10
                obtain ⟨w4, hw4, hl4, hn4, hN4⟩ := ext hM 4 (by decide)
                interval_cases w4
                · have hK := consK hK hw4
                  exact win [2,3,5,6] 0 [9,4,0,7,8,12] 2 hK (by decide)
                · have hK := consK hK hw4
                  exact win [2,12,0,7,8] 0 [9,3,4,1] 1 hK (by decide)
                · have hK := consK hK hw4
                  obtain ⟨w9, hw9, hl9, hn9, hN9⟩ := ext hM 9 (by decide)
                  interval_cases w9
                  · have hK := consK hK hw9
                    exact win [2,3,4,5,6] 0 [9,0,7,8,12] 1 hK (by decide)
                  · have hK := consK hK hw9
                    exact win [2,3,4,10,6] 0 [9,1,5,11,0] 1 hK (by decide)
                  · have hK := consK hK hw9
                    obtain ⟨w11, hw11, hl11, hn11, hN11⟩ := ext hM 11 (by decide)
                    interval_cases w11
                    · exact absurd (by decide) hN11
                    · have hK := consK hK hw11
                      exact win [2,3,5,11,1] 0 [9,4,10,6,0,7,8,12] 4 hK (by decide)
                    · have hK := consK hK hw11
                      exact win [2,3,5,11] 0 [9,4,10,6,0,7,8,12] 4 hK (by decide)
                    · have hK := consK hK hw11
                      exact win [2,3,5,11] 1 [9,4,10,6,0,7,8,12] 4 hK (by decide)
                    · have hK := consK hK hw11
                      exact win [2,3,12,0,1] 0 [9,4,5,11] 1 hK (by decide)
                    · have hK := consK hK hw11
                      exact win [2,3,5,11] 2 [9,4,10,6,0,7,8,12] 4 hK (by decide)
                    · exact absurd (by decide) hN11
                    · have hK := consK hK hw11
                      obtain ⟨w0, hw0, hl0, hn0, hN0⟩ := ext hM 0 (by decide)
                      interval_cases w0
                      · exact absurd rfl hn0
                      · exact absurd (by decide) hN0
                      · have hK := consK hK hw0
                        exact win [2,3,12,0] 0 [9,4,5,11,7,1] 2 hK (by decide)
                      · have hK := consK hK hw0
                        exact win [2,3,12,0] 1 [9,4,5,11,7,1] 2 hK (by decide)
                      · have hK := consK hK hw0
                        exact win [2,3,5,11,7,1] 0 [9,4,10,6,0] 1 hK (by decide)
                      · have hK := consK hK hw0
                        exact win [2,3,12,1] 0 [9,4,5,6,0] 2 hK (by decide)
                      · have hK := consK hK hw0
                        exact win [2,3,5,11,7,1] 0 [9,4,10,6,0] 3 hK (by decide)
                      · exact absurd (by decide) hN0
                      · have hK := consK hK hw0
                        exact win [2,3,5,11,7,1] 0 [9,4,10,6,0,8,12] 4 hK (by decide)
                      · have hK := consK hK hw0
                        exact win [2,3,5,11,7,1] 0 [9,4,10,6,0] 0 hK (by decide)
                      · have hK := consK hK hw0
                        exact win [2,3,5,11,7,1] 0 [9,4,10,6,0] 2 hK (by decide)
                      · have hK := consK hK hw0
                        exact win [2,3,12,1] 0 [9,4,5,6,0,11] 4 hK (by decide)
                      · have hK := consK hK hw0
                        exact win [2,3,5,11,7,1] 0 [9,4,10,6,0,12] 4 hK (by decide)
                    · have hK := consK hK hw11
                      exact win [2,3,5,11,8,1] 0 [9,4,10,6,0,7,12] 4 hK (by decide)
                    · have hK := consK hK hw11
                      exact win [2,3,12,0,1] 0 [9,4,5,11] 0 hK (by decide)
                    · have hK := consK hK hw11
                      exact win [2,3,12,0,1] 0 [9,4,5,11,10] 2 hK (by decide)
                    · exact absurd rfl hn11
                    · have hK := consK hK hw11
                      obtain ⟨w12, hw12, hl12, hn12, hN12⟩ := ext hM 12 (by decide)
                      interval_cases w12
                      · exact absurd (by decide) hN12
                      · exact absurd (by decide) hN12
                      · have hK := consK hK hw12
                        exact win [2,3,12] 0 [9,4,5,6,0,1] 2 hK (by decide)
                      · have hK := consK hK hw12
                        exact win [2,3,12] 1 [9,4,5,6,0,1] 2 hK (by decide)
                      · have hK := consK hK hw12
                        exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 1 hK (by decide)
                      · have hK := consK hK hw12
                        exact win [2,12,5,11] 1 [9,3,4,10,6,0,1] 1 hK (by decide)
                      · have hK := consK hK hw12
                        exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 3 hK (by decide)
                      · have hK := consK hK hw12
                        exact win [2,3,5,11,0,1] 0 [9,4,10,6,12,7,8] 4 hK (by decide)
                      · have hK := consK hK hw12
                        exact win [2,3,5,11,0,1] 0 [9,4,10,6,12,8] 4 hK (by decide)
                      · have hK := consK hK hw12
                        exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 0 hK (by decide)
                      · have hK := consK hK hw12
                        exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 2 hK (by decide)
                      · have hK := consK hK hw12
                        exact win [2,3,12,11] 2 [9,4,5,6,0,1] 2 hK (by decide)
                      · exact absurd rfl hn12
                  · exact absurd (by decide) hN9
                  · exact absurd (by decide) hN9
                  · have hK := consK hK hw9
                    exact win [2,3,4,10,6] 0 [9,5,11,0,1] 1 hK (by decide)
                  · have hK := consK hK hw9
                    exact win [2,3,4,10] 0 [9,6,0,1,5] 1 hK (by decide)
                  · have hK := consK hK hw9
                    exact win [2,3,4,5,6] 0 [9,7,8,12,0] 1 hK (by decide)
                  · have hK := consK hK hw9
                    exact win [2,3,4,5,6] 0 [9,8,12,0,7] 1 hK (by decide)
                  · exact absurd rfl hn9
                  · have hK := consK hK hw9
                    exact win [2,3,4] 0 [9,10,5,6,0,1] 2 hK (by decide)
                  · have hK := consK hK hw9
                    exact win [2,3,4,5,6] 0 [9,11,0,7,8,12] 2 hK (by decide)
                  · have hK := consK hK hw9
                    exact win [2,3,4,5,6] 0 [9,12,0,7,8] 1 hK (by decide)
                · have hK := consK hK hw4
                  exact win [2,12,0,1] 0 [9,3,4] 1 hK (by decide)
                · exact absurd rfl hn4
                · exact absurd (by decide) hN4
                · have hK := consK hK hw4
                  obtain ⟨w9, hw9, hl9, hn9, hN9⟩ := ext hM 9 (by decide)
                  interval_cases w9
                  · have hK := consK hK hw9
                    exact win [2,3,4,5,6] 0 [9,0,7,8,12] 1 hK (by decide)
                  · have hK := consK hK hw9
                    exact win [2,3,4,10,6] 0 [9,1,5,11,0] 1 hK (by decide)
                  · have hK := consK hK hw9
                    obtain ⟨w11, hw11, hl11, hn11, hN11⟩ := ext hM 11 (by decide)
                    interval_cases w11
                    · exact absurd (by decide) hN11
                    · have hK := consK hK hw11
                      exact win [2,3,5,11,1] 0 [9,4,10,6,0,7,8,12] 4 hK (by decide)
                    · have hK := consK hK hw11
                      exact win [2,3,5,11] 0 [9,4,10,6,0,7,8,12] 4 hK (by decide)
                    · have hK := consK hK hw11
                      exact win [2,3,5,11] 1 [9,4,10,6,0,7,8,12] 4 hK (by decide)
                    · have hK := consK hK hw11
                      exact win [2,3,12,0,1] 0 [9,4,5,11] 1 hK (by decide)
                    · have hK := consK hK hw11
                      exact win [2,3,5,11] 2 [9,4,10,6,0,7,8,12] 4 hK (by decide)
                    · exact absurd (by decide) hN11
                    · have hK := consK hK hw11
                      obtain ⟨w0, hw0, hl0, hn0, hN0⟩ := ext hM 0 (by decide)
                      interval_cases w0
                      · exact absurd rfl hn0
                      · exact absurd (by decide) hN0
                      · have hK := consK hK hw0
                        exact win [2,3,12,0] 0 [9,4,5,11,7,1] 2 hK (by decide)
                      · have hK := consK hK hw0
                        exact win [2,3,12,0] 1 [9,4,5,11,7,1] 2 hK (by decide)
                      · have hK := consK hK hw0
                        exact win [2,3,5,11,7,1] 0 [9,4,10,6,0] 1 hK (by decide)
                      · have hK := consK hK hw0
                        exact win [2,3,12,1] 0 [9,4,5,6,0] 2 hK (by decide)
                      · have hK := consK hK hw0
                        exact win [2,3,5,11,7,1] 0 [9,4,10,6,0] 3 hK (by decide)
                      · exact absurd (by decide) hN0
                      · have hK := consK hK hw0
                        exact win [2,3,5,11,7,1] 0 [9,4,10,6,0,8,12] 4 hK (by decide)
                      · have hK := consK hK hw0
                        exact win [2,3,5,11,7,1] 0 [9,4,10,6,0] 0 hK (by decide)
                      · have hK := consK hK hw0
                        exact win [2,3,5,11,7,1] 0 [9,4,10,6,0] 2 hK (by decide)
                      · have hK := consK hK hw0
                        exact win [2,3,12,1] 0 [9,4,5,6,0,11] 4 hK (by decide)
                      · have hK := consK hK hw0
                        exact win [2,3,5,11,7,1] 0 [9,4,10,6,0,12] 4 hK (by decide)
                    · have hK := consK hK hw11
                      exact win [2,3,5,11,8,1] 0 [9,4,10,6,0,7,12] 4 hK (by decide)
                    · have hK := consK hK hw11
                      exact win [2,3,12,0,1] 0 [9,4,5,11] 0 hK (by decide)
                    · have hK := consK hK hw11
                      exact win [2,3,5,11,10] 2 [9,4,6,0,7,8,12] 3 hK (by decide)
                    · exact absurd rfl hn11
                    · have hK := consK hK hw11
                      obtain ⟨w12, hw12, hl12, hn12, hN12⟩ := ext hM 12 (by decide)
                      interval_cases w12
                      · exact absurd (by decide) hN12
                      · exact absurd (by decide) hN12
                      · have hK := consK hK hw12
                        exact win [2,3,12] 0 [9,4,5,6,0,1] 2 hK (by decide)
                      · have hK := consK hK hw12
                        exact win [2,3,12] 1 [9,4,5,6,0,1] 2 hK (by decide)
                      · have hK := consK hK hw12
                        exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 1 hK (by decide)
                      · have hK := consK hK hw12
                        exact win [2,12,5,11] 1 [9,3,4,10,6,0,1] 1 hK (by decide)
                      · have hK := consK hK hw12
                        exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 3 hK (by decide)
                      · have hK := consK hK hw12
                        exact win [2,3,5,11,0,1] 0 [9,4,10,6,12,7,8] 4 hK (by decide)
                      · have hK := consK hK hw12
                        exact win [2,3,5,11,0,1] 0 [9,4,10,6,12,8] 4 hK (by decide)
                      · have hK := consK hK hw12
                        exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 0 hK (by decide)
                      · have hK := consK hK hw12
                        exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 2 hK (by decide)
                      · have hK := consK hK hw12
                        exact win [2,3,12,11] 2 [9,4,5,6,0,1] 2 hK (by decide)
                      · exact absurd rfl hn12
                  · exact absurd (by decide) hN9
                  · exact absurd (by decide) hN9
                  · have hK := consK hK hw9
                    exact win [2,3,4,10,6] 0 [9,5,11,0,1] 1 hK (by decide)
                  · have hK := consK hK hw9
                    exact win [2,3,4,10] 0 [9,6,0,1,5] 1 hK (by decide)
                  · have hK := consK hK hw9
                    exact win [2,3,4,5,6] 0 [9,7,8,12,0] 1 hK (by decide)
                  · have hK := consK hK hw9
                    exact win [2,3,4,5,6] 0 [9,8,12,0,7] 1 hK (by decide)
                  · exact absurd rfl hn9
                  · have hK := consK hK hw9
                    exact win [2,3,4,6] 0 [9,10,5,11,0,1] 2 hK (by decide)
                  · have hK := consK hK hw9
                    exact win [2,3,4,5,6] 0 [9,11,0,7,8,12] 2 hK (by decide)
                  · have hK := consK hK hw9
                    exact win [2,3,4,5,6] 0 [9,12,0,7,8] 1 hK (by decide)
                · have hK := consK hK hw4
                  exact win [2,3,5,6] 0 [9,4,7,8,12,0] 2 hK (by decide)
                · have hK := consK hK hw4
                  exact win [2,3,5,6] 0 [9,4,8,12,0,7] 2 hK (by decide)
                · have hK := consK hK hw4
                  exact win [2,3,5,6,0,1] 0 [9,4] 0 hK (by decide)
                · exact absurd (by decide) hN4
                · have hK := consK hK hw4
                  exact win [2,3,5,6] 0 [9,4,11,0,7,8,12] 3 hK (by decide)
                · have hK := consK hK hw4
                  exact win [2,3,5,6] 0 [9,4,12,0,7,8] 2 hK (by decide)
              · have hK := consK hK hw10
                exact win [2,12,0,1] 0 [9,3,4,10] 1 hK (by decide)
              · have hK := consK hK hw10
                exact win [2,3,5,6,0,1] 0 [9,4,10] 1 hK (by decide)
              · exact absurd (by decide) hN10
              · exact absurd (by decide) hN10
              · have hK := consK hK hw10
                exact win [2,3,5,6] 0 [9,4,10,7,8,12,0] 3 hK (by decide)
              · have hK := consK hK hw10
                exact win [2,3,5,6] 0 [9,4,10,8,12,0,7] 3 hK (by decide)
              · have hK := consK hK hw10
                exact win [2,3,5,6,0,1] 0 [9,4,10] 0 hK (by decide)
              · exact absurd rfl hn10
              · have hK := consK hK hw10
                exact win [2,3,5,6] 0 [9,4,10,11,0,7,8,12] 4 hK (by decide)
              · have hK := consK hK hw10
                exact win [2,3,5,6] 0 [9,4,10,12,0,7,8] 3 hK (by decide)
          · have hK := consK hK hw6
            exact win [2,12,0,1] 0 [9,3,4,5,6] 1 hK (by decide)
          · have hK := consK hK hw6
            exact win [2,3,5,11,0,1] 0 [9,4,10,6] 1 hK (by decide)
          · have hK := consK hK hw6
            exact win [2,12,0,1] 0 [9,3,4,5,6] 3 hK (by decide)
          · exact absurd rfl hn6
          · have hK := consK hK hw6
            obtain ⟨w0, hw0, hl0, hn0, hN0⟩ := ext hM 0 (by decide)
            interval_cases w0
            · exact absurd rfl hn0
            · exact absurd (by decide) hN0
            · have hK := consK hK hw0
              exact win [2,12,0] 0 [9,3,4,5,6,7,1] 1 hK (by decide)
            · have hK := consK hK hw0
              exact win [2,12,1] 0 [9,3,4,5,6,0] 1 hK (by decide)
            · have hK := consK hK hw0
              exact win [2,12,1] 0 [9,3,4,5,6,0] 2 hK (by decide)
            · have hK := consK hK hw0
              exact win [2,12,0,5,11] 2 [9,3,4,10,6,7,1] 1 hK (by decide)
            · have hK := consK hK hw0
              exact win [2,12,1] 0 [9,3,4,5,6,0] 4 hK (by decide)
            · exact absurd (by decide) hN0
            · have hK := consK hK hw0
              exact win [2,12,0,8] 0 [9,3,4,5,6,7,1] 1 hK (by decide)
            · have hK := consK hK hw0
              exact win [2,12,1] 0 [9,3,4,5,6,0] 0 hK (by decide)
            · have hK := consK hK hw0
              exact win [2,12,1] 0 [9,3,4,5,6,0,10] 3 hK (by decide)
            · have hK := consK hK hw0
              exact win [2,12,0,11] 2 [9,3,4,5,6,7,1] 1 hK (by decide)
            · have hK := consK hK hw0
              exact win [2,12,0] 1 [9,3,4,5,6,7,1] 1 hK (by decide)
          · have hK := consK hK hw6
            exact win [2,12,0,7] 1 [9,3,4,5,6,8,1] 1 hK (by decide)
          · have hK := consK hK hw6
            exact win [2,3,5,11,0,1] 0 [9,4,10,6] 0 hK (by decide)
          · have hK := consK hK hw6
            exact win [2,3,5,11,0,1] 0 [9,4,10,6] 2 hK (by decide)
          · have hK := consK hK hw6
            exact win [2,12,0,1] 0 [9,3,4,5,6,11] 4 hK (by decide)
          · exact absurd (by decide) hN6
  · have hK := consK hK hw1
    exact win [2,3,5,11,0,7,8] 0 [9,4,10,6,12,1] 3 hK (by decide)
  · have hK := consK hK hw1
    obtain ⟨w0, hw0, hl0, hn0, hN0⟩ := ext hM 0 (by decide)
    interval_cases w0
    · exact absurd rfl hn0
    · exact absurd (by decide) hN0
    · have hK := consK hK hw0
      exact win [2,3,5,11,0] 0 [9,4,10,6,12,1,7] 5 hK (by decide)
    · have hK := consK hK hw0
      exact win [2,3,5,11,0] 1 [9,4,10,6,12,1,7] 5 hK (by decide)
    · have hK := consK hK hw0
      obtain ⟨w2, hw2, hl2, hn2, hN2⟩ := ext hM 2 (by decide)
      interval_cases w2
      · have hK := consK hK hw2
        exact win [2,0,7,8] 0 [9,3,4,5,6,12,1] 1 hK (by decide)
      · have hK := consK hK hw2
        exact win [2,1] 0 [9,3,4,5,6,0] 2 hK (by decide)
      · exact absurd rfl hn2
      · exact absurd (by decide) hN2
      · have hK := consK hK hw2
        obtain ⟨w3, hw3, hl3, hn3, hN3⟩ := ext hM 3 (by decide)
        interval_cases w3
        · have hK := consK hK hw3
          obtain ⟨w11, hw11, hl11, hn11, hN11⟩ := ext hM 11 (by decide)
          interval_cases w11
          · exact absurd (by decide) hN11
          · have hK := consK hK hw11
            exact win [2,3,5,11,1] 0 [9,4,10,6,0] 1 hK (by decide)
          · have hK := consK hK hw11
            exact win [2,3,5,11] 0 [9,4,10,6,0,1,7] 5 hK (by decide)
          · have hK := consK hK hw11
            exact win [2,3,5,11] 1 [9,4,10,6,0,1,7] 5 hK (by decide)
          · have hK := consK hK hw11
            exact win [2,3,0,1] 0 [9,4,5,11] 1 hK (by decide)
          · have hK := consK hK hw11
            exact win [2,3,5,11] 2 [9,4,10,6,0,1,7] 5 hK (by decide)
          · exact absurd (by decide) hN11
          · have hK := consK hK hw11
            exact win [2,3,5,11,7,1] 0 [9,4,10,6,0] 1 hK (by decide)
          · have hK := consK hK hw11
            exact win [2,3,5,11,8,1] 0 [9,4,10,6,0] 1 hK (by decide)
          · have hK := consK hK hw11
            exact win [2,3,0,1] 0 [9,4,5,11] 0 hK (by decide)
          · have hK := consK hK hw11
            exact win [2,3,0,1] 0 [9,4,5,11,10] 2 hK (by decide)
          · exact absurd rfl hn11
          · have hK := consK hK hw11
            exact win [2,3,5,11,12,1] 0 [9,4,10,6,0] 1 hK (by decide)
        · have hK := consK hK hw3
          exact win [2,3,1] 0 [9,4,5,6,0] 1 hK (by decide)
        · have hK := consK hK hw3
          exact win [2,3] 0 [9,4,5,6,0,1,7] 5 hK (by decide)
        · exact absurd rfl hn3
        · exact absurd (by decide) hN3
        · exact absurd (by decide) hN3
        · have hK := consK hK hw3
          exact win [2,3,6,12,1] 0 [9,4,5,11,0] 1 hK (by decide)
        · have hK := consK hK hw3
          exact win [2,3,7,1] 0 [9,4,5,6,0] 1 hK (by decide)
        · have hK := consK hK hw3
          exact win [2,3,8,1] 0 [9,4,5,6,0] 1 hK (by decide)
        · have hK := consK hK hw3
          exact win [2,4,5,6,0,1] 0 [9,3] 0 hK (by decide)
        · have hK := consK hK hw3
          exact win [2,3,10,6,12,1] 0 [9,4,5,11,0] 1 hK (by decide)
        · have hK := consK hK hw3
          obtain ⟨w5, hw5, hl5, hn5, hN5⟩ := ext hM 5 (by decide)
          interval_cases w5
          · have hK := consK hK hw5
            exact win [2,3,11,6,12,1] 0 [9,4,5,0] 1 hK (by decide)
          · have hK := consK hK hw5
            exact win [2,3,5,1] 0 [9,4,10,6,0] 1 hK (by decide)
          · have hK := consK hK hw5
            exact win [2,3,5] 0 [9,4,10,6,0,1,7] 5 hK (by decide)
          · have hK := consK hK hw5
            exact win [2,3,5] 1 [9,4,10,6,0,1,7] 5 hK (by decide)
          · have hK := consK hK hw5
            exact win [2,3,11,0,1] 0 [9,4,5] 1 hK (by decide)
          · exact absurd rfl hn5
          · exact absurd (by decide) hN5
          · have hK := consK hK hw5
            exact win [2,3,5,7,1] 0 [9,4,10,6,0] 1 hK (by decide)
          · have hK := consK hK hw5
            exact win [2,3,5,8,1] 0 [9,4,10,6,0] 1 hK (by decide)
          · have hK := consK hK hw5
            exact win [2,3,11,0,1] 0 [9,4,5] 0 hK (by decide)
          · have hK := consK hK hw5
            exact win [2,3,11,0,1] 0 [9,4,5,10] 2 hK (by decide)
          · exact absurd (by decide) hN5
          · have hK := consK hK hw5
            exact win [2,3,5,12,1] 0 [9,4,10,6,0] 1 hK (by decide)
        · have hK := consK hK hw3
          exact win [2,3,12,1] 0 [9,4,5,6,0] 1 hK (by decide)
      · have hK := consK hK hw2
        exact win [2,5,11,0,7,8] 0 [9,3,4,10,6,12,1] 1 hK (by decide)
      · have hK := consK hK hw2
        exact win [2,6,12,1] 0 [9,3,4,5,11,0] 2 hK (by decide)
      · have hK := consK hK hw2
        exact win [2,7,1] 0 [9,3,4,5,6,0] 2 hK (by decide)
      · have hK := consK hK hw2
        exact win [2,8,1] 0 [9,3,4,5,6,0] 2 hK (by decide)
      · exact absurd (by decide) hN2
      · have hK := consK hK hw2
        exact win [2,10,6,12,1] 0 [9,3,4,5,11,0] 2 hK (by decide)
      · have hK := consK hK hw2
        exact win [2,11,0,7,8] 0 [9,3,4,5,6,12,1] 1 hK (by decide)
      · have hK := consK hK hw2
        exact win [2,12,1] 0 [9,3,4,5,6,0] 2 hK (by decide)
    · have hK := consK hK hw0
      exact win [2,3,5,11,0] 2 [9,4,10,6,12,1,7] 5 hK (by decide)
    · have hK := consK hK hw0
      obtain ⟨w2, hw2, hl2, hn2, hN2⟩ := ext hM 2 (by decide)
      interval_cases w2
      · have hK := consK hK hw2
        exact win [2,0,7,8] 0 [9,3,4,5,6,12,1] 1 hK (by decide)
      · have hK := consK hK hw2
        exact win [2,1] 0 [9,3,4,5,6,0] 4 hK (by decide)
      · exact absurd rfl hn2
      · exact absurd (by decide) hN2
      · have hK := consK hK hw2
        obtain ⟨w10, hw10, hl10, hn10, hN10⟩ := ext hM 10 (by decide)
        interval_cases w10
        · have hK := consK hK hw10
          exact win [2,4,10,0,7,8] 0 [9,3,5,6,12,1] 1 hK (by decide)
        · have hK := consK hK hw10
          exact win [2,3,5,6,0] 3 [9,4,10,1,7] 3 hK (by decide)
        · have hK := consK hK hw10
          exact win [2,4,10] 0 [9,3,5,6,0,1] 1 hK (by decide)
        · have hK := consK hK hw10
          obtain ⟨w3, hw3, hl3, hn3, hN3⟩ := ext hM 3 (by decide)
          interval_cases w3
          · have hK := consK hK hw3
            obtain ⟨w11, hw11, hl11, hn11, hN11⟩ := ext hM 11 (by decide)
            interval_cases w11
            · exact absurd (by decide) hN11
            · have hK := consK hK hw11
              exact win [2,3,5,11,1] 0 [9,4,10,6,0] 3 hK (by decide)
            · have hK := consK hK hw11
              exact win [2,3,5,11] 0 [9,4,10,6,0,1,7] 5 hK (by decide)
            · have hK := consK hK hw11
              exact win [2,3,5,11] 1 [9,4,10,6,0,1,7] 5 hK (by decide)
            · have hK := consK hK hw11
              exact win [2,3,0,1] 0 [9,4,5,11] 1 hK (by decide)
            · have hK := consK hK hw11
              exact win [2,3,5,11] 2 [9,4,10,6,0,1,7] 5 hK (by decide)
            · exact absurd (by decide) hN11
            · have hK := consK hK hw11
              exact win [2,3,5,11,7,1] 0 [9,4,10,6,0] 3 hK (by decide)
            · have hK := consK hK hw11
              exact win [2,3,5,11,8,1] 0 [9,4,10,6,0] 3 hK (by decide)
            · have hK := consK hK hw11
              exact win [2,3,0,1] 0 [9,4,5,11] 0 hK (by decide)
            · have hK := consK hK hw11
              exact win [2,3,0,1] 0 [9,4,5,11,10] 2 hK (by decide)
            · exact absurd rfl hn11
            · have hK := consK hK hw11
              exact win [2,3,5,11,12,1] 0 [9,4,10,6,0] 3 hK (by decide)
          · have hK := consK hK hw3
            exact win [2,3,1] 0 [9,4,5,6,0] 3 hK (by decide)
          · have hK := consK hK hw3
            exact win [2,3] 0 [9,4,5,6,0,1,7] 5 hK (by decide)
          · exact absurd rfl hn3
          · exact absurd (by decide) hN3
          · exact absurd (by decide) hN3
          · have hK := consK hK hw3
            exact win [2,4,5,11,0,7,8] 0 [9,3,6,12,1] 1 hK (by decide)
          · have hK := consK hK hw3
            exact win [2,3,7,1] 0 [9,4,5,6,0] 3 hK (by decide)
          · have hK := consK hK hw3
            exact win [2,3,8,1] 0 [9,4,5,6,0] 3 hK (by decide)
          · have hK := consK hK hw3
            exact win [2,4,5,6,0,1] 0 [9,3] 0 hK (by decide)
          · have hK := consK hK hw3
            exact win [2,3,10] 1 [9,4,5,6,0,1,7] 5 hK (by decide)
          · have hK := consK hK hw3
            obtain ⟨w5, hw5, hl5, hn5, hN5⟩ := ext hM 5 (by decide)
            interval_cases w5
            · have hK := consK hK hw5
              exact win [2,4,5,0,7,8] 0 [9,3,11,6,12,1] 1 hK (by decide)
            · have hK := consK hK hw5
              exact win [2,3,5,1] 0 [9,4,10,6,0] 3 hK (by decide)
            · have hK := consK hK hw5
              exact win [2,3,5] 0 [9,4,10,6,0,1,7] 5 hK (by decide)
            · have hK := consK hK hw5
              exact win [2,3,5] 1 [9,4,10,6,0,1,7] 5 hK (by decide)
            · have hK := consK hK hw5
              exact win [2,3,11,0,1] 0 [9,4,5] 1 hK (by decide)
            · exact absurd rfl hn5
            · exact absurd (by decide) hN5
            · have hK := consK hK hw5
              exact win [2,3,5,7,1] 0 [9,4,10,6,0] 3 hK (by decide)
            · have hK := consK hK hw5
              exact win [2,3,5,8,1] 0 [9,4,10,6,0] 3 hK (by decide)
            · have hK := consK hK hw5
              exact win [2,3,11,0,1] 0 [9,4,5] 0 hK (by decide)
            · have hK := consK hK hw5
              exact win [2,3,11,0,1] 0 [9,4,5,10] 2 hK (by decide)
            · exact absurd (by decide) hN5
            · have hK := consK hK hw5
              exact win [2,3,5,12,1] 0 [9,4,10,6,0] 3 hK (by decide)
          · have hK := consK hK hw3
            exact win [2,3,12,1] 0 [9,4,5,6,0] 3 hK (by decide)
        · have hK := consK hK hw10
          exact win [2,3,5,6,0,1] 0 [9,4,10] 1 hK (by decide)
        · exact absurd (by decide) hN10
        · exact absurd (by decide) hN10
        · have hK := consK hK hw10
          exact win [2,3,5,6,0] 3 [9,4,10,7,1] 3 hK (by decide)
        · have hK := consK hK hw10
          exact win [2,3,5,6,0] 3 [9,4,10,8,1,7] 4 hK (by decide)
        · have hK := consK hK hw10
          exact win [2,3,5,6,0,1] 0 [9,4,10] 0 hK (by decide)
        · exact absurd rfl hn10
        · have hK := consK hK hw10
          exact win [2,4,10,11,0,7,8] 0 [9,3,5,6,12,1] 1 hK (by decide)
        · have hK := consK hK hw10
          exact win [2,3,5,6,0] 3 [9,4,10,12,1,7] 4 hK (by decide)
      · have hK := consK hK hw2
        exact win [2,5,11,0,7,8] 0 [9,3,4,10,6,12,1] 1 hK (by decide)
      · have hK := consK hK hw2
        obtain ⟨w11, hw11, hl11, hn11, hN11⟩ := ext hM 11 (by decide)
        interval_cases w11
        · exact absurd (by decide) hN11
        · have hK := consK hK hw11
          exact win [2,3,5,11,1] 0 [9,4,10,6,0] 3 hK (by decide)
        · have hK := consK hK hw11
          exact win [2,3,5,11] 0 [9,4,10,6,0,1,7] 5 hK (by decide)
        · have hK := consK hK hw11
          exact win [2,3,5,11] 1 [9,4,10,6,0,1,7] 5 hK (by decide)
        · have hK := consK hK hw11
          exact win [2,6,0,1] 0 [9,3,4,5,11] 2 hK (by decide)
        · have hK := consK hK hw11
          exact win [2,3,5,11] 2 [9,4,10,6,0,1,7] 5 hK (by decide)
        · exact absurd (by decide) hN11
        · have hK := consK hK hw11
          exact win [2,3,5,11,7,1] 0 [9,4,10,6,0] 3 hK (by decide)
        · have hK := consK hK hw11
          exact win [2,3,5,11,8,1] 0 [9,4,10,6,0] 3 hK (by decide)
        · have hK := consK hK hw11
          exact win [2,6,0,1] 0 [9,3,4,5,11] 0 hK (by decide)
        · have hK := consK hK hw11
          exact win [2,6,0,1] 0 [9,3,4,5,11,10] 3 hK (by decide)
        · exact absurd rfl hn11
        · have hK := consK hK hw11
          exact win [2,3,5,11,12,1] 0 [9,4,10,6,0] 3 hK (by decide)
      · have hK := consK hK hw2
        exact win [2,7,1] 0 [9,3,4,5,6,0] 4 hK (by decide)
      · have hK := consK hK hw2
        exact win [2,8,1] 0 [9,3,4,5,6,0] 4 hK (by decide)
      · exact absurd (by decide) hN2
      · have hK := consK hK hw2
        obtain ⟨w10, hw10, hl10, hn10, hN10⟩ := ext hM 10 (by decide)
        interval_cases w10
        · have hK := consK hK hw10
          exact win [2,10,0,7,8] 0 [9,3,4,5,6,12,1] 1 hK (by decide)
        · have hK := consK hK hw10
          exact win [2,3,5,6,0] 3 [9,4,10,1,7] 3 hK (by decide)
        · have hK := consK hK hw10
          exact win [2,10] 0 [9,3,4,5,6,0,1] 1 hK (by decide)
        · have hK := consK hK hw10
          obtain ⟨w11, hw11, hl11, hn11, hN11⟩ := ext hM 11 (by decide)
          interval_cases w11
          · exact absurd (by decide) hN11
          · have hK := consK hK hw11
            exact win [2,3,5,11,1] 0 [9,4,10,6,0] 3 hK (by decide)
          · have hK := consK hK hw11
            exact win [2,3,5,11] 0 [9,4,10,6,0,1,7] 5 hK (by decide)
          · have hK := consK hK hw11
            exact win [2,3,5,11] 1 [9,4,10,6,0,1,7] 5 hK (by decide)
          · have hK := consK hK hw11
            exact win [2,10,6,0,1] 0 [9,3,4,5,11] 2 hK (by decide)
          · have hK := consK hK hw11
            exact win [2,3,5,11] 2 [9,4,10,6,0,1,7] 5 hK (by decide)
          · exact absurd (by decide) hN11
          · have hK := consK hK hw11
            exact win [2,3,5,11,7,1] 0 [9,4,10,6,0] 3 hK (by decide)
          · have hK := consK hK hw11
            exact win [2,3,5,11,8,1] 0 [9,4,10,6,0] 3 hK (by decide)
          · have hK := consK hK hw11
            exact win [2,10,6,0,1] 0 [9,3,4,5,11] 0 hK (by decide)
          · have hK := consK hK hw11
            obtain ⟨w3, hw3, hl3, hn3, hN3⟩ := ext hM 3 (by decide)
            interval_cases w3
            · have hK := consK hK hw3
              exact win [2,3,0,1] 0 [9,4,5,11,10] 2 hK (by decide)
            · have hK := consK hK hw3
              exact win [2,3,1] 0 [9,4,5,6,0] 3 hK (by decide)
            · have hK := consK hK hw3
              exact win [2,3] 0 [9,4,5,6,0,1,7] 5 hK (by decide)
            · exact absurd rfl hn3
            · exact absurd (by decide) hN3
            · exact absurd (by decide) hN3
            · have hK := consK hK hw3
              exact win [2,3,6,0,1] 0 [9,4,5,11,10] 2 hK (by decide)
            · have hK := consK hK hw3
              exact win [2,3,7,1] 0 [9,4,5,6,0] 3 hK (by decide)
            · have hK := consK hK hw3
              exact win [2,3,8,1] 0 [9,4,5,6,0] 3 hK (by decide)
            · have hK := consK hK hw3
              exact win [2,10,5,6,0,1] 0 [9,3] 0 hK (by decide)
            · have hK := consK hK hw3
              exact win [2,3,10] 1 [9,4,5,6,0,1,7] 5 hK (by decide)
            · have hK := consK hK hw3
              exact win [2,3,11,10] 1 [9,4,5,6,0,1,7] 5 hK (by decide)
            · have hK := consK hK hw3
              exact win [2,3,12,0,1] 0 [9,4,5,11,10] 2 hK (by decide)
          · exact absurd rfl hn11
          · have hK := consK hK hw11
            exact win [2,3,5,11,12,1] 0 [9,4,10,6,0] 3 hK (by decide)
        · have hK := consK hK hw10
          exact win [2,3,5,6,0,1] 0 [9,4,10] 1 hK (by decide)
        · exact absurd (by decide) hN10
        · exact absurd (by decide) hN10
        · have hK := consK hK hw10
          exact win [2,3,5,6,0] 3 [9,4,10,7,1] 3 hK (by decide)
        · have hK := consK hK hw10
          exact win [2,3,5,6,0] 3 [9,4,10,8,1,7] 4 hK (by decide)
        · have hK := consK hK hw10
          exact win [2,3,5,6,0,1] 0 [9,4,10] 0 hK (by decide)
        · exact absurd rfl hn10
        · have hK := consK hK hw10
          exact win [2,10,11,0,7,8] 0 [9,3,4,5,6,12,1] 1 hK (by decide)
        · have hK := consK hK hw10
          exact win [2,3,5,6,0] 3 [9,4,10,12,1,7] 4 hK (by decide)
      · have hK := consK hK hw2
        exact win [2,11,0,7,8] 0 [9,3,4,5,6,12,1] 1 hK (by decide)
      · have hK := consK hK hw2
        exact win [2,12,1] 0 [9,3,4,5,6,0] 4 hK (by decide)
    · exact absurd (by decide) hN0
    · have hK := consK hK hw0
      exact win [2,3,5,11,0,8] 0 [9,4,10,6,12,1,7] 5 hK (by decide)
    · have hK := consK hK hw0
      obtain ⟨w2, hw2, hl2, hn2, hN2⟩ := ext hM 2 (by decide)
      interval_cases w2
      · have hK := consK hK hw2
        exact win [2,0,7,8] 0 [9,3,4,5,6,12,1] 1 hK (by decide)
      · have hK := consK hK hw2
        exact win [2,1] 0 [9,3,4,5,6,0] 0 hK (by decide)
      · exact absurd rfl hn2
      · exact absurd (by decide) hN2
      · have hK := consK hK hw2
        exact win [2,4,10,6,12,1] 0 [9,3,5,11,0] 0 hK (by decide)
      · have hK := consK hK hw2
        exact win [2,5,11,0,7,8] 0 [9,3,4,10,6,12,1] 1 hK (by decide)
      · have hK := consK hK hw2
        exact win [2,6,12,1] 0 [9,3,4,5,11,0] 0 hK (by decide)
      · have hK := consK hK hw2
        exact win [2,7,1] 0 [9,3,4,5,6,0] 0 hK (by decide)
      · have hK := consK hK hw2
        exact win [2,8,1] 0 [9,3,4,5,6,0] 0 hK (by decide)
      · exact absurd (by decide) hN2
      · have hK := consK hK hw2
        exact win [2,10,6,12,1] 0 [9,3,4,5,11,0] 0 hK (by decide)
      · have hK := consK hK hw2
        exact win [2,11,0,7,8] 0 [9,3,4,5,6,12,1] 1 hK (by decide)
      · have hK := consK hK hw2
        exact win [2,12,1] 0 [9,3,4,5,6,0] 0 hK (by decide)
    · have hK := consK hK hw0
      obtain ⟨w2, hw2, hl2, hn2, hN2⟩ := ext hM 2 (by decide)
      interval_cases w2
      · have hK := consK hK hw2
        exact win [2,0,7,8] 0 [9,3,4,5,6,12,1] 1 hK (by decide)
      · have hK := consK hK hw2
        exact win [2,1] 0 [9,3,4,5,6,0,10] 3 hK (by decide)
      · exact absurd rfl hn2
      · exact absurd (by decide) hN2
      · have hK := consK hK hw2
        obtain ⟨w4, hw4, hl4, hn4, hN4⟩ := ext hM 4 (by decide)
        interval_cases w4
        · have hK := consK hK hw4
          exact win [2,4,0,7,8] 0 [9,3,5,6,12,1] 1 hK (by decide)
        · have hK := consK hK hw4
          exact win [2,3,5,6,0,10] 2 [9,4,1,7] 2 hK (by decide)
        · have hK := consK hK hw4
          exact win [2,4] 0 [9,3,5,6,0,1] 1 hK (by decide)
        · have hK := consK hK hw4
          obtain ⟨w9, hw9, hl9, hn9, hN9⟩ := ext hM 9 (by decide)
          interval_cases w9
          · have hK := consK hK hw9
            exact win [2,3,4] 1 [9,0,1,7] 2 hK (by decide)
          · have hK := consK hK hw9
            exact win [2,3,4,5,6,0,10] 3 [9,1,7] 1 hK (by decide)
          · have hK := consK hK hw9
            obtain ⟨w3, hw3, hl3, hn3, hN3⟩ := ext hM 3 (by decide)
            interval_cases w3
            · have hK := consK hK hw3
              obtain ⟨w11, hw11, hl11, hn11, hN11⟩ := ext hM 11 (by decide)
              interval_cases w11
              · exact absurd (by decide) hN11
              · have hK := consK hK hw11
                exact win [2,3,5,11,1] 0 [9,4,10,6,0] 2 hK (by decide)
              · have hK := consK hK hw11
                exact win [2,3,5,11] 0 [9,4,10,6,0,1,7] 5 hK (by decide)
              · have hK := consK hK hw11
                exact win [2,3,5,11] 1 [9,4,10,6,0,1,7] 5 hK (by decide)
              · have hK := consK hK hw11
                exact win [2,3,0,1] 0 [9,4,5,11] 1 hK (by decide)
              · have hK := consK hK hw11
                exact win [2,3,5,11] 2 [9,4,10,6,0,1,7] 5 hK (by decide)
              · exact absurd (by decide) hN11
              · have hK := consK hK hw11
                exact win [2,3,5,11,7,1] 0 [9,4,10,6,0] 2 hK (by decide)
              · have hK := consK hK hw11
                exact win [2,3,5,11,8,1] 0 [9,4,10,6,0] 2 hK (by decide)
              · have hK := consK hK hw11
                exact win [2,3,0,1] 0 [9,4,5,11] 0 hK (by decide)
              · have hK := consK hK hw11
                exact win [2,3,0,1] 0 [9,4,5,11,10] 2 hK (by decide)
              · exact absurd rfl hn11
              · have hK := consK hK hw11
                exact win [2,3,5,11,12,1] 0 [9,4,10,6,0] 2 hK (by decide)
            · have hK := consK hK hw3
              exact win [2,3,1] 0 [9,4,5,6,0,10] 2 hK (by decide)
            · have hK := consK hK hw3
              exact win [2,3] 0 [9,4,5,6,0,1,7] 5 hK (by decide)
            · exact absurd rfl hn3
            · exact absurd (by decide) hN3
            · exact absurd (by decide) hN3
            · have hK := consK hK hw3
              exact win [2,3,6,12,1] 0 [9,4,5,11,0,10] 2 hK (by decide)
            · have hK := consK hK hw3
              exact win [2,3,7,1] 0 [9,4,5,6,0,10] 2 hK (by decide)
            · have hK := consK hK hw3
              exact win [2,3,8,1] 0 [9,4,5,6,0,10] 2 hK (by decide)
            · have hK := consK hK hw3
              exact win [2,4,5,6,0,1] 0 [9,3] 0 hK (by decide)
            · have hK := consK hK hw3
              exact win [2,4,5,11,0,7,8] 0 [9,3,10,6,12,1] 1 hK (by decide)
            · have hK := consK hK hw3
              obtain ⟨w5, hw5, hl5, hn5, hN5⟩ := ext hM 5 (by decide)
              interval_cases w5
              · have hK := consK hK hw5
                exact win [2,3,11,6,12,1] 0 [9,4,5,0,10] 2 hK (by decide)
              · have hK := consK hK hw5
                exact win [2,3,5,1] 0 [9,4,10,6,0] 2 hK (by decide)
              · have hK := consK hK hw5
                exact win [2,3,5] 0 [9,4,10,6,0,1,7] 5 hK (by decide)
              · have hK := consK hK hw5
                exact win [2,3,5] 1 [9,4,10,6,0,1,7] 5 hK (by decide)
              · have hK := consK hK hw5
                exact win [2,3,11,0,1] 0 [9,4,5] 1 hK (by decide)
              · exact absurd rfl hn5
              · exact absurd (by decide) hN5
              · have hK := consK hK hw5
                exact win [2,3,5,7,1] 0 [9,4,10,6,0] 2 hK (by decide)
              · have hK := consK hK hw5
                exact win [2,3,5,8,1] 0 [9,4,10,6,0] 2 hK (by decide)
              · have hK := consK hK hw5
                exact win [2,3,11,0,1] 0 [9,4,5] 0 hK (by decide)
              · have hK := consK hK hw5
                exact win [2,3,11,0,1] 0 [9,4,5,10] 2 hK (by decide)
              · exact absurd (by decide) hN5
              · have hK := consK hK hw5
                exact win [2,3,5,12,1] 0 [9,4,10,6,0] 2 hK (by decide)
            · have hK := consK hK hw3
              exact win [2,3,12,1] 0 [9,4,5,6,0,10] 2 hK (by decide)
          · exact absurd (by decide) hN9
          · exact absurd (by decide) hN9
          · have hK := consK hK hw9
            exact win [2,3,4] 1 [9,5,6,0,1,7] 4 hK (by decide)
          · have hK := consK hK hw9
            exact win [2,3,4,5,11,0,10] 3 [9,6,12,1,7] 3 hK (by decide)
          · have hK := consK hK hw9
            exact win [2,3,4,5,6,0,10] 3 [9,7,1] 1 hK (by decide)
          · have hK := consK hK hw9
            exact win [2,3,4,5,6,0,10] 3 [9,8,1,7] 2 hK (by decide)
          · exact absurd rfl hn9
          · have hK := consK hK hw9
            exact win [2,3,4] 1 [9,10,5,6,0,1,7] 5 hK (by decide)
          · have hK := consK hK hw9
            exact win [2,3,4] 1 [9,11,0,1,7] 3 hK (by decide)
          · have hK := consK hK hw9
            exact win [2,3,4,5,6,0,10] 3 [9,12,1,7] 2 hK (by decide)
        · exact absurd rfl hn4
        · exact absurd (by decide) hN4
        · have hK := consK hK hw4
          exact win [2,3,5,11,0,10] 2 [9,4,6,12,1,7] 4 hK (by decide)
        · have hK := consK hK hw4
          exact win [2,3,5,6,0,10] 2 [9,4,7,1] 2 hK (by decide)
        · have hK := consK hK hw4
          exact win [2,3,5,6,0,10] 2 [9,4,8,1,7] 3 hK (by decide)
        · have hK := consK hK hw4
          exact win [2,3,5,6,0,1] 0 [9,4] 0 hK (by decide)
        · exact absurd (by decide) hN4
        · have hK := consK hK hw4
          exact win [2,4,11,0,7,8] 0 [9,3,5,6,12,1] 1 hK (by decide)
        · have hK := consK hK hw4
          exact win [2,3,5,6,0,10] 2 [9,4,12,1,7] 3 hK (by decide)
      · have hK := consK hK hw2
        exact win [2,5,11,0,7,8] 0 [9,3,4,10,6,12,1] 1 hK (by decide)
      · have hK := consK hK hw2
        exact win [2,6,12,1] 0 [9,3,4,5,11,0,10] 3 hK (by decide)
      · have hK := consK hK hw2
        exact win [2,7,1] 0 [9,3,4,5,6,0,10] 3 hK (by decide)
      · have hK := consK hK hw2
        exact win [2,8,1] 0 [9,3,4,5,6,0,10] 3 hK (by decide)
      · exact absurd (by decide) hN2
      · have hK := consK hK hw2
        obtain ⟨w11, hw11, hl11, hn11, hN11⟩ := ext hM 11 (by decide)
        interval_cases w11
        · exact absurd (by decide) hN11
        · have hK := consK hK hw11
          exact win [2,3,5,11,1] 0 [9,4,10,6,0] 2 hK (by decide)
        · have hK := consK hK hw11
          exact win [2,3,5,11] 0 [9,4,10,6,0,1,7] 5 hK (by decide)
        · have hK := consK hK hw11
          exact win [2,3,5,11] 1 [9,4,10,6,0,1,7] 5 hK (by decide)
        · have hK := consK hK hw11
          exact win [2,10,6,0,1] 0 [9,3,4,5,11] 2 hK (by decide)
        · have hK := consK hK hw11
          exact win [2,3,5,11] 2 [9,4,10,6,0,1,7] 5 hK (by decide)
        · exact absurd (by decide) hN11
        · have hK := consK hK hw11
          exact win [2,3,5,11,7,1] 0 [9,4,10,6,0] 2 hK (by decide)
        · have hK := consK hK hw11
          exact win [2,3,5,11,8,1] 0 [9,4,10,6,0] 2 hK (by decide)
        · have hK := consK hK hw11
          exact win [2,10,6,0,1] 0 [9,3,4,5,11] 0 hK (by decide)
        · have hK := consK hK hw11
          obtain ⟨w3, hw3, hl3, hn3, hN3⟩ := ext hM 3 (by decide)
          interval_cases w3
          · have hK := consK hK hw3
            exact win [2,3,0,1] 0 [9,4,5,11,10] 2 hK (by decide)
          · have hK := consK hK hw3
            exact win [2,3,1] 0 [9,4,5,6,0,10] 2 hK (by decide)
          · have hK := consK hK hw3
            exact win [2,3] 0 [9,4,5,6,0,1,7] 5 hK (by decide)
          · exact absurd rfl hn3
          · exact absurd (by decide) hN3
          · exact absurd (by decide) hN3
          · have hK := consK hK hw3
            exact win [2,3,6,0,1] 0 [9,4,5,11,10] 2 hK (by decide)
          · have hK := consK hK hw3
            exact win [2,3,7,1] 0 [9,4,5,6,0,10] 2 hK (by decide)
          · have hK := consK hK hw3
            exact win [2,3,8,1] 0 [9,4,5,6,0,10] 2 hK (by decide)
          · have hK := consK hK hw3
            exact win [2,10,5,6,0,1] 0 [9,3] 0 hK (by decide)
          · have hK := consK hK hw3
            obtain ⟨w4, hw4, hl4, hn4, hN4⟩ := ext hM 4 (by decide)
            interval_cases w4
            · have hK := consK hK hw4
              exact win [2,3,5,11,10] 2 [9,4,0,1,7] 3 hK (by decide)
            · have hK := consK hK hw4
              exact win [2,3,5,6,0,10] 2 [9,4,1,7] 2 hK (by decide)
            · have hK := consK hK hw4
              obtain ⟨w9, hw9, hl9, hn9, hN9⟩ := ext hM 9 (by decide)
              interval_cases w9
              · have hK := consK hK hw9
                exact win [2,3,4,5,11,10] 3 [9,0,1,7] 2 hK (by decide)
              · have hK := consK hK hw9
                exact win [2,3,4,5,6,0,10] 3 [9,1,7] 1 hK (by decide)
              · have hK := consK hK hw9
                obtain ⟨w5, hw5, hl5, hn5, hN5⟩ := ext hM 5 (by decide)
                interval_cases w5
                · have hK := consK hK hw5
                  obtain ⟨w12, hw12, hl12, hn12, hN12⟩ := ext hM 12 (by decide)
                  interval_cases w12
                  · exact absurd (by decide) hN12
                  · exact absurd (by decide) hN12
                  · have hK := consK hK hw12
                    exact win [2,3,10,6,12] 0 [9,4,5,11,0,1,7] 5 hK (by decide)
                  · have hK := consK hK hw12
                    exact win [2,3,10,6,12] 1 [9,4,5,11,0,1,7] 5 hK (by decide)
                  · have hK := consK hK hw12
                    exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 1 hK (by decide)
                  · have hK := consK hK hw12
                    obtain ⟨w10, hw10, hl10, hn10, hN10⟩ := ext hM 10 (by decide)
                    interval_cases w10
                    · have hK := consK hK hw10
                      exact win [2,3,5,6,12,1] 0 [9,4,10,0] 2 hK (by decide)
                    · have hK := consK hK hw10
                      exact win [2,3,5,6,12] 2 [9,4,10,1,7] 3 hK (by decide)
                    · have hK := consK hK hw10
                      exact win [2,3,10] 0 [9,4,5,6,0,1,7] 5 hK (by decide)
                    · have hK := consK hK hw10
                      exact win [2,3,10] 1 [9,4,5,6,0,1,7] 5 hK (by decide)
                    · have hK := consK hK hw10
                      exact win [2,3,5,6,0,1] 0 [9,4,10] 1 hK (by decide)
                    · exact absurd (by decide) hN10
                    · exact absurd (by decide) hN10
                    · have hK := consK hK hw10
                      exact win [2,3,5,6,12] 2 [9,4,10,7,1] 3 hK (by decide)
                    · have hK := consK hK hw10
                      exact win [2,3,5,6,12] 2 [9,4,10,8,1,7] 4 hK (by decide)
                    · have hK := consK hK hw10
                      exact win [2,3,5,6,0,1] 0 [9,4,10] 0 hK (by decide)
                    · exact absurd rfl hn10
                    · have hK := consK hK hw10
                      exact win [2,3,5,6,0,1] 0 [9,4,10,11] 2 hK (by decide)
                    · have hK := consK hK hw10
                      obtain ⟨w6, hw6, hl6, hn6, hN6⟩ := ext hM 6 (by decide)
                      interval_cases w6
                      · exact absurd (by decide) hN6
                      · have hK := consK hK hw6
                        exact win [2,3,5,6,1] 0 [9,4,10,12,0] 2 hK (by decide)
                      · have hK := consK hK hw6
                        exact win [2,3,5,6] 0 [9,4,10,12,0,1,7] 5 hK (by decide)
                      · have hK := consK hK hw6
                        exact win [2,3,5,6] 1 [9,4,10,12,0,1,7] 5 hK (by decide)
                      · have hK := consK hK hw6
                        exact win [2,3,5,11,0,1] 0 [9,4,10,6] 1 hK (by decide)
                      · have hK := consK hK hw6
                        exact win [2,3,5,6] 2 [9,4,10,12,0,1,7] 5 hK (by decide)
                      · exact absurd rfl hn6
                      · have hK := consK hK hw6
                        exact win [2,3,5,6,7,1] 0 [9,4,10,12,0] 2 hK (by decide)
                      · have hK := consK hK hw6
                        exact win [2,3,5,6,8,1] 0 [9,4,10,12,0] 2 hK (by decide)
                      · have hK := consK hK hw6
                        exact win [2,3,5,11,0,1] 0 [9,4,10,6] 0 hK (by decide)
                      · have hK := consK hK hw6
                        exact win [2,3,5,11,0,1] 0 [9,4,10,6] 2 hK (by decide)
                      · have hK := consK hK hw6
                        exact win [2,3,5,6,11] 3 [9,4,10,12,0,1,7] 5 hK (by decide)
                      · exact absurd (by decide) hN6
                  · have hK := consK hK hw12
                    exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 3 hK (by decide)
                  · have hK := consK hK hw12
                    exact win [2,10,6,12,7,8] 0 [9,3,4,5,11,0,1] 1 hK (by decide)
                  · have hK := consK hK hw12
                    exact win [2,3,10,6,12,8] 0 [9,4,5,11,0,1,7] 5 hK (by decide)
                  · have hK := consK hK hw12
                    exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 0 hK (by decide)
                  · have hK := consK hK hw12
                    exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 2 hK (by decide)
                  · have hK := consK hK hw12
                    exact win [2,3,5,0,1] 0 [9,4,10,6,12,11] 3 hK (by decide)
                  · exact absurd rfl hn12
                · have hK := consK hK hw5
                  exact win [2,3,5,1] 0 [9,4,10,6,0] 2 hK (by decide)
                · have hK := consK hK hw5
                  exact win [2,3,5] 0 [9,4,10,6,0,1,7] 5 hK (by decide)
                · have hK := consK hK hw5
                  exact win [2,3,5] 1 [9,4,10,6,0,1,7] 5 hK (by decide)
                · have hK := consK hK hw5
                  exact win [2,3,10,6,0,1] 0 [9,4,5] 1 hK (by decide)
                · exact absurd rfl hn5
                · exact absurd (by decide) hN5
                · have hK := consK hK hw5
                  exact win [2,3,5,7,1] 0 [9,4,10,6,0] 2 hK (by decide)
                · have hK := consK hK hw5
                  exact win [2,3,5,8,1] 0 [9,4,10,6,0] 2 hK (by decide)
                · have hK := consK hK hw5
                  exact win [2,3,10,6,0,1] 0 [9,4,5] 0 hK (by decide)
                · have hK := consK hK hw5
                  obtain ⟨w10, hw10, hl10, hn10, hN10⟩ := ext hM 10 (by decide)
                  interval_cases w10
                  · have hK := consK hK hw10
                    exact win [2,3,5,6,12,1] 0 [9,4,10,0] 2 hK (by decide)
                  · have hK := consK hK hw10
                    obtain ⟨w12, hw12, hl12, hn12, hN12⟩ := ext hM 12 (by decide)
                    interval_cases w12
                    · exact absurd (by decide) hN12
                    · exact absurd (by decide) hN12
                    · have hK := consK hK hw12
                      exact win [2,3,5,6,12] 0 [9,4,10,1,7] 3 hK (by decide)
                    · have hK := consK hK hw12
                      exact win [2,3,5,6,12] 1 [9,4,10,1,7] 3 hK (by decide)
                    · have hK := consK hK hw12
                      exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 1 hK (by decide)
                    · have hK := consK hK hw12
                      exact win [2,3,5,6,12] 2 [9,4,10,1,7] 3 hK (by decide)
                    · have hK := consK hK hw12
                      exact win [2,3,5,6,12] 3 [9,4,10,1,7] 3 hK (by decide)
                    · have hK := consK hK hw12
                      exact win [2,10,6,12,7,8] 0 [9,3,4,5,11,0,1] 1 hK (by decide)
                    · have hK := consK hK hw12
                      exact win [2,3,5,6,12,8] 0 [9,4,10,1,7] 3 hK (by decide)
                    · have hK := consK hK hw12
                      exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 0 hK (by decide)
                    · have hK := consK hK hw12
                      exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 2 hK (by decide)
                    · have hK := consK hK hw12
                      exact win [2,3,5,6,12,11] 3 [9,4,10,1,7] 3 hK (by decide)
                    · exact absurd rfl hn12
                  · have hK := consK hK hw10
                    exact win [2,3,10] 0 [9,4,5,6,0,1,7] 5 hK (by decide)
                  · have hK := consK hK hw10
                    exact win [2,3,10] 1 [9,4,5,6,0,1,7] 5 hK (by decide)
                  · have hK := consK hK hw10
                    exact win [2,3,5,6,0,1] 0 [9,4,10] 1 hK (by decide)
                  · exact absurd (by decide) hN10
                  · exact absurd (by decide) hN10
                  · have hK := consK hK hw10
                    exact win [2,10,7,8] 0 [9,3,4,5,6,0,1] 1 hK (by decide)
                  · have hK := consK hK hw10
                    exact win [2,3,10,8] 0 [9,4,5,6,0,1,7] 5 hK (by decide)
                  · have hK := consK hK hw10
                    exact win [2,3,5,6,0,1] 0 [9,4,10] 0 hK (by decide)
                  · exact absurd rfl hn10
                  · have hK := consK hK hw10
                    exact win [2,3,5,6,0,1] 0 [9,4,10,11] 2 hK (by decide)
                  · have hK := consK hK hw10
                    obtain ⟨w6, hw6, hl6, hn6, hN6⟩ := ext hM 6 (by decide)
                    interval_cases w6
                    · exact absurd (by decide) hN6
                    · have hK := consK hK hw6
                      exact win [2,3,5,6,1] 0 [9,4,10,12,0] 2 hK (by decide)
                    · have hK := consK hK hw6
                      exact win [2,3,5,6] 0 [9,4,10,12,0,1,7] 5 hK (by decide)
                    · have hK := consK hK hw6
                      exact win [2,3,5,6] 1 [9,4,10,12,0,1,7] 5 hK (by decide)
                    · have hK := consK hK hw6
                      exact win [2,3,5,11,0,1] 0 [9,4,10,6] 1 hK (by decide)
                    · have hK := consK hK hw6
                      exact win [2,3,5,6] 2 [9,4,10,12,0,1,7] 5 hK (by decide)
                    · exact absurd rfl hn6
                    · have hK := consK hK hw6
                      exact win [2,3,5,6,7,1] 0 [9,4,10,12,0] 2 hK (by decide)
                    · have hK := consK hK hw6
                      exact win [2,3,5,6,8,1] 0 [9,4,10,12,0] 2 hK (by decide)
                    · have hK := consK hK hw6
                      exact win [2,3,5,11,0,1] 0 [9,4,10,6] 0 hK (by decide)
                    · have hK := consK hK hw6
                      exact win [2,3,5,11,0,1] 0 [9,4,10,6] 2 hK (by decide)
                    · have hK := consK hK hw6
                      exact win [2,3,5,6,11] 3 [9,4,10,12,0,1,7] 5 hK (by decide)
                    · exact absurd (by decide) hN6
                · exact absurd (by decide) hN5
                · have hK := consK hK hw5
                  exact win [2,3,5,12,1] 0 [9,4,10,6,0] 2 hK (by decide)
              · exact absurd (by decide) hN9
              · exact absurd (by decide) hN9
              · have hK := consK hK hw9
                exact win [2,3,4] 0 [9,5,6,0,1,7] 4 hK (by decide)
              · have hK := consK hK hw9
                exact win [2,3,4,5,11,0,10] 3 [9,6,12,1,7] 3 hK (by decide)
              · have hK := consK hK hw9
                exact win [2,3,4,5,6,0,10] 3 [9,7,1] 1 hK (by decide)
              · have hK := consK hK hw9
                exact win [2,3,4,5,6,0,10] 3 [9,8,1,7] 2 hK (by decide)
              · exact absurd rfl hn9
              · have hK := consK hK hw9
                exact win [2,3,4] 0 [9,10,5,6,0,1,7] 5 hK (by decide)
              · have hK := consK hK hw9
                exact win [2,3,4] 0 [9,11,0,1,7] 3 hK (by decide)
              · have hK := consK hK hw9
                exact win [2,3,4,5,6,0,10] 3 [9,12,1,7] 2 hK (by decide)
            · have hK := consK hK hw4
              exact win [2,10,5,6,0,1] 0 [9,3,4] 1 hK (by decide)
            · exact absurd rfl hn4
            · exact absurd (by decide) hN4
            · have hK := consK hK hw4
              exact win [2,3,5,11,0,10] 2 [9,4,6,12,1,7] 4 hK (by decide)
            · have hK := consK hK hw4
              exact win [2,3,5,6,0,10] 2 [9,4,7,1] 2 hK (by decide)
            · have hK := consK hK hw4
              exact win [2,3,5,6,0,10] 2 [9,4,8,1,7] 3 hK (by decide)
            · have hK := consK hK hw4
              exact win [2,3,5,6,0,1] 0 [9,4] 0 hK (by decide)
            · exact absurd (by decide) hN4
            · have hK := consK hK hw4
              obtain ⟨w5, hw5, hl5, hn5, hN5⟩ := ext hM 5 (by decide)
              interval_cases w5
              · have hK := consK hK hw5
                exact win [2,3,5,0,10] 2 [9,4,11,6,12,1,7] 5 hK (by decide)
              · have hK := consK hK hw5
                exact win [2,3,5,1] 0 [9,4,10,6,0] 2 hK (by decide)
              · have hK := consK hK hw5
                exact win [2,3,5] 0 [9,4,10,6,0,1,7] 5 hK (by decide)
              · have hK := consK hK hw5
                exact win [2,3,5] 1 [9,4,10,6,0,1,7] 5 hK (by decide)
              · have hK := consK hK hw5
                exact win [2,3,10,6,0,1] 0 [9,4,5] 1 hK (by decide)
              · exact absurd rfl hn5
              · exact absurd (by decide) hN5
              · have hK := consK hK hw5
                exact win [2,3,5,7,1] 0 [9,4,10,6,0] 2 hK (by decide)
              · have hK := consK hK hw5
                exact win [2,3,5,8,1] 0 [9,4,10,6,0] 2 hK (by decide)
              · have hK := consK hK hw5
                exact win [2,3,10,6,0,1] 0 [9,4,5] 0 hK (by decide)
              · have hK := consK hK hw5
                exact win [2,3,5,10] 2 [9,4,11,0,1,7] 4 hK (by decide)
              · exact absurd (by decide) hN5
              · have hK := consK hK hw5
                exact win [2,3,5,12,1] 0 [9,4,10,6,0] 2 hK (by decide)
            · have hK := consK hK hw4
              exact win [2,3,5,6,0,10] 2 [9,4,12,1,7] 3 hK (by decide)
          · have hK := consK hK hw3
            obtain ⟨w5, hw5, hl5, hn5, hN5⟩ := ext hM 5 (by decide)
            interval_cases w5
            · have hK := consK hK hw5
              exact win [2,3,11,6,12,1] 0 [9,4,5,0,10] 2 hK (by decide)
            · have hK := consK hK hw5
              exact win [2,3,5,1] 0 [9,4,10,6,0] 2 hK (by decide)
            · have hK := consK hK hw5
              exact win [2,3,5] 0 [9,4,10,6,0,1,7] 5 hK (by decide)
            · have hK := consK hK hw5
              exact win [2,3,5] 1 [9,4,10,6,0,1,7] 5 hK (by decide)
            · have hK := consK hK hw5
              exact win [2,3,11,0,1] 0 [9,4,5] 1 hK (by decide)
            · exact absurd rfl hn5
            · exact absurd (by decide) hN5
            · have hK := consK hK hw5
              exact win [2,3,5,7,1] 0 [9,4,10,6,0] 2 hK (by decide)
            · have hK := consK hK hw5
              exact win [2,3,5,8,1] 0 [9,4,10,6,0] 2 hK (by decide)
            · have hK := consK hK hw5
              exact win [2,3,11,0,1] 0 [9,4,5] 0 hK (by decide)
            · have hK := consK hK hw5
              exact win [2,3,11,0,1] 0 [9,4,5,10] 2 hK (by decide)
            · exact absurd (by decide) hN5
            · have hK := consK hK hw5
              exact win [2,3,5,12,1] 0 [9,4,10,6,0] 2 hK (by decide)
          · have hK := consK hK hw3
            exact win [2,3,12,0,1] 0 [9,4,5,11,10] 2 hK (by decide)
        · exact absurd rfl hn11
        · have hK := consK hK hw11
          exact win [2,3,5,11,12,1] 0 [9,4,10,6,0] 2 hK (by decide)
      · have hK := consK hK hw2
        exact win [2,11,0,7,8] 0 [9,3,4,5,6,12,1] 1 hK (by decide)
      · have hK := consK hK hw2
        exact win [2,12,1] 0 [9,3,4,5,6,0,10] 3 hK (by decide)
    · have hK := consK hK hw0
      exact win [2,3,5,11,0] 3 [9,4,10,6,12,1,7] 5 hK (by decide)
    · have hK := consK hK hw0
      obtain ⟨w2, hw2, hl2, hn2, hN2⟩ := ext hM 2 (by decide)
      interval_cases w2
      · have hK := consK hK hw2
        exact win [2,0,7,8] 0 [9,3,4,5,6,12,1] 1 hK (by decide)
      · have hK := consK hK hw2
        exact win [2,1] 0 [9,3,4,5,6,0,12] 5 hK (by decide)
      · exact absurd rfl hn2
      · exact absurd (by decide) hN2
      · have hK := consK hK hw2
        obtain ⟨w3, hw3, hl3, hn3, hN3⟩ := ext hM 3 (by decide)
        interval_cases w3
        · have hK := consK hK hw3
          obtain ⟨w11, hw11, hl11, hn11, hN11⟩ := ext hM 11 (by decide)
          interval_cases w11
          · exact absurd (by decide) hN11
          · have hK := consK hK hw11
            exact win [2,3,5,11,1] 0 [9,4,10,6,0,12] 4 hK (by decide)
          · have hK := consK hK hw11
            exact win [2,3,5,11] 0 [9,4,10,6,0,1,7] 5 hK (by decide)
          · have hK := consK hK hw11
            exact win [2,3,5,11] 1 [9,4,10,6,0,1,7] 5 hK (by decide)
          · have hK := consK hK hw11
            exact win [2,3,0,1] 0 [9,4,5,11] 1 hK (by decide)
          · have hK := consK hK hw11
            exact win [2,3,5,11] 2 [9,4,10,6,0,1,7] 5 hK (by decide)
          · exact absurd (by decide) hN11
          · have hK := consK hK hw11
            exact win [2,3,5,11,7,1] 0 [9,4,10,6,0,12] 4 hK (by decide)
          · have hK := consK hK hw11
            exact win [2,3,5,11,8,1] 0 [9,4,10,6,0,12] 4 hK (by decide)
          · have hK := consK hK hw11
            exact win [2,3,0,1] 0 [9,4,5,11] 0 hK (by decide)
          · have hK := consK hK hw11
            exact win [2,3,0,1] 0 [9,4,5,11,10] 2 hK (by decide)
          · exact absurd rfl hn11
          · have hK := consK hK hw11
            exact win [2,4,10,6,0,7,8] 0 [9,3,5,11,12,1] 1 hK (by decide)
        · have hK := consK hK hw3
          exact win [2,3,1] 0 [9,4,5,6,0,12] 4 hK (by decide)
        · have hK := consK hK hw3
          exact win [2,3] 0 [9,4,5,6,0,1,7] 5 hK (by decide)
        · exact absurd rfl hn3
        · exact absurd (by decide) hN3
        · exact absurd (by decide) hN3
        · have hK := consK hK hw3
          exact win [2,4,5,11,0,7,8] 0 [9,3,6,12,1] 1 hK (by decide)
        · have hK := consK hK hw3
          exact win [2,3,7,1] 0 [9,4,5,6,0,12] 4 hK (by decide)
        · have hK := consK hK hw3
          exact win [2,3,8,1] 0 [9,4,5,6,0,12] 4 hK (by decide)
        · have hK := consK hK hw3
          exact win [2,4,5,6,0,1] 0 [9,3] 0 hK (by decide)
        · have hK := consK hK hw3
          exact win [2,4,5,11,0,7,8] 0 [9,3,10,6,12,1] 1 hK (by decide)
        · have hK := consK hK hw3
          obtain ⟨w5, hw5, hl5, hn5, hN5⟩ := ext hM 5 (by decide)
          interval_cases w5
          · have hK := consK hK hw5
            exact win [2,4,5,0,7,8] 0 [9,3,11,6,12,1] 1 hK (by decide)
          · have hK := consK hK hw5
            exact win [2,3,5,1] 0 [9,4,10,6,0,12] 4 hK (by decide)
          · have hK := consK hK hw5
            exact win [2,3,5] 0 [9,4,10,6,0,1,7] 5 hK (by decide)
          · have hK := consK hK hw5
            exact win [2,3,5] 1 [9,4,10,6,0,1,7] 5 hK (by decide)
          · have hK := consK hK hw5
            exact win [2,3,11,0,1] 0 [9,4,5] 1 hK (by decide)
          · exact absurd rfl hn5
          · exact absurd (by decide) hN5
          · have hK := consK hK hw5
            exact win [2,3,5,7,1] 0 [9,4,10,6,0,12] 4 hK (by decide)
          · have hK := consK hK hw5
            exact win [2,3,5,8,1] 0 [9,4,10,6,0,12] 4 hK (by decide)
          · have hK := consK hK hw5
            exact win [2,3,11,0,1] 0 [9,4,5] 0 hK (by decide)
          · have hK := consK hK hw5
            exact win [2,3,11,0,1] 0 [9,4,5,10] 2 hK (by decide)
          · exact absurd (by decide) hN5
          · have hK := consK hK hw5
            exact win [2,4,10,6,0,7,8] 0 [9,3,5,12,1] 1 hK (by decide)
        · have hK := consK hK hw3
          exact win [2,4,5,6,0,7,8] 0 [9,3,12,1] 1 hK (by decide)
      · have hK := consK hK hw2
        exact win [2,5,11,0,7,8] 0 [9,3,4,10,6,12,1] 1 hK (by decide)
      · have hK := consK hK hw2
        obtain ⟨w11, hw11, hl11, hn11, hN11⟩ := ext hM 11 (by decide)
        interval_cases w11
        · exact absurd (by decide) hN11
        · have hK := consK hK hw11
          exact win [2,3,5,11,1] 0 [9,4,10,6,0,12] 4 hK (by decide)
        · have hK := consK hK hw11
          exact win [2,3,5,11] 0 [9,4,10,6,0,1,7] 5 hK (by decide)
        · have hK := consK hK hw11
          exact win [2,3,5,11] 1 [9,4,10,6,0,1,7] 5 hK (by decide)
        · have hK := consK hK hw11
          exact win [2,6,0,1] 0 [9,3,4,5,11] 2 hK (by decide)
        · have hK := consK hK hw11
          exact win [2,3,5,11] 2 [9,4,10,6,0,1,7] 5 hK (by decide)
        · exact absurd (by decide) hN11
        · have hK := consK hK hw11
          exact win [2,3,5,11,7,1] 0 [9,4,10,6,0,12] 4 hK (by decide)
        · have hK := consK hK hw11
          exact win [2,3,5,11,8,1] 0 [9,4,10,6,0,12] 4 hK (by decide)
        · have hK := consK hK hw11
          exact win [2,6,0,1] 0 [9,3,4,5,11] 0 hK (by decide)
        · have hK := consK hK hw11
          exact win [2,6,0,1] 0 [9,3,4,5,11,10] 3 hK (by decide)
        · exact absurd rfl hn11
        · have hK := consK hK hw11
          exact win [2,6,0,7,8] 0 [9,3,4,5,11,12,1] 1 hK (by decide)
      · have hK := consK hK hw2
        exact win [2,7,1] 0 [9,3,4,5,6,0,12] 5 hK (by decide)
      · have hK := consK hK hw2
        exact win [2,8,1] 0 [9,3,4,5,6,0,12] 5 hK (by decide)
      · exact absurd (by decide) hN2
      · have hK := consK hK hw2
        obtain ⟨w11, hw11, hl11, hn11, hN11⟩ := ext hM 11 (by decide)
        interval_cases w11
        · exact absurd (by decide) hN11
        · have hK := consK hK hw11
          exact win [2,3,5,11,1] 0 [9,4,10,6,0,12] 4 hK (by decide)
        · have hK := consK hK hw11
          exact win [2,3,5,11] 0 [9,4,10,6,0,1,7] 5 hK (by decide)
        · have hK := consK hK hw11
          exact win [2,3,5,11] 1 [9,4,10,6,0,1,7] 5 hK (by decide)
        · have hK := consK hK hw11
          exact win [2,10,6,0,1] 0 [9,3,4,5,11] 2 hK (by decide)
        · have hK := consK hK hw11
          exact win [2,3,5,11] 2 [9,4,10,6,0,1,7] 5 hK (by decide)
        · exact absurd (by decide) hN11
        · have hK := consK hK hw11
          exact win [2,3,5,11,7,1] 0 [9,4,10,6,0,12] 4 hK (by decide)
        · have hK := consK hK hw11
          exact win [2,3,5,11,8,1] 0 [9,4,10,6,0,12] 4 hK (by decide)
        · have hK := consK hK hw11
          exact win [2,10,6,0,1] 0 [9,3,4,5,11] 0 hK (by decide)
        · have hK := consK hK hw11
          obtain ⟨w3, hw3, hl3, hn3, hN3⟩ := ext hM 3 (by decide)
          interval_cases w3
          · have hK := consK hK hw3
            exact win [2,3,0,1] 0 [9,4,5,11,10] 2 hK (by decide)
          · have hK := consK hK hw3
            exact win [2,3,1] 0 [9,4,5,6,0,12] 4 hK (by decide)
          · have hK := consK hK hw3
            exact win [2,3] 0 [9,4,5,6,0,1,7] 5 hK (by decide)
          · exact absurd rfl hn3
          · exact absurd (by decide) hN3
          · exact absurd (by decide) hN3
          · have hK := consK hK hw3
            exact win [2,3,6,0,1] 0 [9,4,5,11,10] 2 hK (by decide)
          · have hK := consK hK hw3
            exact win [2,3,7,1] 0 [9,4,5,6,0,12] 4 hK (by decide)
          · have hK := consK hK hw3
            exact win [2,3,8,1] 0 [9,4,5,6,0,12] 4 hK (by decide)
          · have hK := consK hK hw3
            exact win [2,10,5,6,0,1] 0 [9,3] 0 hK (by decide)
          · have hK := consK hK hw3
            obtain ⟨w10, hw10, hl10, hn10, hN10⟩ := ext hM 10 (by decide)
            interval_cases w10
            · have hK := consK hK hw10
              exact win [2,10,0,7,8] 0 [9,3,4,5,6,12,1] 1 hK (by decide)
            · have hK := consK hK hw10
              exact win [2,3,5,6,0,12] 4 [9,4,10,1,7] 3 hK (by decide)
            · have hK := consK hK hw10
              exact win [2,3,10] 0 [9,4,5,6,0,1,7] 5 hK (by decide)
            · have hK := consK hK hw10
              exact win [2,3,10] 1 [9,4,5,6,0,1,7] 5 hK (by decide)
            · have hK := consK hK hw10
              exact win [2,3,5,6,0,1] 0 [9,4,10] 1 hK (by decide)
            · exact absurd (by decide) hN10
            · exact absurd (by decide) hN10
            · have hK := consK hK hw10
              exact win [2,3,5,6,0,12] 4 [9,4,10,7,1] 3 hK (by decide)
            · have hK := consK hK hw10
              exact win [2,3,5,6,0,12] 4 [9,4,10,8,1,7] 4 hK (by decide)
            · have hK := consK hK hw10
              exact win [2,3,5,6,0,1] 0 [9,4,10] 0 hK (by decide)
            · exact absurd rfl hn10
            · have hK := consK hK hw10
              exact win [2,3,5,6,0,1] 0 [9,4,10,11] 2 hK (by decide)
            · have hK := consK hK hw10
              obtain ⟨w6, hw6, hl6, hn6, hN6⟩ := ext hM 6 (by decide)
              interval_cases w6
              · exact absurd (by decide) hN6
              · have hK := consK hK hw6
                exact win [2,3,5,6,1] 0 [9,4,10,12,0] 3 hK (by decide)
              · have hK := consK hK hw6
                exact win [2,3,5,6] 0 [9,4,10,12,0,1,7] 5 hK (by decide)
              · have hK := consK hK hw6
                exact win [2,3,5,6] 1 [9,4,10,12,0,1,7] 5 hK (by decide)
              · have hK := consK hK hw6
                exact win [2,3,5,11,0,1] 0 [9,4,10,6] 1 hK (by decide)
              · have hK := consK hK hw6
                exact win [2,3,5,6] 2 [9,4,10,12,0,1,7] 5 hK (by decide)
              · exact absurd rfl hn6
              · have hK := consK hK hw6
                exact win [2,3,5,6,7,1] 0 [9,4,10,12,0] 3 hK (by decide)
              · have hK := consK hK hw6
                exact win [2,3,5,6,8,1] 0 [9,4,10,12,0] 3 hK (by decide)
              · have hK := consK hK hw6
                exact win [2,3,5,11,0,1] 0 [9,4,10,6] 0 hK (by decide)
              · have hK := consK hK hw6
                exact win [2,3,5,11,0,1] 0 [9,4,10,6] 2 hK (by decide)
              · have hK := consK hK hw6
                exact win [2,3,5,6,11] 3 [9,4,10,12,0,1,7] 5 hK (by decide)
              · exact absurd (by decide) hN6
          · have hK := consK hK hw3
            obtain ⟨w5, hw5, hl5, hn5, hN5⟩ := ext hM 5 (by decide)
            interval_cases w5
            · have hK := consK hK hw5
              exact win [2,10,5,0,7,8] 0 [9,3,11,6,12,1] 1 hK (by decide)
            · have hK := consK hK hw5
              exact win [2,3,5,1] 0 [9,4,10,6,0,12] 4 hK (by decide)
            · have hK := consK hK hw5
              exact win [2,3,5] 0 [9,4,10,6,0,1,7] 5 hK (by decide)
            · have hK := consK hK hw5
              exact win [2,3,5] 1 [9,4,10,6,0,1,7] 5 hK (by decide)
            · have hK := consK hK hw5
              exact win [2,3,11,0,1] 0 [9,4,5] 1 hK (by decide)
            · exact absurd rfl hn5
            · exact absurd (by decide) hN5
            · have hK := consK hK hw5
              exact win [2,3,5,7,1] 0 [9,4,10,6,0,12] 4 hK (by decide)
            · have hK := consK hK hw5
              exact win [2,3,5,8,1] 0 [9,4,10,6,0,12] 4 hK (by decide)
            · have hK := consK hK hw5
              exact win [2,3,11,0,1] 0 [9,4,5] 0 hK (by decide)
            · have hK := consK hK hw5
              exact win [2,3,11,0,1] 0 [9,4,5,10] 2 hK (by decide)
            · exact absurd (by decide) hN5
            · have hK := consK hK hw5
              exact win [2,10,6,0,7,8] 0 [9,3,4,5,12,1] 1 hK (by decide)
          · have hK := consK hK hw3
            exact win [2,3,12,0,1] 0 [9,4,5,11,10] 2 hK (by decide)
        · exact absurd rfl hn11
        · have hK := consK hK hw11
          exact win [2,10,6,0,7,8] 0 [9,3,4,5,11,12,1] 1 hK (by decide)
      · have hK := consK hK hw2
        exact win [2,11,0,7,8] 0 [9,3,4,5,6,12,1] 1 hK (by decide)
      · have hK := consK hK hw2
        obtain ⟨w6, hw6, hl6, hn6, hN6⟩ := ext hM 6 (by decide)
        interval_cases w6
        · exact absurd (by decide) hN6
        · have hK := consK hK hw6
          exact win [2,3,5,11,0,12] 4 [9,4,10,6,1,7] 4 hK (by decide)
        · have hK := consK hK hw6
          obtain ⟨w8, hw8, hl8, hn8, hN8⟩ := ext hM 8 (by decide)
          interval_cases w8
          · have hK := consK hK hw8
            exact win [2,12,1] 0 [9,3,4,5,6,0,7,8] 5 hK (by decide)
          · exact absurd (by decide) hN8
          · exact absurd (by decide) hN8
          · have hK := consK hK hw8
            exact win [2,12,1] 0 [9,3,4,5,6,0,7,8] 1 hK (by decide)
          · have hK := consK hK hw8
            exact win [2,12,1] 0 [9,3,4,5,6,0,7,8] 2 hK (by decide)
          · have hK := consK hK hw8
            exact win [2,12,1] 0 [9,3,4,5,6,0,7,8] 3 hK (by decide)
          · have hK := consK hK hw8
            exact win [2,12,1] 0 [9,3,4,5,6,0,7,8] 4 hK (by decide)
          · have hK := consK hK hw8
            exact win [2,12,1] 0 [9,3,4,5,6,0,7,8] 6 hK (by decide)
          · exact absurd rfl hn8
          · have hK := consK hK hw8
            exact win [2,12,1] 0 [9,3,4,5,6,0,7,8] 0 hK (by decide)
          · have hK := consK hK hw8
            exact win [2,12,1] 0 [9,3,4,5,6,0,7,8,10] 3 hK (by decide)
          · have hK := consK hK hw8
            exact win [2,12,1] 0 [9,3,4,5,6,0,7,8,11] 5 hK (by decide)
          · have hK := consK hK hw8
            obtain ⟨w10, hw10, hl10, hn10, hN10⟩ := ext hM 10 (by decide)
            interval_cases w10
            · have hK := consK hK hw10
              exact win [2,3,5,6] 0 [9,4,10,0,1,7] 4 hK (by decide)
            · have hK := consK hK hw10
              exact win [2,3,5,6,0,12] 4 [9,4,10,1,7] 3 hK (by decide)
            · have hK := consK hK hw10
              obtain ⟨w11, hw11, hl11, hn11, hN11⟩ := ext hM 11 (by decide)
              interval_cases w11
              · exact absurd (by decide) hN11
              · have hK := consK hK hw11
                exact win [2,3,5,11,1] 0 [9,4,10,6,0,7,8,12] 4 hK (by decide)
              · have hK := consK hK hw11
                exact win [2,3,5,11] 0 [9,4,10,6,0,1,7] 5 hK (by decide)
              · have hK := consK hK hw11
                exact win [2,3,5,11] 1 [9,4,10,6,0,1,7] 5 hK (by decide)
              · have hK := consK hK hw11
                exact win [2,12,0,1] 0 [9,3,4,5,11] 2 hK (by decide)
              · have hK := consK hK hw11
                exact win [2,3,5,11] 2 [9,4,10,6,0,1,7] 5 hK (by decide)
              · exact absurd (by decide) hN11
              · have hK := consK hK hw11
                exact win [2,3,5,11,7,1] 0 [9,4,10,6,0,12] 4 hK (by decide)
              · have hK := consK hK hw11
                exact win [2,3,5,11,8,1] 0 [9,4,10,6,0,12] 4 hK (by decide)
              · have hK := consK hK hw11
                exact win [2,12,0,1] 0 [9,3,4,5,11] 0 hK (by decide)
              · have hK := consK hK hw11
                exact win [2,12,0,1] 0 [9,3,4,5,11,10] 3 hK (by decide)
              · exact absurd rfl hn11
              · have hK := consK hK hw11
                obtain ⟨w12, hw12, hl12, hn12, hN12⟩ := ext hM 12 (by decide)
                interval_cases w12
                · exact absurd (by decide) hN12
                · exact absurd (by decide) hN12
                · have hK := consK hK hw12
                  exact win [2,3,5,11,12] 0 [9,4,10,6,0,1,7] 5 hK (by decide)
                · have hK := consK hK hw12
                  exact win [2,3,5,11,12] 1 [9,4,10,6,0,1,7] 5 hK (by decide)
                · have hK := consK hK hw12
                  exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 1 hK (by decide)
                · have hK := consK hK hw12
                  exact win [2,3,5,11,12] 2 [9,4,10,6,0,1,7] 5 hK (by decide)
                · have hK := consK hK hw12
                  exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 3 hK (by decide)
                · have hK := consK hK hw12
                  exact win [2,3,5,11,0,1] 0 [9,4,10,6,12,7,8] 4 hK (by decide)
                · have hK := consK hK hw12
                  exact win [2,3,5,11,0,1] 0 [9,4,10,6,12,8] 4 hK (by decide)
                · have hK := consK hK hw12
                  exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 0 hK (by decide)
                · have hK := consK hK hw12
                  exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 2 hK (by decide)
                · have hK := consK hK hw12
                  exact win [2,3,5,11,12] 3 [9,4,10,6,0,1,7] 5 hK (by decide)
                · exact absurd rfl hn12
            · have hK := consK hK hw10
              exact win [2,12,0,1] 0 [9,3,4,10] 1 hK (by decide)
            · have hK := consK hK hw10
              exact win [2,3,5,6,0,1] 0 [9,4,10] 1 hK (by decide)
            · exact absurd (by decide) hN10
            · exact absurd (by decide) hN10
            · have hK := consK hK hw10
              exact win [2,3,5,6,0,12] 4 [9,4,10,7,1] 3 hK (by decide)
            · have hK := consK hK hw10
              exact win [2,3,5,6,0,12] 4 [9,4,10,8,1,7] 4 hK (by decide)
            · have hK := consK hK hw10
              exact win [2,3,5,6,0,1] 0 [9,4,10] 0 hK (by decide)
            · exact absurd rfl hn10
            · have hK := consK hK hw10
              exact win [2,3,5,6] 0 [9,4,10,11,0,1,7] 5 hK (by decide)
            · have hK := consK hK hw10
              exact win [2,3,5,6] 0 [9,4,10,12,0,1,7] 5 hK (by decide)
        · have hK := consK hK hw6
          exact win [2,12,0,1] 0 [9,3,4,5,6] 1 hK (by decide)
        · have hK := consK hK hw6
          exact win [2,3,5,11,0,1] 0 [9,4,10,6] 1 hK (by decide)
        · have hK := consK hK hw6
          exact win [2,12,0,1] 0 [9,3,4,5,6] 3 hK (by decide)
        · exact absurd rfl hn6
        · have hK := consK hK hw6
          exact win [2,3,5,11,0,12] 4 [9,4,10,6,7,1] 4 hK (by decide)
        · have hK := consK hK hw6
          exact win [2,3,5,11,0,12] 4 [9,4,10,6,8,1,7] 5 hK (by decide)
        · have hK := consK hK hw6
          exact win [2,3,5,11,0,1] 0 [9,4,10,6] 0 hK (by decide)
        · have hK := consK hK hw6
          exact win [2,3,5,11,0,1] 0 [9,4,10,6] 2 hK (by decide)
        · have hK := consK hK hw6
          exact win [2,12,0,1] 0 [9,3,4,5,6,11] 4 hK (by decide)
        · exact absurd (by decide) hN6
  · have hK := consK hK hw1
    obtain ⟨w2, hw2, hl2, hn2, hN2⟩ := ext hM 2 (by decide)
    interval_cases w2
    · have hK := consK hK hw2
      exact win [2,0,7,8] 0 [9,3,4,5,6,12,1] 1 hK (by decide)
    · have hK := consK hK hw2
      obtain ⟨w7, hw7, hl7, hn7, hN7⟩ := ext hM 7 (by decide)
      interval_cases w7
      · have hK := consK hK hw7
        exact win [2,3,5,11,0,7] 4 [9,4,10,6,12,1,8] 5 hK (by decide)
      · exact absurd (by decide) hN7
      · have hK := consK hK hw7
        exact win [2,3,5,11,0,7] 0 [9,4,10,6,12,1,8] 5 hK (by decide)
      · have hK := consK hK hw7
        exact win [2,3,5,11,0,7] 1 [9,4,10,6,12,1,8] 5 hK (by decide)
      · have hK := consK hK hw7
        exact win [2,1] 0 [9,3,4,5,6,0,7] 2 hK (by decide)
      · have hK := consK hK hw7
        exact win [2,3,5,11,0,7] 2 [9,4,10,6,12,1,8] 5 hK (by decide)
      · have hK := consK hK hw7
        exact win [2,1] 0 [9,3,4,5,6,0,7] 4 hK (by decide)
      · exact absurd rfl hn7
      · exact absurd (by decide) hN7
      · have hK := consK hK hw7
        exact win [2,1] 0 [9,3,4,5,6,0,7] 0 hK (by decide)
      · have hK := consK hK hw7
        exact win [2,1] 0 [9,3,4,5,6,0,7,10] 3 hK (by decide)
      · have hK := consK hK hw7
        exact win [2,3,5,11,0,7] 3 [9,4,10,6,12,1,8] 5 hK (by decide)
      · have hK := consK hK hw7
        exact win [2,1] 0 [9,3,4,5,6,0,7,12] 5 hK (by decide)
    · exact absurd rfl hn2
    · exact absurd (by decide) hN2
    · have hK := consK hK hw2
      obtain ⟨w10, hw10, hl10, hn10, hN10⟩ := ext hM 10 (by decide)
      interval_cases w10
      · have hK := consK hK hw10
        exact win [2,4,10,0,7,8] 0 [9,3,5,6,12,1] 1 hK (by decide)
      · have hK := consK hK hw10
        obtain ⟨w12, hw12, hl12, hn12, hN12⟩ := ext hM 12 (by decide)
        interval_cases w12
        · exact absurd (by decide) hN12
        · exact absurd (by decide) hN12
        · have hK := consK hK hw12
          exact win [2,3,5,6,12] 0 [9,4,10,1,8] 3 hK (by decide)
        · have hK := consK hK hw12
          exact win [2,3,5,6,12] 1 [9,4,10,1,8] 3 hK (by decide)
        · have hK := consK hK hw12
          exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 1 hK (by decide)
        · have hK := consK hK hw12
          exact win [2,3,5,6,12] 2 [9,4,10,1,8] 3 hK (by decide)
        · have hK := consK hK hw12
          exact win [2,3,5,6,12] 3 [9,4,10,1,8] 3 hK (by decide)
        · have hK := consK hK hw12
          exact win [2,4,10,6,12,7,8] 0 [9,3,5,11,0,1] 1 hK (by decide)
        · have hK := consK hK hw12
          exact win [2,4,10,6,12,8] 0 [9,3,5,11,0,1] 1 hK (by decide)
        · have hK := consK hK hw12
          exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 0 hK (by decide)
        · have hK := consK hK hw12
          exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 2 hK (by decide)
        · have hK := consK hK hw12
          exact win [2,3,5,6,12,11] 3 [9,4,10,1,8] 3 hK (by decide)
        · exact absurd rfl hn12
      · have hK := consK hK hw10
        exact win [2,4,10] 0 [9,3,5,6,0,1] 1 hK (by decide)
      · have hK := consK hK hw10
        obtain ⟨w9, hw9, hl9, hn9, hN9⟩ := ext hM 9 (by decide)
        interval_cases w9
        · have hK := consK hK hw9
          exact win [2,3,4,10] 1 [9,0,1,8] 2 hK (by decide)
        · have hK := consK hK hw9
          exact win [2,3,4,10] 1 [9,1,8] 1 hK (by decide)
        · have hK := consK hK hw9
          obtain ⟨w12, hw12, hl12, hn12, hN12⟩ := ext hM 12 (by decide)
          interval_cases w12
          · exact absurd (by decide) hN12
          · exact absurd (by decide) hN12
          · have hK := consK hK hw12
            exact win [2,4,10,6,12] 0 [9,3,5,11,0,1] 1 hK (by decide)
          · have hK := consK hK hw12
            obtain ⟨w4, hw4, hl4, hn4, hN4⟩ := ext hM 4 (by decide)
            interval_cases w4
            · have hK := consK hK hw4
              exact win [2,3,5,6,12] 1 [9,4,0,1,8] 3 hK (by decide)
            · have hK := consK hK hw4
              exact win [2,3,5,6,12] 1 [9,4,1,8] 2 hK (by decide)
            · have hK := consK hK hw4
              exact win [2,4] 0 [9,3,5,6,0,1] 1 hK (by decide)
            · have hK := consK hK hw4
              obtain ⟨w3, hw3, hl3, hn3, hN3⟩ := ext hM 3 (by decide)
              interval_cases w3
              · have hK := consK hK hw3
                obtain ⟨w11, hw11, hl11, hn11, hN11⟩ := ext hM 11 (by decide)
                interval_cases w11
                · exact absurd (by decide) hN11
                · have hK := consK hK hw11
                  exact win [2,4,10,6,0,7,8] 0 [9,3,5,11,1] 1 hK (by decide)
                · have hK := consK hK hw11
                  exact win [2,3,5,11] 0 [9,4,10,6,0,1,8] 5 hK (by decide)
                · have hK := consK hK hw11
                  exact win [2,3,5,11] 1 [9,4,10,6,0,1,8] 5 hK (by decide)
                · have hK := consK hK hw11
                  exact win [2,3,0,1] 0 [9,4,5,11] 1 hK (by decide)
                · have hK := consK hK hw11
                  exact win [2,3,5,11] 2 [9,4,10,6,0,1,8] 5 hK (by decide)
                · exact absurd (by decide) hN11
                · have hK := consK hK hw11
                  exact win [2,4,5,11,7,8] 0 [9,3,0,1] 1 hK (by decide)
                · have hK := consK hK hw11
                  exact win [2,4,5,11,8] 0 [9,3,0,1] 1 hK (by decide)
                · have hK := consK hK hw11
                  exact win [2,3,0,1] 0 [9,4,5,11] 0 hK (by decide)
                · have hK := consK hK hw11
                  exact win [2,3,0,1] 0 [9,4,5,11,10] 2 hK (by decide)
                · exact absurd rfl hn11
                · have hK := consK hK hw11
                  exact win [2,3,5,11,12] 1 [9,4,10,6,0,1,8] 5 hK (by decide)
              · have hK := consK hK hw3
                exact win [2,4,5,6,0,7,8] 0 [9,3,1] 1 hK (by decide)
              · have hK := consK hK hw3
                exact win [2,3] 0 [9,4,5,6,0,1,8] 5 hK (by decide)
              · exact absurd rfl hn3
              · exact absurd (by decide) hN3
              · exact absurd (by decide) hN3
              · have hK := consK hK hw3
                exact win [2,3,6,12] 1 [9,4,5,11,0,1,8] 5 hK (by decide)
              · have hK := consK hK hw3
                obtain ⟨w0, hw0, hl0, hn0, hN0⟩ := ext hM 0 (by decide)
                interval_cases w0
                · exact absurd rfl hn0
                · exact absurd (by decide) hN0
                · have hK := consK hK hw0
                  exact win [2,3,5,11,0] 0 [9,4,10,6,12,1,8] 5 hK (by decide)
                · have hK := consK hK hw0
                  exact win [2,3,5,11,0] 1 [9,4,10,6,12,1,8] 5 hK (by decide)
                · have hK := consK hK hw0
                  exact win [2,3,7,1] 0 [9,4,5,6,0] 1 hK (by decide)
                · have hK := consK hK hw0
                  exact win [2,3,5,11,0] 2 [9,4,10,6,12,1,8] 5 hK (by decide)
                · have hK := consK hK hw0
                  exact win [2,3,7,1] 0 [9,4,5,6,0] 3 hK (by decide)
                · exact absurd (by decide) hN0
                · have hK := consK hK hw0
                  exact win [2,4,5,6,0,8] 0 [9,3,7,1] 1 hK (by decide)
                · have hK := consK hK hw0
                  exact win [2,3,7,1] 0 [9,4,5,6,0] 0 hK (by decide)
                · have hK := consK hK hw0
                  exact win [2,3,7,1] 0 [9,4,5,6,0,10] 2 hK (by decide)
                · have hK := consK hK hw0
                  exact win [2,3,5,11,0] 3 [9,4,10,6,12,1,8] 5 hK (by decide)
                · have hK := consK hK hw0
                  exact win [2,3,7,1] 0 [9,4,5,6,0,12] 4 hK (by decide)
              · have hK := consK hK hw3
                obtain ⟨w7, hw7, hl7, hn7, hN7⟩ := ext hM 7 (by decide)
                interval_cases w7
                · have hK := consK hK hw7
                  exact win [2,3,5,11,0,7] 4 [9,4,10,6,12,1,8] 5 hK (by decide)
                · exact absurd (by decide) hN7
                · have hK := consK hK hw7
                  exact win [2,3,5,11,0,7] 0 [9,4,10,6,12,1,8] 5 hK (by decide)
                · have hK := consK hK hw7
                  exact win [2,3,5,11,0,7] 1 [9,4,10,6,12,1,8] 5 hK (by decide)
                · have hK := consK hK hw7
                  exact win [2,3,8,1] 0 [9,4,5,6,0,7] 1 hK (by decide)
                · have hK := consK hK hw7
                  exact win [2,3,5,11,0,7] 2 [9,4,10,6,12,1,8] 5 hK (by decide)
                · have hK := consK hK hw7
                  exact win [2,3,8,1] 0 [9,4,5,6,0,7] 3 hK (by decide)
                · exact absurd rfl hn7
                · exact absurd (by decide) hN7
                · have hK := consK hK hw7
                  exact win [2,3,8,1] 0 [9,4,5,6,0,7] 0 hK (by decide)
                · have hK := consK hK hw7
                  exact win [2,3,8,1] 0 [9,4,5,6,0,7,10] 2 hK (by decide)
                · have hK := consK hK hw7
                  exact win [2,3,5,11,0,7] 3 [9,4,10,6,12,1,8] 5 hK (by decide)
                · have hK := consK hK hw7
                  exact win [2,3,8,1] 0 [9,4,5,6,0,7,12] 4 hK (by decide)
              · have hK := consK hK hw3
                exact win [2,4,5,6,0,1] 0 [9,3] 0 hK (by decide)
              · have hK := consK hK hw3
                exact win [2,3,10,6,12] 1 [9,4,5,11,0,1,8] 5 hK (by decide)
              · have hK := consK hK hw3
                obtain ⟨w5, hw5, hl5, hn5, hN5⟩ := ext hM 5 (by decide)
                interval_cases w5
                · have hK := consK hK hw5
                  exact win [2,3,11,6,12] 1 [9,4,5,0,1,8] 4 hK (by decide)
                · have hK := consK hK hw5
                  exact win [2,3,11,6,12] 1 [9,4,5,1,8] 3 hK (by decide)
                · have hK := consK hK hw5
                  exact win [2,3,5] 0 [9,4,10,6,0,1,8] 5 hK (by decide)
                · have hK := consK hK hw5
                  exact win [2,3,5] 1 [9,4,10,6,0,1,8] 5 hK (by decide)
                · have hK := consK hK hw5
                  exact win [2,3,11,0,1] 0 [9,4,5] 1 hK (by decide)
                · exact absurd rfl hn5
                · exact absurd (by decide) hN5
                · have hK := consK hK hw5
                  exact win [2,3,11,6,12] 1 [9,4,5,7,1,8] 4 hK (by decide)
                · have hK := consK hK hw5
                  exact win [2,3,11,6,12] 1 [9,4,5,8,1] 3 hK (by decide)
                · have hK := consK hK hw5
                  exact win [2,3,11,0,1] 0 [9,4,5] 0 hK (by decide)
                · have hK := consK hK hw5
                  exact win [2,3,11,0,1] 0 [9,4,5,10] 2 hK (by decide)
                · exact absurd (by decide) hN5
                · have hK := consK hK hw5
                  exact win [2,3,5,12] 1 [9,4,10,6,0,1,8] 5 hK (by decide)
              · have hK := consK hK hw3
                exact win [2,3,12] 1 [9,4,5,6,0,1,8] 5 hK (by decide)
            · exact absurd rfl hn4
            · exact absurd (by decide) hN4
            · have hK := consK hK hw4
              obtain ⟨w7, hw7, hl7, hn7, hN7⟩ := ext hM 7 (by decide)
              interval_cases w7
              · have hK := consK hK hw7
                exact win [2,3,5,11,0,7] 4 [9,4,10,6,12,1,8] 5 hK (by decide)
              · exact absurd (by decide) hN7
              · have hK := consK hK hw7
                exact win [2,3,5,11,0,7] 0 [9,4,10,6,12,1,8] 5 hK (by decide)
              · have hK := consK hK hw7
                exact win [2,3,5,11,0,7] 1 [9,4,10,6,12,1,8] 5 hK (by decide)
              · have hK := consK hK hw7
                obtain ⟨w11, hw11, hl11, hn11, hN11⟩ := ext hM 11 (by decide)
                interval_cases w11
                · exact absurd (by decide) hN11
                · have hK := consK hK hw11
                  exact win [2,3,5,11,1] 0 [9,4,10,6,0,7] 1 hK (by decide)
                · have hK := consK hK hw11
                  exact win [2,3,5,11] 0 [9,4,10,6,0,1,8] 5 hK (by decide)
                · have hK := consK hK hw11
                  exact win [2,3,5,11] 1 [9,4,10,6,0,1,8] 5 hK (by decide)
                · have hK := consK hK hw11
                  obtain ⟨w3, hw3, hl3, hn3, hN3⟩ := ext hM 3 (by decide)
                  interval_cases w3
                  · have hK := consK hK hw3
                    exact win [2,3,0,1] 0 [9,4,5,11] 1 hK (by decide)
                  · have hK := consK hK hw3
                    exact win [2,3,1] 0 [9,4,5,6,0,7] 1 hK (by decide)
                  · have hK := consK hK hw3
                    exact win [2,3] 0 [9,4,5,6,0,1,8] 5 hK (by decide)
                  · exact absurd rfl hn3
                  · exact absurd (by decide) hN3
                  · exact absurd (by decide) hN3
                  · have hK := consK hK hw3
                    exact win [2,3,6,0,1] 0 [9,4,5,11] 1 hK (by decide)
                  · have hK := consK hK hw3
                    exact win [2,3,7,1] 0 [9,4,5,11] 1 hK (by decide)
                  · have hK := consK hK hw3
                    exact win [2,3,8,1] 0 [9,4,5,6,0,7] 1 hK (by decide)
                  · have hK := consK hK hw3
                    exact win [2,4,5,6,0,1] 0 [9,3] 0 hK (by decide)
                  · have hK := consK hK hw3
                    exact win [2,3,10,6,0,1] 0 [9,4,5,11] 1 hK (by decide)
                  · have hK := consK hK hw3
                    obtain ⟨w5, hw5, hl5, hn5, hN5⟩ := ext hM 5 (by decide)
                    interval_cases w5
                    · have hK := consK hK hw5
                      exact win [2,3,11,6,12,1] 0 [9,4,5,0,7] 1 hK (by decide)
                    · have hK := consK hK hw5
                      exact win [2,3,5,1] 0 [9,4,10,6,0,7] 1 hK (by decide)
                    · have hK := consK hK hw5
                      exact win [2,3,5] 0 [9,4,10,6,0,1,8] 5 hK (by decide)
                    · have hK := consK hK hw5
                      exact win [2,3,5] 1 [9,4,10,6,0,1,8] 5 hK (by decide)
                    · have hK := consK hK hw5
                      exact win [2,3,11,0,1] 0 [9,4,5] 1 hK (by decide)
                    · exact absurd rfl hn5
                    · exact absurd (by decide) hN5
                    · have hK := consK hK hw5
                      exact win [2,3,11,0,1] 0 [9,4,5,7] 1 hK (by decide)
                    · have hK := consK hK hw5
                      exact win [2,3,5,8,1] 0 [9,4,10,6,0,7] 1 hK (by decide)
                    · have hK := consK hK hw5
                      exact win [2,3,11,0,1] 0 [9,4,5] 0 hK (by decide)
                    · have hK := consK hK hw5
                      exact win [2,3,5,10] 2 [9,4,6,0,1,8] 4 hK (by decide)
                    · exact absurd (by decide) hN5
                    · have hK := consK hK hw5
                      exact win [2,3,5,12,1] 0 [9,4,10,6,0,7] 1 hK (by decide)
                  · have hK := consK hK hw3
                    exact win [2,3,12,0,1] 0 [9,4,5,11] 1 hK (by decide)
                · have hK := consK hK hw11
                  exact win [2,3,5,11] 2 [9,4,10,6,0,1,8] 5 hK (by decide)
                · exact absurd (by decide) hN11
                · have hK := consK hK hw11
                  obtain ⟨w0, hw0, hl0, hn0, hN0⟩ := ext hM 0 (by decide)
                  interval_cases w0
                  · exact absurd rfl hn0
                  · exact absurd (by decide) hN0
                  · have hK := consK hK hw0
                    exact win [2,3,5,11,0] 0 [9,4,10,6,12,1,8] 5 hK (by decide)
                  · have hK := consK hK hw0
                    exact win [2,3,5,11,0] 1 [9,4,10,6,12,1,8] 5 hK (by decide)
                  · have hK := consK hK hw0
                    exact win [2,3,5,11,7,1] 0 [9,4,10,6,0] 1 hK (by decide)
                  · have hK := consK hK hw0
                    exact win [2,3,5,11,0] 2 [9,4,10,6,12,1,8] 5 hK (by decide)
                  · have hK := consK hK hw0
                    exact win [2,3,5,11,7,1] 0 [9,4,10,6,0] 3 hK (by decide)
                  · exact absurd (by decide) hN0
                  · have hK := consK hK hw0
                    exact win [2,4,10,6,0,8] 0 [9,3,5,11,7,1] 1 hK (by decide)
                  · have hK := consK hK hw0
                    exact win [2,3,5,11,7,1] 0 [9,4,10,6,0] 0 hK (by decide)
                  · have hK := consK hK hw0
                    exact win [2,3,5,11,0,10] 2 [9,4,6,12,1,8] 4 hK (by decide)
                  · have hK := consK hK hw0
                    exact win [2,3,5,11,0] 3 [9,4,10,6,12,1,8] 5 hK (by decide)
                  · have hK := consK hK hw0
                    exact win [2,3,5,11,7,1] 0 [9,4,10,6,0,12] 4 hK (by decide)
                · have hK := consK hK hw11
                  exact win [2,3,5,11,8,1] 0 [9,4,10,6,0,7] 1 hK (by decide)
                · have hK := consK hK hw11
                  exact win [2,4,10,6,0,1] 0 [9,3,5,11] 0 hK (by decide)
                · have hK := consK hK hw11
                  exact win [2,3,5,11,10] 2 [9,4,6,0,1,8] 4 hK (by decide)
                · exact absurd rfl hn11
                · have hK := consK hK hw11
                  exact win [2,3,5,11,12,1] 0 [9,4,10,6,0,7] 1 hK (by decide)
              · have hK := consK hK hw7
                exact win [2,3,5,11,0,7] 2 [9,4,10,6,12,1,8] 5 hK (by decide)
              · have hK := consK hK hw7
                obtain ⟨w3, hw3, hl3, hn3, hN3⟩ := ext hM 3 (by decide)
                interval_cases w3
                · have hK := consK hK hw3
                  obtain ⟨w11, hw11, hl11, hn11, hN11⟩ := ext hM 11 (by decide)
                  interval_cases w11
                  · exact absurd (by decide) hN11
                  · have hK := consK hK hw11
                    exact win [2,3,5,11,1] 0 [9,4,10,6,0,7] 3 hK (by decide)
                  · have hK := consK hK hw11
                    exact win [2,3,5,11] 0 [9,4,10,6,0,1,8] 5 hK (by decide)
                  · have hK := consK hK hw11
                    exact win [2,3,5,11] 1 [9,4,10,6,0,1,8] 5 hK (by decide)
                  · have hK := consK hK hw11
                    exact win [2,3,0,1] 0 [9,4,5,11] 1 hK (by decide)
                  · have hK := consK hK hw11
                    exact win [2,3,5,11] 2 [9,4,10,6,0,1,8] 5 hK (by decide)
                  · exact absurd (by decide) hN11
                  · have hK := consK hK hw11
                    exact win [2,4,5,11,7,8] 0 [9,3,0,1] 1 hK (by decide)
                  · have hK := consK hK hw11
                    exact win [2,3,5,11,8,1] 0 [9,4,10,6,0,7] 3 hK (by decide)
                  · have hK := consK hK hw11
                    exact win [2,3,0,1] 0 [9,4,5,11] 0 hK (by decide)
                  · have hK := consK hK hw11
                    exact win [2,3,5,11,10] 2 [9,4,6,0,1,8] 4 hK (by decide)
                  · exact absurd rfl hn11
                  · have hK := consK hK hw11
                    exact win [2,3,5,11,12,1] 0 [9,4,10,6,0,7] 3 hK (by decide)
                · have hK := consK hK hw3
                  exact win [2,3,1] 0 [9,4,5,6,0,7] 3 hK (by decide)
                · have hK := consK hK hw3
                  exact win [2,3] 0 [9,4,5,6,0,1,8] 5 hK (by decide)
                · exact absurd rfl hn3
                · exact absurd (by decide) hN3
                · exact absurd (by decide) hN3
                · have hK := consK hK hw3
                  exact win [2,3,6,12] 1 [9,4,5,11,0,1,8] 5 hK (by decide)
                · have hK := consK hK hw3
                  exact win [2,3,7,6,12] 1 [9,4,5,11,0,1,8] 5 hK (by decide)
                · have hK := consK hK hw3
                  exact win [2,3,8,1] 0 [9,4,5,6,0,7] 3 hK (by decide)
                · have hK := consK hK hw3
                  exact win [2,4,5,6,0,1] 0 [9,3] 0 hK (by decide)
                · have hK := consK hK hw3
                  exact win [2,3,10,6,12] 1 [9,4,5,11,0,1,8] 5 hK (by decide)
                · have hK := consK hK hw3
                  obtain ⟨w5, hw5, hl5, hn5, hN5⟩ := ext hM 5 (by decide)
                  interval_cases w5
                  · have hK := consK hK hw5
                    exact win [2,3,11,6,12] 1 [9,4,5,0,1,8] 4 hK (by decide)
                  · have hK := consK hK hw5
                    exact win [2,3,5,1] 0 [9,4,10,6,0,7] 3 hK (by decide)
                  · have hK := consK hK hw5
                    exact win [2,3,5] 0 [9,4,10,6,0,1,8] 5 hK (by decide)
                  · have hK := consK hK hw5
                    exact win [2,3,5] 1 [9,4,10,6,0,1,8] 5 hK (by decide)
                  · have hK := consK hK hw5
                    exact win [2,3,11,0,1] 0 [9,4,5] 1 hK (by decide)
                  · exact absurd rfl hn5
                  · exact absurd (by decide) hN5
                  · have hK := consK hK hw5
                    exact win [2,3,11,6,12] 1 [9,4,5,7,1,8] 4 hK (by decide)
                  · have hK := consK hK hw5
                    exact win [2,3,5,8,1] 0 [9,4,10,6,0,7] 3 hK (by decide)
                  · have hK := consK hK hw5
                    exact win [2,3,11,0,1] 0 [9,4,5] 0 hK (by decide)
                  · have hK := consK hK hw5
                    exact win [2,3,5,10] 2 [9,4,6,0,1,8] 4 hK (by decide)
                  · exact absurd (by decide) hN5
                  · have hK := consK hK hw5
                    exact win [2,3,5,12,1] 0 [9,4,10,6,0,7] 3 hK (by decide)
                · have hK := consK hK hw3
                  exact win [2,3,12,1] 0 [9,4,5,6,0,7] 3 hK (by decide)
              · exact absurd rfl hn7
              · exact absurd (by decide) hN7
              · have hK := consK hK hw7
                exact win [2,4,10,6,12,1] 0 [9,3,5,11,0,7] 0 hK (by decide)
              · have hK := consK hK hw7
                exact win [2,3,5,11,0,7,10] 2 [9,4,6,12,1,8] 4 hK (by decide)
              · have hK := consK hK hw7
                exact win [2,3,5,11,0,7] 3 [9,4,10,6,12,1,8] 5 hK (by decide)
              · have hK := consK hK hw7
                obtain ⟨w11, hw11, hl11, hn11, hN11⟩ := ext hM 11 (by decide)
                interval_cases w11
                · exact absurd (by decide) hN11
                · have hK := consK hK hw11
                  exact win [2,3,5,11,1] 0 [9,4,10,6,0,7,12] 4 hK (by decide)
                · have hK := consK hK hw11
                  exact win [2,3,5,11] 0 [9,4,10,6,0,1,8] 5 hK (by decide)
                · have hK := consK hK hw11
                  exact win [2,3,5,11] 1 [9,4,10,6,0,1,8] 5 hK (by decide)
                · have hK := consK hK hw11
                  obtain ⟨w3, hw3, hl3, hn3, hN3⟩ := ext hM 3 (by decide)
                  interval_cases w3
                  · have hK := consK hK hw3
                    exact win [2,3,0,1] 0 [9,4,5,11] 1 hK (by decide)
                  · have hK := consK hK hw3
                    exact win [2,3,1] 0 [9,4,5,6,0,7,12] 4 hK (by decide)
                  · have hK := consK hK hw3
                    exact win [2,3] 0 [9,4,5,6,0,1,8] 5 hK (by decide)
                  · exact absurd rfl hn3
                  · exact absurd (by decide) hN3
                  · exact absurd (by decide) hN3
                  · have hK := consK hK hw3
                    exact win [2,3,6,0,1] 0 [9,4,5,11] 1 hK (by decide)
                  · have hK := consK hK hw3
                    exact win [2,3,7,1] 0 [9,4,5,11] 1 hK (by decide)
                  · have hK := consK hK hw3
                    exact win [2,3,8,1] 0 [9,4,5,6,0,7,12] 4 hK (by decide)
                  · have hK := consK hK hw3
                    exact win [2,4,5,6,0,1] 0 [9,3] 0 hK (by decide)
                  · have hK := consK hK hw3
                    exact win [2,3,10,6,0,1] 0 [9,4,5,11] 1 hK (by decide)
                  · have hK := consK hK hw3
                    obtain ⟨w5, hw5, hl5, hn5, hN5⟩ := ext hM 5 (by decide)
                    interval_cases w5
                    · have hK := consK hK hw5
                      exact win [2,3,11,6,12] 1 [9,4,5,0,1,8] 4 hK (by decide)
                    · have hK := consK hK hw5
                      exact win [2,3,5,1] 0 [9,4,10,6,0,7,12] 4 hK (by decide)
                    · have hK := consK hK hw5
                      exact win [2,3,5] 0 [9,4,10,6,0,1,8] 5 hK (by decide)
                    · have hK := consK hK hw5
                      exact win [2,3,5] 1 [9,4,10,6,0,1,8] 5 hK (by decide)
                    · have hK := consK hK hw5
                      exact win [2,3,11,0,1] 0 [9,4,5] 1 hK (by decide)
                    · exact absurd rfl hn5
                    · exact absurd (by decide) hN5
                    · have hK := consK hK hw5
                      exact win [2,3,5,7,12] 1 [9,4,10,6,0,1,8] 5 hK (by decide)
                    · have hK := consK hK hw5
                      exact win [2,3,5,8,1] 0 [9,4,10,6,0,7,12] 4 hK (by decide)
                    · have hK := consK hK hw5
                      exact win [2,3,11,0,1] 0 [9,4,5] 0 hK (by decide)
                    · have hK := consK hK hw5
                      exact win [2,3,5,10] 2 [9,4,6,0,1,8] 4 hK (by decide)
                    · exact absurd (by decide) hN5
                    · have hK := consK hK hw5
                      exact win [2,3,5,12] 1 [9,4,10,6,0,1,8] 5 hK (by decide)
                  · have hK := consK hK hw3
                    exact win [2,3,12,0,1] 0 [9,4,5,11] 1 hK (by decide)
                · have hK := consK hK hw11
                  exact win [2,3,5,11] 2 [9,4,10,6,0,1,8] 5 hK (by decide)
                · exact absurd (by decide) hN11
                · have hK := consK hK hw11
                  exact win [2,3,5,11,7,12] 1 [9,4,10,6,0,1,8] 5 hK (by decide)
                · have hK := consK hK hw11
                  exact win [2,3,5,11,8,1] 0 [9,4,10,6,0,7,12] 4 hK (by decide)
                · have hK := consK hK hw11
                  exact win [2,4,10,6,0,1] 0 [9,3,5,11] 0 hK (by decide)
                · have hK := consK hK hw11
                  exact win [2,3,5,11,10] 2 [9,4,6,0,1,8] 4 hK (by decide)
                · exact absurd rfl hn11
                · have hK := consK hK hw11
                  exact win [2,3,5,11,12] 1 [9,4,10,6,0,1,8] 5 hK (by decide)
            · have hK := consK hK hw4
              exact win [2,3,5,6,12] 1 [9,4,7,1,8] 3 hK (by decide)
            · have hK := consK hK hw4
              exact win [2,3,5,6,12] 1 [9,4,8,1] 2 hK (by decide)
            · have hK := consK hK hw4
              exact win [2,3,5,6,0,1] 0 [9,4] 0 hK (by decide)
            · exact absurd (by decide) hN4
            · have hK := consK hK hw4
              exact win [2,3,5,6,12] 1 [9,4,11,0,1,8] 4 hK (by decide)
            · have hK := consK hK hw4
              obtain ⟨w6, hw6, hl6, hn6, hN6⟩ := ext hM 6 (by decide)
              interval_cases w6
              · exact absurd (by decide) hN6
              · have hK := consK hK hw6
                exact win [2,4,12,0,7,8] 0 [9,3,5,6,1] 1 hK (by decide)
              · have hK := consK hK hw6
                exact win [2,3,5,6] 0 [9,4,12,0,1,8] 4 hK (by decide)
              · have hK := consK hK hw6
                exact win [2,3,5,6] 1 [9,4,12,0,1,8] 4 hK (by decide)
              · have hK := consK hK hw6
                exact win [2,3,5,11,0,1] 0 [9,4,10,6] 1 hK (by decide)
              · have hK := consK hK hw6
                exact win [2,3,5,6] 2 [9,4,12,0,1,8] 4 hK (by decide)
              · exact absurd rfl hn6
              · have hK := consK hK hw6
                exact win [2,4,10,6,7,8] 0 [9,3,5,11,0,1] 1 hK (by decide)
              · have hK := consK hK hw6
                exact win [2,4,10,6,8] 0 [9,3,5,11,0,1] 1 hK (by decide)
              · have hK := consK hK hw6
                exact win [2,3,5,11,0,1] 0 [9,4,10,6] 0 hK (by decide)
              · have hK := consK hK hw6
                exact win [2,3,5,6,10] 2 [9,4,12,0,1,8] 4 hK (by decide)
              · have hK := consK hK hw6
                exact win [2,3,5,6,11] 3 [9,4,12,0,1,8] 4 hK (by decide)
              · exact absurd (by decide) hN6
          · have hK := consK hK hw12
            exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 1 hK (by decide)
          · have hK := consK hK hw12
            obtain ⟨w3, hw3, hl3, hn3, hN3⟩ := ext hM 3 (by decide)
            interval_cases w3
            · have hK := consK hK hw3
              exact win [2,3,0,1] 0 [9,4,5,6,12] 2 hK (by decide)
            · have hK := consK hK hw3
              exact win [2,3,1] 0 [9,4,5,6,12] 2 hK (by decide)
            · have hK := consK hK hw3
              exact win [2,3] 0 [9,4,5,6,0,1,8] 5 hK (by decide)
            · exact absurd rfl hn3
            · exact absurd (by decide) hN3
            · exact absurd (by decide) hN3
            · have hK := consK hK hw3
              exact win [2,4,5,11,0,7,8] 0 [9,3,6,12,1] 1 hK (by decide)
            · have hK := consK hK hw3
              exact win [2,3,7,1] 0 [9,4,5,6,12] 2 hK (by decide)
            · have hK := consK hK hw3
              exact win [2,3,8,1] 0 [9,4,5,6,12] 2 hK (by decide)
            · have hK := consK hK hw3
              exact win [2,4,5,6,0,1] 0 [9,3] 0 hK (by decide)
            · have hK := consK hK hw3
              exact win [2,3,10] 1 [9,4,5,6,0,1,8] 5 hK (by decide)
            · have hK := consK hK hw3
              exact win [2,3,11,0,1] 0 [9,4,5,6,12] 2 hK (by decide)
            · have hK := consK hK hw3
              exact win [2,4,5,6,0,7,8] 0 [9,3,12,1] 1 hK (by decide)
          · have hK := consK hK hw12
            exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 3 hK (by decide)
          · have hK := consK hK hw12
            exact win [2,4,10,6,12,7,8] 0 [9,3,5,11,0,1] 1 hK (by decide)
          · have hK := consK hK hw12
            exact win [2,4,10,6,12,8] 0 [9,3,5,11,0,1] 1 hK (by decide)
          · have hK := consK hK hw12
            exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 0 hK (by decide)
          · have hK := consK hK hw12
            exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 2 hK (by decide)
          · have hK := consK hK hw12
            obtain ⟨w3, hw3, hl3, hn3, hN3⟩ := ext hM 3 (by decide)
            interval_cases w3
            · have hK := consK hK hw3
              exact win [2,3,0,1] 0 [9,4,5,6,12,11] 3 hK (by decide)
            · have hK := consK hK hw3
              exact win [2,3,1] 0 [9,4,5,6,12,11] 3 hK (by decide)
            · have hK := consK hK hw3
              exact win [2,3] 0 [9,4,5,6,0,1,8] 5 hK (by decide)
            · exact absurd rfl hn3
            · exact absurd (by decide) hN3
            · exact absurd (by decide) hN3
            · have hK := consK hK hw3
              exact win [2,4,5,11,0,7,8] 0 [9,3,6,12,1] 1 hK (by decide)
            · have hK := consK hK hw3
              exact win [2,3,7,1] 0 [9,4,5,6,12,11] 3 hK (by decide)
            · have hK := consK hK hw3
              exact win [2,3,8,1] 0 [9,4,5,6,12,11] 3 hK (by decide)
            · have hK := consK hK hw3
              exact win [2,4,5,6,0,1] 0 [9,3] 0 hK (by decide)
            · have hK := consK hK hw3
              exact win [2,3,10] 1 [9,4,5,6,0,1,8] 5 hK (by decide)
            · have hK := consK hK hw3
              obtain ⟨w5, hw5, hl5, hn5, hN5⟩ := ext hM 5 (by decide)
              interval_cases w5
              · have hK := consK hK hw5
                exact win [2,3,5,0,1] 0 [9,4,10,6,12,11] 3 hK (by decide)
              · have hK := consK hK hw5
                exact win [2,3,5,1] 0 [9,4,10,6,12,11] 3 hK (by decide)
              · have hK := consK hK hw5
                exact win [2,3,5] 0 [9,4,10,6,0,1,8] 5 hK (by decide)
              · have hK := consK hK hw5
                exact win [2,3,5] 1 [9,4,10,6,0,1,8] 5 hK (by decide)
              · have hK := consK hK hw5
                exact win [2,3,11,0,1] 0 [9,4,5] 1 hK (by decide)
              · exact absurd rfl hn5
              · exact absurd (by decide) hN5
              · have hK := consK hK hw5
                exact win [2,3,5,7,1] 0 [9,4,10,6,12,11] 3 hK (by decide)
              · have hK := consK hK hw5
                exact win [2,3,5,8,1] 0 [9,4,10,6,12,11] 3 hK (by decide)
              · have hK := consK hK hw5
                exact win [2,3,11,0,1] 0 [9,4,5] 0 hK (by decide)
              · have hK := consK hK hw5
                exact win [2,3,11,0,1] 0 [9,4,5,10] 2 hK (by decide)
              · exact absurd (by decide) hN5
              · have hK := consK hK hw5
                exact win [2,4,10,6,0,7,8] 0 [9,3,5,12,1] 1 hK (by decide)
            · have hK := consK hK hw3
              exact win [2,4,5,6,0,7,8] 0 [9,3,12,1] 1 hK (by decide)
          · exact absurd rfl hn12
        · exact absurd (by decide) hN9
        · exact absurd (by decide) hN9
        · have hK := consK hK hw9
          exact win [2,3,4,10] 1 [9,5,6,0,1,8] 4 hK (by decide)
        · have hK := consK hK hw9
          exact win [2,3,4,10] 1 [9,6,0,1,8] 3 hK (by decide)
        · have hK := consK hK hw9
          exact win [2,3,4,10] 1 [9,7,1,8] 2 hK (by decide)
        · have hK := consK hK hw9
          exact win [2,3,4,10] 1 [9,8,1] 1 hK (by decide)
        · exact absurd rfl hn9
        · have hK := consK hK hw9
          obtain ⟨w4, hw4, hl4, hn4, hN4⟩ := ext hM 4 (by decide)
          interval_cases w4
          · have hK := consK hK hw4
            exact win [2,4,0,7,8] 0 [9,3,5,6,12,1] 1 hK (by decide)
          · have hK := consK hK hw4
            obtain ⟨w7, hw7, hl7, hn7, hN7⟩ := ext hM 7 (by decide)
            interval_cases w7
            · have hK := consK hK hw7
              exact win [2,3,4,5,11,0,7] 5 [9,10,6,12,1,8] 4 hK (by decide)
            · exact absurd (by decide) hN7
            · have hK := consK hK hw7
              exact win [2,3,4,5,11,0,7] 0 [9,10,6,12,1,8] 4 hK (by decide)
            · have hK := consK hK hw7
              exact win [2,3,4,5,11,0,7] 1 [9,10,6,12,1,8] 4 hK (by decide)
            · have hK := consK hK hw7
              exact win [2,3,4,5,11,0,7] 2 [9,10,6,12,1,8] 4 hK (by decide)
            · have hK := consK hK hw7
              exact win [2,3,4,5,11,0,7] 3 [9,10,6,12,1,8] 4 hK (by decide)
            · have hK := consK hK hw7
              exact win [2,3,4,1] 0 [9,10,5,6,0,7] 3 hK (by decide)
            · exact absurd rfl hn7
            · exact absurd (by decide) hN7
            · have hK := consK hK hw7
              exact win [2,3,4,1] 0 [9,10,5,6,0,7] 0 hK (by decide)
            · have hK := consK hK hw7
              exact win [2,3,4,1] 0 [9,10,5,6,0,7] 1 hK (by decide)
            · have hK := consK hK hw7
              exact win [2,3,4,5,11,0,7] 4 [9,10,6,12,1,8] 4 hK (by decide)
            · have hK := consK hK hw7
              exact win [2,3,4,1] 0 [9,10,5,6,0,7,12] 4 hK (by decide)
          · have hK := consK hK hw4
            exact win [2,3,4] 0 [9,10,5,6,0,1,8] 5 hK (by decide)
          · have hK := consK hK hw4
            exact win [2,3,4] 1 [9,10,5,6,0,1,8] 5 hK (by decide)
          · exact absurd rfl hn4
          · exact absurd (by decide) hN4
          · have hK := consK hK hw4
            obtain ⟨w7, hw7, hl7, hn7, hN7⟩ := ext hM 7 (by decide)
            interval_cases w7
            · have hK := consK hK hw7
              exact win [2,3,4,5,11,0,7] 5 [9,10,6,12,1,8] 4 hK (by decide)
            · exact absurd (by decide) hN7
            · have hK := consK hK hw7
              exact win [2,3,4,5,11,0,7] 0 [9,10,6,12,1,8] 4 hK (by decide)
            · have hK := consK hK hw7
              exact win [2,3,4,5,11,0,7] 1 [9,10,6,12,1,8] 4 hK (by decide)
            · have hK := consK hK hw7
              exact win [2,3,4,5,11,0,7] 2 [9,10,6,12,1,8] 4 hK (by decide)
            · have hK := consK hK hw7
              exact win [2,3,4,5,11,0,7] 3 [9,10,6,12,1,8] 4 hK (by decide)
            · have hK := consK hK hw7
              obtain ⟨w11, hw11, hl11, hn11, hN11⟩ := ext hM 11 (by decide)
              interval_cases w11
              · exact absurd (by decide) hN11
              · have hK := consK hK hw11
                exact win [2,3,4,5,11,1] 0 [9,10,6,0,7] 2 hK (by decide)
              · have hK := consK hK hw11
                exact win [2,3,4,5,11] 0 [9,10,6,0,1,8] 4 hK (by decide)
              · have hK := consK hK hw11
                exact win [2,3,4,5,11] 1 [9,10,6,0,1,8] 4 hK (by decide)
              · have hK := consK hK hw11
                exact win [2,3,4,5,11] 2 [9,10,6,0,1,8] 4 hK (by decide)
              · have hK := consK hK hw11
                exact win [2,3,4,5,11] 3 [9,10,6,0,1,8] 4 hK (by decide)
              · exact absurd (by decide) hN11
              · have hK := consK hK hw11
                obtain ⟨w0, hw0, hl0, hn0, hN0⟩ := ext hM 0 (by decide)
                interval_cases w0
                · exact absurd rfl hn0
                · exact absurd (by decide) hN0
                · have hK := consK hK hw0
                  exact win [2,3,4,5,11,0] 0 [9,10,6,12,1,8] 4 hK (by decide)
                · have hK := consK hK hw0
                  exact win [2,3,4,5,11,0] 1 [9,10,6,12,1,8] 4 hK (by decide)
                · have hK := consK hK hw0
                  exact win [2,3,4,5,11,0] 2 [9,10,6,12,1,8] 4 hK (by decide)
                · have hK := consK hK hw0
                  exact win [2,3,4,5,11,0] 3 [9,10,6,12,1,8] 4 hK (by decide)
                · have hK := consK hK hw0
                  exact win [2,3,4,5,11,7,1] 0 [9,10,6,0] 2 hK (by decide)
                · exact absurd (by decide) hN0
                · have hK := consK hK hw0
                  exact win [2,4,10,6,0,8] 0 [9,3,5,11,7,1] 1 hK (by decide)
                · have hK := consK hK hw0
                  exact win [2,3,4,5,11,7,1] 0 [9,10,6,0] 0 hK (by decide)
                · have hK := consK hK hw0
                  exact win [2,3,4,5,11,7,1] 0 [9,10,6,0] 1 hK (by decide)
                · have hK := consK hK hw0
                  exact win [2,3,4,5,11,0] 4 [9,10,6,12,1,8] 4 hK (by decide)
                · have hK := consK hK hw0
                  exact win [2,3,4,5,11,7,1] 0 [9,10,6,0,12] 3 hK (by decide)
              · have hK := consK hK hw11
                exact win [2,3,4,5,11,8,1] 0 [9,10,6,0,7] 2 hK (by decide)
              · have hK := consK hK hw11
                exact win [2,3,4,6,0,1] 0 [9,10,5,11] 0 hK (by decide)
              · have hK := consK hK hw11
                exact win [2,3,4,6,0,1] 0 [9,10,5,11] 1 hK (by decide)
              · exact absurd rfl hn11
              · have hK := consK hK hw11
                exact win [2,3,4,5,11,12,1] 0 [9,10,6,0,7] 2 hK (by decide)
            · exact absurd rfl hn7
            · exact absurd (by decide) hN7
            · have hK := consK hK hw7
              exact win [2,3,4,6,12,1] 0 [9,10,5,11,0,7] 0 hK (by decide)
            · have hK := consK hK hw7
              exact win [2,3,4,6,12,1] 0 [9,10,5,11,0,7] 1 hK (by decide)
            · have hK := consK hK hw7
              exact win [2,3,4,5,11,0,7] 4 [9,10,6,12,1,8] 4 hK (by decide)
            · have hK := consK hK hw7
              obtain ⟨w11, hw11, hl11, hn11, hN11⟩ := ext hM 11 (by decide)
              interval_cases w11
              · exact absurd (by decide) hN11
              · have hK := consK hK hw11
                exact win [2,3,4,5,11,1] 0 [9,10,6,0,7,12] 3 hK (by decide)
              · have hK := consK hK hw11
                exact win [2,3,4,5,11] 0 [9,10,6,0,1,8] 4 hK (by decide)
              · have hK := consK hK hw11
                exact win [2,3,4,5,11] 1 [9,10,6,0,1,8] 4 hK (by decide)
              · have hK := consK hK hw11
                exact win [2,3,4,5,11] 2 [9,10,6,0,1,8] 4 hK (by decide)
              · have hK := consK hK hw11
                exact win [2,3,4,5,11] 3 [9,10,6,0,1,8] 4 hK (by decide)
              · exact absurd (by decide) hN11
              · have hK := consK hK hw11
                obtain ⟨w0, hw0, hl0, hn0, hN0⟩ := ext hM 0 (by decide)
                interval_cases w0
                · exact absurd rfl hn0
                · exact absurd (by decide) hN0
                · have hK := consK hK hw0
                  exact win [2,3,4,5,11,0] 0 [9,10,6,12,1,8] 4 hK (by decide)
                · have hK := consK hK hw0
                  exact win [2,3,4,5,11,0] 1 [9,10,6,12,1,8] 4 hK (by decide)
                · have hK := consK hK hw0
                  exact win [2,3,4,5,11,0] 2 [9,10,6,12,1,8] 4 hK (by decide)
                · have hK := consK hK hw0
                  exact win [2,3,4,5,11,0] 3 [9,10,6,12,1,8] 4 hK (by decide)
                · have hK := consK hK hw0
                  exact win [2,3,4,5,11,7,1] 0 [9,10,6,0] 2 hK (by decide)
                · exact absurd (by decide) hN0
                · have hK := consK hK hw0
                  exact win [2,4,10,6,0,8] 0 [9,3,5,11,7,1] 1 hK (by decide)
                · have hK := consK hK hw0
                  exact win [2,3,4,5,11,7,1] 0 [9,10,6,0] 0 hK (by decide)
                · have hK := consK hK hw0
                  exact win [2,3,4,5,11,7,1] 0 [9,10,6,0] 1 hK (by decide)
                · have hK := consK hK hw0
                  exact win [2,3,4,5,11,0] 4 [9,10,6,12,1,8] 4 hK (by decide)
                · have hK := consK hK hw0
                  exact win [2,3,4,5,11,7,1] 0 [9,10,6,0,12] 3 hK (by decide)
              · have hK := consK hK hw11
                exact win [2,3,4,5,11,8,1] 0 [9,10,6,0,7,12] 3 hK (by decide)
              · have hK := consK hK hw11
                exact win [2,3,4,6,0,1] 0 [9,10,5,11] 0 hK (by decide)
              · have hK := consK hK hw11
                exact win [2,3,4,6,0,1] 0 [9,10,5,11] 1 hK (by decide)
              · exact absurd rfl hn11
              · have hK := consK hK hw11
                exact win [2,4,10,6,0,7,8] 0 [9,3,5,11,12,1] 1 hK (by decide)
          · have hK := consK hK hw4
            exact win [2,4,7,8] 0 [9,3,5,6,0,1] 1 hK (by decide)
          · have hK := consK hK hw4
            exact win [2,4,8] 0 [9,3,5,6,0,1] 1 hK (by decide)
          · have hK := consK hK hw4
            exact win [2,3,5,6,0,1] 0 [9,4] 0 hK (by decide)
          · exact absurd (by decide) hN4
          · have hK := consK hK hw4
            exact win [2,4,11,0,7,8] 0 [9,3,5,6,12,1] 1 hK (by decide)
          · have hK := consK hK hw4
            obtain ⟨w6, hw6, hl6, hn6, hN6⟩ := ext hM 6 (by decide)
            interval_cases w6
            · exact absurd (by decide) hN6
            · have hK := consK hK hw6
              exact win [2,4,12,0,7,8] 0 [9,3,5,6,1] 1 hK (by decide)
            · have hK := consK hK hw6
              exact win [2,3,5,6] 0 [9,4,12,0,1,8] 4 hK (by decide)
            · have hK := consK hK hw6
              exact win [2,3,5,6] 1 [9,4,12,0,1,8] 4 hK (by decide)
            · have hK := consK hK hw6
              exact win [2,3,5,11,0,1] 0 [9,4,10,6] 1 hK (by decide)
            · have hK := consK hK hw6
              exact win [2,3,4,12,0,1] 0 [9,10,5,6] 2 hK (by decide)
            · exact absurd rfl hn6
            · have hK := consK hK hw6
              exact win [2,4,10,6,7,8] 0 [9,3,5,11,0,1] 1 hK (by decide)
            · have hK := consK hK hw6
              exact win [2,4,10,6,8] 0 [9,3,5,11,0,1] 1 hK (by decide)
            · have hK := consK hK hw6
              exact win [2,3,4,5,11,0,1] 0 [9,10,6] 0 hK (by decide)
            · have hK := consK hK hw6
              exact win [2,3,4,5,11,0,1] 0 [9,10,6] 1 hK (by decide)
            · have hK := consK hK hw6
              exact win [2,3,4,12,0,1] 0 [9,10,5,6,11] 3 hK (by decide)
            · exact absurd (by decide) hN6
        · have hK := consK hK hw9
          exact win [2,3,4,10] 1 [9,11,0,1,8] 3 hK (by decide)
        · have hK := consK hK hw9
          exact win [2,3,4,10] 1 [9,12,0,1,8] 3 hK (by decide)
      · have hK := consK hK hw10
        exact win [2,3,5,6,0,1] 0 [9,4,10] 1 hK (by decide)
      · exact absurd (by decide) hN10
      · exact absurd (by decide) hN10
      · have hK := consK hK hw10
        exact win [2,4,10,7,8] 0 [9,3,5,6,0,1] 1 hK (by decide)
      · have hK := consK hK hw10
        exact win [2,4,10,8] 0 [9,3,5,6,0,1] 1 hK (by decide)
      · have hK := consK hK hw10
        exact win [2,3,5,6,0,1] 0 [9,4,10] 0 hK (by decide)
      · exact absurd rfl hn10
      · have hK := consK hK hw10
        exact win [2,4,10,11,0,7,8] 0 [9,3,5,6,12,1] 1 hK (by decide)
      · have hK := consK hK hw10
        obtain ⟨w6, hw6, hl6, hn6, hN6⟩ := ext hM 6 (by decide)
        interval_cases w6
        · exact absurd (by decide) hN6
        · have hK := consK hK hw6
          exact win [2,4,10,12,0,7,8] 0 [9,3,5,6,1] 1 hK (by decide)
        · have hK := consK hK hw6
          exact win [2,3,5,6] 0 [9,4,10,12,0,1,8] 5 hK (by decide)
        · have hK := consK hK hw6
          exact win [2,3,5,6] 1 [9,4,10,12,0,1,8] 5 hK (by decide)
        · have hK := consK hK hw6
          exact win [2,3,5,11,0,1] 0 [9,4,10,6] 1 hK (by decide)
        · have hK := consK hK hw6
          exact win [2,3,5,6] 2 [9,4,10,12,0,1,8] 5 hK (by decide)
        · exact absurd rfl hn6
        · have hK := consK hK hw6
          exact win [2,4,10,6,7,8] 0 [9,3,5,11,0,1] 1 hK (by decide)
        · have hK := consK hK hw6
          exact win [2,4,10,6,8] 0 [9,3,5,11,0,1] 1 hK (by decide)
        · have hK := consK hK hw6
          exact win [2,3,5,11,0,1] 0 [9,4,10,6] 0 hK (by decide)
        · have hK := consK hK hw6
          exact win [2,3,5,11,0,1] 0 [9,4,10,6] 2 hK (by decide)
        · have hK := consK hK hw6
          exact win [2,3,5,6,11] 3 [9,4,10,12,0,1,8] 5 hK (by decide)
        · exact absurd (by decide) hN6
    · have hK := consK hK hw2
      exact win [2,5,11,0,7,8] 0 [9,3,4,10,6,12,1] 1 hK (by decide)
    · have hK := consK hK hw2
      obtain ⟨w7, hw7, hl7, hn7, hN7⟩ := ext hM 7 (by decide)
      interval_cases w7
      · have hK := consK hK hw7
        exact win [2,3,5,11,0,7] 4 [9,4,10,6,12,1,8] 5 hK (by decide)
      · exact absurd (by decide) hN7
      · have hK := consK hK hw7
        exact win [2,3,5,11,0,7] 0 [9,4,10,6,12,1,8] 5 hK (by decide)
      · have hK := consK hK hw7
        exact win [2,3,5,11,0,7] 1 [9,4,10,6,12,1,8] 5 hK (by decide)
      · have hK := consK hK hw7
        exact win [2,6,12,1] 0 [9,3,4,5,11,0,7] 2 hK (by decide)
      · have hK := consK hK hw7
        exact win [2,3,5,11,0,7] 2 [9,4,10,6,12,1,8] 5 hK (by decide)
      · have hK := consK hK hw7
        obtain ⟨w11, hw11, hl11, hn11, hN11⟩ := ext hM 11 (by decide)
        interval_cases w11
        · exact absurd (by decide) hN11
        · have hK := consK hK hw11
          exact win [2,3,5,11,1] 0 [9,4,10,6,0,7] 3 hK (by decide)
        · have hK := consK hK hw11
          exact win [2,3,5,11] 0 [9,4,10,6,0,1,8] 5 hK (by decide)
        · have hK := consK hK hw11
          exact win [2,3,5,11] 1 [9,4,10,6,0,1,8] 5 hK (by decide)
        · have hK := consK hK hw11
          exact win [2,6,0,1] 0 [9,3,4,5,11] 2 hK (by decide)
        · have hK := consK hK hw11
          exact win [2,3,5,11] 2 [9,4,10,6,0,1,8] 5 hK (by decide)
        · exact absurd (by decide) hN11
        · have hK := consK hK hw11
          obtain ⟨w0, hw0, hl0, hn0, hN0⟩ := ext hM 0 (by decide)
          interval_cases w0
          · exact absurd rfl hn0
          · exact absurd (by decide) hN0
          · have hK := consK hK hw0
            exact win [2,3,5,11,0] 0 [9,4,10,6,12,1,8] 5 hK (by decide)
          · have hK := consK hK hw0
            exact win [2,3,5,11,0] 1 [9,4,10,6,12,1,8] 5 hK (by decide)
          · have hK := consK hK hw0
            exact win [2,3,5,11,7,1] 0 [9,4,10,6,0] 1 hK (by decide)
          · have hK := consK hK hw0
            exact win [2,3,5,11,0] 2 [9,4,10,6,12,1,8] 5 hK (by decide)
          · have hK := consK hK hw0
            exact win [2,3,5,11,7,1] 0 [9,4,10,6,0] 3 hK (by decide)
          · exact absurd (by decide) hN0
          · have hK := consK hK hw0
            exact win [2,6,0,8] 0 [9,3,4,5,11,7,1] 1 hK (by decide)
          · have hK := consK hK hw0
            exact win [2,3,5,11,7,1] 0 [9,4,10,6,0] 0 hK (by decide)
          · have hK := consK hK hw0
            exact win [2,3,5,11,7,1] 0 [9,4,10,6,0] 2 hK (by decide)
          · have hK := consK hK hw0
            exact win [2,3,5,11,0] 3 [9,4,10,6,12,1,8] 5 hK (by decide)
          · have hK := consK hK hw0
            exact win [2,3,5,11,7,1] 0 [9,4,10,6,0,12] 4 hK (by decide)
        · have hK := consK hK hw11
          exact win [2,3,5,11,8,1] 0 [9,4,10,6,0,7] 3 hK (by decide)
        · have hK := consK hK hw11
          exact win [2,6,0,1] 0 [9,3,4,5,11] 0 hK (by decide)
        · have hK := consK hK hw11
          exact win [2,6,0,1] 0 [9,3,4,5,11,10] 3 hK (by decide)
        · exact absurd rfl hn11
        · have hK := consK hK hw11
          exact win [2,3,5,11,12,1] 0 [9,4,10,6,0,7] 3 hK (by decide)
      · exact absurd rfl hn7
      · exact absurd (by decide) hN7
      · have hK := consK hK hw7
        exact win [2,6,12,1] 0 [9,3,4,5,11,0,7] 0 hK (by decide)
      · have hK := consK hK hw7
        exact win [2,6,12,1] 0 [9,3,4,5,11,0,7,10] 3 hK (by decide)
      · have hK := consK hK hw7
        exact win [2,3,5,11,0,7] 3 [9,4,10,6,12,1,8] 5 hK (by decide)
      · have hK := consK hK hw7
        obtain ⟨w11, hw11, hl11, hn11, hN11⟩ := ext hM 11 (by decide)
        interval_cases w11
        · exact absurd (by decide) hN11
        · have hK := consK hK hw11
          exact win [2,3,5,11,1] 0 [9,4,10,6,0,7,12] 4 hK (by decide)
        · have hK := consK hK hw11
          exact win [2,3,5,11] 0 [9,4,10,6,0,1,8] 5 hK (by decide)
        · have hK := consK hK hw11
          exact win [2,3,5,11] 1 [9,4,10,6,0,1,8] 5 hK (by decide)
        · have hK := consK hK hw11
          exact win [2,6,0,1] 0 [9,3,4,5,11] 2 hK (by decide)
        · have hK := consK hK hw11
          exact win [2,3,5,11] 2 [9,4,10,6,0,1,8] 5 hK (by decide)
        · exact absurd (by decide) hN11
        · have hK := consK hK hw11
          obtain ⟨w0, hw0, hl0, hn0, hN0⟩ := ext hM 0 (by decide)
          interval_cases w0
          · exact absurd rfl hn0
          · exact absurd (by decide) hN0
          · have hK := consK hK hw0
            exact win [2,3,5,11,0] 0 [9,4,10,6,12,1,8] 5 hK (by decide)
          · have hK := consK hK hw0
            exact win [2,3,5,11,0] 1 [9,4,10,6,12,1,8] 5 hK (by decide)
          · have hK := consK hK hw0
            exact win [2,3,5,11,7,1] 0 [9,4,10,6,0] 1 hK (by decide)
          · have hK := consK hK hw0
            exact win [2,3,5,11,0] 2 [9,4,10,6,12,1,8] 5 hK (by decide)
          · have hK := consK hK hw0
            exact win [2,3,5,11,7,1] 0 [9,4,10,6,0] 3 hK (by decide)
          · exact absurd (by decide) hN0
          · have hK := consK hK hw0
            exact win [2,6,0,8] 0 [9,3,4,5,11,7,1] 1 hK (by decide)
          · have hK := consK hK hw0
            exact win [2,3,5,11,7,1] 0 [9,4,10,6,0] 0 hK (by decide)
          · have hK := consK hK hw0
            exact win [2,3,5,11,7,1] 0 [9,4,10,6,0] 2 hK (by decide)
          · have hK := consK hK hw0
            exact win [2,3,5,11,0] 3 [9,4,10,6,12,1,8] 5 hK (by decide)
          · have hK := consK hK hw0
            exact win [2,3,5,11,7,1] 0 [9,4,10,6,0,12] 4 hK (by decide)
        · have hK := consK hK hw11
          exact win [2,3,5,11,8,1] 0 [9,4,10,6,0,7,12] 4 hK (by decide)
        · have hK := consK hK hw11
          exact win [2,6,0,1] 0 [9,3,4,5,11] 0 hK (by decide)
        · have hK := consK hK hw11
          exact win [2,6,0,1] 0 [9,3,4,5,11,10] 3 hK (by decide)
        · exact absurd rfl hn11
        · have hK := consK hK hw11
          exact win [2,6,0,7,8] 0 [9,3,4,5,11,12,1] 1 hK (by decide)
    · have hK := consK hK hw2
      exact win [2,7,8] 0 [9,3,4,5,6,0,1] 1 hK (by decide)
    · have hK := consK hK hw2
      exact win [2,8] 0 [9,3,4,5,6,0,1] 1 hK (by decide)
    · exact absurd (by decide) hN2
    · have hK := consK hK hw2
      obtain ⟨w7, hw7, hl7, hn7, hN7⟩ := ext hM 7 (by decide)
      interval_cases w7
      · have hK := consK hK hw7
        exact win [2,3,5,11,0,7] 4 [9,4,10,6,12,1,8] 5 hK (by decide)
      · exact absurd (by decide) hN7
      · have hK := consK hK hw7
        exact win [2,3,5,11,0,7] 0 [9,4,10,6,12,1,8] 5 hK (by decide)
      · have hK := consK hK hw7
        exact win [2,3,5,11,0,7] 1 [9,4,10,6,12,1,8] 5 hK (by decide)
      · have hK := consK hK hw7
        exact win [2,10,6,12,1] 0 [9,3,4,5,11,0,7] 2 hK (by decide)
      · have hK := consK hK hw7
        exact win [2,3,5,11,0,7] 2 [9,4,10,6,12,1,8] 5 hK (by decide)
      · have hK := consK hK hw7
        obtain ⟨w10, hw10, hl10, hn10, hN10⟩ := ext hM 10 (by decide)
        interval_cases w10
        · have hK := consK hK hw10
          exact win [2,10,0,7,8] 0 [9,3,4,5,6,12,1] 1 hK (by decide)
        · have hK := consK hK hw10
          exact win [2,3,5,6,0,7] 3 [9,4,10,1,8] 3 hK (by decide)
        · have hK := consK hK hw10
          exact win [2,10] 0 [9,3,4,5,6,0,1] 1 hK (by decide)
        · have hK := consK hK hw10
          obtain ⟨w9, hw9, hl9, hn9, hN9⟩ := ext hM 9 (by decide)
          interval_cases w9
          · have hK := consK hK hw9
            exact win [2,3,4,10] 1 [9,0,1,8] 2 hK (by decide)
          · have hK := consK hK hw9
            exact win [2,3,4,5,6,0,7] 4 [9,1,8] 1 hK (by decide)
          · have hK := consK hK hw9
            obtain ⟨w11, hw11, hl11, hn11, hN11⟩ := ext hM 11 (by decide)
            interval_cases w11
            · exact absurd (by decide) hN11
            · have hK := consK hK hw11
              exact win [2,3,5,11,1] 0 [9,4,10,6,0,7] 3 hK (by decide)
            · have hK := consK hK hw11
              exact win [2,3,5,11] 0 [9,4,10,6,0,1,8] 5 hK (by decide)
            · have hK := consK hK hw11
              exact win [2,3,5,11] 1 [9,4,10,6,0,1,8] 5 hK (by decide)
            · have hK := consK hK hw11
              exact win [2,10,6,0,1] 0 [9,3,4,5,11] 2 hK (by decide)
            · have hK := consK hK hw11
              exact win [2,3,5,11] 2 [9,4,10,6,0,1,8] 5 hK (by decide)
            · exact absurd (by decide) hN11
            · have hK := consK hK hw11
              obtain ⟨w0, hw0, hl0, hn0, hN0⟩ := ext hM 0 (by decide)
              interval_cases w0
              · exact absurd rfl hn0
              · exact absurd (by decide) hN0
              · have hK := consK hK hw0
                exact win [2,3,5,11,0] 0 [9,4,10,6,12,1,8] 5 hK (by decide)
              · have hK := consK hK hw0
                exact win [2,3,5,11,0] 1 [9,4,10,6,12,1,8] 5 hK (by decide)
              · have hK := consK hK hw0
                exact win [2,3,5,11,7,1] 0 [9,4,10,6,0] 1 hK (by decide)
              · have hK := consK hK hw0
                exact win [2,3,5,11,0] 2 [9,4,10,6,12,1,8] 5 hK (by decide)
              · have hK := consK hK hw0
                exact win [2,3,5,11,7,1] 0 [9,4,10,6,0] 3 hK (by decide)
              · exact absurd (by decide) hN0
              · have hK := consK hK hw0
                exact win [2,10,6,0,8] 0 [9,3,4,5,11,7,1] 1 hK (by decide)
              · have hK := consK hK hw0
                exact win [2,3,5,11,7,1] 0 [9,4,10,6,0] 0 hK (by decide)
              · have hK := consK hK hw0
                exact win [2,3,5,11,7,1] 0 [9,4,10,6,0] 2 hK (by decide)
              · have hK := consK hK hw0
                exact win [2,3,5,11,0] 3 [9,4,10,6,12,1,8] 5 hK (by decide)
              · have hK := consK hK hw0
                exact win [2,3,5,11,7,1] 0 [9,4,10,6,0,12] 4 hK (by decide)
            · have hK := consK hK hw11
              exact win [2,3,5,11,8,1] 0 [9,4,10,6,0,7] 3 hK (by decide)
            · have hK := consK hK hw11
              exact win [2,10,6,0,1] 0 [9,3,4,5,11] 0 hK (by decide)
            · have hK := consK hK hw11
              obtain ⟨w3, hw3, hl3, hn3, hN3⟩ := ext hM 3 (by decide)
              interval_cases w3
              · have hK := consK hK hw3
                exact win [2,3,0,1] 0 [9,4,5,11,10] 2 hK (by decide)
              · have hK := consK hK hw3
                exact win [2,3,1] 0 [9,4,5,6,0,7] 3 hK (by decide)
              · have hK := consK hK hw3
                exact win [2,3] 0 [9,4,5,6,0,1,8] 5 hK (by decide)
              · exact absurd rfl hn3
              · exact absurd (by decide) hN3
              · exact absurd (by decide) hN3
              · have hK := consK hK hw3
                exact win [2,3,6,0,1] 0 [9,4,5,11,10] 2 hK (by decide)
              · have hK := consK hK hw3
                exact win [2,3,7,1] 0 [9,4,5,11,10] 2 hK (by decide)
              · have hK := consK hK hw3
                exact win [2,3,8,1] 0 [9,4,5,6,0,7] 3 hK (by decide)
              · have hK := consK hK hw3
                exact win [2,10,5,6,0,1] 0 [9,3] 0 hK (by decide)
              · have hK := consK hK hw3
                exact win [2,3,10] 1 [9,4,5,6,0,1,8] 5 hK (by decide)
              · have hK := consK hK hw3
                exact win [2,3,11,10] 1 [9,4,5,6,0,1,8] 5 hK (by decide)
              · have hK := consK hK hw3
                exact win [2,3,12,0,1] 0 [9,4,5,11,10] 2 hK (by decide)
            · exact absurd rfl hn11
            · have hK := consK hK hw11
              exact win [2,3,5,11,12,1] 0 [9,4,10,6,0,7] 3 hK (by decide)
          · exact absurd (by decide) hN9
          · exact absurd (by decide) hN9
          · have hK := consK hK hw9
            exact win [2,3,4,10] 1 [9,5,6,0,1,8] 4 hK (by decide)
          · have hK := consK hK hw9
            exact win [2,3,4,10] 1 [9,6,0,1,8] 3 hK (by decide)
          · have hK := consK hK hw9
            exact win [2,3,4,10] 1 [9,7,1,8] 2 hK (by decide)
          · have hK := consK hK hw9
            exact win [2,3,4,5,6,0,7] 4 [9,8,1] 1 hK (by decide)
          · exact absurd rfl hn9
          · have hK := consK hK hw9
            obtain ⟨w11, hw11, hl11, hn11, hN11⟩ := ext hM 11 (by decide)
            interval_cases w11
            · exact absurd (by decide) hN11
            · have hK := consK hK hw11
              exact win [2,3,4,5,11,1] 0 [9,10,6,0,7] 2 hK (by decide)
            · have hK := consK hK hw11
              exact win [2,3,4,5,11] 0 [9,10,6,0,1,8] 4 hK (by decide)
            · have hK := consK hK hw11
              exact win [2,3,4,5,11] 1 [9,10,6,0,1,8] 4 hK (by decide)
            · have hK := consK hK hw11
              exact win [2,3,4,5,11] 2 [9,10,6,0,1,8] 4 hK (by decide)
            · have hK := consK hK hw11
              exact win [2,3,4,5,11] 3 [9,10,6,0,1,8] 4 hK (by decide)
            · exact absurd (by decide) hN11
            · have hK := consK hK hw11
              obtain ⟨w0, hw0, hl0, hn0, hN0⟩ := ext hM 0 (by decide)
              interval_cases w0
              · exact absurd rfl hn0
              · exact absurd (by decide) hN0
              · have hK := consK hK hw0
                exact win [2,3,4,5,11,0] 0 [9,10,6,12,1,8] 4 hK (by decide)
              · have hK := consK hK hw0
                exact win [2,3,4,5,11,0] 1 [9,10,6,12,1,8] 4 hK (by decide)
              · have hK := consK hK hw0
                exact win [2,3,4,5,11,0] 2 [9,10,6,12,1,8] 4 hK (by decide)
              · have hK := consK hK hw0
                exact win [2,3,4,5,11,0] 3 [9,10,6,12,1,8] 4 hK (by decide)
              · have hK := consK hK hw0
                exact win [2,3,4,5,11,7,1] 0 [9,10,6,0] 2 hK (by decide)
              · exact absurd (by decide) hN0
              · have hK := consK hK hw0
                exact win [2,10,6,0,8] 0 [9,3,4,5,11,7,1] 1 hK (by decide)
              · have hK := consK hK hw0
                exact win [2,3,4,5,11,7,1] 0 [9,10,6,0] 0 hK (by decide)
              · have hK := consK hK hw0
                exact win [2,3,4,5,11,7,1] 0 [9,10,6,0] 1 hK (by decide)
              · have hK := consK hK hw0
                exact win [2,3,4,5,11,0] 4 [9,10,6,12,1,8] 4 hK (by decide)
              · have hK := consK hK hw0
                exact win [2,3,4,5,11,7,1] 0 [9,10,6,0,12] 3 hK (by decide)
            · have hK := consK hK hw11
              exact win [2,3,4,5,11,8,1] 0 [9,10,6,0,7] 2 hK (by decide)
            · have hK := consK hK hw11
              exact win [2,10,6,0,1] 0 [9,3,4,5,11] 0 hK (by decide)
            · have hK := consK hK hw11
              obtain ⟨w3, hw3, hl3, hn3, hN3⟩ := ext hM 3 (by decide)
              interval_cases w3
              · have hK := consK hK hw3
                exact win [2,3,0,1] 0 [9,4,5,11,10] 2 hK (by decide)
              · have hK := consK hK hw3
                exact win [2,3,1] 0 [9,4,5,6,0,7] 3 hK (by decide)
              · have hK := consK hK hw3
                exact win [2,3] 0 [9,4,5,6,0,1,8] 5 hK (by decide)
              · exact absurd rfl hn3
              · exact absurd (by decide) hN3
              · exact absurd (by decide) hN3
              · have hK := consK hK hw3
                exact win [2,3,6,0,1] 0 [9,4,5,11,10] 2 hK (by decide)
              · have hK := consK hK hw3
                exact win [2,3,7,1] 0 [9,4,5,11,10] 2 hK (by decide)
              · have hK := consK hK hw3
                exact win [2,3,8,1] 0 [9,4,5,6,0,7] 3 hK (by decide)
              · have hK := consK hK hw3
                exact win [2,10,5,6,0,1] 0 [9,3] 0 hK (by decide)
              · have hK := consK hK hw3
                exact win [2,3,10] 1 [9,4,5,6,0,1,8] 5 hK (by decide)
              · have hK := consK hK hw3
                exact win [2,3,11,10] 1 [9,4,5,6,0,1,8] 5 hK (by decide)
              · have hK := consK hK hw3
                exact win [2,3,12,0,1] 0 [9,4,5,11,10] 2 hK (by decide)
            · exact absurd rfl hn11
            · have hK := consK hK hw11
              exact win [2,3,4,5,11,12,1] 0 [9,10,6,0,7] 2 hK (by decide)
          · have hK := consK hK hw9
            exact win [2,3,4,10] 1 [9,11,0,1,8] 3 hK (by decide)
          · have hK := consK hK hw9
            exact win [2,3,4,5,6,0,7] 4 [9,12,1,8] 2 hK (by decide)
        · have hK := consK hK hw10
          exact win [2,3,5,6,0,1] 0 [9,4,10] 1 hK (by decide)
        · exact absurd (by decide) hN10
        · exact absurd (by decide) hN10
        · have hK := consK hK hw10
          exact win [2,10,7,8] 0 [9,3,4,5,6,0,1] 1 hK (by decide)
        · have hK := consK hK hw10
          exact win [2,3,5,6,0,7] 3 [9,4,10,8,1] 3 hK (by decide)
        · have hK := consK hK hw10
          exact win [2,3,5,6,0,1] 0 [9,4,10] 0 hK (by decide)
        · exact absurd rfl hn10
        · have hK := consK hK hw10
          exact win [2,10,11,0,7,8] 0 [9,3,4,5,6,12,1] 1 hK (by decide)
        · have hK := consK hK hw10
          exact win [2,3,5,6,0,7] 3 [9,4,10,12,1,8] 4 hK (by decide)
      · exact absurd rfl hn7
      · exact absurd (by decide) hN7
      · have hK := consK hK hw7
        exact win [2,10,6,12,1] 0 [9,3,4,5,11,0,7] 0 hK (by decide)
      · have hK := consK hK hw7
        obtain ⟨w11, hw11, hl11, hn11, hN11⟩ := ext hM 11 (by decide)
        interval_cases w11
        · exact absurd (by decide) hN11
        · have hK := consK hK hw11
          exact win [2,3,5,11,1] 0 [9,4,10,6,0,7] 2 hK (by decide)
        · have hK := consK hK hw11
          exact win [2,3,5,11] 0 [9,4,10,6,0,1,8] 5 hK (by decide)
        · have hK := consK hK hw11
          exact win [2,3,5,11] 1 [9,4,10,6,0,1,8] 5 hK (by decide)
        · have hK := consK hK hw11
          exact win [2,10,6,0,1] 0 [9,3,4,5,11] 2 hK (by decide)
        · have hK := consK hK hw11
          exact win [2,3,5,11] 2 [9,4,10,6,0,1,8] 5 hK (by decide)
        · exact absurd (by decide) hN11
        · have hK := consK hK hw11
          obtain ⟨w0, hw0, hl0, hn0, hN0⟩ := ext hM 0 (by decide)
          interval_cases w0
          · exact absurd rfl hn0
          · exact absurd (by decide) hN0
          · have hK := consK hK hw0
            exact win [2,3,5,11,0] 0 [9,4,10,6,12,1,8] 5 hK (by decide)
          · have hK := consK hK hw0
            exact win [2,3,5,11,0] 1 [9,4,10,6,12,1,8] 5 hK (by decide)
          · have hK := consK hK hw0
            exact win [2,3,5,11,7,1] 0 [9,4,10,6,0] 1 hK (by decide)
          · have hK := consK hK hw0
            exact win [2,3,5,11,0] 2 [9,4,10,6,12,1,8] 5 hK (by decide)
          · have hK := consK hK hw0
            exact win [2,3,5,11,7,1] 0 [9,4,10,6,0] 3 hK (by decide)
          · exact absurd (by decide) hN0
          · have hK := consK hK hw0
            exact win [2,10,6,0,8] 0 [9,3,4,5,11,7,1] 1 hK (by decide)
          · have hK := consK hK hw0
            exact win [2,3,5,11,7,1] 0 [9,4,10,6,0] 0 hK (by decide)
          · have hK := consK hK hw0
            exact win [2,3,5,11,7,1] 0 [9,4,10,6,0] 2 hK (by decide)
          · have hK := consK hK hw0
            exact win [2,3,5,11,0] 3 [9,4,10,6,12,1,8] 5 hK (by decide)
          · have hK := consK hK hw0
            exact win [2,3,5,11,7,1] 0 [9,4,10,6,0,12] 4 hK (by decide)
        · have hK := consK hK hw11
          exact win [2,3,5,11,8,1] 0 [9,4,10,6,0,7] 2 hK (by decide)
        · have hK := consK hK hw11
          exact win [2,10,6,0,1] 0 [9,3,4,5,11] 0 hK (by decide)
        · have hK := consK hK hw11
          obtain ⟨w3, hw3, hl3, hn3, hN3⟩ := ext hM 3 (by decide)
          interval_cases w3
          · have hK := consK hK hw3
            exact win [2,3,0,1] 0 [9,4,5,11,10] 2 hK (by decide)
          · have hK := consK hK hw3
            exact win [2,3,1] 0 [9,4,5,6,0,7,10] 2 hK (by decide)
          · have hK := consK hK hw3
            exact win [2,3] 0 [9,4,5,6,0,1,8] 5 hK (by decide)
          · exact absurd rfl hn3
          · exact absurd (by decide) hN3
          · exact absurd (by decide) hN3
          · have hK := consK hK hw3
            exact win [2,3,6,0,1] 0 [9,4,5,11,10] 2 hK (by decide)
          · have hK := consK hK hw3
            exact win [2,3,7,1] 0 [9,4,5,11,10] 2 hK (by decide)
          · have hK := consK hK hw3
            exact win [2,3,8,1] 0 [9,4,5,6,0,7,10] 2 hK (by decide)
          · have hK := consK hK hw3
            exact win [2,10,5,6,0,1] 0 [9,3] 0 hK (by decide)
          · have hK := consK hK hw3
            obtain ⟨w4, hw4, hl4, hn4, hN4⟩ := ext hM 4 (by decide)
            interval_cases w4
            · have hK := consK hK hw4
              exact win [2,3,5,11,10] 2 [9,4,0,1,8] 3 hK (by decide)
            · have hK := consK hK hw4
              exact win [2,3,5,6,0,7,10] 2 [9,4,1,8] 2 hK (by decide)
            · have hK := consK hK hw4
              obtain ⟨w9, hw9, hl9, hn9, hN9⟩ := ext hM 9 (by decide)
              interval_cases w9
              · have hK := consK hK hw9
                exact win [2,3,4,5,11,10] 3 [9,0,1,8] 2 hK (by decide)
              · have hK := consK hK hw9
                exact win [2,3,4,5,6,0,7,10] 3 [9,1,8] 1 hK (by decide)
              · have hK := consK hK hw9
                obtain ⟨w10, hw10, hl10, hn10, hN10⟩ := ext hM 10 (by decide)
                interval_cases w10
                · have hK := consK hK hw10
                  exact win [2,3,5,6,12,1] 0 [9,4,10,0,7] 2 hK (by decide)
                · have hK := consK hK hw10
                  obtain ⟨w12, hw12, hl12, hn12, hN12⟩ := ext hM 12 (by decide)
                  interval_cases w12
                  · exact absurd (by decide) hN12
                  · exact absurd (by decide) hN12
                  · have hK := consK hK hw12
                    exact win [2,3,5,6,12] 0 [9,4,10,1,8] 3 hK (by decide)
                  · have hK := consK hK hw12
                    exact win [2,3,5,6,12] 1 [9,4,10,1,8] 3 hK (by decide)
                  · have hK := consK hK hw12
                    exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 1 hK (by decide)
                  · have hK := consK hK hw12
                    exact win [2,3,5,6,12] 2 [9,4,10,1,8] 3 hK (by decide)
                  · have hK := consK hK hw12
                    exact win [2,3,5,6,12] 3 [9,4,10,1,8] 3 hK (by decide)
                  · have hK := consK hK hw12
                    exact win [2,3,5,11,0,1] 0 [9,4,10,6,12,7] 2 hK (by decide)
                  · have hK := consK hK hw12
                    exact win [2,10,6,12,8] 0 [9,3,4,5,11,0,1] 1 hK (by decide)
                  · have hK := consK hK hw12
                    exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 0 hK (by decide)
                  · have hK := consK hK hw12
                    exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 2 hK (by decide)
                  · have hK := consK hK hw12
                    exact win [2,3,5,6,12,11] 3 [9,4,10,1,8] 3 hK (by decide)
                  · exact absurd rfl hn12
                · have hK := consK hK hw10
                  exact win [2,3,10] 0 [9,4,5,6,0,1,8] 5 hK (by decide)
                · have hK := consK hK hw10
                  exact win [2,3,10] 1 [9,4,5,6,0,1,8] 5 hK (by decide)
                · have hK := consK hK hw10
                  exact win [2,3,5,6,0,1] 0 [9,4,10] 1 hK (by decide)
                · exact absurd (by decide) hN10
                · exact absurd (by decide) hN10
                · have hK := consK hK hw10
                  exact win [2,3,5,6,0,1] 0 [9,4,10,7] 2 hK (by decide)
                · have hK := consK hK hw10
                  exact win [2,10,8] 0 [9,3,4,5,6,0,1] 1 hK (by decide)
                · have hK := consK hK hw10
                  exact win [2,3,5,6,0,1] 0 [9,4,10] 0 hK (by decide)
                · exact absurd rfl hn10
                · have hK := consK hK hw10
                  exact win [2,3,5,6,0,1] 0 [9,4,10,11] 2 hK (by decide)
                · have hK := consK hK hw10
                  obtain ⟨w6, hw6, hl6, hn6, hN6⟩ := ext hM 6 (by decide)
                  interval_cases w6
                  · exact absurd (by decide) hN6
                  · have hK := consK hK hw6
                    exact win [2,3,5,6,1] 0 [9,4,10,12,0,7] 2 hK (by decide)
                  · have hK := consK hK hw6
                    exact win [2,3,5,6] 0 [9,4,10,12,0,1,8] 5 hK (by decide)
                  · have hK := consK hK hw6
                    exact win [2,3,5,6] 1 [9,4,10,12,0,1,8] 5 hK (by decide)
                  · have hK := consK hK hw6
                    exact win [2,3,5,11,0,1] 0 [9,4,10,6] 1 hK (by decide)
                  · have hK := consK hK hw6
                    exact win [2,3,5,6] 2 [9,4,10,12,0,1,8] 5 hK (by decide)
                  · exact absurd rfl hn6
                  · have hK := consK hK hw6
                    exact win [2,3,5,11,0,1] 0 [9,4,10,6,7] 2 hK (by decide)
                  · have hK := consK hK hw6
                    exact win [2,3,5,6,8,1] 0 [9,4,10,12,0,7] 2 hK (by decide)
                  · have hK := consK hK hw6
                    exact win [2,3,5,11,0,1] 0 [9,4,10,6] 0 hK (by decide)
                  · have hK := consK hK hw6
                    exact win [2,3,5,11,0,1] 0 [9,4,10,6] 2 hK (by decide)
                  · have hK := consK hK hw6
                    exact win [2,3,5,6,11] 3 [9,4,10,12,0,1,8] 5 hK (by decide)
                  · exact absurd (by decide) hN6
              · exact absurd (by decide) hN9
              · exact absurd (by decide) hN9
              · have hK := consK hK hw9
                exact win [2,3,4] 0 [9,5,6,0,1,8] 4 hK (by decide)
              · have hK := consK hK hw9
                exact win [2,3,4,5,11,0,7,10] 3 [9,6,12,1,8] 3 hK (by decide)
              · have hK := consK hK hw9
                exact win [2,3,4,5,11,10] 3 [9,7,1,8] 2 hK (by decide)
              · have hK := consK hK hw9
                exact win [2,3,4,5,6,0,7,10] 3 [9,8,1] 1 hK (by decide)
              · exact absurd rfl hn9
              · have hK := consK hK hw9
                exact win [2,3,4] 0 [9,10,5,6,0,1,8] 5 hK (by decide)
              · have hK := consK hK hw9
                exact win [2,3,4] 0 [9,11,0,1,8] 3 hK (by decide)
              · have hK := consK hK hw9
                exact win [2,3,4,5,6,0,7,10] 3 [9,12,1,8] 2 hK (by decide)
            · have hK := consK hK hw4
              exact win [2,10,5,6,0,1] 0 [9,3,4] 1 hK (by decide)
            · exact absurd rfl hn4
            · exact absurd (by decide) hN4
            · have hK := consK hK hw4
              exact win [2,3,5,11,0,7,10] 2 [9,4,6,12,1,8] 4 hK (by decide)
            · have hK := consK hK hw4
              exact win [2,3,5,11,10] 2 [9,4,7,1,8] 3 hK (by decide)
            · have hK := consK hK hw4
              exact win [2,3,5,6,0,7,10] 2 [9,4,8,1] 2 hK (by decide)
            · have hK := consK hK hw4
              exact win [2,3,5,6,0,1] 0 [9,4] 0 hK (by decide)
            · exact absurd (by decide) hN4
            · have hK := consK hK hw4
              obtain ⟨w5, hw5, hl5, hn5, hN5⟩ := ext hM 5 (by decide)
              interval_cases w5
              · have hK := consK hK hw5
                exact win [2,3,5,0,7,10] 2 [9,4,11,6,12,1,8] 5 hK (by decide)
              · have hK := consK hK hw5
                exact win [2,3,5,1] 0 [9,4,10,6,0,7] 2 hK (by decide)
              · have hK := consK hK hw5
                exact win [2,3,5] 0 [9,4,10,6,0,1,8] 5 hK (by decide)
              · have hK := consK hK hw5
                exact win [2,3,5] 1 [9,4,10,6,0,1,8] 5 hK (by decide)
              · have hK := consK hK hw5
                exact win [2,3,10,6,0,1] 0 [9,4,5] 1 hK (by decide)
              · exact absurd rfl hn5
              · exact absurd (by decide) hN5
              · have hK := consK hK hw5
                exact win [2,3,5,7,10] 2 [9,4,11,0,1,8] 4 hK (by decide)
              · have hK := consK hK hw5
                exact win [2,3,5,8,1] 0 [9,4,10,6,0,7] 2 hK (by decide)
              · have hK := consK hK hw5
                exact win [2,3,10,6,0,1] 0 [9,4,5] 0 hK (by decide)
              · have hK := consK hK hw5
                exact win [2,3,5,10] 2 [9,4,11,0,1,8] 4 hK (by decide)
              · exact absurd (by decide) hN5
              · have hK := consK hK hw5
                exact win [2,3,5,12,1] 0 [9,4,10,6,0,7] 2 hK (by decide)
            · have hK := consK hK hw4
              exact win [2,3,5,6,0,7,10] 2 [9,4,12,1,8] 3 hK (by decide)
          · have hK := consK hK hw3
            obtain ⟨w5, hw5, hl5, hn5, hN5⟩ := ext hM 5 (by decide)
            interval_cases w5
            · have hK := consK hK hw5
              exact win [2,3,11,6,12,1] 0 [9,4,5,0,7,10] 2 hK (by decide)
            · have hK := consK hK hw5
              exact win [2,3,5,1] 0 [9,4,10,6,0,7] 2 hK (by decide)
            · have hK := consK hK hw5
              exact win [2,3,5] 0 [9,4,10,6,0,1,8] 5 hK (by decide)
            · have hK := consK hK hw5
              exact win [2,3,5] 1 [9,4,10,6,0,1,8] 5 hK (by decide)
            · have hK := consK hK hw5
              exact win [2,3,11,0,1] 0 [9,4,5] 1 hK (by decide)
            · exact absurd rfl hn5
            · exact absurd (by decide) hN5
            · have hK := consK hK hw5
              exact win [2,3,11,0,1] 0 [9,4,5,7,10] 2 hK (by decide)
            · have hK := consK hK hw5
              exact win [2,3,5,8,1] 0 [9,4,10,6,0,7] 2 hK (by decide)
            · have hK := consK hK hw5
              exact win [2,3,11,0,1] 0 [9,4,5] 0 hK (by decide)
            · have hK := consK hK hw5
              exact win [2,3,11,0,1] 0 [9,4,5,10] 2 hK (by decide)
            · exact absurd (by decide) hN5
            · have hK := consK hK hw5
              exact win [2,3,5,12,1] 0 [9,4,10,6,0,7] 2 hK (by decide)
          · have hK := consK hK hw3
            exact win [2,3,12,0,1] 0 [9,4,5,11,10] 2 hK (by decide)
        · exact absurd rfl hn11
        · have hK := consK hK hw11
          exact win [2,3,5,11,12,1] 0 [9,4,10,6,0,7] 2 hK (by decide)
      · have hK := consK hK hw7
        exact win [2,3,5,11,0,7] 3 [9,4,10,6,12,1,8] 5 hK (by decide)
      · have hK := consK hK hw7
        obtain ⟨w10, hw10, hl10, hn10, hN10⟩ := ext hM 10 (by decide)
        interval_cases w10
        · have hK := consK hK hw10
          exact win [2,10,0,7,8] 0 [9,3,4,5,6,12,1] 1 hK (by decide)
        · have hK := consK hK hw10
          exact win [2,3,5,6,0,7,12] 4 [9,4,10,1,8] 3 hK (by decide)
        · have hK := consK hK hw10
          exact win [2,10] 0 [9,3,4,5,6,0,1] 1 hK (by decide)
        · have hK := consK hK hw10
          obtain ⟨w9, hw9, hl9, hn9, hN9⟩ := ext hM 9 (by decide)
          interval_cases w9
          · have hK := consK hK hw9
            exact win [2,3,4,10] 1 [9,0,1,8] 2 hK (by decide)
          · have hK := consK hK hw9
            exact win [2,3,4,5,6,0,7,12] 5 [9,1,8] 1 hK (by decide)
          · have hK := consK hK hw9
            obtain ⟨w11, hw11, hl11, hn11, hN11⟩ := ext hM 11 (by decide)
            interval_cases w11
            · exact absurd (by decide) hN11
            · have hK := consK hK hw11
              exact win [2,3,5,11,1] 0 [9,4,10,6,0,7,12] 4 hK (by decide)
            · have hK := consK hK hw11
              exact win [2,3,5,11] 0 [9,4,10,6,0,1,8] 5 hK (by decide)
            · have hK := consK hK hw11
              exact win [2,3,5,11] 1 [9,4,10,6,0,1,8] 5 hK (by decide)
            · have hK := consK hK hw11
              exact win [2,10,6,0,1] 0 [9,3,4,5,11] 2 hK (by decide)
            · have hK := consK hK hw11
              exact win [2,3,5,11] 2 [9,4,10,6,0,1,8] 5 hK (by decide)
            · exact absurd (by decide) hN11
            · have hK := consK hK hw11
              obtain ⟨w0, hw0, hl0, hn0, hN0⟩ := ext hM 0 (by decide)
              interval_cases w0
              · exact absurd rfl hn0
              · exact absurd (by decide) hN0
              · have hK := consK hK hw0
                exact win [2,3,5,11,0] 0 [9,4,10,6,12,1,8] 5 hK (by decide)
              · have hK := consK hK hw0
                exact win [2,3,5,11,0] 1 [9,4,10,6,12,1,8] 5 hK (by decide)
              · have hK := consK hK hw0
                exact win [2,3,5,11,7,1] 0 [9,4,10,6,0] 1 hK (by decide)
              · have hK := consK hK hw0
                exact win [2,3,5,11,0] 2 [9,4,10,6,12,1,8] 5 hK (by decide)
              · have hK := consK hK hw0
                exact win [2,3,5,11,7,1] 0 [9,4,10,6,0] 3 hK (by decide)
              · exact absurd (by decide) hN0
              · have hK := consK hK hw0
                exact win [2,10,6,0,8] 0 [9,3,4,5,11,7,1] 1 hK (by decide)
              · have hK := consK hK hw0
                exact win [2,3,5,11,7,1] 0 [9,4,10,6,0] 0 hK (by decide)
              · have hK := consK hK hw0
                exact win [2,3,5,11,7,1] 0 [9,4,10,6,0] 2 hK (by decide)
              · have hK := consK hK hw0
                exact win [2,3,5,11,0] 3 [9,4,10,6,12,1,8] 5 hK (by decide)
              · have hK := consK hK hw0
                exact win [2,3,5,11,7,1] 0 [9,4,10,6,0,12] 4 hK (by decide)
            · have hK := consK hK hw11
              exact win [2,3,5,11,8,1] 0 [9,4,10,6,0,7,12] 4 hK (by decide)
            · have hK := consK hK hw11
              exact win [2,10,6,0,1] 0 [9,3,4,5,11] 0 hK (by decide)
            · have hK := consK hK hw11
              obtain ⟨w3, hw3, hl3, hn3, hN3⟩ := ext hM 3 (by decide)
              interval_cases w3
              · have hK := consK hK hw3
                exact win [2,3,0,1] 0 [9,4,5,11,10] 2 hK (by decide)
              · have hK := consK hK hw3
                exact win [2,3,1] 0 [9,4,5,6,0,7,12] 4 hK (by decide)
              · have hK := consK hK hw3
                exact win [2,3] 0 [9,4,5,6,0,1,8] 5 hK (by decide)
              · exact absurd rfl hn3
              · exact absurd (by decide) hN3
              · exact absurd (by decide) hN3
              · have hK := consK hK hw3
                exact win [2,3,6,0,1] 0 [9,4,5,11,10] 2 hK (by decide)
              · have hK := consK hK hw3
                exact win [2,3,7,1] 0 [9,4,5,11,10] 2 hK (by decide)
              · have hK := consK hK hw3
                exact win [2,3,8,1] 0 [9,4,5,6,0,7,12] 4 hK (by decide)
              · have hK := consK hK hw3
                exact win [2,10,5,6,0,1] 0 [9,3] 0 hK (by decide)
              · have hK := consK hK hw3
                exact win [2,3,10] 1 [9,4,5,6,0,1,8] 5 hK (by decide)
              · have hK := consK hK hw3
                exact win [2,3,11,10] 1 [9,4,5,6,0,1,8] 5 hK (by decide)
              · have hK := consK hK hw3
                exact win [2,3,12,0,1] 0 [9,4,5,11,10] 2 hK (by decide)
            · exact absurd rfl hn11
            · have hK := consK hK hw11
              exact win [2,10,6,0,7,8] 0 [9,3,4,5,11,12,1] 1 hK (by decide)
          · exact absurd (by decide) hN9
          · exact absurd (by decide) hN9
          · have hK := consK hK hw9
            exact win [2,3,4,10] 1 [9,5,6,0,1,8] 4 hK (by decide)
          · have hK := consK hK hw9
            exact win [2,3,4,10] 1 [9,6,0,1,8] 3 hK (by decide)
          · have hK := consK hK hw9
            exact win [2,3,4,10] 1 [9,7,1,8] 2 hK (by decide)
          · have hK := consK hK hw9
            exact win [2,3,4,5,6,0,7,12] 5 [9,8,1] 1 hK (by decide)
          · exact absurd rfl hn9
          · have hK := consK hK hw9
            obtain ⟨w11, hw11, hl11, hn11, hN11⟩ := ext hM 11 (by decide)
            interval_cases w11
            · exact absurd (by decide) hN11
            · have hK := consK hK hw11
              exact win [2,3,4,5,11,1] 0 [9,10,6,0,7,12] 3 hK (by decide)
            · have hK := consK hK hw11
              exact win [2,3,4,5,11] 0 [9,10,6,0,1,8] 4 hK (by decide)
            · have hK := consK hK hw11
              exact win [2,3,4,5,11] 1 [9,10,6,0,1,8] 4 hK (by decide)
            · have hK := consK hK hw11
              exact win [2,3,4,5,11] 2 [9,10,6,0,1,8] 4 hK (by decide)
            · have hK := consK hK hw11
              exact win [2,3,4,5,11] 3 [9,10,6,0,1,8] 4 hK (by decide)
            · exact absurd (by decide) hN11
            · have hK := consK hK hw11
              obtain ⟨w0, hw0, hl0, hn0, hN0⟩ := ext hM 0 (by decide)
              interval_cases w0
              · exact absurd rfl hn0
              · exact absurd (by decide) hN0
              · have hK := consK hK hw0
                exact win [2,3,4,5,11,0] 0 [9,10,6,12,1,8] 4 hK (by decide)
              · have hK := consK hK hw0
                exact win [2,3,4,5,11,0] 1 [9,10,6,12,1,8] 4 hK (by decide)
              · have hK := consK hK hw0
                exact win [2,3,4,5,11,0] 2 [9,10,6,12,1,8] 4 hK (by decide)
              · have hK := consK hK hw0
                exact win [2,3,4,5,11,0] 3 [9,10,6,12,1,8] 4 hK (by decide)
              · have hK := consK hK hw0
                exact win [2,3,4,5,11,7,1] 0 [9,10,6,0] 2 hK (by decide)
              · exact absurd (by decide) hN0
              · have hK := consK hK hw0
                exact win [2,10,6,0,8] 0 [9,3,4,5,11,7,1] 1 hK (by decide)
              · have hK := consK hK hw0
                exact win [2,3,4,5,11,7,1] 0 [9,10,6,0] 0 hK (by decide)
              · have hK := consK hK hw0
                exact win [2,3,4,5,11,7,1] 0 [9,10,6,0] 1 hK (by decide)
              · have hK := consK hK hw0
                exact win [2,3,4,5,11,0] 4 [9,10,6,12,1,8] 4 hK (by decide)
              · have hK := consK hK hw0
                exact win [2,3,4,5,11,7,1] 0 [9,10,6,0,12] 3 hK (by decide)
            · have hK := consK hK hw11
              exact win [2,3,4,5,11,8,1] 0 [9,10,6,0,7,12] 3 hK (by decide)
            · have hK := consK hK hw11
              exact win [2,10,6,0,1] 0 [9,3,4,5,11] 0 hK (by decide)
            · have hK := consK hK hw11
              obtain ⟨w3, hw3, hl3, hn3, hN3⟩ := ext hM 3 (by decide)
              interval_cases w3
              · have hK := consK hK hw3
                exact win [2,3,0,1] 0 [9,4,5,11,10] 2 hK (by decide)
              · have hK := consK hK hw3
                exact win [2,3,1] 0 [9,4,5,6,0,7,12] 4 hK (by decide)
              · have hK := consK hK hw3
                exact win [2,3] 0 [9,4,5,6,0,1,8] 5 hK (by decide)
              · exact absurd rfl hn3
              · exact absurd (by decide) hN3
              · exact absurd (by decide) hN3
              · have hK := consK hK hw3
                exact win [2,3,6,0,1] 0 [9,4,5,11,10] 2 hK (by decide)
              · have hK := consK hK hw3
                exact win [2,3,7,1] 0 [9,4,5,11,10] 2 hK (by decide)
              · have hK := consK hK hw3
                exact win [2,3,8,1] 0 [9,4,5,6,0,7,12] 4 hK (by decide)
              · have hK := consK hK hw3
                exact win [2,10,5,6,0,1] 0 [9,3] 0 hK (by decide)
              · have hK := consK hK hw3
                exact win [2,3,10] 1 [9,4,5,6,0,1,8] 5 hK (by decide)
              · have hK := consK hK hw3
                exact win [2,3,11,10] 1 [9,4,5,6,0,1,8] 5 hK (by decide)
              · have hK := consK hK hw3
                exact win [2,3,12,0,1] 0 [9,4,5,11,10] 2 hK (by decide)
            · exact absurd rfl hn11
            · have hK := consK hK hw11
              exact win [2,10,6,0,7,8] 0 [9,3,4,5,11,12,1] 1 hK (by decide)
          · have hK := consK hK hw9
            exact win [2,3,4,10] 1 [9,11,0,1,8] 3 hK (by decide)
          · have hK := consK hK hw9
            exact win [2,3,4,10] 1 [9,12,0,1,8] 3 hK (by decide)
        · have hK := consK hK hw10
          exact win [2,3,5,6,0,1] 0 [9,4,10] 1 hK (by decide)
        · exact absurd (by decide) hN10
        · exact absurd (by decide) hN10
        · have hK := consK hK hw10
          exact win [2,10,7,8] 0 [9,3,4,5,6,0,1] 1 hK (by decide)
        · have hK := consK hK hw10
          exact win [2,3,5,6,0,7,12] 4 [9,4,10,8,1] 3 hK (by decide)
        · have hK := consK hK hw10
          exact win [2,3,5,6,0,1] 0 [9,4,10] 0 hK (by decide)
        · exact absurd rfl hn10
        · have hK := consK hK hw10
          exact win [2,10,11,0,7,8] 0 [9,3,4,5,6,12,1] 1 hK (by decide)
        · have hK := consK hK hw10
          obtain ⟨w6, hw6, hl6, hn6, hN6⟩ := ext hM 6 (by decide)
          interval_cases w6
          · exact absurd (by decide) hN6
          · have hK := consK hK hw6
            exact win [2,3,5,6,1] 0 [9,4,10,12,0,7] 3 hK (by decide)
          · have hK := consK hK hw6
            exact win [2,3,5,6] 0 [9,4,10,12,0,1,8] 5 hK (by decide)
          · have hK := consK hK hw6
            exact win [2,3,5,6] 1 [9,4,10,12,0,1,8] 5 hK (by decide)
          · have hK := consK hK hw6
            exact win [2,3,5,11,0,1] 0 [9,4,10,6] 1 hK (by decide)
          · have hK := consK hK hw6
            exact win [2,3,5,6] 2 [9,4,10,12,0,1,8] 5 hK (by decide)
          · exact absurd rfl hn6
          · have hK := consK hK hw6
            exact win [2,10,6,7,8] 0 [9,3,4,5,11,0,1] 1 hK (by decide)
          · have hK := consK hK hw6
            exact win [2,3,5,6,8,1] 0 [9,4,10,12,0,7] 3 hK (by decide)
          · have hK := consK hK hw6
            exact win [2,3,5,11,0,1] 0 [9,4,10,6] 0 hK (by decide)
          · have hK := consK hK hw6
            exact win [2,3,5,11,0,1] 0 [9,4,10,6] 2 hK (by decide)
          · have hK := consK hK hw6
            exact win [2,3,5,6,11] 3 [9,4,10,12,0,1,8] 5 hK (by decide)
          · exact absurd (by decide) hN6
    · have hK := consK hK hw2
      exact win [2,11,0,7,8] 0 [9,3,4,5,6,12,1] 1 hK (by decide)
    · have hK := consK hK hw2
      obtain ⟨w7, hw7, hl7, hn7, hN7⟩ := ext hM 7 (by decide)
      interval_cases w7
      · have hK := consK hK hw7
        exact win [2,3,5,11,0,7] 4 [9,4,10,6,12,1,8] 5 hK (by decide)
      · exact absurd (by decide) hN7
      · have hK := consK hK hw7
        exact win [2,3,5,11,0,7] 0 [9,4,10,6,12,1,8] 5 hK (by decide)
      · have hK := consK hK hw7
        exact win [2,3,5,11,0,7] 1 [9,4,10,6,12,1,8] 5 hK (by decide)
      · have hK := consK hK hw7
        exact win [2,12,1] 0 [9,3,4,5,6,0,7] 2 hK (by decide)
      · have hK := consK hK hw7
        exact win [2,3,5,11,0,7] 2 [9,4,10,6,12,1,8] 5 hK (by decide)
      · have hK := consK hK hw7
        exact win [2,12,1] 0 [9,3,4,5,6,0,7] 4 hK (by decide)
      · exact absurd rfl hn7
      · exact absurd (by decide) hN7
      · have hK := consK hK hw7
        exact win [2,12,1] 0 [9,3,4,5,6,0,7] 0 hK (by decide)
      · have hK := consK hK hw7
        exact win [2,12,1] 0 [9,3,4,5,6,0,7,10] 3 hK (by decide)
      · have hK := consK hK hw7
        exact win [2,3,5,11,0,7] 3 [9,4,10,6,12,1,8] 5 hK (by decide)
      · have hK := consK hK hw7
        obtain ⟨w8, hw8, hl8, hn8, hN8⟩ := ext hM 8 (by decide)
        interval_cases w8
        · have hK := consK hK hw8
          exact win [2,12,1] 0 [9,3,4,5,6,0,7,8] 5 hK (by decide)
        · exact absurd (by decide) hN8
        · exact absurd (by decide) hN8
        · have hK := consK hK hw8
          exact win [2,12,1] 0 [9,3,4,5,6,0,7,8] 1 hK (by decide)
        · have hK := consK hK hw8
          exact win [2,12,1] 0 [9,3,4,5,6,0,7,8] 2 hK (by decide)
        · have hK := consK hK hw8
          exact win [2,12,1] 0 [9,3,4,5,6,0,7,8] 3 hK (by decide)
        · have hK := consK hK hw8
          exact win [2,12,1] 0 [9,3,4,5,6,0,7,8] 4 hK (by decide)
        · have hK := consK hK hw8
          exact win [2,12,1] 0 [9,3,4,5,6,0,7,8] 6 hK (by decide)
        · exact absurd rfl hn8
        · have hK := consK hK hw8
          exact win [2,12,1] 0 [9,3,4,5,6,0,7,8] 0 hK (by decide)
        · have hK := consK hK hw8
          exact win [2,12,1] 0 [9,3,4,5,6,0,7,8,10] 3 hK (by decide)
        · have hK := consK hK hw8
          exact win [2,12,1] 0 [9,3,4,5,6,0,7,8,11] 5 hK (by decide)
        · have hK := consK hK hw8
          obtain ⟨w0, hw0, hl0, hn0, hN0⟩ := ext hM 0 (by decide)
          interval_cases w0
          · exact absurd rfl hn0
          · exact absurd (by decide) hN0
          · have hK := consK hK hw0
            exact win [2,3,5,11,0] 0 [9,4,10,6,12,1,8] 5 hK (by decide)
          · have hK := consK hK hw0
            exact win [2,3,5,11,0] 1 [9,4,10,6,12,1,8] 5 hK (by decide)
          · have hK := consK hK hw0
            exact win [2,12,1] 0 [9,3,4,5,6,0] 2 hK (by decide)
          · have hK := consK hK hw0
            exact win [2,3,5,11,0] 2 [9,4,10,6,12,1,8] 5 hK (by decide)
          · have hK := consK hK hw0
            exact win [2,12,1] 0 [9,3,4,5,6,0] 4 hK (by decide)
          · exact absurd (by decide) hN0
          · have hK := consK hK hw0
            obtain ⟨w6, hw6, hl6, hn6, hN6⟩ := ext hM 6 (by decide)
            interval_cases w6
            · exact absurd (by decide) hN6
            · have hK := consK hK hw6
              exact win [2,3,5,11,0,7,12] 4 [9,4,10,6,1,8] 4 hK (by decide)
            · have hK := consK hK hw6
              obtain ⟨w10, hw10, hl10, hn10, hN10⟩ := ext hM 10 (by decide)
              interval_cases w10
              · have hK := consK hK hw10
                exact win [2,3,5,6] 0 [9,4,10,0,1,8] 4 hK (by decide)
              · have hK := consK hK hw10
                exact win [2,3,5,6,0,7,12] 4 [9,4,10,1,8] 3 hK (by decide)
              · have hK := consK hK hw10
                obtain ⟨w11, hw11, hl11, hn11, hN11⟩ := ext hM 11 (by decide)
                interval_cases w11
                · exact absurd (by decide) hN11
                · have hK := consK hK hw11
                  exact win [2,3,5,11,1] 0 [9,4,10,6,0,7,8,12] 4 hK (by decide)
                · have hK := consK hK hw11
                  exact win [2,3,5,11] 0 [9,4,10,6,0,1,8] 5 hK (by decide)
                · have hK := consK hK hw11
                  exact win [2,3,5,11] 1 [9,4,10,6,0,1,8] 5 hK (by decide)
                · have hK := consK hK hw11
                  exact win [2,12,0,1] 0 [9,3,4,5,11] 2 hK (by decide)
                · have hK := consK hK hw11
                  exact win [2,3,5,11] 2 [9,4,10,6,0,1,8] 5 hK (by decide)
                · exact absurd (by decide) hN11
                · have hK := consK hK hw11
                  exact win [2,3,5,11,7,1] 0 [9,4,10,6,0,8,12] 4 hK (by decide)
                · have hK := consK hK hw11
                  exact win [2,3,5,11,8,1] 0 [9,4,10,6,0,7,12] 4 hK (by decide)
                · have hK := consK hK hw11
                  exact win [2,12,0,1] 0 [9,3,4,5,11] 0 hK (by decide)
                · have hK := consK hK hw11
                  exact win [2,12,0,1] 0 [9,3,4,5,11,10] 3 hK (by decide)
                · exact absurd rfl hn11
                · have hK := consK hK hw11
                  obtain ⟨w12, hw12, hl12, hn12, hN12⟩ := ext hM 12 (by decide)
                  interval_cases w12
                  · exact absurd (by decide) hN12
                  · exact absurd (by decide) hN12
                  · have hK := consK hK hw12
                    exact win [2,3,5,11,12] 0 [9,4,10,6,0,1,8] 5 hK (by decide)
                  · have hK := consK hK hw12
                    exact win [2,3,5,11,12] 1 [9,4,10,6,0,1,8] 5 hK (by decide)
                  · have hK := consK hK hw12
                    exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 1 hK (by decide)
                  · have hK := consK hK hw12
                    exact win [2,3,5,11,12] 2 [9,4,10,6,0,1,8] 5 hK (by decide)
                  · have hK := consK hK hw12
                    exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 3 hK (by decide)
                  · have hK := consK hK hw12
                    exact win [2,3,5,11,0,1] 0 [9,4,10,6,12,7,8] 4 hK (by decide)
                  · have hK := consK hK hw12
                    exact win [2,3,5,11,0,1] 0 [9,4,10,6,12,8] 4 hK (by decide)
                  · have hK := consK hK hw12
                    exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 0 hK (by decide)
                  · have hK := consK hK hw12
                    exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 2 hK (by decide)
                  · have hK := consK hK hw12
                    exact win [2,3,5,11,12] 3 [9,4,10,6,0,1,8] 5 hK (by decide)
                  · exact absurd rfl hn12
              · have hK := consK hK hw10
                exact win [2,12,0,1] 0 [9,3,4,10] 1 hK (by decide)
              · have hK := consK hK hw10
                exact win [2,3,5,6,0,1] 0 [9,4,10] 1 hK (by decide)
              · exact absurd (by decide) hN10
              · exact absurd (by decide) hN10
              · have hK := consK hK hw10
                exact win [2,3,5,6] 0 [9,4,10,7,1,8] 4 hK (by decide)
              · have hK := consK hK hw10
                exact win [2,3,5,6,0,7,12] 4 [9,4,10,8,1] 3 hK (by decide)
              · have hK := consK hK hw10
                exact win [2,3,5,6,0,1] 0 [9,4,10] 0 hK (by decide)
              · exact absurd rfl hn10
              · have hK := consK hK hw10
                exact win [2,3,5,6] 0 [9,4,10,11,0,1,8] 5 hK (by decide)
              · have hK := consK hK hw10
                exact win [2,3,5,6] 0 [9,4,10,12,0,1,8] 5 hK (by decide)
            · have hK := consK hK hw6
              exact win [2,12,0,1] 0 [9,3,4,5,6] 1 hK (by decide)
            · have hK := consK hK hw6
              exact win [2,3,5,11,0,1] 0 [9,4,10,6] 1 hK (by decide)
            · have hK := consK hK hw6
              exact win [2,12,0,1] 0 [9,3,4,5,6] 3 hK (by decide)
            · exact absurd rfl hn6
            · have hK := consK hK hw6
              exact win [2,12,0,8] 0 [9,3,4,5,6,7,1] 1 hK (by decide)
            · have hK := consK hK hw6
              exact win [2,3,5,11,0,7,12] 4 [9,4,10,6,8,1] 4 hK (by decide)
            · have hK := consK hK hw6
              exact win [2,3,5,11,0,1] 0 [9,4,10,6] 0 hK (by decide)
            · have hK := consK hK hw6
              exact win [2,3,5,11,0,1] 0 [9,4,10,6] 2 hK (by decide)
            · have hK := consK hK hw6
              exact win [2,12,0,1] 0 [9,3,4,5,6,11] 4 hK (by decide)
            · exact absurd (by decide) hN6
          · have hK := consK hK hw0
            exact win [2,12,1] 0 [9,3,4,5,6,0] 0 hK (by decide)
          · have hK := consK hK hw0
            exact win [2,12,1] 0 [9,3,4,5,6,0,10] 3 hK (by decide)
          · have hK := consK hK hw0
            exact win [2,3,5,11,0] 3 [9,4,10,6,12,1,8] 5 hK (by decide)
          · have hK := consK hK hw0
            obtain ⟨w6, hw6, hl6, hn6, hN6⟩ := ext hM 6 (by decide)
            interval_cases w6
            · exact absurd (by decide) hN6
            · have hK := consK hK hw6
              exact win [2,3,5,11,0,7,12] 4 [9,4,10,6,1,8] 4 hK (by decide)
            · have hK := consK hK hw6
              obtain ⟨w10, hw10, hl10, hn10, hN10⟩ := ext hM 10 (by decide)
              interval_cases w10
              · have hK := consK hK hw10
                exact win [2,3,5,6] 0 [9,4,10,0,1,8] 4 hK (by decide)
              · have hK := consK hK hw10
                exact win [2,3,5,6,0,7,12] 4 [9,4,10,1,8] 3 hK (by decide)
              · have hK := consK hK hw10
                obtain ⟨w11, hw11, hl11, hn11, hN11⟩ := ext hM 11 (by decide)
                interval_cases w11
                · exact absurd (by decide) hN11
                · have hK := consK hK hw11
                  exact win [2,3,5,11,1] 0 [9,4,10,6,0,7,8,12] 4 hK (by decide)
                · have hK := consK hK hw11
                  exact win [2,3,5,11] 0 [9,4,10,6,0,1,8] 5 hK (by decide)
                · have hK := consK hK hw11
                  exact win [2,3,5,11] 1 [9,4,10,6,0,1,8] 5 hK (by decide)
                · have hK := consK hK hw11
                  exact win [2,12,0,1] 0 [9,3,4,5,11] 2 hK (by decide)
                · have hK := consK hK hw11
                  exact win [2,3,5,11] 2 [9,4,10,6,0,1,8] 5 hK (by decide)
                · exact absurd (by decide) hN11
                · have hK := consK hK hw11
                  exact win [2,3,5,11,7,1] 0 [9,4,10,6,0,12] 4 hK (by decide)
                · have hK := consK hK hw11
                  exact win [2,3,5,11,8,1] 0 [9,4,10,6,0,7,12] 4 hK (by decide)
                · have hK := consK hK hw11
                  exact win [2,12,0,1] 0 [9,3,4,5,11] 0 hK (by decide)
                · have hK := consK hK hw11
                  exact win [2,12,0,1] 0 [9,3,4,5,11,10] 3 hK (by decide)
                · exact absurd rfl hn11
                · have hK := consK hK hw11
                  obtain ⟨w12, hw12, hl12, hn12, hN12⟩ := ext hM 12 (by decide)
                  interval_cases w12
                  · exact absurd (by decide) hN12
                  · exact absurd (by decide) hN12
                  · have hK := consK hK hw12
                    exact win [2,3,5,11,12] 0 [9,4,10,6,0,1,8] 5 hK (by decide)
                  · have hK := consK hK hw12
                    exact win [2,3,5,11,12] 1 [9,4,10,6,0,1,8] 5 hK (by decide)
                  · have hK := consK hK hw12
                    exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 1 hK (by decide)
                  · have hK := consK hK hw12
                    exact win [2,3,5,11,12] 2 [9,4,10,6,0,1,8] 5 hK (by decide)
                  · have hK := consK hK hw12
                    exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 3 hK (by decide)
                  · have hK := consK hK hw12
                    exact win [2,3,5,11,0,1] 0 [9,4,10,6,12,7,8] 4 hK (by decide)
                  · have hK := consK hK hw12
                    exact win [2,3,5,11,0,1] 0 [9,4,10,6,12,8] 4 hK (by decide)
                  · have hK := consK hK hw12
                    exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 0 hK (by decide)
                  · have hK := consK hK hw12
                    exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 2 hK (by decide)
                  · have hK := consK hK hw12
                    exact win [2,3,5,11,12] 3 [9,4,10,6,0,1,8] 5 hK (by decide)
                  · exact absurd rfl hn12
              · have hK := consK hK hw10
                exact win [2,12,0,1] 0 [9,3,4,10] 1 hK (by decide)
              · have hK := consK hK hw10
                exact win [2,3,5,6,0,1] 0 [9,4,10] 1 hK (by decide)
              · exact absurd (by decide) hN10
              · exact absurd (by decide) hN10
              · have hK := consK hK hw10
                exact win [2,3,5,6,0,12] 4 [9,4,10,7,1,8] 4 hK (by decide)
              · have hK := consK hK hw10
                exact win [2,3,5,6,0,7,12] 4 [9,4,10,8,1] 3 hK (by decide)
              · have hK := consK hK hw10
                exact win [2,3,5,6,0,1] 0 [9,4,10] 0 hK (by decide)
              · exact absurd rfl hn10
              · have hK := consK hK hw10
                exact win [2,3,5,6] 0 [9,4,10,11,0,1,8] 5 hK (by decide)
              · have hK := consK hK hw10
                exact win [2,3,5,6] 0 [9,4,10,12,0,1,8] 5 hK (by decide)
            · have hK := consK hK hw6
              exact win [2,12,0,1] 0 [9,3,4,5,6] 1 hK (by decide)
            · have hK := consK hK hw6
              exact win [2,3,5,11,0,1] 0 [9,4,10,6] 1 hK (by decide)
            · have hK := consK hK hw6
              exact win [2,12,0,1] 0 [9,3,4,5,6] 3 hK (by decide)
            · exact absurd rfl hn6
            · have hK := consK hK hw6
              exact win [2,3,5,11,0,12] 4 [9,4,10,6,7,1,8] 5 hK (by decide)
            · have hK := consK hK hw6
              exact win [2,3,5,11,0,7,12] 4 [9,4,10,6,8,1] 4 hK (by decide)
            · have hK := consK hK hw6
              exact win [2,3,5,11,0,1] 0 [9,4,10,6] 0 hK (by decide)
            · have hK := consK hK hw6
              exact win [2,3,5,11,0,1] 0 [9,4,10,6] 2 hK (by decide)
            · have hK := consK hK hw6
              exact win [2,12,0,1] 0 [9,3,4,5,6,11] 4 hK (by decide)
            · exact absurd (by decide) hN6
  · have hK := consK hK hw1
    exact win [2,3,5,11,0,7,8] 0 [9,4,10,6,12,1] 0 hK (by decide)
  · have hK := consK hK hw1
    exact win [2,3,5,11,0,7,8] 0 [9,4,10,6,12,1] 2 hK (by decide)
  · have hK := consK hK hw1
    obtain ⟨w2, hw2, hl2, hn2, hN2⟩ := ext hM 2 (by decide)
    interval_cases w2
    · have hK := consK hK hw2
      exact win [2,0,7,8] 0 [9,3,4,5,6,12,1] 1 hK (by decide)
    · have hK := consK hK hw2
      obtain ⟨w8, hw8, hl8, hn8, hN8⟩ := ext hM 8 (by decide)
      interval_cases w8
      · have hK := consK hK hw8
        exact win [2,1] 0 [9,3,4,5,6,0,7,8] 5 hK (by decide)
      · exact absurd (by decide) hN8
      · exact absurd (by decide) hN8
      · have hK := consK hK hw8
        exact win [2,1] 0 [9,3,4,5,6,0,7,8] 1 hK (by decide)
      · have hK := consK hK hw8
        exact win [2,1] 0 [9,3,4,5,6,0,7,8] 2 hK (by decide)
      · have hK := consK hK hw8
        exact win [2,1] 0 [9,3,4,5,6,0,7,8] 3 hK (by decide)
      · have hK := consK hK hw8
        exact win [2,1] 0 [9,3,4,5,6,0,7,8] 4 hK (by decide)
      · have hK := consK hK hw8
        exact win [2,1] 0 [9,3,4,5,6,0,7,8] 6 hK (by decide)
      · exact absurd rfl hn8
      · have hK := consK hK hw8
        exact win [2,1] 0 [9,3,4,5,6,0,7,8] 0 hK (by decide)
      · have hK := consK hK hw8
        exact win [2,1] 0 [9,3,4,5,6,0,7,8,10] 3 hK (by decide)
      · have hK := consK hK hw8
        exact win [2,1] 0 [9,3,4,5,6,0,7,8,11] 5 hK (by decide)
      · have hK := consK hK hw8
        exact win [2,1] 0 [9,3,4,5,6,0,7,8,12] 5 hK (by decide)
    · exact absurd rfl hn2
    · exact absurd (by decide) hN2
    · have hK := consK hK hw2
      obtain ⟨w3, hw3, hl3, hn3, hN3⟩ := ext hM 3 (by decide)
      interval_cases w3
      · have hK := consK hK hw3
        exact win [2,3,0,7,8] 0 [9,4,5,6,12,1,11] 3 hK (by decide)
      · have hK := consK hK hw3
        exact win [2,4,5,6,0,7,8] 0 [9,3,1] 1 hK (by decide)
      · have hK := consK hK hw3
        exact win [2,3] 0 [9,4,5,6,0,1,11] 4 hK (by decide)
      · exact absurd rfl hn3
      · exact absurd (by decide) hN3
      · exact absurd (by decide) hN3
      · have hK := consK hK hw3
        exact win [2,4,5,11,0,7,8] 0 [9,3,6,12,1] 1 hK (by decide)
      · have hK := consK hK hw3
        exact win [2,3,7,8] 0 [9,4,5,6,0,1,11] 4 hK (by decide)
      · have hK := consK hK hw3
        exact win [2,3,8] 0 [9,4,5,6,0,1,11] 4 hK (by decide)
      · have hK := consK hK hw3
        exact win [2,4,5,6,0,1] 0 [9,3] 0 hK (by decide)
      · have hK := consK hK hw3
        exact win [2,4,5,11,0,7,8] 0 [9,3,10,6,12,1] 1 hK (by decide)
      · have hK := consK hK hw3
        obtain ⟨w5, hw5, hl5, hn5, hN5⟩ := ext hM 5 (by decide)
        interval_cases w5
        · have hK := consK hK hw5
          exact win [2,3,5,0,7,8] 0 [9,4,10,6,12,1,11] 3 hK (by decide)
        · have hK := consK hK hw5
          exact win [2,4,10,6,0,7,8] 0 [9,3,5,1] 1 hK (by decide)
        · have hK := consK hK hw5
          exact win [2,3,5] 0 [9,4,10,6,0,1,11] 4 hK (by decide)
        · have hK := consK hK hw5
          exact win [2,3,5] 1 [9,4,10,6,0,1,11] 4 hK (by decide)
        · have hK := consK hK hw5
          exact win [2,3,11,0,1] 0 [9,4,5] 1 hK (by decide)
        · exact absurd rfl hn5
        · exact absurd (by decide) hN5
        · have hK := consK hK hw5
          exact win [2,3,5,7,8] 0 [9,4,10,6,0,1,11] 4 hK (by decide)
        · have hK := consK hK hw5
          exact win [2,3,5,8] 0 [9,4,10,6,0,1,11] 4 hK (by decide)
        · have hK := consK hK hw5
          exact win [2,3,11,0,1] 0 [9,4,5] 0 hK (by decide)
        · have hK := consK hK hw5
          exact win [2,3,11,0,1] 0 [9,4,5,10] 2 hK (by decide)
        · exact absurd (by decide) hN5
        · have hK := consK hK hw5
          exact win [2,4,10,6,0,7,8] 0 [9,3,5,12,1] 1 hK (by decide)
      · have hK := consK hK hw3
        exact win [2,4,5,6,0,7,8] 0 [9,3,12,1] 1 hK (by decide)
    · have hK := consK hK hw2
      exact win [2,5,11,0,7,8] 0 [9,3,4,10,6,12,1] 1 hK (by decide)
    · have hK := consK hK hw2
      obtain ⟨w5, hw5, hl5, hn5, hN5⟩ := ext hM 5 (by decide)
      interval_cases w5
      · have hK := consK hK hw5
        exact win [2,3,5,0,7,8] 0 [9,4,10,6,12,1,11] 3 hK (by decide)
      · have hK := consK hK hw5
        exact win [2,6,0,7,8] 0 [9,3,4,5,1] 1 hK (by decide)
      · have hK := consK hK hw5
        exact win [2,3,5] 0 [9,4,10,6,0,1,11] 4 hK (by decide)
      · have hK := consK hK hw5
        exact win [2,3,5] 1 [9,4,10,6,0,1,11] 4 hK (by decide)
      · have hK := consK hK hw5
        exact win [2,6,0,1] 0 [9,3,4,5] 2 hK (by decide)
      · exact absurd rfl hn5
      · exact absurd (by decide) hN5
      · have hK := consK hK hw5
        exact win [2,3,5,7,8] 0 [9,4,10,6,0,1,11] 4 hK (by decide)
      · have hK := consK hK hw5
        exact win [2,3,5,8] 0 [9,4,10,6,0,1,11] 4 hK (by decide)
      · have hK := consK hK hw5
        exact win [2,6,0,1] 0 [9,3,4,5] 0 hK (by decide)
      · have hK := consK hK hw5
        exact win [2,6,0,1] 0 [9,3,4,5,10] 3 hK (by decide)
      · exact absurd (by decide) hN5
      · have hK := consK hK hw5
        exact win [2,6,0,7,8] 0 [9,3,4,5,12,1] 1 hK (by decide)
    · have hK := consK hK hw2
      exact win [2,7,8] 0 [9,3,4,5,6,0,1] 1 hK (by decide)
    · have hK := consK hK hw2
      exact win [2,8] 0 [9,3,4,5,6,0,1] 1 hK (by decide)
    · exact absurd (by decide) hN2
    · have hK := consK hK hw2
      obtain ⟨w5, hw5, hl5, hn5, hN5⟩ := ext hM 5 (by decide)
      interval_cases w5
      · have hK := consK hK hw5
        exact win [2,3,5,0,7,8] 0 [9,4,10,6,12,1,11] 3 hK (by decide)
      · have hK := consK hK hw5
        exact win [2,10,6,0,7,8] 0 [9,3,4,5,1] 1 hK (by decide)
      · have hK := consK hK hw5
        exact win [2,3,5] 0 [9,4,10,6,0,1,11] 4 hK (by decide)
      · have hK := consK hK hw5
        exact win [2,3,5] 1 [9,4,10,6,0,1,11] 4 hK (by decide)
      · have hK := consK hK hw5
        exact win [2,10,6,0,1] 0 [9,3,4,5] 2 hK (by decide)
      · exact absurd rfl hn5
      · exact absurd (by decide) hN5
      · have hK := consK hK hw5
        exact win [2,3,5,7,8] 0 [9,4,10,6,0,1,11] 4 hK (by decide)
      · have hK := consK hK hw5
        exact win [2,3,5,8] 0 [9,4,10,6,0,1,11] 4 hK (by decide)
      · have hK := consK hK hw5
        exact win [2,10,6,0,1] 0 [9,3,4,5] 0 hK (by decide)
      · have hK := consK hK hw5
        obtain ⟨w3, hw3, hl3, hn3, hN3⟩ := ext hM 3 (by decide)
        interval_cases w3
        · have hK := consK hK hw3
          exact win [2,3,0,1] 0 [9,4,5,10] 2 hK (by decide)
        · have hK := consK hK hw3
          exact win [2,3,1] 0 [9,4,5,10] 2 hK (by decide)
        · have hK := consK hK hw3
          exact win [2,3] 0 [9,4,5,6,0,1,11] 4 hK (by decide)
        · exact absurd rfl hn3
        · exact absurd (by decide) hN3
        · exact absurd (by decide) hN3
        · have hK := consK hK hw3
          exact win [2,3,6,0,1] 0 [9,4,5,10] 2 hK (by decide)
        · have hK := consK hK hw3
          exact win [2,3,7,1] 0 [9,4,5,10] 2 hK (by decide)
        · have hK := consK hK hw3
          exact win [2,3,8,1] 0 [9,4,5,10] 2 hK (by decide)
        · have hK := consK hK hw3
          exact win [2,10,5,6,0,1] 0 [9,3] 0 hK (by decide)
        · have hK := consK hK hw3
          obtain ⟨w4, hw4, hl4, hn4, hN4⟩ := ext hM 4 (by decide)
          interval_cases w4
          · have hK := consK hK hw4
            exact win [2,3,5,10] 2 [9,4,0,1,11] 2 hK (by decide)
          · have hK := consK hK hw4
            exact win [2,3,5,10] 2 [9,4,1,11,0] 2 hK (by decide)
          · have hK := consK hK hw4
            obtain ⟨w9, hw9, hl9, hn9, hN9⟩ := ext hM 9 (by decide)
            interval_cases w9
            · have hK := consK hK hw9
              exact win [2,3,4,5,10] 3 [9,0,1,11] 1 hK (by decide)
            · have hK := consK hK hw9
              exact win [2,3,4,5,10] 3 [9,1,11,0] 1 hK (by decide)
            · have hK := consK hK hw9
              obtain ⟨w10, hw10, hl10, hn10, hN10⟩ := ext hM 10 (by decide)
              interval_cases w10
              · have hK := consK hK hw10
                exact win [2,3,10,0,7,8] 0 [9,4,5,6,12,1,11] 3 hK (by decide)
              · have hK := consK hK hw10
                obtain ⟨w12, hw12, hl12, hn12, hN12⟩ := ext hM 12 (by decide)
                interval_cases w12
                · exact absurd (by decide) hN12
                · exact absurd (by decide) hN12
                · have hK := consK hK hw12
                  exact win [2,3,5,6,12] 0 [9,4,10,1,11,0] 3 hK (by decide)
                · have hK := consK hK hw12
                  exact win [2,3,5,6,12] 1 [9,4,10,1,11,0] 3 hK (by decide)
                · have hK := consK hK hw12
                  exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 1 hK (by decide)
                · have hK := consK hK hw12
                  exact win [2,3,5,6,12] 2 [9,4,10,1,11,0] 3 hK (by decide)
                · have hK := consK hK hw12
                  exact win [2,3,5,6,12] 3 [9,4,10,1,11,0] 3 hK (by decide)
                · have hK := consK hK hw12
                  exact win [2,3,5,6,12,7,8] 0 [9,4,10,1,11,0] 3 hK (by decide)
                · have hK := consK hK hw12
                  exact win [2,3,5,6,12,8] 0 [9,4,10,1,11,0] 3 hK (by decide)
                · have hK := consK hK hw12
                  exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 0 hK (by decide)
                · have hK := consK hK hw12
                  exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 2 hK (by decide)
                · have hK := consK hK hw12
                  exact win [2,3,10,1] 0 [9,4,5,6,12,11] 3 hK (by decide)
                · exact absurd rfl hn12
              · have hK := consK hK hw10
                exact win [2,3,10] 0 [9,4,5,6,0,1,11] 4 hK (by decide)
              · have hK := consK hK hw10
                exact win [2,3,10] 1 [9,4,5,6,0,1,11] 4 hK (by decide)
              · have hK := consK hK hw10
                exact win [2,3,5,6,0,1] 0 [9,4,10] 1 hK (by decide)
              · exact absurd (by decide) hN10
              · exact absurd (by decide) hN10
              · have hK := consK hK hw10
                exact win [2,3,10,7,8] 0 [9,4,5,6,0,1,11] 4 hK (by decide)
              · have hK := consK hK hw10
                exact win [2,3,10,8] 0 [9,4,5,6,0,1,11] 4 hK (by decide)
              · have hK := consK hK hw10
                exact win [2,3,5,6,0,1] 0 [9,4,10] 0 hK (by decide)
              · exact absurd rfl hn10
              · have hK := consK hK hw10
                exact win [2,10,11,0,7,8] 0 [9,3,4,5,6,12,1] 1 hK (by decide)
              · have hK := consK hK hw10
                obtain ⟨w6, hw6, hl6, hn6, hN6⟩ := ext hM 6 (by decide)
                interval_cases w6
                · exact absurd (by decide) hN6
                · have hK := consK hK hw6
                  exact win [2,3,10,12,0,7,8] 0 [9,4,5,6,1,11] 3 hK (by decide)
                · have hK := consK hK hw6
                  exact win [2,3,5,6] 0 [9,4,10,12,0,1,11] 4 hK (by decide)
                · have hK := consK hK hw6
                  exact win [2,3,5,6] 1 [9,4,10,12,0,1,11] 4 hK (by decide)
                · have hK := consK hK hw6
                  exact win [2,3,5,11,0,1] 0 [9,4,10,6] 1 hK (by decide)
                · have hK := consK hK hw6
                  exact win [2,3,5,6] 2 [9,4,10,12,0,1,11] 4 hK (by decide)
                · exact absurd rfl hn6
                · have hK := consK hK hw6
                  exact win [2,3,5,6,7,8] 0 [9,4,10,12,0,1,11] 4 hK (by decide)
                · have hK := consK hK hw6
                  exact win [2,3,5,6,8] 0 [9,4,10,12,0,1,11] 4 hK (by decide)
                · have hK := consK hK hw6
                  exact win [2,3,5,11,0,1] 0 [9,4,10,6] 0 hK (by decide)
                · have hK := consK hK hw6
                  exact win [2,3,5,11,0,1] 0 [9,4,10,6] 2 hK (by decide)
                · have hK := consK hK hw6
                  exact win [2,3,10,12,0,1] 0 [9,4,5,6,11] 3 hK (by decide)
                · exact absurd (by decide) hN6
            · exact absurd (by decide) hN9
            · exact absurd (by decide) hN9
            · have hK := consK hK hw9
              exact win [2,3,4] 0 [9,5,6,0,1,11] 3 hK (by decide)
            · have hK := consK hK hw9
              exact win [2,3,4,5,10] 3 [9,6,0,1,11] 2 hK (by decide)
            · have hK := consK hK hw9
              exact win [2,3,4,5,10] 3 [9,7,1,11,0] 2 hK (by decide)
            · have hK := consK hK hw9
              exact win [2,3,4,5,10] 3 [9,8,1,11,0] 2 hK (by decide)
            · exact absurd rfl hn9
            · have hK := consK hK hw9
              exact win [2,3,4] 0 [9,10,5,6,0,1,11] 4 hK (by decide)
            · have hK := consK hK hw9
              exact win [2,3,4,5,10] 3 [9,11,0,1] 1 hK (by decide)
            · have hK := consK hK hw9
              exact win [2,3,4,5,10] 3 [9,12,0,1,11] 2 hK (by decide)
          · have hK := consK hK hw4
            exact win [2,10,5,6,0,1] 0 [9,3,4] 1 hK (by decide)
          · exact absurd rfl hn4
          · exact absurd (by decide) hN4
          · have hK := consK hK hw4
            exact win [2,3,5,10] 2 [9,4,6,0,1,11] 3 hK (by decide)
          · have hK := consK hK hw4
            exact win [2,3,5,10] 2 [9,4,7,1,11,0] 3 hK (by decide)
          · have hK := consK hK hw4
            exact win [2,3,5,10] 2 [9,4,8,1,11,0] 3 hK (by decide)
          · have hK := consK hK hw4
            exact win [2,3,5,6,0,1] 0 [9,4] 0 hK (by decide)
          · exact absurd (by decide) hN4
          · have hK := consK hK hw4
            exact win [2,3,5,10] 2 [9,4,11,0,1] 2 hK (by decide)
          · have hK := consK hK hw4
            exact win [2,3,5,10] 2 [9,4,12,0,1,11] 3 hK (by decide)
        · have hK := consK hK hw3
          exact win [2,3,11,0,1] 0 [9,4,5,10] 2 hK (by decide)
        · have hK := consK hK hw3
          exact win [2,3,12,0,1] 0 [9,4,5,10] 2 hK (by decide)
      · exact absurd (by decide) hN5
      · have hK := consK hK hw5
        exact win [2,10,6,0,7,8] 0 [9,3,4,5,12,1] 1 hK (by decide)
    · have hK := consK hK hw2
      exact win [2,11,0,7,8] 0 [9,3,4,5,6,12,1] 1 hK (by decide)
    · have hK := consK hK hw2
      obtain ⟨w5, hw5, hl5, hn5, hN5⟩ := ext hM 5 (by decide)
      interval_cases w5
      · have hK := consK hK hw5
        exact win [2,3,5,0,7,8] 0 [9,4,10,6,12,1,11] 3 hK (by decide)
      · have hK := consK hK hw5
        exact win [2,12,0,7,8] 0 [9,3,4,5,1] 1 hK (by decide)
      · have hK := consK hK hw5
        exact win [2,3,5] 0 [9,4,10,6,0,1,11] 4 hK (by decide)
      · have hK := consK hK hw5
        exact win [2,3,5] 1 [9,4,10,6,0,1,11] 4 hK (by decide)
      · have hK := consK hK hw5
        exact win [2,12,0,1] 0 [9,3,4,5] 2 hK (by decide)
      · exact absurd rfl hn5
      · exact absurd (by decide) hN5
      · have hK := consK hK hw5
        exact win [2,3,5,7,8] 0 [9,4,10,6,0,1,11] 4 hK (by decide)
      · have hK := consK hK hw5
        exact win [2,3,5,8] 0 [9,4,10,6,0,1,11] 4 hK (by decide)
      · have hK := consK hK hw5
        exact win [2,12,0,1] 0 [9,3,4,5] 0 hK (by decide)
      · have hK := consK hK hw5
        exact win [2,12,0,1] 0 [9,3,4,5,10] 3 hK (by decide)
      · exact absurd (by decide) hN5
      · have hK := consK hK hw5
        obtain ⟨w8, hw8, hl8, hn8, hN8⟩ := ext hM 8 (by decide)
        interval_cases w8
        · have hK := consK hK hw8
          exact win [2,3,5,12,1] 0 [9,4,10,6,0,7,8] 4 hK (by decide)
        · exact absurd (by decide) hN8
        · exact absurd (by decide) hN8
        · have hK := consK hK hw8
          exact win [2,12,1] 0 [9,3,4,5,6,0,7,8] 1 hK (by decide)
        · have hK := consK hK hw8
          exact win [2,3,5,12,1] 0 [9,4,10,6,0,7,8] 1 hK (by decide)
        · have hK := consK hK hw8
          exact win [2,12,1] 0 [9,3,4,5,6,0,7,8] 3 hK (by decide)
        · have hK := consK hK hw8
          exact win [2,3,5,12,1] 0 [9,4,10,6,0,7,8] 3 hK (by decide)
        · have hK := consK hK hw8
          exact win [2,3,5,12,1] 0 [9,4,10,6,0,7,8] 5 hK (by decide)
        · exact absurd rfl hn8
        · have hK := consK hK hw8
          exact win [2,3,5,12,1] 0 [9,4,10,6,0,7,8] 0 hK (by decide)
        · have hK := consK hK hw8
          exact win [2,3,5,12,1] 0 [9,4,10,6,0,7,8] 2 hK (by decide)
        · have hK := consK hK hw8
          exact win [2,3,5,12,1] 0 [9,4,10,6,0,7,8,11] 4 hK (by decide)
        · have hK := consK hK hw8
          obtain ⟨w12, hw12, hl12, hn12, hN12⟩ := ext hM 12 (by decide)
          interval_cases w12
          · exact absurd (by decide) hN12
          · exact absurd (by decide) hN12
          · have hK := consK hK hw12
            exact win [2,3,5,12] 0 [9,4,10,6,0,1,11] 4 hK (by decide)
          · have hK := consK hK hw12
            exact win [2,3,5,12] 1 [9,4,10,6,0,1,11] 4 hK (by decide)
          · have hK := consK hK hw12
            exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 1 hK (by decide)
          · have hK := consK hK hw12
            exact win [2,3,5,12] 2 [9,4,10,6,0,1,11] 4 hK (by decide)
          · have hK := consK hK hw12
            exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 3 hK (by decide)
          · have hK := consK hK hw12
            exact win [2,3,5,11,0,1] 0 [9,4,10,6,12,7,8] 4 hK (by decide)
          · have hK := consK hK hw12
            exact win [2,3,5,11,0,1] 0 [9,4,10,6,12,8] 4 hK (by decide)
          · have hK := consK hK hw12
            exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 0 hK (by decide)
          · have hK := consK hK hw12
            exact win [2,3,5,11,0,1] 0 [9,4,10,6,12] 2 hK (by decide)
          · have hK := consK hK hw12
            obtain ⟨w11, hw11, hl11, hn11, hN11⟩ := ext hM 11 (by decide)
            interval_cases w11
            · exact absurd (by decide) hN11
            · have hK := consK hK hw11
              exact win [2,3,5,11,1] 0 [9,4,10,6,0,7,8,12] 4 hK (by decide)
            · have hK := consK hK hw11
              exact win [2,3,5,11] 0 [9,4,10,6,0,7,8,12] 4 hK (by decide)
            · have hK := consK hK hw11
              exact win [2,3,5,11] 1 [9,4,10,6,0,7,8,12] 4 hK (by decide)
            · have hK := consK hK hw11
              exact win [2,12,0,1] 0 [9,3,4,5,11] 2 hK (by decide)
            · have hK := consK hK hw11
              exact win [2,3,5,11] 2 [9,4,10,6,0,7,8,12] 4 hK (by decide)
            · exact absurd (by decide) hN11
            · have hK := consK hK hw11
              exact win [2,12,11,7,8] 0 [9,3,4,5,6,0,1] 1 hK (by decide)
            · have hK := consK hK hw11
              exact win [2,12,11,8] 0 [9,3,4,5,6,0,1] 1 hK (by decide)
            · have hK := consK hK hw11
              exact win [2,12,0,1] 0 [9,3,4,5,11] 0 hK (by decide)
            · have hK := consK hK hw11
              exact win [2,12,0,1] 0 [9,3,4,5,11,10] 3 hK (by decide)
            · exact absurd rfl hn11
            · have hK := consK hK hw11
              exact win [2,12,11] 1 [9,3,4,5,6,0,1] 1 hK (by decide)
          · exact absurd rfl hn12
  · have hK := consK hK hw1
    exact win [2,3,5,11,0,7,8] 0 [9,4,10,6,12,1] 4 hK (by decide)

end PEqualNP.Outside.L_lib_29827_aux

theorem PEqualNP.Outside.L_lib_29827 : (
  let N : List (List ℕ) := [[1, 7], [2, 3], [3, 9], [4, 5], [5, 10], [6, 11], [0, 12], [1, 8], [1, 2], [3, 4], [5, 6], [0, 6], [0, 1]]
  ∀ M : List (List ℕ), M.length = 13 →
    (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 9 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M _ hM
  exact PEqualNP.Outside.L_lib_29827_aux.main M hM
