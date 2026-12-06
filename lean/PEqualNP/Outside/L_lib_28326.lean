import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28326_aux

def succList : List (List ℕ) := [[11, 12], [2, 13], [14, 15], [4, 5], [5, 6], [16, 17], [7, 18], [8, 19], [9, 10], [0, 10], [0, 20], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [6, 7, 17], [6, 7], [7, 8], [8, 9], [0, 1]]

noncomputable def lab (p q : ℕ → ℕ) (v : ℕ) : Fin 3 :=
  @ite _ (∃ i, p i = v) (Classical.propDecidable _) 0 (@ite _ (∃ j, q j = v) (Classical.propDecidable _) 1 2)

theorem lab_p (p q : ℕ → ℕ) (i : ℕ) : lab p q (p i) = 0 := by
  unfold lab; rw [@if_pos _ (Classical.propDecidable _) ⟨i, rfl⟩]

theorem lab_q (p q : ℕ → ℕ) (hd : ∀ i j, p i ≠ q j) (j : ℕ) : lab p q (q j) = 1 := by
  unfold lab
  rw [@if_neg _ (Classical.propDecidable _) (fun ⟨i, hi⟩ => hd i j hi), @if_pos _ (Classical.propDecidable _) ⟨j, rfl⟩]

theorem lab_zero (p q : ℕ → ℕ) (v : ℕ) (h : lab p q v = 0) : ∃ i, p i = v := by
  unfold lab at h
  by_contra hn
  rw [@if_neg _ (Classical.propDecidable _) hn] at h
  by_cases hq : ∃ j, q j = v
  · rw [@if_pos _ (Classical.propDecidable _) hq] at h; exact absurd h (by decide)
  · rw [@if_neg _ (Classical.propDecidable _) hq] at h; exact absurd h (by decide)

theorem lab_one (p q : ℕ → ℕ) (v : ℕ) (h : lab p q v = 1) : ∃ j, q j = v := by
  unfold lab at h
  by_cases hp : ∃ i, p i = v
  · rw [@if_pos _ (Classical.propDecidable _) hp] at h; exact absurd h (by decide)
  · rw [@if_neg _ (Classical.propDecidable _) hp] at h
    by_contra hn
    rw [@if_neg _ (Classical.propDecidable _) hn] at h; exact absurd h (by decide)

theorem step (p q : ℕ → ℕ) (hd : ∀ i j, p i ≠ q j)
    (hps : ∀ i, p (i + 1) ∈ succList.getD (p i) []) (hqs : ∀ i, q (i + 1) ∈ succList.getD (q i) []) (v : ℕ) :
    (lab p q v = 0 → ∃ w ∈ succList.getD v [], lab p q w = 0) ∧
    (lab p q v = 1 → ∃ w ∈ succList.getD v [], lab p q w = 1) := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := lab_zero p q v h
    exact ⟨p (i + 1), by rw [← hi]; exact hps i, lab_p p q _⟩
  · intro h
    obtain ⟨j, hj⟩ := lab_one p q v h
    exact ⟨q (j + 1), by rw [← hj]; exact hqs j, lab_q p q hd _⟩

end PEqualNP.Outside.L_lib_28326_aux

set_option maxHeartbeats 10000000 in
theorem PEqualNP.Outside.L_lib_28326 : (let N : List (List ℕ) := [[11, 12], [2, 13], [14, 15], [4, 5], [5, 6], [16, 17], [7, 18], [8, 19], [9, 10], [0, 10], [0, 20], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [6, 7, 17], [6, 7], [7, 8], [8, 9], [0, 1]]
¬ (∃ p q : ℕ → ℕ, p 0 = 12 ∧ q 0 = 17 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  intro N
  rintro ⟨p, q, hp0, hq0, hstep, hdisj⟩
  obtain ⟨a, S, s0, s1⟩ : ∃ a : ℕ → Fin 3,
      (∀ v, (a v = 0 → ∃ w ∈ PEqualNP.Outside.L_lib_28326_aux.succList.getD v [], a w = 0) ∧ (a v = 1 → ∃ w ∈ PEqualNP.Outside.L_lib_28326_aux.succList.getD v [], a w = 1)) ∧
      a 12 = 0 ∧ a 17 = 1 :=
    ⟨PEqualNP.Outside.L_lib_28326_aux.lab p q, PEqualNP.Outside.L_lib_28326_aux.step p q hdisj (fun i => (hstep i).1) (fun i => (hstep i).2),
      by rw [← hp0]; exact PEqualNP.Outside.L_lib_28326_aux.lab_p p q 0, by rw [← hq0]; exact PEqualNP.Outside.L_lib_28326_aux.lab_q p q hdisj 0⟩
  obtain ⟨w, hw, h1⟩ := (S 12).1 s0
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2⟩ := (S 17).2 s1
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h3⟩ := (S 1).1 h1
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h4⟩ := (S 6).2 h2
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h5⟩ := (S 2).1 h3
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h6⟩ := (S 7).2 h4
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h7⟩ := (S 8).2 h6
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h8⟩ := (S 9).2 h7
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h9⟩ := (S 0).2 h8
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h10⟩ := (S 11).2 h9
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h10.symm.trans h1) (by decide)
  exact absurd (h10.symm.trans h3) (by decide)
  exact absurd (h10.symm.trans s0) (by decide)
  exact absurd (h9.symm.trans s0) (by decide)
  obtain ⟨w, hw, h11⟩ := (S 10).2 h8
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h12⟩ := (S 0).2 h11
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h13⟩ := (S 11).2 h12
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h13.symm.trans h1) (by decide)
  exact absurd (h13.symm.trans h3) (by decide)
  exact absurd (h13.symm.trans s0) (by decide)
  exact absurd (h12.symm.trans s0) (by decide)
  obtain ⟨w, hw, h14⟩ := (S 20).2 h11
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h15⟩ := (S 0).2 h14
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h16⟩ := (S 11).2 h15
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h16.symm.trans h1) (by decide)
  exact absurd (h16.symm.trans h3) (by decide)
  exact absurd (h16.symm.trans s0) (by decide)
  exact absurd (h15.symm.trans s0) (by decide)
  exact absurd (h14.symm.trans h1) (by decide)
  obtain ⟨w, hw, h17⟩ := (S 10).2 h7
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h18⟩ := (S 0).2 h17
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h19⟩ := (S 11).2 h18
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h19.symm.trans h1) (by decide)
  exact absurd (h19.symm.trans h3) (by decide)
  exact absurd (h19.symm.trans s0) (by decide)
  exact absurd (h18.symm.trans s0) (by decide)
  obtain ⟨w, hw, h20⟩ := (S 20).2 h17
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h21⟩ := (S 0).2 h20
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h22⟩ := (S 11).2 h21
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h22.symm.trans h1) (by decide)
  exact absurd (h22.symm.trans h3) (by decide)
  exact absurd (h22.symm.trans s0) (by decide)
  exact absurd (h21.symm.trans s0) (by decide)
  exact absurd (h20.symm.trans h1) (by decide)
  obtain ⟨w, hw, h23⟩ := (S 19).2 h6
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h24⟩ := (S 8).2 h23
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h25⟩ := (S 9).2 h24
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h26⟩ := (S 0).2 h25
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h27⟩ := (S 11).2 h26
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h27.symm.trans h1) (by decide)
  exact absurd (h27.symm.trans h3) (by decide)
  exact absurd (h27.symm.trans s0) (by decide)
  exact absurd (h26.symm.trans s0) (by decide)
  obtain ⟨w, hw, h28⟩ := (S 10).2 h25
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h29⟩ := (S 0).2 h28
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h30⟩ := (S 11).2 h29
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h30.symm.trans h1) (by decide)
  exact absurd (h30.symm.trans h3) (by decide)
  exact absurd (h30.symm.trans s0) (by decide)
  exact absurd (h29.symm.trans s0) (by decide)
  obtain ⟨w, hw, h31⟩ := (S 20).2 h28
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h32⟩ := (S 0).2 h31
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h33⟩ := (S 11).2 h32
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h33.symm.trans h1) (by decide)
  exact absurd (h33.symm.trans h3) (by decide)
  exact absurd (h33.symm.trans s0) (by decide)
  exact absurd (h32.symm.trans s0) (by decide)
  exact absurd (h31.symm.trans h1) (by decide)
  obtain ⟨w, hw, h34⟩ := (S 10).2 h24
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h35⟩ := (S 0).2 h34
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h36⟩ := (S 11).2 h35
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h36.symm.trans h1) (by decide)
  exact absurd (h36.symm.trans h3) (by decide)
  exact absurd (h36.symm.trans s0) (by decide)
  exact absurd (h35.symm.trans s0) (by decide)
  obtain ⟨w, hw, h37⟩ := (S 20).2 h34
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h38⟩ := (S 0).2 h37
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h39⟩ := (S 11).2 h38
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h39.symm.trans h1) (by decide)
  exact absurd (h39.symm.trans h3) (by decide)
  exact absurd (h39.symm.trans s0) (by decide)
  exact absurd (h38.symm.trans s0) (by decide)
  exact absurd (h37.symm.trans h1) (by decide)
  obtain ⟨w, hw, h40⟩ := (S 9).2 h23
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h41⟩ := (S 0).2 h40
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h42⟩ := (S 11).2 h41
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h42.symm.trans h1) (by decide)
  exact absurd (h42.symm.trans h3) (by decide)
  exact absurd (h42.symm.trans s0) (by decide)
  exact absurd (h41.symm.trans s0) (by decide)
  obtain ⟨w, hw, h43⟩ := (S 10).2 h40
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h44⟩ := (S 0).2 h43
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h45⟩ := (S 11).2 h44
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h45.symm.trans h1) (by decide)
  exact absurd (h45.symm.trans h3) (by decide)
  exact absurd (h45.symm.trans s0) (by decide)
  exact absurd (h44.symm.trans s0) (by decide)
  obtain ⟨w, hw, h46⟩ := (S 20).2 h43
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h47⟩ := (S 0).2 h46
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h48⟩ := (S 11).2 h47
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h48.symm.trans h1) (by decide)
  exact absurd (h48.symm.trans h3) (by decide)
  exact absurd (h48.symm.trans s0) (by decide)
  exact absurd (h47.symm.trans s0) (by decide)
  exact absurd (h46.symm.trans h1) (by decide)
  obtain ⟨w, hw, h49⟩ := (S 7).2 h4
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h50⟩ := (S 15).1 h5
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h51⟩ := (S 8).2 h49
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h52⟩ := (S 3).1 h50
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h53⟩ := (S 4).1 h52
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h54⟩ := (S 5).1 h53
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h55⟩ := (S 16).1 h54
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h55.symm.trans h2) (by decide)
  exact absurd (h55.symm.trans h4) (by decide)
  exact absurd (h55.symm.trans s1) (by decide)
  exact absurd (h54.symm.trans s1) (by decide)
  exact absurd (h53.symm.trans h2) (by decide)
  obtain ⟨w, hw, h56⟩ := (S 5).1 h52
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h57⟩ := (S 16).1 h56
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h57.symm.trans h2) (by decide)
  exact absurd (h57.symm.trans h4) (by decide)
  exact absurd (h57.symm.trans s1) (by decide)
  exact absurd (h56.symm.trans s1) (by decide)
  obtain ⟨w, hw, h58⟩ := (S 3).1 h50
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h59⟩ := (S 4).1 h58
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h60⟩ := (S 5).1 h59
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h61⟩ := (S 16).1 h60
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h61.symm.trans h2) (by decide)
  exact absurd (h61.symm.trans h4) (by decide)
  exact absurd (h61.symm.trans s1) (by decide)
  exact absurd (h60.symm.trans s1) (by decide)
  exact absurd (h59.symm.trans h2) (by decide)
  obtain ⟨w, hw, h62⟩ := (S 5).1 h58
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h63⟩ := (S 16).1 h62
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h63.symm.trans h2) (by decide)
  exact absurd (h63.symm.trans h4) (by decide)
  exact absurd (h63.symm.trans s1) (by decide)
  exact absurd (h62.symm.trans s1) (by decide)
  obtain ⟨w, hw, h64⟩ := (S 4).1 h50
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h65⟩ := (S 5).1 h64
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h66⟩ := (S 16).1 h65
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h66.symm.trans h2) (by decide)
  exact absurd (h66.symm.trans h4) (by decide)
  exact absurd (h66.symm.trans s1) (by decide)
  exact absurd (h65.symm.trans s1) (by decide)
  exact absurd (h64.symm.trans h2) (by decide)
  obtain ⟨w, hw, h67⟩ := (S 15).1 h5
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h68⟩ := (S 19).2 h49
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h69⟩ := (S 3).1 h67
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h70⟩ := (S 4).1 h69
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h71⟩ := (S 5).1 h70
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h72⟩ := (S 16).1 h71
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h72.symm.trans h2) (by decide)
  exact absurd (h72.symm.trans h4) (by decide)
  exact absurd (h72.symm.trans s1) (by decide)
  exact absurd (h71.symm.trans s1) (by decide)
  exact absurd (h70.symm.trans h2) (by decide)
  obtain ⟨w, hw, h73⟩ := (S 5).1 h69
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h74⟩ := (S 16).1 h73
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h74.symm.trans h2) (by decide)
  exact absurd (h74.symm.trans h4) (by decide)
  exact absurd (h74.symm.trans s1) (by decide)
  exact absurd (h73.symm.trans s1) (by decide)
  obtain ⟨w, hw, h75⟩ := (S 3).1 h67
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h76⟩ := (S 4).1 h75
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h77⟩ := (S 5).1 h76
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h78⟩ := (S 16).1 h77
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h78.symm.trans h2) (by decide)
  exact absurd (h78.symm.trans h4) (by decide)
  exact absurd (h78.symm.trans s1) (by decide)
  exact absurd (h77.symm.trans s1) (by decide)
  exact absurd (h76.symm.trans h2) (by decide)
  obtain ⟨w, hw, h79⟩ := (S 5).1 h75
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h80⟩ := (S 16).1 h79
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h80.symm.trans h2) (by decide)
  exact absurd (h80.symm.trans h4) (by decide)
  exact absurd (h80.symm.trans s1) (by decide)
  exact absurd (h79.symm.trans s1) (by decide)
  obtain ⟨w, hw, h81⟩ := (S 4).1 h67
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h82⟩ := (S 5).1 h81
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h83⟩ := (S 16).1 h82
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h83.symm.trans h2) (by decide)
  exact absurd (h83.symm.trans h4) (by decide)
  exact absurd (h83.symm.trans s1) (by decide)
  exact absurd (h82.symm.trans s1) (by decide)
  exact absurd (h81.symm.trans h2) (by decide)
  obtain ⟨w, hw, h84⟩ := (S 2).1 h3
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h85⟩ := (S 18).2 h4
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h86⟩ := (S 7).2 h85
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h87⟩ := (S 8).2 h86
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h88⟩ := (S 9).2 h87
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h89⟩ := (S 0).2 h88
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h90⟩ := (S 11).2 h89
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h90.symm.trans h1) (by decide)
  exact absurd (h90.symm.trans h3) (by decide)
  exact absurd (h90.symm.trans s0) (by decide)
  exact absurd (h89.symm.trans s0) (by decide)
  obtain ⟨w, hw, h91⟩ := (S 10).2 h88
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h92⟩ := (S 0).2 h91
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h93⟩ := (S 11).2 h92
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h93.symm.trans h1) (by decide)
  exact absurd (h93.symm.trans h3) (by decide)
  exact absurd (h93.symm.trans s0) (by decide)
  exact absurd (h92.symm.trans s0) (by decide)
  obtain ⟨w, hw, h94⟩ := (S 20).2 h91
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h95⟩ := (S 0).2 h94
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h96⟩ := (S 11).2 h95
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h96.symm.trans h1) (by decide)
  exact absurd (h96.symm.trans h3) (by decide)
  exact absurd (h96.symm.trans s0) (by decide)
  exact absurd (h95.symm.trans s0) (by decide)
  exact absurd (h94.symm.trans h1) (by decide)
  obtain ⟨w, hw, h97⟩ := (S 10).2 h87
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h98⟩ := (S 0).2 h97
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h99⟩ := (S 11).2 h98
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h99.symm.trans h1) (by decide)
  exact absurd (h99.symm.trans h3) (by decide)
  exact absurd (h99.symm.trans s0) (by decide)
  exact absurd (h98.symm.trans s0) (by decide)
  obtain ⟨w, hw, h100⟩ := (S 20).2 h97
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h101⟩ := (S 0).2 h100
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h102⟩ := (S 11).2 h101
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h102.symm.trans h1) (by decide)
  exact absurd (h102.symm.trans h3) (by decide)
  exact absurd (h102.symm.trans s0) (by decide)
  exact absurd (h101.symm.trans s0) (by decide)
  exact absurd (h100.symm.trans h1) (by decide)
  obtain ⟨w, hw, h103⟩ := (S 19).2 h86
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h104⟩ := (S 8).2 h103
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h105⟩ := (S 9).2 h104
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h106⟩ := (S 0).2 h105
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h107⟩ := (S 11).2 h106
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h107.symm.trans h1) (by decide)
  exact absurd (h107.symm.trans h3) (by decide)
  exact absurd (h107.symm.trans s0) (by decide)
  exact absurd (h106.symm.trans s0) (by decide)
  obtain ⟨w, hw, h108⟩ := (S 10).2 h105
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h109⟩ := (S 0).2 h108
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h110⟩ := (S 11).2 h109
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h110.symm.trans h1) (by decide)
  exact absurd (h110.symm.trans h3) (by decide)
  exact absurd (h110.symm.trans s0) (by decide)
  exact absurd (h109.symm.trans s0) (by decide)
  obtain ⟨w, hw, h111⟩ := (S 20).2 h108
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h112⟩ := (S 0).2 h111
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h113⟩ := (S 11).2 h112
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h113.symm.trans h1) (by decide)
  exact absurd (h113.symm.trans h3) (by decide)
  exact absurd (h113.symm.trans s0) (by decide)
  exact absurd (h112.symm.trans s0) (by decide)
  exact absurd (h111.symm.trans h1) (by decide)
  obtain ⟨w, hw, h114⟩ := (S 10).2 h104
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h115⟩ := (S 0).2 h114
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h116⟩ := (S 11).2 h115
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h116.symm.trans h1) (by decide)
  exact absurd (h116.symm.trans h3) (by decide)
  exact absurd (h116.symm.trans s0) (by decide)
  exact absurd (h115.symm.trans s0) (by decide)
  obtain ⟨w, hw, h117⟩ := (S 20).2 h114
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h118⟩ := (S 0).2 h117
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h119⟩ := (S 11).2 h118
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h119.symm.trans h1) (by decide)
  exact absurd (h119.symm.trans h3) (by decide)
  exact absurd (h119.symm.trans s0) (by decide)
  exact absurd (h118.symm.trans s0) (by decide)
  exact absurd (h117.symm.trans h1) (by decide)
  obtain ⟨w, hw, h120⟩ := (S 9).2 h103
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h121⟩ := (S 0).2 h120
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h122⟩ := (S 11).2 h121
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h122.symm.trans h1) (by decide)
  exact absurd (h122.symm.trans h3) (by decide)
  exact absurd (h122.symm.trans s0) (by decide)
  exact absurd (h121.symm.trans s0) (by decide)
  obtain ⟨w, hw, h123⟩ := (S 10).2 h120
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h124⟩ := (S 0).2 h123
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h125⟩ := (S 11).2 h124
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h125.symm.trans h1) (by decide)
  exact absurd (h125.symm.trans h3) (by decide)
  exact absurd (h125.symm.trans s0) (by decide)
  exact absurd (h124.symm.trans s0) (by decide)
  obtain ⟨w, hw, h126⟩ := (S 20).2 h123
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h127⟩ := (S 0).2 h126
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h128⟩ := (S 11).2 h127
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h128.symm.trans h1) (by decide)
  exact absurd (h128.symm.trans h3) (by decide)
  exact absurd (h128.symm.trans s0) (by decide)
  exact absurd (h127.symm.trans s0) (by decide)
  exact absurd (h126.symm.trans h1) (by decide)
  obtain ⟨w, hw, h129⟩ := (S 8).2 h85
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h130⟩ := (S 9).2 h129
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h131⟩ := (S 0).2 h130
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h132⟩ := (S 11).2 h131
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h132.symm.trans h1) (by decide)
  exact absurd (h132.symm.trans h3) (by decide)
  exact absurd (h132.symm.trans s0) (by decide)
  exact absurd (h131.symm.trans s0) (by decide)
  obtain ⟨w, hw, h133⟩ := (S 10).2 h130
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h134⟩ := (S 0).2 h133
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h135⟩ := (S 11).2 h134
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h135.symm.trans h1) (by decide)
  exact absurd (h135.symm.trans h3) (by decide)
  exact absurd (h135.symm.trans s0) (by decide)
  exact absurd (h134.symm.trans s0) (by decide)
  obtain ⟨w, hw, h136⟩ := (S 20).2 h133
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h137⟩ := (S 0).2 h136
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h138⟩ := (S 11).2 h137
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h138.symm.trans h1) (by decide)
  exact absurd (h138.symm.trans h3) (by decide)
  exact absurd (h138.symm.trans s0) (by decide)
  exact absurd (h137.symm.trans s0) (by decide)
  exact absurd (h136.symm.trans h1) (by decide)
  obtain ⟨w, hw, h139⟩ := (S 10).2 h129
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h140⟩ := (S 0).2 h139
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h141⟩ := (S 11).2 h140
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h141.symm.trans h1) (by decide)
  exact absurd (h141.symm.trans h3) (by decide)
  exact absurd (h141.symm.trans s0) (by decide)
  exact absurd (h140.symm.trans s0) (by decide)
  obtain ⟨w, hw, h142⟩ := (S 20).2 h139
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h143⟩ := (S 0).2 h142
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h144⟩ := (S 11).2 h143
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h144.symm.trans h1) (by decide)
  exact absurd (h144.symm.trans h3) (by decide)
  exact absurd (h144.symm.trans s0) (by decide)
  exact absurd (h143.symm.trans s0) (by decide)
  exact absurd (h142.symm.trans h1) (by decide)
  obtain ⟨w, hw, h145⟩ := (S 18).2 h4
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h146⟩ := (S 15).1 h84
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h147⟩ := (S 7).2 h145
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h148⟩ := (S 3).1 h146
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h149⟩ := (S 4).1 h148
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h150⟩ := (S 5).1 h149
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h151⟩ := (S 16).1 h150
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h151.symm.trans h2) (by decide)
  exact absurd (h151.symm.trans h145) (by decide)
  exact absurd (h151.symm.trans s1) (by decide)
  exact absurd (h150.symm.trans s1) (by decide)
  exact absurd (h149.symm.trans h2) (by decide)
  obtain ⟨w, hw, h152⟩ := (S 5).1 h148
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h153⟩ := (S 16).1 h152
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h153.symm.trans h2) (by decide)
  exact absurd (h153.symm.trans h145) (by decide)
  exact absurd (h153.symm.trans s1) (by decide)
  exact absurd (h152.symm.trans s1) (by decide)
  obtain ⟨w, hw, h154⟩ := (S 3).1 h146
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h155⟩ := (S 4).1 h154
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h156⟩ := (S 5).1 h155
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h157⟩ := (S 16).1 h156
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h157.symm.trans h2) (by decide)
  exact absurd (h157.symm.trans h145) (by decide)
  exact absurd (h157.symm.trans s1) (by decide)
  exact absurd (h156.symm.trans s1) (by decide)
  exact absurd (h155.symm.trans h2) (by decide)
  obtain ⟨w, hw, h158⟩ := (S 5).1 h154
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h159⟩ := (S 16).1 h158
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h159.symm.trans h2) (by decide)
  exact absurd (h159.symm.trans h145) (by decide)
  exact absurd (h159.symm.trans s1) (by decide)
  exact absurd (h158.symm.trans s1) (by decide)
  obtain ⟨w, hw, h160⟩ := (S 4).1 h146
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h161⟩ := (S 5).1 h160
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h162⟩ := (S 16).1 h161
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h162.symm.trans h2) (by decide)
  exact absurd (h162.symm.trans h145) (by decide)
  exact absurd (h162.symm.trans s1) (by decide)
  exact absurd (h161.symm.trans s1) (by decide)
  exact absurd (h160.symm.trans h2) (by decide)
  obtain ⟨w, hw, h163⟩ := (S 15).1 h84
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h164⟩ := (S 8).2 h145
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h165⟩ := (S 3).1 h163
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h166⟩ := (S 4).1 h165
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h167⟩ := (S 5).1 h166
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h168⟩ := (S 16).1 h167
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h168.symm.trans h2) (by decide)
  obtain ⟨w, hw, h169⟩ := (S 7).1 h168
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h169.symm.trans h145) (by decide)
  obtain ⟨w, hw, h170⟩ := (S 19).1 h169
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h170.symm.trans h145) (by decide)
  exact absurd (h170.symm.trans h164) (by decide)
  exact absurd (h168.symm.trans s1) (by decide)
  exact absurd (h167.symm.trans s1) (by decide)
  exact absurd (h166.symm.trans h2) (by decide)
  obtain ⟨w, hw, h171⟩ := (S 5).1 h165
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h172⟩ := (S 16).1 h171
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h172.symm.trans h2) (by decide)
  obtain ⟨w, hw, h173⟩ := (S 7).1 h172
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h173.symm.trans h145) (by decide)
  obtain ⟨w, hw, h174⟩ := (S 19).1 h173
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h174.symm.trans h145) (by decide)
  exact absurd (h174.symm.trans h164) (by decide)
  exact absurd (h172.symm.trans s1) (by decide)
  exact absurd (h171.symm.trans s1) (by decide)
  obtain ⟨w, hw, h175⟩ := (S 3).1 h163
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h176⟩ := (S 4).1 h175
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h177⟩ := (S 5).1 h176
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h178⟩ := (S 16).1 h177
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h178.symm.trans h2) (by decide)
  obtain ⟨w, hw, h179⟩ := (S 7).1 h178
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h179.symm.trans h145) (by decide)
  obtain ⟨w, hw, h180⟩ := (S 19).1 h179
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h180.symm.trans h145) (by decide)
  obtain ⟨w, hw, h181⟩ := (S 9).1 h180
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h182⟩ := (S 10).2 h164
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h182.symm.trans h181) (by decide)
  obtain ⟨w, hw, h183⟩ := (S 20).2 h182
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h183.symm.trans h181) (by decide)
  exact absurd (h183.symm.trans h1) (by decide)
  exact absurd (h181.symm.trans h164) (by decide)
  exact absurd (h178.symm.trans s1) (by decide)
  exact absurd (h177.symm.trans s1) (by decide)
  exact absurd (h176.symm.trans h2) (by decide)
  obtain ⟨w, hw, h184⟩ := (S 5).1 h175
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h185⟩ := (S 16).1 h184
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h185.symm.trans h2) (by decide)
  obtain ⟨w, hw, h186⟩ := (S 7).1 h185
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h186.symm.trans h145) (by decide)
  obtain ⟨w, hw, h187⟩ := (S 19).1 h186
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h187.symm.trans h145) (by decide)
  obtain ⟨w, hw, h188⟩ := (S 9).1 h187
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h189⟩ := (S 10).2 h164
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h189.symm.trans h188) (by decide)
  obtain ⟨w, hw, h190⟩ := (S 20).2 h189
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h190.symm.trans h188) (by decide)
  exact absurd (h190.symm.trans h1) (by decide)
  exact absurd (h188.symm.trans h164) (by decide)
  exact absurd (h185.symm.trans s1) (by decide)
  exact absurd (h184.symm.trans s1) (by decide)
  obtain ⟨w, hw, h191⟩ := (S 4).1 h163
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h192⟩ := (S 5).1 h191
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h193⟩ := (S 16).1 h192
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h193.symm.trans h2) (by decide)
  obtain ⟨w, hw, h194⟩ := (S 7).1 h193
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h194.symm.trans h145) (by decide)
  obtain ⟨w, hw, h195⟩ := (S 19).1 h194
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h195.symm.trans h145) (by decide)
  obtain ⟨w, hw, h196⟩ := (S 8).2 h145
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h196.symm.trans h195) (by decide)
  obtain ⟨w, hw, h197⟩ := (S 9).1 h195
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h198⟩ := (S 10).2 h196
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h198.symm.trans h197) (by decide)
  obtain ⟨w, hw, h199⟩ := (S 20).2 h198
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h199.symm.trans h197) (by decide)
  exact absurd (h199.symm.trans h1) (by decide)
  exact absurd (h197.symm.trans h196) (by decide)
  exact absurd (h193.symm.trans s1) (by decide)
  exact absurd (h192.symm.trans s1) (by decide)
  exact absurd (h191.symm.trans h2) (by decide)
  obtain ⟨w, hw, h200⟩ := (S 6).2 h2
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h201⟩ := (S 13).1 h3
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h202⟩ := (S 7).2 h200
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h203⟩ := (S 2).1 h201
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h204⟩ := (S 8).2 h202
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h205⟩ := (S 9).2 h204
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h206⟩ := (S 0).2 h205
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h207⟩ := (S 11).2 h206
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h207.symm.trans h1) (by decide)
  exact absurd (h207.symm.trans h201) (by decide)
  exact absurd (h207.symm.trans s0) (by decide)
  exact absurd (h206.symm.trans s0) (by decide)
  obtain ⟨w, hw, h208⟩ := (S 10).2 h205
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h209⟩ := (S 0).2 h208
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h210⟩ := (S 11).2 h209
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h210.symm.trans h1) (by decide)
  exact absurd (h210.symm.trans h201) (by decide)
  exact absurd (h210.symm.trans s0) (by decide)
  exact absurd (h209.symm.trans s0) (by decide)
  obtain ⟨w, hw, h211⟩ := (S 20).2 h208
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h212⟩ := (S 0).2 h211
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h213⟩ := (S 11).2 h212
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h213.symm.trans h1) (by decide)
  exact absurd (h213.symm.trans h201) (by decide)
  exact absurd (h213.symm.trans s0) (by decide)
  exact absurd (h212.symm.trans s0) (by decide)
  exact absurd (h211.symm.trans h1) (by decide)
  obtain ⟨w, hw, h214⟩ := (S 10).2 h204
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h215⟩ := (S 0).2 h214
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h216⟩ := (S 11).2 h215
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h216.symm.trans h1) (by decide)
  exact absurd (h216.symm.trans h201) (by decide)
  exact absurd (h216.symm.trans s0) (by decide)
  exact absurd (h215.symm.trans s0) (by decide)
  obtain ⟨w, hw, h217⟩ := (S 20).2 h214
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h218⟩ := (S 0).2 h217
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h219⟩ := (S 11).2 h218
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h219.symm.trans h1) (by decide)
  exact absurd (h219.symm.trans h201) (by decide)
  exact absurd (h219.symm.trans s0) (by decide)
  exact absurd (h218.symm.trans s0) (by decide)
  exact absurd (h217.symm.trans h1) (by decide)
  obtain ⟨w, hw, h220⟩ := (S 8).2 h202
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h221⟩ := (S 15).1 h203
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h222⟩ := (S 9).2 h220
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h223⟩ := (S 0).2 h222
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h224⟩ := (S 11).2 h223
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h224.symm.trans h1) (by decide)
  exact absurd (h224.symm.trans h201) (by decide)
  exact absurd (h224.symm.trans s0) (by decide)
  exact absurd (h223.symm.trans s0) (by decide)
  obtain ⟨w, hw, h225⟩ := (S 3).1 h221
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h226⟩ := (S 4).1 h225
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h227⟩ := (S 5).1 h226
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h228⟩ := (S 16).1 h227
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h228.symm.trans h2) (by decide)
  exact absurd (h228.symm.trans h200) (by decide)
  exact absurd (h228.symm.trans s1) (by decide)
  exact absurd (h227.symm.trans s1) (by decide)
  exact absurd (h226.symm.trans h2) (by decide)
  obtain ⟨w, hw, h229⟩ := (S 5).1 h225
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h230⟩ := (S 16).1 h229
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h230.symm.trans h2) (by decide)
  exact absurd (h230.symm.trans h200) (by decide)
  exact absurd (h230.symm.trans s1) (by decide)
  exact absurd (h229.symm.trans s1) (by decide)
  obtain ⟨w, hw, h231⟩ := (S 4).1 h221
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h232⟩ := (S 5).1 h231
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h233⟩ := (S 16).1 h232
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h233.symm.trans h2) (by decide)
  exact absurd (h233.symm.trans h200) (by decide)
  exact absurd (h233.symm.trans s1) (by decide)
  exact absurd (h232.symm.trans s1) (by decide)
  exact absurd (h231.symm.trans h2) (by decide)
  obtain ⟨w, hw, h234⟩ := (S 15).1 h203
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h235⟩ := (S 10).2 h220
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h236⟩ := (S 0).2 h235
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h237⟩ := (S 11).2 h236
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h237.symm.trans h1) (by decide)
  exact absurd (h237.symm.trans h201) (by decide)
  exact absurd (h237.symm.trans s0) (by decide)
  exact absurd (h236.symm.trans s0) (by decide)
  obtain ⟨w, hw, h238⟩ := (S 20).2 h235
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h239⟩ := (S 0).2 h238
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h240⟩ := (S 11).2 h239
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h240.symm.trans h1) (by decide)
  exact absurd (h240.symm.trans h201) (by decide)
  exact absurd (h240.symm.trans s0) (by decide)
  exact absurd (h239.symm.trans s0) (by decide)
  exact absurd (h238.symm.trans h1) (by decide)
  obtain ⟨w, hw, h241⟩ := (S 4).1 h234
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h242⟩ := (S 5).1 h241
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h243⟩ := (S 16).1 h242
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h243.symm.trans h2) (by decide)
  exact absurd (h243.symm.trans h200) (by decide)
  exact absurd (h243.symm.trans s1) (by decide)
  exact absurd (h242.symm.trans s1) (by decide)
  exact absurd (h241.symm.trans h2) (by decide)
  obtain ⟨w, hw, h244⟩ := (S 2).1 h201
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h245⟩ := (S 19).2 h202
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h246⟩ := (S 8).2 h245
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h247⟩ := (S 9).2 h246
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h248⟩ := (S 0).2 h247
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h249⟩ := (S 11).2 h248
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h249.symm.trans h1) (by decide)
  exact absurd (h249.symm.trans h201) (by decide)
  exact absurd (h249.symm.trans s0) (by decide)
  exact absurd (h248.symm.trans s0) (by decide)
  obtain ⟨w, hw, h250⟩ := (S 10).2 h247
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h251⟩ := (S 0).2 h250
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h252⟩ := (S 11).2 h251
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h252.symm.trans h1) (by decide)
  exact absurd (h252.symm.trans h201) (by decide)
  exact absurd (h252.symm.trans s0) (by decide)
  exact absurd (h251.symm.trans s0) (by decide)
  obtain ⟨w, hw, h253⟩ := (S 20).2 h250
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h254⟩ := (S 0).2 h253
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h255⟩ := (S 11).2 h254
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h255.symm.trans h1) (by decide)
  exact absurd (h255.symm.trans h201) (by decide)
  exact absurd (h255.symm.trans s0) (by decide)
  exact absurd (h254.symm.trans s0) (by decide)
  exact absurd (h253.symm.trans h1) (by decide)
  obtain ⟨w, hw, h256⟩ := (S 10).2 h246
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h257⟩ := (S 0).2 h256
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h258⟩ := (S 11).2 h257
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h258.symm.trans h1) (by decide)
  exact absurd (h258.symm.trans h201) (by decide)
  exact absurd (h258.symm.trans s0) (by decide)
  exact absurd (h257.symm.trans s0) (by decide)
  obtain ⟨w, hw, h259⟩ := (S 20).2 h256
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h260⟩ := (S 0).2 h259
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h261⟩ := (S 11).2 h260
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h261.symm.trans h1) (by decide)
  exact absurd (h261.symm.trans h201) (by decide)
  exact absurd (h261.symm.trans s0) (by decide)
  exact absurd (h260.symm.trans s0) (by decide)
  exact absurd (h259.symm.trans h1) (by decide)
  obtain ⟨w, hw, h262⟩ := (S 9).2 h245
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h263⟩ := (S 0).2 h262
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h264⟩ := (S 11).2 h263
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h264.symm.trans h1) (by decide)
  exact absurd (h264.symm.trans h201) (by decide)
  exact absurd (h264.symm.trans s0) (by decide)
  exact absurd (h263.symm.trans s0) (by decide)
  obtain ⟨w, hw, h265⟩ := (S 10).2 h262
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h266⟩ := (S 0).2 h265
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h267⟩ := (S 11).2 h266
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h267.symm.trans h1) (by decide)
  exact absurd (h267.symm.trans h201) (by decide)
  exact absurd (h267.symm.trans s0) (by decide)
  exact absurd (h266.symm.trans s0) (by decide)
  obtain ⟨w, hw, h268⟩ := (S 20).2 h265
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h269⟩ := (S 0).2 h268
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h270⟩ := (S 11).2 h269
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h270.symm.trans h1) (by decide)
  exact absurd (h270.symm.trans h201) (by decide)
  exact absurd (h270.symm.trans s0) (by decide)
  exact absurd (h269.symm.trans s0) (by decide)
  exact absurd (h268.symm.trans h1) (by decide)
  obtain ⟨w, hw, h271⟩ := (S 19).2 h202
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h272⟩ := (S 15).1 h244
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h273⟩ := (S 8).2 h271
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h274⟩ := (S 3).1 h272
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h275⟩ := (S 4).1 h274
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h276⟩ := (S 5).1 h275
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h277⟩ := (S 16).1 h276
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h277.symm.trans h2) (by decide)
  exact absurd (h277.symm.trans h200) (by decide)
  exact absurd (h277.symm.trans s1) (by decide)
  exact absurd (h276.symm.trans s1) (by decide)
  exact absurd (h275.symm.trans h2) (by decide)
  obtain ⟨w, hw, h278⟩ := (S 5).1 h274
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h279⟩ := (S 16).1 h278
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h279.symm.trans h2) (by decide)
  exact absurd (h279.symm.trans h200) (by decide)
  exact absurd (h279.symm.trans s1) (by decide)
  exact absurd (h278.symm.trans s1) (by decide)
  obtain ⟨w, hw, h280⟩ := (S 3).1 h272
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h281⟩ := (S 4).1 h280
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h282⟩ := (S 5).1 h281
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h283⟩ := (S 16).1 h282
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h283.symm.trans h2) (by decide)
  exact absurd (h283.symm.trans h200) (by decide)
  exact absurd (h283.symm.trans s1) (by decide)
  exact absurd (h282.symm.trans s1) (by decide)
  exact absurd (h281.symm.trans h2) (by decide)
  obtain ⟨w, hw, h284⟩ := (S 5).1 h280
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h285⟩ := (S 16).1 h284
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h285.symm.trans h2) (by decide)
  exact absurd (h285.symm.trans h200) (by decide)
  exact absurd (h285.symm.trans s1) (by decide)
  exact absurd (h284.symm.trans s1) (by decide)
  obtain ⟨w, hw, h286⟩ := (S 4).1 h272
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h287⟩ := (S 5).1 h286
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h288⟩ := (S 16).1 h287
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h288.symm.trans h2) (by decide)
  exact absurd (h288.symm.trans h200) (by decide)
  exact absurd (h288.symm.trans s1) (by decide)
  exact absurd (h287.symm.trans s1) (by decide)
  exact absurd (h286.symm.trans h2) (by decide)
  obtain ⟨w, hw, h289⟩ := (S 15).1 h244
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h290⟩ := (S 9).2 h271
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h291⟩ := (S 0).2 h290
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h292⟩ := (S 11).2 h291
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h292.symm.trans h1) (by decide)
  exact absurd (h292.symm.trans h201) (by decide)
  exact absurd (h292.symm.trans s0) (by decide)
  exact absurd (h291.symm.trans s0) (by decide)
  obtain ⟨w, hw, h293⟩ := (S 3).1 h289
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h294⟩ := (S 4).1 h293
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h295⟩ := (S 5).1 h294
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h296⟩ := (S 16).1 h295
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h296.symm.trans h2) (by decide)
  exact absurd (h296.symm.trans h200) (by decide)
  exact absurd (h296.symm.trans s1) (by decide)
  exact absurd (h295.symm.trans s1) (by decide)
  exact absurd (h294.symm.trans h2) (by decide)
  obtain ⟨w, hw, h297⟩ := (S 5).1 h293
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h298⟩ := (S 16).1 h297
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h298.symm.trans h2) (by decide)
  exact absurd (h298.symm.trans h200) (by decide)
  exact absurd (h298.symm.trans s1) (by decide)
  exact absurd (h297.symm.trans s1) (by decide)
  obtain ⟨w, hw, h299⟩ := (S 4).1 h289
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h300⟩ := (S 5).1 h299
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h301⟩ := (S 16).1 h300
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h301.symm.trans h2) (by decide)
  exact absurd (h301.symm.trans h200) (by decide)
  exact absurd (h301.symm.trans s1) (by decide)
  exact absurd (h300.symm.trans s1) (by decide)
  exact absurd (h299.symm.trans h2) (by decide)
  obtain ⟨w, hw, h302⟩ := (S 7).2 h200
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h303⟩ := (S 3).1 h201
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h304⟩ := (S 4).1 h303
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h305⟩ := (S 5).1 h304
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h306⟩ := (S 16).1 h305
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h306.symm.trans h2) (by decide)
  exact absurd (h306.symm.trans h200) (by decide)
  exact absurd (h306.symm.trans s1) (by decide)
  exact absurd (h305.symm.trans s1) (by decide)
  exact absurd (h304.symm.trans h2) (by decide)
  obtain ⟨w, hw, h307⟩ := (S 5).1 h303
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h308⟩ := (S 16).1 h307
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h308.symm.trans h2) (by decide)
  exact absurd (h308.symm.trans h200) (by decide)
  exact absurd (h308.symm.trans s1) (by decide)
  exact absurd (h307.symm.trans s1) (by decide)
  obtain ⟨w, hw, h309⟩ := (S 3).1 h201
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h310⟩ := (S 4).1 h309
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h311⟩ := (S 5).1 h310
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h312⟩ := (S 16).1 h311
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h312.symm.trans h2) (by decide)
  exact absurd (h312.symm.trans h200) (by decide)
  exact absurd (h312.symm.trans s1) (by decide)
  exact absurd (h311.symm.trans s1) (by decide)
  exact absurd (h310.symm.trans h2) (by decide)
  obtain ⟨w, hw, h313⟩ := (S 5).1 h309
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h314⟩ := (S 16).1 h313
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h314.symm.trans h2) (by decide)
  exact absurd (h314.symm.trans h200) (by decide)
  exact absurd (h314.symm.trans s1) (by decide)
  exact absurd (h313.symm.trans s1) (by decide)
  obtain ⟨w, hw, h315⟩ := (S 13).1 h3
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h316⟩ := (S 18).2 h200
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h317⟩ := (S 2).1 h315
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h318⟩ := (S 7).2 h316
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h319⟩ := (S 8).2 h318
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h320⟩ := (S 9).2 h319
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h321⟩ := (S 0).2 h320
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h322⟩ := (S 11).2 h321
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h322.symm.trans h1) (by decide)
  exact absurd (h322.symm.trans h315) (by decide)
  exact absurd (h322.symm.trans s0) (by decide)
  exact absurd (h321.symm.trans s0) (by decide)
  obtain ⟨w, hw, h323⟩ := (S 10).2 h320
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h324⟩ := (S 0).2 h323
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h325⟩ := (S 11).2 h324
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h325.symm.trans h1) (by decide)
  exact absurd (h325.symm.trans h315) (by decide)
  exact absurd (h325.symm.trans s0) (by decide)
  exact absurd (h324.symm.trans s0) (by decide)
  obtain ⟨w, hw, h326⟩ := (S 20).2 h323
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h327⟩ := (S 0).2 h326
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h328⟩ := (S 11).2 h327
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h328.symm.trans h1) (by decide)
  exact absurd (h328.symm.trans h315) (by decide)
  exact absurd (h328.symm.trans s0) (by decide)
  exact absurd (h327.symm.trans s0) (by decide)
  exact absurd (h326.symm.trans h1) (by decide)
  obtain ⟨w, hw, h329⟩ := (S 10).2 h319
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h330⟩ := (S 0).2 h329
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h331⟩ := (S 11).2 h330
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h331.symm.trans h1) (by decide)
  exact absurd (h331.symm.trans h315) (by decide)
  exact absurd (h331.symm.trans s0) (by decide)
  exact absurd (h330.symm.trans s0) (by decide)
  obtain ⟨w, hw, h332⟩ := (S 20).2 h329
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h333⟩ := (S 0).2 h332
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h334⟩ := (S 11).2 h333
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h334.symm.trans h1) (by decide)
  exact absurd (h334.symm.trans h315) (by decide)
  exact absurd (h334.symm.trans s0) (by decide)
  exact absurd (h333.symm.trans s0) (by decide)
  exact absurd (h332.symm.trans h1) (by decide)
  obtain ⟨w, hw, h335⟩ := (S 19).2 h318
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h336⟩ := (S 8).2 h335
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h337⟩ := (S 9).2 h336
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h338⟩ := (S 0).2 h337
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h339⟩ := (S 11).2 h338
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h339.symm.trans h1) (by decide)
  exact absurd (h339.symm.trans h315) (by decide)
  exact absurd (h339.symm.trans s0) (by decide)
  exact absurd (h338.symm.trans s0) (by decide)
  obtain ⟨w, hw, h340⟩ := (S 10).2 h337
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h341⟩ := (S 0).2 h340
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h342⟩ := (S 11).2 h341
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h342.symm.trans h1) (by decide)
  exact absurd (h342.symm.trans h315) (by decide)
  exact absurd (h342.symm.trans s0) (by decide)
  exact absurd (h341.symm.trans s0) (by decide)
  obtain ⟨w, hw, h343⟩ := (S 20).2 h340
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h344⟩ := (S 0).2 h343
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h345⟩ := (S 11).2 h344
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h345.symm.trans h1) (by decide)
  exact absurd (h345.symm.trans h315) (by decide)
  exact absurd (h345.symm.trans s0) (by decide)
  exact absurd (h344.symm.trans s0) (by decide)
  exact absurd (h343.symm.trans h1) (by decide)
  obtain ⟨w, hw, h346⟩ := (S 10).2 h336
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h347⟩ := (S 0).2 h346
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h348⟩ := (S 11).2 h347
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h348.symm.trans h1) (by decide)
  exact absurd (h348.symm.trans h315) (by decide)
  exact absurd (h348.symm.trans s0) (by decide)
  exact absurd (h347.symm.trans s0) (by decide)
  obtain ⟨w, hw, h349⟩ := (S 20).2 h346
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h350⟩ := (S 0).2 h349
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h351⟩ := (S 11).2 h350
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h351.symm.trans h1) (by decide)
  exact absurd (h351.symm.trans h315) (by decide)
  exact absurd (h351.symm.trans s0) (by decide)
  exact absurd (h350.symm.trans s0) (by decide)
  exact absurd (h349.symm.trans h1) (by decide)
  obtain ⟨w, hw, h352⟩ := (S 9).2 h335
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h353⟩ := (S 0).2 h352
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h354⟩ := (S 11).2 h353
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h354.symm.trans h1) (by decide)
  exact absurd (h354.symm.trans h315) (by decide)
  exact absurd (h354.symm.trans s0) (by decide)
  exact absurd (h353.symm.trans s0) (by decide)
  obtain ⟨w, hw, h355⟩ := (S 10).2 h352
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h356⟩ := (S 0).2 h355
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h357⟩ := (S 11).2 h356
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h357.symm.trans h1) (by decide)
  exact absurd (h357.symm.trans h315) (by decide)
  exact absurd (h357.symm.trans s0) (by decide)
  exact absurd (h356.symm.trans s0) (by decide)
  obtain ⟨w, hw, h358⟩ := (S 20).2 h355
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h359⟩ := (S 0).2 h358
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h360⟩ := (S 11).2 h359
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h360.symm.trans h1) (by decide)
  exact absurd (h360.symm.trans h315) (by decide)
  exact absurd (h360.symm.trans s0) (by decide)
  exact absurd (h359.symm.trans s0) (by decide)
  exact absurd (h358.symm.trans h1) (by decide)
  obtain ⟨w, hw, h361⟩ := (S 7).2 h316
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h362⟩ := (S 15).1 h317
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h363⟩ := (S 8).2 h361
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h364⟩ := (S 3).1 h362
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h365⟩ := (S 4).1 h364
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h366⟩ := (S 5).1 h365
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h367⟩ := (S 16).1 h366
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h367.symm.trans h2) (by decide)
  exact absurd (h367.symm.trans h316) (by decide)
  exact absurd (h367.symm.trans s1) (by decide)
  exact absurd (h366.symm.trans s1) (by decide)
  exact absurd (h365.symm.trans h2) (by decide)
  obtain ⟨w, hw, h368⟩ := (S 5).1 h364
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h369⟩ := (S 16).1 h368
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h369.symm.trans h2) (by decide)
  exact absurd (h369.symm.trans h316) (by decide)
  exact absurd (h369.symm.trans s1) (by decide)
  exact absurd (h368.symm.trans s1) (by decide)
  obtain ⟨w, hw, h370⟩ := (S 3).1 h362
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h371⟩ := (S 4).1 h370
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h372⟩ := (S 5).1 h371
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h373⟩ := (S 16).1 h372
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h373.symm.trans h2) (by decide)
  exact absurd (h373.symm.trans h316) (by decide)
  exact absurd (h373.symm.trans s1) (by decide)
  exact absurd (h372.symm.trans s1) (by decide)
  exact absurd (h371.symm.trans h2) (by decide)
  obtain ⟨w, hw, h374⟩ := (S 5).1 h370
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h375⟩ := (S 16).1 h374
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h375.symm.trans h2) (by decide)
  exact absurd (h375.symm.trans h316) (by decide)
  exact absurd (h375.symm.trans s1) (by decide)
  exact absurd (h374.symm.trans s1) (by decide)
  obtain ⟨w, hw, h376⟩ := (S 4).1 h362
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h377⟩ := (S 5).1 h376
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h378⟩ := (S 16).1 h377
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h378.symm.trans h2) (by decide)
  exact absurd (h378.symm.trans h316) (by decide)
  exact absurd (h378.symm.trans s1) (by decide)
  exact absurd (h377.symm.trans s1) (by decide)
  exact absurd (h376.symm.trans h2) (by decide)
  obtain ⟨w, hw, h379⟩ := (S 15).1 h317
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h380⟩ := (S 19).2 h361
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h381⟩ := (S 3).1 h379
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h382⟩ := (S 4).1 h381
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h383⟩ := (S 5).1 h382
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h384⟩ := (S 16).1 h383
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h384.symm.trans h2) (by decide)
  exact absurd (h384.symm.trans h316) (by decide)
  exact absurd (h384.symm.trans s1) (by decide)
  exact absurd (h383.symm.trans s1) (by decide)
  exact absurd (h382.symm.trans h2) (by decide)
  obtain ⟨w, hw, h385⟩ := (S 5).1 h381
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h386⟩ := (S 16).1 h385
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h386.symm.trans h2) (by decide)
  exact absurd (h386.symm.trans h316) (by decide)
  exact absurd (h386.symm.trans s1) (by decide)
  exact absurd (h385.symm.trans s1) (by decide)
  obtain ⟨w, hw, h387⟩ := (S 3).1 h379
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h388⟩ := (S 4).1 h387
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h389⟩ := (S 5).1 h388
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h390⟩ := (S 16).1 h389
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h390.symm.trans h2) (by decide)
  exact absurd (h390.symm.trans h316) (by decide)
  exact absurd (h390.symm.trans s1) (by decide)
  exact absurd (h389.symm.trans s1) (by decide)
  exact absurd (h388.symm.trans h2) (by decide)
  obtain ⟨w, hw, h391⟩ := (S 5).1 h387
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h392⟩ := (S 16).1 h391
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h392.symm.trans h2) (by decide)
  exact absurd (h392.symm.trans h316) (by decide)
  exact absurd (h392.symm.trans s1) (by decide)
  exact absurd (h391.symm.trans s1) (by decide)
  obtain ⟨w, hw, h393⟩ := (S 4).1 h379
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h394⟩ := (S 5).1 h393
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h395⟩ := (S 16).1 h394
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h395.symm.trans h2) (by decide)
  exact absurd (h395.symm.trans h316) (by decide)
  exact absurd (h395.symm.trans s1) (by decide)
  exact absurd (h394.symm.trans s1) (by decide)
  exact absurd (h393.symm.trans h2) (by decide)
  obtain ⟨w, hw, h396⟩ := (S 2).1 h315
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h397⟩ := (S 8).2 h316
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h398⟩ := (S 9).2 h397
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h399⟩ := (S 0).2 h398
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h400⟩ := (S 11).2 h399
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h400.symm.trans h1) (by decide)
  exact absurd (h400.symm.trans h315) (by decide)
  exact absurd (h400.symm.trans s0) (by decide)
  exact absurd (h399.symm.trans s0) (by decide)
  obtain ⟨w, hw, h401⟩ := (S 10).2 h398
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h402⟩ := (S 0).2 h401
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h403⟩ := (S 11).2 h402
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h403.symm.trans h1) (by decide)
  exact absurd (h403.symm.trans h315) (by decide)
  exact absurd (h403.symm.trans s0) (by decide)
  exact absurd (h402.symm.trans s0) (by decide)
  obtain ⟨w, hw, h404⟩ := (S 20).2 h401
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h405⟩ := (S 0).2 h404
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h406⟩ := (S 11).2 h405
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h406.symm.trans h1) (by decide)
  exact absurd (h406.symm.trans h315) (by decide)
  exact absurd (h406.symm.trans s0) (by decide)
  exact absurd (h405.symm.trans s0) (by decide)
  exact absurd (h404.symm.trans h1) (by decide)
  obtain ⟨w, hw, h407⟩ := (S 10).2 h397
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h408⟩ := (S 0).2 h407
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h409⟩ := (S 11).2 h408
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h409.symm.trans h1) (by decide)
  exact absurd (h409.symm.trans h315) (by decide)
  exact absurd (h409.symm.trans s0) (by decide)
  exact absurd (h408.symm.trans s0) (by decide)
  obtain ⟨w, hw, h410⟩ := (S 20).2 h407
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h411⟩ := (S 0).2 h410
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h412⟩ := (S 11).2 h411
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h412.symm.trans h1) (by decide)
  exact absurd (h412.symm.trans h315) (by decide)
  exact absurd (h412.symm.trans s0) (by decide)
  exact absurd (h411.symm.trans s0) (by decide)
  exact absurd (h410.symm.trans h1) (by decide)
  obtain ⟨w, hw, h413⟩ := (S 8).2 h316
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h414⟩ := (S 15).1 h396
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h415⟩ := (S 9).2 h413
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h416⟩ := (S 0).2 h415
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h417⟩ := (S 11).2 h416
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h417.symm.trans h1) (by decide)
  exact absurd (h417.symm.trans h315) (by decide)
  exact absurd (h417.symm.trans s0) (by decide)
  exact absurd (h416.symm.trans s0) (by decide)
  obtain ⟨w, hw, h418⟩ := (S 3).1 h414
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h419⟩ := (S 4).1 h418
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h420⟩ := (S 5).1 h419
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h421⟩ := (S 16).1 h420
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h421.symm.trans h2) (by decide)
  obtain ⟨w, hw, h422⟩ := (S 7).1 h421
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h422.symm.trans h316) (by decide)
  obtain ⟨w, hw, h423⟩ := (S 19).1 h422
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h423.symm.trans h316) (by decide)
  exact absurd (h423.symm.trans h413) (by decide)
  exact absurd (h421.symm.trans s1) (by decide)
  exact absurd (h420.symm.trans s1) (by decide)
  exact absurd (h419.symm.trans h2) (by decide)
  obtain ⟨w, hw, h424⟩ := (S 5).1 h418
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h425⟩ := (S 16).1 h424
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h425.symm.trans h2) (by decide)
  obtain ⟨w, hw, h426⟩ := (S 7).1 h425
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h426.symm.trans h316) (by decide)
  obtain ⟨w, hw, h427⟩ := (S 19).1 h426
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h427.symm.trans h316) (by decide)
  exact absurd (h427.symm.trans h413) (by decide)
  exact absurd (h425.symm.trans s1) (by decide)
  exact absurd (h424.symm.trans s1) (by decide)
  obtain ⟨w, hw, h428⟩ := (S 4).1 h414
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h429⟩ := (S 5).1 h428
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h430⟩ := (S 16).1 h429
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h430.symm.trans h2) (by decide)
  obtain ⟨w, hw, h431⟩ := (S 7).1 h430
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h431.symm.trans h316) (by decide)
  obtain ⟨w, hw, h432⟩ := (S 19).1 h431
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h432.symm.trans h316) (by decide)
  exact absurd (h432.symm.trans h413) (by decide)
  exact absurd (h430.symm.trans s1) (by decide)
  exact absurd (h429.symm.trans s1) (by decide)
  exact absurd (h428.symm.trans h2) (by decide)
  obtain ⟨w, hw, h433⟩ := (S 15).1 h396
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h434⟩ := (S 10).2 h413
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h435⟩ := (S 0).2 h434
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h436⟩ := (S 11).2 h435
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h436.symm.trans h1) (by decide)
  exact absurd (h436.symm.trans h315) (by decide)
  exact absurd (h436.symm.trans s0) (by decide)
  exact absurd (h435.symm.trans s0) (by decide)
  obtain ⟨w, hw, h437⟩ := (S 20).2 h434
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h438⟩ := (S 0).2 h437
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h439⟩ := (S 11).2 h438
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h439.symm.trans h1) (by decide)
  exact absurd (h439.symm.trans h315) (by decide)
  exact absurd (h439.symm.trans s0) (by decide)
  exact absurd (h438.symm.trans s0) (by decide)
  exact absurd (h437.symm.trans h1) (by decide)
  obtain ⟨w, hw, h440⟩ := (S 4).1 h433
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h441⟩ := (S 5).1 h440
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h442⟩ := (S 16).1 h441
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h442.symm.trans h2) (by decide)
  obtain ⟨w, hw, h443⟩ := (S 7).1 h442
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h443.symm.trans h316) (by decide)
  obtain ⟨w, hw, h444⟩ := (S 19).1 h443
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h444.symm.trans h316) (by decide)
  obtain ⟨w, hw, h445⟩ := (S 9).1 h444
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h446⟩ := (S 10).2 h413
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h446.symm.trans h445) (by decide)
  obtain ⟨w, hw, h447⟩ := (S 20).2 h446
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h447.symm.trans h445) (by decide)
  exact absurd (h447.symm.trans h1) (by decide)
  exact absurd (h445.symm.trans h413) (by decide)
  exact absurd (h442.symm.trans s1) (by decide)
  exact absurd (h441.symm.trans s1) (by decide)
  exact absurd (h440.symm.trans h2) (by decide)
  obtain ⟨w, hw, h448⟩ := (S 18).2 h200
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h449⟩ := (S 3).1 h315
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h450⟩ := (S 4).1 h449
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h451⟩ := (S 5).1 h450
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h452⟩ := (S 16).1 h451
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h452.symm.trans h2) (by decide)
  exact absurd (h452.symm.trans h448) (by decide)
  exact absurd (h452.symm.trans s1) (by decide)
  exact absurd (h451.symm.trans s1) (by decide)
  exact absurd (h450.symm.trans h2) (by decide)
  obtain ⟨w, hw, h453⟩ := (S 5).1 h449
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h454⟩ := (S 16).1 h453
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h454.symm.trans h2) (by decide)
  exact absurd (h454.symm.trans h448) (by decide)
  exact absurd (h454.symm.trans s1) (by decide)
  exact absurd (h453.symm.trans s1) (by decide)
  obtain ⟨w, hw, h455⟩ := (S 3).1 h315
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h456⟩ := (S 4).1 h455
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h457⟩ := (S 5).1 h456
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h458⟩ := (S 16).1 h457
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h458.symm.trans h2) (by decide)
  obtain ⟨w, hw, h459⟩ := (S 7).1 h458
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h459.symm.trans h448) (by decide)
  obtain ⟨w, hw, h460⟩ := (S 19).1 h459
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h460.symm.trans h448) (by decide)
  obtain ⟨w, hw, h461⟩ := (S 8).2 h448
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h461.symm.trans h460) (by decide)
  obtain ⟨w, hw, h462⟩ := (S 9).1 h460
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h463⟩ := (S 10).2 h461
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h463.symm.trans h462) (by decide)
  obtain ⟨w, hw, h464⟩ := (S 20).2 h463
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h464.symm.trans h462) (by decide)
  exact absurd (h464.symm.trans h1) (by decide)
  exact absurd (h462.symm.trans h461) (by decide)
  exact absurd (h458.symm.trans s1) (by decide)
  exact absurd (h457.symm.trans s1) (by decide)
  exact absurd (h456.symm.trans h2) (by decide)
  obtain ⟨w, hw, h465⟩ := (S 5).1 h455
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h466⟩ := (S 16).1 h465
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h466.symm.trans h2) (by decide)
  obtain ⟨w, hw, h467⟩ := (S 7).1 h466
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h467.symm.trans h448) (by decide)
  obtain ⟨w, hw, h468⟩ := (S 19).1 h467
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h468.symm.trans h448) (by decide)
  obtain ⟨w, hw, h469⟩ := (S 8).2 h448
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h469.symm.trans h468) (by decide)
  obtain ⟨w, hw, h470⟩ := (S 9).1 h468
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h471⟩ := (S 10).2 h469
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h471.symm.trans h470) (by decide)
  obtain ⟨w, hw, h472⟩ := (S 20).2 h471
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h472.symm.trans h470) (by decide)
  exact absurd (h472.symm.trans h1) (by decide)
  exact absurd (h470.symm.trans h469) (by decide)
  exact absurd (h466.symm.trans s1) (by decide)
  exact absurd (h465.symm.trans s1) (by decide)
  obtain ⟨w, hw, h473⟩ := (S 1).1 h1
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h474⟩ := (S 7).2 h2
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h475⟩ := (S 2).1 h473
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h476⟩ := (S 8).2 h474
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h477⟩ := (S 9).2 h476
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h478⟩ := (S 0).2 h477
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h479⟩ := (S 11).2 h478
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h479.symm.trans h1) (by decide)
  exact absurd (h479.symm.trans h473) (by decide)
  exact absurd (h479.symm.trans s0) (by decide)
  exact absurd (h478.symm.trans s0) (by decide)
  obtain ⟨w, hw, h480⟩ := (S 10).2 h477
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h481⟩ := (S 0).2 h480
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h482⟩ := (S 11).2 h481
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h482.symm.trans h1) (by decide)
  exact absurd (h482.symm.trans h473) (by decide)
  exact absurd (h482.symm.trans s0) (by decide)
  exact absurd (h481.symm.trans s0) (by decide)
  obtain ⟨w, hw, h483⟩ := (S 20).2 h480
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h484⟩ := (S 0).2 h483
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h485⟩ := (S 11).2 h484
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h485.symm.trans h1) (by decide)
  exact absurd (h485.symm.trans h473) (by decide)
  exact absurd (h485.symm.trans s0) (by decide)
  exact absurd (h484.symm.trans s0) (by decide)
  exact absurd (h483.symm.trans h1) (by decide)
  obtain ⟨w, hw, h486⟩ := (S 10).2 h476
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h487⟩ := (S 0).2 h486
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h488⟩ := (S 11).2 h487
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h488.symm.trans h1) (by decide)
  exact absurd (h488.symm.trans h473) (by decide)
  exact absurd (h488.symm.trans s0) (by decide)
  exact absurd (h487.symm.trans s0) (by decide)
  obtain ⟨w, hw, h489⟩ := (S 20).2 h486
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h490⟩ := (S 0).2 h489
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h491⟩ := (S 11).2 h490
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h491.symm.trans h1) (by decide)
  exact absurd (h491.symm.trans h473) (by decide)
  exact absurd (h491.symm.trans s0) (by decide)
  exact absurd (h490.symm.trans s0) (by decide)
  exact absurd (h489.symm.trans h1) (by decide)
  obtain ⟨w, hw, h492⟩ := (S 8).2 h474
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h493⟩ := (S 15).1 h475
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h494⟩ := (S 9).2 h492
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h495⟩ := (S 0).2 h494
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h496⟩ := (S 11).2 h495
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h496.symm.trans h1) (by decide)
  exact absurd (h496.symm.trans h473) (by decide)
  exact absurd (h496.symm.trans s0) (by decide)
  exact absurd (h495.symm.trans s0) (by decide)
  obtain ⟨w, hw, h497⟩ := (S 3).1 h493
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h498⟩ := (S 10).2 h494
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h499⟩ := (S 0).2 h498
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h500⟩ := (S 11).2 h499
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h500.symm.trans h1) (by decide)
  exact absurd (h500.symm.trans h473) (by decide)
  exact absurd (h500.symm.trans s0) (by decide)
  exact absurd (h499.symm.trans s0) (by decide)
  obtain ⟨w, hw, h501⟩ := (S 20).2 h498
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h502⟩ := (S 0).2 h501
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h503⟩ := (S 11).2 h502
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h503.symm.trans h1) (by decide)
  exact absurd (h503.symm.trans h473) (by decide)
  exact absurd (h503.symm.trans s0) (by decide)
  exact absurd (h502.symm.trans s0) (by decide)
  exact absurd (h501.symm.trans h1) (by decide)
  obtain ⟨w, hw, h504⟩ := (S 5).1 h497
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h505⟩ := (S 16).1 h504
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h506⟩ := (S 6).1 h505
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h506.symm.trans h2) (by decide)
  obtain ⟨w, hw, h507⟩ := (S 18).1 h506
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h507.symm.trans h2) (by decide)
  exact absurd (h507.symm.trans h474) (by decide)
  exact absurd (h505.symm.trans h2) (by decide)
  exact absurd (h505.symm.trans s1) (by decide)
  exact absurd (h504.symm.trans s1) (by decide)
  obtain ⟨w, hw, h508⟩ := (S 9).2 h492
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h509⟩ := (S 0).2 h508
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h510⟩ := (S 11).2 h509
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h510.symm.trans h1) (by decide)
  exact absurd (h510.symm.trans h473) (by decide)
  exact absurd (h510.symm.trans s0) (by decide)
  exact absurd (h509.symm.trans s0) (by decide)
  obtain ⟨w, hw, h511⟩ := (S 4).1 h493
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h512⟩ := (S 5).1 h511
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h513⟩ := (S 16).1 h512
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h514⟩ := (S 6).1 h513
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h514.symm.trans h2) (by decide)
  obtain ⟨w, hw, h515⟩ := (S 18).1 h514
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h515.symm.trans h2) (by decide)
  exact absurd (h515.symm.trans h474) (by decide)
  exact absurd (h513.symm.trans h2) (by decide)
  exact absurd (h513.symm.trans s1) (by decide)
  exact absurd (h512.symm.trans s1) (by decide)
  obtain ⟨w, hw, h516⟩ := (S 6).1 h511
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h516.symm.trans h2) (by decide)
  obtain ⟨w, hw, h517⟩ := (S 18).1 h516
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h517.symm.trans h2) (by decide)
  exact absurd (h517.symm.trans h474) (by decide)
  obtain ⟨w, hw, h518⟩ := (S 15).1 h475
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h519⟩ := (S 10).2 h492
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h520⟩ := (S 0).2 h519
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h521⟩ := (S 11).2 h520
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h521.symm.trans h1) (by decide)
  exact absurd (h521.symm.trans h473) (by decide)
  exact absurd (h521.symm.trans s0) (by decide)
  exact absurd (h520.symm.trans s0) (by decide)
  obtain ⟨w, hw, h522⟩ := (S 20).2 h519
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h523⟩ := (S 0).2 h522
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h524⟩ := (S 11).2 h523
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h524.symm.trans h1) (by decide)
  exact absurd (h524.symm.trans h473) (by decide)
  exact absurd (h524.symm.trans s0) (by decide)
  exact absurd (h523.symm.trans s0) (by decide)
  exact absurd (h522.symm.trans h1) (by decide)
  obtain ⟨w, hw, h525⟩ := (S 10).2 h492
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h526⟩ := (S 0).2 h525
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h527⟩ := (S 11).2 h526
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h527.symm.trans h1) (by decide)
  exact absurd (h527.symm.trans h473) (by decide)
  exact absurd (h527.symm.trans s0) (by decide)
  exact absurd (h526.symm.trans s0) (by decide)
  obtain ⟨w, hw, h528⟩ := (S 20).2 h525
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h529⟩ := (S 0).2 h528
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h530⟩ := (S 11).2 h529
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h530.symm.trans h1) (by decide)
  exact absurd (h530.symm.trans h473) (by decide)
  exact absurd (h530.symm.trans s0) (by decide)
  exact absurd (h529.symm.trans s0) (by decide)
  exact absurd (h528.symm.trans h1) (by decide)
  obtain ⟨w, hw, h531⟩ := (S 2).1 h473
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h532⟩ := (S 19).2 h474
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h533⟩ := (S 8).2 h532
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h534⟩ := (S 9).2 h533
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h535⟩ := (S 0).2 h534
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h536⟩ := (S 11).2 h535
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h536.symm.trans h1) (by decide)
  exact absurd (h536.symm.trans h473) (by decide)
  exact absurd (h536.symm.trans s0) (by decide)
  exact absurd (h535.symm.trans s0) (by decide)
  obtain ⟨w, hw, h537⟩ := (S 10).2 h534
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h538⟩ := (S 0).2 h537
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h539⟩ := (S 11).2 h538
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h539.symm.trans h1) (by decide)
  exact absurd (h539.symm.trans h473) (by decide)
  exact absurd (h539.symm.trans s0) (by decide)
  exact absurd (h538.symm.trans s0) (by decide)
  obtain ⟨w, hw, h540⟩ := (S 20).2 h537
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h541⟩ := (S 0).2 h540
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h542⟩ := (S 11).2 h541
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h542.symm.trans h1) (by decide)
  exact absurd (h542.symm.trans h473) (by decide)
  exact absurd (h542.symm.trans s0) (by decide)
  exact absurd (h541.symm.trans s0) (by decide)
  exact absurd (h540.symm.trans h1) (by decide)
  obtain ⟨w, hw, h543⟩ := (S 10).2 h533
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h544⟩ := (S 0).2 h543
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h545⟩ := (S 11).2 h544
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h545.symm.trans h1) (by decide)
  exact absurd (h545.symm.trans h473) (by decide)
  exact absurd (h545.symm.trans s0) (by decide)
  exact absurd (h544.symm.trans s0) (by decide)
  obtain ⟨w, hw, h546⟩ := (S 20).2 h543
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h547⟩ := (S 0).2 h546
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h548⟩ := (S 11).2 h547
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h548.symm.trans h1) (by decide)
  exact absurd (h548.symm.trans h473) (by decide)
  exact absurd (h548.symm.trans s0) (by decide)
  exact absurd (h547.symm.trans s0) (by decide)
  exact absurd (h546.symm.trans h1) (by decide)
  obtain ⟨w, hw, h549⟩ := (S 9).2 h532
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h550⟩ := (S 0).2 h549
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h551⟩ := (S 11).2 h550
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h551.symm.trans h1) (by decide)
  exact absurd (h551.symm.trans h473) (by decide)
  exact absurd (h551.symm.trans s0) (by decide)
  exact absurd (h550.symm.trans s0) (by decide)
  obtain ⟨w, hw, h552⟩ := (S 10).2 h549
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h553⟩ := (S 0).2 h552
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h554⟩ := (S 11).2 h553
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h554.symm.trans h1) (by decide)
  exact absurd (h554.symm.trans h473) (by decide)
  exact absurd (h554.symm.trans s0) (by decide)
  exact absurd (h553.symm.trans s0) (by decide)
  obtain ⟨w, hw, h555⟩ := (S 20).2 h552
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h556⟩ := (S 0).2 h555
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h557⟩ := (S 11).2 h556
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h557.symm.trans h1) (by decide)
  exact absurd (h557.symm.trans h473) (by decide)
  exact absurd (h557.symm.trans s0) (by decide)
  exact absurd (h556.symm.trans s0) (by decide)
  exact absurd (h555.symm.trans h1) (by decide)
  obtain ⟨w, hw, h558⟩ := (S 19).2 h474
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h559⟩ := (S 15).1 h531
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h560⟩ := (S 8).2 h558
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h561⟩ := (S 3).1 h559
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h562⟩ := (S 9).2 h560
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h563⟩ := (S 0).2 h562
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h564⟩ := (S 11).2 h563
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h564.symm.trans h1) (by decide)
  exact absurd (h564.symm.trans h473) (by decide)
  exact absurd (h564.symm.trans s0) (by decide)
  exact absurd (h563.symm.trans s0) (by decide)
  obtain ⟨w, hw, h565⟩ := (S 4).1 h561
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h566⟩ := (S 5).1 h565
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h567⟩ := (S 16).1 h566
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h568⟩ := (S 6).1 h567
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h568.symm.trans h2) (by decide)
  obtain ⟨w, hw, h569⟩ := (S 18).1 h568
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h569.symm.trans h2) (by decide)
  exact absurd (h569.symm.trans h558) (by decide)
  exact absurd (h567.symm.trans h2) (by decide)
  exact absurd (h567.symm.trans s1) (by decide)
  exact absurd (h566.symm.trans s1) (by decide)
  obtain ⟨w, hw, h570⟩ := (S 6).1 h565
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h570.symm.trans h2) (by decide)
  obtain ⟨w, hw, h571⟩ := (S 18).1 h570
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h571.symm.trans h2) (by decide)
  exact absurd (h571.symm.trans h558) (by decide)
  obtain ⟨w, hw, h572⟩ := (S 5).1 h561
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h573⟩ := (S 16).1 h572
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h574⟩ := (S 6).1 h573
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h574.symm.trans h2) (by decide)
  obtain ⟨w, hw, h575⟩ := (S 18).1 h574
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h575.symm.trans h2) (by decide)
  exact absurd (h575.symm.trans h558) (by decide)
  exact absurd (h573.symm.trans h2) (by decide)
  exact absurd (h573.symm.trans s1) (by decide)
  exact absurd (h572.symm.trans s1) (by decide)
  obtain ⟨w, hw, h576⟩ := (S 3).1 h559
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h577⟩ := (S 10).2 h560
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h578⟩ := (S 0).2 h577
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h579⟩ := (S 11).2 h578
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h579.symm.trans h1) (by decide)
  exact absurd (h579.symm.trans h473) (by decide)
  exact absurd (h579.symm.trans s0) (by decide)
  exact absurd (h578.symm.trans s0) (by decide)
  obtain ⟨w, hw, h580⟩ := (S 20).2 h577
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h581⟩ := (S 0).2 h580
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h582⟩ := (S 11).2 h581
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h582.symm.trans h1) (by decide)
  exact absurd (h582.symm.trans h473) (by decide)
  exact absurd (h582.symm.trans s0) (by decide)
  exact absurd (h581.symm.trans s0) (by decide)
  exact absurd (h580.symm.trans h1) (by decide)
  obtain ⟨w, hw, h583⟩ := (S 5).1 h576
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h584⟩ := (S 16).1 h583
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h585⟩ := (S 6).1 h584
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h585.symm.trans h2) (by decide)
  obtain ⟨w, hw, h586⟩ := (S 18).1 h585
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h586.symm.trans h2) (by decide)
  exact absurd (h586.symm.trans h558) (by decide)
  exact absurd (h584.symm.trans h2) (by decide)
  exact absurd (h584.symm.trans s1) (by decide)
  exact absurd (h583.symm.trans s1) (by decide)
  obtain ⟨w, hw, h587⟩ := (S 8).2 h558
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h588⟩ := (S 4).1 h559
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h589⟩ := (S 5).1 h588
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h590⟩ := (S 16).1 h589
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h591⟩ := (S 6).1 h590
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h591.symm.trans h2) (by decide)
  obtain ⟨w, hw, h592⟩ := (S 18).1 h591
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h592.symm.trans h2) (by decide)
  exact absurd (h592.symm.trans h558) (by decide)
  exact absurd (h590.symm.trans h2) (by decide)
  exact absurd (h590.symm.trans s1) (by decide)
  exact absurd (h589.symm.trans s1) (by decide)
  obtain ⟨w, hw, h593⟩ := (S 6).1 h588
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h593.symm.trans h2) (by decide)
  obtain ⟨w, hw, h594⟩ := (S 18).1 h593
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h594.symm.trans h2) (by decide)
  exact absurd (h594.symm.trans h558) (by decide)
  obtain ⟨w, hw, h595⟩ := (S 4).1 h559
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h596⟩ := (S 5).1 h595
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h597⟩ := (S 16).1 h596
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h598⟩ := (S 6).1 h597
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h598.symm.trans h2) (by decide)
  obtain ⟨w, hw, h599⟩ := (S 18).1 h598
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h599.symm.trans h2) (by decide)
  exact absurd (h599.symm.trans h558) (by decide)
  exact absurd (h597.symm.trans h2) (by decide)
  exact absurd (h597.symm.trans s1) (by decide)
  exact absurd (h596.symm.trans s1) (by decide)
  obtain ⟨w, hw, h600⟩ := (S 6).1 h595
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h600.symm.trans h2) (by decide)
  obtain ⟨w, hw, h601⟩ := (S 18).1 h600
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h601.symm.trans h2) (by decide)
  exact absurd (h601.symm.trans h558) (by decide)
  obtain ⟨w, hw, h602⟩ := (S 15).1 h531
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h603⟩ := (S 9).2 h558
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h604⟩ := (S 0).2 h603
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h605⟩ := (S 11).2 h604
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h605.symm.trans h1) (by decide)
  exact absurd (h605.symm.trans h473) (by decide)
  exact absurd (h605.symm.trans s0) (by decide)
  exact absurd (h604.symm.trans s0) (by decide)
  obtain ⟨w, hw, h606⟩ := (S 3).1 h602
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h607⟩ := (S 10).2 h603
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h608⟩ := (S 0).2 h607
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h609⟩ := (S 11).2 h608
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h609.symm.trans h1) (by decide)
  exact absurd (h609.symm.trans h473) (by decide)
  exact absurd (h609.symm.trans s0) (by decide)
  exact absurd (h608.symm.trans s0) (by decide)
  obtain ⟨w, hw, h610⟩ := (S 20).2 h607
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h611⟩ := (S 0).2 h610
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h612⟩ := (S 11).2 h611
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h612.symm.trans h1) (by decide)
  exact absurd (h612.symm.trans h473) (by decide)
  exact absurd (h612.symm.trans s0) (by decide)
  exact absurd (h611.symm.trans s0) (by decide)
  exact absurd (h610.symm.trans h1) (by decide)
  obtain ⟨w, hw, h613⟩ := (S 5).1 h606
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h614⟩ := (S 16).1 h613
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h615⟩ := (S 6).1 h614
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h615.symm.trans h2) (by decide)
  obtain ⟨w, hw, h616⟩ := (S 18).1 h615
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h616.symm.trans h2) (by decide)
  obtain ⟨w, hw, h617⟩ := (S 8).1 h616
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h617.symm.trans h558) (by decide)
  exact absurd (h617.symm.trans h603) (by decide)
  exact absurd (h614.symm.trans h2) (by decide)
  exact absurd (h614.symm.trans s1) (by decide)
  exact absurd (h613.symm.trans s1) (by decide)
  obtain ⟨w, hw, h618⟩ := (S 9).2 h558
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h619⟩ := (S 0).2 h618
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h620⟩ := (S 11).2 h619
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h620.symm.trans h1) (by decide)
  exact absurd (h620.symm.trans h473) (by decide)
  exact absurd (h620.symm.trans s0) (by decide)
  exact absurd (h619.symm.trans s0) (by decide)
  obtain ⟨w, hw, h621⟩ := (S 4).1 h602
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h622⟩ := (S 5).1 h621
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h623⟩ := (S 16).1 h622
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h624⟩ := (S 6).1 h623
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h624.symm.trans h2) (by decide)
  obtain ⟨w, hw, h625⟩ := (S 18).1 h624
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h625.symm.trans h2) (by decide)
  obtain ⟨w, hw, h626⟩ := (S 8).1 h625
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h626.symm.trans h558) (by decide)
  exact absurd (h626.symm.trans h618) (by decide)
  exact absurd (h623.symm.trans h2) (by decide)
  exact absurd (h623.symm.trans s1) (by decide)
  exact absurd (h622.symm.trans s1) (by decide)
  obtain ⟨w, hw, h627⟩ := (S 6).1 h621
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h627.symm.trans h2) (by decide)
  obtain ⟨w, hw, h628⟩ := (S 18).1 h627
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h628.symm.trans h2) (by decide)
  obtain ⟨w, hw, h629⟩ := (S 8).1 h628
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h629.symm.trans h558) (by decide)
  exact absurd (h629.symm.trans h618) (by decide)
  obtain ⟨w, hw, h630⟩ := (S 7).2 h2
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h631⟩ := (S 13).1 h473
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h632⟩ := (S 8).2 h630
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h633⟩ := (S 2).1 h631
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h634⟩ := (S 9).2 h632
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h635⟩ := (S 0).2 h634
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h636⟩ := (S 11).2 h635
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h636.symm.trans h1) (by decide)
  exact absurd (h636.symm.trans h631) (by decide)
  exact absurd (h636.symm.trans s0) (by decide)
  exact absurd (h635.symm.trans s0) (by decide)
  obtain ⟨w, hw, h637⟩ := (S 10).2 h634
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h638⟩ := (S 0).2 h637
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h639⟩ := (S 11).2 h638
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h639.symm.trans h1) (by decide)
  exact absurd (h639.symm.trans h631) (by decide)
  exact absurd (h639.symm.trans s0) (by decide)
  exact absurd (h638.symm.trans s0) (by decide)
  obtain ⟨w, hw, h640⟩ := (S 20).2 h637
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h641⟩ := (S 0).2 h640
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h642⟩ := (S 11).2 h641
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h642.symm.trans h1) (by decide)
  exact absurd (h642.symm.trans h631) (by decide)
  exact absurd (h642.symm.trans s0) (by decide)
  exact absurd (h641.symm.trans s0) (by decide)
  exact absurd (h640.symm.trans h1) (by decide)
  obtain ⟨w, hw, h643⟩ := (S 9).2 h632
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h644⟩ := (S 0).2 h643
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h645⟩ := (S 11).2 h644
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h645.symm.trans h1) (by decide)
  exact absurd (h645.symm.trans h631) (by decide)
  exact absurd (h645.symm.trans s0) (by decide)
  exact absurd (h644.symm.trans s0) (by decide)
  obtain ⟨w, hw, h646⟩ := (S 15).1 h633
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h647⟩ := (S 10).2 h643
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h648⟩ := (S 0).2 h647
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h649⟩ := (S 11).2 h648
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h649.symm.trans h1) (by decide)
  exact absurd (h649.symm.trans h631) (by decide)
  exact absurd (h649.symm.trans s0) (by decide)
  exact absurd (h648.symm.trans s0) (by decide)
  obtain ⟨w, hw, h650⟩ := (S 20).2 h647
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h651⟩ := (S 0).2 h650
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h652⟩ := (S 11).2 h651
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h652.symm.trans h1) (by decide)
  exact absurd (h652.symm.trans h631) (by decide)
  exact absurd (h652.symm.trans s0) (by decide)
  exact absurd (h651.symm.trans s0) (by decide)
  exact absurd (h650.symm.trans h1) (by decide)
  obtain ⟨w, hw, h653⟩ := (S 10).2 h643
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h654⟩ := (S 0).2 h653
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h655⟩ := (S 11).2 h654
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h655.symm.trans h1) (by decide)
  exact absurd (h655.symm.trans h631) (by decide)
  exact absurd (h655.symm.trans s0) (by decide)
  exact absurd (h654.symm.trans s0) (by decide)
  obtain ⟨w, hw, h656⟩ := (S 20).2 h653
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h657⟩ := (S 0).2 h656
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h658⟩ := (S 11).2 h657
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h658.symm.trans h1) (by decide)
  exact absurd (h658.symm.trans h631) (by decide)
  exact absurd (h658.symm.trans s0) (by decide)
  exact absurd (h657.symm.trans s0) (by decide)
  exact absurd (h656.symm.trans h1) (by decide)
  obtain ⟨w, hw, h659⟩ := (S 2).1 h631
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h660⟩ := (S 10).2 h632
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h661⟩ := (S 0).2 h660
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h662⟩ := (S 11).2 h661
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h662.symm.trans h1) (by decide)
  exact absurd (h662.symm.trans h631) (by decide)
  exact absurd (h662.symm.trans s0) (by decide)
  exact absurd (h661.symm.trans s0) (by decide)
  obtain ⟨w, hw, h663⟩ := (S 20).2 h660
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h664⟩ := (S 0).2 h663
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h665⟩ := (S 11).2 h664
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h665.symm.trans h1) (by decide)
  exact absurd (h665.symm.trans h631) (by decide)
  exact absurd (h665.symm.trans s0) (by decide)
  exact absurd (h664.symm.trans s0) (by decide)
  exact absurd (h663.symm.trans h1) (by decide)
  obtain ⟨w, hw, h666⟩ := (S 10).2 h632
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h667⟩ := (S 0).2 h666
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h668⟩ := (S 11).2 h667
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h668.symm.trans h1) (by decide)
  exact absurd (h668.symm.trans h631) (by decide)
  exact absurd (h668.symm.trans s0) (by decide)
  exact absurd (h667.symm.trans s0) (by decide)
  obtain ⟨w, hw, h669⟩ := (S 20).2 h666
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h670⟩ := (S 0).2 h669
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h671⟩ := (S 11).2 h670
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h671.symm.trans h1) (by decide)
  exact absurd (h671.symm.trans h631) (by decide)
  exact absurd (h671.symm.trans s0) (by decide)
  exact absurd (h670.symm.trans s0) (by decide)
  exact absurd (h669.symm.trans h1) (by decide)
  obtain ⟨w, hw, h672⟩ := (S 8).2 h630
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h673⟩ := (S 3).1 h631
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h674⟩ := (S 9).2 h672
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h675⟩ := (S 0).2 h674
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h676⟩ := (S 11).2 h675
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h676.symm.trans h1) (by decide)
  obtain ⟨w, hw, h677⟩ := (S 4).1 h673
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h678⟩ := (S 5).1 h677
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h679⟩ := (S 16).1 h678
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h680⟩ := (S 6).1 h679
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h680.symm.trans h2) (by decide)
  obtain ⟨w, hw, h681⟩ := (S 18).1 h680
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h681.symm.trans h2) (by decide)
  exact absurd (h681.symm.trans h630) (by decide)
  exact absurd (h679.symm.trans h2) (by decide)
  exact absurd (h679.symm.trans s1) (by decide)
  exact absurd (h678.symm.trans s1) (by decide)
  obtain ⟨w, hw, h682⟩ := (S 6).1 h677
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h682.symm.trans h2) (by decide)
  obtain ⟨w, hw, h683⟩ := (S 18).1 h682
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h683.symm.trans h2) (by decide)
  exact absurd (h683.symm.trans h630) (by decide)
  exact absurd (h676.symm.trans s0) (by decide)
  exact absurd (h675.symm.trans s0) (by decide)
  obtain ⟨w, hw, h684⟩ := (S 4).1 h673
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h685⟩ := (S 5).1 h684
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h686⟩ := (S 16).1 h685
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h687⟩ := (S 6).1 h686
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h687.symm.trans h2) (by decide)
  obtain ⟨w, hw, h688⟩ := (S 18).1 h687
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h688.symm.trans h2) (by decide)
  exact absurd (h688.symm.trans h630) (by decide)
  exact absurd (h686.symm.trans h2) (by decide)
  exact absurd (h686.symm.trans s1) (by decide)
  exact absurd (h685.symm.trans s1) (by decide)
  obtain ⟨w, hw, h689⟩ := (S 6).1 h684
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h689.symm.trans h2) (by decide)
  obtain ⟨w, hw, h690⟩ := (S 18).1 h689
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h690.symm.trans h2) (by decide)
  exact absurd (h690.symm.trans h630) (by decide)
  obtain ⟨w, hw, h691⟩ := (S 5).1 h673
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h692⟩ := (S 16).1 h691
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h693⟩ := (S 6).1 h692
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h693.symm.trans h2) (by decide)
  obtain ⟨w, hw, h694⟩ := (S 18).1 h693
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h694.symm.trans h2) (by decide)
  exact absurd (h694.symm.trans h630) (by decide)
  exact absurd (h692.symm.trans h2) (by decide)
  exact absurd (h692.symm.trans s1) (by decide)
  exact absurd (h691.symm.trans s1) (by decide)
  obtain ⟨w, hw, h695⟩ := (S 3).1 h631
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h696⟩ := (S 10).2 h672
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h697⟩ := (S 0).2 h696
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h698⟩ := (S 11).2 h697
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h698.symm.trans h1) (by decide)
  obtain ⟨w, hw, h699⟩ := (S 4).1 h695
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h700⟩ := (S 5).1 h699
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h701⟩ := (S 16).1 h700
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h702⟩ := (S 6).1 h701
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h702.symm.trans h2) (by decide)
  obtain ⟨w, hw, h703⟩ := (S 18).1 h702
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h703.symm.trans h2) (by decide)
  exact absurd (h703.symm.trans h630) (by decide)
  exact absurd (h701.symm.trans h2) (by decide)
  exact absurd (h701.symm.trans s1) (by decide)
  exact absurd (h700.symm.trans s1) (by decide)
  obtain ⟨w, hw, h704⟩ := (S 6).1 h699
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h704.symm.trans h2) (by decide)
  obtain ⟨w, hw, h705⟩ := (S 18).1 h704
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h705.symm.trans h2) (by decide)
  exact absurd (h705.symm.trans h630) (by decide)
  exact absurd (h698.symm.trans s0) (by decide)
  exact absurd (h697.symm.trans s0) (by decide)
  obtain ⟨w, hw, h706⟩ := (S 20).2 h696
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h707⟩ := (S 0).2 h706
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h708⟩ := (S 11).2 h707
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h708.symm.trans h1) (by decide)
  obtain ⟨w, hw, h709⟩ := (S 4).1 h695
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h710⟩ := (S 5).1 h709
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h711⟩ := (S 16).1 h710
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h712⟩ := (S 6).1 h711
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h712.symm.trans h2) (by decide)
  obtain ⟨w, hw, h713⟩ := (S 18).1 h712
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h713.symm.trans h2) (by decide)
  exact absurd (h713.symm.trans h630) (by decide)
  exact absurd (h711.symm.trans h2) (by decide)
  exact absurd (h711.symm.trans s1) (by decide)
  exact absurd (h710.symm.trans s1) (by decide)
  obtain ⟨w, hw, h714⟩ := (S 6).1 h709
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h714.symm.trans h2) (by decide)
  obtain ⟨w, hw, h715⟩ := (S 18).1 h714
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h715.symm.trans h2) (by decide)
  exact absurd (h715.symm.trans h630) (by decide)
  exact absurd (h708.symm.trans s0) (by decide)
  exact absurd (h707.symm.trans s0) (by decide)
  exact absurd (h706.symm.trans h1) (by decide)
  obtain ⟨w, hw, h716⟩ := (S 5).1 h695
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h717⟩ := (S 16).1 h716
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h718⟩ := (S 6).1 h717
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h718.symm.trans h2) (by decide)
  obtain ⟨w, hw, h719⟩ := (S 18).1 h718
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h719.symm.trans h2) (by decide)
  exact absurd (h719.symm.trans h630) (by decide)
  exact absurd (h717.symm.trans h2) (by decide)
  exact absurd (h717.symm.trans s1) (by decide)
  exact absurd (h716.symm.trans s1) (by decide)
  obtain ⟨w, hw, h720⟩ := (S 13).1 h473
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h721⟩ := (S 19).2 h630
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h722⟩ := (S 2).1 h720
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h723⟩ := (S 8).2 h721
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h724⟩ := (S 9).2 h723
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h725⟩ := (S 0).2 h724
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h726⟩ := (S 11).2 h725
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h726.symm.trans h1) (by decide)
  exact absurd (h726.symm.trans h720) (by decide)
  exact absurd (h726.symm.trans s0) (by decide)
  exact absurd (h725.symm.trans s0) (by decide)
  obtain ⟨w, hw, h727⟩ := (S 10).2 h724
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h728⟩ := (S 0).2 h727
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h729⟩ := (S 11).2 h728
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h729.symm.trans h1) (by decide)
  exact absurd (h729.symm.trans h720) (by decide)
  exact absurd (h729.symm.trans s0) (by decide)
  exact absurd (h728.symm.trans s0) (by decide)
  obtain ⟨w, hw, h730⟩ := (S 20).2 h727
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h731⟩ := (S 0).2 h730
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h732⟩ := (S 11).2 h731
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h732.symm.trans h1) (by decide)
  exact absurd (h732.symm.trans h720) (by decide)
  exact absurd (h732.symm.trans s0) (by decide)
  exact absurd (h731.symm.trans s0) (by decide)
  exact absurd (h730.symm.trans h1) (by decide)
  obtain ⟨w, hw, h733⟩ := (S 10).2 h723
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h734⟩ := (S 0).2 h733
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h735⟩ := (S 11).2 h734
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h735.symm.trans h1) (by decide)
  exact absurd (h735.symm.trans h720) (by decide)
  exact absurd (h735.symm.trans s0) (by decide)
  exact absurd (h734.symm.trans s0) (by decide)
  obtain ⟨w, hw, h736⟩ := (S 20).2 h733
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h737⟩ := (S 0).2 h736
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h738⟩ := (S 11).2 h737
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h738.symm.trans h1) (by decide)
  exact absurd (h738.symm.trans h720) (by decide)
  exact absurd (h738.symm.trans s0) (by decide)
  exact absurd (h737.symm.trans s0) (by decide)
  exact absurd (h736.symm.trans h1) (by decide)
  obtain ⟨w, hw, h739⟩ := (S 8).2 h721
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h740⟩ := (S 15).1 h722
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h741⟩ := (S 9).2 h739
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h742⟩ := (S 0).2 h741
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h743⟩ := (S 11).2 h742
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h743.symm.trans h1) (by decide)
  exact absurd (h743.symm.trans h720) (by decide)
  exact absurd (h743.symm.trans s0) (by decide)
  exact absurd (h742.symm.trans s0) (by decide)
  obtain ⟨w, hw, h744⟩ := (S 3).1 h740
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h745⟩ := (S 10).2 h741
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h746⟩ := (S 0).2 h745
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h747⟩ := (S 11).2 h746
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h747.symm.trans h1) (by decide)
  exact absurd (h747.symm.trans h720) (by decide)
  exact absurd (h747.symm.trans s0) (by decide)
  exact absurd (h746.symm.trans s0) (by decide)
  obtain ⟨w, hw, h748⟩ := (S 20).2 h745
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h749⟩ := (S 0).2 h748
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h750⟩ := (S 11).2 h749
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h750.symm.trans h1) (by decide)
  exact absurd (h750.symm.trans h720) (by decide)
  exact absurd (h750.symm.trans s0) (by decide)
  exact absurd (h749.symm.trans s0) (by decide)
  exact absurd (h748.symm.trans h1) (by decide)
  obtain ⟨w, hw, h751⟩ := (S 5).1 h744
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h752⟩ := (S 16).1 h751
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h753⟩ := (S 6).1 h752
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h753.symm.trans h2) (by decide)
  obtain ⟨w, hw, h754⟩ := (S 18).1 h753
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h754.symm.trans h2) (by decide)
  exact absurd (h754.symm.trans h721) (by decide)
  exact absurd (h752.symm.trans h2) (by decide)
  exact absurd (h752.symm.trans s1) (by decide)
  exact absurd (h751.symm.trans s1) (by decide)
  obtain ⟨w, hw, h755⟩ := (S 9).2 h739
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h756⟩ := (S 0).2 h755
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h757⟩ := (S 11).2 h756
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h757.symm.trans h1) (by decide)
  exact absurd (h757.symm.trans h720) (by decide)
  exact absurd (h757.symm.trans s0) (by decide)
  exact absurd (h756.symm.trans s0) (by decide)
  obtain ⟨w, hw, h758⟩ := (S 4).1 h740
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h759⟩ := (S 5).1 h758
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h760⟩ := (S 16).1 h759
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h761⟩ := (S 6).1 h760
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h761.symm.trans h2) (by decide)
  obtain ⟨w, hw, h762⟩ := (S 18).1 h761
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h762.symm.trans h2) (by decide)
  exact absurd (h762.symm.trans h721) (by decide)
  exact absurd (h760.symm.trans h2) (by decide)
  exact absurd (h760.symm.trans s1) (by decide)
  exact absurd (h759.symm.trans s1) (by decide)
  obtain ⟨w, hw, h763⟩ := (S 6).1 h758
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h763.symm.trans h2) (by decide)
  obtain ⟨w, hw, h764⟩ := (S 18).1 h763
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h764.symm.trans h2) (by decide)
  exact absurd (h764.symm.trans h721) (by decide)
  obtain ⟨w, hw, h765⟩ := (S 15).1 h722
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h766⟩ := (S 10).2 h739
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h767⟩ := (S 0).2 h766
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h768⟩ := (S 11).2 h767
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h768.symm.trans h1) (by decide)
  exact absurd (h768.symm.trans h720) (by decide)
  exact absurd (h768.symm.trans s0) (by decide)
  exact absurd (h767.symm.trans s0) (by decide)
  obtain ⟨w, hw, h769⟩ := (S 20).2 h766
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h770⟩ := (S 0).2 h769
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h771⟩ := (S 11).2 h770
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h771.symm.trans h1) (by decide)
  exact absurd (h771.symm.trans h720) (by decide)
  exact absurd (h771.symm.trans s0) (by decide)
  exact absurd (h770.symm.trans s0) (by decide)
  exact absurd (h769.symm.trans h1) (by decide)
  obtain ⟨w, hw, h772⟩ := (S 10).2 h739
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h773⟩ := (S 0).2 h772
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h774⟩ := (S 11).2 h773
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h774.symm.trans h1) (by decide)
  exact absurd (h774.symm.trans h720) (by decide)
  exact absurd (h774.symm.trans s0) (by decide)
  exact absurd (h773.symm.trans s0) (by decide)
  obtain ⟨w, hw, h775⟩ := (S 20).2 h772
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h776⟩ := (S 0).2 h775
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h777⟩ := (S 11).2 h776
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h777.symm.trans h1) (by decide)
  exact absurd (h777.symm.trans h720) (by decide)
  exact absurd (h777.symm.trans s0) (by decide)
  exact absurd (h776.symm.trans s0) (by decide)
  exact absurd (h775.symm.trans h1) (by decide)
  obtain ⟨w, hw, h778⟩ := (S 2).1 h720
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h779⟩ := (S 9).2 h721
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h780⟩ := (S 0).2 h779
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h781⟩ := (S 11).2 h780
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h781.symm.trans h1) (by decide)
  exact absurd (h781.symm.trans h720) (by decide)
  exact absurd (h781.symm.trans s0) (by decide)
  exact absurd (h780.symm.trans s0) (by decide)
  obtain ⟨w, hw, h782⟩ := (S 10).2 h779
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h783⟩ := (S 0).2 h782
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h784⟩ := (S 11).2 h783
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h784.symm.trans h1) (by decide)
  exact absurd (h784.symm.trans h720) (by decide)
  exact absurd (h784.symm.trans s0) (by decide)
  exact absurd (h783.symm.trans s0) (by decide)
  obtain ⟨w, hw, h785⟩ := (S 20).2 h782
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h786⟩ := (S 0).2 h785
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h787⟩ := (S 11).2 h786
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h787.symm.trans h1) (by decide)
  exact absurd (h787.symm.trans h720) (by decide)
  exact absurd (h787.symm.trans s0) (by decide)
  exact absurd (h786.symm.trans s0) (by decide)
  exact absurd (h785.symm.trans h1) (by decide)
  obtain ⟨w, hw, h788⟩ := (S 9).2 h721
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h789⟩ := (S 0).2 h788
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h790⟩ := (S 11).2 h789
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h790.symm.trans h1) (by decide)
  exact absurd (h790.symm.trans h720) (by decide)
  exact absurd (h790.symm.trans s0) (by decide)
  exact absurd (h789.symm.trans s0) (by decide)
  obtain ⟨w, hw, h791⟩ := (S 15).1 h778
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h792⟩ := (S 10).2 h788
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h793⟩ := (S 0).2 h792
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h794⟩ := (S 11).2 h793
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h794.symm.trans h1) (by decide)
  exact absurd (h794.symm.trans h720) (by decide)
  exact absurd (h794.symm.trans s0) (by decide)
  exact absurd (h793.symm.trans s0) (by decide)
  obtain ⟨w, hw, h795⟩ := (S 20).2 h792
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h796⟩ := (S 0).2 h795
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h797⟩ := (S 11).2 h796
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h797.symm.trans h1) (by decide)
  exact absurd (h797.symm.trans h720) (by decide)
  exact absurd (h797.symm.trans s0) (by decide)
  exact absurd (h796.symm.trans s0) (by decide)
  exact absurd (h795.symm.trans h1) (by decide)
  obtain ⟨w, hw, h798⟩ := (S 10).2 h788
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h799⟩ := (S 0).2 h798
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h800⟩ := (S 11).2 h799
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h800.symm.trans h1) (by decide)
  exact absurd (h800.symm.trans h720) (by decide)
  exact absurd (h800.symm.trans s0) (by decide)
  exact absurd (h799.symm.trans s0) (by decide)
  obtain ⟨w, hw, h801⟩ := (S 20).2 h798
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h802⟩ := (S 0).2 h801
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h803⟩ := (S 11).2 h802
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h803.symm.trans h1) (by decide)
  exact absurd (h803.symm.trans h720) (by decide)
  exact absurd (h803.symm.trans s0) (by decide)
  exact absurd (h802.symm.trans s0) (by decide)
  exact absurd (h801.symm.trans h1) (by decide)
  obtain ⟨w, hw, h804⟩ := (S 19).2 h630
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h805⟩ := (S 3).1 h720
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h806⟩ := (S 8).2 h804
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h807⟩ := (S 4).1 h805
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h808⟩ := (S 5).1 h807
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h809⟩ := (S 16).1 h808
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h810⟩ := (S 6).1 h809
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h810.symm.trans h2) (by decide)
  obtain ⟨w, hw, h811⟩ := (S 18).1 h810
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h811.symm.trans h2) (by decide)
  exact absurd (h811.symm.trans h804) (by decide)
  exact absurd (h809.symm.trans h2) (by decide)
  exact absurd (h809.symm.trans s1) (by decide)
  exact absurd (h808.symm.trans s1) (by decide)
  obtain ⟨w, hw, h812⟩ := (S 6).1 h807
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h812.symm.trans h2) (by decide)
  obtain ⟨w, hw, h813⟩ := (S 18).1 h812
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h813.symm.trans h2) (by decide)
  exact absurd (h813.symm.trans h804) (by decide)
  obtain ⟨w, hw, h814⟩ := (S 4).1 h805
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h815⟩ := (S 5).1 h814
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h816⟩ := (S 16).1 h815
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h817⟩ := (S 6).1 h816
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h817.symm.trans h2) (by decide)
  obtain ⟨w, hw, h818⟩ := (S 18).1 h817
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h818.symm.trans h2) (by decide)
  exact absurd (h818.symm.trans h804) (by decide)
  exact absurd (h816.symm.trans h2) (by decide)
  exact absurd (h816.symm.trans s1) (by decide)
  exact absurd (h815.symm.trans s1) (by decide)
  obtain ⟨w, hw, h819⟩ := (S 6).1 h814
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h819.symm.trans h2) (by decide)
  obtain ⟨w, hw, h820⟩ := (S 18).1 h819
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h820.symm.trans h2) (by decide)
  exact absurd (h820.symm.trans h804) (by decide)
  obtain ⟨w, hw, h821⟩ := (S 5).1 h805
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h822⟩ := (S 16).1 h821
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h823⟩ := (S 6).1 h822
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h823.symm.trans h2) (by decide)
  obtain ⟨w, hw, h824⟩ := (S 18).1 h823
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h824.symm.trans h2) (by decide)
  exact absurd (h824.symm.trans h804) (by decide)
  exact absurd (h822.symm.trans h2) (by decide)
  exact absurd (h822.symm.trans s1) (by decide)
  exact absurd (h821.symm.trans s1) (by decide)
  obtain ⟨w, hw, h825⟩ := (S 3).1 h720
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h826⟩ := (S 9).2 h804
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h827⟩ := (S 0).2 h826
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h828⟩ := (S 11).2 h827
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h828.symm.trans h1) (by decide)
  obtain ⟨w, hw, h829⟩ := (S 4).1 h825
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h830⟩ := (S 5).1 h829
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h831⟩ := (S 16).1 h830
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h832⟩ := (S 6).1 h831
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h832.symm.trans h2) (by decide)
  obtain ⟨w, hw, h833⟩ := (S 18).1 h832
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h833.symm.trans h2) (by decide)
  obtain ⟨w, hw, h834⟩ := (S 8).1 h833
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h834.symm.trans h804) (by decide)
  obtain ⟨w, hw, h835⟩ := (S 10).1 h834
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h835.symm.trans h826) (by decide)
  obtain ⟨w, hw, h836⟩ := (S 2).2 h828
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h837⟩ := (S 14).2 h836
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h837.symm.trans h720) (by decide)
  exact absurd (h837.symm.trans h825) (by decide)
  obtain ⟨w, hw, h838⟩ := (S 15).2 h837
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h838.symm.trans h720) (by decide)
  exact absurd (h838.symm.trans h825) (by decide)
  obtain ⟨w, hw, h839⟩ := (S 15).2 h836
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h839.symm.trans h720) (by decide)
  exact absurd (h839.symm.trans h825) (by decide)
  exact absurd (h831.symm.trans h2) (by decide)
  exact absurd (h831.symm.trans s1) (by decide)
  exact absurd (h830.symm.trans s1) (by decide)
  obtain ⟨w, hw, h840⟩ := (S 6).1 h829
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h840.symm.trans h2) (by decide)
  obtain ⟨w, hw, h841⟩ := (S 18).1 h840
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h841.symm.trans h2) (by decide)
  obtain ⟨w, hw, h842⟩ := (S 8).1 h841
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h842.symm.trans h804) (by decide)
  obtain ⟨w, hw, h843⟩ := (S 10).1 h842
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h843.symm.trans h826) (by decide)
  obtain ⟨w, hw, h844⟩ := (S 2).2 h828
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h845⟩ := (S 14).2 h844
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h845.symm.trans h720) (by decide)
  exact absurd (h845.symm.trans h825) (by decide)
  obtain ⟨w, hw, h846⟩ := (S 15).2 h845
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h846.symm.trans h720) (by decide)
  exact absurd (h846.symm.trans h825) (by decide)
  obtain ⟨w, hw, h847⟩ := (S 15).2 h844
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h847.symm.trans h720) (by decide)
  exact absurd (h847.symm.trans h825) (by decide)
  exact absurd (h828.symm.trans s0) (by decide)
  exact absurd (h827.symm.trans s0) (by decide)
  obtain ⟨w, hw, h848⟩ := (S 4).1 h825
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h849⟩ := (S 5).1 h848
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h850⟩ := (S 16).1 h849
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h851⟩ := (S 6).1 h850
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h851.symm.trans h2) (by decide)
  obtain ⟨w, hw, h852⟩ := (S 18).1 h851
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h852.symm.trans h2) (by decide)
  obtain ⟨w, hw, h853⟩ := (S 8).1 h852
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h853.symm.trans h804) (by decide)
  exact absurd (h853.symm.trans h826) (by decide)
  exact absurd (h850.symm.trans h2) (by decide)
  exact absurd (h850.symm.trans s1) (by decide)
  exact absurd (h849.symm.trans s1) (by decide)
  obtain ⟨w, hw, h854⟩ := (S 6).1 h848
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h854.symm.trans h2) (by decide)
  obtain ⟨w, hw, h855⟩ := (S 18).1 h854
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h855.symm.trans h2) (by decide)
  obtain ⟨w, hw, h856⟩ := (S 8).1 h855
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h856.symm.trans h804) (by decide)
  exact absurd (h856.symm.trans h826) (by decide)
  obtain ⟨w, hw, h857⟩ := (S 5).1 h825
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h858⟩ := (S 16).1 h857
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h859⟩ := (S 6).1 h858
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h859.symm.trans h2) (by decide)
  obtain ⟨w, hw, h860⟩ := (S 18).1 h859
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h860.symm.trans h2) (by decide)
  obtain ⟨w, hw, h861⟩ := (S 8).1 h860
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h861.symm.trans h804) (by decide)
  obtain ⟨w, hw, h862⟩ := (S 9).2 h804
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h863⟩ := (S 10).1 h861
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h863.symm.trans h862) (by decide)
  obtain ⟨w, hw, h864⟩ := (S 0).2 h862
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h865⟩ := (S 11).2 h864
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h865.symm.trans h1) (by decide)
  obtain ⟨w, hw, h866⟩ := (S 2).2 h865
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h867⟩ := (S 14).2 h866
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h867.symm.trans h720) (by decide)
  obtain ⟨w, hw, h868⟩ := (S 4).2 h867
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h868.symm.trans h825) (by decide)
  exact absurd (h868.symm.trans h858) (by decide)
  obtain ⟨w, hw, h869⟩ := (S 15).2 h867
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h869.symm.trans h720) (by decide)
  obtain ⟨w, hw, h870⟩ := (S 4).2 h869
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h870.symm.trans h825) (by decide)
  exact absurd (h870.symm.trans h858) (by decide)
  obtain ⟨w, hw, h871⟩ := (S 15).2 h866
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h871.symm.trans h720) (by decide)
  obtain ⟨w, hw, h872⟩ := (S 4).2 h871
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h872.symm.trans h825) (by decide)
  exact absurd (h872.symm.trans h858) (by decide)
  exact absurd (h865.symm.trans s0) (by decide)
  exact absurd (h864.symm.trans s0) (by decide)
  exact absurd (h862.symm.trans h861) (by decide)
  exact absurd (h858.symm.trans h2) (by decide)
  exact absurd (h858.symm.trans s1) (by decide)
  exact absurd (h857.symm.trans s1) (by decide)
  obtain ⟨w, hw, h873⟩ := (S 17).2 s1
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h874⟩ := (S 2).1 h1
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h875⟩ := (S 6).2 h873
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h876⟩ := (S 7).2 h875
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h877⟩ := (S 8).2 h876
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h878⟩ := (S 9).2 h877
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h879⟩ := (S 0).2 h878
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h880⟩ := (S 11).2 h879
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h881⟩ := (S 1).2 h880
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h881.symm.trans h1) (by decide)
  obtain ⟨w, hw, h882⟩ := (S 13).2 h881
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h882.symm.trans h1) (by decide)
  obtain ⟨w, hw, h883⟩ := (S 14).1 h874
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h883.symm.trans h882) (by decide)
  obtain ⟨w, hw, h884⟩ := (S 3).2 h882
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h884.symm.trans h883) (by decide)
  obtain ⟨w, hw, h885⟩ := (S 4).1 h883
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h885.symm.trans h884) (by decide)
  exact absurd (h885.symm.trans h873) (by decide)
  obtain ⟨w, hw, h886⟩ := (S 15).1 h883
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h886.symm.trans h882) (by decide)
  obtain ⟨w, hw, h887⟩ := (S 3).2 h882
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h887.symm.trans h886) (by decide)
  obtain ⟨w, hw, h888⟩ := (S 4).1 h886
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h888.symm.trans h887) (by decide)
  exact absurd (h888.symm.trans h873) (by decide)
  exact absurd (h880.symm.trans h1) (by decide)
  exact absurd (h880.symm.trans s0) (by decide)
  exact absurd (h879.symm.trans s0) (by decide)
  obtain ⟨w, hw, h889⟩ := (S 10).2 h878
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h890⟩ := (S 0).2 h889
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h891⟩ := (S 11).2 h890
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h892⟩ := (S 1).2 h891
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h892.symm.trans h1) (by decide)
  obtain ⟨w, hw, h893⟩ := (S 13).2 h892
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h893.symm.trans h1) (by decide)
  obtain ⟨w, hw, h894⟩ := (S 14).1 h874
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h894.symm.trans h893) (by decide)
  obtain ⟨w, hw, h895⟩ := (S 3).2 h893
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h895.symm.trans h894) (by decide)
  obtain ⟨w, hw, h896⟩ := (S 4).1 h894
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h896.symm.trans h895) (by decide)
  exact absurd (h896.symm.trans h873) (by decide)
  obtain ⟨w, hw, h897⟩ := (S 15).1 h894
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h897.symm.trans h893) (by decide)
  obtain ⟨w, hw, h898⟩ := (S 3).2 h893
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h898.symm.trans h897) (by decide)
  obtain ⟨w, hw, h899⟩ := (S 4).1 h897
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h899.symm.trans h898) (by decide)
  exact absurd (h899.symm.trans h873) (by decide)
  exact absurd (h891.symm.trans h1) (by decide)
  exact absurd (h891.symm.trans s0) (by decide)
  exact absurd (h890.symm.trans s0) (by decide)
  obtain ⟨w, hw, h900⟩ := (S 20).2 h889
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h901⟩ := (S 0).2 h900
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h902⟩ := (S 11).2 h901
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h903⟩ := (S 1).2 h902
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h903.symm.trans h1) (by decide)
  obtain ⟨w, hw, h904⟩ := (S 13).2 h903
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h904.symm.trans h1) (by decide)
  obtain ⟨w, hw, h905⟩ := (S 14).1 h874
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h905.symm.trans h904) (by decide)
  obtain ⟨w, hw, h906⟩ := (S 3).2 h904
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h906.symm.trans h905) (by decide)
  obtain ⟨w, hw, h907⟩ := (S 4).1 h905
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h907.symm.trans h906) (by decide)
  exact absurd (h907.symm.trans h873) (by decide)
  obtain ⟨w, hw, h908⟩ := (S 15).1 h905
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h908.symm.trans h904) (by decide)
  obtain ⟨w, hw, h909⟩ := (S 3).2 h904
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h909.symm.trans h908) (by decide)
  obtain ⟨w, hw, h910⟩ := (S 4).1 h908
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h910.symm.trans h909) (by decide)
  exact absurd (h910.symm.trans h873) (by decide)
  exact absurd (h902.symm.trans h1) (by decide)
  exact absurd (h902.symm.trans s0) (by decide)
  exact absurd (h901.symm.trans s0) (by decide)
  obtain ⟨w, hw, h911⟩ := (S 1).2 h900
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h911.symm.trans h1) (by decide)
  obtain ⟨w, hw, h912⟩ := (S 13).2 h911
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h912.symm.trans h1) (by decide)
  obtain ⟨w, hw, h913⟩ := (S 14).1 h874
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h913.symm.trans h912) (by decide)
  obtain ⟨w, hw, h914⟩ := (S 3).2 h912
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h914.symm.trans h913) (by decide)
  obtain ⟨w, hw, h915⟩ := (S 4).1 h913
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h915.symm.trans h914) (by decide)
  exact absurd (h915.symm.trans h873) (by decide)
  obtain ⟨w, hw, h916⟩ := (S 15).1 h913
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h916.symm.trans h912) (by decide)
  obtain ⟨w, hw, h917⟩ := (S 3).2 h912
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h917.symm.trans h916) (by decide)
  obtain ⟨w, hw, h918⟩ := (S 4).1 h916
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h918.symm.trans h917) (by decide)
  exact absurd (h918.symm.trans h873) (by decide)
  obtain ⟨w, hw, h919⟩ := (S 10).2 h877
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h920⟩ := (S 0).2 h919
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h921⟩ := (S 11).2 h920
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h922⟩ := (S 1).2 h921
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h922.symm.trans h1) (by decide)
  obtain ⟨w, hw, h923⟩ := (S 13).2 h922
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h923.symm.trans h1) (by decide)
  obtain ⟨w, hw, h924⟩ := (S 14).1 h874
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h924.symm.trans h923) (by decide)
  obtain ⟨w, hw, h925⟩ := (S 3).2 h923
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h925.symm.trans h924) (by decide)
  obtain ⟨w, hw, h926⟩ := (S 4).1 h924
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h926.symm.trans h925) (by decide)
  exact absurd (h926.symm.trans h873) (by decide)
  obtain ⟨w, hw, h927⟩ := (S 15).1 h924
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h927.symm.trans h923) (by decide)
  obtain ⟨w, hw, h928⟩ := (S 3).2 h923
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h928.symm.trans h927) (by decide)
  obtain ⟨w, hw, h929⟩ := (S 4).1 h927
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h929.symm.trans h928) (by decide)
  exact absurd (h929.symm.trans h873) (by decide)
  exact absurd (h921.symm.trans h1) (by decide)
  exact absurd (h921.symm.trans s0) (by decide)
  exact absurd (h920.symm.trans s0) (by decide)
  obtain ⟨w, hw, h930⟩ := (S 20).2 h919
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h931⟩ := (S 0).2 h930
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h932⟩ := (S 11).2 h931
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h933⟩ := (S 1).2 h932
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h933.symm.trans h1) (by decide)
  obtain ⟨w, hw, h934⟩ := (S 13).2 h933
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h934.symm.trans h1) (by decide)
  obtain ⟨w, hw, h935⟩ := (S 14).1 h874
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h935.symm.trans h934) (by decide)
  obtain ⟨w, hw, h936⟩ := (S 3).2 h934
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h936.symm.trans h935) (by decide)
  obtain ⟨w, hw, h937⟩ := (S 4).1 h935
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h937.symm.trans h936) (by decide)
  exact absurd (h937.symm.trans h873) (by decide)
  obtain ⟨w, hw, h938⟩ := (S 15).1 h935
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h938.symm.trans h934) (by decide)
  obtain ⟨w, hw, h939⟩ := (S 3).2 h934
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h939.symm.trans h938) (by decide)
  obtain ⟨w, hw, h940⟩ := (S 4).1 h938
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h940.symm.trans h939) (by decide)
  exact absurd (h940.symm.trans h873) (by decide)
  exact absurd (h932.symm.trans h1) (by decide)
  exact absurd (h932.symm.trans s0) (by decide)
  exact absurd (h931.symm.trans s0) (by decide)
  obtain ⟨w, hw, h941⟩ := (S 1).2 h930
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h941.symm.trans h1) (by decide)
  obtain ⟨w, hw, h942⟩ := (S 13).2 h941
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h942.symm.trans h1) (by decide)
  obtain ⟨w, hw, h943⟩ := (S 14).1 h874
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h943.symm.trans h942) (by decide)
  obtain ⟨w, hw, h944⟩ := (S 3).2 h942
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h944.symm.trans h943) (by decide)
  obtain ⟨w, hw, h945⟩ := (S 4).1 h943
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h945.symm.trans h944) (by decide)
  exact absurd (h945.symm.trans h873) (by decide)
  obtain ⟨w, hw, h946⟩ := (S 15).1 h943
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h946.symm.trans h942) (by decide)
  obtain ⟨w, hw, h947⟩ := (S 3).2 h942
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h947.symm.trans h946) (by decide)
  obtain ⟨w, hw, h948⟩ := (S 4).1 h946
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h948.symm.trans h947) (by decide)
  exact absurd (h948.symm.trans h873) (by decide)
  obtain ⟨w, hw, h949⟩ := (S 19).2 h876
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h950⟩ := (S 8).2 h949
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h951⟩ := (S 9).2 h950
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h952⟩ := (S 0).2 h951
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h953⟩ := (S 11).2 h952
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h954⟩ := (S 1).2 h953
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h954.symm.trans h1) (by decide)
  obtain ⟨w, hw, h955⟩ := (S 13).2 h954
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h955.symm.trans h1) (by decide)
  obtain ⟨w, hw, h956⟩ := (S 14).1 h874
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h956.symm.trans h955) (by decide)
  obtain ⟨w, hw, h957⟩ := (S 3).2 h955
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h957.symm.trans h956) (by decide)
  obtain ⟨w, hw, h958⟩ := (S 4).1 h956
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h958.symm.trans h957) (by decide)
  exact absurd (h958.symm.trans h873) (by decide)
  obtain ⟨w, hw, h959⟩ := (S 15).1 h956
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h959.symm.trans h955) (by decide)
  obtain ⟨w, hw, h960⟩ := (S 3).2 h955
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h960.symm.trans h959) (by decide)
  obtain ⟨w, hw, h961⟩ := (S 4).1 h959
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h961.symm.trans h960) (by decide)
  exact absurd (h961.symm.trans h873) (by decide)
  exact absurd (h953.symm.trans h1) (by decide)
  exact absurd (h953.symm.trans s0) (by decide)
  exact absurd (h952.symm.trans s0) (by decide)
  obtain ⟨w, hw, h962⟩ := (S 10).2 h951
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h963⟩ := (S 0).2 h962
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h964⟩ := (S 11).2 h963
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h965⟩ := (S 1).2 h964
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h965.symm.trans h1) (by decide)
  obtain ⟨w, hw, h966⟩ := (S 13).2 h965
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h966.symm.trans h1) (by decide)
  obtain ⟨w, hw, h967⟩ := (S 14).1 h874
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h967.symm.trans h966) (by decide)
  obtain ⟨w, hw, h968⟩ := (S 3).2 h966
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h968.symm.trans h967) (by decide)
  obtain ⟨w, hw, h969⟩ := (S 4).1 h967
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h969.symm.trans h968) (by decide)
  exact absurd (h969.symm.trans h873) (by decide)
  obtain ⟨w, hw, h970⟩ := (S 15).1 h967
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h970.symm.trans h966) (by decide)
  obtain ⟨w, hw, h971⟩ := (S 3).2 h966
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h971.symm.trans h970) (by decide)
  obtain ⟨w, hw, h972⟩ := (S 4).1 h970
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h972.symm.trans h971) (by decide)
  exact absurd (h972.symm.trans h873) (by decide)
  exact absurd (h964.symm.trans h1) (by decide)
  exact absurd (h964.symm.trans s0) (by decide)
  exact absurd (h963.symm.trans s0) (by decide)
  obtain ⟨w, hw, h973⟩ := (S 20).2 h962
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h974⟩ := (S 0).2 h973
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h975⟩ := (S 11).2 h974
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h976⟩ := (S 1).2 h975
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h976.symm.trans h1) (by decide)
  obtain ⟨w, hw, h977⟩ := (S 13).2 h976
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h977.symm.trans h1) (by decide)
  obtain ⟨w, hw, h978⟩ := (S 14).1 h874
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h978.symm.trans h977) (by decide)
  obtain ⟨w, hw, h979⟩ := (S 3).2 h977
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h979.symm.trans h978) (by decide)
  obtain ⟨w, hw, h980⟩ := (S 4).1 h978
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h980.symm.trans h979) (by decide)
  exact absurd (h980.symm.trans h873) (by decide)
  obtain ⟨w, hw, h981⟩ := (S 15).1 h978
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h981.symm.trans h977) (by decide)
  obtain ⟨w, hw, h982⟩ := (S 3).2 h977
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h982.symm.trans h981) (by decide)
  obtain ⟨w, hw, h983⟩ := (S 4).1 h981
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h983.symm.trans h982) (by decide)
  exact absurd (h983.symm.trans h873) (by decide)
  exact absurd (h975.symm.trans h1) (by decide)
  exact absurd (h975.symm.trans s0) (by decide)
  exact absurd (h974.symm.trans s0) (by decide)
  obtain ⟨w, hw, h984⟩ := (S 1).2 h973
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h984.symm.trans h1) (by decide)
  obtain ⟨w, hw, h985⟩ := (S 13).2 h984
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h985.symm.trans h1) (by decide)
  obtain ⟨w, hw, h986⟩ := (S 14).1 h874
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h986.symm.trans h985) (by decide)
  obtain ⟨w, hw, h987⟩ := (S 3).2 h985
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h987.symm.trans h986) (by decide)
  obtain ⟨w, hw, h988⟩ := (S 4).1 h986
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h988.symm.trans h987) (by decide)
  exact absurd (h988.symm.trans h873) (by decide)
  obtain ⟨w, hw, h989⟩ := (S 15).1 h986
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h989.symm.trans h985) (by decide)
  obtain ⟨w, hw, h990⟩ := (S 3).2 h985
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h990.symm.trans h989) (by decide)
  obtain ⟨w, hw, h991⟩ := (S 4).1 h989
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h991.symm.trans h990) (by decide)
  exact absurd (h991.symm.trans h873) (by decide)
  obtain ⟨w, hw, h992⟩ := (S 10).2 h950
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h993⟩ := (S 0).2 h992
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h994⟩ := (S 11).2 h993
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h995⟩ := (S 1).2 h994
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h995.symm.trans h1) (by decide)
  obtain ⟨w, hw, h996⟩ := (S 13).2 h995
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h996.symm.trans h1) (by decide)
  obtain ⟨w, hw, h997⟩ := (S 14).1 h874
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h997.symm.trans h996) (by decide)
  obtain ⟨w, hw, h998⟩ := (S 3).2 h996
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h998.symm.trans h997) (by decide)
  obtain ⟨w, hw, h999⟩ := (S 4).1 h997
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h999.symm.trans h998) (by decide)
  exact absurd (h999.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1000⟩ := (S 15).1 h997
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1000.symm.trans h996) (by decide)
  obtain ⟨w, hw, h1001⟩ := (S 3).2 h996
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1001.symm.trans h1000) (by decide)
  obtain ⟨w, hw, h1002⟩ := (S 4).1 h1000
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1002.symm.trans h1001) (by decide)
  exact absurd (h1002.symm.trans h873) (by decide)
  exact absurd (h994.symm.trans h1) (by decide)
  exact absurd (h994.symm.trans s0) (by decide)
  exact absurd (h993.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1003⟩ := (S 20).2 h992
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1004⟩ := (S 0).2 h1003
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1005⟩ := (S 11).2 h1004
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1006⟩ := (S 1).2 h1005
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1006.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1007⟩ := (S 13).2 h1006
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1007.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1008⟩ := (S 14).1 h874
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h1008.symm.trans h1007) (by decide)
  obtain ⟨w, hw, h1009⟩ := (S 3).2 h1007
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1009.symm.trans h1008) (by decide)
  obtain ⟨w, hw, h1010⟩ := (S 4).1 h1008
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1010.symm.trans h1009) (by decide)
  exact absurd (h1010.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1011⟩ := (S 15).1 h1008
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1011.symm.trans h1007) (by decide)
  obtain ⟨w, hw, h1012⟩ := (S 3).2 h1007
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1012.symm.trans h1011) (by decide)
  obtain ⟨w, hw, h1013⟩ := (S 4).1 h1011
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1013.symm.trans h1012) (by decide)
  exact absurd (h1013.symm.trans h873) (by decide)
  exact absurd (h1005.symm.trans h1) (by decide)
  exact absurd (h1005.symm.trans s0) (by decide)
  exact absurd (h1004.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1014⟩ := (S 1).2 h1003
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1014.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1015⟩ := (S 13).2 h1014
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1015.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1016⟩ := (S 14).1 h874
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h1016.symm.trans h1015) (by decide)
  obtain ⟨w, hw, h1017⟩ := (S 3).2 h1015
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1017.symm.trans h1016) (by decide)
  obtain ⟨w, hw, h1018⟩ := (S 4).1 h1016
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1018.symm.trans h1017) (by decide)
  exact absurd (h1018.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1019⟩ := (S 15).1 h1016
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1019.symm.trans h1015) (by decide)
  obtain ⟨w, hw, h1020⟩ := (S 3).2 h1015
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1020.symm.trans h1019) (by decide)
  obtain ⟨w, hw, h1021⟩ := (S 4).1 h1019
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1021.symm.trans h1020) (by decide)
  exact absurd (h1021.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1022⟩ := (S 9).2 h949
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1023⟩ := (S 0).2 h1022
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1024⟩ := (S 11).2 h1023
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1025⟩ := (S 1).2 h1024
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1025.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1026⟩ := (S 13).2 h1025
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1026.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1027⟩ := (S 14).1 h874
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h1027.symm.trans h1026) (by decide)
  obtain ⟨w, hw, h1028⟩ := (S 3).2 h1026
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1028.symm.trans h1027) (by decide)
  obtain ⟨w, hw, h1029⟩ := (S 4).1 h1027
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1029.symm.trans h1028) (by decide)
  exact absurd (h1029.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1030⟩ := (S 15).1 h1027
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1030.symm.trans h1026) (by decide)
  obtain ⟨w, hw, h1031⟩ := (S 3).2 h1026
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1031.symm.trans h1030) (by decide)
  obtain ⟨w, hw, h1032⟩ := (S 4).1 h1030
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1032.symm.trans h1031) (by decide)
  exact absurd (h1032.symm.trans h873) (by decide)
  exact absurd (h1024.symm.trans h1) (by decide)
  exact absurd (h1024.symm.trans s0) (by decide)
  exact absurd (h1023.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1033⟩ := (S 10).2 h1022
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1034⟩ := (S 0).2 h1033
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1035⟩ := (S 11).2 h1034
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1036⟩ := (S 1).2 h1035
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1036.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1037⟩ := (S 13).2 h1036
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1037.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1038⟩ := (S 14).1 h874
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h1038.symm.trans h1037) (by decide)
  obtain ⟨w, hw, h1039⟩ := (S 3).2 h1037
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1039.symm.trans h1038) (by decide)
  obtain ⟨w, hw, h1040⟩ := (S 4).1 h1038
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1040.symm.trans h1039) (by decide)
  exact absurd (h1040.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1041⟩ := (S 15).1 h1038
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1041.symm.trans h1037) (by decide)
  obtain ⟨w, hw, h1042⟩ := (S 3).2 h1037
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1042.symm.trans h1041) (by decide)
  obtain ⟨w, hw, h1043⟩ := (S 4).1 h1041
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1043.symm.trans h1042) (by decide)
  exact absurd (h1043.symm.trans h873) (by decide)
  exact absurd (h1035.symm.trans h1) (by decide)
  exact absurd (h1035.symm.trans s0) (by decide)
  exact absurd (h1034.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1044⟩ := (S 20).2 h1033
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1045⟩ := (S 0).2 h1044
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1046⟩ := (S 11).2 h1045
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1047⟩ := (S 1).2 h1046
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1047.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1048⟩ := (S 13).2 h1047
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1048.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1049⟩ := (S 14).1 h874
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h1049.symm.trans h1048) (by decide)
  obtain ⟨w, hw, h1050⟩ := (S 3).2 h1048
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1050.symm.trans h1049) (by decide)
  obtain ⟨w, hw, h1051⟩ := (S 4).1 h1049
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1051.symm.trans h1050) (by decide)
  exact absurd (h1051.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1052⟩ := (S 15).1 h1049
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1052.symm.trans h1048) (by decide)
  obtain ⟨w, hw, h1053⟩ := (S 3).2 h1048
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1053.symm.trans h1052) (by decide)
  obtain ⟨w, hw, h1054⟩ := (S 4).1 h1052
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1054.symm.trans h1053) (by decide)
  exact absurd (h1054.symm.trans h873) (by decide)
  exact absurd (h1046.symm.trans h1) (by decide)
  exact absurd (h1046.symm.trans s0) (by decide)
  exact absurd (h1045.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1055⟩ := (S 1).2 h1044
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1055.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1056⟩ := (S 13).2 h1055
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1056.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1057⟩ := (S 14).1 h874
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h1057.symm.trans h1056) (by decide)
  obtain ⟨w, hw, h1058⟩ := (S 3).2 h1056
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1058.symm.trans h1057) (by decide)
  obtain ⟨w, hw, h1059⟩ := (S 4).1 h1057
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1059.symm.trans h1058) (by decide)
  exact absurd (h1059.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1060⟩ := (S 15).1 h1057
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1060.symm.trans h1056) (by decide)
  obtain ⟨w, hw, h1061⟩ := (S 3).2 h1056
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1061.symm.trans h1060) (by decide)
  obtain ⟨w, hw, h1062⟩ := (S 4).1 h1060
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1062.symm.trans h1061) (by decide)
  exact absurd (h1062.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1063⟩ := (S 18).2 h875
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1064⟩ := (S 7).2 h1063
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1065⟩ := (S 8).2 h1064
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1066⟩ := (S 9).2 h1065
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1067⟩ := (S 0).2 h1066
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1068⟩ := (S 11).2 h1067
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1069⟩ := (S 1).2 h1068
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1069.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1070⟩ := (S 13).2 h1069
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1070.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1071⟩ := (S 14).1 h874
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h1071.symm.trans h1070) (by decide)
  obtain ⟨w, hw, h1072⟩ := (S 3).2 h1070
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1072.symm.trans h1071) (by decide)
  obtain ⟨w, hw, h1073⟩ := (S 4).1 h1071
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1073.symm.trans h1072) (by decide)
  exact absurd (h1073.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1074⟩ := (S 15).1 h1071
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1074.symm.trans h1070) (by decide)
  obtain ⟨w, hw, h1075⟩ := (S 3).2 h1070
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1075.symm.trans h1074) (by decide)
  obtain ⟨w, hw, h1076⟩ := (S 4).1 h1074
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1076.symm.trans h1075) (by decide)
  exact absurd (h1076.symm.trans h873) (by decide)
  exact absurd (h1068.symm.trans h1) (by decide)
  exact absurd (h1068.symm.trans s0) (by decide)
  exact absurd (h1067.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1077⟩ := (S 10).2 h1066
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1078⟩ := (S 0).2 h1077
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1079⟩ := (S 11).2 h1078
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1080⟩ := (S 1).2 h1079
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1080.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1081⟩ := (S 13).2 h1080
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1081.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1082⟩ := (S 14).1 h874
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h1082.symm.trans h1081) (by decide)
  obtain ⟨w, hw, h1083⟩ := (S 3).2 h1081
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1083.symm.trans h1082) (by decide)
  obtain ⟨w, hw, h1084⟩ := (S 4).1 h1082
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1084.symm.trans h1083) (by decide)
  exact absurd (h1084.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1085⟩ := (S 15).1 h1082
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1085.symm.trans h1081) (by decide)
  obtain ⟨w, hw, h1086⟩ := (S 3).2 h1081
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1086.symm.trans h1085) (by decide)
  obtain ⟨w, hw, h1087⟩ := (S 4).1 h1085
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1087.symm.trans h1086) (by decide)
  exact absurd (h1087.symm.trans h873) (by decide)
  exact absurd (h1079.symm.trans h1) (by decide)
  exact absurd (h1079.symm.trans s0) (by decide)
  exact absurd (h1078.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1088⟩ := (S 20).2 h1077
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1089⟩ := (S 0).2 h1088
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1090⟩ := (S 11).2 h1089
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1091⟩ := (S 1).2 h1090
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1091.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1092⟩ := (S 13).2 h1091
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1092.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1093⟩ := (S 14).1 h874
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h1093.symm.trans h1092) (by decide)
  obtain ⟨w, hw, h1094⟩ := (S 3).2 h1092
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1094.symm.trans h1093) (by decide)
  obtain ⟨w, hw, h1095⟩ := (S 4).1 h1093
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1095.symm.trans h1094) (by decide)
  exact absurd (h1095.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1096⟩ := (S 15).1 h1093
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1096.symm.trans h1092) (by decide)
  obtain ⟨w, hw, h1097⟩ := (S 3).2 h1092
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1097.symm.trans h1096) (by decide)
  obtain ⟨w, hw, h1098⟩ := (S 4).1 h1096
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1098.symm.trans h1097) (by decide)
  exact absurd (h1098.symm.trans h873) (by decide)
  exact absurd (h1090.symm.trans h1) (by decide)
  exact absurd (h1090.symm.trans s0) (by decide)
  exact absurd (h1089.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1099⟩ := (S 1).2 h1088
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1099.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1100⟩ := (S 13).2 h1099
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1100.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1101⟩ := (S 14).1 h874
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h1101.symm.trans h1100) (by decide)
  obtain ⟨w, hw, h1102⟩ := (S 3).2 h1100
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1102.symm.trans h1101) (by decide)
  obtain ⟨w, hw, h1103⟩ := (S 4).1 h1101
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1103.symm.trans h1102) (by decide)
  exact absurd (h1103.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1104⟩ := (S 15).1 h1101
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1104.symm.trans h1100) (by decide)
  obtain ⟨w, hw, h1105⟩ := (S 3).2 h1100
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1105.symm.trans h1104) (by decide)
  obtain ⟨w, hw, h1106⟩ := (S 4).1 h1104
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1106.symm.trans h1105) (by decide)
  exact absurd (h1106.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1107⟩ := (S 10).2 h1065
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1108⟩ := (S 0).2 h1107
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1109⟩ := (S 11).2 h1108
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1110⟩ := (S 1).2 h1109
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1110.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1111⟩ := (S 13).2 h1110
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1111.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1112⟩ := (S 14).1 h874
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h1112.symm.trans h1111) (by decide)
  obtain ⟨w, hw, h1113⟩ := (S 3).2 h1111
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1113.symm.trans h1112) (by decide)
  obtain ⟨w, hw, h1114⟩ := (S 4).1 h1112
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1114.symm.trans h1113) (by decide)
  exact absurd (h1114.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1115⟩ := (S 15).1 h1112
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1115.symm.trans h1111) (by decide)
  obtain ⟨w, hw, h1116⟩ := (S 3).2 h1111
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1116.symm.trans h1115) (by decide)
  obtain ⟨w, hw, h1117⟩ := (S 4).1 h1115
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1117.symm.trans h1116) (by decide)
  exact absurd (h1117.symm.trans h873) (by decide)
  exact absurd (h1109.symm.trans h1) (by decide)
  exact absurd (h1109.symm.trans s0) (by decide)
  exact absurd (h1108.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1118⟩ := (S 20).2 h1107
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1119⟩ := (S 0).2 h1118
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1120⟩ := (S 11).2 h1119
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1121⟩ := (S 1).2 h1120
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1121.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1122⟩ := (S 13).2 h1121
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1122.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1123⟩ := (S 14).1 h874
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h1123.symm.trans h1122) (by decide)
  obtain ⟨w, hw, h1124⟩ := (S 3).2 h1122
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1124.symm.trans h1123) (by decide)
  obtain ⟨w, hw, h1125⟩ := (S 4).1 h1123
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1125.symm.trans h1124) (by decide)
  exact absurd (h1125.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1126⟩ := (S 15).1 h1123
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1126.symm.trans h1122) (by decide)
  obtain ⟨w, hw, h1127⟩ := (S 3).2 h1122
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1127.symm.trans h1126) (by decide)
  obtain ⟨w, hw, h1128⟩ := (S 4).1 h1126
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1128.symm.trans h1127) (by decide)
  exact absurd (h1128.symm.trans h873) (by decide)
  exact absurd (h1120.symm.trans h1) (by decide)
  exact absurd (h1120.symm.trans s0) (by decide)
  exact absurd (h1119.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1129⟩ := (S 1).2 h1118
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1129.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1130⟩ := (S 13).2 h1129
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1130.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1131⟩ := (S 14).1 h874
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h1131.symm.trans h1130) (by decide)
  obtain ⟨w, hw, h1132⟩ := (S 3).2 h1130
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1132.symm.trans h1131) (by decide)
  obtain ⟨w, hw, h1133⟩ := (S 4).1 h1131
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1133.symm.trans h1132) (by decide)
  exact absurd (h1133.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1134⟩ := (S 15).1 h1131
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1134.symm.trans h1130) (by decide)
  obtain ⟨w, hw, h1135⟩ := (S 3).2 h1130
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1135.symm.trans h1134) (by decide)
  obtain ⟨w, hw, h1136⟩ := (S 4).1 h1134
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1136.symm.trans h1135) (by decide)
  exact absurd (h1136.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1137⟩ := (S 19).2 h1064
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1138⟩ := (S 8).2 h1137
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1139⟩ := (S 9).2 h1138
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1140⟩ := (S 0).2 h1139
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1141⟩ := (S 11).2 h1140
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1142⟩ := (S 1).2 h1141
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1142.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1143⟩ := (S 13).2 h1142
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1143.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1144⟩ := (S 14).1 h874
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h1144.symm.trans h1143) (by decide)
  obtain ⟨w, hw, h1145⟩ := (S 3).2 h1143
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1145.symm.trans h1144) (by decide)
  obtain ⟨w, hw, h1146⟩ := (S 4).1 h1144
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1146.symm.trans h1145) (by decide)
  exact absurd (h1146.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1147⟩ := (S 15).1 h1144
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1147.symm.trans h1143) (by decide)
  obtain ⟨w, hw, h1148⟩ := (S 3).2 h1143
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1148.symm.trans h1147) (by decide)
  obtain ⟨w, hw, h1149⟩ := (S 4).1 h1147
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1149.symm.trans h1148) (by decide)
  exact absurd (h1149.symm.trans h873) (by decide)
  exact absurd (h1141.symm.trans h1) (by decide)
  exact absurd (h1141.symm.trans s0) (by decide)
  exact absurd (h1140.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1150⟩ := (S 10).2 h1139
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1151⟩ := (S 0).2 h1150
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1152⟩ := (S 11).2 h1151
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1153⟩ := (S 1).2 h1152
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1153.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1154⟩ := (S 13).2 h1153
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1154.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1155⟩ := (S 14).1 h874
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h1155.symm.trans h1154) (by decide)
  obtain ⟨w, hw, h1156⟩ := (S 3).2 h1154
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1156.symm.trans h1155) (by decide)
  obtain ⟨w, hw, h1157⟩ := (S 4).1 h1155
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1157.symm.trans h1156) (by decide)
  exact absurd (h1157.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1158⟩ := (S 15).1 h1155
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1158.symm.trans h1154) (by decide)
  obtain ⟨w, hw, h1159⟩ := (S 3).2 h1154
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1159.symm.trans h1158) (by decide)
  obtain ⟨w, hw, h1160⟩ := (S 4).1 h1158
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1160.symm.trans h1159) (by decide)
  exact absurd (h1160.symm.trans h873) (by decide)
  exact absurd (h1152.symm.trans h1) (by decide)
  exact absurd (h1152.symm.trans s0) (by decide)
  exact absurd (h1151.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1161⟩ := (S 20).2 h1150
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1162⟩ := (S 0).2 h1161
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1163⟩ := (S 11).2 h1162
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1164⟩ := (S 1).2 h1163
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1164.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1165⟩ := (S 13).2 h1164
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1165.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1166⟩ := (S 14).1 h874
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h1166.symm.trans h1165) (by decide)
  obtain ⟨w, hw, h1167⟩ := (S 3).2 h1165
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1167.symm.trans h1166) (by decide)
  obtain ⟨w, hw, h1168⟩ := (S 4).1 h1166
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1168.symm.trans h1167) (by decide)
  exact absurd (h1168.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1169⟩ := (S 15).1 h1166
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1169.symm.trans h1165) (by decide)
  obtain ⟨w, hw, h1170⟩ := (S 3).2 h1165
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1170.symm.trans h1169) (by decide)
  obtain ⟨w, hw, h1171⟩ := (S 4).1 h1169
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1171.symm.trans h1170) (by decide)
  exact absurd (h1171.symm.trans h873) (by decide)
  exact absurd (h1163.symm.trans h1) (by decide)
  exact absurd (h1163.symm.trans s0) (by decide)
  exact absurd (h1162.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1172⟩ := (S 1).2 h1161
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1172.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1173⟩ := (S 13).2 h1172
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1173.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1174⟩ := (S 14).1 h874
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h1174.symm.trans h1173) (by decide)
  obtain ⟨w, hw, h1175⟩ := (S 3).2 h1173
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1175.symm.trans h1174) (by decide)
  obtain ⟨w, hw, h1176⟩ := (S 4).1 h1174
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1176.symm.trans h1175) (by decide)
  exact absurd (h1176.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1177⟩ := (S 15).1 h1174
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1177.symm.trans h1173) (by decide)
  obtain ⟨w, hw, h1178⟩ := (S 3).2 h1173
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1178.symm.trans h1177) (by decide)
  obtain ⟨w, hw, h1179⟩ := (S 4).1 h1177
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1179.symm.trans h1178) (by decide)
  exact absurd (h1179.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1180⟩ := (S 10).2 h1138
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1181⟩ := (S 0).2 h1180
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1182⟩ := (S 11).2 h1181
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1183⟩ := (S 1).2 h1182
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1183.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1184⟩ := (S 13).2 h1183
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1184.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1185⟩ := (S 14).1 h874
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h1185.symm.trans h1184) (by decide)
  obtain ⟨w, hw, h1186⟩ := (S 3).2 h1184
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1186.symm.trans h1185) (by decide)
  obtain ⟨w, hw, h1187⟩ := (S 4).1 h1185
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1187.symm.trans h1186) (by decide)
  exact absurd (h1187.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1188⟩ := (S 15).1 h1185
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1188.symm.trans h1184) (by decide)
  obtain ⟨w, hw, h1189⟩ := (S 3).2 h1184
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1189.symm.trans h1188) (by decide)
  obtain ⟨w, hw, h1190⟩ := (S 4).1 h1188
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1190.symm.trans h1189) (by decide)
  exact absurd (h1190.symm.trans h873) (by decide)
  exact absurd (h1182.symm.trans h1) (by decide)
  exact absurd (h1182.symm.trans s0) (by decide)
  exact absurd (h1181.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1191⟩ := (S 20).2 h1180
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1192⟩ := (S 0).2 h1191
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1193⟩ := (S 11).2 h1192
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1194⟩ := (S 1).2 h1193
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1194.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1195⟩ := (S 13).2 h1194
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1195.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1196⟩ := (S 14).1 h874
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h1196.symm.trans h1195) (by decide)
  obtain ⟨w, hw, h1197⟩ := (S 3).2 h1195
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1197.symm.trans h1196) (by decide)
  obtain ⟨w, hw, h1198⟩ := (S 4).1 h1196
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1198.symm.trans h1197) (by decide)
  exact absurd (h1198.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1199⟩ := (S 15).1 h1196
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1199.symm.trans h1195) (by decide)
  obtain ⟨w, hw, h1200⟩ := (S 3).2 h1195
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1200.symm.trans h1199) (by decide)
  obtain ⟨w, hw, h1201⟩ := (S 4).1 h1199
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1201.symm.trans h1200) (by decide)
  exact absurd (h1201.symm.trans h873) (by decide)
  exact absurd (h1193.symm.trans h1) (by decide)
  exact absurd (h1193.symm.trans s0) (by decide)
  exact absurd (h1192.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1202⟩ := (S 1).2 h1191
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1202.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1203⟩ := (S 13).2 h1202
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1203.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1204⟩ := (S 14).1 h874
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h1204.symm.trans h1203) (by decide)
  obtain ⟨w, hw, h1205⟩ := (S 3).2 h1203
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1205.symm.trans h1204) (by decide)
  obtain ⟨w, hw, h1206⟩ := (S 4).1 h1204
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1206.symm.trans h1205) (by decide)
  exact absurd (h1206.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1207⟩ := (S 15).1 h1204
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1207.symm.trans h1203) (by decide)
  obtain ⟨w, hw, h1208⟩ := (S 3).2 h1203
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1208.symm.trans h1207) (by decide)
  obtain ⟨w, hw, h1209⟩ := (S 4).1 h1207
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1209.symm.trans h1208) (by decide)
  exact absurd (h1209.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1210⟩ := (S 9).2 h1137
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1211⟩ := (S 0).2 h1210
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1212⟩ := (S 11).2 h1211
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1213⟩ := (S 1).2 h1212
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1213.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1214⟩ := (S 13).2 h1213
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1214.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1215⟩ := (S 14).1 h874
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h1215.symm.trans h1214) (by decide)
  obtain ⟨w, hw, h1216⟩ := (S 3).2 h1214
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1216.symm.trans h1215) (by decide)
  obtain ⟨w, hw, h1217⟩ := (S 4).1 h1215
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1217.symm.trans h1216) (by decide)
  exact absurd (h1217.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1218⟩ := (S 15).1 h1215
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1218.symm.trans h1214) (by decide)
  obtain ⟨w, hw, h1219⟩ := (S 3).2 h1214
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1219.symm.trans h1218) (by decide)
  obtain ⟨w, hw, h1220⟩ := (S 4).1 h1218
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1220.symm.trans h1219) (by decide)
  exact absurd (h1220.symm.trans h873) (by decide)
  exact absurd (h1212.symm.trans h1) (by decide)
  exact absurd (h1212.symm.trans s0) (by decide)
  exact absurd (h1211.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1221⟩ := (S 10).2 h1210
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1222⟩ := (S 0).2 h1221
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1223⟩ := (S 11).2 h1222
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1224⟩ := (S 1).2 h1223
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1224.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1225⟩ := (S 13).2 h1224
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1225.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1226⟩ := (S 14).1 h874
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h1226.symm.trans h1225) (by decide)
  obtain ⟨w, hw, h1227⟩ := (S 3).2 h1225
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1227.symm.trans h1226) (by decide)
  obtain ⟨w, hw, h1228⟩ := (S 4).1 h1226
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1228.symm.trans h1227) (by decide)
  exact absurd (h1228.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1229⟩ := (S 15).1 h1226
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1229.symm.trans h1225) (by decide)
  obtain ⟨w, hw, h1230⟩ := (S 3).2 h1225
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1230.symm.trans h1229) (by decide)
  obtain ⟨w, hw, h1231⟩ := (S 4).1 h1229
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1231.symm.trans h1230) (by decide)
  exact absurd (h1231.symm.trans h873) (by decide)
  exact absurd (h1223.symm.trans h1) (by decide)
  exact absurd (h1223.symm.trans s0) (by decide)
  exact absurd (h1222.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1232⟩ := (S 20).2 h1221
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1233⟩ := (S 0).2 h1232
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1234⟩ := (S 11).2 h1233
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1235⟩ := (S 1).2 h1234
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1235.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1236⟩ := (S 13).2 h1235
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1236.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1237⟩ := (S 14).1 h874
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h1237.symm.trans h1236) (by decide)
  obtain ⟨w, hw, h1238⟩ := (S 3).2 h1236
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1238.symm.trans h1237) (by decide)
  obtain ⟨w, hw, h1239⟩ := (S 4).1 h1237
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1239.symm.trans h1238) (by decide)
  exact absurd (h1239.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1240⟩ := (S 15).1 h1237
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1240.symm.trans h1236) (by decide)
  obtain ⟨w, hw, h1241⟩ := (S 3).2 h1236
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1241.symm.trans h1240) (by decide)
  obtain ⟨w, hw, h1242⟩ := (S 4).1 h1240
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1242.symm.trans h1241) (by decide)
  exact absurd (h1242.symm.trans h873) (by decide)
  exact absurd (h1234.symm.trans h1) (by decide)
  exact absurd (h1234.symm.trans s0) (by decide)
  exact absurd (h1233.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1243⟩ := (S 1).2 h1232
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1243.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1244⟩ := (S 13).2 h1243
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1244.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1245⟩ := (S 14).1 h874
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h1245.symm.trans h1244) (by decide)
  obtain ⟨w, hw, h1246⟩ := (S 3).2 h1244
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1246.symm.trans h1245) (by decide)
  obtain ⟨w, hw, h1247⟩ := (S 4).1 h1245
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1247.symm.trans h1246) (by decide)
  exact absurd (h1247.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1248⟩ := (S 15).1 h1245
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1248.symm.trans h1244) (by decide)
  obtain ⟨w, hw, h1249⟩ := (S 3).2 h1244
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1249.symm.trans h1248) (by decide)
  obtain ⟨w, hw, h1250⟩ := (S 4).1 h1248
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1250.symm.trans h1249) (by decide)
  exact absurd (h1250.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1251⟩ := (S 8).2 h1063
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1252⟩ := (S 9).2 h1251
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1253⟩ := (S 0).2 h1252
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1254⟩ := (S 11).2 h1253
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1255⟩ := (S 1).2 h1254
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1255.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1256⟩ := (S 13).2 h1255
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1256.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1257⟩ := (S 14).1 h874
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h1257.symm.trans h1256) (by decide)
  obtain ⟨w, hw, h1258⟩ := (S 3).2 h1256
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1258.symm.trans h1257) (by decide)
  obtain ⟨w, hw, h1259⟩ := (S 4).1 h1257
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1259.symm.trans h1258) (by decide)
  exact absurd (h1259.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1260⟩ := (S 15).1 h1257
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1260.symm.trans h1256) (by decide)
  obtain ⟨w, hw, h1261⟩ := (S 3).2 h1256
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1261.symm.trans h1260) (by decide)
  obtain ⟨w, hw, h1262⟩ := (S 4).1 h1260
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1262.symm.trans h1261) (by decide)
  exact absurd (h1262.symm.trans h873) (by decide)
  exact absurd (h1254.symm.trans h1) (by decide)
  exact absurd (h1254.symm.trans s0) (by decide)
  exact absurd (h1253.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1263⟩ := (S 10).2 h1252
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1264⟩ := (S 0).2 h1263
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1265⟩ := (S 11).2 h1264
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1266⟩ := (S 1).2 h1265
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1266.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1267⟩ := (S 13).2 h1266
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1267.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1268⟩ := (S 14).1 h874
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h1268.symm.trans h1267) (by decide)
  obtain ⟨w, hw, h1269⟩ := (S 3).2 h1267
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1269.symm.trans h1268) (by decide)
  obtain ⟨w, hw, h1270⟩ := (S 4).1 h1268
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1270.symm.trans h1269) (by decide)
  exact absurd (h1270.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1271⟩ := (S 15).1 h1268
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1271.symm.trans h1267) (by decide)
  obtain ⟨w, hw, h1272⟩ := (S 3).2 h1267
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1272.symm.trans h1271) (by decide)
  obtain ⟨w, hw, h1273⟩ := (S 4).1 h1271
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1273.symm.trans h1272) (by decide)
  exact absurd (h1273.symm.trans h873) (by decide)
  exact absurd (h1265.symm.trans h1) (by decide)
  exact absurd (h1265.symm.trans s0) (by decide)
  exact absurd (h1264.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1274⟩ := (S 20).2 h1263
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1275⟩ := (S 0).2 h1274
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1276⟩ := (S 11).2 h1275
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1277⟩ := (S 1).2 h1276
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1277.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1278⟩ := (S 13).2 h1277
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1278.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1279⟩ := (S 14).1 h874
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h1279.symm.trans h1278) (by decide)
  obtain ⟨w, hw, h1280⟩ := (S 3).2 h1278
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1280.symm.trans h1279) (by decide)
  obtain ⟨w, hw, h1281⟩ := (S 4).1 h1279
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1281.symm.trans h1280) (by decide)
  exact absurd (h1281.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1282⟩ := (S 15).1 h1279
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1282.symm.trans h1278) (by decide)
  obtain ⟨w, hw, h1283⟩ := (S 3).2 h1278
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1283.symm.trans h1282) (by decide)
  obtain ⟨w, hw, h1284⟩ := (S 4).1 h1282
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1284.symm.trans h1283) (by decide)
  exact absurd (h1284.symm.trans h873) (by decide)
  exact absurd (h1276.symm.trans h1) (by decide)
  exact absurd (h1276.symm.trans s0) (by decide)
  exact absurd (h1275.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1285⟩ := (S 1).2 h1274
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1285.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1286⟩ := (S 13).2 h1285
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1286.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1287⟩ := (S 14).1 h874
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h1287.symm.trans h1286) (by decide)
  obtain ⟨w, hw, h1288⟩ := (S 3).2 h1286
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1288.symm.trans h1287) (by decide)
  obtain ⟨w, hw, h1289⟩ := (S 4).1 h1287
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1289.symm.trans h1288) (by decide)
  exact absurd (h1289.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1290⟩ := (S 15).1 h1287
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1290.symm.trans h1286) (by decide)
  obtain ⟨w, hw, h1291⟩ := (S 3).2 h1286
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1291.symm.trans h1290) (by decide)
  obtain ⟨w, hw, h1292⟩ := (S 4).1 h1290
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1292.symm.trans h1291) (by decide)
  exact absurd (h1292.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1293⟩ := (S 10).2 h1251
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1294⟩ := (S 0).2 h1293
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1295⟩ := (S 11).2 h1294
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1296⟩ := (S 1).2 h1295
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1296.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1297⟩ := (S 13).2 h1296
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1297.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1298⟩ := (S 14).1 h874
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h1298.symm.trans h1297) (by decide)
  obtain ⟨w, hw, h1299⟩ := (S 3).2 h1297
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1299.symm.trans h1298) (by decide)
  obtain ⟨w, hw, h1300⟩ := (S 4).1 h1298
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1300.symm.trans h1299) (by decide)
  exact absurd (h1300.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1301⟩ := (S 15).1 h1298
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1301.symm.trans h1297) (by decide)
  obtain ⟨w, hw, h1302⟩ := (S 3).2 h1297
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1302.symm.trans h1301) (by decide)
  obtain ⟨w, hw, h1303⟩ := (S 4).1 h1301
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1303.symm.trans h1302) (by decide)
  exact absurd (h1303.symm.trans h873) (by decide)
  exact absurd (h1295.symm.trans h1) (by decide)
  exact absurd (h1295.symm.trans s0) (by decide)
  exact absurd (h1294.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1304⟩ := (S 20).2 h1293
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1305⟩ := (S 0).2 h1304
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1306⟩ := (S 11).2 h1305
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1307⟩ := (S 1).2 h1306
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1307.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1308⟩ := (S 13).2 h1307
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1308.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1309⟩ := (S 14).1 h874
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h1309.symm.trans h1308) (by decide)
  obtain ⟨w, hw, h1310⟩ := (S 3).2 h1308
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1310.symm.trans h1309) (by decide)
  obtain ⟨w, hw, h1311⟩ := (S 4).1 h1309
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1311.symm.trans h1310) (by decide)
  exact absurd (h1311.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1312⟩ := (S 15).1 h1309
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1312.symm.trans h1308) (by decide)
  obtain ⟨w, hw, h1313⟩ := (S 3).2 h1308
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1313.symm.trans h1312) (by decide)
  obtain ⟨w, hw, h1314⟩ := (S 4).1 h1312
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1314.symm.trans h1313) (by decide)
  exact absurd (h1314.symm.trans h873) (by decide)
  exact absurd (h1306.symm.trans h1) (by decide)
  exact absurd (h1306.symm.trans s0) (by decide)
  exact absurd (h1305.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1315⟩ := (S 1).2 h1304
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1315.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1316⟩ := (S 13).2 h1315
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1316.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1317⟩ := (S 14).1 h874
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h1317.symm.trans h1316) (by decide)
  obtain ⟨w, hw, h1318⟩ := (S 3).2 h1316
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1318.symm.trans h1317) (by decide)
  obtain ⟨w, hw, h1319⟩ := (S 4).1 h1317
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1319.symm.trans h1318) (by decide)
  exact absurd (h1319.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1320⟩ := (S 15).1 h1317
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1320.symm.trans h1316) (by decide)
  obtain ⟨w, hw, h1321⟩ := (S 3).2 h1316
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1321.symm.trans h1320) (by decide)
  obtain ⟨w, hw, h1322⟩ := (S 4).1 h1320
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1322.symm.trans h1321) (by decide)
  exact absurd (h1322.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1323⟩ := (S 6).2 h873
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1324⟩ := (S 15).1 h874
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1325⟩ := (S 7).2 h1323
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1326⟩ := (S 3).1 h1324
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1327⟩ := (S 4).1 h1326
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1328⟩ := (S 5).1 h1327
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1329⟩ := (S 16).1 h1328
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h1329.symm.trans h873) (by decide)
  exact absurd (h1329.symm.trans h1323) (by decide)
  exact absurd (h1329.symm.trans s1) (by decide)
  exact absurd (h1328.symm.trans s1) (by decide)
  exact absurd (h1327.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1330⟩ := (S 5).1 h1326
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1331⟩ := (S 16).1 h1330
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h1331.symm.trans h873) (by decide)
  exact absurd (h1331.symm.trans h1323) (by decide)
  exact absurd (h1331.symm.trans s1) (by decide)
  exact absurd (h1330.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1332⟩ := (S 3).1 h1324
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1333⟩ := (S 4).1 h1332
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1334⟩ := (S 5).1 h1333
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1335⟩ := (S 16).1 h1334
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h1335.symm.trans h873) (by decide)
  exact absurd (h1335.symm.trans h1323) (by decide)
  exact absurd (h1335.symm.trans s1) (by decide)
  exact absurd (h1334.symm.trans s1) (by decide)
  exact absurd (h1333.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1336⟩ := (S 5).1 h1332
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1337⟩ := (S 16).1 h1336
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h1337.symm.trans h873) (by decide)
  exact absurd (h1337.symm.trans h1323) (by decide)
  exact absurd (h1337.symm.trans s1) (by decide)
  exact absurd (h1336.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1338⟩ := (S 4).1 h1324
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1339⟩ := (S 5).1 h1338
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1340⟩ := (S 16).1 h1339
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h1340.symm.trans h873) (by decide)
  exact absurd (h1340.symm.trans h1323) (by decide)
  exact absurd (h1340.symm.trans s1) (by decide)
  exact absurd (h1339.symm.trans s1) (by decide)
  exact absurd (h1338.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1341⟩ := (S 15).1 h874
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1342⟩ := (S 18).2 h1323
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1343⟩ := (S 3).1 h1341
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1344⟩ := (S 4).1 h1343
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1345⟩ := (S 5).1 h1344
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1346⟩ := (S 16).1 h1345
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h1346.symm.trans h873) (by decide)
  exact absurd (h1346.symm.trans h1342) (by decide)
  exact absurd (h1346.symm.trans s1) (by decide)
  exact absurd (h1345.symm.trans s1) (by decide)
  exact absurd (h1344.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1347⟩ := (S 5).1 h1343
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1348⟩ := (S 16).1 h1347
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h1348.symm.trans h873) (by decide)
  exact absurd (h1348.symm.trans h1342) (by decide)
  exact absurd (h1348.symm.trans s1) (by decide)
  exact absurd (h1347.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1349⟩ := (S 3).1 h1341
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1350⟩ := (S 4).1 h1349
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1351⟩ := (S 5).1 h1350
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1352⟩ := (S 16).1 h1351
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h1352.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1353⟩ := (S 7).1 h1352
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1353.symm.trans h1342) (by decide)
  obtain ⟨w, hw, h1354⟩ := (S 19).1 h1353
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1354.symm.trans h1342) (by decide)
  obtain ⟨w, hw, h1355⟩ := (S 8).2 h1342
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1355.symm.trans h1354) (by decide)
  obtain ⟨w, hw, h1356⟩ := (S 9).1 h1354
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1357⟩ := (S 10).2 h1355
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1357.symm.trans h1356) (by decide)
  obtain ⟨w, hw, h1358⟩ := (S 20).2 h1357
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1358.symm.trans h1356) (by decide)
  obtain ⟨w, hw, h1359⟩ := (S 1).2 h1358
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1359.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1360⟩ := (S 13).2 h1359
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1360.symm.trans h1) (by decide)
  exact absurd (h1360.symm.trans h1341) (by decide)
  exact absurd (h1356.symm.trans h1355) (by decide)
  exact absurd (h1352.symm.trans s1) (by decide)
  exact absurd (h1351.symm.trans s1) (by decide)
  exact absurd (h1350.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1361⟩ := (S 5).1 h1349
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1362⟩ := (S 16).1 h1361
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h1362.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1363⟩ := (S 7).1 h1362
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1363.symm.trans h1342) (by decide)
  obtain ⟨w, hw, h1364⟩ := (S 19).1 h1363
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1364.symm.trans h1342) (by decide)
  obtain ⟨w, hw, h1365⟩ := (S 8).2 h1342
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1365.symm.trans h1364) (by decide)
  obtain ⟨w, hw, h1366⟩ := (S 9).1 h1364
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1367⟩ := (S 10).2 h1365
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1367.symm.trans h1366) (by decide)
  obtain ⟨w, hw, h1368⟩ := (S 20).2 h1367
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1368.symm.trans h1366) (by decide)
  obtain ⟨w, hw, h1369⟩ := (S 1).2 h1368
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1369.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1370⟩ := (S 13).2 h1369
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1370.symm.trans h1) (by decide)
  exact absurd (h1370.symm.trans h1341) (by decide)
  exact absurd (h1366.symm.trans h1365) (by decide)
  exact absurd (h1362.symm.trans s1) (by decide)
  exact absurd (h1361.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1371⟩ := (S 4).1 h1341
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1372⟩ := (S 5).1 h1371
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1373⟩ := (S 16).1 h1372
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h1373.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1374⟩ := (S 18).2 h1323
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1374.symm.trans h1373) (by decide)
  obtain ⟨w, hw, h1375⟩ := (S 7).1 h1373
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1375.symm.trans h1374) (by decide)
  obtain ⟨w, hw, h1376⟩ := (S 19).1 h1375
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1376.symm.trans h1374) (by decide)
  obtain ⟨w, hw, h1377⟩ := (S 8).2 h1374
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1377.symm.trans h1376) (by decide)
  obtain ⟨w, hw, h1378⟩ := (S 9).1 h1376
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1379⟩ := (S 10).2 h1377
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1379.symm.trans h1378) (by decide)
  obtain ⟨w, hw, h1380⟩ := (S 20).2 h1379
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1380.symm.trans h1378) (by decide)
  obtain ⟨w, hw, h1381⟩ := (S 1).2 h1380
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1381.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1382⟩ := (S 13).2 h1381
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1382.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1383⟩ := (S 3).2 h1382
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1383.symm.trans h1341) (by decide)
  exact absurd (h1383.symm.trans h1371) (by decide)
  exact absurd (h1378.symm.trans h1377) (by decide)
  exact absurd (h1373.symm.trans s1) (by decide)
  exact absurd (h1372.symm.trans s1) (by decide)
  exact absurd (h1371.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1384⟩ := (S 2).1 h1
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1385⟩ := (S 7).2 h873
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1386⟩ := (S 8).2 h1385
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1387⟩ := (S 9).2 h1386
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1388⟩ := (S 0).2 h1387
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1389⟩ := (S 11).2 h1388
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1390⟩ := (S 1).2 h1389
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1390.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1391⟩ := (S 13).2 h1390
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1391.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1392⟩ := (S 14).1 h1384
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h1392.symm.trans h1391) (by decide)
  obtain ⟨w, hw, h1393⟩ := (S 3).2 h1391
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1393.symm.trans h1392) (by decide)
  obtain ⟨w, hw, h1394⟩ := (S 4).1 h1392
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1394.symm.trans h1393) (by decide)
  obtain ⟨w, hw, h1395⟩ := (S 6).1 h1394
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1395.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1396⟩ := (S 18).1 h1395
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1396.symm.trans h873) (by decide)
  exact absurd (h1396.symm.trans h1385) (by decide)
  obtain ⟨w, hw, h1397⟩ := (S 15).1 h1392
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1397.symm.trans h1391) (by decide)
  obtain ⟨w, hw, h1398⟩ := (S 3).2 h1391
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1398.symm.trans h1397) (by decide)
  obtain ⟨w, hw, h1399⟩ := (S 4).1 h1397
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1399.symm.trans h1398) (by decide)
  obtain ⟨w, hw, h1400⟩ := (S 6).1 h1399
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1400.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1401⟩ := (S 18).1 h1400
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1401.symm.trans h873) (by decide)
  exact absurd (h1401.symm.trans h1385) (by decide)
  exact absurd (h1389.symm.trans h1) (by decide)
  exact absurd (h1389.symm.trans s0) (by decide)
  exact absurd (h1388.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1402⟩ := (S 10).2 h1387
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1403⟩ := (S 0).2 h1402
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1404⟩ := (S 11).2 h1403
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1405⟩ := (S 1).2 h1404
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1405.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1406⟩ := (S 13).2 h1405
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1406.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1407⟩ := (S 14).1 h1384
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h1407.symm.trans h1406) (by decide)
  obtain ⟨w, hw, h1408⟩ := (S 3).2 h1406
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1408.symm.trans h1407) (by decide)
  obtain ⟨w, hw, h1409⟩ := (S 4).1 h1407
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1409.symm.trans h1408) (by decide)
  obtain ⟨w, hw, h1410⟩ := (S 6).1 h1409
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1410.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1411⟩ := (S 18).1 h1410
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1411.symm.trans h873) (by decide)
  exact absurd (h1411.symm.trans h1385) (by decide)
  obtain ⟨w, hw, h1412⟩ := (S 15).1 h1407
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1412.symm.trans h1406) (by decide)
  obtain ⟨w, hw, h1413⟩ := (S 3).2 h1406
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1413.symm.trans h1412) (by decide)
  obtain ⟨w, hw, h1414⟩ := (S 4).1 h1412
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1414.symm.trans h1413) (by decide)
  obtain ⟨w, hw, h1415⟩ := (S 6).1 h1414
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1415.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1416⟩ := (S 18).1 h1415
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1416.symm.trans h873) (by decide)
  exact absurd (h1416.symm.trans h1385) (by decide)
  exact absurd (h1404.symm.trans h1) (by decide)
  exact absurd (h1404.symm.trans s0) (by decide)
  exact absurd (h1403.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1417⟩ := (S 20).2 h1402
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1418⟩ := (S 0).2 h1417
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1419⟩ := (S 11).2 h1418
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1420⟩ := (S 1).2 h1419
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1420.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1421⟩ := (S 13).2 h1420
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1421.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1422⟩ := (S 14).1 h1384
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h1422.symm.trans h1421) (by decide)
  obtain ⟨w, hw, h1423⟩ := (S 3).2 h1421
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1423.symm.trans h1422) (by decide)
  obtain ⟨w, hw, h1424⟩ := (S 4).1 h1422
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1424.symm.trans h1423) (by decide)
  obtain ⟨w, hw, h1425⟩ := (S 6).1 h1424
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1425.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1426⟩ := (S 18).1 h1425
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1426.symm.trans h873) (by decide)
  exact absurd (h1426.symm.trans h1385) (by decide)
  obtain ⟨w, hw, h1427⟩ := (S 15).1 h1422
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1427.symm.trans h1421) (by decide)
  obtain ⟨w, hw, h1428⟩ := (S 3).2 h1421
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1428.symm.trans h1427) (by decide)
  obtain ⟨w, hw, h1429⟩ := (S 4).1 h1427
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1429.symm.trans h1428) (by decide)
  obtain ⟨w, hw, h1430⟩ := (S 6).1 h1429
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1430.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1431⟩ := (S 18).1 h1430
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1431.symm.trans h873) (by decide)
  exact absurd (h1431.symm.trans h1385) (by decide)
  exact absurd (h1419.symm.trans h1) (by decide)
  exact absurd (h1419.symm.trans s0) (by decide)
  exact absurd (h1418.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1432⟩ := (S 1).2 h1417
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1432.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1433⟩ := (S 13).2 h1432
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1433.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1434⟩ := (S 14).1 h1384
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h1434.symm.trans h1433) (by decide)
  obtain ⟨w, hw, h1435⟩ := (S 3).2 h1433
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1435.symm.trans h1434) (by decide)
  obtain ⟨w, hw, h1436⟩ := (S 4).1 h1434
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1436.symm.trans h1435) (by decide)
  obtain ⟨w, hw, h1437⟩ := (S 6).1 h1436
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1437.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1438⟩ := (S 18).1 h1437
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1438.symm.trans h873) (by decide)
  exact absurd (h1438.symm.trans h1385) (by decide)
  obtain ⟨w, hw, h1439⟩ := (S 15).1 h1434
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1439.symm.trans h1433) (by decide)
  obtain ⟨w, hw, h1440⟩ := (S 3).2 h1433
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1440.symm.trans h1439) (by decide)
  obtain ⟨w, hw, h1441⟩ := (S 4).1 h1439
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1441.symm.trans h1440) (by decide)
  obtain ⟨w, hw, h1442⟩ := (S 6).1 h1441
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1442.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1443⟩ := (S 18).1 h1442
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1443.symm.trans h873) (by decide)
  exact absurd (h1443.symm.trans h1385) (by decide)
  obtain ⟨w, hw, h1444⟩ := (S 10).2 h1386
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1445⟩ := (S 0).2 h1444
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1446⟩ := (S 11).2 h1445
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1447⟩ := (S 1).2 h1446
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1447.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1448⟩ := (S 13).2 h1447
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1448.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1449⟩ := (S 14).1 h1384
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h1449.symm.trans h1448) (by decide)
  obtain ⟨w, hw, h1450⟩ := (S 3).2 h1448
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1450.symm.trans h1449) (by decide)
  obtain ⟨w, hw, h1451⟩ := (S 4).1 h1449
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1451.symm.trans h1450) (by decide)
  obtain ⟨w, hw, h1452⟩ := (S 6).1 h1451
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1452.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1453⟩ := (S 18).1 h1452
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1453.symm.trans h873) (by decide)
  exact absurd (h1453.symm.trans h1385) (by decide)
  obtain ⟨w, hw, h1454⟩ := (S 15).1 h1449
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1454.symm.trans h1448) (by decide)
  obtain ⟨w, hw, h1455⟩ := (S 3).2 h1448
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1455.symm.trans h1454) (by decide)
  obtain ⟨w, hw, h1456⟩ := (S 4).1 h1454
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1456.symm.trans h1455) (by decide)
  obtain ⟨w, hw, h1457⟩ := (S 6).1 h1456
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1457.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1458⟩ := (S 18).1 h1457
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1458.symm.trans h873) (by decide)
  exact absurd (h1458.symm.trans h1385) (by decide)
  exact absurd (h1446.symm.trans h1) (by decide)
  exact absurd (h1446.symm.trans s0) (by decide)
  exact absurd (h1445.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1459⟩ := (S 20).2 h1444
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1460⟩ := (S 0).2 h1459
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1461⟩ := (S 11).2 h1460
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1462⟩ := (S 1).2 h1461
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1462.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1463⟩ := (S 13).2 h1462
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1463.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1464⟩ := (S 14).1 h1384
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h1464.symm.trans h1463) (by decide)
  obtain ⟨w, hw, h1465⟩ := (S 3).2 h1463
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1465.symm.trans h1464) (by decide)
  obtain ⟨w, hw, h1466⟩ := (S 4).1 h1464
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1466.symm.trans h1465) (by decide)
  obtain ⟨w, hw, h1467⟩ := (S 6).1 h1466
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1467.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1468⟩ := (S 18).1 h1467
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1468.symm.trans h873) (by decide)
  exact absurd (h1468.symm.trans h1385) (by decide)
  obtain ⟨w, hw, h1469⟩ := (S 15).1 h1464
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1469.symm.trans h1463) (by decide)
  obtain ⟨w, hw, h1470⟩ := (S 3).2 h1463
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1470.symm.trans h1469) (by decide)
  obtain ⟨w, hw, h1471⟩ := (S 4).1 h1469
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1471.symm.trans h1470) (by decide)
  obtain ⟨w, hw, h1472⟩ := (S 6).1 h1471
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1472.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1473⟩ := (S 18).1 h1472
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1473.symm.trans h873) (by decide)
  exact absurd (h1473.symm.trans h1385) (by decide)
  exact absurd (h1461.symm.trans h1) (by decide)
  exact absurd (h1461.symm.trans s0) (by decide)
  exact absurd (h1460.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1474⟩ := (S 1).2 h1459
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1474.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1475⟩ := (S 13).2 h1474
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1475.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1476⟩ := (S 14).1 h1384
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h1476.symm.trans h1475) (by decide)
  obtain ⟨w, hw, h1477⟩ := (S 3).2 h1475
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1477.symm.trans h1476) (by decide)
  obtain ⟨w, hw, h1478⟩ := (S 4).1 h1476
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1478.symm.trans h1477) (by decide)
  obtain ⟨w, hw, h1479⟩ := (S 6).1 h1478
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1479.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1480⟩ := (S 18).1 h1479
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1480.symm.trans h873) (by decide)
  exact absurd (h1480.symm.trans h1385) (by decide)
  obtain ⟨w, hw, h1481⟩ := (S 15).1 h1476
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1481.symm.trans h1475) (by decide)
  obtain ⟨w, hw, h1482⟩ := (S 3).2 h1475
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1482.symm.trans h1481) (by decide)
  obtain ⟨w, hw, h1483⟩ := (S 4).1 h1481
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1483.symm.trans h1482) (by decide)
  obtain ⟨w, hw, h1484⟩ := (S 6).1 h1483
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1484.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1485⟩ := (S 18).1 h1484
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1485.symm.trans h873) (by decide)
  exact absurd (h1485.symm.trans h1385) (by decide)
  obtain ⟨w, hw, h1486⟩ := (S 19).2 h1385
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1487⟩ := (S 8).2 h1486
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1488⟩ := (S 9).2 h1487
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1489⟩ := (S 0).2 h1488
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1490⟩ := (S 11).2 h1489
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1491⟩ := (S 1).2 h1490
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1491.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1492⟩ := (S 13).2 h1491
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1492.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1493⟩ := (S 14).1 h1384
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h1493.symm.trans h1492) (by decide)
  obtain ⟨w, hw, h1494⟩ := (S 3).2 h1492
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1494.symm.trans h1493) (by decide)
  obtain ⟨w, hw, h1495⟩ := (S 4).1 h1493
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1495.symm.trans h1494) (by decide)
  obtain ⟨w, hw, h1496⟩ := (S 6).1 h1495
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1496.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1497⟩ := (S 18).1 h1496
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1497.symm.trans h873) (by decide)
  exact absurd (h1497.symm.trans h1486) (by decide)
  obtain ⟨w, hw, h1498⟩ := (S 15).1 h1493
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1498.symm.trans h1492) (by decide)
  obtain ⟨w, hw, h1499⟩ := (S 3).2 h1492
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1499.symm.trans h1498) (by decide)
  obtain ⟨w, hw, h1500⟩ := (S 4).1 h1498
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1500.symm.trans h1499) (by decide)
  obtain ⟨w, hw, h1501⟩ := (S 6).1 h1500
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1501.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1502⟩ := (S 18).1 h1501
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1502.symm.trans h873) (by decide)
  exact absurd (h1502.symm.trans h1486) (by decide)
  exact absurd (h1490.symm.trans h1) (by decide)
  exact absurd (h1490.symm.trans s0) (by decide)
  exact absurd (h1489.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1503⟩ := (S 10).2 h1488
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1504⟩ := (S 0).2 h1503
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1505⟩ := (S 11).2 h1504
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1506⟩ := (S 1).2 h1505
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1506.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1507⟩ := (S 13).2 h1506
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1507.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1508⟩ := (S 14).1 h1384
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h1508.symm.trans h1507) (by decide)
  obtain ⟨w, hw, h1509⟩ := (S 3).2 h1507
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1509.symm.trans h1508) (by decide)
  obtain ⟨w, hw, h1510⟩ := (S 4).1 h1508
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1510.symm.trans h1509) (by decide)
  obtain ⟨w, hw, h1511⟩ := (S 6).1 h1510
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1511.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1512⟩ := (S 18).1 h1511
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1512.symm.trans h873) (by decide)
  exact absurd (h1512.symm.trans h1486) (by decide)
  obtain ⟨w, hw, h1513⟩ := (S 15).1 h1508
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1513.symm.trans h1507) (by decide)
  obtain ⟨w, hw, h1514⟩ := (S 3).2 h1507
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1514.symm.trans h1513) (by decide)
  obtain ⟨w, hw, h1515⟩ := (S 4).1 h1513
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1515.symm.trans h1514) (by decide)
  obtain ⟨w, hw, h1516⟩ := (S 6).1 h1515
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1516.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1517⟩ := (S 18).1 h1516
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1517.symm.trans h873) (by decide)
  exact absurd (h1517.symm.trans h1486) (by decide)
  exact absurd (h1505.symm.trans h1) (by decide)
  exact absurd (h1505.symm.trans s0) (by decide)
  exact absurd (h1504.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1518⟩ := (S 20).2 h1503
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1519⟩ := (S 0).2 h1518
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1520⟩ := (S 11).2 h1519
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1521⟩ := (S 1).2 h1520
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1521.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1522⟩ := (S 13).2 h1521
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1522.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1523⟩ := (S 14).1 h1384
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h1523.symm.trans h1522) (by decide)
  obtain ⟨w, hw, h1524⟩ := (S 3).2 h1522
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1524.symm.trans h1523) (by decide)
  obtain ⟨w, hw, h1525⟩ := (S 4).1 h1523
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1525.symm.trans h1524) (by decide)
  obtain ⟨w, hw, h1526⟩ := (S 6).1 h1525
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1526.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1527⟩ := (S 18).1 h1526
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1527.symm.trans h873) (by decide)
  exact absurd (h1527.symm.trans h1486) (by decide)
  obtain ⟨w, hw, h1528⟩ := (S 15).1 h1523
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1528.symm.trans h1522) (by decide)
  obtain ⟨w, hw, h1529⟩ := (S 3).2 h1522
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1529.symm.trans h1528) (by decide)
  obtain ⟨w, hw, h1530⟩ := (S 4).1 h1528
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1530.symm.trans h1529) (by decide)
  obtain ⟨w, hw, h1531⟩ := (S 6).1 h1530
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1531.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1532⟩ := (S 18).1 h1531
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1532.symm.trans h873) (by decide)
  exact absurd (h1532.symm.trans h1486) (by decide)
  exact absurd (h1520.symm.trans h1) (by decide)
  exact absurd (h1520.symm.trans s0) (by decide)
  exact absurd (h1519.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1533⟩ := (S 1).2 h1518
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1533.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1534⟩ := (S 13).2 h1533
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1534.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1535⟩ := (S 14).1 h1384
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h1535.symm.trans h1534) (by decide)
  obtain ⟨w, hw, h1536⟩ := (S 3).2 h1534
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1536.symm.trans h1535) (by decide)
  obtain ⟨w, hw, h1537⟩ := (S 4).1 h1535
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1537.symm.trans h1536) (by decide)
  obtain ⟨w, hw, h1538⟩ := (S 6).1 h1537
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1538.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1539⟩ := (S 18).1 h1538
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1539.symm.trans h873) (by decide)
  exact absurd (h1539.symm.trans h1486) (by decide)
  obtain ⟨w, hw, h1540⟩ := (S 15).1 h1535
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1540.symm.trans h1534) (by decide)
  obtain ⟨w, hw, h1541⟩ := (S 3).2 h1534
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1541.symm.trans h1540) (by decide)
  obtain ⟨w, hw, h1542⟩ := (S 4).1 h1540
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1542.symm.trans h1541) (by decide)
  obtain ⟨w, hw, h1543⟩ := (S 6).1 h1542
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1543.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1544⟩ := (S 18).1 h1543
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1544.symm.trans h873) (by decide)
  exact absurd (h1544.symm.trans h1486) (by decide)
  obtain ⟨w, hw, h1545⟩ := (S 10).2 h1487
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1546⟩ := (S 0).2 h1545
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1547⟩ := (S 11).2 h1546
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1548⟩ := (S 1).2 h1547
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1548.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1549⟩ := (S 13).2 h1548
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1549.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1550⟩ := (S 14).1 h1384
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h1550.symm.trans h1549) (by decide)
  obtain ⟨w, hw, h1551⟩ := (S 3).2 h1549
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1551.symm.trans h1550) (by decide)
  obtain ⟨w, hw, h1552⟩ := (S 4).1 h1550
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1552.symm.trans h1551) (by decide)
  obtain ⟨w, hw, h1553⟩ := (S 6).1 h1552
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1553.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1554⟩ := (S 18).1 h1553
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1554.symm.trans h873) (by decide)
  exact absurd (h1554.symm.trans h1486) (by decide)
  obtain ⟨w, hw, h1555⟩ := (S 15).1 h1550
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1555.symm.trans h1549) (by decide)
  obtain ⟨w, hw, h1556⟩ := (S 3).2 h1549
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1556.symm.trans h1555) (by decide)
  obtain ⟨w, hw, h1557⟩ := (S 4).1 h1555
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1557.symm.trans h1556) (by decide)
  obtain ⟨w, hw, h1558⟩ := (S 6).1 h1557
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1558.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1559⟩ := (S 18).1 h1558
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1559.symm.trans h873) (by decide)
  exact absurd (h1559.symm.trans h1486) (by decide)
  exact absurd (h1547.symm.trans h1) (by decide)
  exact absurd (h1547.symm.trans s0) (by decide)
  exact absurd (h1546.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1560⟩ := (S 20).2 h1545
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1561⟩ := (S 0).2 h1560
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1562⟩ := (S 11).2 h1561
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1563⟩ := (S 1).2 h1562
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1563.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1564⟩ := (S 13).2 h1563
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1564.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1565⟩ := (S 14).1 h1384
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h1565.symm.trans h1564) (by decide)
  obtain ⟨w, hw, h1566⟩ := (S 3).2 h1564
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1566.symm.trans h1565) (by decide)
  obtain ⟨w, hw, h1567⟩ := (S 4).1 h1565
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1567.symm.trans h1566) (by decide)
  obtain ⟨w, hw, h1568⟩ := (S 6).1 h1567
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1568.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1569⟩ := (S 18).1 h1568
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1569.symm.trans h873) (by decide)
  exact absurd (h1569.symm.trans h1486) (by decide)
  obtain ⟨w, hw, h1570⟩ := (S 15).1 h1565
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1570.symm.trans h1564) (by decide)
  obtain ⟨w, hw, h1571⟩ := (S 3).2 h1564
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1571.symm.trans h1570) (by decide)
  obtain ⟨w, hw, h1572⟩ := (S 4).1 h1570
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1572.symm.trans h1571) (by decide)
  obtain ⟨w, hw, h1573⟩ := (S 6).1 h1572
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1573.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1574⟩ := (S 18).1 h1573
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1574.symm.trans h873) (by decide)
  exact absurd (h1574.symm.trans h1486) (by decide)
  exact absurd (h1562.symm.trans h1) (by decide)
  exact absurd (h1562.symm.trans s0) (by decide)
  exact absurd (h1561.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1575⟩ := (S 1).2 h1560
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1575.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1576⟩ := (S 13).2 h1575
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1576.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1577⟩ := (S 14).1 h1384
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h1577.symm.trans h1576) (by decide)
  obtain ⟨w, hw, h1578⟩ := (S 3).2 h1576
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1578.symm.trans h1577) (by decide)
  obtain ⟨w, hw, h1579⟩ := (S 4).1 h1577
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1579.symm.trans h1578) (by decide)
  obtain ⟨w, hw, h1580⟩ := (S 6).1 h1579
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1580.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1581⟩ := (S 18).1 h1580
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1581.symm.trans h873) (by decide)
  exact absurd (h1581.symm.trans h1486) (by decide)
  obtain ⟨w, hw, h1582⟩ := (S 15).1 h1577
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1582.symm.trans h1576) (by decide)
  obtain ⟨w, hw, h1583⟩ := (S 3).2 h1576
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1583.symm.trans h1582) (by decide)
  obtain ⟨w, hw, h1584⟩ := (S 4).1 h1582
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1584.symm.trans h1583) (by decide)
  obtain ⟨w, hw, h1585⟩ := (S 6).1 h1584
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1585.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1586⟩ := (S 18).1 h1585
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1586.symm.trans h873) (by decide)
  exact absurd (h1586.symm.trans h1486) (by decide)
  obtain ⟨w, hw, h1587⟩ := (S 9).2 h1486
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1588⟩ := (S 0).2 h1587
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1589⟩ := (S 11).2 h1588
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1590⟩ := (S 1).2 h1589
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1590.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1591⟩ := (S 13).2 h1590
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1591.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1592⟩ := (S 14).1 h1384
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h1592.symm.trans h1591) (by decide)
  obtain ⟨w, hw, h1593⟩ := (S 3).2 h1591
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1593.symm.trans h1592) (by decide)
  obtain ⟨w, hw, h1594⟩ := (S 4).1 h1592
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1594.symm.trans h1593) (by decide)
  obtain ⟨w, hw, h1595⟩ := (S 6).1 h1594
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1595.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1596⟩ := (S 18).1 h1595
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1596.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1597⟩ := (S 8).1 h1596
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1597.symm.trans h1486) (by decide)
  obtain ⟨w, hw, h1598⟩ := (S 10).1 h1597
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1598.symm.trans h1587) (by decide)
  obtain ⟨w, hw, h1599⟩ := (S 20).1 h1598
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1599.symm.trans h1587) (by decide)
  exact absurd (h1599.symm.trans h1589) (by decide)
  obtain ⟨w, hw, h1600⟩ := (S 15).1 h1592
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1600.symm.trans h1591) (by decide)
  obtain ⟨w, hw, h1601⟩ := (S 3).2 h1591
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1601.symm.trans h1600) (by decide)
  obtain ⟨w, hw, h1602⟩ := (S 4).1 h1600
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1602.symm.trans h1601) (by decide)
  obtain ⟨w, hw, h1603⟩ := (S 6).1 h1602
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1603.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1604⟩ := (S 18).1 h1603
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1604.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1605⟩ := (S 8).1 h1604
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1605.symm.trans h1486) (by decide)
  obtain ⟨w, hw, h1606⟩ := (S 10).1 h1605
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1606.symm.trans h1587) (by decide)
  obtain ⟨w, hw, h1607⟩ := (S 20).1 h1606
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1607.symm.trans h1587) (by decide)
  exact absurd (h1607.symm.trans h1589) (by decide)
  exact absurd (h1589.symm.trans h1) (by decide)
  exact absurd (h1589.symm.trans s0) (by decide)
  exact absurd (h1588.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1608⟩ := (S 10).2 h1587
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1609⟩ := (S 0).2 h1608
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1610⟩ := (S 11).2 h1609
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1611⟩ := (S 1).2 h1610
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1611.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1612⟩ := (S 13).2 h1611
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1612.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1613⟩ := (S 14).1 h1384
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h1613.symm.trans h1612) (by decide)
  obtain ⟨w, hw, h1614⟩ := (S 3).2 h1612
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1614.symm.trans h1613) (by decide)
  obtain ⟨w, hw, h1615⟩ := (S 4).1 h1613
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1615.symm.trans h1614) (by decide)
  obtain ⟨w, hw, h1616⟩ := (S 6).1 h1615
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1616.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1617⟩ := (S 18).1 h1616
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1617.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1618⟩ := (S 8).1 h1617
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1618.symm.trans h1486) (by decide)
  exact absurd (h1618.symm.trans h1587) (by decide)
  obtain ⟨w, hw, h1619⟩ := (S 15).1 h1613
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1619.symm.trans h1612) (by decide)
  obtain ⟨w, hw, h1620⟩ := (S 3).2 h1612
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1620.symm.trans h1619) (by decide)
  obtain ⟨w, hw, h1621⟩ := (S 4).1 h1619
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1621.symm.trans h1620) (by decide)
  obtain ⟨w, hw, h1622⟩ := (S 6).1 h1621
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1622.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1623⟩ := (S 18).1 h1622
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1623.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1624⟩ := (S 8).1 h1623
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1624.symm.trans h1486) (by decide)
  exact absurd (h1624.symm.trans h1587) (by decide)
  exact absurd (h1610.symm.trans h1) (by decide)
  exact absurd (h1610.symm.trans s0) (by decide)
  exact absurd (h1609.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1625⟩ := (S 20).2 h1608
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1626⟩ := (S 0).2 h1625
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1627⟩ := (S 11).2 h1626
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1628⟩ := (S 1).2 h1627
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1628.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1629⟩ := (S 13).2 h1628
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1629.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1630⟩ := (S 14).1 h1384
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h1630.symm.trans h1629) (by decide)
  obtain ⟨w, hw, h1631⟩ := (S 3).2 h1629
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1631.symm.trans h1630) (by decide)
  obtain ⟨w, hw, h1632⟩ := (S 4).1 h1630
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1632.symm.trans h1631) (by decide)
  obtain ⟨w, hw, h1633⟩ := (S 6).1 h1632
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1633.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1634⟩ := (S 18).1 h1633
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1634.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1635⟩ := (S 8).1 h1634
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1635.symm.trans h1486) (by decide)
  exact absurd (h1635.symm.trans h1587) (by decide)
  obtain ⟨w, hw, h1636⟩ := (S 15).1 h1630
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1636.symm.trans h1629) (by decide)
  obtain ⟨w, hw, h1637⟩ := (S 3).2 h1629
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1637.symm.trans h1636) (by decide)
  obtain ⟨w, hw, h1638⟩ := (S 4).1 h1636
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1638.symm.trans h1637) (by decide)
  obtain ⟨w, hw, h1639⟩ := (S 6).1 h1638
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1639.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1640⟩ := (S 18).1 h1639
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1640.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1641⟩ := (S 8).1 h1640
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1641.symm.trans h1486) (by decide)
  exact absurd (h1641.symm.trans h1587) (by decide)
  exact absurd (h1627.symm.trans h1) (by decide)
  exact absurd (h1627.symm.trans s0) (by decide)
  exact absurd (h1626.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1642⟩ := (S 1).2 h1625
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1642.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1643⟩ := (S 13).2 h1642
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1643.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1644⟩ := (S 14).1 h1384
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h1644.symm.trans h1643) (by decide)
  obtain ⟨w, hw, h1645⟩ := (S 3).2 h1643
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1645.symm.trans h1644) (by decide)
  obtain ⟨w, hw, h1646⟩ := (S 4).1 h1644
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1646.symm.trans h1645) (by decide)
  obtain ⟨w, hw, h1647⟩ := (S 6).1 h1646
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1647.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1648⟩ := (S 18).1 h1647
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1648.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1649⟩ := (S 8).1 h1648
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1649.symm.trans h1486) (by decide)
  exact absurd (h1649.symm.trans h1587) (by decide)
  obtain ⟨w, hw, h1650⟩ := (S 15).1 h1644
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1650.symm.trans h1643) (by decide)
  obtain ⟨w, hw, h1651⟩ := (S 3).2 h1643
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1651.symm.trans h1650) (by decide)
  obtain ⟨w, hw, h1652⟩ := (S 4).1 h1650
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1652.symm.trans h1651) (by decide)
  obtain ⟨w, hw, h1653⟩ := (S 6).1 h1652
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1653.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1654⟩ := (S 18).1 h1653
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1654.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1655⟩ := (S 8).1 h1654
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1655.symm.trans h1486) (by decide)
  exact absurd (h1655.symm.trans h1587) (by decide)
  obtain ⟨w, hw, h1656⟩ := (S 7).2 h873
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1657⟩ := (S 15).1 h1384
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1658⟩ := (S 8).2 h1656
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1659⟩ := (S 3).1 h1657
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1660⟩ := (S 9).2 h1658
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1661⟩ := (S 0).2 h1660
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1662⟩ := (S 11).2 h1661
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1663⟩ := (S 1).2 h1662
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1663.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1664⟩ := (S 13).2 h1663
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1664.symm.trans h1) (by decide)
  exact absurd (h1664.symm.trans h1657) (by decide)
  exact absurd (h1662.symm.trans h1) (by decide)
  exact absurd (h1662.symm.trans s0) (by decide)
  exact absurd (h1661.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1665⟩ := (S 4).1 h1659
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1666⟩ := (S 5).1 h1665
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1667⟩ := (S 16).1 h1666
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1668⟩ := (S 6).1 h1667
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1668.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1669⟩ := (S 18).1 h1668
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1669.symm.trans h873) (by decide)
  exact absurd (h1669.symm.trans h1656) (by decide)
  exact absurd (h1667.symm.trans h873) (by decide)
  exact absurd (h1667.symm.trans s1) (by decide)
  exact absurd (h1666.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1670⟩ := (S 6).1 h1665
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1670.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1671⟩ := (S 18).1 h1670
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1671.symm.trans h873) (by decide)
  exact absurd (h1671.symm.trans h1656) (by decide)
  obtain ⟨w, hw, h1672⟩ := (S 5).1 h1659
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1673⟩ := (S 16).1 h1672
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1674⟩ := (S 6).1 h1673
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1674.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1675⟩ := (S 18).1 h1674
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1675.symm.trans h873) (by decide)
  exact absurd (h1675.symm.trans h1656) (by decide)
  exact absurd (h1673.symm.trans h873) (by decide)
  exact absurd (h1673.symm.trans s1) (by decide)
  exact absurd (h1672.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1676⟩ := (S 3).1 h1657
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1677⟩ := (S 10).2 h1658
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1678⟩ := (S 0).2 h1677
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1679⟩ := (S 11).2 h1678
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1680⟩ := (S 1).2 h1679
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1680.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1681⟩ := (S 13).2 h1680
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1681.symm.trans h1) (by decide)
  exact absurd (h1681.symm.trans h1657) (by decide)
  exact absurd (h1679.symm.trans h1) (by decide)
  exact absurd (h1679.symm.trans s0) (by decide)
  exact absurd (h1678.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1682⟩ := (S 4).1 h1676
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1683⟩ := (S 5).1 h1682
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1684⟩ := (S 16).1 h1683
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1685⟩ := (S 6).1 h1684
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1685.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1686⟩ := (S 18).1 h1685
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1686.symm.trans h873) (by decide)
  exact absurd (h1686.symm.trans h1656) (by decide)
  exact absurd (h1684.symm.trans h873) (by decide)
  exact absurd (h1684.symm.trans s1) (by decide)
  exact absurd (h1683.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1687⟩ := (S 6).1 h1682
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1687.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1688⟩ := (S 18).1 h1687
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1688.symm.trans h873) (by decide)
  exact absurd (h1688.symm.trans h1656) (by decide)
  obtain ⟨w, hw, h1689⟩ := (S 5).1 h1676
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1690⟩ := (S 16).1 h1689
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1691⟩ := (S 6).1 h1690
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1691.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1692⟩ := (S 18).1 h1691
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1692.symm.trans h873) (by decide)
  exact absurd (h1692.symm.trans h1656) (by decide)
  exact absurd (h1690.symm.trans h873) (by decide)
  exact absurd (h1690.symm.trans s1) (by decide)
  exact absurd (h1689.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1693⟩ := (S 8).2 h1656
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1694⟩ := (S 4).1 h1657
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1695⟩ := (S 5).1 h1694
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1696⟩ := (S 16).1 h1695
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1697⟩ := (S 6).1 h1696
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1697.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1698⟩ := (S 18).1 h1697
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1698.symm.trans h873) (by decide)
  exact absurd (h1698.symm.trans h1656) (by decide)
  exact absurd (h1696.symm.trans h873) (by decide)
  exact absurd (h1696.symm.trans s1) (by decide)
  exact absurd (h1695.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1699⟩ := (S 6).1 h1694
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1699.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1700⟩ := (S 18).1 h1699
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1700.symm.trans h873) (by decide)
  exact absurd (h1700.symm.trans h1656) (by decide)
  obtain ⟨w, hw, h1701⟩ := (S 4).1 h1657
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1702⟩ := (S 5).1 h1701
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1703⟩ := (S 16).1 h1702
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1704⟩ := (S 6).1 h1703
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1704.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1705⟩ := (S 18).1 h1704
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1705.symm.trans h873) (by decide)
  exact absurd (h1705.symm.trans h1656) (by decide)
  exact absurd (h1703.symm.trans h873) (by decide)
  exact absurd (h1703.symm.trans s1) (by decide)
  exact absurd (h1702.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1706⟩ := (S 6).1 h1701
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1706.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1707⟩ := (S 18).1 h1706
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1707.symm.trans h873) (by decide)
  exact absurd (h1707.symm.trans h1656) (by decide)
  obtain ⟨w, hw, h1708⟩ := (S 15).1 h1384
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1709⟩ := (S 19).2 h1656
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1710⟩ := (S 3).1 h1708
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1711⟩ := (S 8).2 h1709
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1712⟩ := (S 4).1 h1710
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1713⟩ := (S 5).1 h1712
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1714⟩ := (S 16).1 h1713
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1715⟩ := (S 6).1 h1714
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1715.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1716⟩ := (S 18).1 h1715
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1716.symm.trans h873) (by decide)
  exact absurd (h1716.symm.trans h1709) (by decide)
  exact absurd (h1714.symm.trans h873) (by decide)
  exact absurd (h1714.symm.trans s1) (by decide)
  exact absurd (h1713.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1717⟩ := (S 6).1 h1712
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1717.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1718⟩ := (S 18).1 h1717
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1718.symm.trans h873) (by decide)
  exact absurd (h1718.symm.trans h1709) (by decide)
  obtain ⟨w, hw, h1719⟩ := (S 4).1 h1710
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1720⟩ := (S 5).1 h1719
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1721⟩ := (S 16).1 h1720
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1722⟩ := (S 6).1 h1721
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1722.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1723⟩ := (S 18).1 h1722
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1723.symm.trans h873) (by decide)
  exact absurd (h1723.symm.trans h1709) (by decide)
  exact absurd (h1721.symm.trans h873) (by decide)
  exact absurd (h1721.symm.trans s1) (by decide)
  exact absurd (h1720.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1724⟩ := (S 6).1 h1719
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1724.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1725⟩ := (S 18).1 h1724
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1725.symm.trans h873) (by decide)
  exact absurd (h1725.symm.trans h1709) (by decide)
  obtain ⟨w, hw, h1726⟩ := (S 5).1 h1710
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1727⟩ := (S 16).1 h1726
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1728⟩ := (S 6).1 h1727
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1728.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1729⟩ := (S 18).1 h1728
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1729.symm.trans h873) (by decide)
  exact absurd (h1729.symm.trans h1709) (by decide)
  exact absurd (h1727.symm.trans h873) (by decide)
  exact absurd (h1727.symm.trans s1) (by decide)
  exact absurd (h1726.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1730⟩ := (S 3).1 h1708
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1731⟩ := (S 9).2 h1709
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1732⟩ := (S 0).2 h1731
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1733⟩ := (S 11).2 h1732
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1734⟩ := (S 1).2 h1733
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1734.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1735⟩ := (S 13).2 h1734
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1735.symm.trans h1) (by decide)
  exact absurd (h1735.symm.trans h1708) (by decide)
  exact absurd (h1733.symm.trans h1) (by decide)
  exact absurd (h1733.symm.trans s0) (by decide)
  exact absurd (h1732.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1736⟩ := (S 4).1 h1730
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1737⟩ := (S 5).1 h1736
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1738⟩ := (S 16).1 h1737
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1739⟩ := (S 6).1 h1738
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1739.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1740⟩ := (S 18).1 h1739
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1740.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1741⟩ := (S 8).1 h1740
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1741.symm.trans h1709) (by decide)
  exact absurd (h1741.symm.trans h1731) (by decide)
  exact absurd (h1738.symm.trans h873) (by decide)
  exact absurd (h1738.symm.trans s1) (by decide)
  exact absurd (h1737.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1742⟩ := (S 6).1 h1736
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1742.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1743⟩ := (S 18).1 h1742
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1743.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1744⟩ := (S 8).1 h1743
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1744.symm.trans h1709) (by decide)
  exact absurd (h1744.symm.trans h1731) (by decide)
  obtain ⟨w, hw, h1745⟩ := (S 5).1 h1730
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1746⟩ := (S 16).1 h1745
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1747⟩ := (S 6).1 h1746
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1747.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1748⟩ := (S 18).1 h1747
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1748.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1749⟩ := (S 8).1 h1748
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1749.symm.trans h1709) (by decide)
  obtain ⟨w, hw, h1750⟩ := (S 9).2 h1709
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1751⟩ := (S 10).1 h1749
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1751.symm.trans h1750) (by decide)
  obtain ⟨w, hw, h1752⟩ := (S 0).2 h1750
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1753⟩ := (S 20).1 h1751
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1753.symm.trans h1750) (by decide)
  obtain ⟨w, hw, h1754⟩ := (S 11).2 h1752
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h1754.symm.trans h1753) (by decide)
  exact absurd (h1754.symm.trans h1) (by decide)
  exact absurd (h1754.symm.trans s0) (by decide)
  exact absurd (h1752.symm.trans s0) (by decide)
  exact absurd (h1750.symm.trans h1749) (by decide)
  exact absurd (h1746.symm.trans h873) (by decide)
  exact absurd (h1746.symm.trans s1) (by decide)
  exact absurd (h1745.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1755⟩ := (S 19).2 h1656
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1756⟩ := (S 4).1 h1708
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1757⟩ := (S 5).1 h1756
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1758⟩ := (S 16).1 h1757
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1759⟩ := (S 6).1 h1758
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1759.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1760⟩ := (S 18).1 h1759
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1760.symm.trans h873) (by decide)
  exact absurd (h1760.symm.trans h1755) (by decide)
  exact absurd (h1758.symm.trans h873) (by decide)
  exact absurd (h1758.symm.trans s1) (by decide)
  exact absurd (h1757.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1761⟩ := (S 6).1 h1756
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1761.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1762⟩ := (S 18).1 h1761
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1762.symm.trans h873) (by decide)
  exact absurd (h1762.symm.trans h1755) (by decide)
  obtain ⟨w, hw, h1763⟩ := (S 4).1 h1708
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1764⟩ := (S 5).1 h1763
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1765⟩ := (S 16).1 h1764
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1766⟩ := (S 6).1 h1765
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1766.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1767⟩ := (S 18).1 h1766
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1767.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1768⟩ := (S 8).1 h1767
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1768.symm.trans h1755) (by decide)
  obtain ⟨w, hw, h1769⟩ := (S 9).2 h1755
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1770⟩ := (S 10).1 h1768
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1770.symm.trans h1769) (by decide)
  obtain ⟨w, hw, h1771⟩ := (S 0).2 h1769
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1772⟩ := (S 20).1 h1770
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1772.symm.trans h1769) (by decide)
  obtain ⟨w, hw, h1773⟩ := (S 11).2 h1771
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h1773.symm.trans h1772) (by decide)
  exact absurd (h1773.symm.trans h1) (by decide)
  exact absurd (h1773.symm.trans s0) (by decide)
  exact absurd (h1771.symm.trans s0) (by decide)
  exact absurd (h1769.symm.trans h1768) (by decide)
  exact absurd (h1765.symm.trans h873) (by decide)
  exact absurd (h1765.symm.trans s1) (by decide)
  exact absurd (h1764.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1774⟩ := (S 6).1 h1763
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1774.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1775⟩ := (S 18).1 h1774
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1775.symm.trans h873) (by decide)
  obtain ⟨w, hw, h1776⟩ := (S 8).1 h1775
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1776.symm.trans h1755) (by decide)
  obtain ⟨w, hw, h1777⟩ := (S 9).2 h1755
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1778⟩ := (S 10).1 h1776
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1778.symm.trans h1777) (by decide)
  obtain ⟨w, hw, h1779⟩ := (S 0).2 h1777
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1780⟩ := (S 20).1 h1778
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1780.symm.trans h1777) (by decide)
  obtain ⟨w, hw, h1781⟩ := (S 11).2 h1779
  simp [PEqualNP.Outside.L_lib_28326_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h1781.symm.trans h1780) (by decide)
  exact absurd (h1781.symm.trans h1) (by decide)
  exact absurd (h1781.symm.trans s0) (by decide)
  exact absurd (h1779.symm.trans s0) (by decide)
  exact absurd (h1777.symm.trans h1776) (by decide)
