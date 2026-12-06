import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28203_aux

def succList : List (List ℕ) := [[1, 9, 16], [2, 9], [4, 10], [1, 2, 4, 5, 6, 7, 8], [5, 11], [6, 12], [7, 13], [8, 14], [0, 15], [10, 16], [11, 17], [5, 12, 18], [13, 19], [14, 19, 20], [15, 21], [0, 22], [3, 17], [3, 18], [3, 19], [3, 20], [3, 21], [3, 22], [0, 3, 7]]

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

end PEqualNP.Outside.L_lib_28203_aux

set_option maxHeartbeats 10000000 in
theorem PEqualNP.Outside.L_lib_28203 : (let N : List (List ℕ) := [[1, 9, 16], [2, 9], [4, 10], [1, 2, 4, 5, 6, 7, 8], [5, 11], [6, 12], [7, 13], [8, 14], [0, 15], [10, 16], [11, 17], [5, 12, 18], [13, 19], [14, 19, 20], [15, 21], [0, 22], [3, 17], [3, 18], [3, 19], [3, 20], [3, 21], [3, 22], [0, 3, 7]]
¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 3 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  intro N
  rintro ⟨p, q, hp0, hq0, hstep, hdisj⟩
  obtain ⟨a, S, s0, s1⟩ : ∃ a : ℕ → Fin 3,
      (∀ v, (a v = 0 → ∃ w ∈ PEqualNP.Outside.L_lib_28203_aux.succList.getD v [], a w = 0) ∧ (a v = 1 → ∃ w ∈ PEqualNP.Outside.L_lib_28203_aux.succList.getD v [], a w = 1)) ∧
      a 0 = 0 ∧ a 3 = 1 :=
    ⟨PEqualNP.Outside.L_lib_28203_aux.lab p q, PEqualNP.Outside.L_lib_28203_aux.step p q hdisj (fun i => (hstep i).1) (fun i => (hstep i).2),
      by have h := PEqualNP.Outside.L_lib_28203_aux.lab_p p q 0; rwa [hp0] at h, by have h := PEqualNP.Outside.L_lib_28203_aux.lab_q p q hdisj 0; rwa [hq0] at h⟩
  obtain ⟨w, hw, h1⟩ := (S 0).1 s0
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2⟩ := (S 1).1 h1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h3⟩ := (S 2).1 h2
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h4⟩ := (S 4).1 h3
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h5⟩ := (S 5).1 h4
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h6⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact absurd (h6.symm.trans h1) (by decide)
  exact absurd (h6.symm.trans h2) (by decide)
  exact absurd (h6.symm.trans h3) (by decide)
  exact absurd (h6.symm.trans h4) (by decide)
  exact absurd (h6.symm.trans h5) (by decide)
  obtain ⟨w, hw, h7⟩ := (S 6).1 h5
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h7.symm.trans h6) (by decide)
  obtain ⟨w, hw, h8⟩ := (S 7).2 h6
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h9⟩ := (S 8).2 h8
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h9.symm.trans s0) (by decide)
  obtain ⟨w, hw, h10⟩ := (S 15).2 h9
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h10.symm.trans s0) (by decide)
  obtain ⟨w, hw, h11⟩ := (S 13).1 h7
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h12⟩ := (S 14).1 h11
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h12.symm.trans h9) (by decide)
  obtain ⟨w, hw, h13⟩ := (S 21).1 h12
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h13.symm.trans s1) (by decide)
  exact absurd (h13.symm.trans h10) (by decide)
  obtain ⟨w, hw, h14⟩ := (S 19).1 h11
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h14.symm.trans s1) (by decide)
  obtain ⟨w, hw, h15⟩ := (S 20).1 h14
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h15.symm.trans s1) (by decide)
  obtain ⟨w, hw, h16⟩ := (S 21).1 h15
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h16.symm.trans s1) (by decide)
  exact absurd (h16.symm.trans h10) (by decide)
  obtain ⟨w, hw, h17⟩ := (S 20).1 h11
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h17.symm.trans s1) (by decide)
  obtain ⟨w, hw, h18⟩ := (S 21).1 h17
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h18.symm.trans s1) (by decide)
  exact absurd (h18.symm.trans h10) (by decide)
  obtain ⟨w, hw, h19⟩ := (S 13).1 h7
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h19.symm.trans h8) (by decide)
  obtain ⟨w, hw, h20⟩ := (S 19).1 h19
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h20.symm.trans s1) (by decide)
  obtain ⟨w, hw, h21⟩ := (S 20).1 h20
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h21.symm.trans s1) (by decide)
  obtain ⟨w, hw, h22⟩ := (S 14).2 h8
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h23⟩ := (S 21).1 h21
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h23.symm.trans s1) (by decide)
  obtain ⟨w, hw, h24⟩ := (S 15).2 h22
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h24.symm.trans s0) (by decide)
  exact absurd (h24.symm.trans h23) (by decide)
  exact absurd (h22.symm.trans h21) (by decide)
  obtain ⟨w, hw, h25⟩ := (S 20).1 h19
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h25.symm.trans s1) (by decide)
  obtain ⟨w, hw, h26⟩ := (S 14).2 h8
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h27⟩ := (S 21).1 h25
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h27.symm.trans s1) (by decide)
  obtain ⟨w, hw, h28⟩ := (S 15).2 h26
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h28.symm.trans s0) (by decide)
  exact absurd (h28.symm.trans h27) (by decide)
  exact absurd (h26.symm.trans h25) (by decide)
  obtain ⟨w, hw, h29⟩ := (S 8).2 h6
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h29.symm.trans s0) (by decide)
  obtain ⟨w, hw, h30⟩ := (S 15).2 h29
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h30.symm.trans s0) (by decide)
  obtain ⟨w, hw, h31⟩ := (S 6).1 h5
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h32⟩ := (S 7).1 h31
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h32.symm.trans h6) (by decide)
  obtain ⟨w, hw, h33⟩ := (S 14).1 h32
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h33.symm.trans h29) (by decide)
  obtain ⟨w, hw, h34⟩ := (S 21).1 h33
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h34.symm.trans s1) (by decide)
  exact absurd (h34.symm.trans h30) (by decide)
  obtain ⟨w, hw, h35⟩ := (S 13).1 h31
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h36⟩ := (S 14).1 h35
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h36.symm.trans h29) (by decide)
  obtain ⟨w, hw, h37⟩ := (S 21).1 h36
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h37.symm.trans s1) (by decide)
  exact absurd (h37.symm.trans h30) (by decide)
  obtain ⟨w, hw, h38⟩ := (S 19).1 h35
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h38.symm.trans s1) (by decide)
  obtain ⟨w, hw, h39⟩ := (S 20).1 h38
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h39.symm.trans s1) (by decide)
  obtain ⟨w, hw, h40⟩ := (S 21).1 h39
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h40.symm.trans s1) (by decide)
  exact absurd (h40.symm.trans h30) (by decide)
  obtain ⟨w, hw, h41⟩ := (S 20).1 h35
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h41.symm.trans s1) (by decide)
  obtain ⟨w, hw, h42⟩ := (S 21).1 h41
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h42.symm.trans s1) (by decide)
  exact absurd (h42.symm.trans h30) (by decide)
  obtain ⟨w, hw, h43⟩ := (S 12).1 h5
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h44⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact absurd (h44.symm.trans h1) (by decide)
  exact absurd (h44.symm.trans h2) (by decide)
  exact absurd (h44.symm.trans h3) (by decide)
  exact absurd (h44.symm.trans h4) (by decide)
  obtain ⟨w, hw, h45⟩ := (S 6).2 h44
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h46⟩ := (S 7).2 h45
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h47⟩ := (S 8).2 h46
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h47.symm.trans s0) (by decide)
  obtain ⟨w, hw, h48⟩ := (S 15).2 h47
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h48.symm.trans s0) (by decide)
  obtain ⟨w, hw, h49⟩ := (S 13).1 h43
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h50⟩ := (S 14).1 h49
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h50.symm.trans h47) (by decide)
  obtain ⟨w, hw, h51⟩ := (S 21).1 h50
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h51.symm.trans s1) (by decide)
  exact absurd (h51.symm.trans h48) (by decide)
  obtain ⟨w, hw, h52⟩ := (S 19).1 h49
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h52.symm.trans s1) (by decide)
  obtain ⟨w, hw, h53⟩ := (S 20).1 h52
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h53.symm.trans s1) (by decide)
  obtain ⟨w, hw, h54⟩ := (S 21).1 h53
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h54.symm.trans s1) (by decide)
  exact absurd (h54.symm.trans h48) (by decide)
  obtain ⟨w, hw, h55⟩ := (S 20).1 h49
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h55.symm.trans s1) (by decide)
  obtain ⟨w, hw, h56⟩ := (S 21).1 h55
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h56.symm.trans s1) (by decide)
  exact absurd (h56.symm.trans h48) (by decide)
  obtain ⟨w, hw, h57⟩ := (S 13).1 h43
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h57.symm.trans h46) (by decide)
  obtain ⟨w, hw, h58⟩ := (S 19).1 h57
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h58.symm.trans s1) (by decide)
  obtain ⟨w, hw, h59⟩ := (S 20).1 h58
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h59.symm.trans s1) (by decide)
  obtain ⟨w, hw, h60⟩ := (S 14).2 h46
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h61⟩ := (S 21).1 h59
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h61.symm.trans s1) (by decide)
  obtain ⟨w, hw, h62⟩ := (S 15).2 h60
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h62.symm.trans s0) (by decide)
  exact absurd (h62.symm.trans h61) (by decide)
  exact absurd (h60.symm.trans h59) (by decide)
  obtain ⟨w, hw, h63⟩ := (S 20).1 h57
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h63.symm.trans s1) (by decide)
  obtain ⟨w, hw, h64⟩ := (S 14).2 h46
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h65⟩ := (S 21).1 h63
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h65.symm.trans s1) (by decide)
  obtain ⟨w, hw, h66⟩ := (S 15).2 h64
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h66.symm.trans s0) (by decide)
  exact absurd (h66.symm.trans h65) (by decide)
  exact absurd (h64.symm.trans h63) (by decide)
  exact absurd (h45.symm.trans h43) (by decide)
  obtain ⟨w, hw, h67⟩ := (S 7).2 h44
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h68⟩ := (S 8).2 h67
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h68.symm.trans s0) (by decide)
  obtain ⟨w, hw, h69⟩ := (S 15).2 h68
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h69.symm.trans s0) (by decide)
  obtain ⟨w, hw, h70⟩ := (S 13).1 h43
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h71⟩ := (S 14).1 h70
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h71.symm.trans h68) (by decide)
  obtain ⟨w, hw, h72⟩ := (S 21).1 h71
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h72.symm.trans s1) (by decide)
  exact absurd (h72.symm.trans h69) (by decide)
  obtain ⟨w, hw, h73⟩ := (S 19).1 h70
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h73.symm.trans s1) (by decide)
  obtain ⟨w, hw, h74⟩ := (S 20).1 h73
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h74.symm.trans s1) (by decide)
  obtain ⟨w, hw, h75⟩ := (S 21).1 h74
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h75.symm.trans s1) (by decide)
  exact absurd (h75.symm.trans h69) (by decide)
  obtain ⟨w, hw, h76⟩ := (S 20).1 h70
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h76.symm.trans s1) (by decide)
  obtain ⟨w, hw, h77⟩ := (S 21).1 h76
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h77.symm.trans s1) (by decide)
  exact absurd (h77.symm.trans h69) (by decide)
  obtain ⟨w, hw, h78⟩ := (S 13).1 h43
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h78.symm.trans h67) (by decide)
  obtain ⟨w, hw, h79⟩ := (S 19).1 h78
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h79.symm.trans s1) (by decide)
  obtain ⟨w, hw, h80⟩ := (S 20).1 h79
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h80.symm.trans s1) (by decide)
  obtain ⟨w, hw, h81⟩ := (S 14).2 h67
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h82⟩ := (S 21).1 h80
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h82.symm.trans s1) (by decide)
  obtain ⟨w, hw, h83⟩ := (S 15).2 h81
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h83.symm.trans s0) (by decide)
  exact absurd (h83.symm.trans h82) (by decide)
  exact absurd (h81.symm.trans h80) (by decide)
  obtain ⟨w, hw, h84⟩ := (S 20).1 h78
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h84.symm.trans s1) (by decide)
  obtain ⟨w, hw, h85⟩ := (S 14).2 h67
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h86⟩ := (S 21).1 h84
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h86.symm.trans s1) (by decide)
  obtain ⟨w, hw, h87⟩ := (S 15).2 h85
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h87.symm.trans s0) (by decide)
  exact absurd (h87.symm.trans h86) (by decide)
  exact absurd (h85.symm.trans h84) (by decide)
  obtain ⟨w, hw, h88⟩ := (S 8).2 h44
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h88.symm.trans s0) (by decide)
  obtain ⟨w, hw, h89⟩ := (S 15).2 h88
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h89.symm.trans s0) (by decide)
  obtain ⟨w, hw, h90⟩ := (S 13).1 h43
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h91⟩ := (S 14).1 h90
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h91.symm.trans h88) (by decide)
  obtain ⟨w, hw, h92⟩ := (S 21).1 h91
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h92.symm.trans s1) (by decide)
  exact absurd (h92.symm.trans h89) (by decide)
  obtain ⟨w, hw, h93⟩ := (S 19).1 h90
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h93.symm.trans s1) (by decide)
  obtain ⟨w, hw, h94⟩ := (S 20).1 h93
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h94.symm.trans s1) (by decide)
  obtain ⟨w, hw, h95⟩ := (S 21).1 h94
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h95.symm.trans s1) (by decide)
  exact absurd (h95.symm.trans h89) (by decide)
  obtain ⟨w, hw, h96⟩ := (S 20).1 h90
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h96.symm.trans s1) (by decide)
  obtain ⟨w, hw, h97⟩ := (S 21).1 h96
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h97.symm.trans s1) (by decide)
  exact absurd (h97.symm.trans h89) (by decide)
  obtain ⟨w, hw, h98⟩ := (S 19).1 h43
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h98.symm.trans s1) (by decide)
  obtain ⟨w, hw, h99⟩ := (S 20).1 h98
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h99.symm.trans s1) (by decide)
  obtain ⟨w, hw, h100⟩ := (S 21).1 h99
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h100.symm.trans s1) (by decide)
  obtain ⟨w, hw, h101⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact absurd (h101.symm.trans h1) (by decide)
  exact absurd (h101.symm.trans h2) (by decide)
  exact absurd (h101.symm.trans h3) (by decide)
  exact absurd (h101.symm.trans h4) (by decide)
  obtain ⟨w, hw, h102⟩ := (S 6).2 h101
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h103⟩ := (S 7).2 h102
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h104⟩ := (S 8).2 h103
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h104.symm.trans s0) (by decide)
  obtain ⟨w, hw, h105⟩ := (S 15).2 h104
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h105.symm.trans s0) (by decide)
  exact absurd (h105.symm.trans h100) (by decide)
  obtain ⟨w, hw, h106⟩ := (S 14).2 h103
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h107⟩ := (S 15).2 h106
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h107.symm.trans s0) (by decide)
  exact absurd (h107.symm.trans h100) (by decide)
  exact absurd (h106.symm.trans h99) (by decide)
  obtain ⟨w, hw, h108⟩ := (S 13).2 h102
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h109⟩ := (S 14).2 h108
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h110⟩ := (S 15).2 h109
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h110.symm.trans s0) (by decide)
  exact absurd (h110.symm.trans h100) (by decide)
  exact absurd (h109.symm.trans h99) (by decide)
  exact absurd (h108.symm.trans h43) (by decide)
  exact absurd (h108.symm.trans h98) (by decide)
  obtain ⟨w, hw, h111⟩ := (S 7).2 h101
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h112⟩ := (S 8).2 h111
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h112.symm.trans s0) (by decide)
  obtain ⟨w, hw, h113⟩ := (S 15).2 h112
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h113.symm.trans s0) (by decide)
  exact absurd (h113.symm.trans h100) (by decide)
  obtain ⟨w, hw, h114⟩ := (S 14).2 h111
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h115⟩ := (S 15).2 h114
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h115.symm.trans s0) (by decide)
  exact absurd (h115.symm.trans h100) (by decide)
  exact absurd (h114.symm.trans h99) (by decide)
  obtain ⟨w, hw, h116⟩ := (S 8).2 h101
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h116.symm.trans s0) (by decide)
  obtain ⟨w, hw, h117⟩ := (S 15).2 h116
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h117.symm.trans s0) (by decide)
  exact absurd (h117.symm.trans h100) (by decide)
  obtain ⟨w, hw, h118⟩ := (S 11).1 h4
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h119⟩ := (S 5).1 h118
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h120⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact absurd (h120.symm.trans h1) (by decide)
  exact absurd (h120.symm.trans h2) (by decide)
  exact absurd (h120.symm.trans h3) (by decide)
  exact absurd (h120.symm.trans h118) (by decide)
  exact absurd (h120.symm.trans h119) (by decide)
  obtain ⟨w, hw, h121⟩ := (S 6).1 h119
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h121.symm.trans h120) (by decide)
  obtain ⟨w, hw, h122⟩ := (S 7).2 h120
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h123⟩ := (S 8).2 h122
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h123.symm.trans s0) (by decide)
  obtain ⟨w, hw, h124⟩ := (S 15).2 h123
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h124.symm.trans s0) (by decide)
  obtain ⟨w, hw, h125⟩ := (S 13).1 h121
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h126⟩ := (S 14).1 h125
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h126.symm.trans h123) (by decide)
  obtain ⟨w, hw, h127⟩ := (S 21).1 h126
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h127.symm.trans s1) (by decide)
  exact absurd (h127.symm.trans h124) (by decide)
  obtain ⟨w, hw, h128⟩ := (S 19).1 h125
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h128.symm.trans s1) (by decide)
  obtain ⟨w, hw, h129⟩ := (S 20).1 h128
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h129.symm.trans s1) (by decide)
  obtain ⟨w, hw, h130⟩ := (S 21).1 h129
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h130.symm.trans s1) (by decide)
  exact absurd (h130.symm.trans h124) (by decide)
  obtain ⟨w, hw, h131⟩ := (S 20).1 h125
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h131.symm.trans s1) (by decide)
  obtain ⟨w, hw, h132⟩ := (S 21).1 h131
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h132.symm.trans s1) (by decide)
  exact absurd (h132.symm.trans h124) (by decide)
  obtain ⟨w, hw, h133⟩ := (S 13).1 h121
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h133.symm.trans h122) (by decide)
  obtain ⟨w, hw, h134⟩ := (S 19).1 h133
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h134.symm.trans s1) (by decide)
  obtain ⟨w, hw, h135⟩ := (S 20).1 h134
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h135.symm.trans s1) (by decide)
  obtain ⟨w, hw, h136⟩ := (S 14).2 h122
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h137⟩ := (S 21).1 h135
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h137.symm.trans s1) (by decide)
  obtain ⟨w, hw, h138⟩ := (S 15).2 h136
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h138.symm.trans s0) (by decide)
  exact absurd (h138.symm.trans h137) (by decide)
  exact absurd (h136.symm.trans h135) (by decide)
  obtain ⟨w, hw, h139⟩ := (S 20).1 h133
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h139.symm.trans s1) (by decide)
  obtain ⟨w, hw, h140⟩ := (S 14).2 h122
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h141⟩ := (S 21).1 h139
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h141.symm.trans s1) (by decide)
  obtain ⟨w, hw, h142⟩ := (S 15).2 h140
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h142.symm.trans s0) (by decide)
  exact absurd (h142.symm.trans h141) (by decide)
  exact absurd (h140.symm.trans h139) (by decide)
  obtain ⟨w, hw, h143⟩ := (S 8).2 h120
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h143.symm.trans s0) (by decide)
  obtain ⟨w, hw, h144⟩ := (S 15).2 h143
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h144.symm.trans s0) (by decide)
  obtain ⟨w, hw, h145⟩ := (S 6).1 h119
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h146⟩ := (S 7).1 h145
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h146.symm.trans h120) (by decide)
  obtain ⟨w, hw, h147⟩ := (S 14).1 h146
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h147.symm.trans h143) (by decide)
  obtain ⟨w, hw, h148⟩ := (S 21).1 h147
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h148.symm.trans s1) (by decide)
  exact absurd (h148.symm.trans h144) (by decide)
  obtain ⟨w, hw, h149⟩ := (S 13).1 h145
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h150⟩ := (S 14).1 h149
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h150.symm.trans h143) (by decide)
  obtain ⟨w, hw, h151⟩ := (S 21).1 h150
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h151.symm.trans s1) (by decide)
  exact absurd (h151.symm.trans h144) (by decide)
  obtain ⟨w, hw, h152⟩ := (S 19).1 h149
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h152.symm.trans s1) (by decide)
  obtain ⟨w, hw, h153⟩ := (S 20).1 h152
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h153.symm.trans s1) (by decide)
  obtain ⟨w, hw, h154⟩ := (S 21).1 h153
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h154.symm.trans s1) (by decide)
  exact absurd (h154.symm.trans h144) (by decide)
  obtain ⟨w, hw, h155⟩ := (S 20).1 h149
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h155.symm.trans s1) (by decide)
  obtain ⟨w, hw, h156⟩ := (S 21).1 h155
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h156.symm.trans s1) (by decide)
  exact absurd (h156.symm.trans h144) (by decide)
  obtain ⟨w, hw, h157⟩ := (S 12).1 h119
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h158⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact absurd (h158.symm.trans h1) (by decide)
  exact absurd (h158.symm.trans h2) (by decide)
  exact absurd (h158.symm.trans h3) (by decide)
  exact absurd (h158.symm.trans h118) (by decide)
  obtain ⟨w, hw, h159⟩ := (S 6).2 h158
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h160⟩ := (S 7).2 h159
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h161⟩ := (S 8).2 h160
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h161.symm.trans s0) (by decide)
  obtain ⟨w, hw, h162⟩ := (S 15).2 h161
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h162.symm.trans s0) (by decide)
  obtain ⟨w, hw, h163⟩ := (S 13).1 h157
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h164⟩ := (S 14).1 h163
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h164.symm.trans h161) (by decide)
  obtain ⟨w, hw, h165⟩ := (S 21).1 h164
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h165.symm.trans s1) (by decide)
  exact absurd (h165.symm.trans h162) (by decide)
  obtain ⟨w, hw, h166⟩ := (S 19).1 h163
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h166.symm.trans s1) (by decide)
  obtain ⟨w, hw, h167⟩ := (S 20).1 h166
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h167.symm.trans s1) (by decide)
  obtain ⟨w, hw, h168⟩ := (S 21).1 h167
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h168.symm.trans s1) (by decide)
  exact absurd (h168.symm.trans h162) (by decide)
  obtain ⟨w, hw, h169⟩ := (S 20).1 h163
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h169.symm.trans s1) (by decide)
  obtain ⟨w, hw, h170⟩ := (S 21).1 h169
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h170.symm.trans s1) (by decide)
  exact absurd (h170.symm.trans h162) (by decide)
  obtain ⟨w, hw, h171⟩ := (S 13).1 h157
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h171.symm.trans h160) (by decide)
  obtain ⟨w, hw, h172⟩ := (S 19).1 h171
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h172.symm.trans s1) (by decide)
  obtain ⟨w, hw, h173⟩ := (S 20).1 h172
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h173.symm.trans s1) (by decide)
  obtain ⟨w, hw, h174⟩ := (S 14).2 h160
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h175⟩ := (S 21).1 h173
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h175.symm.trans s1) (by decide)
  obtain ⟨w, hw, h176⟩ := (S 15).2 h174
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h176.symm.trans s0) (by decide)
  exact absurd (h176.symm.trans h175) (by decide)
  exact absurd (h174.symm.trans h173) (by decide)
  obtain ⟨w, hw, h177⟩ := (S 20).1 h171
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h177.symm.trans s1) (by decide)
  obtain ⟨w, hw, h178⟩ := (S 14).2 h160
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h179⟩ := (S 21).1 h177
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h179.symm.trans s1) (by decide)
  obtain ⟨w, hw, h180⟩ := (S 15).2 h178
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h180.symm.trans s0) (by decide)
  exact absurd (h180.symm.trans h179) (by decide)
  exact absurd (h178.symm.trans h177) (by decide)
  exact absurd (h159.symm.trans h157) (by decide)
  obtain ⟨w, hw, h181⟩ := (S 7).2 h158
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h182⟩ := (S 8).2 h181
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h182.symm.trans s0) (by decide)
  obtain ⟨w, hw, h183⟩ := (S 15).2 h182
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h183.symm.trans s0) (by decide)
  obtain ⟨w, hw, h184⟩ := (S 13).1 h157
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h185⟩ := (S 14).1 h184
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h185.symm.trans h182) (by decide)
  obtain ⟨w, hw, h186⟩ := (S 21).1 h185
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h186.symm.trans s1) (by decide)
  exact absurd (h186.symm.trans h183) (by decide)
  obtain ⟨w, hw, h187⟩ := (S 19).1 h184
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h187.symm.trans s1) (by decide)
  obtain ⟨w, hw, h188⟩ := (S 20).1 h187
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h188.symm.trans s1) (by decide)
  obtain ⟨w, hw, h189⟩ := (S 21).1 h188
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h189.symm.trans s1) (by decide)
  exact absurd (h189.symm.trans h183) (by decide)
  obtain ⟨w, hw, h190⟩ := (S 20).1 h184
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h190.symm.trans s1) (by decide)
  obtain ⟨w, hw, h191⟩ := (S 21).1 h190
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h191.symm.trans s1) (by decide)
  exact absurd (h191.symm.trans h183) (by decide)
  obtain ⟨w, hw, h192⟩ := (S 13).1 h157
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h192.symm.trans h181) (by decide)
  obtain ⟨w, hw, h193⟩ := (S 19).1 h192
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h193.symm.trans s1) (by decide)
  obtain ⟨w, hw, h194⟩ := (S 20).1 h193
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h194.symm.trans s1) (by decide)
  obtain ⟨w, hw, h195⟩ := (S 14).2 h181
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h196⟩ := (S 21).1 h194
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h196.symm.trans s1) (by decide)
  obtain ⟨w, hw, h197⟩ := (S 15).2 h195
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h197.symm.trans s0) (by decide)
  exact absurd (h197.symm.trans h196) (by decide)
  exact absurd (h195.symm.trans h194) (by decide)
  obtain ⟨w, hw, h198⟩ := (S 20).1 h192
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h198.symm.trans s1) (by decide)
  obtain ⟨w, hw, h199⟩ := (S 14).2 h181
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h200⟩ := (S 21).1 h198
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h200.symm.trans s1) (by decide)
  obtain ⟨w, hw, h201⟩ := (S 15).2 h199
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h201.symm.trans s0) (by decide)
  exact absurd (h201.symm.trans h200) (by decide)
  exact absurd (h199.symm.trans h198) (by decide)
  obtain ⟨w, hw, h202⟩ := (S 8).2 h158
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h202.symm.trans s0) (by decide)
  obtain ⟨w, hw, h203⟩ := (S 15).2 h202
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h203.symm.trans s0) (by decide)
  obtain ⟨w, hw, h204⟩ := (S 13).1 h157
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h205⟩ := (S 14).1 h204
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h205.symm.trans h202) (by decide)
  obtain ⟨w, hw, h206⟩ := (S 21).1 h205
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h206.symm.trans s1) (by decide)
  exact absurd (h206.symm.trans h203) (by decide)
  obtain ⟨w, hw, h207⟩ := (S 19).1 h204
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h207.symm.trans s1) (by decide)
  obtain ⟨w, hw, h208⟩ := (S 20).1 h207
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h208.symm.trans s1) (by decide)
  obtain ⟨w, hw, h209⟩ := (S 21).1 h208
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h209.symm.trans s1) (by decide)
  exact absurd (h209.symm.trans h203) (by decide)
  obtain ⟨w, hw, h210⟩ := (S 20).1 h204
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h210.symm.trans s1) (by decide)
  obtain ⟨w, hw, h211⟩ := (S 21).1 h210
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h211.symm.trans s1) (by decide)
  exact absurd (h211.symm.trans h203) (by decide)
  obtain ⟨w, hw, h212⟩ := (S 19).1 h157
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h212.symm.trans s1) (by decide)
  obtain ⟨w, hw, h213⟩ := (S 20).1 h212
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h213.symm.trans s1) (by decide)
  obtain ⟨w, hw, h214⟩ := (S 21).1 h213
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h214.symm.trans s1) (by decide)
  obtain ⟨w, hw, h215⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact absurd (h215.symm.trans h1) (by decide)
  exact absurd (h215.symm.trans h2) (by decide)
  exact absurd (h215.symm.trans h3) (by decide)
  exact absurd (h215.symm.trans h118) (by decide)
  obtain ⟨w, hw, h216⟩ := (S 6).2 h215
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h217⟩ := (S 7).2 h216
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h218⟩ := (S 8).2 h217
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h218.symm.trans s0) (by decide)
  obtain ⟨w, hw, h219⟩ := (S 15).2 h218
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h219.symm.trans s0) (by decide)
  exact absurd (h219.symm.trans h214) (by decide)
  obtain ⟨w, hw, h220⟩ := (S 14).2 h217
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h221⟩ := (S 15).2 h220
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h221.symm.trans s0) (by decide)
  exact absurd (h221.symm.trans h214) (by decide)
  exact absurd (h220.symm.trans h213) (by decide)
  obtain ⟨w, hw, h222⟩ := (S 13).2 h216
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h223⟩ := (S 14).2 h222
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h224⟩ := (S 15).2 h223
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h224.symm.trans s0) (by decide)
  exact absurd (h224.symm.trans h214) (by decide)
  exact absurd (h223.symm.trans h213) (by decide)
  exact absurd (h222.symm.trans h157) (by decide)
  exact absurd (h222.symm.trans h212) (by decide)
  obtain ⟨w, hw, h225⟩ := (S 7).2 h215
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h226⟩ := (S 8).2 h225
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h226.symm.trans s0) (by decide)
  obtain ⟨w, hw, h227⟩ := (S 15).2 h226
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h227.symm.trans s0) (by decide)
  exact absurd (h227.symm.trans h214) (by decide)
  obtain ⟨w, hw, h228⟩ := (S 14).2 h225
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h229⟩ := (S 15).2 h228
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h229.symm.trans s0) (by decide)
  exact absurd (h229.symm.trans h214) (by decide)
  exact absurd (h228.symm.trans h213) (by decide)
  obtain ⟨w, hw, h230⟩ := (S 8).2 h215
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h230.symm.trans s0) (by decide)
  obtain ⟨w, hw, h231⟩ := (S 15).2 h230
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h231.symm.trans s0) (by decide)
  exact absurd (h231.symm.trans h214) (by decide)
  obtain ⟨w, hw, h232⟩ := (S 12).1 h118
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h233⟩ := (S 13).1 h232
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h234⟩ := (S 14).1 h233
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h235⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact absurd (h235.symm.trans h1) (by decide)
  exact absurd (h235.symm.trans h2) (by decide)
  exact absurd (h235.symm.trans h3) (by decide)
  obtain ⟨w, hw, h236⟩ := (S 5).2 h235
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h237⟩ := (S 6).2 h236
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h238⟩ := (S 7).2 h237
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h239⟩ := (S 8).2 h238
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h239.symm.trans s0) (by decide)
  exact absurd (h239.symm.trans h234) (by decide)
  exact absurd (h238.symm.trans h233) (by decide)
  exact absurd (h237.symm.trans h232) (by decide)
  exact absurd (h236.symm.trans h118) (by decide)
  obtain ⟨w, hw, h240⟩ := (S 6).2 h235
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h241⟩ := (S 7).2 h240
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h242⟩ := (S 8).2 h241
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h242.symm.trans s0) (by decide)
  exact absurd (h242.symm.trans h234) (by decide)
  exact absurd (h241.symm.trans h233) (by decide)
  exact absurd (h240.symm.trans h232) (by decide)
  obtain ⟨w, hw, h243⟩ := (S 7).2 h235
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h244⟩ := (S 8).2 h243
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h244.symm.trans s0) (by decide)
  exact absurd (h244.symm.trans h234) (by decide)
  exact absurd (h243.symm.trans h233) (by decide)
  obtain ⟨w, hw, h245⟩ := (S 8).2 h235
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h245.symm.trans s0) (by decide)
  exact absurd (h245.symm.trans h234) (by decide)
  obtain ⟨w, hw, h246⟩ := (S 21).1 h234
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h246.symm.trans s1) (by decide)
  obtain ⟨w, hw, h247⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact absurd (h247.symm.trans h1) (by decide)
  exact absurd (h247.symm.trans h2) (by decide)
  exact absurd (h247.symm.trans h3) (by decide)
  obtain ⟨w, hw, h248⟩ := (S 5).2 h247
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h249⟩ := (S 6).2 h248
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h250⟩ := (S 7).2 h249
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h251⟩ := (S 8).2 h250
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h251.symm.trans s0) (by decide)
  obtain ⟨w, hw, h252⟩ := (S 15).2 h251
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h252.symm.trans s0) (by decide)
  exact absurd (h252.symm.trans h246) (by decide)
  exact absurd (h250.symm.trans h233) (by decide)
  exact absurd (h249.symm.trans h232) (by decide)
  exact absurd (h248.symm.trans h118) (by decide)
  obtain ⟨w, hw, h253⟩ := (S 6).2 h247
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h254⟩ := (S 7).2 h253
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h255⟩ := (S 8).2 h254
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h255.symm.trans s0) (by decide)
  obtain ⟨w, hw, h256⟩ := (S 15).2 h255
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h256.symm.trans s0) (by decide)
  exact absurd (h256.symm.trans h246) (by decide)
  exact absurd (h254.symm.trans h233) (by decide)
  exact absurd (h253.symm.trans h232) (by decide)
  obtain ⟨w, hw, h257⟩ := (S 7).2 h247
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h258⟩ := (S 8).2 h257
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h258.symm.trans s0) (by decide)
  obtain ⟨w, hw, h259⟩ := (S 15).2 h258
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h259.symm.trans s0) (by decide)
  exact absurd (h259.symm.trans h246) (by decide)
  exact absurd (h257.symm.trans h233) (by decide)
  obtain ⟨w, hw, h260⟩ := (S 8).2 h247
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h260.symm.trans s0) (by decide)
  obtain ⟨w, hw, h261⟩ := (S 15).2 h260
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h261.symm.trans s0) (by decide)
  exact absurd (h261.symm.trans h246) (by decide)
  obtain ⟨w, hw, h262⟩ := (S 19).1 h233
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h262.symm.trans s1) (by decide)
  obtain ⟨w, hw, h263⟩ := (S 20).1 h262
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h263.symm.trans s1) (by decide)
  obtain ⟨w, hw, h264⟩ := (S 21).1 h263
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h264.symm.trans s1) (by decide)
  obtain ⟨w, hw, h265⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact absurd (h265.symm.trans h1) (by decide)
  exact absurd (h265.symm.trans h2) (by decide)
  exact absurd (h265.symm.trans h3) (by decide)
  obtain ⟨w, hw, h266⟩ := (S 5).2 h265
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h267⟩ := (S 6).2 h266
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h268⟩ := (S 7).2 h267
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h269⟩ := (S 8).2 h268
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h269.symm.trans s0) (by decide)
  obtain ⟨w, hw, h270⟩ := (S 15).2 h269
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h270.symm.trans s0) (by decide)
  exact absurd (h270.symm.trans h264) (by decide)
  obtain ⟨w, hw, h271⟩ := (S 14).2 h268
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h272⟩ := (S 15).2 h271
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h272.symm.trans s0) (by decide)
  exact absurd (h272.symm.trans h264) (by decide)
  exact absurd (h271.symm.trans h263) (by decide)
  exact absurd (h267.symm.trans h232) (by decide)
  exact absurd (h266.symm.trans h118) (by decide)
  obtain ⟨w, hw, h273⟩ := (S 6).2 h265
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h274⟩ := (S 7).2 h273
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h275⟩ := (S 8).2 h274
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h275.symm.trans s0) (by decide)
  obtain ⟨w, hw, h276⟩ := (S 15).2 h275
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h276.symm.trans s0) (by decide)
  exact absurd (h276.symm.trans h264) (by decide)
  obtain ⟨w, hw, h277⟩ := (S 14).2 h274
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h278⟩ := (S 15).2 h277
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h278.symm.trans s0) (by decide)
  exact absurd (h278.symm.trans h264) (by decide)
  exact absurd (h277.symm.trans h263) (by decide)
  exact absurd (h273.symm.trans h232) (by decide)
  obtain ⟨w, hw, h279⟩ := (S 7).2 h265
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h280⟩ := (S 8).2 h279
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h280.symm.trans s0) (by decide)
  obtain ⟨w, hw, h281⟩ := (S 15).2 h280
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h281.symm.trans s0) (by decide)
  exact absurd (h281.symm.trans h264) (by decide)
  obtain ⟨w, hw, h282⟩ := (S 14).2 h279
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h283⟩ := (S 15).2 h282
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h283.symm.trans s0) (by decide)
  exact absurd (h283.symm.trans h264) (by decide)
  exact absurd (h282.symm.trans h263) (by decide)
  obtain ⟨w, hw, h284⟩ := (S 8).2 h265
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h284.symm.trans s0) (by decide)
  obtain ⟨w, hw, h285⟩ := (S 15).2 h284
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h285.symm.trans s0) (by decide)
  exact absurd (h285.symm.trans h264) (by decide)
  obtain ⟨w, hw, h286⟩ := (S 20).1 h233
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h286.symm.trans s1) (by decide)
  obtain ⟨w, hw, h287⟩ := (S 21).1 h286
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h287.symm.trans s1) (by decide)
  obtain ⟨w, hw, h288⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact absurd (h288.symm.trans h1) (by decide)
  exact absurd (h288.symm.trans h2) (by decide)
  exact absurd (h288.symm.trans h3) (by decide)
  obtain ⟨w, hw, h289⟩ := (S 5).2 h288
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h290⟩ := (S 6).2 h289
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h291⟩ := (S 7).2 h290
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h292⟩ := (S 8).2 h291
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h292.symm.trans s0) (by decide)
  obtain ⟨w, hw, h293⟩ := (S 15).2 h292
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h293.symm.trans s0) (by decide)
  exact absurd (h293.symm.trans h287) (by decide)
  obtain ⟨w, hw, h294⟩ := (S 14).2 h291
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h295⟩ := (S 15).2 h294
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h295.symm.trans s0) (by decide)
  exact absurd (h295.symm.trans h287) (by decide)
  exact absurd (h294.symm.trans h286) (by decide)
  exact absurd (h290.symm.trans h232) (by decide)
  exact absurd (h289.symm.trans h118) (by decide)
  obtain ⟨w, hw, h296⟩ := (S 6).2 h288
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h297⟩ := (S 7).2 h296
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h298⟩ := (S 8).2 h297
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h298.symm.trans s0) (by decide)
  obtain ⟨w, hw, h299⟩ := (S 15).2 h298
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h299.symm.trans s0) (by decide)
  exact absurd (h299.symm.trans h287) (by decide)
  obtain ⟨w, hw, h300⟩ := (S 14).2 h297
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h301⟩ := (S 15).2 h300
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h301.symm.trans s0) (by decide)
  exact absurd (h301.symm.trans h287) (by decide)
  exact absurd (h300.symm.trans h286) (by decide)
  exact absurd (h296.symm.trans h232) (by decide)
  obtain ⟨w, hw, h302⟩ := (S 7).2 h288
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h303⟩ := (S 8).2 h302
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h303.symm.trans s0) (by decide)
  obtain ⟨w, hw, h304⟩ := (S 15).2 h303
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h304.symm.trans s0) (by decide)
  exact absurd (h304.symm.trans h287) (by decide)
  obtain ⟨w, hw, h305⟩ := (S 14).2 h302
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h306⟩ := (S 15).2 h305
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h306.symm.trans s0) (by decide)
  exact absurd (h306.symm.trans h287) (by decide)
  exact absurd (h305.symm.trans h286) (by decide)
  obtain ⟨w, hw, h307⟩ := (S 8).2 h288
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h307.symm.trans s0) (by decide)
  obtain ⟨w, hw, h308⟩ := (S 15).2 h307
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h308.symm.trans s0) (by decide)
  exact absurd (h308.symm.trans h287) (by decide)
  obtain ⟨w, hw, h309⟩ := (S 19).1 h232
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h309.symm.trans s1) (by decide)
  obtain ⟨w, hw, h310⟩ := (S 20).1 h309
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h310.symm.trans s1) (by decide)
  obtain ⟨w, hw, h311⟩ := (S 21).1 h310
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h311.symm.trans s1) (by decide)
  obtain ⟨w, hw, h312⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact absurd (h312.symm.trans h1) (by decide)
  exact absurd (h312.symm.trans h2) (by decide)
  exact absurd (h312.symm.trans h3) (by decide)
  obtain ⟨w, hw, h313⟩ := (S 5).2 h312
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h314⟩ := (S 6).2 h313
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h315⟩ := (S 7).2 h314
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h316⟩ := (S 8).2 h315
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h316.symm.trans s0) (by decide)
  obtain ⟨w, hw, h317⟩ := (S 15).2 h316
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h317.symm.trans s0) (by decide)
  exact absurd (h317.symm.trans h311) (by decide)
  obtain ⟨w, hw, h318⟩ := (S 14).2 h315
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h319⟩ := (S 15).2 h318
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h319.symm.trans s0) (by decide)
  exact absurd (h319.symm.trans h311) (by decide)
  exact absurd (h318.symm.trans h310) (by decide)
  obtain ⟨w, hw, h320⟩ := (S 13).2 h314
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h321⟩ := (S 14).2 h320
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h322⟩ := (S 15).2 h321
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h322.symm.trans s0) (by decide)
  exact absurd (h322.symm.trans h311) (by decide)
  exact absurd (h321.symm.trans h310) (by decide)
  exact absurd (h320.symm.trans h232) (by decide)
  exact absurd (h320.symm.trans h309) (by decide)
  exact absurd (h313.symm.trans h118) (by decide)
  obtain ⟨w, hw, h323⟩ := (S 6).2 h312
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h324⟩ := (S 7).2 h323
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h325⟩ := (S 8).2 h324
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h325.symm.trans s0) (by decide)
  obtain ⟨w, hw, h326⟩ := (S 15).2 h325
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h326.symm.trans s0) (by decide)
  exact absurd (h326.symm.trans h311) (by decide)
  obtain ⟨w, hw, h327⟩ := (S 14).2 h324
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h328⟩ := (S 15).2 h327
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h328.symm.trans s0) (by decide)
  exact absurd (h328.symm.trans h311) (by decide)
  exact absurd (h327.symm.trans h310) (by decide)
  obtain ⟨w, hw, h329⟩ := (S 13).2 h323
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h330⟩ := (S 14).2 h329
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h331⟩ := (S 15).2 h330
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h331.symm.trans s0) (by decide)
  exact absurd (h331.symm.trans h311) (by decide)
  exact absurd (h330.symm.trans h310) (by decide)
  exact absurd (h329.symm.trans h232) (by decide)
  exact absurd (h329.symm.trans h309) (by decide)
  obtain ⟨w, hw, h332⟩ := (S 7).2 h312
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h333⟩ := (S 8).2 h332
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h333.symm.trans s0) (by decide)
  obtain ⟨w, hw, h334⟩ := (S 15).2 h333
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h334.symm.trans s0) (by decide)
  exact absurd (h334.symm.trans h311) (by decide)
  obtain ⟨w, hw, h335⟩ := (S 14).2 h332
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h336⟩ := (S 15).2 h335
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h336.symm.trans s0) (by decide)
  exact absurd (h336.symm.trans h311) (by decide)
  exact absurd (h335.symm.trans h310) (by decide)
  obtain ⟨w, hw, h337⟩ := (S 8).2 h312
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h337.symm.trans s0) (by decide)
  obtain ⟨w, hw, h338⟩ := (S 15).2 h337
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h338.symm.trans s0) (by decide)
  exact absurd (h338.symm.trans h311) (by decide)
  obtain ⟨w, hw, h339⟩ := (S 18).1 h118
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h339.symm.trans s1) (by decide)
  obtain ⟨w, hw, h340⟩ := (S 19).1 h339
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h340.symm.trans s1) (by decide)
  obtain ⟨w, hw, h341⟩ := (S 20).1 h340
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h341.symm.trans s1) (by decide)
  obtain ⟨w, hw, h342⟩ := (S 21).1 h341
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h342.symm.trans s1) (by decide)
  obtain ⟨w, hw, h343⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact absurd (h343.symm.trans h1) (by decide)
  exact absurd (h343.symm.trans h2) (by decide)
  exact absurd (h343.symm.trans h3) (by decide)
  obtain ⟨w, hw, h344⟩ := (S 5).2 h343
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h345⟩ := (S 6).2 h344
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h346⟩ := (S 7).2 h345
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h347⟩ := (S 8).2 h346
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h347.symm.trans s0) (by decide)
  obtain ⟨w, hw, h348⟩ := (S 15).2 h347
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h348.symm.trans s0) (by decide)
  exact absurd (h348.symm.trans h342) (by decide)
  obtain ⟨w, hw, h349⟩ := (S 14).2 h346
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h350⟩ := (S 15).2 h349
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h350.symm.trans s0) (by decide)
  exact absurd (h350.symm.trans h342) (by decide)
  exact absurd (h349.symm.trans h341) (by decide)
  obtain ⟨w, hw, h351⟩ := (S 13).2 h345
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h352⟩ := (S 14).2 h351
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h353⟩ := (S 15).2 h352
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h353.symm.trans s0) (by decide)
  exact absurd (h353.symm.trans h342) (by decide)
  exact absurd (h352.symm.trans h341) (by decide)
  exact absurd (h351.symm.trans h339) (by decide)
  exact absurd (h351.symm.trans h340) (by decide)
  obtain ⟨w, hw, h354⟩ := (S 12).2 h344
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h355⟩ := (S 13).2 h354
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h356⟩ := (S 14).2 h355
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h357⟩ := (S 15).2 h356
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h357.symm.trans s0) (by decide)
  exact absurd (h357.symm.trans h342) (by decide)
  exact absurd (h356.symm.trans h341) (by decide)
  exact absurd (h355.symm.trans h339) (by decide)
  exact absurd (h355.symm.trans h340) (by decide)
  exact absurd (h354.symm.trans h339) (by decide)
  obtain ⟨w, hw, h358⟩ := (S 6).2 h343
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h359⟩ := (S 7).2 h358
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h360⟩ := (S 8).2 h359
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h360.symm.trans s0) (by decide)
  obtain ⟨w, hw, h361⟩ := (S 15).2 h360
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h361.symm.trans s0) (by decide)
  exact absurd (h361.symm.trans h342) (by decide)
  obtain ⟨w, hw, h362⟩ := (S 14).2 h359
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h363⟩ := (S 15).2 h362
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h363.symm.trans s0) (by decide)
  exact absurd (h363.symm.trans h342) (by decide)
  exact absurd (h362.symm.trans h341) (by decide)
  obtain ⟨w, hw, h364⟩ := (S 13).2 h358
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h365⟩ := (S 14).2 h364
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h366⟩ := (S 15).2 h365
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h366.symm.trans s0) (by decide)
  exact absurd (h366.symm.trans h342) (by decide)
  exact absurd (h365.symm.trans h341) (by decide)
  exact absurd (h364.symm.trans h339) (by decide)
  exact absurd (h364.symm.trans h340) (by decide)
  obtain ⟨w, hw, h367⟩ := (S 7).2 h343
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h368⟩ := (S 8).2 h367
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h368.symm.trans s0) (by decide)
  obtain ⟨w, hw, h369⟩ := (S 15).2 h368
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h369.symm.trans s0) (by decide)
  exact absurd (h369.symm.trans h342) (by decide)
  obtain ⟨w, hw, h370⟩ := (S 14).2 h367
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h371⟩ := (S 15).2 h370
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h371.symm.trans s0) (by decide)
  exact absurd (h371.symm.trans h342) (by decide)
  exact absurd (h370.symm.trans h341) (by decide)
  obtain ⟨w, hw, h372⟩ := (S 8).2 h343
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h372.symm.trans s0) (by decide)
  obtain ⟨w, hw, h373⟩ := (S 15).2 h372
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h373.symm.trans s0) (by decide)
  exact absurd (h373.symm.trans h342) (by decide)
  obtain ⟨w, hw, h374⟩ := (S 10).1 h3
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h375⟩ := (S 11).1 h374
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h376⟩ := (S 5).1 h375
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h377⟩ := (S 6).1 h376
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h378⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact absurd (h378.symm.trans h1) (by decide)
  exact absurd (h378.symm.trans h2) (by decide)
  obtain ⟨w, hw, h379⟩ := (S 4).2 h378
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h379.symm.trans h375) (by decide)
  exact absurd (h379.symm.trans h374) (by decide)
  exact absurd (h378.symm.trans h375) (by decide)
  exact absurd (h378.symm.trans h376) (by decide)
  exact absurd (h378.symm.trans h377) (by decide)
  obtain ⟨w, hw, h380⟩ := (S 7).1 h377
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h380.symm.trans h378) (by decide)
  obtain ⟨w, hw, h381⟩ := (S 8).2 h378
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h381.symm.trans s0) (by decide)
  obtain ⟨w, hw, h382⟩ := (S 14).1 h380
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h382.symm.trans h381) (by decide)
  obtain ⟨w, hw, h383⟩ := (S 15).2 h381
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h383.symm.trans s0) (by decide)
  obtain ⟨w, hw, h384⟩ := (S 21).1 h382
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h384.symm.trans s1) (by decide)
  exact absurd (h384.symm.trans h383) (by decide)
  obtain ⟨w, hw, h385⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact absurd (h385.symm.trans h1) (by decide)
  exact absurd (h385.symm.trans h2) (by decide)
  obtain ⟨w, hw, h386⟩ := (S 4).2 h385
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h386.symm.trans h375) (by decide)
  exact absurd (h386.symm.trans h374) (by decide)
  exact absurd (h385.symm.trans h375) (by decide)
  exact absurd (h385.symm.trans h376) (by decide)
  obtain ⟨w, hw, h387⟩ := (S 7).2 h385
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h388⟩ := (S 8).2 h387
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h388.symm.trans s0) (by decide)
  obtain ⟨w, hw, h389⟩ := (S 15).2 h388
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h389.symm.trans s0) (by decide)
  obtain ⟨w, hw, h390⟩ := (S 13).1 h377
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h391⟩ := (S 14).1 h390
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h391.symm.trans h388) (by decide)
  obtain ⟨w, hw, h392⟩ := (S 21).1 h391
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h392.symm.trans s1) (by decide)
  exact absurd (h392.symm.trans h389) (by decide)
  obtain ⟨w, hw, h393⟩ := (S 19).1 h390
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h393.symm.trans s1) (by decide)
  obtain ⟨w, hw, h394⟩ := (S 20).1 h393
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h394.symm.trans s1) (by decide)
  obtain ⟨w, hw, h395⟩ := (S 21).1 h394
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h395.symm.trans s1) (by decide)
  exact absurd (h395.symm.trans h389) (by decide)
  obtain ⟨w, hw, h396⟩ := (S 20).1 h390
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h396.symm.trans s1) (by decide)
  obtain ⟨w, hw, h397⟩ := (S 21).1 h396
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h397.symm.trans s1) (by decide)
  exact absurd (h397.symm.trans h389) (by decide)
  obtain ⟨w, hw, h398⟩ := (S 13).1 h377
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  exact absurd (h398.symm.trans h387) (by decide)
  obtain ⟨w, hw, h399⟩ := (S 19).1 h398
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h399.symm.trans s1) (by decide)
  obtain ⟨w, hw, h400⟩ := (S 20).1 h399
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h400.symm.trans s1) (by decide)
  obtain ⟨w, hw, h401⟩ := (S 14).2 h387
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h402⟩ := (S 21).1 h400
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h402.symm.trans s1) (by decide)
  obtain ⟨w, hw, h403⟩ := (S 15).2 h401
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h403.symm.trans s0) (by decide)
  exact absurd (h403.symm.trans h402) (by decide)
  exact absurd (h401.symm.trans h400) (by decide)
  obtain ⟨w, hw, h404⟩ := (S 20).1 h398
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h404.symm.trans s1) (by decide)
  obtain ⟨w, hw, h405⟩ := (S 14).2 h387
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h406⟩ := (S 21).1 h404
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h406.symm.trans s1) (by decide)
  obtain ⟨w, hw, h407⟩ := (S 15).2 h405
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h407.symm.trans s0) (by decide)
  exact absurd (h407.symm.trans h406) (by decide)
  exact absurd (h405.symm.trans h404) (by decide)
  obtain ⟨w, hw, h408⟩ := (S 8).2 h385
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h408.symm.trans s0) (by decide)
  obtain ⟨w, hw, h409⟩ := (S 15).2 h408
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h409.symm.trans s0) (by decide)
  obtain ⟨w, hw, h410⟩ := (S 13).1 h377
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h411⟩ := (S 14).1 h410
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h411.symm.trans h408) (by decide)
  obtain ⟨w, hw, h412⟩ := (S 21).1 h411
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h412.symm.trans s1) (by decide)
  exact absurd (h412.symm.trans h409) (by decide)
  obtain ⟨w, hw, h413⟩ := (S 19).1 h410
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h413.symm.trans s1) (by decide)
  obtain ⟨w, hw, h414⟩ := (S 20).1 h413
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h414.symm.trans s1) (by decide)
  obtain ⟨w, hw, h415⟩ := (S 21).1 h414
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h415.symm.trans s1) (by decide)
  exact absurd (h415.symm.trans h409) (by decide)
  obtain ⟨w, hw, h416⟩ := (S 20).1 h410
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h416.symm.trans s1) (by decide)
  obtain ⟨w, hw, h417⟩ := (S 21).1 h416
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h417.symm.trans s1) (by decide)
  exact absurd (h417.symm.trans h409) (by decide)
  obtain ⟨w, hw, h418⟩ := (S 12).1 h376
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h419⟩ := (S 13).1 h418
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h420⟩ := (S 14).1 h419
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h421⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact absurd (h421.symm.trans h1) (by decide)
  exact absurd (h421.symm.trans h2) (by decide)
  obtain ⟨w, hw, h422⟩ := (S 4).2 h421
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h422.symm.trans h375) (by decide)
  exact absurd (h422.symm.trans h374) (by decide)
  exact absurd (h421.symm.trans h375) (by decide)
  obtain ⟨w, hw, h423⟩ := (S 6).2 h421
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h424⟩ := (S 7).2 h423
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h425⟩ := (S 8).2 h424
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h425.symm.trans s0) (by decide)
  exact absurd (h425.symm.trans h420) (by decide)
  exact absurd (h424.symm.trans h419) (by decide)
  exact absurd (h423.symm.trans h418) (by decide)
  obtain ⟨w, hw, h426⟩ := (S 7).2 h421
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h427⟩ := (S 8).2 h426
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h427.symm.trans s0) (by decide)
  exact absurd (h427.symm.trans h420) (by decide)
  exact absurd (h426.symm.trans h419) (by decide)
  obtain ⟨w, hw, h428⟩ := (S 8).2 h421
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h428.symm.trans s0) (by decide)
  exact absurd (h428.symm.trans h420) (by decide)
  obtain ⟨w, hw, h429⟩ := (S 21).1 h420
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h429.symm.trans s1) (by decide)
  obtain ⟨w, hw, h430⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact absurd (h430.symm.trans h1) (by decide)
  exact absurd (h430.symm.trans h2) (by decide)
  obtain ⟨w, hw, h431⟩ := (S 4).2 h430
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h431.symm.trans h375) (by decide)
  exact absurd (h431.symm.trans h374) (by decide)
  exact absurd (h430.symm.trans h375) (by decide)
  obtain ⟨w, hw, h432⟩ := (S 6).2 h430
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h433⟩ := (S 7).2 h432
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h434⟩ := (S 8).2 h433
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h434.symm.trans s0) (by decide)
  obtain ⟨w, hw, h435⟩ := (S 15).2 h434
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h435.symm.trans s0) (by decide)
  exact absurd (h435.symm.trans h429) (by decide)
  exact absurd (h433.symm.trans h419) (by decide)
  exact absurd (h432.symm.trans h418) (by decide)
  obtain ⟨w, hw, h436⟩ := (S 7).2 h430
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h437⟩ := (S 8).2 h436
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h437.symm.trans s0) (by decide)
  obtain ⟨w, hw, h438⟩ := (S 15).2 h437
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h438.symm.trans s0) (by decide)
  exact absurd (h438.symm.trans h429) (by decide)
  exact absurd (h436.symm.trans h419) (by decide)
  obtain ⟨w, hw, h439⟩ := (S 8).2 h430
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h439.symm.trans s0) (by decide)
  obtain ⟨w, hw, h440⟩ := (S 15).2 h439
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h440.symm.trans s0) (by decide)
  exact absurd (h440.symm.trans h429) (by decide)
  obtain ⟨w, hw, h441⟩ := (S 19).1 h419
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h441.symm.trans s1) (by decide)
  obtain ⟨w, hw, h442⟩ := (S 20).1 h441
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h442.symm.trans s1) (by decide)
  obtain ⟨w, hw, h443⟩ := (S 21).1 h442
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h443.symm.trans s1) (by decide)
  obtain ⟨w, hw, h444⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact absurd (h444.symm.trans h1) (by decide)
  exact absurd (h444.symm.trans h2) (by decide)
  obtain ⟨w, hw, h445⟩ := (S 4).2 h444
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h445.symm.trans h375) (by decide)
  exact absurd (h445.symm.trans h374) (by decide)
  exact absurd (h444.symm.trans h375) (by decide)
  obtain ⟨w, hw, h446⟩ := (S 6).2 h444
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h447⟩ := (S 7).2 h446
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h448⟩ := (S 8).2 h447
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h448.symm.trans s0) (by decide)
  obtain ⟨w, hw, h449⟩ := (S 15).2 h448
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h449.symm.trans s0) (by decide)
  exact absurd (h449.symm.trans h443) (by decide)
  obtain ⟨w, hw, h450⟩ := (S 14).2 h447
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h451⟩ := (S 15).2 h450
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h451.symm.trans s0) (by decide)
  exact absurd (h451.symm.trans h443) (by decide)
  exact absurd (h450.symm.trans h442) (by decide)
  exact absurd (h446.symm.trans h418) (by decide)
  obtain ⟨w, hw, h452⟩ := (S 7).2 h444
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h453⟩ := (S 8).2 h452
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h453.symm.trans s0) (by decide)
  obtain ⟨w, hw, h454⟩ := (S 15).2 h453
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h454.symm.trans s0) (by decide)
  exact absurd (h454.symm.trans h443) (by decide)
  obtain ⟨w, hw, h455⟩ := (S 14).2 h452
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h456⟩ := (S 15).2 h455
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h456.symm.trans s0) (by decide)
  exact absurd (h456.symm.trans h443) (by decide)
  exact absurd (h455.symm.trans h442) (by decide)
  obtain ⟨w, hw, h457⟩ := (S 8).2 h444
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h457.symm.trans s0) (by decide)
  obtain ⟨w, hw, h458⟩ := (S 15).2 h457
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h458.symm.trans s0) (by decide)
  exact absurd (h458.symm.trans h443) (by decide)
  obtain ⟨w, hw, h459⟩ := (S 20).1 h419
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h459.symm.trans s1) (by decide)
  obtain ⟨w, hw, h460⟩ := (S 21).1 h459
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h460.symm.trans s1) (by decide)
  obtain ⟨w, hw, h461⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact absurd (h461.symm.trans h1) (by decide)
  exact absurd (h461.symm.trans h2) (by decide)
  obtain ⟨w, hw, h462⟩ := (S 4).2 h461
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h462.symm.trans h375) (by decide)
  exact absurd (h462.symm.trans h374) (by decide)
  exact absurd (h461.symm.trans h375) (by decide)
  obtain ⟨w, hw, h463⟩ := (S 6).2 h461
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h464⟩ := (S 7).2 h463
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h465⟩ := (S 8).2 h464
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h465.symm.trans s0) (by decide)
  obtain ⟨w, hw, h466⟩ := (S 15).2 h465
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h466.symm.trans s0) (by decide)
  exact absurd (h466.symm.trans h460) (by decide)
  obtain ⟨w, hw, h467⟩ := (S 14).2 h464
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h468⟩ := (S 15).2 h467
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h468.symm.trans s0) (by decide)
  exact absurd (h468.symm.trans h460) (by decide)
  exact absurd (h467.symm.trans h459) (by decide)
  exact absurd (h463.symm.trans h418) (by decide)
  obtain ⟨w, hw, h469⟩ := (S 7).2 h461
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h470⟩ := (S 8).2 h469
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h470.symm.trans s0) (by decide)
  obtain ⟨w, hw, h471⟩ := (S 15).2 h470
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h471.symm.trans s0) (by decide)
  exact absurd (h471.symm.trans h460) (by decide)
  obtain ⟨w, hw, h472⟩ := (S 14).2 h469
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h473⟩ := (S 15).2 h472
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h473.symm.trans s0) (by decide)
  exact absurd (h473.symm.trans h460) (by decide)
  exact absurd (h472.symm.trans h459) (by decide)
  obtain ⟨w, hw, h474⟩ := (S 8).2 h461
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h474.symm.trans s0) (by decide)
  obtain ⟨w, hw, h475⟩ := (S 15).2 h474
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h475.symm.trans s0) (by decide)
  exact absurd (h475.symm.trans h460) (by decide)
  obtain ⟨w, hw, h476⟩ := (S 19).1 h418
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h476.symm.trans s1) (by decide)
  obtain ⟨w, hw, h477⟩ := (S 20).1 h476
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h477.symm.trans s1) (by decide)
  obtain ⟨w, hw, h478⟩ := (S 21).1 h477
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h478.symm.trans s1) (by decide)
  obtain ⟨w, hw, h479⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact absurd (h479.symm.trans h1) (by decide)
  exact absurd (h479.symm.trans h2) (by decide)
  obtain ⟨w, hw, h480⟩ := (S 4).2 h479
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h480.symm.trans h375) (by decide)
  exact absurd (h480.symm.trans h374) (by decide)
  exact absurd (h479.symm.trans h375) (by decide)
  obtain ⟨w, hw, h481⟩ := (S 6).2 h479
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h482⟩ := (S 7).2 h481
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h483⟩ := (S 8).2 h482
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h483.symm.trans s0) (by decide)
  obtain ⟨w, hw, h484⟩ := (S 15).2 h483
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h484.symm.trans s0) (by decide)
  exact absurd (h484.symm.trans h478) (by decide)
  obtain ⟨w, hw, h485⟩ := (S 14).2 h482
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h486⟩ := (S 15).2 h485
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h486.symm.trans s0) (by decide)
  exact absurd (h486.symm.trans h478) (by decide)
  exact absurd (h485.symm.trans h477) (by decide)
  obtain ⟨w, hw, h487⟩ := (S 13).2 h481
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h488⟩ := (S 14).2 h487
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h489⟩ := (S 15).2 h488
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h489.symm.trans s0) (by decide)
  exact absurd (h489.symm.trans h478) (by decide)
  exact absurd (h488.symm.trans h477) (by decide)
  exact absurd (h487.symm.trans h418) (by decide)
  exact absurd (h487.symm.trans h476) (by decide)
  obtain ⟨w, hw, h490⟩ := (S 7).2 h479
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h491⟩ := (S 8).2 h490
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h491.symm.trans s0) (by decide)
  obtain ⟨w, hw, h492⟩ := (S 15).2 h491
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h492.symm.trans s0) (by decide)
  exact absurd (h492.symm.trans h478) (by decide)
  obtain ⟨w, hw, h493⟩ := (S 14).2 h490
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h494⟩ := (S 15).2 h493
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h494.symm.trans s0) (by decide)
  exact absurd (h494.symm.trans h478) (by decide)
  exact absurd (h493.symm.trans h477) (by decide)
  obtain ⟨w, hw, h495⟩ := (S 8).2 h479
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h495.symm.trans s0) (by decide)
  obtain ⟨w, hw, h496⟩ := (S 15).2 h495
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h496.symm.trans s0) (by decide)
  exact absurd (h496.symm.trans h478) (by decide)
  obtain ⟨w, hw, h497⟩ := (S 12).1 h375
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h498⟩ := (S 13).1 h497
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h499⟩ := (S 14).1 h498
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h500⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact absurd (h500.symm.trans h1) (by decide)
  exact absurd (h500.symm.trans h2) (by decide)
  obtain ⟨w, hw, h501⟩ := (S 4).2 h500
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h502⟩ := (S 5).2 h501
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h503⟩ := (S 6).2 h502
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h504⟩ := (S 7).2 h503
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h505⟩ := (S 8).2 h504
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h505.symm.trans s0) (by decide)
  exact absurd (h505.symm.trans h499) (by decide)
  exact absurd (h504.symm.trans h498) (by decide)
  exact absurd (h503.symm.trans h497) (by decide)
  exact absurd (h502.symm.trans h375) (by decide)
  exact absurd (h501.symm.trans h374) (by decide)
  obtain ⟨w, hw, h506⟩ := (S 5).2 h500
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h507⟩ := (S 6).2 h506
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h508⟩ := (S 7).2 h507
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h509⟩ := (S 8).2 h508
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h509.symm.trans s0) (by decide)
  exact absurd (h509.symm.trans h499) (by decide)
  exact absurd (h508.symm.trans h498) (by decide)
  exact absurd (h507.symm.trans h497) (by decide)
  exact absurd (h506.symm.trans h375) (by decide)
  obtain ⟨w, hw, h510⟩ := (S 6).2 h500
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h511⟩ := (S 7).2 h510
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h512⟩ := (S 8).2 h511
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h512.symm.trans s0) (by decide)
  exact absurd (h512.symm.trans h499) (by decide)
  exact absurd (h511.symm.trans h498) (by decide)
  exact absurd (h510.symm.trans h497) (by decide)
  obtain ⟨w, hw, h513⟩ := (S 7).2 h500
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h514⟩ := (S 8).2 h513
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h514.symm.trans s0) (by decide)
  exact absurd (h514.symm.trans h499) (by decide)
  exact absurd (h513.symm.trans h498) (by decide)
  obtain ⟨w, hw, h515⟩ := (S 8).2 h500
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h515.symm.trans s0) (by decide)
  exact absurd (h515.symm.trans h499) (by decide)
  obtain ⟨w, hw, h516⟩ := (S 21).1 h499
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h516.symm.trans s1) (by decide)
  obtain ⟨w, hw, h517⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact absurd (h517.symm.trans h1) (by decide)
  exact absurd (h517.symm.trans h2) (by decide)
  obtain ⟨w, hw, h518⟩ := (S 4).2 h517
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h519⟩ := (S 5).2 h518
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h520⟩ := (S 6).2 h519
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h521⟩ := (S 7).2 h520
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h522⟩ := (S 8).2 h521
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h522.symm.trans s0) (by decide)
  obtain ⟨w, hw, h523⟩ := (S 15).2 h522
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h523.symm.trans s0) (by decide)
  exact absurd (h523.symm.trans h516) (by decide)
  exact absurd (h521.symm.trans h498) (by decide)
  exact absurd (h520.symm.trans h497) (by decide)
  exact absurd (h519.symm.trans h375) (by decide)
  exact absurd (h518.symm.trans h374) (by decide)
  obtain ⟨w, hw, h524⟩ := (S 5).2 h517
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h525⟩ := (S 6).2 h524
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h526⟩ := (S 7).2 h525
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h527⟩ := (S 8).2 h526
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h527.symm.trans s0) (by decide)
  obtain ⟨w, hw, h528⟩ := (S 15).2 h527
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h528.symm.trans s0) (by decide)
  exact absurd (h528.symm.trans h516) (by decide)
  exact absurd (h526.symm.trans h498) (by decide)
  exact absurd (h525.symm.trans h497) (by decide)
  exact absurd (h524.symm.trans h375) (by decide)
  obtain ⟨w, hw, h529⟩ := (S 6).2 h517
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h530⟩ := (S 7).2 h529
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h531⟩ := (S 8).2 h530
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h531.symm.trans s0) (by decide)
  obtain ⟨w, hw, h532⟩ := (S 15).2 h531
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h532.symm.trans s0) (by decide)
  exact absurd (h532.symm.trans h516) (by decide)
  exact absurd (h530.symm.trans h498) (by decide)
  exact absurd (h529.symm.trans h497) (by decide)
  obtain ⟨w, hw, h533⟩ := (S 7).2 h517
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h534⟩ := (S 8).2 h533
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h534.symm.trans s0) (by decide)
  obtain ⟨w, hw, h535⟩ := (S 15).2 h534
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h535.symm.trans s0) (by decide)
  exact absurd (h535.symm.trans h516) (by decide)
  exact absurd (h533.symm.trans h498) (by decide)
  obtain ⟨w, hw, h536⟩ := (S 8).2 h517
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h536.symm.trans s0) (by decide)
  obtain ⟨w, hw, h537⟩ := (S 15).2 h536
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h537.symm.trans s0) (by decide)
  exact absurd (h537.symm.trans h516) (by decide)
  obtain ⟨w, hw, h538⟩ := (S 19).1 h498
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h538.symm.trans s1) (by decide)
  obtain ⟨w, hw, h539⟩ := (S 20).1 h538
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h539.symm.trans s1) (by decide)
  obtain ⟨w, hw, h540⟩ := (S 21).1 h539
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h540.symm.trans s1) (by decide)
  obtain ⟨w, hw, h541⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact absurd (h541.symm.trans h1) (by decide)
  exact absurd (h541.symm.trans h2) (by decide)
  obtain ⟨w, hw, h542⟩ := (S 4).2 h541
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h543⟩ := (S 5).2 h542
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h544⟩ := (S 6).2 h543
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h545⟩ := (S 7).2 h544
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h546⟩ := (S 8).2 h545
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h546.symm.trans s0) (by decide)
  obtain ⟨w, hw, h547⟩ := (S 15).2 h546
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h547.symm.trans s0) (by decide)
  exact absurd (h547.symm.trans h540) (by decide)
  obtain ⟨w, hw, h548⟩ := (S 14).2 h545
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h549⟩ := (S 15).2 h548
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h549.symm.trans s0) (by decide)
  exact absurd (h549.symm.trans h540) (by decide)
  exact absurd (h548.symm.trans h539) (by decide)
  exact absurd (h544.symm.trans h497) (by decide)
  exact absurd (h543.symm.trans h375) (by decide)
  exact absurd (h542.symm.trans h374) (by decide)
  obtain ⟨w, hw, h550⟩ := (S 5).2 h541
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h551⟩ := (S 6).2 h550
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h552⟩ := (S 7).2 h551
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h553⟩ := (S 8).2 h552
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h553.symm.trans s0) (by decide)
  obtain ⟨w, hw, h554⟩ := (S 15).2 h553
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h554.symm.trans s0) (by decide)
  exact absurd (h554.symm.trans h540) (by decide)
  obtain ⟨w, hw, h555⟩ := (S 14).2 h552
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h556⟩ := (S 15).2 h555
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h556.symm.trans s0) (by decide)
  exact absurd (h556.symm.trans h540) (by decide)
  exact absurd (h555.symm.trans h539) (by decide)
  exact absurd (h551.symm.trans h497) (by decide)
  exact absurd (h550.symm.trans h375) (by decide)
  obtain ⟨w, hw, h557⟩ := (S 6).2 h541
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h558⟩ := (S 7).2 h557
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h559⟩ := (S 8).2 h558
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h559.symm.trans s0) (by decide)
  obtain ⟨w, hw, h560⟩ := (S 15).2 h559
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h560.symm.trans s0) (by decide)
  exact absurd (h560.symm.trans h540) (by decide)
  obtain ⟨w, hw, h561⟩ := (S 14).2 h558
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h562⟩ := (S 15).2 h561
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h562.symm.trans s0) (by decide)
  exact absurd (h562.symm.trans h540) (by decide)
  exact absurd (h561.symm.trans h539) (by decide)
  exact absurd (h557.symm.trans h497) (by decide)
  obtain ⟨w, hw, h563⟩ := (S 7).2 h541
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h564⟩ := (S 8).2 h563
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h564.symm.trans s0) (by decide)
  obtain ⟨w, hw, h565⟩ := (S 15).2 h564
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h565.symm.trans s0) (by decide)
  exact absurd (h565.symm.trans h540) (by decide)
  obtain ⟨w, hw, h566⟩ := (S 14).2 h563
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h567⟩ := (S 15).2 h566
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h567.symm.trans s0) (by decide)
  exact absurd (h567.symm.trans h540) (by decide)
  exact absurd (h566.symm.trans h539) (by decide)
  obtain ⟨w, hw, h568⟩ := (S 8).2 h541
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h568.symm.trans s0) (by decide)
  obtain ⟨w, hw, h569⟩ := (S 15).2 h568
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h569.symm.trans s0) (by decide)
  exact absurd (h569.symm.trans h540) (by decide)
  obtain ⟨w, hw, h570⟩ := (S 20).1 h498
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h570.symm.trans s1) (by decide)
  obtain ⟨w, hw, h571⟩ := (S 21).1 h570
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h571.symm.trans s1) (by decide)
  obtain ⟨w, hw, h572⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact absurd (h572.symm.trans h1) (by decide)
  exact absurd (h572.symm.trans h2) (by decide)
  obtain ⟨w, hw, h573⟩ := (S 4).2 h572
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h574⟩ := (S 5).2 h573
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h575⟩ := (S 6).2 h574
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h576⟩ := (S 7).2 h575
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h577⟩ := (S 8).2 h576
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h577.symm.trans s0) (by decide)
  obtain ⟨w, hw, h578⟩ := (S 15).2 h577
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h578.symm.trans s0) (by decide)
  exact absurd (h578.symm.trans h571) (by decide)
  obtain ⟨w, hw, h579⟩ := (S 14).2 h576
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h580⟩ := (S 15).2 h579
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h580.symm.trans s0) (by decide)
  exact absurd (h580.symm.trans h571) (by decide)
  exact absurd (h579.symm.trans h570) (by decide)
  exact absurd (h575.symm.trans h497) (by decide)
  exact absurd (h574.symm.trans h375) (by decide)
  exact absurd (h573.symm.trans h374) (by decide)
  obtain ⟨w, hw, h581⟩ := (S 5).2 h572
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h582⟩ := (S 6).2 h581
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h583⟩ := (S 7).2 h582
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h584⟩ := (S 8).2 h583
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h584.symm.trans s0) (by decide)
  obtain ⟨w, hw, h585⟩ := (S 15).2 h584
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h585.symm.trans s0) (by decide)
  exact absurd (h585.symm.trans h571) (by decide)
  obtain ⟨w, hw, h586⟩ := (S 14).2 h583
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h587⟩ := (S 15).2 h586
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h587.symm.trans s0) (by decide)
  exact absurd (h587.symm.trans h571) (by decide)
  exact absurd (h586.symm.trans h570) (by decide)
  exact absurd (h582.symm.trans h497) (by decide)
  exact absurd (h581.symm.trans h375) (by decide)
  obtain ⟨w, hw, h588⟩ := (S 6).2 h572
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h589⟩ := (S 7).2 h588
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h590⟩ := (S 8).2 h589
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h590.symm.trans s0) (by decide)
  obtain ⟨w, hw, h591⟩ := (S 15).2 h590
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h591.symm.trans s0) (by decide)
  exact absurd (h591.symm.trans h571) (by decide)
  obtain ⟨w, hw, h592⟩ := (S 14).2 h589
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h593⟩ := (S 15).2 h592
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h593.symm.trans s0) (by decide)
  exact absurd (h593.symm.trans h571) (by decide)
  exact absurd (h592.symm.trans h570) (by decide)
  exact absurd (h588.symm.trans h497) (by decide)
  obtain ⟨w, hw, h594⟩ := (S 7).2 h572
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h595⟩ := (S 8).2 h594
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h595.symm.trans s0) (by decide)
  obtain ⟨w, hw, h596⟩ := (S 15).2 h595
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h596.symm.trans s0) (by decide)
  exact absurd (h596.symm.trans h571) (by decide)
  obtain ⟨w, hw, h597⟩ := (S 14).2 h594
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h598⟩ := (S 15).2 h597
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h598.symm.trans s0) (by decide)
  exact absurd (h598.symm.trans h571) (by decide)
  exact absurd (h597.symm.trans h570) (by decide)
  obtain ⟨w, hw, h599⟩ := (S 8).2 h572
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h599.symm.trans s0) (by decide)
  obtain ⟨w, hw, h600⟩ := (S 15).2 h599
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h600.symm.trans s0) (by decide)
  exact absurd (h600.symm.trans h571) (by decide)
  obtain ⟨w, hw, h601⟩ := (S 19).1 h497
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h601.symm.trans s1) (by decide)
  obtain ⟨w, hw, h602⟩ := (S 20).1 h601
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h602.symm.trans s1) (by decide)
  obtain ⟨w, hw, h603⟩ := (S 21).1 h602
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h603.symm.trans s1) (by decide)
  obtain ⟨w, hw, h604⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact absurd (h604.symm.trans h1) (by decide)
  exact absurd (h604.symm.trans h2) (by decide)
  obtain ⟨w, hw, h605⟩ := (S 4).2 h604
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h606⟩ := (S 5).2 h605
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h607⟩ := (S 6).2 h606
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h608⟩ := (S 7).2 h607
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h609⟩ := (S 8).2 h608
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h609.symm.trans s0) (by decide)
  obtain ⟨w, hw, h610⟩ := (S 15).2 h609
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h610.symm.trans s0) (by decide)
  exact absurd (h610.symm.trans h603) (by decide)
  obtain ⟨w, hw, h611⟩ := (S 14).2 h608
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h612⟩ := (S 15).2 h611
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h612.symm.trans s0) (by decide)
  exact absurd (h612.symm.trans h603) (by decide)
  exact absurd (h611.symm.trans h602) (by decide)
  obtain ⟨w, hw, h613⟩ := (S 13).2 h607
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h614⟩ := (S 14).2 h613
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h615⟩ := (S 15).2 h614
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h615.symm.trans s0) (by decide)
  exact absurd (h615.symm.trans h603) (by decide)
  exact absurd (h614.symm.trans h602) (by decide)
  exact absurd (h613.symm.trans h497) (by decide)
  exact absurd (h613.symm.trans h601) (by decide)
  exact absurd (h606.symm.trans h375) (by decide)
  exact absurd (h605.symm.trans h374) (by decide)
  obtain ⟨w, hw, h616⟩ := (S 5).2 h604
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h617⟩ := (S 6).2 h616
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h618⟩ := (S 7).2 h617
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h619⟩ := (S 8).2 h618
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h619.symm.trans s0) (by decide)
  obtain ⟨w, hw, h620⟩ := (S 15).2 h619
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h620.symm.trans s0) (by decide)
  exact absurd (h620.symm.trans h603) (by decide)
  obtain ⟨w, hw, h621⟩ := (S 14).2 h618
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h622⟩ := (S 15).2 h621
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h622.symm.trans s0) (by decide)
  exact absurd (h622.symm.trans h603) (by decide)
  exact absurd (h621.symm.trans h602) (by decide)
  obtain ⟨w, hw, h623⟩ := (S 13).2 h617
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h624⟩ := (S 14).2 h623
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h625⟩ := (S 15).2 h624
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h625.symm.trans s0) (by decide)
  exact absurd (h625.symm.trans h603) (by decide)
  exact absurd (h624.symm.trans h602) (by decide)
  exact absurd (h623.symm.trans h497) (by decide)
  exact absurd (h623.symm.trans h601) (by decide)
  exact absurd (h616.symm.trans h375) (by decide)
  obtain ⟨w, hw, h626⟩ := (S 6).2 h604
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h627⟩ := (S 7).2 h626
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h628⟩ := (S 8).2 h627
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h628.symm.trans s0) (by decide)
  obtain ⟨w, hw, h629⟩ := (S 15).2 h628
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h629.symm.trans s0) (by decide)
  exact absurd (h629.symm.trans h603) (by decide)
  obtain ⟨w, hw, h630⟩ := (S 14).2 h627
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h631⟩ := (S 15).2 h630
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h631.symm.trans s0) (by decide)
  exact absurd (h631.symm.trans h603) (by decide)
  exact absurd (h630.symm.trans h602) (by decide)
  obtain ⟨w, hw, h632⟩ := (S 13).2 h626
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h633⟩ := (S 14).2 h632
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h634⟩ := (S 15).2 h633
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h634.symm.trans s0) (by decide)
  exact absurd (h634.symm.trans h603) (by decide)
  exact absurd (h633.symm.trans h602) (by decide)
  exact absurd (h632.symm.trans h497) (by decide)
  exact absurd (h632.symm.trans h601) (by decide)
  obtain ⟨w, hw, h635⟩ := (S 7).2 h604
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h636⟩ := (S 8).2 h635
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h636.symm.trans s0) (by decide)
  obtain ⟨w, hw, h637⟩ := (S 15).2 h636
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h637.symm.trans s0) (by decide)
  exact absurd (h637.symm.trans h603) (by decide)
  obtain ⟨w, hw, h638⟩ := (S 14).2 h635
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h639⟩ := (S 15).2 h638
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h639.symm.trans s0) (by decide)
  exact absurd (h639.symm.trans h603) (by decide)
  exact absurd (h638.symm.trans h602) (by decide)
  obtain ⟨w, hw, h640⟩ := (S 8).2 h604
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h640.symm.trans s0) (by decide)
  obtain ⟨w, hw, h641⟩ := (S 15).2 h640
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h641.symm.trans s0) (by decide)
  exact absurd (h641.symm.trans h603) (by decide)
  obtain ⟨w, hw, h642⟩ := (S 18).1 h375
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h642.symm.trans s1) (by decide)
  obtain ⟨w, hw, h643⟩ := (S 19).1 h642
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h643.symm.trans s1) (by decide)
  obtain ⟨w, hw, h644⟩ := (S 20).1 h643
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h644.symm.trans s1) (by decide)
  obtain ⟨w, hw, h645⟩ := (S 21).1 h644
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h645.symm.trans s1) (by decide)
  obtain ⟨w, hw, h646⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact absurd (h646.symm.trans h1) (by decide)
  exact absurd (h646.symm.trans h2) (by decide)
  obtain ⟨w, hw, h647⟩ := (S 4).2 h646
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h648⟩ := (S 5).2 h647
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h649⟩ := (S 6).2 h648
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h650⟩ := (S 7).2 h649
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h651⟩ := (S 8).2 h650
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h651.symm.trans s0) (by decide)
  obtain ⟨w, hw, h652⟩ := (S 15).2 h651
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h652.symm.trans s0) (by decide)
  exact absurd (h652.symm.trans h645) (by decide)
  obtain ⟨w, hw, h653⟩ := (S 14).2 h650
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h654⟩ := (S 15).2 h653
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h654.symm.trans s0) (by decide)
  exact absurd (h654.symm.trans h645) (by decide)
  exact absurd (h653.symm.trans h644) (by decide)
  obtain ⟨w, hw, h655⟩ := (S 13).2 h649
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h656⟩ := (S 14).2 h655
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h657⟩ := (S 15).2 h656
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h657.symm.trans s0) (by decide)
  exact absurd (h657.symm.trans h645) (by decide)
  exact absurd (h656.symm.trans h644) (by decide)
  exact absurd (h655.symm.trans h642) (by decide)
  exact absurd (h655.symm.trans h643) (by decide)
  obtain ⟨w, hw, h658⟩ := (S 12).2 h648
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h659⟩ := (S 13).2 h658
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h660⟩ := (S 14).2 h659
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h661⟩ := (S 15).2 h660
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h661.symm.trans s0) (by decide)
  exact absurd (h661.symm.trans h645) (by decide)
  exact absurd (h660.symm.trans h644) (by decide)
  exact absurd (h659.symm.trans h642) (by decide)
  exact absurd (h659.symm.trans h643) (by decide)
  exact absurd (h658.symm.trans h642) (by decide)
  exact absurd (h647.symm.trans h374) (by decide)
  obtain ⟨w, hw, h662⟩ := (S 5).2 h646
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h663⟩ := (S 6).2 h662
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h664⟩ := (S 7).2 h663
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h665⟩ := (S 8).2 h664
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h665.symm.trans s0) (by decide)
  obtain ⟨w, hw, h666⟩ := (S 15).2 h665
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h666.symm.trans s0) (by decide)
  exact absurd (h666.symm.trans h645) (by decide)
  obtain ⟨w, hw, h667⟩ := (S 14).2 h664
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h668⟩ := (S 15).2 h667
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h668.symm.trans s0) (by decide)
  exact absurd (h668.symm.trans h645) (by decide)
  exact absurd (h667.symm.trans h644) (by decide)
  obtain ⟨w, hw, h669⟩ := (S 13).2 h663
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h670⟩ := (S 14).2 h669
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h671⟩ := (S 15).2 h670
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h671.symm.trans s0) (by decide)
  exact absurd (h671.symm.trans h645) (by decide)
  exact absurd (h670.symm.trans h644) (by decide)
  exact absurd (h669.symm.trans h642) (by decide)
  exact absurd (h669.symm.trans h643) (by decide)
  obtain ⟨w, hw, h672⟩ := (S 12).2 h662
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h673⟩ := (S 13).2 h672
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h674⟩ := (S 14).2 h673
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h675⟩ := (S 15).2 h674
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h675.symm.trans s0) (by decide)
  exact absurd (h675.symm.trans h645) (by decide)
  exact absurd (h674.symm.trans h644) (by decide)
  exact absurd (h673.symm.trans h642) (by decide)
  exact absurd (h673.symm.trans h643) (by decide)
  exact absurd (h672.symm.trans h642) (by decide)
  obtain ⟨w, hw, h676⟩ := (S 6).2 h646
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h677⟩ := (S 7).2 h676
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h678⟩ := (S 8).2 h677
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h678.symm.trans s0) (by decide)
  obtain ⟨w, hw, h679⟩ := (S 15).2 h678
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h679.symm.trans s0) (by decide)
  exact absurd (h679.symm.trans h645) (by decide)
  obtain ⟨w, hw, h680⟩ := (S 14).2 h677
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h681⟩ := (S 15).2 h680
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h681.symm.trans s0) (by decide)
  exact absurd (h681.symm.trans h645) (by decide)
  exact absurd (h680.symm.trans h644) (by decide)
  obtain ⟨w, hw, h682⟩ := (S 13).2 h676
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h683⟩ := (S 14).2 h682
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h684⟩ := (S 15).2 h683
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h684.symm.trans s0) (by decide)
  exact absurd (h684.symm.trans h645) (by decide)
  exact absurd (h683.symm.trans h644) (by decide)
  exact absurd (h682.symm.trans h642) (by decide)
  exact absurd (h682.symm.trans h643) (by decide)
  obtain ⟨w, hw, h685⟩ := (S 7).2 h646
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h686⟩ := (S 8).2 h685
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h686.symm.trans s0) (by decide)
  obtain ⟨w, hw, h687⟩ := (S 15).2 h686
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h687.symm.trans s0) (by decide)
  exact absurd (h687.symm.trans h645) (by decide)
  obtain ⟨w, hw, h688⟩ := (S 14).2 h685
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h689⟩ := (S 15).2 h688
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h689.symm.trans s0) (by decide)
  exact absurd (h689.symm.trans h645) (by decide)
  exact absurd (h688.symm.trans h644) (by decide)
  obtain ⟨w, hw, h690⟩ := (S 8).2 h646
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h690.symm.trans s0) (by decide)
  obtain ⟨w, hw, h691⟩ := (S 15).2 h690
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h691.symm.trans s0) (by decide)
  exact absurd (h691.symm.trans h645) (by decide)
  obtain ⟨w, hw, h692⟩ := (S 17).1 h374
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h692.symm.trans s1) (by decide)
  obtain ⟨w, hw, h693⟩ := (S 18).1 h692
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h693.symm.trans s1) (by decide)
  obtain ⟨w, hw, h694⟩ := (S 19).1 h693
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h694.symm.trans s1) (by decide)
  obtain ⟨w, hw, h695⟩ := (S 20).1 h694
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h695.symm.trans s1) (by decide)
  obtain ⟨w, hw, h696⟩ := (S 21).1 h695
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h696.symm.trans s1) (by decide)
  obtain ⟨w, hw, h697⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact absurd (h697.symm.trans h1) (by decide)
  exact absurd (h697.symm.trans h2) (by decide)
  obtain ⟨w, hw, h698⟩ := (S 4).2 h697
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h699⟩ := (S 5).2 h698
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h700⟩ := (S 6).2 h699
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h701⟩ := (S 7).2 h700
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h702⟩ := (S 8).2 h701
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h702.symm.trans s0) (by decide)
  obtain ⟨w, hw, h703⟩ := (S 15).2 h702
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h703.symm.trans s0) (by decide)
  exact absurd (h703.symm.trans h696) (by decide)
  obtain ⟨w, hw, h704⟩ := (S 14).2 h701
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h705⟩ := (S 15).2 h704
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h705.symm.trans s0) (by decide)
  exact absurd (h705.symm.trans h696) (by decide)
  exact absurd (h704.symm.trans h695) (by decide)
  obtain ⟨w, hw, h706⟩ := (S 13).2 h700
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h707⟩ := (S 14).2 h706
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h708⟩ := (S 15).2 h707
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h708.symm.trans s0) (by decide)
  exact absurd (h708.symm.trans h696) (by decide)
  exact absurd (h707.symm.trans h695) (by decide)
  exact absurd (h706.symm.trans h693) (by decide)
  exact absurd (h706.symm.trans h694) (by decide)
  obtain ⟨w, hw, h709⟩ := (S 12).2 h699
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h710⟩ := (S 13).2 h709
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h711⟩ := (S 14).2 h710
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h712⟩ := (S 15).2 h711
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h712.symm.trans s0) (by decide)
  exact absurd (h712.symm.trans h696) (by decide)
  exact absurd (h711.symm.trans h695) (by decide)
  exact absurd (h710.symm.trans h693) (by decide)
  exact absurd (h710.symm.trans h694) (by decide)
  exact absurd (h709.symm.trans h693) (by decide)
  obtain ⟨w, hw, h713⟩ := (S 11).2 h698
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h714⟩ := (S 5).2 h713
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h715⟩ := (S 6).2 h714
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h716⟩ := (S 7).2 h715
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h717⟩ := (S 8).2 h716
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h717.symm.trans s0) (by decide)
  obtain ⟨w, hw, h718⟩ := (S 15).2 h717
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h718.symm.trans s0) (by decide)
  exact absurd (h718.symm.trans h696) (by decide)
  obtain ⟨w, hw, h719⟩ := (S 14).2 h716
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h720⟩ := (S 15).2 h719
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h720.symm.trans s0) (by decide)
  exact absurd (h720.symm.trans h696) (by decide)
  exact absurd (h719.symm.trans h695) (by decide)
  obtain ⟨w, hw, h721⟩ := (S 13).2 h715
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h722⟩ := (S 14).2 h721
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h723⟩ := (S 15).2 h722
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h723.symm.trans s0) (by decide)
  exact absurd (h723.symm.trans h696) (by decide)
  exact absurd (h722.symm.trans h695) (by decide)
  exact absurd (h721.symm.trans h693) (by decide)
  exact absurd (h721.symm.trans h694) (by decide)
  obtain ⟨w, hw, h724⟩ := (S 12).2 h714
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h725⟩ := (S 13).2 h724
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h726⟩ := (S 14).2 h725
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h727⟩ := (S 15).2 h726
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h727.symm.trans s0) (by decide)
  exact absurd (h727.symm.trans h696) (by decide)
  exact absurd (h726.symm.trans h695) (by decide)
  exact absurd (h725.symm.trans h693) (by decide)
  exact absurd (h725.symm.trans h694) (by decide)
  exact absurd (h724.symm.trans h693) (by decide)
  obtain ⟨w, hw, h728⟩ := (S 12).2 h713
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h729⟩ := (S 13).2 h728
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h730⟩ := (S 14).2 h729
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h731⟩ := (S 15).2 h730
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h731.symm.trans s0) (by decide)
  exact absurd (h731.symm.trans h696) (by decide)
  exact absurd (h730.symm.trans h695) (by decide)
  exact absurd (h729.symm.trans h693) (by decide)
  exact absurd (h729.symm.trans h694) (by decide)
  exact absurd (h728.symm.trans h693) (by decide)
  exact absurd (h713.symm.trans h692) (by decide)
  obtain ⟨w, hw, h732⟩ := (S 5).2 h697
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h733⟩ := (S 6).2 h732
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h734⟩ := (S 7).2 h733
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h735⟩ := (S 8).2 h734
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h735.symm.trans s0) (by decide)
  obtain ⟨w, hw, h736⟩ := (S 15).2 h735
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h736.symm.trans s0) (by decide)
  exact absurd (h736.symm.trans h696) (by decide)
  obtain ⟨w, hw, h737⟩ := (S 14).2 h734
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h738⟩ := (S 15).2 h737
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h738.symm.trans s0) (by decide)
  exact absurd (h738.symm.trans h696) (by decide)
  exact absurd (h737.symm.trans h695) (by decide)
  obtain ⟨w, hw, h739⟩ := (S 13).2 h733
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h740⟩ := (S 14).2 h739
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h741⟩ := (S 15).2 h740
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h741.symm.trans s0) (by decide)
  exact absurd (h741.symm.trans h696) (by decide)
  exact absurd (h740.symm.trans h695) (by decide)
  exact absurd (h739.symm.trans h693) (by decide)
  exact absurd (h739.symm.trans h694) (by decide)
  obtain ⟨w, hw, h742⟩ := (S 12).2 h732
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h743⟩ := (S 13).2 h742
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h744⟩ := (S 14).2 h743
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h745⟩ := (S 15).2 h744
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h745.symm.trans s0) (by decide)
  exact absurd (h745.symm.trans h696) (by decide)
  exact absurd (h744.symm.trans h695) (by decide)
  exact absurd (h743.symm.trans h693) (by decide)
  exact absurd (h743.symm.trans h694) (by decide)
  exact absurd (h742.symm.trans h693) (by decide)
  obtain ⟨w, hw, h746⟩ := (S 6).2 h697
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h747⟩ := (S 7).2 h746
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h748⟩ := (S 8).2 h747
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h748.symm.trans s0) (by decide)
  obtain ⟨w, hw, h749⟩ := (S 15).2 h748
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h749.symm.trans s0) (by decide)
  exact absurd (h749.symm.trans h696) (by decide)
  obtain ⟨w, hw, h750⟩ := (S 14).2 h747
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h751⟩ := (S 15).2 h750
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h751.symm.trans s0) (by decide)
  exact absurd (h751.symm.trans h696) (by decide)
  exact absurd (h750.symm.trans h695) (by decide)
  obtain ⟨w, hw, h752⟩ := (S 13).2 h746
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h753⟩ := (S 14).2 h752
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h754⟩ := (S 15).2 h753
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h754.symm.trans s0) (by decide)
  exact absurd (h754.symm.trans h696) (by decide)
  exact absurd (h753.symm.trans h695) (by decide)
  exact absurd (h752.symm.trans h693) (by decide)
  exact absurd (h752.symm.trans h694) (by decide)
  obtain ⟨w, hw, h755⟩ := (S 7).2 h697
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h756⟩ := (S 8).2 h755
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h756.symm.trans s0) (by decide)
  obtain ⟨w, hw, h757⟩ := (S 15).2 h756
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h757.symm.trans s0) (by decide)
  exact absurd (h757.symm.trans h696) (by decide)
  obtain ⟨w, hw, h758⟩ := (S 14).2 h755
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h759⟩ := (S 15).2 h758
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h759.symm.trans s0) (by decide)
  exact absurd (h759.symm.trans h696) (by decide)
  exact absurd (h758.symm.trans h695) (by decide)
  obtain ⟨w, hw, h760⟩ := (S 8).2 h697
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h760.symm.trans s0) (by decide)
  obtain ⟨w, hw, h761⟩ := (S 15).2 h760
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h761.symm.trans s0) (by decide)
  exact absurd (h761.symm.trans h696) (by decide)
  obtain ⟨w, hw, h762⟩ := (S 9).1 h2
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h763⟩ := (S 10).1 h762
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h764⟩ := (S 11).1 h763
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h765⟩ := (S 5).1 h764
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h766⟩ := (S 6).1 h765
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h767⟩ := (S 7).1 h766
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h768⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact absurd (h768.symm.trans h1) (by decide)
  obtain ⟨w, hw, h769⟩ := (S 2).2 h768
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h770⟩ := (S 4).2 h769
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h770.symm.trans h764) (by decide)
  exact absurd (h770.symm.trans h763) (by decide)
  exact absurd (h769.symm.trans h762) (by decide)
  obtain ⟨w, hw, h771⟩ := (S 4).2 h768
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h771.symm.trans h764) (by decide)
  exact absurd (h771.symm.trans h763) (by decide)
  exact absurd (h768.symm.trans h764) (by decide)
  exact absurd (h768.symm.trans h765) (by decide)
  exact absurd (h768.symm.trans h766) (by decide)
  exact absurd (h768.symm.trans h767) (by decide)
  obtain ⟨w, hw, h772⟩ := (S 14).1 h767
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h773⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact absurd (h773.symm.trans h1) (by decide)
  obtain ⟨w, hw, h774⟩ := (S 2).2 h773
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h775⟩ := (S 4).2 h774
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h775.symm.trans h764) (by decide)
  exact absurd (h775.symm.trans h763) (by decide)
  exact absurd (h774.symm.trans h762) (by decide)
  obtain ⟨w, hw, h776⟩ := (S 4).2 h773
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h776.symm.trans h764) (by decide)
  exact absurd (h776.symm.trans h763) (by decide)
  exact absurd (h773.symm.trans h764) (by decide)
  exact absurd (h773.symm.trans h765) (by decide)
  exact absurd (h773.symm.trans h766) (by decide)
  obtain ⟨w, hw, h777⟩ := (S 8).2 h773
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h777.symm.trans s0) (by decide)
  exact absurd (h777.symm.trans h772) (by decide)
  obtain ⟨w, hw, h778⟩ := (S 21).1 h772
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h778.symm.trans s1) (by decide)
  obtain ⟨w, hw, h779⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact absurd (h779.symm.trans h1) (by decide)
  obtain ⟨w, hw, h780⟩ := (S 2).2 h779
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h781⟩ := (S 4).2 h780
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h781.symm.trans h764) (by decide)
  exact absurd (h781.symm.trans h763) (by decide)
  exact absurd (h780.symm.trans h762) (by decide)
  obtain ⟨w, hw, h782⟩ := (S 4).2 h779
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h782.symm.trans h764) (by decide)
  exact absurd (h782.symm.trans h763) (by decide)
  exact absurd (h779.symm.trans h764) (by decide)
  exact absurd (h779.symm.trans h765) (by decide)
  exact absurd (h779.symm.trans h766) (by decide)
  obtain ⟨w, hw, h783⟩ := (S 8).2 h779
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h783.symm.trans s0) (by decide)
  obtain ⟨w, hw, h784⟩ := (S 15).2 h783
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h784.symm.trans s0) (by decide)
  exact absurd (h784.symm.trans h778) (by decide)
  obtain ⟨w, hw, h785⟩ := (S 13).1 h766
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h786⟩ := (S 14).1 h785
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h787⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact absurd (h787.symm.trans h1) (by decide)
  obtain ⟨w, hw, h788⟩ := (S 2).2 h787
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h789⟩ := (S 4).2 h788
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h789.symm.trans h764) (by decide)
  exact absurd (h789.symm.trans h763) (by decide)
  exact absurd (h788.symm.trans h762) (by decide)
  obtain ⟨w, hw, h790⟩ := (S 4).2 h787
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h790.symm.trans h764) (by decide)
  exact absurd (h790.symm.trans h763) (by decide)
  exact absurd (h787.symm.trans h764) (by decide)
  exact absurd (h787.symm.trans h765) (by decide)
  obtain ⟨w, hw, h791⟩ := (S 7).2 h787
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h792⟩ := (S 8).2 h791
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h792.symm.trans s0) (by decide)
  exact absurd (h792.symm.trans h786) (by decide)
  exact absurd (h791.symm.trans h785) (by decide)
  obtain ⟨w, hw, h793⟩ := (S 8).2 h787
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h793.symm.trans s0) (by decide)
  exact absurd (h793.symm.trans h786) (by decide)
  obtain ⟨w, hw, h794⟩ := (S 21).1 h786
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h794.symm.trans s1) (by decide)
  obtain ⟨w, hw, h795⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact absurd (h795.symm.trans h1) (by decide)
  obtain ⟨w, hw, h796⟩ := (S 2).2 h795
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h797⟩ := (S 4).2 h796
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h797.symm.trans h764) (by decide)
  exact absurd (h797.symm.trans h763) (by decide)
  exact absurd (h796.symm.trans h762) (by decide)
  obtain ⟨w, hw, h798⟩ := (S 4).2 h795
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h798.symm.trans h764) (by decide)
  exact absurd (h798.symm.trans h763) (by decide)
  exact absurd (h795.symm.trans h764) (by decide)
  exact absurd (h795.symm.trans h765) (by decide)
  obtain ⟨w, hw, h799⟩ := (S 7).2 h795
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h800⟩ := (S 8).2 h799
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h800.symm.trans s0) (by decide)
  obtain ⟨w, hw, h801⟩ := (S 15).2 h800
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h801.symm.trans s0) (by decide)
  exact absurd (h801.symm.trans h794) (by decide)
  exact absurd (h799.symm.trans h785) (by decide)
  obtain ⟨w, hw, h802⟩ := (S 8).2 h795
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h802.symm.trans s0) (by decide)
  obtain ⟨w, hw, h803⟩ := (S 15).2 h802
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h803.symm.trans s0) (by decide)
  exact absurd (h803.symm.trans h794) (by decide)
  obtain ⟨w, hw, h804⟩ := (S 19).1 h785
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h804.symm.trans s1) (by decide)
  obtain ⟨w, hw, h805⟩ := (S 20).1 h804
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h805.symm.trans s1) (by decide)
  obtain ⟨w, hw, h806⟩ := (S 21).1 h805
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h806.symm.trans s1) (by decide)
  obtain ⟨w, hw, h807⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact absurd (h807.symm.trans h1) (by decide)
  obtain ⟨w, hw, h808⟩ := (S 2).2 h807
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h809⟩ := (S 4).2 h808
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h809.symm.trans h764) (by decide)
  exact absurd (h809.symm.trans h763) (by decide)
  exact absurd (h808.symm.trans h762) (by decide)
  obtain ⟨w, hw, h810⟩ := (S 4).2 h807
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h810.symm.trans h764) (by decide)
  exact absurd (h810.symm.trans h763) (by decide)
  exact absurd (h807.symm.trans h764) (by decide)
  exact absurd (h807.symm.trans h765) (by decide)
  obtain ⟨w, hw, h811⟩ := (S 7).2 h807
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h812⟩ := (S 8).2 h811
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h812.symm.trans s0) (by decide)
  obtain ⟨w, hw, h813⟩ := (S 15).2 h812
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h813.symm.trans s0) (by decide)
  exact absurd (h813.symm.trans h806) (by decide)
  obtain ⟨w, hw, h814⟩ := (S 14).2 h811
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h815⟩ := (S 15).2 h814
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h815.symm.trans s0) (by decide)
  exact absurd (h815.symm.trans h806) (by decide)
  exact absurd (h814.symm.trans h805) (by decide)
  obtain ⟨w, hw, h816⟩ := (S 8).2 h807
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h816.symm.trans s0) (by decide)
  obtain ⟨w, hw, h817⟩ := (S 15).2 h816
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h817.symm.trans s0) (by decide)
  exact absurd (h817.symm.trans h806) (by decide)
  obtain ⟨w, hw, h818⟩ := (S 20).1 h785
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h818.symm.trans s1) (by decide)
  obtain ⟨w, hw, h819⟩ := (S 21).1 h818
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h819.symm.trans s1) (by decide)
  obtain ⟨w, hw, h820⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact absurd (h820.symm.trans h1) (by decide)
  obtain ⟨w, hw, h821⟩ := (S 2).2 h820
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h822⟩ := (S 4).2 h821
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h822.symm.trans h764) (by decide)
  exact absurd (h822.symm.trans h763) (by decide)
  exact absurd (h821.symm.trans h762) (by decide)
  obtain ⟨w, hw, h823⟩ := (S 4).2 h820
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h823.symm.trans h764) (by decide)
  exact absurd (h823.symm.trans h763) (by decide)
  exact absurd (h820.symm.trans h764) (by decide)
  exact absurd (h820.symm.trans h765) (by decide)
  obtain ⟨w, hw, h824⟩ := (S 7).2 h820
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h825⟩ := (S 8).2 h824
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h825.symm.trans s0) (by decide)
  obtain ⟨w, hw, h826⟩ := (S 15).2 h825
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h826.symm.trans s0) (by decide)
  exact absurd (h826.symm.trans h819) (by decide)
  obtain ⟨w, hw, h827⟩ := (S 14).2 h824
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h828⟩ := (S 15).2 h827
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h828.symm.trans s0) (by decide)
  exact absurd (h828.symm.trans h819) (by decide)
  exact absurd (h827.symm.trans h818) (by decide)
  obtain ⟨w, hw, h829⟩ := (S 8).2 h820
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h829.symm.trans s0) (by decide)
  obtain ⟨w, hw, h830⟩ := (S 15).2 h829
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h830.symm.trans s0) (by decide)
  exact absurd (h830.symm.trans h819) (by decide)
  obtain ⟨w, hw, h831⟩ := (S 12).1 h765
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h832⟩ := (S 13).1 h831
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h833⟩ := (S 14).1 h832
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h834⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact absurd (h834.symm.trans h1) (by decide)
  obtain ⟨w, hw, h835⟩ := (S 2).2 h834
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h836⟩ := (S 4).2 h835
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h836.symm.trans h764) (by decide)
  exact absurd (h836.symm.trans h763) (by decide)
  exact absurd (h835.symm.trans h762) (by decide)
  obtain ⟨w, hw, h837⟩ := (S 4).2 h834
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h837.symm.trans h764) (by decide)
  exact absurd (h837.symm.trans h763) (by decide)
  exact absurd (h834.symm.trans h764) (by decide)
  obtain ⟨w, hw, h838⟩ := (S 6).2 h834
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h839⟩ := (S 7).2 h838
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h840⟩ := (S 8).2 h839
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h840.symm.trans s0) (by decide)
  exact absurd (h840.symm.trans h833) (by decide)
  exact absurd (h839.symm.trans h832) (by decide)
  exact absurd (h838.symm.trans h831) (by decide)
  obtain ⟨w, hw, h841⟩ := (S 7).2 h834
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h842⟩ := (S 8).2 h841
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h842.symm.trans s0) (by decide)
  exact absurd (h842.symm.trans h833) (by decide)
  exact absurd (h841.symm.trans h832) (by decide)
  obtain ⟨w, hw, h843⟩ := (S 8).2 h834
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h843.symm.trans s0) (by decide)
  exact absurd (h843.symm.trans h833) (by decide)
  obtain ⟨w, hw, h844⟩ := (S 21).1 h833
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h844.symm.trans s1) (by decide)
  obtain ⟨w, hw, h845⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact absurd (h845.symm.trans h1) (by decide)
  obtain ⟨w, hw, h846⟩ := (S 2).2 h845
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h847⟩ := (S 4).2 h846
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h847.symm.trans h764) (by decide)
  exact absurd (h847.symm.trans h763) (by decide)
  exact absurd (h846.symm.trans h762) (by decide)
  obtain ⟨w, hw, h848⟩ := (S 4).2 h845
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h848.symm.trans h764) (by decide)
  exact absurd (h848.symm.trans h763) (by decide)
  exact absurd (h845.symm.trans h764) (by decide)
  obtain ⟨w, hw, h849⟩ := (S 6).2 h845
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h850⟩ := (S 7).2 h849
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h851⟩ := (S 8).2 h850
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h851.symm.trans s0) (by decide)
  obtain ⟨w, hw, h852⟩ := (S 15).2 h851
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h852.symm.trans s0) (by decide)
  exact absurd (h852.symm.trans h844) (by decide)
  exact absurd (h850.symm.trans h832) (by decide)
  exact absurd (h849.symm.trans h831) (by decide)
  obtain ⟨w, hw, h853⟩ := (S 7).2 h845
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h854⟩ := (S 8).2 h853
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h854.symm.trans s0) (by decide)
  obtain ⟨w, hw, h855⟩ := (S 15).2 h854
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h855.symm.trans s0) (by decide)
  exact absurd (h855.symm.trans h844) (by decide)
  exact absurd (h853.symm.trans h832) (by decide)
  obtain ⟨w, hw, h856⟩ := (S 8).2 h845
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h856.symm.trans s0) (by decide)
  obtain ⟨w, hw, h857⟩ := (S 15).2 h856
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h857.symm.trans s0) (by decide)
  exact absurd (h857.symm.trans h844) (by decide)
  obtain ⟨w, hw, h858⟩ := (S 19).1 h832
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h858.symm.trans s1) (by decide)
  obtain ⟨w, hw, h859⟩ := (S 20).1 h858
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h859.symm.trans s1) (by decide)
  obtain ⟨w, hw, h860⟩ := (S 21).1 h859
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h860.symm.trans s1) (by decide)
  obtain ⟨w, hw, h861⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact absurd (h861.symm.trans h1) (by decide)
  obtain ⟨w, hw, h862⟩ := (S 2).2 h861
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h863⟩ := (S 4).2 h862
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h863.symm.trans h764) (by decide)
  exact absurd (h863.symm.trans h763) (by decide)
  exact absurd (h862.symm.trans h762) (by decide)
  obtain ⟨w, hw, h864⟩ := (S 4).2 h861
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h864.symm.trans h764) (by decide)
  exact absurd (h864.symm.trans h763) (by decide)
  exact absurd (h861.symm.trans h764) (by decide)
  obtain ⟨w, hw, h865⟩ := (S 6).2 h861
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h866⟩ := (S 7).2 h865
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h867⟩ := (S 8).2 h866
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h867.symm.trans s0) (by decide)
  obtain ⟨w, hw, h868⟩ := (S 15).2 h867
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h868.symm.trans s0) (by decide)
  exact absurd (h868.symm.trans h860) (by decide)
  obtain ⟨w, hw, h869⟩ := (S 14).2 h866
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h870⟩ := (S 15).2 h869
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h870.symm.trans s0) (by decide)
  exact absurd (h870.symm.trans h860) (by decide)
  exact absurd (h869.symm.trans h859) (by decide)
  exact absurd (h865.symm.trans h831) (by decide)
  obtain ⟨w, hw, h871⟩ := (S 7).2 h861
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h872⟩ := (S 8).2 h871
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h872.symm.trans s0) (by decide)
  obtain ⟨w, hw, h873⟩ := (S 15).2 h872
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h873.symm.trans s0) (by decide)
  exact absurd (h873.symm.trans h860) (by decide)
  obtain ⟨w, hw, h874⟩ := (S 14).2 h871
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h875⟩ := (S 15).2 h874
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h875.symm.trans s0) (by decide)
  exact absurd (h875.symm.trans h860) (by decide)
  exact absurd (h874.symm.trans h859) (by decide)
  obtain ⟨w, hw, h876⟩ := (S 8).2 h861
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h876.symm.trans s0) (by decide)
  obtain ⟨w, hw, h877⟩ := (S 15).2 h876
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h877.symm.trans s0) (by decide)
  exact absurd (h877.symm.trans h860) (by decide)
  obtain ⟨w, hw, h878⟩ := (S 20).1 h832
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h878.symm.trans s1) (by decide)
  obtain ⟨w, hw, h879⟩ := (S 21).1 h878
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h879.symm.trans s1) (by decide)
  obtain ⟨w, hw, h880⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact absurd (h880.symm.trans h1) (by decide)
  obtain ⟨w, hw, h881⟩ := (S 2).2 h880
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h882⟩ := (S 4).2 h881
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h882.symm.trans h764) (by decide)
  exact absurd (h882.symm.trans h763) (by decide)
  exact absurd (h881.symm.trans h762) (by decide)
  obtain ⟨w, hw, h883⟩ := (S 4).2 h880
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h883.symm.trans h764) (by decide)
  exact absurd (h883.symm.trans h763) (by decide)
  exact absurd (h880.symm.trans h764) (by decide)
  obtain ⟨w, hw, h884⟩ := (S 6).2 h880
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h885⟩ := (S 7).2 h884
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h886⟩ := (S 8).2 h885
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h886.symm.trans s0) (by decide)
  obtain ⟨w, hw, h887⟩ := (S 15).2 h886
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h887.symm.trans s0) (by decide)
  exact absurd (h887.symm.trans h879) (by decide)
  obtain ⟨w, hw, h888⟩ := (S 14).2 h885
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h889⟩ := (S 15).2 h888
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h889.symm.trans s0) (by decide)
  exact absurd (h889.symm.trans h879) (by decide)
  exact absurd (h888.symm.trans h878) (by decide)
  exact absurd (h884.symm.trans h831) (by decide)
  obtain ⟨w, hw, h890⟩ := (S 7).2 h880
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h891⟩ := (S 8).2 h890
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h891.symm.trans s0) (by decide)
  obtain ⟨w, hw, h892⟩ := (S 15).2 h891
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h892.symm.trans s0) (by decide)
  exact absurd (h892.symm.trans h879) (by decide)
  obtain ⟨w, hw, h893⟩ := (S 14).2 h890
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h894⟩ := (S 15).2 h893
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h894.symm.trans s0) (by decide)
  exact absurd (h894.symm.trans h879) (by decide)
  exact absurd (h893.symm.trans h878) (by decide)
  obtain ⟨w, hw, h895⟩ := (S 8).2 h880
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h895.symm.trans s0) (by decide)
  obtain ⟨w, hw, h896⟩ := (S 15).2 h895
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h896.symm.trans s0) (by decide)
  exact absurd (h896.symm.trans h879) (by decide)
  obtain ⟨w, hw, h897⟩ := (S 19).1 h831
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h897.symm.trans s1) (by decide)
  obtain ⟨w, hw, h898⟩ := (S 20).1 h897
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h898.symm.trans s1) (by decide)
  obtain ⟨w, hw, h899⟩ := (S 21).1 h898
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h899.symm.trans s1) (by decide)
  obtain ⟨w, hw, h900⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact absurd (h900.symm.trans h1) (by decide)
  obtain ⟨w, hw, h901⟩ := (S 2).2 h900
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h902⟩ := (S 4).2 h901
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h902.symm.trans h764) (by decide)
  exact absurd (h902.symm.trans h763) (by decide)
  exact absurd (h901.symm.trans h762) (by decide)
  obtain ⟨w, hw, h903⟩ := (S 4).2 h900
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h903.symm.trans h764) (by decide)
  exact absurd (h903.symm.trans h763) (by decide)
  exact absurd (h900.symm.trans h764) (by decide)
  obtain ⟨w, hw, h904⟩ := (S 6).2 h900
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h905⟩ := (S 7).2 h904
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h906⟩ := (S 8).2 h905
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h906.symm.trans s0) (by decide)
  obtain ⟨w, hw, h907⟩ := (S 15).2 h906
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h907.symm.trans s0) (by decide)
  exact absurd (h907.symm.trans h899) (by decide)
  obtain ⟨w, hw, h908⟩ := (S 14).2 h905
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h909⟩ := (S 15).2 h908
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h909.symm.trans s0) (by decide)
  exact absurd (h909.symm.trans h899) (by decide)
  exact absurd (h908.symm.trans h898) (by decide)
  obtain ⟨w, hw, h910⟩ := (S 13).2 h904
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h911⟩ := (S 14).2 h910
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h912⟩ := (S 15).2 h911
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h912.symm.trans s0) (by decide)
  exact absurd (h912.symm.trans h899) (by decide)
  exact absurd (h911.symm.trans h898) (by decide)
  exact absurd (h910.symm.trans h831) (by decide)
  exact absurd (h910.symm.trans h897) (by decide)
  obtain ⟨w, hw, h913⟩ := (S 7).2 h900
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h914⟩ := (S 8).2 h913
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h914.symm.trans s0) (by decide)
  obtain ⟨w, hw, h915⟩ := (S 15).2 h914
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h915.symm.trans s0) (by decide)
  exact absurd (h915.symm.trans h899) (by decide)
  obtain ⟨w, hw, h916⟩ := (S 14).2 h913
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h917⟩ := (S 15).2 h916
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h917.symm.trans s0) (by decide)
  exact absurd (h917.symm.trans h899) (by decide)
  exact absurd (h916.symm.trans h898) (by decide)
  obtain ⟨w, hw, h918⟩ := (S 8).2 h900
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h918.symm.trans s0) (by decide)
  obtain ⟨w, hw, h919⟩ := (S 15).2 h918
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h919.symm.trans s0) (by decide)
  exact absurd (h919.symm.trans h899) (by decide)
  obtain ⟨w, hw, h920⟩ := (S 12).1 h764
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h921⟩ := (S 13).1 h920
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h922⟩ := (S 14).1 h921
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h923⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact absurd (h923.symm.trans h1) (by decide)
  obtain ⟨w, hw, h924⟩ := (S 2).2 h923
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h925⟩ := (S 4).2 h924
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h926⟩ := (S 5).2 h925
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h927⟩ := (S 6).2 h926
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h928⟩ := (S 7).2 h927
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h929⟩ := (S 8).2 h928
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h929.symm.trans s0) (by decide)
  exact absurd (h929.symm.trans h922) (by decide)
  exact absurd (h928.symm.trans h921) (by decide)
  exact absurd (h927.symm.trans h920) (by decide)
  exact absurd (h926.symm.trans h764) (by decide)
  exact absurd (h925.symm.trans h763) (by decide)
  exact absurd (h924.symm.trans h762) (by decide)
  obtain ⟨w, hw, h930⟩ := (S 4).2 h923
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h931⟩ := (S 5).2 h930
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h932⟩ := (S 6).2 h931
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h933⟩ := (S 7).2 h932
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h934⟩ := (S 8).2 h933
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h934.symm.trans s0) (by decide)
  exact absurd (h934.symm.trans h922) (by decide)
  exact absurd (h933.symm.trans h921) (by decide)
  exact absurd (h932.symm.trans h920) (by decide)
  exact absurd (h931.symm.trans h764) (by decide)
  exact absurd (h930.symm.trans h763) (by decide)
  obtain ⟨w, hw, h935⟩ := (S 5).2 h923
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h936⟩ := (S 6).2 h935
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h937⟩ := (S 7).2 h936
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h938⟩ := (S 8).2 h937
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h938.symm.trans s0) (by decide)
  exact absurd (h938.symm.trans h922) (by decide)
  exact absurd (h937.symm.trans h921) (by decide)
  exact absurd (h936.symm.trans h920) (by decide)
  exact absurd (h935.symm.trans h764) (by decide)
  obtain ⟨w, hw, h939⟩ := (S 6).2 h923
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h940⟩ := (S 7).2 h939
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h941⟩ := (S 8).2 h940
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h941.symm.trans s0) (by decide)
  exact absurd (h941.symm.trans h922) (by decide)
  exact absurd (h940.symm.trans h921) (by decide)
  exact absurd (h939.symm.trans h920) (by decide)
  obtain ⟨w, hw, h942⟩ := (S 7).2 h923
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h943⟩ := (S 8).2 h942
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h943.symm.trans s0) (by decide)
  exact absurd (h943.symm.trans h922) (by decide)
  exact absurd (h942.symm.trans h921) (by decide)
  obtain ⟨w, hw, h944⟩ := (S 8).2 h923
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h944.symm.trans s0) (by decide)
  exact absurd (h944.symm.trans h922) (by decide)
  obtain ⟨w, hw, h945⟩ := (S 21).1 h922
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h945.symm.trans s1) (by decide)
  obtain ⟨w, hw, h946⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact absurd (h946.symm.trans h1) (by decide)
  obtain ⟨w, hw, h947⟩ := (S 2).2 h946
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h948⟩ := (S 4).2 h947
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h949⟩ := (S 5).2 h948
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h950⟩ := (S 6).2 h949
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h951⟩ := (S 7).2 h950
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h952⟩ := (S 8).2 h951
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h952.symm.trans s0) (by decide)
  obtain ⟨w, hw, h953⟩ := (S 15).2 h952
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h953.symm.trans s0) (by decide)
  exact absurd (h953.symm.trans h945) (by decide)
  exact absurd (h951.symm.trans h921) (by decide)
  exact absurd (h950.symm.trans h920) (by decide)
  exact absurd (h949.symm.trans h764) (by decide)
  exact absurd (h948.symm.trans h763) (by decide)
  exact absurd (h947.symm.trans h762) (by decide)
  obtain ⟨w, hw, h954⟩ := (S 4).2 h946
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h955⟩ := (S 5).2 h954
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h956⟩ := (S 6).2 h955
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h957⟩ := (S 7).2 h956
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h958⟩ := (S 8).2 h957
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h958.symm.trans s0) (by decide)
  obtain ⟨w, hw, h959⟩ := (S 15).2 h958
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h959.symm.trans s0) (by decide)
  exact absurd (h959.symm.trans h945) (by decide)
  exact absurd (h957.symm.trans h921) (by decide)
  exact absurd (h956.symm.trans h920) (by decide)
  exact absurd (h955.symm.trans h764) (by decide)
  exact absurd (h954.symm.trans h763) (by decide)
  obtain ⟨w, hw, h960⟩ := (S 5).2 h946
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h961⟩ := (S 6).2 h960
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h962⟩ := (S 7).2 h961
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h963⟩ := (S 8).2 h962
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h963.symm.trans s0) (by decide)
  obtain ⟨w, hw, h964⟩ := (S 15).2 h963
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h964.symm.trans s0) (by decide)
  exact absurd (h964.symm.trans h945) (by decide)
  exact absurd (h962.symm.trans h921) (by decide)
  exact absurd (h961.symm.trans h920) (by decide)
  exact absurd (h960.symm.trans h764) (by decide)
  obtain ⟨w, hw, h965⟩ := (S 6).2 h946
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h966⟩ := (S 7).2 h965
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h967⟩ := (S 8).2 h966
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h967.symm.trans s0) (by decide)
  obtain ⟨w, hw, h968⟩ := (S 15).2 h967
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h968.symm.trans s0) (by decide)
  exact absurd (h968.symm.trans h945) (by decide)
  exact absurd (h966.symm.trans h921) (by decide)
  exact absurd (h965.symm.trans h920) (by decide)
  obtain ⟨w, hw, h969⟩ := (S 7).2 h946
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h970⟩ := (S 8).2 h969
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h970.symm.trans s0) (by decide)
  obtain ⟨w, hw, h971⟩ := (S 15).2 h970
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h971.symm.trans s0) (by decide)
  exact absurd (h971.symm.trans h945) (by decide)
  exact absurd (h969.symm.trans h921) (by decide)
  obtain ⟨w, hw, h972⟩ := (S 8).2 h946
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h972.symm.trans s0) (by decide)
  obtain ⟨w, hw, h973⟩ := (S 15).2 h972
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h973.symm.trans s0) (by decide)
  exact absurd (h973.symm.trans h945) (by decide)
  obtain ⟨w, hw, h974⟩ := (S 19).1 h921
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h974.symm.trans s1) (by decide)
  obtain ⟨w, hw, h975⟩ := (S 20).1 h974
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h975.symm.trans s1) (by decide)
  obtain ⟨w, hw, h976⟩ := (S 21).1 h975
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h976.symm.trans s1) (by decide)
  obtain ⟨w, hw, h977⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact absurd (h977.symm.trans h1) (by decide)
  obtain ⟨w, hw, h978⟩ := (S 2).2 h977
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h979⟩ := (S 4).2 h978
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h980⟩ := (S 5).2 h979
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h981⟩ := (S 6).2 h980
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h982⟩ := (S 7).2 h981
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h983⟩ := (S 8).2 h982
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h983.symm.trans s0) (by decide)
  obtain ⟨w, hw, h984⟩ := (S 15).2 h983
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h984.symm.trans s0) (by decide)
  exact absurd (h984.symm.trans h976) (by decide)
  obtain ⟨w, hw, h985⟩ := (S 14).2 h982
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h986⟩ := (S 15).2 h985
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h986.symm.trans s0) (by decide)
  exact absurd (h986.symm.trans h976) (by decide)
  exact absurd (h985.symm.trans h975) (by decide)
  exact absurd (h981.symm.trans h920) (by decide)
  exact absurd (h980.symm.trans h764) (by decide)
  exact absurd (h979.symm.trans h763) (by decide)
  exact absurd (h978.symm.trans h762) (by decide)
  obtain ⟨w, hw, h987⟩ := (S 4).2 h977
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h988⟩ := (S 5).2 h987
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h989⟩ := (S 6).2 h988
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h990⟩ := (S 7).2 h989
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h991⟩ := (S 8).2 h990
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h991.symm.trans s0) (by decide)
  obtain ⟨w, hw, h992⟩ := (S 15).2 h991
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h992.symm.trans s0) (by decide)
  exact absurd (h992.symm.trans h976) (by decide)
  obtain ⟨w, hw, h993⟩ := (S 14).2 h990
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h994⟩ := (S 15).2 h993
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h994.symm.trans s0) (by decide)
  exact absurd (h994.symm.trans h976) (by decide)
  exact absurd (h993.symm.trans h975) (by decide)
  exact absurd (h989.symm.trans h920) (by decide)
  exact absurd (h988.symm.trans h764) (by decide)
  exact absurd (h987.symm.trans h763) (by decide)
  obtain ⟨w, hw, h995⟩ := (S 5).2 h977
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h996⟩ := (S 6).2 h995
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h997⟩ := (S 7).2 h996
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h998⟩ := (S 8).2 h997
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h998.symm.trans s0) (by decide)
  obtain ⟨w, hw, h999⟩ := (S 15).2 h998
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h999.symm.trans s0) (by decide)
  exact absurd (h999.symm.trans h976) (by decide)
  obtain ⟨w, hw, h1000⟩ := (S 14).2 h997
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1001⟩ := (S 15).2 h1000
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1001.symm.trans s0) (by decide)
  exact absurd (h1001.symm.trans h976) (by decide)
  exact absurd (h1000.symm.trans h975) (by decide)
  exact absurd (h996.symm.trans h920) (by decide)
  exact absurd (h995.symm.trans h764) (by decide)
  obtain ⟨w, hw, h1002⟩ := (S 6).2 h977
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1003⟩ := (S 7).2 h1002
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1004⟩ := (S 8).2 h1003
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1004.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1005⟩ := (S 15).2 h1004
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1005.symm.trans s0) (by decide)
  exact absurd (h1005.symm.trans h976) (by decide)
  obtain ⟨w, hw, h1006⟩ := (S 14).2 h1003
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1007⟩ := (S 15).2 h1006
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1007.symm.trans s0) (by decide)
  exact absurd (h1007.symm.trans h976) (by decide)
  exact absurd (h1006.symm.trans h975) (by decide)
  exact absurd (h1002.symm.trans h920) (by decide)
  obtain ⟨w, hw, h1008⟩ := (S 7).2 h977
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1009⟩ := (S 8).2 h1008
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1009.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1010⟩ := (S 15).2 h1009
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1010.symm.trans s0) (by decide)
  exact absurd (h1010.symm.trans h976) (by decide)
  obtain ⟨w, hw, h1011⟩ := (S 14).2 h1008
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1012⟩ := (S 15).2 h1011
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1012.symm.trans s0) (by decide)
  exact absurd (h1012.symm.trans h976) (by decide)
  exact absurd (h1011.symm.trans h975) (by decide)
  obtain ⟨w, hw, h1013⟩ := (S 8).2 h977
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1013.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1014⟩ := (S 15).2 h1013
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1014.symm.trans s0) (by decide)
  exact absurd (h1014.symm.trans h976) (by decide)
  obtain ⟨w, hw, h1015⟩ := (S 20).1 h921
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1015.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1016⟩ := (S 21).1 h1015
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1016.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1017⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact absurd (h1017.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1018⟩ := (S 2).2 h1017
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1019⟩ := (S 4).2 h1018
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1020⟩ := (S 5).2 h1019
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1021⟩ := (S 6).2 h1020
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1022⟩ := (S 7).2 h1021
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1023⟩ := (S 8).2 h1022
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1023.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1024⟩ := (S 15).2 h1023
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1024.symm.trans s0) (by decide)
  exact absurd (h1024.symm.trans h1016) (by decide)
  obtain ⟨w, hw, h1025⟩ := (S 14).2 h1022
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1026⟩ := (S 15).2 h1025
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1026.symm.trans s0) (by decide)
  exact absurd (h1026.symm.trans h1016) (by decide)
  exact absurd (h1025.symm.trans h1015) (by decide)
  exact absurd (h1021.symm.trans h920) (by decide)
  exact absurd (h1020.symm.trans h764) (by decide)
  exact absurd (h1019.symm.trans h763) (by decide)
  exact absurd (h1018.symm.trans h762) (by decide)
  obtain ⟨w, hw, h1027⟩ := (S 4).2 h1017
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1028⟩ := (S 5).2 h1027
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1029⟩ := (S 6).2 h1028
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1030⟩ := (S 7).2 h1029
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1031⟩ := (S 8).2 h1030
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1031.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1032⟩ := (S 15).2 h1031
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1032.symm.trans s0) (by decide)
  exact absurd (h1032.symm.trans h1016) (by decide)
  obtain ⟨w, hw, h1033⟩ := (S 14).2 h1030
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1034⟩ := (S 15).2 h1033
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1034.symm.trans s0) (by decide)
  exact absurd (h1034.symm.trans h1016) (by decide)
  exact absurd (h1033.symm.trans h1015) (by decide)
  exact absurd (h1029.symm.trans h920) (by decide)
  exact absurd (h1028.symm.trans h764) (by decide)
  exact absurd (h1027.symm.trans h763) (by decide)
  obtain ⟨w, hw, h1035⟩ := (S 5).2 h1017
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1036⟩ := (S 6).2 h1035
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1037⟩ := (S 7).2 h1036
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1038⟩ := (S 8).2 h1037
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1038.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1039⟩ := (S 15).2 h1038
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1039.symm.trans s0) (by decide)
  exact absurd (h1039.symm.trans h1016) (by decide)
  obtain ⟨w, hw, h1040⟩ := (S 14).2 h1037
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1041⟩ := (S 15).2 h1040
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1041.symm.trans s0) (by decide)
  exact absurd (h1041.symm.trans h1016) (by decide)
  exact absurd (h1040.symm.trans h1015) (by decide)
  exact absurd (h1036.symm.trans h920) (by decide)
  exact absurd (h1035.symm.trans h764) (by decide)
  obtain ⟨w, hw, h1042⟩ := (S 6).2 h1017
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1043⟩ := (S 7).2 h1042
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1044⟩ := (S 8).2 h1043
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1044.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1045⟩ := (S 15).2 h1044
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1045.symm.trans s0) (by decide)
  exact absurd (h1045.symm.trans h1016) (by decide)
  obtain ⟨w, hw, h1046⟩ := (S 14).2 h1043
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1047⟩ := (S 15).2 h1046
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1047.symm.trans s0) (by decide)
  exact absurd (h1047.symm.trans h1016) (by decide)
  exact absurd (h1046.symm.trans h1015) (by decide)
  exact absurd (h1042.symm.trans h920) (by decide)
  obtain ⟨w, hw, h1048⟩ := (S 7).2 h1017
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1049⟩ := (S 8).2 h1048
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1049.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1050⟩ := (S 15).2 h1049
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1050.symm.trans s0) (by decide)
  exact absurd (h1050.symm.trans h1016) (by decide)
  obtain ⟨w, hw, h1051⟩ := (S 14).2 h1048
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1052⟩ := (S 15).2 h1051
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1052.symm.trans s0) (by decide)
  exact absurd (h1052.symm.trans h1016) (by decide)
  exact absurd (h1051.symm.trans h1015) (by decide)
  obtain ⟨w, hw, h1053⟩ := (S 8).2 h1017
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1053.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1054⟩ := (S 15).2 h1053
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1054.symm.trans s0) (by decide)
  exact absurd (h1054.symm.trans h1016) (by decide)
  obtain ⟨w, hw, h1055⟩ := (S 19).1 h920
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1055.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1056⟩ := (S 20).1 h1055
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1056.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1057⟩ := (S 21).1 h1056
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1057.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1058⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact absurd (h1058.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1059⟩ := (S 2).2 h1058
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1060⟩ := (S 4).2 h1059
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1061⟩ := (S 5).2 h1060
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1062⟩ := (S 6).2 h1061
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1063⟩ := (S 7).2 h1062
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1064⟩ := (S 8).2 h1063
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1064.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1065⟩ := (S 15).2 h1064
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1065.symm.trans s0) (by decide)
  exact absurd (h1065.symm.trans h1057) (by decide)
  obtain ⟨w, hw, h1066⟩ := (S 14).2 h1063
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1067⟩ := (S 15).2 h1066
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1067.symm.trans s0) (by decide)
  exact absurd (h1067.symm.trans h1057) (by decide)
  exact absurd (h1066.symm.trans h1056) (by decide)
  obtain ⟨w, hw, h1068⟩ := (S 13).2 h1062
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1069⟩ := (S 14).2 h1068
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1070⟩ := (S 15).2 h1069
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1070.symm.trans s0) (by decide)
  exact absurd (h1070.symm.trans h1057) (by decide)
  exact absurd (h1069.symm.trans h1056) (by decide)
  exact absurd (h1068.symm.trans h920) (by decide)
  exact absurd (h1068.symm.trans h1055) (by decide)
  exact absurd (h1061.symm.trans h764) (by decide)
  exact absurd (h1060.symm.trans h763) (by decide)
  exact absurd (h1059.symm.trans h762) (by decide)
  obtain ⟨w, hw, h1071⟩ := (S 4).2 h1058
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1072⟩ := (S 5).2 h1071
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1073⟩ := (S 6).2 h1072
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1074⟩ := (S 7).2 h1073
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1075⟩ := (S 8).2 h1074
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1075.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1076⟩ := (S 15).2 h1075
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1076.symm.trans s0) (by decide)
  exact absurd (h1076.symm.trans h1057) (by decide)
  obtain ⟨w, hw, h1077⟩ := (S 14).2 h1074
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1078⟩ := (S 15).2 h1077
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1078.symm.trans s0) (by decide)
  exact absurd (h1078.symm.trans h1057) (by decide)
  exact absurd (h1077.symm.trans h1056) (by decide)
  obtain ⟨w, hw, h1079⟩ := (S 13).2 h1073
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1080⟩ := (S 14).2 h1079
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1081⟩ := (S 15).2 h1080
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1081.symm.trans s0) (by decide)
  exact absurd (h1081.symm.trans h1057) (by decide)
  exact absurd (h1080.symm.trans h1056) (by decide)
  exact absurd (h1079.symm.trans h920) (by decide)
  exact absurd (h1079.symm.trans h1055) (by decide)
  exact absurd (h1072.symm.trans h764) (by decide)
  exact absurd (h1071.symm.trans h763) (by decide)
  obtain ⟨w, hw, h1082⟩ := (S 5).2 h1058
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1083⟩ := (S 6).2 h1082
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1084⟩ := (S 7).2 h1083
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1085⟩ := (S 8).2 h1084
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1085.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1086⟩ := (S 15).2 h1085
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1086.symm.trans s0) (by decide)
  exact absurd (h1086.symm.trans h1057) (by decide)
  obtain ⟨w, hw, h1087⟩ := (S 14).2 h1084
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1088⟩ := (S 15).2 h1087
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1088.symm.trans s0) (by decide)
  exact absurd (h1088.symm.trans h1057) (by decide)
  exact absurd (h1087.symm.trans h1056) (by decide)
  obtain ⟨w, hw, h1089⟩ := (S 13).2 h1083
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1090⟩ := (S 14).2 h1089
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1091⟩ := (S 15).2 h1090
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1091.symm.trans s0) (by decide)
  exact absurd (h1091.symm.trans h1057) (by decide)
  exact absurd (h1090.symm.trans h1056) (by decide)
  exact absurd (h1089.symm.trans h920) (by decide)
  exact absurd (h1089.symm.trans h1055) (by decide)
  exact absurd (h1082.symm.trans h764) (by decide)
  obtain ⟨w, hw, h1092⟩ := (S 6).2 h1058
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1093⟩ := (S 7).2 h1092
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1094⟩ := (S 8).2 h1093
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1094.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1095⟩ := (S 15).2 h1094
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1095.symm.trans s0) (by decide)
  exact absurd (h1095.symm.trans h1057) (by decide)
  obtain ⟨w, hw, h1096⟩ := (S 14).2 h1093
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1097⟩ := (S 15).2 h1096
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1097.symm.trans s0) (by decide)
  exact absurd (h1097.symm.trans h1057) (by decide)
  exact absurd (h1096.symm.trans h1056) (by decide)
  obtain ⟨w, hw, h1098⟩ := (S 13).2 h1092
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1099⟩ := (S 14).2 h1098
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1100⟩ := (S 15).2 h1099
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1100.symm.trans s0) (by decide)
  exact absurd (h1100.symm.trans h1057) (by decide)
  exact absurd (h1099.symm.trans h1056) (by decide)
  exact absurd (h1098.symm.trans h920) (by decide)
  exact absurd (h1098.symm.trans h1055) (by decide)
  obtain ⟨w, hw, h1101⟩ := (S 7).2 h1058
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1102⟩ := (S 8).2 h1101
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1102.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1103⟩ := (S 15).2 h1102
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1103.symm.trans s0) (by decide)
  exact absurd (h1103.symm.trans h1057) (by decide)
  obtain ⟨w, hw, h1104⟩ := (S 14).2 h1101
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1105⟩ := (S 15).2 h1104
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1105.symm.trans s0) (by decide)
  exact absurd (h1105.symm.trans h1057) (by decide)
  exact absurd (h1104.symm.trans h1056) (by decide)
  obtain ⟨w, hw, h1106⟩ := (S 8).2 h1058
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1106.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1107⟩ := (S 15).2 h1106
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1107.symm.trans s0) (by decide)
  exact absurd (h1107.symm.trans h1057) (by decide)
  obtain ⟨w, hw, h1108⟩ := (S 18).1 h764
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1108.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1109⟩ := (S 19).1 h1108
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1109.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1110⟩ := (S 20).1 h1109
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1110.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1111⟩ := (S 21).1 h1110
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1111.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1112⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact absurd (h1112.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1113⟩ := (S 2).2 h1112
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1114⟩ := (S 4).2 h1113
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1115⟩ := (S 5).2 h1114
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1116⟩ := (S 6).2 h1115
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1117⟩ := (S 7).2 h1116
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1118⟩ := (S 8).2 h1117
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1118.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1119⟩ := (S 15).2 h1118
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1119.symm.trans s0) (by decide)
  exact absurd (h1119.symm.trans h1111) (by decide)
  obtain ⟨w, hw, h1120⟩ := (S 14).2 h1117
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1121⟩ := (S 15).2 h1120
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1121.symm.trans s0) (by decide)
  exact absurd (h1121.symm.trans h1111) (by decide)
  exact absurd (h1120.symm.trans h1110) (by decide)
  obtain ⟨w, hw, h1122⟩ := (S 13).2 h1116
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1123⟩ := (S 14).2 h1122
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1124⟩ := (S 15).2 h1123
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1124.symm.trans s0) (by decide)
  exact absurd (h1124.symm.trans h1111) (by decide)
  exact absurd (h1123.symm.trans h1110) (by decide)
  exact absurd (h1122.symm.trans h1108) (by decide)
  exact absurd (h1122.symm.trans h1109) (by decide)
  obtain ⟨w, hw, h1125⟩ := (S 12).2 h1115
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1126⟩ := (S 13).2 h1125
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1127⟩ := (S 14).2 h1126
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1128⟩ := (S 15).2 h1127
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1128.symm.trans s0) (by decide)
  exact absurd (h1128.symm.trans h1111) (by decide)
  exact absurd (h1127.symm.trans h1110) (by decide)
  exact absurd (h1126.symm.trans h1108) (by decide)
  exact absurd (h1126.symm.trans h1109) (by decide)
  exact absurd (h1125.symm.trans h1108) (by decide)
  exact absurd (h1114.symm.trans h763) (by decide)
  exact absurd (h1113.symm.trans h762) (by decide)
  obtain ⟨w, hw, h1129⟩ := (S 4).2 h1112
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1130⟩ := (S 5).2 h1129
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1131⟩ := (S 6).2 h1130
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1132⟩ := (S 7).2 h1131
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1133⟩ := (S 8).2 h1132
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1133.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1134⟩ := (S 15).2 h1133
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1134.symm.trans s0) (by decide)
  exact absurd (h1134.symm.trans h1111) (by decide)
  obtain ⟨w, hw, h1135⟩ := (S 14).2 h1132
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1136⟩ := (S 15).2 h1135
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1136.symm.trans s0) (by decide)
  exact absurd (h1136.symm.trans h1111) (by decide)
  exact absurd (h1135.symm.trans h1110) (by decide)
  obtain ⟨w, hw, h1137⟩ := (S 13).2 h1131
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1138⟩ := (S 14).2 h1137
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1139⟩ := (S 15).2 h1138
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1139.symm.trans s0) (by decide)
  exact absurd (h1139.symm.trans h1111) (by decide)
  exact absurd (h1138.symm.trans h1110) (by decide)
  exact absurd (h1137.symm.trans h1108) (by decide)
  exact absurd (h1137.symm.trans h1109) (by decide)
  obtain ⟨w, hw, h1140⟩ := (S 12).2 h1130
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1141⟩ := (S 13).2 h1140
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1142⟩ := (S 14).2 h1141
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1143⟩ := (S 15).2 h1142
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1143.symm.trans s0) (by decide)
  exact absurd (h1143.symm.trans h1111) (by decide)
  exact absurd (h1142.symm.trans h1110) (by decide)
  exact absurd (h1141.symm.trans h1108) (by decide)
  exact absurd (h1141.symm.trans h1109) (by decide)
  exact absurd (h1140.symm.trans h1108) (by decide)
  exact absurd (h1129.symm.trans h763) (by decide)
  obtain ⟨w, hw, h1144⟩ := (S 5).2 h1112
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1145⟩ := (S 6).2 h1144
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1146⟩ := (S 7).2 h1145
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1147⟩ := (S 8).2 h1146
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1147.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1148⟩ := (S 15).2 h1147
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1148.symm.trans s0) (by decide)
  exact absurd (h1148.symm.trans h1111) (by decide)
  obtain ⟨w, hw, h1149⟩ := (S 14).2 h1146
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1150⟩ := (S 15).2 h1149
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1150.symm.trans s0) (by decide)
  exact absurd (h1150.symm.trans h1111) (by decide)
  exact absurd (h1149.symm.trans h1110) (by decide)
  obtain ⟨w, hw, h1151⟩ := (S 13).2 h1145
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1152⟩ := (S 14).2 h1151
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1153⟩ := (S 15).2 h1152
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1153.symm.trans s0) (by decide)
  exact absurd (h1153.symm.trans h1111) (by decide)
  exact absurd (h1152.symm.trans h1110) (by decide)
  exact absurd (h1151.symm.trans h1108) (by decide)
  exact absurd (h1151.symm.trans h1109) (by decide)
  obtain ⟨w, hw, h1154⟩ := (S 12).2 h1144
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1155⟩ := (S 13).2 h1154
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1156⟩ := (S 14).2 h1155
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1157⟩ := (S 15).2 h1156
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1157.symm.trans s0) (by decide)
  exact absurd (h1157.symm.trans h1111) (by decide)
  exact absurd (h1156.symm.trans h1110) (by decide)
  exact absurd (h1155.symm.trans h1108) (by decide)
  exact absurd (h1155.symm.trans h1109) (by decide)
  exact absurd (h1154.symm.trans h1108) (by decide)
  obtain ⟨w, hw, h1158⟩ := (S 6).2 h1112
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1159⟩ := (S 7).2 h1158
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1160⟩ := (S 8).2 h1159
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1160.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1161⟩ := (S 15).2 h1160
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1161.symm.trans s0) (by decide)
  exact absurd (h1161.symm.trans h1111) (by decide)
  obtain ⟨w, hw, h1162⟩ := (S 14).2 h1159
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1163⟩ := (S 15).2 h1162
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1163.symm.trans s0) (by decide)
  exact absurd (h1163.symm.trans h1111) (by decide)
  exact absurd (h1162.symm.trans h1110) (by decide)
  obtain ⟨w, hw, h1164⟩ := (S 13).2 h1158
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1165⟩ := (S 14).2 h1164
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1166⟩ := (S 15).2 h1165
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1166.symm.trans s0) (by decide)
  exact absurd (h1166.symm.trans h1111) (by decide)
  exact absurd (h1165.symm.trans h1110) (by decide)
  exact absurd (h1164.symm.trans h1108) (by decide)
  exact absurd (h1164.symm.trans h1109) (by decide)
  obtain ⟨w, hw, h1167⟩ := (S 7).2 h1112
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1168⟩ := (S 8).2 h1167
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1168.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1169⟩ := (S 15).2 h1168
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1169.symm.trans s0) (by decide)
  exact absurd (h1169.symm.trans h1111) (by decide)
  obtain ⟨w, hw, h1170⟩ := (S 14).2 h1167
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1171⟩ := (S 15).2 h1170
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1171.symm.trans s0) (by decide)
  exact absurd (h1171.symm.trans h1111) (by decide)
  exact absurd (h1170.symm.trans h1110) (by decide)
  obtain ⟨w, hw, h1172⟩ := (S 8).2 h1112
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1172.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1173⟩ := (S 15).2 h1172
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1173.symm.trans s0) (by decide)
  exact absurd (h1173.symm.trans h1111) (by decide)
  obtain ⟨w, hw, h1174⟩ := (S 17).1 h763
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1174.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1175⟩ := (S 18).1 h1174
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1175.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1176⟩ := (S 19).1 h1175
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1176.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1177⟩ := (S 20).1 h1176
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1177.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1178⟩ := (S 21).1 h1177
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1178.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1179⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact absurd (h1179.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1180⟩ := (S 2).2 h1179
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1181⟩ := (S 4).2 h1180
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1182⟩ := (S 5).2 h1181
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1183⟩ := (S 6).2 h1182
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1184⟩ := (S 7).2 h1183
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1185⟩ := (S 8).2 h1184
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1185.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1186⟩ := (S 15).2 h1185
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1186.symm.trans s0) (by decide)
  exact absurd (h1186.symm.trans h1178) (by decide)
  obtain ⟨w, hw, h1187⟩ := (S 14).2 h1184
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1188⟩ := (S 15).2 h1187
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1188.symm.trans s0) (by decide)
  exact absurd (h1188.symm.trans h1178) (by decide)
  exact absurd (h1187.symm.trans h1177) (by decide)
  obtain ⟨w, hw, h1189⟩ := (S 13).2 h1183
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1190⟩ := (S 14).2 h1189
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1191⟩ := (S 15).2 h1190
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1191.symm.trans s0) (by decide)
  exact absurd (h1191.symm.trans h1178) (by decide)
  exact absurd (h1190.symm.trans h1177) (by decide)
  exact absurd (h1189.symm.trans h1175) (by decide)
  exact absurd (h1189.symm.trans h1176) (by decide)
  obtain ⟨w, hw, h1192⟩ := (S 12).2 h1182
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1193⟩ := (S 13).2 h1192
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1194⟩ := (S 14).2 h1193
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1195⟩ := (S 15).2 h1194
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1195.symm.trans s0) (by decide)
  exact absurd (h1195.symm.trans h1178) (by decide)
  exact absurd (h1194.symm.trans h1177) (by decide)
  exact absurd (h1193.symm.trans h1175) (by decide)
  exact absurd (h1193.symm.trans h1176) (by decide)
  exact absurd (h1192.symm.trans h1175) (by decide)
  obtain ⟨w, hw, h1196⟩ := (S 11).2 h1181
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1197⟩ := (S 5).2 h1196
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1198⟩ := (S 6).2 h1197
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1199⟩ := (S 7).2 h1198
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1200⟩ := (S 8).2 h1199
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1200.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1201⟩ := (S 15).2 h1200
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1201.symm.trans s0) (by decide)
  exact absurd (h1201.symm.trans h1178) (by decide)
  obtain ⟨w, hw, h1202⟩ := (S 14).2 h1199
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1203⟩ := (S 15).2 h1202
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1203.symm.trans s0) (by decide)
  exact absurd (h1203.symm.trans h1178) (by decide)
  exact absurd (h1202.symm.trans h1177) (by decide)
  obtain ⟨w, hw, h1204⟩ := (S 13).2 h1198
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1205⟩ := (S 14).2 h1204
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1206⟩ := (S 15).2 h1205
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1206.symm.trans s0) (by decide)
  exact absurd (h1206.symm.trans h1178) (by decide)
  exact absurd (h1205.symm.trans h1177) (by decide)
  exact absurd (h1204.symm.trans h1175) (by decide)
  exact absurd (h1204.symm.trans h1176) (by decide)
  obtain ⟨w, hw, h1207⟩ := (S 12).2 h1197
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1208⟩ := (S 13).2 h1207
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1209⟩ := (S 14).2 h1208
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1210⟩ := (S 15).2 h1209
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1210.symm.trans s0) (by decide)
  exact absurd (h1210.symm.trans h1178) (by decide)
  exact absurd (h1209.symm.trans h1177) (by decide)
  exact absurd (h1208.symm.trans h1175) (by decide)
  exact absurd (h1208.symm.trans h1176) (by decide)
  exact absurd (h1207.symm.trans h1175) (by decide)
  obtain ⟨w, hw, h1211⟩ := (S 12).2 h1196
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1212⟩ := (S 13).2 h1211
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1213⟩ := (S 14).2 h1212
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1214⟩ := (S 15).2 h1213
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1214.symm.trans s0) (by decide)
  exact absurd (h1214.symm.trans h1178) (by decide)
  exact absurd (h1213.symm.trans h1177) (by decide)
  exact absurd (h1212.symm.trans h1175) (by decide)
  exact absurd (h1212.symm.trans h1176) (by decide)
  exact absurd (h1211.symm.trans h1175) (by decide)
  exact absurd (h1196.symm.trans h1174) (by decide)
  exact absurd (h1180.symm.trans h762) (by decide)
  obtain ⟨w, hw, h1215⟩ := (S 4).2 h1179
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1216⟩ := (S 5).2 h1215
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1217⟩ := (S 6).2 h1216
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1218⟩ := (S 7).2 h1217
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1219⟩ := (S 8).2 h1218
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1219.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1220⟩ := (S 15).2 h1219
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1220.symm.trans s0) (by decide)
  exact absurd (h1220.symm.trans h1178) (by decide)
  obtain ⟨w, hw, h1221⟩ := (S 14).2 h1218
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1222⟩ := (S 15).2 h1221
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1222.symm.trans s0) (by decide)
  exact absurd (h1222.symm.trans h1178) (by decide)
  exact absurd (h1221.symm.trans h1177) (by decide)
  obtain ⟨w, hw, h1223⟩ := (S 13).2 h1217
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1224⟩ := (S 14).2 h1223
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1225⟩ := (S 15).2 h1224
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1225.symm.trans s0) (by decide)
  exact absurd (h1225.symm.trans h1178) (by decide)
  exact absurd (h1224.symm.trans h1177) (by decide)
  exact absurd (h1223.symm.trans h1175) (by decide)
  exact absurd (h1223.symm.trans h1176) (by decide)
  obtain ⟨w, hw, h1226⟩ := (S 12).2 h1216
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1227⟩ := (S 13).2 h1226
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1228⟩ := (S 14).2 h1227
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1229⟩ := (S 15).2 h1228
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1229.symm.trans s0) (by decide)
  exact absurd (h1229.symm.trans h1178) (by decide)
  exact absurd (h1228.symm.trans h1177) (by decide)
  exact absurd (h1227.symm.trans h1175) (by decide)
  exact absurd (h1227.symm.trans h1176) (by decide)
  exact absurd (h1226.symm.trans h1175) (by decide)
  obtain ⟨w, hw, h1230⟩ := (S 11).2 h1215
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1231⟩ := (S 5).2 h1230
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1232⟩ := (S 6).2 h1231
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1233⟩ := (S 7).2 h1232
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1234⟩ := (S 8).2 h1233
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1234.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1235⟩ := (S 15).2 h1234
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1235.symm.trans s0) (by decide)
  exact absurd (h1235.symm.trans h1178) (by decide)
  obtain ⟨w, hw, h1236⟩ := (S 14).2 h1233
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1237⟩ := (S 15).2 h1236
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1237.symm.trans s0) (by decide)
  exact absurd (h1237.symm.trans h1178) (by decide)
  exact absurd (h1236.symm.trans h1177) (by decide)
  obtain ⟨w, hw, h1238⟩ := (S 13).2 h1232
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1239⟩ := (S 14).2 h1238
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1240⟩ := (S 15).2 h1239
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1240.symm.trans s0) (by decide)
  exact absurd (h1240.symm.trans h1178) (by decide)
  exact absurd (h1239.symm.trans h1177) (by decide)
  exact absurd (h1238.symm.trans h1175) (by decide)
  exact absurd (h1238.symm.trans h1176) (by decide)
  obtain ⟨w, hw, h1241⟩ := (S 12).2 h1231
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1242⟩ := (S 13).2 h1241
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1243⟩ := (S 14).2 h1242
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1244⟩ := (S 15).2 h1243
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1244.symm.trans s0) (by decide)
  exact absurd (h1244.symm.trans h1178) (by decide)
  exact absurd (h1243.symm.trans h1177) (by decide)
  exact absurd (h1242.symm.trans h1175) (by decide)
  exact absurd (h1242.symm.trans h1176) (by decide)
  exact absurd (h1241.symm.trans h1175) (by decide)
  obtain ⟨w, hw, h1245⟩ := (S 12).2 h1230
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1246⟩ := (S 13).2 h1245
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1247⟩ := (S 14).2 h1246
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1248⟩ := (S 15).2 h1247
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1248.symm.trans s0) (by decide)
  exact absurd (h1248.symm.trans h1178) (by decide)
  exact absurd (h1247.symm.trans h1177) (by decide)
  exact absurd (h1246.symm.trans h1175) (by decide)
  exact absurd (h1246.symm.trans h1176) (by decide)
  exact absurd (h1245.symm.trans h1175) (by decide)
  exact absurd (h1230.symm.trans h1174) (by decide)
  obtain ⟨w, hw, h1249⟩ := (S 5).2 h1179
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1250⟩ := (S 6).2 h1249
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1251⟩ := (S 7).2 h1250
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1252⟩ := (S 8).2 h1251
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1252.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1253⟩ := (S 15).2 h1252
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1253.symm.trans s0) (by decide)
  exact absurd (h1253.symm.trans h1178) (by decide)
  obtain ⟨w, hw, h1254⟩ := (S 14).2 h1251
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1255⟩ := (S 15).2 h1254
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1255.symm.trans s0) (by decide)
  exact absurd (h1255.symm.trans h1178) (by decide)
  exact absurd (h1254.symm.trans h1177) (by decide)
  obtain ⟨w, hw, h1256⟩ := (S 13).2 h1250
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1257⟩ := (S 14).2 h1256
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1258⟩ := (S 15).2 h1257
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1258.symm.trans s0) (by decide)
  exact absurd (h1258.symm.trans h1178) (by decide)
  exact absurd (h1257.symm.trans h1177) (by decide)
  exact absurd (h1256.symm.trans h1175) (by decide)
  exact absurd (h1256.symm.trans h1176) (by decide)
  obtain ⟨w, hw, h1259⟩ := (S 12).2 h1249
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1260⟩ := (S 13).2 h1259
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1261⟩ := (S 14).2 h1260
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1262⟩ := (S 15).2 h1261
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1262.symm.trans s0) (by decide)
  exact absurd (h1262.symm.trans h1178) (by decide)
  exact absurd (h1261.symm.trans h1177) (by decide)
  exact absurd (h1260.symm.trans h1175) (by decide)
  exact absurd (h1260.symm.trans h1176) (by decide)
  exact absurd (h1259.symm.trans h1175) (by decide)
  obtain ⟨w, hw, h1263⟩ := (S 6).2 h1179
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1264⟩ := (S 7).2 h1263
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1265⟩ := (S 8).2 h1264
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1265.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1266⟩ := (S 15).2 h1265
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1266.symm.trans s0) (by decide)
  exact absurd (h1266.symm.trans h1178) (by decide)
  obtain ⟨w, hw, h1267⟩ := (S 14).2 h1264
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1268⟩ := (S 15).2 h1267
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1268.symm.trans s0) (by decide)
  exact absurd (h1268.symm.trans h1178) (by decide)
  exact absurd (h1267.symm.trans h1177) (by decide)
  obtain ⟨w, hw, h1269⟩ := (S 13).2 h1263
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1270⟩ := (S 14).2 h1269
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1271⟩ := (S 15).2 h1270
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1271.symm.trans s0) (by decide)
  exact absurd (h1271.symm.trans h1178) (by decide)
  exact absurd (h1270.symm.trans h1177) (by decide)
  exact absurd (h1269.symm.trans h1175) (by decide)
  exact absurd (h1269.symm.trans h1176) (by decide)
  obtain ⟨w, hw, h1272⟩ := (S 7).2 h1179
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1273⟩ := (S 8).2 h1272
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1273.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1274⟩ := (S 15).2 h1273
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1274.symm.trans s0) (by decide)
  exact absurd (h1274.symm.trans h1178) (by decide)
  obtain ⟨w, hw, h1275⟩ := (S 14).2 h1272
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1276⟩ := (S 15).2 h1275
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1276.symm.trans s0) (by decide)
  exact absurd (h1276.symm.trans h1178) (by decide)
  exact absurd (h1275.symm.trans h1177) (by decide)
  obtain ⟨w, hw, h1277⟩ := (S 8).2 h1179
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1277.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1278⟩ := (S 15).2 h1277
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1278.symm.trans s0) (by decide)
  exact absurd (h1278.symm.trans h1178) (by decide)
  obtain ⟨w, hw, h1279⟩ := (S 16).1 h762
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1279.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1280⟩ := (S 17).1 h1279
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1280.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1281⟩ := (S 18).1 h1280
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1281.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1282⟩ := (S 19).1 h1281
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1282.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1283⟩ := (S 20).1 h1282
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1283.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1284⟩ := (S 21).1 h1283
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1284.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1285⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact absurd (h1285.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1286⟩ := (S 2).2 h1285
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1287⟩ := (S 4).2 h1286
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1288⟩ := (S 5).2 h1287
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1289⟩ := (S 6).2 h1288
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1290⟩ := (S 7).2 h1289
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1291⟩ := (S 8).2 h1290
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1291.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1292⟩ := (S 15).2 h1291
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1292.symm.trans s0) (by decide)
  exact absurd (h1292.symm.trans h1284) (by decide)
  obtain ⟨w, hw, h1293⟩ := (S 14).2 h1290
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1294⟩ := (S 15).2 h1293
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1294.symm.trans s0) (by decide)
  exact absurd (h1294.symm.trans h1284) (by decide)
  exact absurd (h1293.symm.trans h1283) (by decide)
  obtain ⟨w, hw, h1295⟩ := (S 13).2 h1289
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1296⟩ := (S 14).2 h1295
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1297⟩ := (S 15).2 h1296
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1297.symm.trans s0) (by decide)
  exact absurd (h1297.symm.trans h1284) (by decide)
  exact absurd (h1296.symm.trans h1283) (by decide)
  exact absurd (h1295.symm.trans h1281) (by decide)
  exact absurd (h1295.symm.trans h1282) (by decide)
  obtain ⟨w, hw, h1298⟩ := (S 12).2 h1288
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1299⟩ := (S 13).2 h1298
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1300⟩ := (S 14).2 h1299
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1301⟩ := (S 15).2 h1300
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1301.symm.trans s0) (by decide)
  exact absurd (h1301.symm.trans h1284) (by decide)
  exact absurd (h1300.symm.trans h1283) (by decide)
  exact absurd (h1299.symm.trans h1281) (by decide)
  exact absurd (h1299.symm.trans h1282) (by decide)
  exact absurd (h1298.symm.trans h1281) (by decide)
  obtain ⟨w, hw, h1302⟩ := (S 11).2 h1287
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1303⟩ := (S 5).2 h1302
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1304⟩ := (S 6).2 h1303
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1305⟩ := (S 7).2 h1304
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1306⟩ := (S 8).2 h1305
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1306.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1307⟩ := (S 15).2 h1306
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1307.symm.trans s0) (by decide)
  exact absurd (h1307.symm.trans h1284) (by decide)
  obtain ⟨w, hw, h1308⟩ := (S 14).2 h1305
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1309⟩ := (S 15).2 h1308
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1309.symm.trans s0) (by decide)
  exact absurd (h1309.symm.trans h1284) (by decide)
  exact absurd (h1308.symm.trans h1283) (by decide)
  obtain ⟨w, hw, h1310⟩ := (S 13).2 h1304
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1311⟩ := (S 14).2 h1310
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1312⟩ := (S 15).2 h1311
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1312.symm.trans s0) (by decide)
  exact absurd (h1312.symm.trans h1284) (by decide)
  exact absurd (h1311.symm.trans h1283) (by decide)
  exact absurd (h1310.symm.trans h1281) (by decide)
  exact absurd (h1310.symm.trans h1282) (by decide)
  obtain ⟨w, hw, h1313⟩ := (S 12).2 h1303
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1314⟩ := (S 13).2 h1313
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1315⟩ := (S 14).2 h1314
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1316⟩ := (S 15).2 h1315
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1316.symm.trans s0) (by decide)
  exact absurd (h1316.symm.trans h1284) (by decide)
  exact absurd (h1315.symm.trans h1283) (by decide)
  exact absurd (h1314.symm.trans h1281) (by decide)
  exact absurd (h1314.symm.trans h1282) (by decide)
  exact absurd (h1313.symm.trans h1281) (by decide)
  obtain ⟨w, hw, h1317⟩ := (S 12).2 h1302
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1318⟩ := (S 13).2 h1317
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1319⟩ := (S 14).2 h1318
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1320⟩ := (S 15).2 h1319
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1320.symm.trans s0) (by decide)
  exact absurd (h1320.symm.trans h1284) (by decide)
  exact absurd (h1319.symm.trans h1283) (by decide)
  exact absurd (h1318.symm.trans h1281) (by decide)
  exact absurd (h1318.symm.trans h1282) (by decide)
  exact absurd (h1317.symm.trans h1281) (by decide)
  exact absurd (h1302.symm.trans h1280) (by decide)
  obtain ⟨w, hw, h1321⟩ := (S 10).2 h1286
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1322⟩ := (S 11).2 h1321
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1323⟩ := (S 5).2 h1322
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1324⟩ := (S 6).2 h1323
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1325⟩ := (S 7).2 h1324
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1326⟩ := (S 8).2 h1325
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1326.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1327⟩ := (S 15).2 h1326
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1327.symm.trans s0) (by decide)
  exact absurd (h1327.symm.trans h1284) (by decide)
  obtain ⟨w, hw, h1328⟩ := (S 14).2 h1325
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1329⟩ := (S 15).2 h1328
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1329.symm.trans s0) (by decide)
  exact absurd (h1329.symm.trans h1284) (by decide)
  exact absurd (h1328.symm.trans h1283) (by decide)
  obtain ⟨w, hw, h1330⟩ := (S 13).2 h1324
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1331⟩ := (S 14).2 h1330
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1332⟩ := (S 15).2 h1331
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1332.symm.trans s0) (by decide)
  exact absurd (h1332.symm.trans h1284) (by decide)
  exact absurd (h1331.symm.trans h1283) (by decide)
  exact absurd (h1330.symm.trans h1281) (by decide)
  exact absurd (h1330.symm.trans h1282) (by decide)
  obtain ⟨w, hw, h1333⟩ := (S 12).2 h1323
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1334⟩ := (S 13).2 h1333
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1335⟩ := (S 14).2 h1334
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1336⟩ := (S 15).2 h1335
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1336.symm.trans s0) (by decide)
  exact absurd (h1336.symm.trans h1284) (by decide)
  exact absurd (h1335.symm.trans h1283) (by decide)
  exact absurd (h1334.symm.trans h1281) (by decide)
  exact absurd (h1334.symm.trans h1282) (by decide)
  exact absurd (h1333.symm.trans h1281) (by decide)
  obtain ⟨w, hw, h1337⟩ := (S 12).2 h1322
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1338⟩ := (S 13).2 h1337
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1339⟩ := (S 14).2 h1338
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1340⟩ := (S 15).2 h1339
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1340.symm.trans s0) (by decide)
  exact absurd (h1340.symm.trans h1284) (by decide)
  exact absurd (h1339.symm.trans h1283) (by decide)
  exact absurd (h1338.symm.trans h1281) (by decide)
  exact absurd (h1338.symm.trans h1282) (by decide)
  exact absurd (h1337.symm.trans h1281) (by decide)
  exact absurd (h1322.symm.trans h1280) (by decide)
  exact absurd (h1321.symm.trans h1279) (by decide)
  obtain ⟨w, hw, h1341⟩ := (S 4).2 h1285
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1342⟩ := (S 5).2 h1341
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1343⟩ := (S 6).2 h1342
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1344⟩ := (S 7).2 h1343
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1345⟩ := (S 8).2 h1344
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1345.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1346⟩ := (S 15).2 h1345
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1346.symm.trans s0) (by decide)
  exact absurd (h1346.symm.trans h1284) (by decide)
  obtain ⟨w, hw, h1347⟩ := (S 14).2 h1344
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1348⟩ := (S 15).2 h1347
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1348.symm.trans s0) (by decide)
  exact absurd (h1348.symm.trans h1284) (by decide)
  exact absurd (h1347.symm.trans h1283) (by decide)
  obtain ⟨w, hw, h1349⟩ := (S 13).2 h1343
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1350⟩ := (S 14).2 h1349
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1351⟩ := (S 15).2 h1350
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1351.symm.trans s0) (by decide)
  exact absurd (h1351.symm.trans h1284) (by decide)
  exact absurd (h1350.symm.trans h1283) (by decide)
  exact absurd (h1349.symm.trans h1281) (by decide)
  exact absurd (h1349.symm.trans h1282) (by decide)
  obtain ⟨w, hw, h1352⟩ := (S 12).2 h1342
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1353⟩ := (S 13).2 h1352
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1354⟩ := (S 14).2 h1353
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1355⟩ := (S 15).2 h1354
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1355.symm.trans s0) (by decide)
  exact absurd (h1355.symm.trans h1284) (by decide)
  exact absurd (h1354.symm.trans h1283) (by decide)
  exact absurd (h1353.symm.trans h1281) (by decide)
  exact absurd (h1353.symm.trans h1282) (by decide)
  exact absurd (h1352.symm.trans h1281) (by decide)
  obtain ⟨w, hw, h1356⟩ := (S 11).2 h1341
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1357⟩ := (S 5).2 h1356
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1358⟩ := (S 6).2 h1357
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1359⟩ := (S 7).2 h1358
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1360⟩ := (S 8).2 h1359
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1360.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1361⟩ := (S 15).2 h1360
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1361.symm.trans s0) (by decide)
  exact absurd (h1361.symm.trans h1284) (by decide)
  obtain ⟨w, hw, h1362⟩ := (S 14).2 h1359
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1363⟩ := (S 15).2 h1362
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1363.symm.trans s0) (by decide)
  exact absurd (h1363.symm.trans h1284) (by decide)
  exact absurd (h1362.symm.trans h1283) (by decide)
  obtain ⟨w, hw, h1364⟩ := (S 13).2 h1358
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1365⟩ := (S 14).2 h1364
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1366⟩ := (S 15).2 h1365
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1366.symm.trans s0) (by decide)
  exact absurd (h1366.symm.trans h1284) (by decide)
  exact absurd (h1365.symm.trans h1283) (by decide)
  exact absurd (h1364.symm.trans h1281) (by decide)
  exact absurd (h1364.symm.trans h1282) (by decide)
  obtain ⟨w, hw, h1367⟩ := (S 12).2 h1357
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1368⟩ := (S 13).2 h1367
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1369⟩ := (S 14).2 h1368
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1370⟩ := (S 15).2 h1369
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1370.symm.trans s0) (by decide)
  exact absurd (h1370.symm.trans h1284) (by decide)
  exact absurd (h1369.symm.trans h1283) (by decide)
  exact absurd (h1368.symm.trans h1281) (by decide)
  exact absurd (h1368.symm.trans h1282) (by decide)
  exact absurd (h1367.symm.trans h1281) (by decide)
  obtain ⟨w, hw, h1371⟩ := (S 12).2 h1356
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1372⟩ := (S 13).2 h1371
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1373⟩ := (S 14).2 h1372
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1374⟩ := (S 15).2 h1373
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1374.symm.trans s0) (by decide)
  exact absurd (h1374.symm.trans h1284) (by decide)
  exact absurd (h1373.symm.trans h1283) (by decide)
  exact absurd (h1372.symm.trans h1281) (by decide)
  exact absurd (h1372.symm.trans h1282) (by decide)
  exact absurd (h1371.symm.trans h1281) (by decide)
  exact absurd (h1356.symm.trans h1280) (by decide)
  obtain ⟨w, hw, h1375⟩ := (S 5).2 h1285
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1376⟩ := (S 6).2 h1375
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1377⟩ := (S 7).2 h1376
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1378⟩ := (S 8).2 h1377
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1378.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1379⟩ := (S 15).2 h1378
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1379.symm.trans s0) (by decide)
  exact absurd (h1379.symm.trans h1284) (by decide)
  obtain ⟨w, hw, h1380⟩ := (S 14).2 h1377
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1381⟩ := (S 15).2 h1380
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1381.symm.trans s0) (by decide)
  exact absurd (h1381.symm.trans h1284) (by decide)
  exact absurd (h1380.symm.trans h1283) (by decide)
  obtain ⟨w, hw, h1382⟩ := (S 13).2 h1376
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1383⟩ := (S 14).2 h1382
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1384⟩ := (S 15).2 h1383
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1384.symm.trans s0) (by decide)
  exact absurd (h1384.symm.trans h1284) (by decide)
  exact absurd (h1383.symm.trans h1283) (by decide)
  exact absurd (h1382.symm.trans h1281) (by decide)
  exact absurd (h1382.symm.trans h1282) (by decide)
  obtain ⟨w, hw, h1385⟩ := (S 12).2 h1375
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1386⟩ := (S 13).2 h1385
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1387⟩ := (S 14).2 h1386
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1388⟩ := (S 15).2 h1387
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1388.symm.trans s0) (by decide)
  exact absurd (h1388.symm.trans h1284) (by decide)
  exact absurd (h1387.symm.trans h1283) (by decide)
  exact absurd (h1386.symm.trans h1281) (by decide)
  exact absurd (h1386.symm.trans h1282) (by decide)
  exact absurd (h1385.symm.trans h1281) (by decide)
  obtain ⟨w, hw, h1389⟩ := (S 6).2 h1285
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1390⟩ := (S 7).2 h1389
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1391⟩ := (S 8).2 h1390
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1391.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1392⟩ := (S 15).2 h1391
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1392.symm.trans s0) (by decide)
  exact absurd (h1392.symm.trans h1284) (by decide)
  obtain ⟨w, hw, h1393⟩ := (S 14).2 h1390
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1394⟩ := (S 15).2 h1393
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1394.symm.trans s0) (by decide)
  exact absurd (h1394.symm.trans h1284) (by decide)
  exact absurd (h1393.symm.trans h1283) (by decide)
  obtain ⟨w, hw, h1395⟩ := (S 13).2 h1389
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1396⟩ := (S 14).2 h1395
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1397⟩ := (S 15).2 h1396
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1397.symm.trans s0) (by decide)
  exact absurd (h1397.symm.trans h1284) (by decide)
  exact absurd (h1396.symm.trans h1283) (by decide)
  exact absurd (h1395.symm.trans h1281) (by decide)
  exact absurd (h1395.symm.trans h1282) (by decide)
  obtain ⟨w, hw, h1398⟩ := (S 7).2 h1285
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1399⟩ := (S 8).2 h1398
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1399.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1400⟩ := (S 15).2 h1399
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1400.symm.trans s0) (by decide)
  exact absurd (h1400.symm.trans h1284) (by decide)
  obtain ⟨w, hw, h1401⟩ := (S 14).2 h1398
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1402⟩ := (S 15).2 h1401
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1402.symm.trans s0) (by decide)
  exact absurd (h1402.symm.trans h1284) (by decide)
  exact absurd (h1401.symm.trans h1283) (by decide)
  obtain ⟨w, hw, h1403⟩ := (S 8).2 h1285
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1403.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1404⟩ := (S 15).2 h1403
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1404.symm.trans s0) (by decide)
  exact absurd (h1404.symm.trans h1284) (by decide)
  obtain ⟨w, hw, h1405⟩ := (S 9).1 h1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1406⟩ := (S 10).1 h1405
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1407⟩ := (S 11).1 h1406
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1408⟩ := (S 5).1 h1407
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1409⟩ := (S 6).1 h1408
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1410⟩ := (S 7).1 h1409
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1411⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  obtain ⟨w, hw, h1412⟩ := (S 1).2 h1411
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1413⟩ := (S 2).2 h1412
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1414⟩ := (S 4).2 h1413
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1414.symm.trans h1407) (by decide)
  exact absurd (h1414.symm.trans h1406) (by decide)
  exact absurd (h1413.symm.trans h1405) (by decide)
  exact absurd (h1412.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1415⟩ := (S 2).2 h1411
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1416⟩ := (S 4).2 h1415
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1416.symm.trans h1407) (by decide)
  exact absurd (h1416.symm.trans h1406) (by decide)
  exact absurd (h1415.symm.trans h1405) (by decide)
  obtain ⟨w, hw, h1417⟩ := (S 4).2 h1411
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1417.symm.trans h1407) (by decide)
  exact absurd (h1417.symm.trans h1406) (by decide)
  exact absurd (h1411.symm.trans h1407) (by decide)
  exact absurd (h1411.symm.trans h1408) (by decide)
  exact absurd (h1411.symm.trans h1409) (by decide)
  exact absurd (h1411.symm.trans h1410) (by decide)
  obtain ⟨w, hw, h1418⟩ := (S 14).1 h1410
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1419⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  obtain ⟨w, hw, h1420⟩ := (S 1).2 h1419
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1421⟩ := (S 2).2 h1420
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1422⟩ := (S 4).2 h1421
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1422.symm.trans h1407) (by decide)
  exact absurd (h1422.symm.trans h1406) (by decide)
  exact absurd (h1421.symm.trans h1405) (by decide)
  exact absurd (h1420.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1423⟩ := (S 2).2 h1419
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1424⟩ := (S 4).2 h1423
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1424.symm.trans h1407) (by decide)
  exact absurd (h1424.symm.trans h1406) (by decide)
  exact absurd (h1423.symm.trans h1405) (by decide)
  obtain ⟨w, hw, h1425⟩ := (S 4).2 h1419
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1425.symm.trans h1407) (by decide)
  exact absurd (h1425.symm.trans h1406) (by decide)
  exact absurd (h1419.symm.trans h1407) (by decide)
  exact absurd (h1419.symm.trans h1408) (by decide)
  exact absurd (h1419.symm.trans h1409) (by decide)
  obtain ⟨w, hw, h1426⟩ := (S 8).2 h1419
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1426.symm.trans s0) (by decide)
  exact absurd (h1426.symm.trans h1418) (by decide)
  obtain ⟨w, hw, h1427⟩ := (S 21).1 h1418
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1427.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1428⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  obtain ⟨w, hw, h1429⟩ := (S 1).2 h1428
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1430⟩ := (S 2).2 h1429
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1431⟩ := (S 4).2 h1430
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1431.symm.trans h1407) (by decide)
  exact absurd (h1431.symm.trans h1406) (by decide)
  exact absurd (h1430.symm.trans h1405) (by decide)
  exact absurd (h1429.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1432⟩ := (S 2).2 h1428
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1433⟩ := (S 4).2 h1432
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1433.symm.trans h1407) (by decide)
  exact absurd (h1433.symm.trans h1406) (by decide)
  exact absurd (h1432.symm.trans h1405) (by decide)
  obtain ⟨w, hw, h1434⟩ := (S 4).2 h1428
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1434.symm.trans h1407) (by decide)
  exact absurd (h1434.symm.trans h1406) (by decide)
  exact absurd (h1428.symm.trans h1407) (by decide)
  exact absurd (h1428.symm.trans h1408) (by decide)
  exact absurd (h1428.symm.trans h1409) (by decide)
  obtain ⟨w, hw, h1435⟩ := (S 8).2 h1428
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1435.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1436⟩ := (S 15).2 h1435
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1436.symm.trans s0) (by decide)
  exact absurd (h1436.symm.trans h1427) (by decide)
  obtain ⟨w, hw, h1437⟩ := (S 13).1 h1409
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1438⟩ := (S 14).1 h1437
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1439⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  obtain ⟨w, hw, h1440⟩ := (S 1).2 h1439
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1441⟩ := (S 2).2 h1440
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1442⟩ := (S 4).2 h1441
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1442.symm.trans h1407) (by decide)
  exact absurd (h1442.symm.trans h1406) (by decide)
  exact absurd (h1441.symm.trans h1405) (by decide)
  exact absurd (h1440.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1443⟩ := (S 2).2 h1439
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1444⟩ := (S 4).2 h1443
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1444.symm.trans h1407) (by decide)
  exact absurd (h1444.symm.trans h1406) (by decide)
  exact absurd (h1443.symm.trans h1405) (by decide)
  obtain ⟨w, hw, h1445⟩ := (S 4).2 h1439
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1445.symm.trans h1407) (by decide)
  exact absurd (h1445.symm.trans h1406) (by decide)
  exact absurd (h1439.symm.trans h1407) (by decide)
  exact absurd (h1439.symm.trans h1408) (by decide)
  obtain ⟨w, hw, h1446⟩ := (S 7).2 h1439
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1447⟩ := (S 8).2 h1446
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1447.symm.trans s0) (by decide)
  exact absurd (h1447.symm.trans h1438) (by decide)
  exact absurd (h1446.symm.trans h1437) (by decide)
  obtain ⟨w, hw, h1448⟩ := (S 8).2 h1439
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1448.symm.trans s0) (by decide)
  exact absurd (h1448.symm.trans h1438) (by decide)
  obtain ⟨w, hw, h1449⟩ := (S 21).1 h1438
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1449.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1450⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  obtain ⟨w, hw, h1451⟩ := (S 1).2 h1450
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1452⟩ := (S 2).2 h1451
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1453⟩ := (S 4).2 h1452
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1453.symm.trans h1407) (by decide)
  exact absurd (h1453.symm.trans h1406) (by decide)
  exact absurd (h1452.symm.trans h1405) (by decide)
  exact absurd (h1451.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1454⟩ := (S 2).2 h1450
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1455⟩ := (S 4).2 h1454
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1455.symm.trans h1407) (by decide)
  exact absurd (h1455.symm.trans h1406) (by decide)
  exact absurd (h1454.symm.trans h1405) (by decide)
  obtain ⟨w, hw, h1456⟩ := (S 4).2 h1450
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1456.symm.trans h1407) (by decide)
  exact absurd (h1456.symm.trans h1406) (by decide)
  exact absurd (h1450.symm.trans h1407) (by decide)
  exact absurd (h1450.symm.trans h1408) (by decide)
  obtain ⟨w, hw, h1457⟩ := (S 7).2 h1450
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1458⟩ := (S 8).2 h1457
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1458.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1459⟩ := (S 15).2 h1458
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1459.symm.trans s0) (by decide)
  exact absurd (h1459.symm.trans h1449) (by decide)
  exact absurd (h1457.symm.trans h1437) (by decide)
  obtain ⟨w, hw, h1460⟩ := (S 8).2 h1450
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1460.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1461⟩ := (S 15).2 h1460
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1461.symm.trans s0) (by decide)
  exact absurd (h1461.symm.trans h1449) (by decide)
  obtain ⟨w, hw, h1462⟩ := (S 19).1 h1437
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1462.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1463⟩ := (S 20).1 h1462
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1463.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1464⟩ := (S 21).1 h1463
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1464.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1465⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  obtain ⟨w, hw, h1466⟩ := (S 1).2 h1465
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1467⟩ := (S 2).2 h1466
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1468⟩ := (S 4).2 h1467
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1468.symm.trans h1407) (by decide)
  exact absurd (h1468.symm.trans h1406) (by decide)
  exact absurd (h1467.symm.trans h1405) (by decide)
  exact absurd (h1466.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1469⟩ := (S 2).2 h1465
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1470⟩ := (S 4).2 h1469
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1470.symm.trans h1407) (by decide)
  exact absurd (h1470.symm.trans h1406) (by decide)
  exact absurd (h1469.symm.trans h1405) (by decide)
  obtain ⟨w, hw, h1471⟩ := (S 4).2 h1465
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1471.symm.trans h1407) (by decide)
  exact absurd (h1471.symm.trans h1406) (by decide)
  exact absurd (h1465.symm.trans h1407) (by decide)
  exact absurd (h1465.symm.trans h1408) (by decide)
  obtain ⟨w, hw, h1472⟩ := (S 7).2 h1465
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1473⟩ := (S 8).2 h1472
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1473.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1474⟩ := (S 15).2 h1473
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1474.symm.trans s0) (by decide)
  exact absurd (h1474.symm.trans h1464) (by decide)
  obtain ⟨w, hw, h1475⟩ := (S 14).2 h1472
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1476⟩ := (S 15).2 h1475
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1476.symm.trans s0) (by decide)
  exact absurd (h1476.symm.trans h1464) (by decide)
  exact absurd (h1475.symm.trans h1463) (by decide)
  obtain ⟨w, hw, h1477⟩ := (S 8).2 h1465
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1477.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1478⟩ := (S 15).2 h1477
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1478.symm.trans s0) (by decide)
  exact absurd (h1478.symm.trans h1464) (by decide)
  obtain ⟨w, hw, h1479⟩ := (S 20).1 h1437
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1479.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1480⟩ := (S 21).1 h1479
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1480.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1481⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  obtain ⟨w, hw, h1482⟩ := (S 1).2 h1481
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1483⟩ := (S 2).2 h1482
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1484⟩ := (S 4).2 h1483
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1484.symm.trans h1407) (by decide)
  exact absurd (h1484.symm.trans h1406) (by decide)
  exact absurd (h1483.symm.trans h1405) (by decide)
  exact absurd (h1482.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1485⟩ := (S 2).2 h1481
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1486⟩ := (S 4).2 h1485
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1486.symm.trans h1407) (by decide)
  exact absurd (h1486.symm.trans h1406) (by decide)
  exact absurd (h1485.symm.trans h1405) (by decide)
  obtain ⟨w, hw, h1487⟩ := (S 4).2 h1481
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1487.symm.trans h1407) (by decide)
  exact absurd (h1487.symm.trans h1406) (by decide)
  exact absurd (h1481.symm.trans h1407) (by decide)
  exact absurd (h1481.symm.trans h1408) (by decide)
  obtain ⟨w, hw, h1488⟩ := (S 7).2 h1481
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1489⟩ := (S 8).2 h1488
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1489.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1490⟩ := (S 15).2 h1489
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1490.symm.trans s0) (by decide)
  exact absurd (h1490.symm.trans h1480) (by decide)
  obtain ⟨w, hw, h1491⟩ := (S 14).2 h1488
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1492⟩ := (S 15).2 h1491
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1492.symm.trans s0) (by decide)
  exact absurd (h1492.symm.trans h1480) (by decide)
  exact absurd (h1491.symm.trans h1479) (by decide)
  obtain ⟨w, hw, h1493⟩ := (S 8).2 h1481
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1493.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1494⟩ := (S 15).2 h1493
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1494.symm.trans s0) (by decide)
  exact absurd (h1494.symm.trans h1480) (by decide)
  obtain ⟨w, hw, h1495⟩ := (S 12).1 h1408
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1496⟩ := (S 13).1 h1495
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1497⟩ := (S 14).1 h1496
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1498⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  obtain ⟨w, hw, h1499⟩ := (S 1).2 h1498
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1500⟩ := (S 2).2 h1499
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1501⟩ := (S 4).2 h1500
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1501.symm.trans h1407) (by decide)
  exact absurd (h1501.symm.trans h1406) (by decide)
  exact absurd (h1500.symm.trans h1405) (by decide)
  exact absurd (h1499.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1502⟩ := (S 2).2 h1498
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1503⟩ := (S 4).2 h1502
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1503.symm.trans h1407) (by decide)
  exact absurd (h1503.symm.trans h1406) (by decide)
  exact absurd (h1502.symm.trans h1405) (by decide)
  obtain ⟨w, hw, h1504⟩ := (S 4).2 h1498
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1504.symm.trans h1407) (by decide)
  exact absurd (h1504.symm.trans h1406) (by decide)
  exact absurd (h1498.symm.trans h1407) (by decide)
  obtain ⟨w, hw, h1505⟩ := (S 6).2 h1498
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1506⟩ := (S 7).2 h1505
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1507⟩ := (S 8).2 h1506
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1507.symm.trans s0) (by decide)
  exact absurd (h1507.symm.trans h1497) (by decide)
  exact absurd (h1506.symm.trans h1496) (by decide)
  exact absurd (h1505.symm.trans h1495) (by decide)
  obtain ⟨w, hw, h1508⟩ := (S 7).2 h1498
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1509⟩ := (S 8).2 h1508
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1509.symm.trans s0) (by decide)
  exact absurd (h1509.symm.trans h1497) (by decide)
  exact absurd (h1508.symm.trans h1496) (by decide)
  obtain ⟨w, hw, h1510⟩ := (S 8).2 h1498
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1510.symm.trans s0) (by decide)
  exact absurd (h1510.symm.trans h1497) (by decide)
  obtain ⟨w, hw, h1511⟩ := (S 21).1 h1497
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1511.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1512⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  obtain ⟨w, hw, h1513⟩ := (S 1).2 h1512
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1514⟩ := (S 2).2 h1513
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1515⟩ := (S 4).2 h1514
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1515.symm.trans h1407) (by decide)
  exact absurd (h1515.symm.trans h1406) (by decide)
  exact absurd (h1514.symm.trans h1405) (by decide)
  exact absurd (h1513.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1516⟩ := (S 2).2 h1512
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1517⟩ := (S 4).2 h1516
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1517.symm.trans h1407) (by decide)
  exact absurd (h1517.symm.trans h1406) (by decide)
  exact absurd (h1516.symm.trans h1405) (by decide)
  obtain ⟨w, hw, h1518⟩ := (S 4).2 h1512
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1518.symm.trans h1407) (by decide)
  exact absurd (h1518.symm.trans h1406) (by decide)
  exact absurd (h1512.symm.trans h1407) (by decide)
  obtain ⟨w, hw, h1519⟩ := (S 6).2 h1512
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1520⟩ := (S 7).2 h1519
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1521⟩ := (S 8).2 h1520
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1521.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1522⟩ := (S 15).2 h1521
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1522.symm.trans s0) (by decide)
  exact absurd (h1522.symm.trans h1511) (by decide)
  exact absurd (h1520.symm.trans h1496) (by decide)
  exact absurd (h1519.symm.trans h1495) (by decide)
  obtain ⟨w, hw, h1523⟩ := (S 7).2 h1512
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1524⟩ := (S 8).2 h1523
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1524.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1525⟩ := (S 15).2 h1524
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1525.symm.trans s0) (by decide)
  exact absurd (h1525.symm.trans h1511) (by decide)
  exact absurd (h1523.symm.trans h1496) (by decide)
  obtain ⟨w, hw, h1526⟩ := (S 8).2 h1512
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1526.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1527⟩ := (S 15).2 h1526
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1527.symm.trans s0) (by decide)
  exact absurd (h1527.symm.trans h1511) (by decide)
  obtain ⟨w, hw, h1528⟩ := (S 19).1 h1496
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1528.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1529⟩ := (S 20).1 h1528
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1529.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1530⟩ := (S 21).1 h1529
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1530.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1531⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  obtain ⟨w, hw, h1532⟩ := (S 1).2 h1531
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1533⟩ := (S 2).2 h1532
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1534⟩ := (S 4).2 h1533
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1534.symm.trans h1407) (by decide)
  exact absurd (h1534.symm.trans h1406) (by decide)
  exact absurd (h1533.symm.trans h1405) (by decide)
  exact absurd (h1532.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1535⟩ := (S 2).2 h1531
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1536⟩ := (S 4).2 h1535
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1536.symm.trans h1407) (by decide)
  exact absurd (h1536.symm.trans h1406) (by decide)
  exact absurd (h1535.symm.trans h1405) (by decide)
  obtain ⟨w, hw, h1537⟩ := (S 4).2 h1531
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1537.symm.trans h1407) (by decide)
  exact absurd (h1537.symm.trans h1406) (by decide)
  exact absurd (h1531.symm.trans h1407) (by decide)
  obtain ⟨w, hw, h1538⟩ := (S 6).2 h1531
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1539⟩ := (S 7).2 h1538
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1540⟩ := (S 8).2 h1539
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1540.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1541⟩ := (S 15).2 h1540
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1541.symm.trans s0) (by decide)
  exact absurd (h1541.symm.trans h1530) (by decide)
  obtain ⟨w, hw, h1542⟩ := (S 14).2 h1539
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1543⟩ := (S 15).2 h1542
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1543.symm.trans s0) (by decide)
  exact absurd (h1543.symm.trans h1530) (by decide)
  exact absurd (h1542.symm.trans h1529) (by decide)
  exact absurd (h1538.symm.trans h1495) (by decide)
  obtain ⟨w, hw, h1544⟩ := (S 7).2 h1531
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1545⟩ := (S 8).2 h1544
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1545.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1546⟩ := (S 15).2 h1545
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1546.symm.trans s0) (by decide)
  exact absurd (h1546.symm.trans h1530) (by decide)
  obtain ⟨w, hw, h1547⟩ := (S 14).2 h1544
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1548⟩ := (S 15).2 h1547
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1548.symm.trans s0) (by decide)
  exact absurd (h1548.symm.trans h1530) (by decide)
  exact absurd (h1547.symm.trans h1529) (by decide)
  obtain ⟨w, hw, h1549⟩ := (S 8).2 h1531
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1549.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1550⟩ := (S 15).2 h1549
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1550.symm.trans s0) (by decide)
  exact absurd (h1550.symm.trans h1530) (by decide)
  obtain ⟨w, hw, h1551⟩ := (S 20).1 h1496
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1551.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1552⟩ := (S 21).1 h1551
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1552.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1553⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  obtain ⟨w, hw, h1554⟩ := (S 1).2 h1553
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1555⟩ := (S 2).2 h1554
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1556⟩ := (S 4).2 h1555
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1556.symm.trans h1407) (by decide)
  exact absurd (h1556.symm.trans h1406) (by decide)
  exact absurd (h1555.symm.trans h1405) (by decide)
  exact absurd (h1554.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1557⟩ := (S 2).2 h1553
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1558⟩ := (S 4).2 h1557
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1558.symm.trans h1407) (by decide)
  exact absurd (h1558.symm.trans h1406) (by decide)
  exact absurd (h1557.symm.trans h1405) (by decide)
  obtain ⟨w, hw, h1559⟩ := (S 4).2 h1553
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1559.symm.trans h1407) (by decide)
  exact absurd (h1559.symm.trans h1406) (by decide)
  exact absurd (h1553.symm.trans h1407) (by decide)
  obtain ⟨w, hw, h1560⟩ := (S 6).2 h1553
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1561⟩ := (S 7).2 h1560
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1562⟩ := (S 8).2 h1561
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1562.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1563⟩ := (S 15).2 h1562
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1563.symm.trans s0) (by decide)
  exact absurd (h1563.symm.trans h1552) (by decide)
  obtain ⟨w, hw, h1564⟩ := (S 14).2 h1561
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1565⟩ := (S 15).2 h1564
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1565.symm.trans s0) (by decide)
  exact absurd (h1565.symm.trans h1552) (by decide)
  exact absurd (h1564.symm.trans h1551) (by decide)
  exact absurd (h1560.symm.trans h1495) (by decide)
  obtain ⟨w, hw, h1566⟩ := (S 7).2 h1553
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1567⟩ := (S 8).2 h1566
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1567.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1568⟩ := (S 15).2 h1567
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1568.symm.trans s0) (by decide)
  exact absurd (h1568.symm.trans h1552) (by decide)
  obtain ⟨w, hw, h1569⟩ := (S 14).2 h1566
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1570⟩ := (S 15).2 h1569
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1570.symm.trans s0) (by decide)
  exact absurd (h1570.symm.trans h1552) (by decide)
  exact absurd (h1569.symm.trans h1551) (by decide)
  obtain ⟨w, hw, h1571⟩ := (S 8).2 h1553
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1571.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1572⟩ := (S 15).2 h1571
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1572.symm.trans s0) (by decide)
  exact absurd (h1572.symm.trans h1552) (by decide)
  obtain ⟨w, hw, h1573⟩ := (S 19).1 h1495
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1573.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1574⟩ := (S 20).1 h1573
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1574.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1575⟩ := (S 21).1 h1574
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1575.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1576⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  obtain ⟨w, hw, h1577⟩ := (S 1).2 h1576
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1578⟩ := (S 2).2 h1577
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1579⟩ := (S 4).2 h1578
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1579.symm.trans h1407) (by decide)
  exact absurd (h1579.symm.trans h1406) (by decide)
  exact absurd (h1578.symm.trans h1405) (by decide)
  exact absurd (h1577.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1580⟩ := (S 2).2 h1576
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1581⟩ := (S 4).2 h1580
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1581.symm.trans h1407) (by decide)
  exact absurd (h1581.symm.trans h1406) (by decide)
  exact absurd (h1580.symm.trans h1405) (by decide)
  obtain ⟨w, hw, h1582⟩ := (S 4).2 h1576
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1582.symm.trans h1407) (by decide)
  exact absurd (h1582.symm.trans h1406) (by decide)
  exact absurd (h1576.symm.trans h1407) (by decide)
  obtain ⟨w, hw, h1583⟩ := (S 6).2 h1576
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1584⟩ := (S 7).2 h1583
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1585⟩ := (S 8).2 h1584
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1585.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1586⟩ := (S 15).2 h1585
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1586.symm.trans s0) (by decide)
  exact absurd (h1586.symm.trans h1575) (by decide)
  obtain ⟨w, hw, h1587⟩ := (S 14).2 h1584
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1588⟩ := (S 15).2 h1587
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1588.symm.trans s0) (by decide)
  exact absurd (h1588.symm.trans h1575) (by decide)
  exact absurd (h1587.symm.trans h1574) (by decide)
  obtain ⟨w, hw, h1589⟩ := (S 13).2 h1583
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1590⟩ := (S 14).2 h1589
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1591⟩ := (S 15).2 h1590
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1591.symm.trans s0) (by decide)
  exact absurd (h1591.symm.trans h1575) (by decide)
  exact absurd (h1590.symm.trans h1574) (by decide)
  exact absurd (h1589.symm.trans h1495) (by decide)
  exact absurd (h1589.symm.trans h1573) (by decide)
  obtain ⟨w, hw, h1592⟩ := (S 7).2 h1576
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1593⟩ := (S 8).2 h1592
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1593.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1594⟩ := (S 15).2 h1593
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1594.symm.trans s0) (by decide)
  exact absurd (h1594.symm.trans h1575) (by decide)
  obtain ⟨w, hw, h1595⟩ := (S 14).2 h1592
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1596⟩ := (S 15).2 h1595
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1596.symm.trans s0) (by decide)
  exact absurd (h1596.symm.trans h1575) (by decide)
  exact absurd (h1595.symm.trans h1574) (by decide)
  obtain ⟨w, hw, h1597⟩ := (S 8).2 h1576
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1597.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1598⟩ := (S 15).2 h1597
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1598.symm.trans s0) (by decide)
  exact absurd (h1598.symm.trans h1575) (by decide)
  obtain ⟨w, hw, h1599⟩ := (S 12).1 h1407
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1600⟩ := (S 13).1 h1599
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1601⟩ := (S 14).1 h1600
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1602⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  obtain ⟨w, hw, h1603⟩ := (S 1).2 h1602
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1604⟩ := (S 2).2 h1603
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1605⟩ := (S 4).2 h1604
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1606⟩ := (S 5).2 h1605
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1607⟩ := (S 6).2 h1606
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1608⟩ := (S 7).2 h1607
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1609⟩ := (S 8).2 h1608
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1609.symm.trans s0) (by decide)
  exact absurd (h1609.symm.trans h1601) (by decide)
  exact absurd (h1608.symm.trans h1600) (by decide)
  exact absurd (h1607.symm.trans h1599) (by decide)
  exact absurd (h1606.symm.trans h1407) (by decide)
  exact absurd (h1605.symm.trans h1406) (by decide)
  exact absurd (h1604.symm.trans h1405) (by decide)
  exact absurd (h1603.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1610⟩ := (S 2).2 h1602
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1611⟩ := (S 4).2 h1610
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1612⟩ := (S 5).2 h1611
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1613⟩ := (S 6).2 h1612
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1614⟩ := (S 7).2 h1613
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1615⟩ := (S 8).2 h1614
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1615.symm.trans s0) (by decide)
  exact absurd (h1615.symm.trans h1601) (by decide)
  exact absurd (h1614.symm.trans h1600) (by decide)
  exact absurd (h1613.symm.trans h1599) (by decide)
  exact absurd (h1612.symm.trans h1407) (by decide)
  exact absurd (h1611.symm.trans h1406) (by decide)
  exact absurd (h1610.symm.trans h1405) (by decide)
  obtain ⟨w, hw, h1616⟩ := (S 4).2 h1602
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1617⟩ := (S 5).2 h1616
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1618⟩ := (S 6).2 h1617
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1619⟩ := (S 7).2 h1618
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1620⟩ := (S 8).2 h1619
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1620.symm.trans s0) (by decide)
  exact absurd (h1620.symm.trans h1601) (by decide)
  exact absurd (h1619.symm.trans h1600) (by decide)
  exact absurd (h1618.symm.trans h1599) (by decide)
  exact absurd (h1617.symm.trans h1407) (by decide)
  exact absurd (h1616.symm.trans h1406) (by decide)
  obtain ⟨w, hw, h1621⟩ := (S 5).2 h1602
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1622⟩ := (S 6).2 h1621
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1623⟩ := (S 7).2 h1622
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1624⟩ := (S 8).2 h1623
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1624.symm.trans s0) (by decide)
  exact absurd (h1624.symm.trans h1601) (by decide)
  exact absurd (h1623.symm.trans h1600) (by decide)
  exact absurd (h1622.symm.trans h1599) (by decide)
  exact absurd (h1621.symm.trans h1407) (by decide)
  obtain ⟨w, hw, h1625⟩ := (S 6).2 h1602
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1626⟩ := (S 7).2 h1625
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1627⟩ := (S 8).2 h1626
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1627.symm.trans s0) (by decide)
  exact absurd (h1627.symm.trans h1601) (by decide)
  exact absurd (h1626.symm.trans h1600) (by decide)
  exact absurd (h1625.symm.trans h1599) (by decide)
  obtain ⟨w, hw, h1628⟩ := (S 7).2 h1602
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1629⟩ := (S 8).2 h1628
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1629.symm.trans s0) (by decide)
  exact absurd (h1629.symm.trans h1601) (by decide)
  exact absurd (h1628.symm.trans h1600) (by decide)
  obtain ⟨w, hw, h1630⟩ := (S 8).2 h1602
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1630.symm.trans s0) (by decide)
  exact absurd (h1630.symm.trans h1601) (by decide)
  obtain ⟨w, hw, h1631⟩ := (S 21).1 h1601
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1631.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1632⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  obtain ⟨w, hw, h1633⟩ := (S 1).2 h1632
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1634⟩ := (S 2).2 h1633
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1635⟩ := (S 4).2 h1634
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1636⟩ := (S 5).2 h1635
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1637⟩ := (S 6).2 h1636
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1638⟩ := (S 7).2 h1637
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1639⟩ := (S 8).2 h1638
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1639.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1640⟩ := (S 15).2 h1639
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1640.symm.trans s0) (by decide)
  exact absurd (h1640.symm.trans h1631) (by decide)
  exact absurd (h1638.symm.trans h1600) (by decide)
  exact absurd (h1637.symm.trans h1599) (by decide)
  exact absurd (h1636.symm.trans h1407) (by decide)
  exact absurd (h1635.symm.trans h1406) (by decide)
  exact absurd (h1634.symm.trans h1405) (by decide)
  exact absurd (h1633.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1641⟩ := (S 2).2 h1632
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1642⟩ := (S 4).2 h1641
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1643⟩ := (S 5).2 h1642
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1644⟩ := (S 6).2 h1643
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1645⟩ := (S 7).2 h1644
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1646⟩ := (S 8).2 h1645
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1646.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1647⟩ := (S 15).2 h1646
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1647.symm.trans s0) (by decide)
  exact absurd (h1647.symm.trans h1631) (by decide)
  exact absurd (h1645.symm.trans h1600) (by decide)
  exact absurd (h1644.symm.trans h1599) (by decide)
  exact absurd (h1643.symm.trans h1407) (by decide)
  exact absurd (h1642.symm.trans h1406) (by decide)
  exact absurd (h1641.symm.trans h1405) (by decide)
  obtain ⟨w, hw, h1648⟩ := (S 4).2 h1632
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1649⟩ := (S 5).2 h1648
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1650⟩ := (S 6).2 h1649
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1651⟩ := (S 7).2 h1650
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1652⟩ := (S 8).2 h1651
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1652.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1653⟩ := (S 15).2 h1652
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1653.symm.trans s0) (by decide)
  exact absurd (h1653.symm.trans h1631) (by decide)
  exact absurd (h1651.symm.trans h1600) (by decide)
  exact absurd (h1650.symm.trans h1599) (by decide)
  exact absurd (h1649.symm.trans h1407) (by decide)
  exact absurd (h1648.symm.trans h1406) (by decide)
  obtain ⟨w, hw, h1654⟩ := (S 5).2 h1632
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1655⟩ := (S 6).2 h1654
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1656⟩ := (S 7).2 h1655
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1657⟩ := (S 8).2 h1656
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1657.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1658⟩ := (S 15).2 h1657
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1658.symm.trans s0) (by decide)
  exact absurd (h1658.symm.trans h1631) (by decide)
  exact absurd (h1656.symm.trans h1600) (by decide)
  exact absurd (h1655.symm.trans h1599) (by decide)
  exact absurd (h1654.symm.trans h1407) (by decide)
  obtain ⟨w, hw, h1659⟩ := (S 6).2 h1632
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1660⟩ := (S 7).2 h1659
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1661⟩ := (S 8).2 h1660
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1661.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1662⟩ := (S 15).2 h1661
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1662.symm.trans s0) (by decide)
  exact absurd (h1662.symm.trans h1631) (by decide)
  exact absurd (h1660.symm.trans h1600) (by decide)
  exact absurd (h1659.symm.trans h1599) (by decide)
  obtain ⟨w, hw, h1663⟩ := (S 7).2 h1632
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1664⟩ := (S 8).2 h1663
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1664.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1665⟩ := (S 15).2 h1664
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1665.symm.trans s0) (by decide)
  exact absurd (h1665.symm.trans h1631) (by decide)
  exact absurd (h1663.symm.trans h1600) (by decide)
  obtain ⟨w, hw, h1666⟩ := (S 8).2 h1632
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1666.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1667⟩ := (S 15).2 h1666
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1667.symm.trans s0) (by decide)
  exact absurd (h1667.symm.trans h1631) (by decide)
  obtain ⟨w, hw, h1668⟩ := (S 19).1 h1600
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1668.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1669⟩ := (S 20).1 h1668
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1669.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1670⟩ := (S 21).1 h1669
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1670.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1671⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  obtain ⟨w, hw, h1672⟩ := (S 1).2 h1671
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1673⟩ := (S 2).2 h1672
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1674⟩ := (S 4).2 h1673
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1675⟩ := (S 5).2 h1674
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1676⟩ := (S 6).2 h1675
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1677⟩ := (S 7).2 h1676
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1678⟩ := (S 8).2 h1677
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1678.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1679⟩ := (S 15).2 h1678
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1679.symm.trans s0) (by decide)
  exact absurd (h1679.symm.trans h1670) (by decide)
  obtain ⟨w, hw, h1680⟩ := (S 14).2 h1677
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1681⟩ := (S 15).2 h1680
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1681.symm.trans s0) (by decide)
  exact absurd (h1681.symm.trans h1670) (by decide)
  exact absurd (h1680.symm.trans h1669) (by decide)
  exact absurd (h1676.symm.trans h1599) (by decide)
  exact absurd (h1675.symm.trans h1407) (by decide)
  exact absurd (h1674.symm.trans h1406) (by decide)
  exact absurd (h1673.symm.trans h1405) (by decide)
  exact absurd (h1672.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1682⟩ := (S 2).2 h1671
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1683⟩ := (S 4).2 h1682
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1684⟩ := (S 5).2 h1683
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1685⟩ := (S 6).2 h1684
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1686⟩ := (S 7).2 h1685
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1687⟩ := (S 8).2 h1686
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1687.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1688⟩ := (S 15).2 h1687
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1688.symm.trans s0) (by decide)
  exact absurd (h1688.symm.trans h1670) (by decide)
  obtain ⟨w, hw, h1689⟩ := (S 14).2 h1686
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1690⟩ := (S 15).2 h1689
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1690.symm.trans s0) (by decide)
  exact absurd (h1690.symm.trans h1670) (by decide)
  exact absurd (h1689.symm.trans h1669) (by decide)
  exact absurd (h1685.symm.trans h1599) (by decide)
  exact absurd (h1684.symm.trans h1407) (by decide)
  exact absurd (h1683.symm.trans h1406) (by decide)
  exact absurd (h1682.symm.trans h1405) (by decide)
  obtain ⟨w, hw, h1691⟩ := (S 4).2 h1671
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1692⟩ := (S 5).2 h1691
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1693⟩ := (S 6).2 h1692
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1694⟩ := (S 7).2 h1693
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1695⟩ := (S 8).2 h1694
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1695.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1696⟩ := (S 15).2 h1695
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1696.symm.trans s0) (by decide)
  exact absurd (h1696.symm.trans h1670) (by decide)
  obtain ⟨w, hw, h1697⟩ := (S 14).2 h1694
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1698⟩ := (S 15).2 h1697
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1698.symm.trans s0) (by decide)
  exact absurd (h1698.symm.trans h1670) (by decide)
  exact absurd (h1697.symm.trans h1669) (by decide)
  exact absurd (h1693.symm.trans h1599) (by decide)
  exact absurd (h1692.symm.trans h1407) (by decide)
  exact absurd (h1691.symm.trans h1406) (by decide)
  obtain ⟨w, hw, h1699⟩ := (S 5).2 h1671
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1700⟩ := (S 6).2 h1699
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1701⟩ := (S 7).2 h1700
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1702⟩ := (S 8).2 h1701
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1702.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1703⟩ := (S 15).2 h1702
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1703.symm.trans s0) (by decide)
  exact absurd (h1703.symm.trans h1670) (by decide)
  obtain ⟨w, hw, h1704⟩ := (S 14).2 h1701
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1705⟩ := (S 15).2 h1704
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1705.symm.trans s0) (by decide)
  exact absurd (h1705.symm.trans h1670) (by decide)
  exact absurd (h1704.symm.trans h1669) (by decide)
  exact absurd (h1700.symm.trans h1599) (by decide)
  exact absurd (h1699.symm.trans h1407) (by decide)
  obtain ⟨w, hw, h1706⟩ := (S 6).2 h1671
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1707⟩ := (S 7).2 h1706
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1708⟩ := (S 8).2 h1707
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1708.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1709⟩ := (S 15).2 h1708
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1709.symm.trans s0) (by decide)
  exact absurd (h1709.symm.trans h1670) (by decide)
  obtain ⟨w, hw, h1710⟩ := (S 14).2 h1707
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1711⟩ := (S 15).2 h1710
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1711.symm.trans s0) (by decide)
  exact absurd (h1711.symm.trans h1670) (by decide)
  exact absurd (h1710.symm.trans h1669) (by decide)
  exact absurd (h1706.symm.trans h1599) (by decide)
  obtain ⟨w, hw, h1712⟩ := (S 7).2 h1671
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1713⟩ := (S 8).2 h1712
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1713.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1714⟩ := (S 15).2 h1713
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1714.symm.trans s0) (by decide)
  exact absurd (h1714.symm.trans h1670) (by decide)
  obtain ⟨w, hw, h1715⟩ := (S 14).2 h1712
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1716⟩ := (S 15).2 h1715
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1716.symm.trans s0) (by decide)
  exact absurd (h1716.symm.trans h1670) (by decide)
  exact absurd (h1715.symm.trans h1669) (by decide)
  obtain ⟨w, hw, h1717⟩ := (S 8).2 h1671
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1717.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1718⟩ := (S 15).2 h1717
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1718.symm.trans s0) (by decide)
  exact absurd (h1718.symm.trans h1670) (by decide)
  obtain ⟨w, hw, h1719⟩ := (S 20).1 h1600
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1719.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1720⟩ := (S 21).1 h1719
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1720.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1721⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  obtain ⟨w, hw, h1722⟩ := (S 1).2 h1721
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1723⟩ := (S 2).2 h1722
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1724⟩ := (S 4).2 h1723
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1725⟩ := (S 5).2 h1724
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1726⟩ := (S 6).2 h1725
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1727⟩ := (S 7).2 h1726
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1728⟩ := (S 8).2 h1727
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1728.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1729⟩ := (S 15).2 h1728
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1729.symm.trans s0) (by decide)
  exact absurd (h1729.symm.trans h1720) (by decide)
  obtain ⟨w, hw, h1730⟩ := (S 14).2 h1727
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1731⟩ := (S 15).2 h1730
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1731.symm.trans s0) (by decide)
  exact absurd (h1731.symm.trans h1720) (by decide)
  exact absurd (h1730.symm.trans h1719) (by decide)
  exact absurd (h1726.symm.trans h1599) (by decide)
  exact absurd (h1725.symm.trans h1407) (by decide)
  exact absurd (h1724.symm.trans h1406) (by decide)
  exact absurd (h1723.symm.trans h1405) (by decide)
  exact absurd (h1722.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1732⟩ := (S 2).2 h1721
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1733⟩ := (S 4).2 h1732
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1734⟩ := (S 5).2 h1733
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1735⟩ := (S 6).2 h1734
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1736⟩ := (S 7).2 h1735
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1737⟩ := (S 8).2 h1736
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1737.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1738⟩ := (S 15).2 h1737
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1738.symm.trans s0) (by decide)
  exact absurd (h1738.symm.trans h1720) (by decide)
  obtain ⟨w, hw, h1739⟩ := (S 14).2 h1736
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1740⟩ := (S 15).2 h1739
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1740.symm.trans s0) (by decide)
  exact absurd (h1740.symm.trans h1720) (by decide)
  exact absurd (h1739.symm.trans h1719) (by decide)
  exact absurd (h1735.symm.trans h1599) (by decide)
  exact absurd (h1734.symm.trans h1407) (by decide)
  exact absurd (h1733.symm.trans h1406) (by decide)
  exact absurd (h1732.symm.trans h1405) (by decide)
  obtain ⟨w, hw, h1741⟩ := (S 4).2 h1721
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1742⟩ := (S 5).2 h1741
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1743⟩ := (S 6).2 h1742
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1744⟩ := (S 7).2 h1743
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1745⟩ := (S 8).2 h1744
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1745.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1746⟩ := (S 15).2 h1745
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1746.symm.trans s0) (by decide)
  exact absurd (h1746.symm.trans h1720) (by decide)
  obtain ⟨w, hw, h1747⟩ := (S 14).2 h1744
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1748⟩ := (S 15).2 h1747
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1748.symm.trans s0) (by decide)
  exact absurd (h1748.symm.trans h1720) (by decide)
  exact absurd (h1747.symm.trans h1719) (by decide)
  exact absurd (h1743.symm.trans h1599) (by decide)
  exact absurd (h1742.symm.trans h1407) (by decide)
  exact absurd (h1741.symm.trans h1406) (by decide)
  obtain ⟨w, hw, h1749⟩ := (S 5).2 h1721
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1750⟩ := (S 6).2 h1749
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1751⟩ := (S 7).2 h1750
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1752⟩ := (S 8).2 h1751
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1752.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1753⟩ := (S 15).2 h1752
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1753.symm.trans s0) (by decide)
  exact absurd (h1753.symm.trans h1720) (by decide)
  obtain ⟨w, hw, h1754⟩ := (S 14).2 h1751
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1755⟩ := (S 15).2 h1754
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1755.symm.trans s0) (by decide)
  exact absurd (h1755.symm.trans h1720) (by decide)
  exact absurd (h1754.symm.trans h1719) (by decide)
  exact absurd (h1750.symm.trans h1599) (by decide)
  exact absurd (h1749.symm.trans h1407) (by decide)
  obtain ⟨w, hw, h1756⟩ := (S 6).2 h1721
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1757⟩ := (S 7).2 h1756
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1758⟩ := (S 8).2 h1757
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1758.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1759⟩ := (S 15).2 h1758
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1759.symm.trans s0) (by decide)
  exact absurd (h1759.symm.trans h1720) (by decide)
  obtain ⟨w, hw, h1760⟩ := (S 14).2 h1757
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1761⟩ := (S 15).2 h1760
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1761.symm.trans s0) (by decide)
  exact absurd (h1761.symm.trans h1720) (by decide)
  exact absurd (h1760.symm.trans h1719) (by decide)
  exact absurd (h1756.symm.trans h1599) (by decide)
  obtain ⟨w, hw, h1762⟩ := (S 7).2 h1721
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1763⟩ := (S 8).2 h1762
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1763.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1764⟩ := (S 15).2 h1763
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1764.symm.trans s0) (by decide)
  exact absurd (h1764.symm.trans h1720) (by decide)
  obtain ⟨w, hw, h1765⟩ := (S 14).2 h1762
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1766⟩ := (S 15).2 h1765
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1766.symm.trans s0) (by decide)
  exact absurd (h1766.symm.trans h1720) (by decide)
  exact absurd (h1765.symm.trans h1719) (by decide)
  obtain ⟨w, hw, h1767⟩ := (S 8).2 h1721
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1767.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1768⟩ := (S 15).2 h1767
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1768.symm.trans s0) (by decide)
  exact absurd (h1768.symm.trans h1720) (by decide)
  obtain ⟨w, hw, h1769⟩ := (S 19).1 h1599
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1769.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1770⟩ := (S 20).1 h1769
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1770.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1771⟩ := (S 21).1 h1770
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1771.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1772⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  obtain ⟨w, hw, h1773⟩ := (S 1).2 h1772
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1774⟩ := (S 2).2 h1773
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1775⟩ := (S 4).2 h1774
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1776⟩ := (S 5).2 h1775
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1777⟩ := (S 6).2 h1776
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1778⟩ := (S 7).2 h1777
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1779⟩ := (S 8).2 h1778
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1779.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1780⟩ := (S 15).2 h1779
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1780.symm.trans s0) (by decide)
  exact absurd (h1780.symm.trans h1771) (by decide)
  obtain ⟨w, hw, h1781⟩ := (S 14).2 h1778
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1782⟩ := (S 15).2 h1781
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1782.symm.trans s0) (by decide)
  exact absurd (h1782.symm.trans h1771) (by decide)
  exact absurd (h1781.symm.trans h1770) (by decide)
  obtain ⟨w, hw, h1783⟩ := (S 13).2 h1777
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1784⟩ := (S 14).2 h1783
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1785⟩ := (S 15).2 h1784
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1785.symm.trans s0) (by decide)
  exact absurd (h1785.symm.trans h1771) (by decide)
  exact absurd (h1784.symm.trans h1770) (by decide)
  exact absurd (h1783.symm.trans h1599) (by decide)
  exact absurd (h1783.symm.trans h1769) (by decide)
  exact absurd (h1776.symm.trans h1407) (by decide)
  exact absurd (h1775.symm.trans h1406) (by decide)
  exact absurd (h1774.symm.trans h1405) (by decide)
  exact absurd (h1773.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1786⟩ := (S 2).2 h1772
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1787⟩ := (S 4).2 h1786
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1788⟩ := (S 5).2 h1787
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1789⟩ := (S 6).2 h1788
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1790⟩ := (S 7).2 h1789
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1791⟩ := (S 8).2 h1790
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1791.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1792⟩ := (S 15).2 h1791
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1792.symm.trans s0) (by decide)
  exact absurd (h1792.symm.trans h1771) (by decide)
  obtain ⟨w, hw, h1793⟩ := (S 14).2 h1790
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1794⟩ := (S 15).2 h1793
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1794.symm.trans s0) (by decide)
  exact absurd (h1794.symm.trans h1771) (by decide)
  exact absurd (h1793.symm.trans h1770) (by decide)
  obtain ⟨w, hw, h1795⟩ := (S 13).2 h1789
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1796⟩ := (S 14).2 h1795
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1797⟩ := (S 15).2 h1796
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1797.symm.trans s0) (by decide)
  exact absurd (h1797.symm.trans h1771) (by decide)
  exact absurd (h1796.symm.trans h1770) (by decide)
  exact absurd (h1795.symm.trans h1599) (by decide)
  exact absurd (h1795.symm.trans h1769) (by decide)
  exact absurd (h1788.symm.trans h1407) (by decide)
  exact absurd (h1787.symm.trans h1406) (by decide)
  exact absurd (h1786.symm.trans h1405) (by decide)
  obtain ⟨w, hw, h1798⟩ := (S 4).2 h1772
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1799⟩ := (S 5).2 h1798
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1800⟩ := (S 6).2 h1799
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1801⟩ := (S 7).2 h1800
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1802⟩ := (S 8).2 h1801
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1802.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1803⟩ := (S 15).2 h1802
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1803.symm.trans s0) (by decide)
  exact absurd (h1803.symm.trans h1771) (by decide)
  obtain ⟨w, hw, h1804⟩ := (S 14).2 h1801
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1805⟩ := (S 15).2 h1804
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1805.symm.trans s0) (by decide)
  exact absurd (h1805.symm.trans h1771) (by decide)
  exact absurd (h1804.symm.trans h1770) (by decide)
  obtain ⟨w, hw, h1806⟩ := (S 13).2 h1800
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1807⟩ := (S 14).2 h1806
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1808⟩ := (S 15).2 h1807
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1808.symm.trans s0) (by decide)
  exact absurd (h1808.symm.trans h1771) (by decide)
  exact absurd (h1807.symm.trans h1770) (by decide)
  exact absurd (h1806.symm.trans h1599) (by decide)
  exact absurd (h1806.symm.trans h1769) (by decide)
  exact absurd (h1799.symm.trans h1407) (by decide)
  exact absurd (h1798.symm.trans h1406) (by decide)
  obtain ⟨w, hw, h1809⟩ := (S 5).2 h1772
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1810⟩ := (S 6).2 h1809
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1811⟩ := (S 7).2 h1810
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1812⟩ := (S 8).2 h1811
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1812.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1813⟩ := (S 15).2 h1812
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1813.symm.trans s0) (by decide)
  exact absurd (h1813.symm.trans h1771) (by decide)
  obtain ⟨w, hw, h1814⟩ := (S 14).2 h1811
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1815⟩ := (S 15).2 h1814
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1815.symm.trans s0) (by decide)
  exact absurd (h1815.symm.trans h1771) (by decide)
  exact absurd (h1814.symm.trans h1770) (by decide)
  obtain ⟨w, hw, h1816⟩ := (S 13).2 h1810
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1817⟩ := (S 14).2 h1816
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1818⟩ := (S 15).2 h1817
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1818.symm.trans s0) (by decide)
  exact absurd (h1818.symm.trans h1771) (by decide)
  exact absurd (h1817.symm.trans h1770) (by decide)
  exact absurd (h1816.symm.trans h1599) (by decide)
  exact absurd (h1816.symm.trans h1769) (by decide)
  exact absurd (h1809.symm.trans h1407) (by decide)
  obtain ⟨w, hw, h1819⟩ := (S 6).2 h1772
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1820⟩ := (S 7).2 h1819
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1821⟩ := (S 8).2 h1820
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1821.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1822⟩ := (S 15).2 h1821
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1822.symm.trans s0) (by decide)
  exact absurd (h1822.symm.trans h1771) (by decide)
  obtain ⟨w, hw, h1823⟩ := (S 14).2 h1820
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1824⟩ := (S 15).2 h1823
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1824.symm.trans s0) (by decide)
  exact absurd (h1824.symm.trans h1771) (by decide)
  exact absurd (h1823.symm.trans h1770) (by decide)
  obtain ⟨w, hw, h1825⟩ := (S 13).2 h1819
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1826⟩ := (S 14).2 h1825
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1827⟩ := (S 15).2 h1826
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1827.symm.trans s0) (by decide)
  exact absurd (h1827.symm.trans h1771) (by decide)
  exact absurd (h1826.symm.trans h1770) (by decide)
  exact absurd (h1825.symm.trans h1599) (by decide)
  exact absurd (h1825.symm.trans h1769) (by decide)
  obtain ⟨w, hw, h1828⟩ := (S 7).2 h1772
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1829⟩ := (S 8).2 h1828
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1829.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1830⟩ := (S 15).2 h1829
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1830.symm.trans s0) (by decide)
  exact absurd (h1830.symm.trans h1771) (by decide)
  obtain ⟨w, hw, h1831⟩ := (S 14).2 h1828
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1832⟩ := (S 15).2 h1831
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1832.symm.trans s0) (by decide)
  exact absurd (h1832.symm.trans h1771) (by decide)
  exact absurd (h1831.symm.trans h1770) (by decide)
  obtain ⟨w, hw, h1833⟩ := (S 8).2 h1772
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1833.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1834⟩ := (S 15).2 h1833
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1834.symm.trans s0) (by decide)
  exact absurd (h1834.symm.trans h1771) (by decide)
  obtain ⟨w, hw, h1835⟩ := (S 18).1 h1407
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1835.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1836⟩ := (S 19).1 h1835
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1836.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1837⟩ := (S 20).1 h1836
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1837.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1838⟩ := (S 21).1 h1837
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1838.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1839⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  obtain ⟨w, hw, h1840⟩ := (S 1).2 h1839
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1841⟩ := (S 2).2 h1840
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1842⟩ := (S 4).2 h1841
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1843⟩ := (S 5).2 h1842
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1844⟩ := (S 6).2 h1843
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1845⟩ := (S 7).2 h1844
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1846⟩ := (S 8).2 h1845
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1846.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1847⟩ := (S 15).2 h1846
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1847.symm.trans s0) (by decide)
  exact absurd (h1847.symm.trans h1838) (by decide)
  obtain ⟨w, hw, h1848⟩ := (S 14).2 h1845
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1849⟩ := (S 15).2 h1848
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1849.symm.trans s0) (by decide)
  exact absurd (h1849.symm.trans h1838) (by decide)
  exact absurd (h1848.symm.trans h1837) (by decide)
  obtain ⟨w, hw, h1850⟩ := (S 13).2 h1844
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1851⟩ := (S 14).2 h1850
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1852⟩ := (S 15).2 h1851
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1852.symm.trans s0) (by decide)
  exact absurd (h1852.symm.trans h1838) (by decide)
  exact absurd (h1851.symm.trans h1837) (by decide)
  exact absurd (h1850.symm.trans h1835) (by decide)
  exact absurd (h1850.symm.trans h1836) (by decide)
  obtain ⟨w, hw, h1853⟩ := (S 12).2 h1843
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1854⟩ := (S 13).2 h1853
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1855⟩ := (S 14).2 h1854
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1856⟩ := (S 15).2 h1855
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1856.symm.trans s0) (by decide)
  exact absurd (h1856.symm.trans h1838) (by decide)
  exact absurd (h1855.symm.trans h1837) (by decide)
  exact absurd (h1854.symm.trans h1835) (by decide)
  exact absurd (h1854.symm.trans h1836) (by decide)
  exact absurd (h1853.symm.trans h1835) (by decide)
  exact absurd (h1842.symm.trans h1406) (by decide)
  exact absurd (h1841.symm.trans h1405) (by decide)
  exact absurd (h1840.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1857⟩ := (S 2).2 h1839
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1858⟩ := (S 4).2 h1857
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1859⟩ := (S 5).2 h1858
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1860⟩ := (S 6).2 h1859
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1861⟩ := (S 7).2 h1860
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1862⟩ := (S 8).2 h1861
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1862.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1863⟩ := (S 15).2 h1862
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1863.symm.trans s0) (by decide)
  exact absurd (h1863.symm.trans h1838) (by decide)
  obtain ⟨w, hw, h1864⟩ := (S 14).2 h1861
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1865⟩ := (S 15).2 h1864
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1865.symm.trans s0) (by decide)
  exact absurd (h1865.symm.trans h1838) (by decide)
  exact absurd (h1864.symm.trans h1837) (by decide)
  obtain ⟨w, hw, h1866⟩ := (S 13).2 h1860
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1867⟩ := (S 14).2 h1866
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1868⟩ := (S 15).2 h1867
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1868.symm.trans s0) (by decide)
  exact absurd (h1868.symm.trans h1838) (by decide)
  exact absurd (h1867.symm.trans h1837) (by decide)
  exact absurd (h1866.symm.trans h1835) (by decide)
  exact absurd (h1866.symm.trans h1836) (by decide)
  obtain ⟨w, hw, h1869⟩ := (S 12).2 h1859
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1870⟩ := (S 13).2 h1869
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1871⟩ := (S 14).2 h1870
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1872⟩ := (S 15).2 h1871
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1872.symm.trans s0) (by decide)
  exact absurd (h1872.symm.trans h1838) (by decide)
  exact absurd (h1871.symm.trans h1837) (by decide)
  exact absurd (h1870.symm.trans h1835) (by decide)
  exact absurd (h1870.symm.trans h1836) (by decide)
  exact absurd (h1869.symm.trans h1835) (by decide)
  exact absurd (h1858.symm.trans h1406) (by decide)
  exact absurd (h1857.symm.trans h1405) (by decide)
  obtain ⟨w, hw, h1873⟩ := (S 4).2 h1839
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1874⟩ := (S 5).2 h1873
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1875⟩ := (S 6).2 h1874
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1876⟩ := (S 7).2 h1875
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1877⟩ := (S 8).2 h1876
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1877.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1878⟩ := (S 15).2 h1877
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1878.symm.trans s0) (by decide)
  exact absurd (h1878.symm.trans h1838) (by decide)
  obtain ⟨w, hw, h1879⟩ := (S 14).2 h1876
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1880⟩ := (S 15).2 h1879
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1880.symm.trans s0) (by decide)
  exact absurd (h1880.symm.trans h1838) (by decide)
  exact absurd (h1879.symm.trans h1837) (by decide)
  obtain ⟨w, hw, h1881⟩ := (S 13).2 h1875
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1882⟩ := (S 14).2 h1881
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1883⟩ := (S 15).2 h1882
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1883.symm.trans s0) (by decide)
  exact absurd (h1883.symm.trans h1838) (by decide)
  exact absurd (h1882.symm.trans h1837) (by decide)
  exact absurd (h1881.symm.trans h1835) (by decide)
  exact absurd (h1881.symm.trans h1836) (by decide)
  obtain ⟨w, hw, h1884⟩ := (S 12).2 h1874
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1885⟩ := (S 13).2 h1884
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1886⟩ := (S 14).2 h1885
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1887⟩ := (S 15).2 h1886
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1887.symm.trans s0) (by decide)
  exact absurd (h1887.symm.trans h1838) (by decide)
  exact absurd (h1886.symm.trans h1837) (by decide)
  exact absurd (h1885.symm.trans h1835) (by decide)
  exact absurd (h1885.symm.trans h1836) (by decide)
  exact absurd (h1884.symm.trans h1835) (by decide)
  exact absurd (h1873.symm.trans h1406) (by decide)
  obtain ⟨w, hw, h1888⟩ := (S 5).2 h1839
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1889⟩ := (S 6).2 h1888
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1890⟩ := (S 7).2 h1889
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1891⟩ := (S 8).2 h1890
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1891.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1892⟩ := (S 15).2 h1891
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1892.symm.trans s0) (by decide)
  exact absurd (h1892.symm.trans h1838) (by decide)
  obtain ⟨w, hw, h1893⟩ := (S 14).2 h1890
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1894⟩ := (S 15).2 h1893
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1894.symm.trans s0) (by decide)
  exact absurd (h1894.symm.trans h1838) (by decide)
  exact absurd (h1893.symm.trans h1837) (by decide)
  obtain ⟨w, hw, h1895⟩ := (S 13).2 h1889
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1896⟩ := (S 14).2 h1895
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1897⟩ := (S 15).2 h1896
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1897.symm.trans s0) (by decide)
  exact absurd (h1897.symm.trans h1838) (by decide)
  exact absurd (h1896.symm.trans h1837) (by decide)
  exact absurd (h1895.symm.trans h1835) (by decide)
  exact absurd (h1895.symm.trans h1836) (by decide)
  obtain ⟨w, hw, h1898⟩ := (S 12).2 h1888
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1899⟩ := (S 13).2 h1898
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1900⟩ := (S 14).2 h1899
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1901⟩ := (S 15).2 h1900
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1901.symm.trans s0) (by decide)
  exact absurd (h1901.symm.trans h1838) (by decide)
  exact absurd (h1900.symm.trans h1837) (by decide)
  exact absurd (h1899.symm.trans h1835) (by decide)
  exact absurd (h1899.symm.trans h1836) (by decide)
  exact absurd (h1898.symm.trans h1835) (by decide)
  obtain ⟨w, hw, h1902⟩ := (S 6).2 h1839
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1903⟩ := (S 7).2 h1902
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1904⟩ := (S 8).2 h1903
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1904.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1905⟩ := (S 15).2 h1904
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1905.symm.trans s0) (by decide)
  exact absurd (h1905.symm.trans h1838) (by decide)
  obtain ⟨w, hw, h1906⟩ := (S 14).2 h1903
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1907⟩ := (S 15).2 h1906
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1907.symm.trans s0) (by decide)
  exact absurd (h1907.symm.trans h1838) (by decide)
  exact absurd (h1906.symm.trans h1837) (by decide)
  obtain ⟨w, hw, h1908⟩ := (S 13).2 h1902
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1909⟩ := (S 14).2 h1908
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1910⟩ := (S 15).2 h1909
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1910.symm.trans s0) (by decide)
  exact absurd (h1910.symm.trans h1838) (by decide)
  exact absurd (h1909.symm.trans h1837) (by decide)
  exact absurd (h1908.symm.trans h1835) (by decide)
  exact absurd (h1908.symm.trans h1836) (by decide)
  obtain ⟨w, hw, h1911⟩ := (S 7).2 h1839
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1912⟩ := (S 8).2 h1911
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1912.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1913⟩ := (S 15).2 h1912
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1913.symm.trans s0) (by decide)
  exact absurd (h1913.symm.trans h1838) (by decide)
  obtain ⟨w, hw, h1914⟩ := (S 14).2 h1911
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1915⟩ := (S 15).2 h1914
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1915.symm.trans s0) (by decide)
  exact absurd (h1915.symm.trans h1838) (by decide)
  exact absurd (h1914.symm.trans h1837) (by decide)
  obtain ⟨w, hw, h1916⟩ := (S 8).2 h1839
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1916.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1917⟩ := (S 15).2 h1916
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1917.symm.trans s0) (by decide)
  exact absurd (h1917.symm.trans h1838) (by decide)
  obtain ⟨w, hw, h1918⟩ := (S 17).1 h1406
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1918.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1919⟩ := (S 18).1 h1918
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1919.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1920⟩ := (S 19).1 h1919
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1920.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1921⟩ := (S 20).1 h1920
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1921.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1922⟩ := (S 21).1 h1921
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1922.symm.trans s1) (by decide)
  obtain ⟨w, hw, h1923⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  obtain ⟨w, hw, h1924⟩ := (S 1).2 h1923
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1925⟩ := (S 2).2 h1924
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1926⟩ := (S 4).2 h1925
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1927⟩ := (S 5).2 h1926
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1928⟩ := (S 6).2 h1927
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1929⟩ := (S 7).2 h1928
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1930⟩ := (S 8).2 h1929
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1930.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1931⟩ := (S 15).2 h1930
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1931.symm.trans s0) (by decide)
  exact absurd (h1931.symm.trans h1922) (by decide)
  obtain ⟨w, hw, h1932⟩ := (S 14).2 h1929
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1933⟩ := (S 15).2 h1932
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1933.symm.trans s0) (by decide)
  exact absurd (h1933.symm.trans h1922) (by decide)
  exact absurd (h1932.symm.trans h1921) (by decide)
  obtain ⟨w, hw, h1934⟩ := (S 13).2 h1928
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1935⟩ := (S 14).2 h1934
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1936⟩ := (S 15).2 h1935
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1936.symm.trans s0) (by decide)
  exact absurd (h1936.symm.trans h1922) (by decide)
  exact absurd (h1935.symm.trans h1921) (by decide)
  exact absurd (h1934.symm.trans h1919) (by decide)
  exact absurd (h1934.symm.trans h1920) (by decide)
  obtain ⟨w, hw, h1937⟩ := (S 12).2 h1927
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1938⟩ := (S 13).2 h1937
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1939⟩ := (S 14).2 h1938
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1940⟩ := (S 15).2 h1939
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1940.symm.trans s0) (by decide)
  exact absurd (h1940.symm.trans h1922) (by decide)
  exact absurd (h1939.symm.trans h1921) (by decide)
  exact absurd (h1938.symm.trans h1919) (by decide)
  exact absurd (h1938.symm.trans h1920) (by decide)
  exact absurd (h1937.symm.trans h1919) (by decide)
  obtain ⟨w, hw, h1941⟩ := (S 11).2 h1926
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1942⟩ := (S 5).2 h1941
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1943⟩ := (S 6).2 h1942
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1944⟩ := (S 7).2 h1943
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1945⟩ := (S 8).2 h1944
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1945.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1946⟩ := (S 15).2 h1945
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1946.symm.trans s0) (by decide)
  exact absurd (h1946.symm.trans h1922) (by decide)
  obtain ⟨w, hw, h1947⟩ := (S 14).2 h1944
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1948⟩ := (S 15).2 h1947
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1948.symm.trans s0) (by decide)
  exact absurd (h1948.symm.trans h1922) (by decide)
  exact absurd (h1947.symm.trans h1921) (by decide)
  obtain ⟨w, hw, h1949⟩ := (S 13).2 h1943
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1950⟩ := (S 14).2 h1949
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1951⟩ := (S 15).2 h1950
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1951.symm.trans s0) (by decide)
  exact absurd (h1951.symm.trans h1922) (by decide)
  exact absurd (h1950.symm.trans h1921) (by decide)
  exact absurd (h1949.symm.trans h1919) (by decide)
  exact absurd (h1949.symm.trans h1920) (by decide)
  obtain ⟨w, hw, h1952⟩ := (S 12).2 h1942
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1953⟩ := (S 13).2 h1952
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1954⟩ := (S 14).2 h1953
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1955⟩ := (S 15).2 h1954
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1955.symm.trans s0) (by decide)
  exact absurd (h1955.symm.trans h1922) (by decide)
  exact absurd (h1954.symm.trans h1921) (by decide)
  exact absurd (h1953.symm.trans h1919) (by decide)
  exact absurd (h1953.symm.trans h1920) (by decide)
  exact absurd (h1952.symm.trans h1919) (by decide)
  obtain ⟨w, hw, h1956⟩ := (S 12).2 h1941
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1957⟩ := (S 13).2 h1956
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1958⟩ := (S 14).2 h1957
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1959⟩ := (S 15).2 h1958
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1959.symm.trans s0) (by decide)
  exact absurd (h1959.symm.trans h1922) (by decide)
  exact absurd (h1958.symm.trans h1921) (by decide)
  exact absurd (h1957.symm.trans h1919) (by decide)
  exact absurd (h1957.symm.trans h1920) (by decide)
  exact absurd (h1956.symm.trans h1919) (by decide)
  exact absurd (h1941.symm.trans h1918) (by decide)
  exact absurd (h1925.symm.trans h1405) (by decide)
  exact absurd (h1924.symm.trans h1) (by decide)
  obtain ⟨w, hw, h1960⟩ := (S 2).2 h1923
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1961⟩ := (S 4).2 h1960
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1962⟩ := (S 5).2 h1961
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1963⟩ := (S 6).2 h1962
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1964⟩ := (S 7).2 h1963
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1965⟩ := (S 8).2 h1964
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1965.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1966⟩ := (S 15).2 h1965
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1966.symm.trans s0) (by decide)
  exact absurd (h1966.symm.trans h1922) (by decide)
  obtain ⟨w, hw, h1967⟩ := (S 14).2 h1964
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1968⟩ := (S 15).2 h1967
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1968.symm.trans s0) (by decide)
  exact absurd (h1968.symm.trans h1922) (by decide)
  exact absurd (h1967.symm.trans h1921) (by decide)
  obtain ⟨w, hw, h1969⟩ := (S 13).2 h1963
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1970⟩ := (S 14).2 h1969
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1971⟩ := (S 15).2 h1970
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1971.symm.trans s0) (by decide)
  exact absurd (h1971.symm.trans h1922) (by decide)
  exact absurd (h1970.symm.trans h1921) (by decide)
  exact absurd (h1969.symm.trans h1919) (by decide)
  exact absurd (h1969.symm.trans h1920) (by decide)
  obtain ⟨w, hw, h1972⟩ := (S 12).2 h1962
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1973⟩ := (S 13).2 h1972
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1974⟩ := (S 14).2 h1973
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1975⟩ := (S 15).2 h1974
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1975.symm.trans s0) (by decide)
  exact absurd (h1975.symm.trans h1922) (by decide)
  exact absurd (h1974.symm.trans h1921) (by decide)
  exact absurd (h1973.symm.trans h1919) (by decide)
  exact absurd (h1973.symm.trans h1920) (by decide)
  exact absurd (h1972.symm.trans h1919) (by decide)
  obtain ⟨w, hw, h1976⟩ := (S 11).2 h1961
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1977⟩ := (S 5).2 h1976
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1978⟩ := (S 6).2 h1977
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1979⟩ := (S 7).2 h1978
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1980⟩ := (S 8).2 h1979
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1980.symm.trans s0) (by decide)
  obtain ⟨w, hw, h1981⟩ := (S 15).2 h1980
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1981.symm.trans s0) (by decide)
  exact absurd (h1981.symm.trans h1922) (by decide)
  obtain ⟨w, hw, h1982⟩ := (S 14).2 h1979
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1983⟩ := (S 15).2 h1982
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1983.symm.trans s0) (by decide)
  exact absurd (h1983.symm.trans h1922) (by decide)
  exact absurd (h1982.symm.trans h1921) (by decide)
  obtain ⟨w, hw, h1984⟩ := (S 13).2 h1978
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1985⟩ := (S 14).2 h1984
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1986⟩ := (S 15).2 h1985
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1986.symm.trans s0) (by decide)
  exact absurd (h1986.symm.trans h1922) (by decide)
  exact absurd (h1985.symm.trans h1921) (by decide)
  exact absurd (h1984.symm.trans h1919) (by decide)
  exact absurd (h1984.symm.trans h1920) (by decide)
  obtain ⟨w, hw, h1987⟩ := (S 12).2 h1977
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1988⟩ := (S 13).2 h1987
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1989⟩ := (S 14).2 h1988
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1990⟩ := (S 15).2 h1989
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1990.symm.trans s0) (by decide)
  exact absurd (h1990.symm.trans h1922) (by decide)
  exact absurd (h1989.symm.trans h1921) (by decide)
  exact absurd (h1988.symm.trans h1919) (by decide)
  exact absurd (h1988.symm.trans h1920) (by decide)
  exact absurd (h1987.symm.trans h1919) (by decide)
  obtain ⟨w, hw, h1991⟩ := (S 12).2 h1976
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1992⟩ := (S 13).2 h1991
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h1993⟩ := (S 14).2 h1992
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1994⟩ := (S 15).2 h1993
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1994.symm.trans s0) (by decide)
  exact absurd (h1994.symm.trans h1922) (by decide)
  exact absurd (h1993.symm.trans h1921) (by decide)
  exact absurd (h1992.symm.trans h1919) (by decide)
  exact absurd (h1992.symm.trans h1920) (by decide)
  exact absurd (h1991.symm.trans h1919) (by decide)
  exact absurd (h1976.symm.trans h1918) (by decide)
  exact absurd (h1960.symm.trans h1405) (by decide)
  obtain ⟨w, hw, h1995⟩ := (S 4).2 h1923
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1996⟩ := (S 5).2 h1995
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1997⟩ := (S 6).2 h1996
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1998⟩ := (S 7).2 h1997
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h1999⟩ := (S 8).2 h1998
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h1999.symm.trans s0) (by decide)
  obtain ⟨w, hw, h2000⟩ := (S 15).2 h1999
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2000.symm.trans s0) (by decide)
  exact absurd (h2000.symm.trans h1922) (by decide)
  obtain ⟨w, hw, h2001⟩ := (S 14).2 h1998
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2002⟩ := (S 15).2 h2001
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2002.symm.trans s0) (by decide)
  exact absurd (h2002.symm.trans h1922) (by decide)
  exact absurd (h2001.symm.trans h1921) (by decide)
  obtain ⟨w, hw, h2003⟩ := (S 13).2 h1997
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2004⟩ := (S 14).2 h2003
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2005⟩ := (S 15).2 h2004
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2005.symm.trans s0) (by decide)
  exact absurd (h2005.symm.trans h1922) (by decide)
  exact absurd (h2004.symm.trans h1921) (by decide)
  exact absurd (h2003.symm.trans h1919) (by decide)
  exact absurd (h2003.symm.trans h1920) (by decide)
  obtain ⟨w, hw, h2006⟩ := (S 12).2 h1996
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2007⟩ := (S 13).2 h2006
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2008⟩ := (S 14).2 h2007
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2009⟩ := (S 15).2 h2008
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2009.symm.trans s0) (by decide)
  exact absurd (h2009.symm.trans h1922) (by decide)
  exact absurd (h2008.symm.trans h1921) (by decide)
  exact absurd (h2007.symm.trans h1919) (by decide)
  exact absurd (h2007.symm.trans h1920) (by decide)
  exact absurd (h2006.symm.trans h1919) (by decide)
  obtain ⟨w, hw, h2010⟩ := (S 11).2 h1995
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2011⟩ := (S 5).2 h2010
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2012⟩ := (S 6).2 h2011
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2013⟩ := (S 7).2 h2012
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2014⟩ := (S 8).2 h2013
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2014.symm.trans s0) (by decide)
  obtain ⟨w, hw, h2015⟩ := (S 15).2 h2014
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2015.symm.trans s0) (by decide)
  exact absurd (h2015.symm.trans h1922) (by decide)
  obtain ⟨w, hw, h2016⟩ := (S 14).2 h2013
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2017⟩ := (S 15).2 h2016
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2017.symm.trans s0) (by decide)
  exact absurd (h2017.symm.trans h1922) (by decide)
  exact absurd (h2016.symm.trans h1921) (by decide)
  obtain ⟨w, hw, h2018⟩ := (S 13).2 h2012
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2019⟩ := (S 14).2 h2018
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2020⟩ := (S 15).2 h2019
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2020.symm.trans s0) (by decide)
  exact absurd (h2020.symm.trans h1922) (by decide)
  exact absurd (h2019.symm.trans h1921) (by decide)
  exact absurd (h2018.symm.trans h1919) (by decide)
  exact absurd (h2018.symm.trans h1920) (by decide)
  obtain ⟨w, hw, h2021⟩ := (S 12).2 h2011
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2022⟩ := (S 13).2 h2021
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2023⟩ := (S 14).2 h2022
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2024⟩ := (S 15).2 h2023
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2024.symm.trans s0) (by decide)
  exact absurd (h2024.symm.trans h1922) (by decide)
  exact absurd (h2023.symm.trans h1921) (by decide)
  exact absurd (h2022.symm.trans h1919) (by decide)
  exact absurd (h2022.symm.trans h1920) (by decide)
  exact absurd (h2021.symm.trans h1919) (by decide)
  obtain ⟨w, hw, h2025⟩ := (S 12).2 h2010
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2026⟩ := (S 13).2 h2025
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2027⟩ := (S 14).2 h2026
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2028⟩ := (S 15).2 h2027
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2028.symm.trans s0) (by decide)
  exact absurd (h2028.symm.trans h1922) (by decide)
  exact absurd (h2027.symm.trans h1921) (by decide)
  exact absurd (h2026.symm.trans h1919) (by decide)
  exact absurd (h2026.symm.trans h1920) (by decide)
  exact absurd (h2025.symm.trans h1919) (by decide)
  exact absurd (h2010.symm.trans h1918) (by decide)
  obtain ⟨w, hw, h2029⟩ := (S 5).2 h1923
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2030⟩ := (S 6).2 h2029
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2031⟩ := (S 7).2 h2030
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2032⟩ := (S 8).2 h2031
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2032.symm.trans s0) (by decide)
  obtain ⟨w, hw, h2033⟩ := (S 15).2 h2032
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2033.symm.trans s0) (by decide)
  exact absurd (h2033.symm.trans h1922) (by decide)
  obtain ⟨w, hw, h2034⟩ := (S 14).2 h2031
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2035⟩ := (S 15).2 h2034
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2035.symm.trans s0) (by decide)
  exact absurd (h2035.symm.trans h1922) (by decide)
  exact absurd (h2034.symm.trans h1921) (by decide)
  obtain ⟨w, hw, h2036⟩ := (S 13).2 h2030
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2037⟩ := (S 14).2 h2036
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2038⟩ := (S 15).2 h2037
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2038.symm.trans s0) (by decide)
  exact absurd (h2038.symm.trans h1922) (by decide)
  exact absurd (h2037.symm.trans h1921) (by decide)
  exact absurd (h2036.symm.trans h1919) (by decide)
  exact absurd (h2036.symm.trans h1920) (by decide)
  obtain ⟨w, hw, h2039⟩ := (S 12).2 h2029
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2040⟩ := (S 13).2 h2039
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2041⟩ := (S 14).2 h2040
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2042⟩ := (S 15).2 h2041
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2042.symm.trans s0) (by decide)
  exact absurd (h2042.symm.trans h1922) (by decide)
  exact absurd (h2041.symm.trans h1921) (by decide)
  exact absurd (h2040.symm.trans h1919) (by decide)
  exact absurd (h2040.symm.trans h1920) (by decide)
  exact absurd (h2039.symm.trans h1919) (by decide)
  obtain ⟨w, hw, h2043⟩ := (S 6).2 h1923
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2044⟩ := (S 7).2 h2043
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2045⟩ := (S 8).2 h2044
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2045.symm.trans s0) (by decide)
  obtain ⟨w, hw, h2046⟩ := (S 15).2 h2045
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2046.symm.trans s0) (by decide)
  exact absurd (h2046.symm.trans h1922) (by decide)
  obtain ⟨w, hw, h2047⟩ := (S 14).2 h2044
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2048⟩ := (S 15).2 h2047
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2048.symm.trans s0) (by decide)
  exact absurd (h2048.symm.trans h1922) (by decide)
  exact absurd (h2047.symm.trans h1921) (by decide)
  obtain ⟨w, hw, h2049⟩ := (S 13).2 h2043
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2050⟩ := (S 14).2 h2049
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2051⟩ := (S 15).2 h2050
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2051.symm.trans s0) (by decide)
  exact absurd (h2051.symm.trans h1922) (by decide)
  exact absurd (h2050.symm.trans h1921) (by decide)
  exact absurd (h2049.symm.trans h1919) (by decide)
  exact absurd (h2049.symm.trans h1920) (by decide)
  obtain ⟨w, hw, h2052⟩ := (S 7).2 h1923
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2053⟩ := (S 8).2 h2052
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2053.symm.trans s0) (by decide)
  obtain ⟨w, hw, h2054⟩ := (S 15).2 h2053
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2054.symm.trans s0) (by decide)
  exact absurd (h2054.symm.trans h1922) (by decide)
  obtain ⟨w, hw, h2055⟩ := (S 14).2 h2052
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2056⟩ := (S 15).2 h2055
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2056.symm.trans s0) (by decide)
  exact absurd (h2056.symm.trans h1922) (by decide)
  exact absurd (h2055.symm.trans h1921) (by decide)
  obtain ⟨w, hw, h2057⟩ := (S 8).2 h1923
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2057.symm.trans s0) (by decide)
  obtain ⟨w, hw, h2058⟩ := (S 15).2 h2057
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2058.symm.trans s0) (by decide)
  exact absurd (h2058.symm.trans h1922) (by decide)
  obtain ⟨w, hw, h2059⟩ := (S 16).1 h1405
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2059.symm.trans s1) (by decide)
  obtain ⟨w, hw, h2060⟩ := (S 17).1 h2059
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2060.symm.trans s1) (by decide)
  obtain ⟨w, hw, h2061⟩ := (S 18).1 h2060
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2061.symm.trans s1) (by decide)
  obtain ⟨w, hw, h2062⟩ := (S 19).1 h2061
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2062.symm.trans s1) (by decide)
  obtain ⟨w, hw, h2063⟩ := (S 20).1 h2062
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2063.symm.trans s1) (by decide)
  obtain ⟨w, hw, h2064⟩ := (S 21).1 h2063
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2064.symm.trans s1) (by decide)
  obtain ⟨w, hw, h2065⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  obtain ⟨w, hw, h2066⟩ := (S 1).2 h2065
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2067⟩ := (S 2).2 h2066
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2068⟩ := (S 4).2 h2067
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2069⟩ := (S 5).2 h2068
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2070⟩ := (S 6).2 h2069
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2071⟩ := (S 7).2 h2070
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2072⟩ := (S 8).2 h2071
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2072.symm.trans s0) (by decide)
  obtain ⟨w, hw, h2073⟩ := (S 15).2 h2072
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2073.symm.trans s0) (by decide)
  exact absurd (h2073.symm.trans h2064) (by decide)
  obtain ⟨w, hw, h2074⟩ := (S 14).2 h2071
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2075⟩ := (S 15).2 h2074
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2075.symm.trans s0) (by decide)
  exact absurd (h2075.symm.trans h2064) (by decide)
  exact absurd (h2074.symm.trans h2063) (by decide)
  obtain ⟨w, hw, h2076⟩ := (S 13).2 h2070
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2077⟩ := (S 14).2 h2076
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2078⟩ := (S 15).2 h2077
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2078.symm.trans s0) (by decide)
  exact absurd (h2078.symm.trans h2064) (by decide)
  exact absurd (h2077.symm.trans h2063) (by decide)
  exact absurd (h2076.symm.trans h2061) (by decide)
  exact absurd (h2076.symm.trans h2062) (by decide)
  obtain ⟨w, hw, h2079⟩ := (S 12).2 h2069
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2080⟩ := (S 13).2 h2079
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2081⟩ := (S 14).2 h2080
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2082⟩ := (S 15).2 h2081
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2082.symm.trans s0) (by decide)
  exact absurd (h2082.symm.trans h2064) (by decide)
  exact absurd (h2081.symm.trans h2063) (by decide)
  exact absurd (h2080.symm.trans h2061) (by decide)
  exact absurd (h2080.symm.trans h2062) (by decide)
  exact absurd (h2079.symm.trans h2061) (by decide)
  obtain ⟨w, hw, h2083⟩ := (S 11).2 h2068
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2084⟩ := (S 5).2 h2083
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2085⟩ := (S 6).2 h2084
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2086⟩ := (S 7).2 h2085
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2087⟩ := (S 8).2 h2086
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2087.symm.trans s0) (by decide)
  obtain ⟨w, hw, h2088⟩ := (S 15).2 h2087
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2088.symm.trans s0) (by decide)
  exact absurd (h2088.symm.trans h2064) (by decide)
  obtain ⟨w, hw, h2089⟩ := (S 14).2 h2086
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2090⟩ := (S 15).2 h2089
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2090.symm.trans s0) (by decide)
  exact absurd (h2090.symm.trans h2064) (by decide)
  exact absurd (h2089.symm.trans h2063) (by decide)
  obtain ⟨w, hw, h2091⟩ := (S 13).2 h2085
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2092⟩ := (S 14).2 h2091
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2093⟩ := (S 15).2 h2092
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2093.symm.trans s0) (by decide)
  exact absurd (h2093.symm.trans h2064) (by decide)
  exact absurd (h2092.symm.trans h2063) (by decide)
  exact absurd (h2091.symm.trans h2061) (by decide)
  exact absurd (h2091.symm.trans h2062) (by decide)
  obtain ⟨w, hw, h2094⟩ := (S 12).2 h2084
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2095⟩ := (S 13).2 h2094
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2096⟩ := (S 14).2 h2095
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2097⟩ := (S 15).2 h2096
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2097.symm.trans s0) (by decide)
  exact absurd (h2097.symm.trans h2064) (by decide)
  exact absurd (h2096.symm.trans h2063) (by decide)
  exact absurd (h2095.symm.trans h2061) (by decide)
  exact absurd (h2095.symm.trans h2062) (by decide)
  exact absurd (h2094.symm.trans h2061) (by decide)
  obtain ⟨w, hw, h2098⟩ := (S 12).2 h2083
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2099⟩ := (S 13).2 h2098
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2100⟩ := (S 14).2 h2099
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2101⟩ := (S 15).2 h2100
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2101.symm.trans s0) (by decide)
  exact absurd (h2101.symm.trans h2064) (by decide)
  exact absurd (h2100.symm.trans h2063) (by decide)
  exact absurd (h2099.symm.trans h2061) (by decide)
  exact absurd (h2099.symm.trans h2062) (by decide)
  exact absurd (h2098.symm.trans h2061) (by decide)
  exact absurd (h2083.symm.trans h2060) (by decide)
  obtain ⟨w, hw, h2102⟩ := (S 10).2 h2067
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2103⟩ := (S 11).2 h2102
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2104⟩ := (S 5).2 h2103
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2105⟩ := (S 6).2 h2104
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2106⟩ := (S 7).2 h2105
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2107⟩ := (S 8).2 h2106
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2107.symm.trans s0) (by decide)
  obtain ⟨w, hw, h2108⟩ := (S 15).2 h2107
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2108.symm.trans s0) (by decide)
  exact absurd (h2108.symm.trans h2064) (by decide)
  obtain ⟨w, hw, h2109⟩ := (S 14).2 h2106
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2110⟩ := (S 15).2 h2109
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2110.symm.trans s0) (by decide)
  exact absurd (h2110.symm.trans h2064) (by decide)
  exact absurd (h2109.symm.trans h2063) (by decide)
  obtain ⟨w, hw, h2111⟩ := (S 13).2 h2105
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2112⟩ := (S 14).2 h2111
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2113⟩ := (S 15).2 h2112
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2113.symm.trans s0) (by decide)
  exact absurd (h2113.symm.trans h2064) (by decide)
  exact absurd (h2112.symm.trans h2063) (by decide)
  exact absurd (h2111.symm.trans h2061) (by decide)
  exact absurd (h2111.symm.trans h2062) (by decide)
  obtain ⟨w, hw, h2114⟩ := (S 12).2 h2104
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2115⟩ := (S 13).2 h2114
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2116⟩ := (S 14).2 h2115
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2117⟩ := (S 15).2 h2116
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2117.symm.trans s0) (by decide)
  exact absurd (h2117.symm.trans h2064) (by decide)
  exact absurd (h2116.symm.trans h2063) (by decide)
  exact absurd (h2115.symm.trans h2061) (by decide)
  exact absurd (h2115.symm.trans h2062) (by decide)
  exact absurd (h2114.symm.trans h2061) (by decide)
  obtain ⟨w, hw, h2118⟩ := (S 12).2 h2103
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2119⟩ := (S 13).2 h2118
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2120⟩ := (S 14).2 h2119
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2121⟩ := (S 15).2 h2120
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2121.symm.trans s0) (by decide)
  exact absurd (h2121.symm.trans h2064) (by decide)
  exact absurd (h2120.symm.trans h2063) (by decide)
  exact absurd (h2119.symm.trans h2061) (by decide)
  exact absurd (h2119.symm.trans h2062) (by decide)
  exact absurd (h2118.symm.trans h2061) (by decide)
  exact absurd (h2103.symm.trans h2060) (by decide)
  exact absurd (h2102.symm.trans h2059) (by decide)
  exact absurd (h2066.symm.trans h1) (by decide)
  obtain ⟨w, hw, h2122⟩ := (S 2).2 h2065
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2123⟩ := (S 4).2 h2122
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2124⟩ := (S 5).2 h2123
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2125⟩ := (S 6).2 h2124
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2126⟩ := (S 7).2 h2125
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2127⟩ := (S 8).2 h2126
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2127.symm.trans s0) (by decide)
  obtain ⟨w, hw, h2128⟩ := (S 15).2 h2127
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2128.symm.trans s0) (by decide)
  exact absurd (h2128.symm.trans h2064) (by decide)
  obtain ⟨w, hw, h2129⟩ := (S 14).2 h2126
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2130⟩ := (S 15).2 h2129
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2130.symm.trans s0) (by decide)
  exact absurd (h2130.symm.trans h2064) (by decide)
  exact absurd (h2129.symm.trans h2063) (by decide)
  obtain ⟨w, hw, h2131⟩ := (S 13).2 h2125
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2132⟩ := (S 14).2 h2131
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2133⟩ := (S 15).2 h2132
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2133.symm.trans s0) (by decide)
  exact absurd (h2133.symm.trans h2064) (by decide)
  exact absurd (h2132.symm.trans h2063) (by decide)
  exact absurd (h2131.symm.trans h2061) (by decide)
  exact absurd (h2131.symm.trans h2062) (by decide)
  obtain ⟨w, hw, h2134⟩ := (S 12).2 h2124
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2135⟩ := (S 13).2 h2134
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2136⟩ := (S 14).2 h2135
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2137⟩ := (S 15).2 h2136
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2137.symm.trans s0) (by decide)
  exact absurd (h2137.symm.trans h2064) (by decide)
  exact absurd (h2136.symm.trans h2063) (by decide)
  exact absurd (h2135.symm.trans h2061) (by decide)
  exact absurd (h2135.symm.trans h2062) (by decide)
  exact absurd (h2134.symm.trans h2061) (by decide)
  obtain ⟨w, hw, h2138⟩ := (S 11).2 h2123
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2139⟩ := (S 5).2 h2138
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2140⟩ := (S 6).2 h2139
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2141⟩ := (S 7).2 h2140
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2142⟩ := (S 8).2 h2141
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2142.symm.trans s0) (by decide)
  obtain ⟨w, hw, h2143⟩ := (S 15).2 h2142
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2143.symm.trans s0) (by decide)
  exact absurd (h2143.symm.trans h2064) (by decide)
  obtain ⟨w, hw, h2144⟩ := (S 14).2 h2141
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2145⟩ := (S 15).2 h2144
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2145.symm.trans s0) (by decide)
  exact absurd (h2145.symm.trans h2064) (by decide)
  exact absurd (h2144.symm.trans h2063) (by decide)
  obtain ⟨w, hw, h2146⟩ := (S 13).2 h2140
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2147⟩ := (S 14).2 h2146
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2148⟩ := (S 15).2 h2147
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2148.symm.trans s0) (by decide)
  exact absurd (h2148.symm.trans h2064) (by decide)
  exact absurd (h2147.symm.trans h2063) (by decide)
  exact absurd (h2146.symm.trans h2061) (by decide)
  exact absurd (h2146.symm.trans h2062) (by decide)
  obtain ⟨w, hw, h2149⟩ := (S 12).2 h2139
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2150⟩ := (S 13).2 h2149
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2151⟩ := (S 14).2 h2150
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2152⟩ := (S 15).2 h2151
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2152.symm.trans s0) (by decide)
  exact absurd (h2152.symm.trans h2064) (by decide)
  exact absurd (h2151.symm.trans h2063) (by decide)
  exact absurd (h2150.symm.trans h2061) (by decide)
  exact absurd (h2150.symm.trans h2062) (by decide)
  exact absurd (h2149.symm.trans h2061) (by decide)
  obtain ⟨w, hw, h2153⟩ := (S 12).2 h2138
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2154⟩ := (S 13).2 h2153
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2155⟩ := (S 14).2 h2154
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2156⟩ := (S 15).2 h2155
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2156.symm.trans s0) (by decide)
  exact absurd (h2156.symm.trans h2064) (by decide)
  exact absurd (h2155.symm.trans h2063) (by decide)
  exact absurd (h2154.symm.trans h2061) (by decide)
  exact absurd (h2154.symm.trans h2062) (by decide)
  exact absurd (h2153.symm.trans h2061) (by decide)
  exact absurd (h2138.symm.trans h2060) (by decide)
  obtain ⟨w, hw, h2157⟩ := (S 10).2 h2122
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2158⟩ := (S 11).2 h2157
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2159⟩ := (S 5).2 h2158
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2160⟩ := (S 6).2 h2159
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2161⟩ := (S 7).2 h2160
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2162⟩ := (S 8).2 h2161
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2162.symm.trans s0) (by decide)
  obtain ⟨w, hw, h2163⟩ := (S 15).2 h2162
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2163.symm.trans s0) (by decide)
  exact absurd (h2163.symm.trans h2064) (by decide)
  obtain ⟨w, hw, h2164⟩ := (S 14).2 h2161
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2165⟩ := (S 15).2 h2164
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2165.symm.trans s0) (by decide)
  exact absurd (h2165.symm.trans h2064) (by decide)
  exact absurd (h2164.symm.trans h2063) (by decide)
  obtain ⟨w, hw, h2166⟩ := (S 13).2 h2160
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2167⟩ := (S 14).2 h2166
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2168⟩ := (S 15).2 h2167
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2168.symm.trans s0) (by decide)
  exact absurd (h2168.symm.trans h2064) (by decide)
  exact absurd (h2167.symm.trans h2063) (by decide)
  exact absurd (h2166.symm.trans h2061) (by decide)
  exact absurd (h2166.symm.trans h2062) (by decide)
  obtain ⟨w, hw, h2169⟩ := (S 12).2 h2159
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2170⟩ := (S 13).2 h2169
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2171⟩ := (S 14).2 h2170
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2172⟩ := (S 15).2 h2171
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2172.symm.trans s0) (by decide)
  exact absurd (h2172.symm.trans h2064) (by decide)
  exact absurd (h2171.symm.trans h2063) (by decide)
  exact absurd (h2170.symm.trans h2061) (by decide)
  exact absurd (h2170.symm.trans h2062) (by decide)
  exact absurd (h2169.symm.trans h2061) (by decide)
  obtain ⟨w, hw, h2173⟩ := (S 12).2 h2158
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2174⟩ := (S 13).2 h2173
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2175⟩ := (S 14).2 h2174
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2176⟩ := (S 15).2 h2175
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2176.symm.trans s0) (by decide)
  exact absurd (h2176.symm.trans h2064) (by decide)
  exact absurd (h2175.symm.trans h2063) (by decide)
  exact absurd (h2174.symm.trans h2061) (by decide)
  exact absurd (h2174.symm.trans h2062) (by decide)
  exact absurd (h2173.symm.trans h2061) (by decide)
  exact absurd (h2158.symm.trans h2060) (by decide)
  exact absurd (h2157.symm.trans h2059) (by decide)
  obtain ⟨w, hw, h2177⟩ := (S 4).2 h2065
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2178⟩ := (S 5).2 h2177
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2179⟩ := (S 6).2 h2178
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2180⟩ := (S 7).2 h2179
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2181⟩ := (S 8).2 h2180
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2181.symm.trans s0) (by decide)
  obtain ⟨w, hw, h2182⟩ := (S 15).2 h2181
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2182.symm.trans s0) (by decide)
  exact absurd (h2182.symm.trans h2064) (by decide)
  obtain ⟨w, hw, h2183⟩ := (S 14).2 h2180
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2184⟩ := (S 15).2 h2183
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2184.symm.trans s0) (by decide)
  exact absurd (h2184.symm.trans h2064) (by decide)
  exact absurd (h2183.symm.trans h2063) (by decide)
  obtain ⟨w, hw, h2185⟩ := (S 13).2 h2179
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2186⟩ := (S 14).2 h2185
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2187⟩ := (S 15).2 h2186
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2187.symm.trans s0) (by decide)
  exact absurd (h2187.symm.trans h2064) (by decide)
  exact absurd (h2186.symm.trans h2063) (by decide)
  exact absurd (h2185.symm.trans h2061) (by decide)
  exact absurd (h2185.symm.trans h2062) (by decide)
  obtain ⟨w, hw, h2188⟩ := (S 12).2 h2178
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2189⟩ := (S 13).2 h2188
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2190⟩ := (S 14).2 h2189
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2191⟩ := (S 15).2 h2190
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2191.symm.trans s0) (by decide)
  exact absurd (h2191.symm.trans h2064) (by decide)
  exact absurd (h2190.symm.trans h2063) (by decide)
  exact absurd (h2189.symm.trans h2061) (by decide)
  exact absurd (h2189.symm.trans h2062) (by decide)
  exact absurd (h2188.symm.trans h2061) (by decide)
  obtain ⟨w, hw, h2192⟩ := (S 11).2 h2177
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2193⟩ := (S 5).2 h2192
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2194⟩ := (S 6).2 h2193
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2195⟩ := (S 7).2 h2194
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2196⟩ := (S 8).2 h2195
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2196.symm.trans s0) (by decide)
  obtain ⟨w, hw, h2197⟩ := (S 15).2 h2196
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2197.symm.trans s0) (by decide)
  exact absurd (h2197.symm.trans h2064) (by decide)
  obtain ⟨w, hw, h2198⟩ := (S 14).2 h2195
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2199⟩ := (S 15).2 h2198
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2199.symm.trans s0) (by decide)
  exact absurd (h2199.symm.trans h2064) (by decide)
  exact absurd (h2198.symm.trans h2063) (by decide)
  obtain ⟨w, hw, h2200⟩ := (S 13).2 h2194
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2201⟩ := (S 14).2 h2200
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2202⟩ := (S 15).2 h2201
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2202.symm.trans s0) (by decide)
  exact absurd (h2202.symm.trans h2064) (by decide)
  exact absurd (h2201.symm.trans h2063) (by decide)
  exact absurd (h2200.symm.trans h2061) (by decide)
  exact absurd (h2200.symm.trans h2062) (by decide)
  obtain ⟨w, hw, h2203⟩ := (S 12).2 h2193
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2204⟩ := (S 13).2 h2203
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2205⟩ := (S 14).2 h2204
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2206⟩ := (S 15).2 h2205
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2206.symm.trans s0) (by decide)
  exact absurd (h2206.symm.trans h2064) (by decide)
  exact absurd (h2205.symm.trans h2063) (by decide)
  exact absurd (h2204.symm.trans h2061) (by decide)
  exact absurd (h2204.symm.trans h2062) (by decide)
  exact absurd (h2203.symm.trans h2061) (by decide)
  obtain ⟨w, hw, h2207⟩ := (S 12).2 h2192
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2208⟩ := (S 13).2 h2207
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2209⟩ := (S 14).2 h2208
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2210⟩ := (S 15).2 h2209
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2210.symm.trans s0) (by decide)
  exact absurd (h2210.symm.trans h2064) (by decide)
  exact absurd (h2209.symm.trans h2063) (by decide)
  exact absurd (h2208.symm.trans h2061) (by decide)
  exact absurd (h2208.symm.trans h2062) (by decide)
  exact absurd (h2207.symm.trans h2061) (by decide)
  exact absurd (h2192.symm.trans h2060) (by decide)
  obtain ⟨w, hw, h2211⟩ := (S 5).2 h2065
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2212⟩ := (S 6).2 h2211
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2213⟩ := (S 7).2 h2212
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2214⟩ := (S 8).2 h2213
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2214.symm.trans s0) (by decide)
  obtain ⟨w, hw, h2215⟩ := (S 15).2 h2214
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2215.symm.trans s0) (by decide)
  exact absurd (h2215.symm.trans h2064) (by decide)
  obtain ⟨w, hw, h2216⟩ := (S 14).2 h2213
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2217⟩ := (S 15).2 h2216
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2217.symm.trans s0) (by decide)
  exact absurd (h2217.symm.trans h2064) (by decide)
  exact absurd (h2216.symm.trans h2063) (by decide)
  obtain ⟨w, hw, h2218⟩ := (S 13).2 h2212
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2219⟩ := (S 14).2 h2218
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2220⟩ := (S 15).2 h2219
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2220.symm.trans s0) (by decide)
  exact absurd (h2220.symm.trans h2064) (by decide)
  exact absurd (h2219.symm.trans h2063) (by decide)
  exact absurd (h2218.symm.trans h2061) (by decide)
  exact absurd (h2218.symm.trans h2062) (by decide)
  obtain ⟨w, hw, h2221⟩ := (S 12).2 h2211
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2222⟩ := (S 13).2 h2221
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2223⟩ := (S 14).2 h2222
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2224⟩ := (S 15).2 h2223
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2224.symm.trans s0) (by decide)
  exact absurd (h2224.symm.trans h2064) (by decide)
  exact absurd (h2223.symm.trans h2063) (by decide)
  exact absurd (h2222.symm.trans h2061) (by decide)
  exact absurd (h2222.symm.trans h2062) (by decide)
  exact absurd (h2221.symm.trans h2061) (by decide)
  obtain ⟨w, hw, h2225⟩ := (S 6).2 h2065
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2226⟩ := (S 7).2 h2225
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2227⟩ := (S 8).2 h2226
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2227.symm.trans s0) (by decide)
  obtain ⟨w, hw, h2228⟩ := (S 15).2 h2227
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2228.symm.trans s0) (by decide)
  exact absurd (h2228.symm.trans h2064) (by decide)
  obtain ⟨w, hw, h2229⟩ := (S 14).2 h2226
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2230⟩ := (S 15).2 h2229
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2230.symm.trans s0) (by decide)
  exact absurd (h2230.symm.trans h2064) (by decide)
  exact absurd (h2229.symm.trans h2063) (by decide)
  obtain ⟨w, hw, h2231⟩ := (S 13).2 h2225
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2232⟩ := (S 14).2 h2231
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2233⟩ := (S 15).2 h2232
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2233.symm.trans s0) (by decide)
  exact absurd (h2233.symm.trans h2064) (by decide)
  exact absurd (h2232.symm.trans h2063) (by decide)
  exact absurd (h2231.symm.trans h2061) (by decide)
  exact absurd (h2231.symm.trans h2062) (by decide)
  obtain ⟨w, hw, h2234⟩ := (S 7).2 h2065
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2235⟩ := (S 8).2 h2234
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2235.symm.trans s0) (by decide)
  obtain ⟨w, hw, h2236⟩ := (S 15).2 h2235
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2236.symm.trans s0) (by decide)
  exact absurd (h2236.symm.trans h2064) (by decide)
  obtain ⟨w, hw, h2237⟩ := (S 14).2 h2234
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2238⟩ := (S 15).2 h2237
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2238.symm.trans s0) (by decide)
  exact absurd (h2238.symm.trans h2064) (by decide)
  exact absurd (h2237.symm.trans h2063) (by decide)
  obtain ⟨w, hw, h2239⟩ := (S 8).2 h2065
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2239.symm.trans s0) (by decide)
  obtain ⟨w, hw, h2240⟩ := (S 15).2 h2239
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2240.symm.trans s0) (by decide)
  exact absurd (h2240.symm.trans h2064) (by decide)
  obtain ⟨w, hw, h2241⟩ := (S 16).1 h1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2241.symm.trans s1) (by decide)
  obtain ⟨w, hw, h2242⟩ := (S 17).1 h2241
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2242.symm.trans s1) (by decide)
  obtain ⟨w, hw, h2243⟩ := (S 18).1 h2242
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2243.symm.trans s1) (by decide)
  obtain ⟨w, hw, h2244⟩ := (S 19).1 h2243
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2244.symm.trans s1) (by decide)
  obtain ⟨w, hw, h2245⟩ := (S 20).1 h2244
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2245.symm.trans s1) (by decide)
  obtain ⟨w, hw, h2246⟩ := (S 21).1 h2245
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2246.symm.trans s1) (by decide)
  obtain ⟨w, hw, h2247⟩ := (S 3).2 s1
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  obtain ⟨w, hw, h2248⟩ := (S 1).2 h2247
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2249⟩ := (S 2).2 h2248
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2250⟩ := (S 4).2 h2249
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2251⟩ := (S 5).2 h2250
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2252⟩ := (S 6).2 h2251
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2253⟩ := (S 7).2 h2252
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2254⟩ := (S 8).2 h2253
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2254.symm.trans s0) (by decide)
  obtain ⟨w, hw, h2255⟩ := (S 15).2 h2254
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2255.symm.trans s0) (by decide)
  exact absurd (h2255.symm.trans h2246) (by decide)
  obtain ⟨w, hw, h2256⟩ := (S 14).2 h2253
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2257⟩ := (S 15).2 h2256
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2257.symm.trans s0) (by decide)
  exact absurd (h2257.symm.trans h2246) (by decide)
  exact absurd (h2256.symm.trans h2245) (by decide)
  obtain ⟨w, hw, h2258⟩ := (S 13).2 h2252
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2259⟩ := (S 14).2 h2258
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2260⟩ := (S 15).2 h2259
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2260.symm.trans s0) (by decide)
  exact absurd (h2260.symm.trans h2246) (by decide)
  exact absurd (h2259.symm.trans h2245) (by decide)
  exact absurd (h2258.symm.trans h2243) (by decide)
  exact absurd (h2258.symm.trans h2244) (by decide)
  obtain ⟨w, hw, h2261⟩ := (S 12).2 h2251
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2262⟩ := (S 13).2 h2261
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2263⟩ := (S 14).2 h2262
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2264⟩ := (S 15).2 h2263
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2264.symm.trans s0) (by decide)
  exact absurd (h2264.symm.trans h2246) (by decide)
  exact absurd (h2263.symm.trans h2245) (by decide)
  exact absurd (h2262.symm.trans h2243) (by decide)
  exact absurd (h2262.symm.trans h2244) (by decide)
  exact absurd (h2261.symm.trans h2243) (by decide)
  obtain ⟨w, hw, h2265⟩ := (S 11).2 h2250
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2266⟩ := (S 5).2 h2265
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2267⟩ := (S 6).2 h2266
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2268⟩ := (S 7).2 h2267
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2269⟩ := (S 8).2 h2268
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2269.symm.trans s0) (by decide)
  obtain ⟨w, hw, h2270⟩ := (S 15).2 h2269
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2270.symm.trans s0) (by decide)
  exact absurd (h2270.symm.trans h2246) (by decide)
  obtain ⟨w, hw, h2271⟩ := (S 14).2 h2268
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2272⟩ := (S 15).2 h2271
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2272.symm.trans s0) (by decide)
  exact absurd (h2272.symm.trans h2246) (by decide)
  exact absurd (h2271.symm.trans h2245) (by decide)
  obtain ⟨w, hw, h2273⟩ := (S 13).2 h2267
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2274⟩ := (S 14).2 h2273
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2275⟩ := (S 15).2 h2274
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2275.symm.trans s0) (by decide)
  exact absurd (h2275.symm.trans h2246) (by decide)
  exact absurd (h2274.symm.trans h2245) (by decide)
  exact absurd (h2273.symm.trans h2243) (by decide)
  exact absurd (h2273.symm.trans h2244) (by decide)
  obtain ⟨w, hw, h2276⟩ := (S 12).2 h2266
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2277⟩ := (S 13).2 h2276
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2278⟩ := (S 14).2 h2277
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2279⟩ := (S 15).2 h2278
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2279.symm.trans s0) (by decide)
  exact absurd (h2279.symm.trans h2246) (by decide)
  exact absurd (h2278.symm.trans h2245) (by decide)
  exact absurd (h2277.symm.trans h2243) (by decide)
  exact absurd (h2277.symm.trans h2244) (by decide)
  exact absurd (h2276.symm.trans h2243) (by decide)
  obtain ⟨w, hw, h2280⟩ := (S 12).2 h2265
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2281⟩ := (S 13).2 h2280
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2282⟩ := (S 14).2 h2281
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2283⟩ := (S 15).2 h2282
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2283.symm.trans s0) (by decide)
  exact absurd (h2283.symm.trans h2246) (by decide)
  exact absurd (h2282.symm.trans h2245) (by decide)
  exact absurd (h2281.symm.trans h2243) (by decide)
  exact absurd (h2281.symm.trans h2244) (by decide)
  exact absurd (h2280.symm.trans h2243) (by decide)
  exact absurd (h2265.symm.trans h2242) (by decide)
  obtain ⟨w, hw, h2284⟩ := (S 10).2 h2249
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2285⟩ := (S 11).2 h2284
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2286⟩ := (S 5).2 h2285
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2287⟩ := (S 6).2 h2286
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2288⟩ := (S 7).2 h2287
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2289⟩ := (S 8).2 h2288
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2289.symm.trans s0) (by decide)
  obtain ⟨w, hw, h2290⟩ := (S 15).2 h2289
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2290.symm.trans s0) (by decide)
  exact absurd (h2290.symm.trans h2246) (by decide)
  obtain ⟨w, hw, h2291⟩ := (S 14).2 h2288
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2292⟩ := (S 15).2 h2291
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2292.symm.trans s0) (by decide)
  exact absurd (h2292.symm.trans h2246) (by decide)
  exact absurd (h2291.symm.trans h2245) (by decide)
  obtain ⟨w, hw, h2293⟩ := (S 13).2 h2287
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2294⟩ := (S 14).2 h2293
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2295⟩ := (S 15).2 h2294
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2295.symm.trans s0) (by decide)
  exact absurd (h2295.symm.trans h2246) (by decide)
  exact absurd (h2294.symm.trans h2245) (by decide)
  exact absurd (h2293.symm.trans h2243) (by decide)
  exact absurd (h2293.symm.trans h2244) (by decide)
  obtain ⟨w, hw, h2296⟩ := (S 12).2 h2286
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2297⟩ := (S 13).2 h2296
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2298⟩ := (S 14).2 h2297
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2299⟩ := (S 15).2 h2298
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2299.symm.trans s0) (by decide)
  exact absurd (h2299.symm.trans h2246) (by decide)
  exact absurd (h2298.symm.trans h2245) (by decide)
  exact absurd (h2297.symm.trans h2243) (by decide)
  exact absurd (h2297.symm.trans h2244) (by decide)
  exact absurd (h2296.symm.trans h2243) (by decide)
  obtain ⟨w, hw, h2300⟩ := (S 12).2 h2285
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2301⟩ := (S 13).2 h2300
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2302⟩ := (S 14).2 h2301
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2303⟩ := (S 15).2 h2302
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2303.symm.trans s0) (by decide)
  exact absurd (h2303.symm.trans h2246) (by decide)
  exact absurd (h2302.symm.trans h2245) (by decide)
  exact absurd (h2301.symm.trans h2243) (by decide)
  exact absurd (h2301.symm.trans h2244) (by decide)
  exact absurd (h2300.symm.trans h2243) (by decide)
  exact absurd (h2285.symm.trans h2242) (by decide)
  exact absurd (h2284.symm.trans h2241) (by decide)
  obtain ⟨w, hw, h2304⟩ := (S 9).2 h2248
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2305⟩ := (S 10).2 h2304
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2306⟩ := (S 11).2 h2305
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2307⟩ := (S 5).2 h2306
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2308⟩ := (S 6).2 h2307
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2309⟩ := (S 7).2 h2308
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2310⟩ := (S 8).2 h2309
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2310.symm.trans s0) (by decide)
  obtain ⟨w, hw, h2311⟩ := (S 15).2 h2310
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2311.symm.trans s0) (by decide)
  exact absurd (h2311.symm.trans h2246) (by decide)
  obtain ⟨w, hw, h2312⟩ := (S 14).2 h2309
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2313⟩ := (S 15).2 h2312
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2313.symm.trans s0) (by decide)
  exact absurd (h2313.symm.trans h2246) (by decide)
  exact absurd (h2312.symm.trans h2245) (by decide)
  obtain ⟨w, hw, h2314⟩ := (S 13).2 h2308
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2315⟩ := (S 14).2 h2314
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2316⟩ := (S 15).2 h2315
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2316.symm.trans s0) (by decide)
  exact absurd (h2316.symm.trans h2246) (by decide)
  exact absurd (h2315.symm.trans h2245) (by decide)
  exact absurd (h2314.symm.trans h2243) (by decide)
  exact absurd (h2314.symm.trans h2244) (by decide)
  obtain ⟨w, hw, h2317⟩ := (S 12).2 h2307
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2318⟩ := (S 13).2 h2317
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2319⟩ := (S 14).2 h2318
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2320⟩ := (S 15).2 h2319
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2320.symm.trans s0) (by decide)
  exact absurd (h2320.symm.trans h2246) (by decide)
  exact absurd (h2319.symm.trans h2245) (by decide)
  exact absurd (h2318.symm.trans h2243) (by decide)
  exact absurd (h2318.symm.trans h2244) (by decide)
  exact absurd (h2317.symm.trans h2243) (by decide)
  obtain ⟨w, hw, h2321⟩ := (S 12).2 h2306
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2322⟩ := (S 13).2 h2321
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2323⟩ := (S 14).2 h2322
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2324⟩ := (S 15).2 h2323
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2324.symm.trans s0) (by decide)
  exact absurd (h2324.symm.trans h2246) (by decide)
  exact absurd (h2323.symm.trans h2245) (by decide)
  exact absurd (h2322.symm.trans h2243) (by decide)
  exact absurd (h2322.symm.trans h2244) (by decide)
  exact absurd (h2321.symm.trans h2243) (by decide)
  exact absurd (h2306.symm.trans h2242) (by decide)
  exact absurd (h2305.symm.trans h2241) (by decide)
  exact absurd (h2304.symm.trans h1) (by decide)
  obtain ⟨w, hw, h2325⟩ := (S 2).2 h2247
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2326⟩ := (S 4).2 h2325
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2327⟩ := (S 5).2 h2326
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2328⟩ := (S 6).2 h2327
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2329⟩ := (S 7).2 h2328
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2330⟩ := (S 8).2 h2329
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2330.symm.trans s0) (by decide)
  obtain ⟨w, hw, h2331⟩ := (S 15).2 h2330
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2331.symm.trans s0) (by decide)
  exact absurd (h2331.symm.trans h2246) (by decide)
  obtain ⟨w, hw, h2332⟩ := (S 14).2 h2329
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2333⟩ := (S 15).2 h2332
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2333.symm.trans s0) (by decide)
  exact absurd (h2333.symm.trans h2246) (by decide)
  exact absurd (h2332.symm.trans h2245) (by decide)
  obtain ⟨w, hw, h2334⟩ := (S 13).2 h2328
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2335⟩ := (S 14).2 h2334
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2336⟩ := (S 15).2 h2335
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2336.symm.trans s0) (by decide)
  exact absurd (h2336.symm.trans h2246) (by decide)
  exact absurd (h2335.symm.trans h2245) (by decide)
  exact absurd (h2334.symm.trans h2243) (by decide)
  exact absurd (h2334.symm.trans h2244) (by decide)
  obtain ⟨w, hw, h2337⟩ := (S 12).2 h2327
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2338⟩ := (S 13).2 h2337
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2339⟩ := (S 14).2 h2338
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2340⟩ := (S 15).2 h2339
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2340.symm.trans s0) (by decide)
  exact absurd (h2340.symm.trans h2246) (by decide)
  exact absurd (h2339.symm.trans h2245) (by decide)
  exact absurd (h2338.symm.trans h2243) (by decide)
  exact absurd (h2338.symm.trans h2244) (by decide)
  exact absurd (h2337.symm.trans h2243) (by decide)
  obtain ⟨w, hw, h2341⟩ := (S 11).2 h2326
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2342⟩ := (S 5).2 h2341
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2343⟩ := (S 6).2 h2342
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2344⟩ := (S 7).2 h2343
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2345⟩ := (S 8).2 h2344
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2345.symm.trans s0) (by decide)
  obtain ⟨w, hw, h2346⟩ := (S 15).2 h2345
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2346.symm.trans s0) (by decide)
  exact absurd (h2346.symm.trans h2246) (by decide)
  obtain ⟨w, hw, h2347⟩ := (S 14).2 h2344
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2348⟩ := (S 15).2 h2347
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2348.symm.trans s0) (by decide)
  exact absurd (h2348.symm.trans h2246) (by decide)
  exact absurd (h2347.symm.trans h2245) (by decide)
  obtain ⟨w, hw, h2349⟩ := (S 13).2 h2343
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2350⟩ := (S 14).2 h2349
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2351⟩ := (S 15).2 h2350
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2351.symm.trans s0) (by decide)
  exact absurd (h2351.symm.trans h2246) (by decide)
  exact absurd (h2350.symm.trans h2245) (by decide)
  exact absurd (h2349.symm.trans h2243) (by decide)
  exact absurd (h2349.symm.trans h2244) (by decide)
  obtain ⟨w, hw, h2352⟩ := (S 12).2 h2342
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2353⟩ := (S 13).2 h2352
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2354⟩ := (S 14).2 h2353
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2355⟩ := (S 15).2 h2354
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2355.symm.trans s0) (by decide)
  exact absurd (h2355.symm.trans h2246) (by decide)
  exact absurd (h2354.symm.trans h2245) (by decide)
  exact absurd (h2353.symm.trans h2243) (by decide)
  exact absurd (h2353.symm.trans h2244) (by decide)
  exact absurd (h2352.symm.trans h2243) (by decide)
  obtain ⟨w, hw, h2356⟩ := (S 12).2 h2341
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2357⟩ := (S 13).2 h2356
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2358⟩ := (S 14).2 h2357
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2359⟩ := (S 15).2 h2358
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2359.symm.trans s0) (by decide)
  exact absurd (h2359.symm.trans h2246) (by decide)
  exact absurd (h2358.symm.trans h2245) (by decide)
  exact absurd (h2357.symm.trans h2243) (by decide)
  exact absurd (h2357.symm.trans h2244) (by decide)
  exact absurd (h2356.symm.trans h2243) (by decide)
  exact absurd (h2341.symm.trans h2242) (by decide)
  obtain ⟨w, hw, h2360⟩ := (S 10).2 h2325
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2361⟩ := (S 11).2 h2360
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2362⟩ := (S 5).2 h2361
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2363⟩ := (S 6).2 h2362
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2364⟩ := (S 7).2 h2363
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2365⟩ := (S 8).2 h2364
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2365.symm.trans s0) (by decide)
  obtain ⟨w, hw, h2366⟩ := (S 15).2 h2365
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2366.symm.trans s0) (by decide)
  exact absurd (h2366.symm.trans h2246) (by decide)
  obtain ⟨w, hw, h2367⟩ := (S 14).2 h2364
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2368⟩ := (S 15).2 h2367
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2368.symm.trans s0) (by decide)
  exact absurd (h2368.symm.trans h2246) (by decide)
  exact absurd (h2367.symm.trans h2245) (by decide)
  obtain ⟨w, hw, h2369⟩ := (S 13).2 h2363
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2370⟩ := (S 14).2 h2369
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2371⟩ := (S 15).2 h2370
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2371.symm.trans s0) (by decide)
  exact absurd (h2371.symm.trans h2246) (by decide)
  exact absurd (h2370.symm.trans h2245) (by decide)
  exact absurd (h2369.symm.trans h2243) (by decide)
  exact absurd (h2369.symm.trans h2244) (by decide)
  obtain ⟨w, hw, h2372⟩ := (S 12).2 h2362
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2373⟩ := (S 13).2 h2372
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2374⟩ := (S 14).2 h2373
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2375⟩ := (S 15).2 h2374
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2375.symm.trans s0) (by decide)
  exact absurd (h2375.symm.trans h2246) (by decide)
  exact absurd (h2374.symm.trans h2245) (by decide)
  exact absurd (h2373.symm.trans h2243) (by decide)
  exact absurd (h2373.symm.trans h2244) (by decide)
  exact absurd (h2372.symm.trans h2243) (by decide)
  obtain ⟨w, hw, h2376⟩ := (S 12).2 h2361
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2377⟩ := (S 13).2 h2376
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2378⟩ := (S 14).2 h2377
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2379⟩ := (S 15).2 h2378
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2379.symm.trans s0) (by decide)
  exact absurd (h2379.symm.trans h2246) (by decide)
  exact absurd (h2378.symm.trans h2245) (by decide)
  exact absurd (h2377.symm.trans h2243) (by decide)
  exact absurd (h2377.symm.trans h2244) (by decide)
  exact absurd (h2376.symm.trans h2243) (by decide)
  exact absurd (h2361.symm.trans h2242) (by decide)
  exact absurd (h2360.symm.trans h2241) (by decide)
  obtain ⟨w, hw, h2380⟩ := (S 4).2 h2247
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2381⟩ := (S 5).2 h2380
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2382⟩ := (S 6).2 h2381
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2383⟩ := (S 7).2 h2382
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2384⟩ := (S 8).2 h2383
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2384.symm.trans s0) (by decide)
  obtain ⟨w, hw, h2385⟩ := (S 15).2 h2384
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2385.symm.trans s0) (by decide)
  exact absurd (h2385.symm.trans h2246) (by decide)
  obtain ⟨w, hw, h2386⟩ := (S 14).2 h2383
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2387⟩ := (S 15).2 h2386
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2387.symm.trans s0) (by decide)
  exact absurd (h2387.symm.trans h2246) (by decide)
  exact absurd (h2386.symm.trans h2245) (by decide)
  obtain ⟨w, hw, h2388⟩ := (S 13).2 h2382
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2389⟩ := (S 14).2 h2388
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2390⟩ := (S 15).2 h2389
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2390.symm.trans s0) (by decide)
  exact absurd (h2390.symm.trans h2246) (by decide)
  exact absurd (h2389.symm.trans h2245) (by decide)
  exact absurd (h2388.symm.trans h2243) (by decide)
  exact absurd (h2388.symm.trans h2244) (by decide)
  obtain ⟨w, hw, h2391⟩ := (S 12).2 h2381
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2392⟩ := (S 13).2 h2391
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2393⟩ := (S 14).2 h2392
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2394⟩ := (S 15).2 h2393
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2394.symm.trans s0) (by decide)
  exact absurd (h2394.symm.trans h2246) (by decide)
  exact absurd (h2393.symm.trans h2245) (by decide)
  exact absurd (h2392.symm.trans h2243) (by decide)
  exact absurd (h2392.symm.trans h2244) (by decide)
  exact absurd (h2391.symm.trans h2243) (by decide)
  obtain ⟨w, hw, h2395⟩ := (S 11).2 h2380
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2396⟩ := (S 5).2 h2395
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2397⟩ := (S 6).2 h2396
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2398⟩ := (S 7).2 h2397
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2399⟩ := (S 8).2 h2398
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2399.symm.trans s0) (by decide)
  obtain ⟨w, hw, h2400⟩ := (S 15).2 h2399
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2400.symm.trans s0) (by decide)
  exact absurd (h2400.symm.trans h2246) (by decide)
  obtain ⟨w, hw, h2401⟩ := (S 14).2 h2398
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2402⟩ := (S 15).2 h2401
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2402.symm.trans s0) (by decide)
  exact absurd (h2402.symm.trans h2246) (by decide)
  exact absurd (h2401.symm.trans h2245) (by decide)
  obtain ⟨w, hw, h2403⟩ := (S 13).2 h2397
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2404⟩ := (S 14).2 h2403
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2405⟩ := (S 15).2 h2404
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2405.symm.trans s0) (by decide)
  exact absurd (h2405.symm.trans h2246) (by decide)
  exact absurd (h2404.symm.trans h2245) (by decide)
  exact absurd (h2403.symm.trans h2243) (by decide)
  exact absurd (h2403.symm.trans h2244) (by decide)
  obtain ⟨w, hw, h2406⟩ := (S 12).2 h2396
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2407⟩ := (S 13).2 h2406
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2408⟩ := (S 14).2 h2407
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2409⟩ := (S 15).2 h2408
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2409.symm.trans s0) (by decide)
  exact absurd (h2409.symm.trans h2246) (by decide)
  exact absurd (h2408.symm.trans h2245) (by decide)
  exact absurd (h2407.symm.trans h2243) (by decide)
  exact absurd (h2407.symm.trans h2244) (by decide)
  exact absurd (h2406.symm.trans h2243) (by decide)
  obtain ⟨w, hw, h2410⟩ := (S 12).2 h2395
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2411⟩ := (S 13).2 h2410
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2412⟩ := (S 14).2 h2411
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2413⟩ := (S 15).2 h2412
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2413.symm.trans s0) (by decide)
  exact absurd (h2413.symm.trans h2246) (by decide)
  exact absurd (h2412.symm.trans h2245) (by decide)
  exact absurd (h2411.symm.trans h2243) (by decide)
  exact absurd (h2411.symm.trans h2244) (by decide)
  exact absurd (h2410.symm.trans h2243) (by decide)
  exact absurd (h2395.symm.trans h2242) (by decide)
  obtain ⟨w, hw, h2414⟩ := (S 5).2 h2247
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2415⟩ := (S 6).2 h2414
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2416⟩ := (S 7).2 h2415
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2417⟩ := (S 8).2 h2416
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2417.symm.trans s0) (by decide)
  obtain ⟨w, hw, h2418⟩ := (S 15).2 h2417
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2418.symm.trans s0) (by decide)
  exact absurd (h2418.symm.trans h2246) (by decide)
  obtain ⟨w, hw, h2419⟩ := (S 14).2 h2416
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2420⟩ := (S 15).2 h2419
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2420.symm.trans s0) (by decide)
  exact absurd (h2420.symm.trans h2246) (by decide)
  exact absurd (h2419.symm.trans h2245) (by decide)
  obtain ⟨w, hw, h2421⟩ := (S 13).2 h2415
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2422⟩ := (S 14).2 h2421
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2423⟩ := (S 15).2 h2422
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2423.symm.trans s0) (by decide)
  exact absurd (h2423.symm.trans h2246) (by decide)
  exact absurd (h2422.symm.trans h2245) (by decide)
  exact absurd (h2421.symm.trans h2243) (by decide)
  exact absurd (h2421.symm.trans h2244) (by decide)
  obtain ⟨w, hw, h2424⟩ := (S 12).2 h2414
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2425⟩ := (S 13).2 h2424
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2426⟩ := (S 14).2 h2425
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2427⟩ := (S 15).2 h2426
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2427.symm.trans s0) (by decide)
  exact absurd (h2427.symm.trans h2246) (by decide)
  exact absurd (h2426.symm.trans h2245) (by decide)
  exact absurd (h2425.symm.trans h2243) (by decide)
  exact absurd (h2425.symm.trans h2244) (by decide)
  exact absurd (h2424.symm.trans h2243) (by decide)
  obtain ⟨w, hw, h2428⟩ := (S 6).2 h2247
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2429⟩ := (S 7).2 h2428
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2430⟩ := (S 8).2 h2429
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2430.symm.trans s0) (by decide)
  obtain ⟨w, hw, h2431⟩ := (S 15).2 h2430
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2431.symm.trans s0) (by decide)
  exact absurd (h2431.symm.trans h2246) (by decide)
  obtain ⟨w, hw, h2432⟩ := (S 14).2 h2429
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2433⟩ := (S 15).2 h2432
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2433.symm.trans s0) (by decide)
  exact absurd (h2433.symm.trans h2246) (by decide)
  exact absurd (h2432.symm.trans h2245) (by decide)
  obtain ⟨w, hw, h2434⟩ := (S 13).2 h2428
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl|rfl
  obtain ⟨w, hw, h2435⟩ := (S 14).2 h2434
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2436⟩ := (S 15).2 h2435
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2436.symm.trans s0) (by decide)
  exact absurd (h2436.symm.trans h2246) (by decide)
  exact absurd (h2435.symm.trans h2245) (by decide)
  exact absurd (h2434.symm.trans h2243) (by decide)
  exact absurd (h2434.symm.trans h2244) (by decide)
  obtain ⟨w, hw, h2437⟩ := (S 7).2 h2247
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2438⟩ := (S 8).2 h2437
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2438.symm.trans s0) (by decide)
  obtain ⟨w, hw, h2439⟩ := (S 15).2 h2438
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2439.symm.trans s0) (by decide)
  exact absurd (h2439.symm.trans h2246) (by decide)
  obtain ⟨w, hw, h2440⟩ := (S 14).2 h2437
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  obtain ⟨w, hw, h2441⟩ := (S 15).2 h2440
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2441.symm.trans s0) (by decide)
  exact absurd (h2441.symm.trans h2246) (by decide)
  exact absurd (h2440.symm.trans h2245) (by decide)
  obtain ⟨w, hw, h2442⟩ := (S 8).2 h2247
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2442.symm.trans s0) (by decide)
  obtain ⟨w, hw, h2443⟩ := (S 15).2 h2442
  simp [PEqualNP.Outside.L_lib_28203_aux.succList] at hw
  rcases hw with rfl|rfl
  exact absurd (h2443.symm.trans s0) (by decide)
  exact absurd (h2443.symm.trans h2246) (by decide)
