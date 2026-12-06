import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27085_aux

def succList : List (List ℕ) := [[2, 5], [2, 3, 4], [3, 5, 6], [4, 6, 7], [0, 7], [1, 6], [1, 7], [0, 6, 8], [0, 1, 4, 6]]

def ok (l : List (Fin 3)) : Bool :=
  (l.getD 0 2 == 0) && (l.getD 1 2 == 1) &&
  (List.range 9).all (fun v =>
    ((l.getD v 2 != 0) || (succList.getD v []).any (fun w => l.getD w 2 == 0)) &&
    ((l.getD v 2 != 1) || (succList.getD v []).any (fun w => l.getD w 2 == 1)))

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 4000000 in
theorem key : ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 : Fin 3, ok [a0, a1, a2, a3, a4, a5, a6, a7, a8] = false := by
  decide +kernel

theorem succ_lt (v w : ℕ) (h : w ∈ succList.getD v []) : w < 9 := by
  by_cases hv : v < 9
  · interval_cases v <;> simp [succList] at h <;> omega
  · rw [List.getD_eq_default _ _ (by simp [succList]; omega)] at h
    simp at h

theorem walk_lt (p : ℕ → ℕ) (h0 : p 0 < 9) (hs : ∀ i, p (i + 1) ∈ succList.getD (p i) []) :
    ∀ i, p i < 9 := by
  intro i
  cases i with
  | zero => exact h0
  | succ i => exact succ_lt _ _ (hs i)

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

theorem getD_map (f : ℕ → Fin 3) (v : ℕ) (hv : v < 9) : ((List.range 9).map f).getD v 2 = f v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hv]; rfl

theorem ok_true (p q : ℕ → ℕ) (hp0 : p 0 = 0) (hq0 : q 0 = 1) (hd : ∀ i j, p i ≠ q j)
    (hps : ∀ i, p (i + 1) ∈ succList.getD (p i) []) (hqs : ∀ i, q (i + 1) ∈ succList.getD (q i) []) :
    ok ((List.range 9).map (lab p q)) = true := by
  have hplt := walk_lt p (by omega) hps
  have hqlt := walk_lt q (by omega) hqs
  unfold ok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true, bne_iff_ne, ne_eq,
    List.any_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [getD_map _ _ (by omega), ← hp0]; exact lab_p p q 0
  · rw [getD_map _ _ (by omega), ← hq0]; exact lab_q p q hd 0
  · intro v hv
    rw [getD_map _ _ hv]
    constructor
    · by_cases h0 : lab p q v = 0
      · right
        obtain ⟨i, hi⟩ := lab_zero p q v h0
        refine ⟨p (i + 1), by rw [← hi]; exact hps i, ?_⟩
        rw [getD_map _ _ (hplt _)]; exact lab_p p q _
      · left; exact h0
    · by_cases h1 : lab p q v = 1
      · right
        obtain ⟨j, hj⟩ := lab_one p q v h1
        refine ⟨q (j + 1), by rw [← hj]; exact hqs j, ?_⟩
        rw [getD_map _ _ (hqlt _)]; exact lab_q p q hd _
      · left; exact h1

end PEqualNP.Outside.L_lib_27085_aux

theorem PEqualNP.Outside.L_lib_27085 : (let N : List (List ℕ) := [[2, 5], [2, 3, 4], [3, 5, 6], [4, 6, 7], [0, 7], [1, 6], [1, 7], [0, 6, 8], [0, 1, 4, 6]]
¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  intro N
  rintro ⟨p, q, hp0, hq0, hstep, hdisj⟩
  have h := PEqualNP.Outside.L_lib_27085_aux.ok_true p q hp0 hq0 hdisj (fun i => (hstep i).1) (fun i => (hstep i).2)
  have hk := PEqualNP.Outside.L_lib_27085_aux.key (PEqualNP.Outside.L_lib_27085_aux.lab p q 0) (PEqualNP.Outside.L_lib_27085_aux.lab p q 1) (PEqualNP.Outside.L_lib_27085_aux.lab p q 2) (PEqualNP.Outside.L_lib_27085_aux.lab p q 3) (PEqualNP.Outside.L_lib_27085_aux.lab p q 4) (PEqualNP.Outside.L_lib_27085_aux.lab p q 5) (PEqualNP.Outside.L_lib_27085_aux.lab p q 6) (PEqualNP.Outside.L_lib_27085_aux.lab p q 7) (PEqualNP.Outside.L_lib_27085_aux.lab p q 8)
  have hl : (List.range 9).map (PEqualNP.Outside.L_lib_27085_aux.lab p q) = [PEqualNP.Outside.L_lib_27085_aux.lab p q 0, PEqualNP.Outside.L_lib_27085_aux.lab p q 1, PEqualNP.Outside.L_lib_27085_aux.lab p q 2, PEqualNP.Outside.L_lib_27085_aux.lab p q 3, PEqualNP.Outside.L_lib_27085_aux.lab p q 4, PEqualNP.Outside.L_lib_27085_aux.lab p q 5, PEqualNP.Outside.L_lib_27085_aux.lab p q 6, PEqualNP.Outside.L_lib_27085_aux.lab p q 7, PEqualNP.Outside.L_lib_27085_aux.lab p q 8] := rfl
  rw [hl, hk] at h
  exact Bool.false_ne_true h
