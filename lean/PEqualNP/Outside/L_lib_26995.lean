import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26995

def N : List (List ℕ) :=
  [[1, 8], [2, 5], [3, 6], [0, 7], [1, 3], [6, 8], [7, 9], [0, 10], [4, 9], [4, 10], [0, 4]]

def ht (v : ℕ) : ℕ :=
  match v with
  | 1 => 2 | 2 => 3 | 3 => 4
  | 5 => 3 | 6 => 4 | 7 => 5
  | 8 => 4 | 9 => 5 | 10 => 6
  | _ => 0

def grid (v : ℕ) : Prop := v < 11 ∧ v ≠ 0 ∧ v ≠ 4

lemma succ_lt {v w : ℕ} (hv : v < 11) (h : w ∈ N.getD v []) : w < 11 := by
  interval_cases v <;> simp [N] at h <;> omega

lemma grid_succ {v w : ℕ} (hv : grid v) (h : w ∈ N.getD v []) :
    w = 0 ∨ w = 4 ∨ grid w := by
  have hv1 : v < 11 := hv.1
  interval_cases v <;> simp [N, grid] at h hv ⊢ <;> omega

lemma step_ht {v w : ℕ} (hv : grid v) (hw : grid w) (h : w ∈ N.getD v []) :
    ht w = ht v + 1 := by
  have hv1 : v < 11 := hv.1
  have hw1 : w < 11 := hw.1
  interval_cases v <;> interval_cases w <;> simp [N, grid, ht] at h hv hw ⊢

lemma ht_ge {v : ℕ} (hv : grid v) : 2 ≤ ht v := by
  have hv1 : v < 11 := hv.1
  interval_cases v <;> simp [grid, ht] at hv ⊢

lemma ht_le {v : ℕ} (hv : grid v) : ht v ≤ 6 := by
  have hv1 : v < 11 := hv.1
  interval_cases v <;> simp [grid, ht] at hv ⊢

lemma pred_zero {v : ℕ} (hv : v < 11) (h : 0 ∈ N.getD v []) :
    v = 3 ∨ v = 7 ∨ v = 10 := by
  interval_cases v <;> simp [N] at h ⊢

lemma pred_four {v : ℕ} (hv : v < 11) (h : 4 ∈ N.getD v []) :
    v = 8 ∨ v = 9 ∨ v = 10 := by
  interval_cases v <;> simp [N] at h ⊢

lemma all_lt {p : ℕ → ℕ} (hp0 : p 0 < 11)
    (hstep : ∀ i, p (i + 1) ∈ N.getD (p i) []) : ∀ i, p i < 11 := by
  intro i
  induction i with
  | zero => exact hp0
  | succ i ih => exact succ_lt ih (hstep i)

lemma returns {r : ℕ → ℕ} {s o : ℕ} (hs : r 0 = s)
    (hstep : ∀ i, r (i + 1) ∈ N.getD (r i) [])
    (havoid : ∀ i, r i ≠ o)
    (hso : (s = 0 ∧ o = 4) ∨ (s = 4 ∧ o = 0))
    (hfirst : ∀ w ∈ N.getD s [], grid w) :
    ∃ t, 1 ≤ t ∧ r t = s := by
  by_contra hcon
  push_neg at hcon
  have hne : ∀ i, 1 ≤ i → r i ≠ 0 ∧ r i ≠ 4 := by
    intro i hi
    constructor
    · intro hc
      have hs0 : s ≠ 0 := fun h => hcon i hi (hc.trans h.symm)
      have ho0 : o ≠ 0 := fun h => havoid i (hc.trans h.symm)
      rcases hso with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact hs0 h1
      · exact ho0 h2
    · intro hc
      have hs4 : s ≠ 4 := fun h => hcon i hi (hc.trans h.symm)
      have ho4 : o ≠ 4 := fun h => havoid i (hc.trans h.symm)
      rcases hso with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact ho4 h2
      · exact hs4 h1
  have key : ∀ i, 1 ≤ i → grid (r i) ∧ ht (r i) = ht (r 1) + (i - 1) := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base =>
      have h1 : r 1 ∈ N.getD s [] := by
        have h := hstep 0
        rw [hs] at h
        simpa using h
      exact ⟨hfirst _ h1, by simp⟩
    | succ k hk ih =>
      obtain ⟨ihg, ihh⟩ := ih
      have hstepk : r (k + 1) ∈ N.getD (r k) [] := hstep k
      have hgrid : grid (r (k + 1)) := by
        rcases grid_succ ihg hstepk with h | h | h
        · exact absurd h (hne (k + 1) (by omega)).1
        · exact absurd h (hne (k + 1) (by omega)).2
        · exact h
      refine ⟨hgrid, ?_⟩
      have hht : ht (r (k + 1)) = ht (r k) + 1 := step_ht ihg hgrid hstepk
      omega
  have h8 := key 8 (by norm_num)
  have h1g := (key 1 (by norm_num)).1
  have hge := ht_ge h1g
  have hle := ht_le h8.1
  omega

lemma main_proof : ¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 4 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  rintro ⟨p, q, hp0, hq0, hstep, hdisj⟩
  have hpstep : ∀ i, p (i + 1) ∈ N.getD (p i) [] := fun i => (hstep i).1
  have hqstep : ∀ i, q (i + 1) ∈ N.getD (q i) [] := fun i => (hstep i).2
  have hp4 : ∀ i, p i ≠ 4 := by
    intro i hi
    exact hdisj i 0 (by rw [hi, hq0])
  have hq0' : ∀ j, q j ≠ 0 := by
    intro j hj
    exact hdisj 0 j (by rw [hj, hp0])
  have hplt : ∀ i, p i < 11 := all_lt (by rw [hp0]; norm_num) hpstep
  have hqlt : ∀ i, q i < 11 := all_lt (by rw [hq0]; norm_num) hqstep
  obtain ⟨t, ht1, hpt⟩ := returns hp0 hpstep hp4 (Or.inl ⟨rfl, rfl⟩)
    (by intro w hw; simp [N] at hw; rcases hw with rfl | rfl <;>
      exact ⟨by omega, by omega, by omega⟩)
  obtain ⟨s, hs1, hqs⟩ := returns hq0 hqstep hq0' (Or.inr ⟨rfl, rfl⟩)
    (by intro w hw; simp [N] at hw; rcases hw with rfl | rfl <;>
      exact ⟨by omega, by omega, by omega⟩)
  have hp1 : p 1 = 1 ∨ p 1 = 8 := by
    have h := hpstep 0
    rw [hp0] at h
    simpa [N] using h
  have hq1 : q 1 = 1 ∨ q 1 = 3 := by
    have h := hqstep 0
    rw [hq0] at h
    simpa [N] using h
  have hptv : p (t - 1) = 3 ∨ p (t - 1) = 7 ∨ p (t - 1) = 10 := by
    apply pred_zero (hplt (t - 1))
    have h := hpstep (t - 1)
    rw [Nat.sub_add_cancel ht1, hpt] at h
    exact h
  have hqsv : q (s - 1) = 8 ∨ q (s - 1) = 9 ∨ q (s - 1) = 10 := by
    apply pred_four (hqlt (s - 1))
    have h := hqstep (s - 1)
    rw [Nat.sub_add_cancel hs1, hqs] at h
    exact h
  rcases hp1 with hp1 | hp1
  · rcases hq1 with hq1 | hq1
    · exact hdisj 1 1 (by rw [hp1, hq1])
    · have hq2 : q 2 = 7 := by
        have h := hqstep 1
        rw [hq1] at h
        simp [N] at h
        rcases h with h | h
        · exact absurd h (hq0' 2)
        · exact h
      have hq3 : q 3 = 10 := by
        have h := hqstep 2
        rw [hq2] at h
        simp [N] at h
        rcases h with h | h
        · exact absurd h (hq0' 3)
        · exact h
      rcases hptv with h | h | h
      · exact hdisj (t - 1) 1 (by rw [h, hq1])
      · exact hdisj (t - 1) 2 (by rw [h, hq2])
      · exact hdisj (t - 1) 3 (by rw [h, hq3])
  · have hp2 : p 2 = 9 := by
      have h := hpstep 1
      rw [hp1] at h
      simp [N] at h
      rcases h with h | h
      · exact absurd h (hp4 2)
      · exact h
    have hp3 : p 3 = 10 := by
      have h := hpstep 2
      rw [hp2] at h
      simp [N] at h
      rcases h with h | h
      · exact absurd h (hp4 3)
      · exact h
    rcases hqsv with h | h | h
    · exact hdisj 1 (s - 1) (by rw [hp1, h])
    · exact hdisj 2 (s - 1) (by rw [hp2, h])
    · exact hdisj 3 (s - 1) (by rw [hp3, h])

end PEqualNP.Outside.L_lib_26995

theorem PEqualNP.Outside.L_lib_26995 : (
  let N : List (List ℕ) := [[1, 8], [2, 5], [3, 6], [0, 7], [1, 3], [6, 8], [7, 9], [0, 10], [4, 9], [4, 10], [0, 4]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 4 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j))
  ) := by
  show ¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 4 ∧
    (∀ i : ℕ, (p (i + 1) ∈ PEqualNP.Outside.L_lib_26995.N.getD (p i) [] ∧
      q (i + 1) ∈ PEqualNP.Outside.L_lib_26995.N.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j))
  exact PEqualNP.Outside.L_lib_26995.main_proof
