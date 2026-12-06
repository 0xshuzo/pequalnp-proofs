import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28107

inductive Tr where
  | x : ℕ → Tr
  | u : ℕ → ℕ → Tr → Tr
  | b : ℕ → Tr → Tr → Tr

def lk : List (ℕ × Bool) → ℕ → Option Bool
  | [], _ => none
  | p :: l, x => if p.1 = x then some p.2 else lk l x

theorem lk_some : ∀ (l : List (ℕ × Bool)) (x : ℕ) (p : Bool), lk l x = some p → (x, p) ∈ l
  | [], x, p, h => by simp [lk] at h
  | q :: l, x, p, h => by
    unfold lk at h
    split at h
    · rename_i hq
      simp only [Option.some.injEq] at h
      subst h
      exact List.mem_cons.mpr (Or.inl (by rw [← hq]))
    · exact List.mem_cons.mpr (Or.inr (lk_some l x p h))

def lit (α : ℕ → Bool) (l : ℕ) : Bool := α (l / 2) != (l % 2 == 1)

def isF (asg : List (ℕ × Bool)) (l : ℕ) : Bool := match lk asg (l / 2) with
  | some v => (v != (l % 2 == 1)) == false
  | none => false

def chk (F : List (List ℕ)) : Tr → List (ℕ × Bool) → Bool
  | .x c, asg => decide (c < F.length) && (F.getD c []).all (fun l => isF asg l)
  | .u c L t, asg => decide (c < F.length) && (F.getD c []).all (fun l => decide (l = L) || isF asg l) &&
      chk F t ((L / 2, decide (L % 2 = 0)) :: asg)
  | .b v t0 t1, asg => chk F t0 ((v, false) :: asg) && chk F t1 ((v, true) :: asg)

theorem isF_sound (α : ℕ → Bool) (asg : List (ℕ × Bool)) (hasg : ∀ q ∈ asg, α q.1 = q.2) (l : ℕ)
    (h : isF asg l = true) : lit α l = false := by
  unfold isF at h
  split at h
  · rename_i v hv
    have := hasg _ (lk_some _ _ _ hv)
    simp only at this
    unfold lit
    rw [this]
    simpa using h
  · simp at h

theorem getD_mem (F : List (List ℕ)) (c : ℕ) (hc : c < F.length) : F.getD c [] ∈ F := by
  rw [List.getD_eq_getElem _ _ hc]
  exact List.getElem_mem hc

theorem chk_sound (F : List (List ℕ)) (α : ℕ → Bool) (hF : ∀ c ∈ F, ∃ l ∈ c, lit α l = true) :
    ∀ (t : Tr) (asg : List (ℕ × Bool)), (∀ q ∈ asg, α q.1 = q.2) → chk F t asg = true → False := by
  intro t
  induction t with
  | x c =>
    intro asg hasg h
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨hc, hall⟩ := h
    obtain ⟨l, hl, hlt⟩ := hF _ (getD_mem F c hc)
    rw [isF_sound α asg hasg l (hall l hl)] at hlt
    exact Bool.false_ne_true hlt
  | u c L t ih =>
    intro asg hasg h
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at h
    obtain ⟨⟨hc, hall⟩, ht⟩ := h
    obtain ⟨l, hl, hlt⟩ := hF _ (getD_mem F c hc)
    have hL : lit α L = true := by
      rcases hall l hl with h1 | h1
      · rw [← h1]
        exact hlt
      · rw [isF_sound α asg hasg l h1] at hlt
        exact absurd hlt Bool.false_ne_true
    refine ih _ ?_ ht
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · unfold lit at hL
      rcases Nat.mod_two_eq_zero_or_one L with h2 | h2 <;> simp_all
    · exact hasg q hq
  | b v t0 t1 ih0 ih1 =>
    intro asg hasg h
    simp only [chk, Bool.and_eq_true] at h
    obtain ⟨h0, h1⟩ := h
    cases hv : α v
    · refine ih0 _ ?_ h0
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hv
      · exact hasg q hq
    · refine ih1 _ ?_ h1
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hv
      · exact hasg q hq

def cnf (N : List (List ℕ)) (n a b : ℕ) : List (List ℕ) :=
  [[2 * a], [2 * (n + b)]] ++ (List.range n).map (fun v => [2 * v + 1, 2 * (n + v) + 1]) ++
  (List.range n).map (fun v => (2 * v + 1) :: (N.getD v []).map (fun w => 2 * w)) ++
  (List.range n).map (fun v => (2 * (n + v) + 1) :: (N.getD v []).map (fun w => 2 * (n + w)))

theorem bnd_sound (N : List (List ℕ)) (n : ℕ) (h : N.all (fun l => l.all (fun w => decide (w < n))) = true)
    (v w : ℕ) (hw : w ∈ N.getD v []) : w < n := by
  by_cases hv : v < N.length
  · rw [List.getD_eq_getElem _ _ hv] at hw
    simp only [List.all_eq_true, decide_eq_true_eq] at h
    exact h _ (List.getElem_mem hv) w hw
  · rw [List.getD_eq_default _ _ (by omega)] at hw
    simp at hw

theorem cnf_sat (N : List (List ℕ)) (n a b : ℕ) (p q : ℕ → ℕ) (α : ℕ → Bool)
    (hN : ∀ v w, w ∈ N.getD v [] → w < n) (ha : a < n) (hb : b < n) (hp0 : p 0 = a) (hq0 : q 0 = b)
    (hstep : ∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) []))
    (hdisj : ∀ i j : ℕ, p i ≠ q j)
    (h1 : ∀ v, v < n → (α v = true ↔ ∃ i, p i = v)) (h2 : ∀ v, v < n → (α (n + v) = true ↔ ∃ j, q j = v)) :
    ∀ c ∈ cnf N n a b, ∃ l ∈ c, lit α l = true := by
  have L0 : ∀ w, lit α (2 * w) = α w := by
    intro w
    unfold lit
    have e1 : 2 * w / 2 = w := by omega
    have e2 : 2 * w % 2 = 0 := by omega
    rw [e1, e2]
    simp
  have L1 : ∀ w, lit α (2 * w + 1) = !α w := by
    intro w
    unfold lit
    have e1 : (2 * w + 1) / 2 = w := by omega
    have e2 : (2 * w + 1) % 2 = 1 := by omega
    rw [e1, e2]
    simp
  intro c hc
  simp only [cnf, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, List.mem_map, List.mem_range] at hc
  rcases hc with (((rfl | rfl) | ⟨v, hv, rfl⟩) | ⟨v, hv, rfl⟩) | ⟨v, hv, rfl⟩
  · exact ⟨2 * a, by simp, by rw [L0]; exact (h1 a ha).mpr ⟨0, hp0⟩⟩
  · exact ⟨2 * (n + b), by simp, by rw [L0]; exact (h2 b hb).mpr ⟨0, hq0⟩⟩
  · by_cases hx : α v = true
    · by_cases hy : α (n + v) = true
      · exfalso
        obtain ⟨i, hi⟩ := (h1 v hv).mp hx
        obtain ⟨j, hj⟩ := (h2 v hv).mp hy
        exact hdisj i j (hi.trans hj.symm)
      · exact ⟨2 * (n + v) + 1, by simp, by rw [L1]; simpa using hy⟩
    · exact ⟨2 * v + 1, by simp, by rw [L1]; simpa using hx⟩
  · by_cases hx : α v = true
    · obtain ⟨i, hi⟩ := (h1 v hv).mp hx
      have hs := (hstep i).1
      rw [hi] at hs
      refine ⟨2 * p (i + 1), List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, hs, rfl⟩), ?_⟩
      rw [L0]
      exact (h1 _ (hN _ _ hs)).mpr ⟨i + 1, rfl⟩
    · exact ⟨2 * v + 1, by simp, by rw [L1]; simpa using hx⟩
  · by_cases hx : α (n + v) = true
    · obtain ⟨j, hj⟩ := (h2 v hv).mp hx
      have hs := (hstep j).2
      rw [hj] at hs
      refine ⟨2 * (n + q (j + 1)), List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, hs, rfl⟩), ?_⟩
      rw [L0]
      exact (h2 _ (hN _ _ hs)).mpr ⟨j + 1, rfl⟩
    · exact ⟨2 * (n + v) + 1, by simp, by rw [L1]; simpa using hx⟩

def N0 : List (List ℕ) := [[1, 9, 16], [3, 9, 10], [3, 5, 7, 8], [4, 10, 11], [5, 11, 12], [6, 12, 13], [7, 13, 14], [8, 14, 15], [0, 15], [10, 16, 17], [11, 17, 18], [12, 18, 19], [13, 19, 20], [14, 20, 21], [15, 21, 22], [0, 22], [2, 17], [2, 18], [2, 19], [2, 20], [2, 21], [2, 22], [0, 2]]

def F0 : List (List ℕ) := [[0], [50], [1, 47], [3, 49], [5, 51], [7, 53], [9, 55], [11, 57], [13, 59], [15, 61], [17, 63], [19, 65], [21, 67], [23, 69], [25, 71], [27, 73], [29, 75], [31, 77], [33, 79], [35, 81], [37, 83], [39, 85], [41, 87], [43, 89], [45, 91], [1, 2, 18, 32], [3, 6, 18, 20], [5, 6, 10, 14, 16], [7, 8, 20, 22], [9, 10, 22, 24], [11, 12, 24, 26], [13, 14, 26, 28], [15, 16, 28, 30], [17, 0, 30], [19, 20, 32, 34], [21, 22, 34, 36], [23, 24, 36, 38], [25, 26, 38, 40], [27, 28, 40, 42], [29, 30, 42, 44], [31, 0, 44], [33, 4, 34], [35, 4, 36], [37, 4, 38], [39, 4, 40], [41, 4, 42], [43, 4, 44], [45, 0, 4], [47, 48, 64, 78], [49, 52, 64, 66], [51, 52, 56, 60, 62], [53, 54, 66, 68], [55, 56, 68, 70], [57, 58, 70, 72], [59, 60, 72, 74], [61, 62, 74, 76], [63, 46, 76], [65, 66, 78, 80], [67, 68, 80, 82], [69, 70, 82, 84], [71, 72, 84, 86], [73, 74, 86, 88], [75, 76, 88, 90], [77, 46, 90], [79, 50, 80], [81, 50, 82], [83, 50, 84], [85, 50, 86], [87, 50, 88], [89, 50, 90], [91, 46, 50]]

theorem F0_eq : cnf N0 23 0 2 = F0 := by decide +kernel

theorem N0_bnd : N0.all (fun l => l.all (fun w => decide (w < 23))) = true := by decide +kernel

def T0 : Tr := (.u 0 0 (.u 1 50 (.u 2 47 (.u 4 5 (.b 22 (.u 46 43 (.u 45 41 (.u 44 39 (.u 43 37 (.u 42 35 (.u 41 33 (.b 15 (.u 39 29 (.u 38 27 (.u 37 25 (.u 36 23 (.u 35 21 (.u 34 19 (.u 25 2 (.u 26 6 (.u 5 53 (.u 28 8 (.u 29 10 (.u 7 57 (.u 30 12 (.u 31 14 (.u 9 61 (.u 32 16 (.u 10 63 (.x 50)))))))))))))))))) (.u 17 77 (.u 56 63 (.b 14 (.u 38 27 (.u 37 25 (.u 36 23 (.u 35 21 (.u 34 19 (.u 25 2 (.u 26 6 (.u 5 53 (.u 28 8 (.u 29 10 (.u 7 57 (.u 30 12 (.u 31 14 (.u 9 61 (.x 50))))))))))))))) (.u 16 75 (.u 55 61 (.b 13 (.u 37 25 (.u 36 23 (.u 35 21 (.u 34 19 (.u 25 2 (.u 26 6 (.u 5 53 (.u 28 8 (.u 29 10 (.u 7 57 (.x 50))))))))))) (.u 15 73 (.u 54 59 (.b 12 (.u 36 23 (.u 35 21 (.u 34 19 (.u 25 2 (.u 26 6 (.u 5 53 (.u 28 8 (.u 29 10 (.u 7 57 (.x 50)))))))))) (.u 14 71 (.u 53 57 (.u 50 52 (.u 5 7 (.b 10 (.u 34 19 (.u 25 2 (.x 26))) (.u 12 67 (.u 35 22 (.u 13 69 (.u 51 54 (.x 52)))))))))))))))))))))))))) (.u 24 91 (.u 63 77 (.u 56 63 (.b 21 (.u 45 41 (.u 44 39 (.u 43 37 (.u 42 35 (.u 41 33 (.b 14 (.u 38 27 (.u 37 25 (.u 36 23 (.u 35 21 (.u 34 19 (.u 25 2 (.u 26 6 (.u 5 53 (.u 28 8 (.u 29 10 (.u 7 57 (.u 30 12 (.u 31 14 (.u 9 61 (.x 50))))))))))))))) (.u 16 75 (.u 55 61 (.b 13 (.u 37 25 (.u 36 23 (.u 35 21 (.u 34 19 (.u 25 2 (.u 26 6 (.u 5 53 (.u 28 8 (.u 29 10 (.u 7 57 (.x 50))))))))))) (.u 15 73 (.u 54 59 (.b 12 (.u 36 23 (.u 35 21 (.u 34 19 (.u 25 2 (.u 26 6 (.u 5 53 (.u 28 8 (.u 29 10 (.u 7 57 (.x 50)))))))))) (.u 14 71 (.u 53 57 (.u 50 52 (.u 5 7 (.b 10 (.u 34 19 (.u 25 2 (.x 26))) (.u 12 67 (.u 35 22 (.u 13 69 (.u 51 54 (.x 52)))))))))))))))))))))) (.u 23 89 (.u 62 75 (.u 55 61 (.b 20 (.u 44 39 (.u 43 37 (.u 42 35 (.u 41 33 (.b 13 (.u 37 25 (.u 36 23 (.u 35 21 (.u 34 19 (.u 25 2 (.u 26 6 (.u 5 53 (.u 28 8 (.u 29 10 (.u 7 57 (.x 50))))))))))) (.u 15 73 (.u 54 59 (.b 12 (.u 36 23 (.u 35 21 (.u 34 19 (.u 25 2 (.u 26 6 (.u 5 53 (.u 28 8 (.u 29 10 (.u 7 57 (.x 50)))))))))) (.u 14 71 (.u 53 57 (.u 50 52 (.u 5 7 (.b 10 (.u 34 19 (.u 25 2 (.x 26))) (.u 12 67 (.u 35 22 (.u 13 69 (.u 51 54 (.x 52)))))))))))))))))) (.u 22 87 (.u 61 73 (.u 54 59 (.b 19 (.u 43 37 (.u 42 35 (.u 41 33 (.b 12 (.u 36 23 (.u 35 21 (.u 34 19 (.u 25 2 (.u 26 6 (.u 5 53 (.u 28 8 (.u 29 10 (.u 7 57 (.x 50)))))))))) (.u 14 71 (.u 53 57 (.u 50 52 (.u 5 7 (.b 10 (.u 34 19 (.u 25 2 (.x 26))) (.u 12 67 (.u 35 22 (.u 13 69 (.u 51 54 (.x 52)))))))))))))) (.u 21 85 (.u 60 71 (.u 53 57 (.u 50 52 (.u 5 7 (.b 11 (.b 18 (.u 42 35 (.u 35 21 (.u 41 33 (.u 34 19 (.u 25 2 (.x 26)))))) (.u 20 83 (.u 59 69 (.u 52 55 (.u 51 66 (.u 12 21 (.u 58 80 (.u 19 35 (.u 41 33 (.u 34 19 (.u 25 2 (.x 26)))))))))))) (.u 13 69 (.u 52 55 (.u 51 66 (.u 12 21 (.b 17 (.u 41 33 (.u 34 19 (.u 25 2 (.x 26)))) (.u 19 81 (.u 42 36 (.u 20 83 (.x 58))))))))))))))))))))))))))))))))

theorem T0_ok : chk F0 T0 [] = true := by decide +kernel

end PEqualNP.Outside.L_lib_28107

theorem PEqualNP.Outside.L_lib_28107 : (
  let N : List (List ℕ) := [[1, 9, 16], [3, 9, 10], [3, 5, 7, 8], [4, 10, 11], [5, 11, 12], [6, 12, 13], [7, 13, 14], [8, 14, 15], [0, 15], [10, 16, 17], [11, 17, 18], [12, 18, 19], [13, 19, 20], [14, 20, 21], [15, 21, 22], [0, 22], [2, 17], [2, 18], [2, 19], [2, 20], [2, 21], [2, 22], [0, 2]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j))
  ) := by
  dsimp only
  rintro ⟨p, q, hp0, hq0, hstep, hdisj⟩
  classical
  refine PEqualNP.Outside.L_lib_28107.chk_sound PEqualNP.Outside.L_lib_28107.F0 (fun v => if v < 23 then decide (∃ i, p i = v) else decide (∃ j, q j = v - 23)) ?_
    PEqualNP.Outside.L_lib_28107.T0 [] (by simp) PEqualNP.Outside.L_lib_28107.T0_ok
  rw [← PEqualNP.Outside.L_lib_28107.F0_eq]
  refine PEqualNP.Outside.L_lib_28107.cnf_sat PEqualNP.Outside.L_lib_28107.N0 23 0 2 p q _ (PEqualNP.Outside.L_lib_28107.bnd_sound _ _ PEqualNP.Outside.L_lib_28107.N0_bnd) (by norm_num) (by norm_num)
    hp0 hq0 hstep hdisj ?_ ?_
  · intro v hv
    simp only [hv, if_true, decide_eq_true_eq]
  · intro v hv
    simp only [show ¬ (23 + v < 23) by omega, if_false, Nat.add_sub_cancel_left, decide_eq_true_eq]

