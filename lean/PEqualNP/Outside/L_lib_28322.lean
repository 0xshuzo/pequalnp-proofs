import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28322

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

def N0 : List (List ℕ) := [[5, 6, 7, 8], [9, 10], [11, 12], [13, 14, 15, 16], [0, 17], [1, 2, 6, 7, 8], [1, 2, 7, 8], [1, 2, 8], [1, 2], [2, 3, 10], [2, 3], [3, 4, 12], [3, 4], [0, 4, 14, 15, 16], [0, 4, 15, 16], [0, 4, 16], [0, 4], [0, 1]]

def F0 : List (List ℕ) := [[10], [56], [1, 37], [3, 39], [5, 41], [7, 43], [9, 45], [11, 47], [13, 49], [15, 51], [17, 53], [19, 55], [21, 57], [23, 59], [25, 61], [27, 63], [29, 65], [31, 67], [33, 69], [35, 71], [1, 10, 12, 14, 16], [3, 18, 20], [5, 22, 24], [7, 26, 28, 30, 32], [9, 0, 34], [11, 2, 4, 12, 14, 16], [13, 2, 4, 14, 16], [15, 2, 4, 16], [17, 2, 4], [19, 4, 6, 20], [21, 4, 6], [23, 6, 8, 24], [25, 6, 8], [27, 0, 8, 28, 30, 32], [29, 0, 8, 30, 32], [31, 0, 8, 32], [33, 0, 8], [35, 0, 2], [37, 46, 48, 50, 52], [39, 54, 56], [41, 58, 60], [43, 62, 64, 66, 68], [45, 36, 70], [47, 38, 40, 48, 50, 52], [49, 38, 40, 50, 52], [51, 38, 40, 52], [53, 38, 40], [55, 40, 42, 56], [57, 40, 42], [59, 42, 44, 60], [61, 42, 44], [63, 36, 44, 64, 66, 68], [65, 36, 44, 66, 68], [67, 36, 44, 68], [69, 36, 44], [71, 36, 38]]

theorem F0_eq : cnf N0 18 5 10 = F0 := by decide +kernel

theorem N0_bnd : N0.all (fun l => l.all (fun w => decide (w < 18))) = true := by decide +kernel

def T0 : Tr := (.u 0 10 (.u 1 56 (.u 7 47 (.u 12 21 (.b 2 (.b 1 (.u 28 17 (.u 27 15 (.u 25 12 (.x 26)))) (.u 3 39 (.u 21 18 (.u 29 6 (.u 5 43 (.u 48 40 (.b 4 (.b 0 (.u 36 33 (.u 35 31 (.u 34 29 (.u 23 26 (.x 33))))) (.u 2 37 (.u 55 71 (.u 42 45 (.u 50 61 (.u 40 58 (.x 49))))))) (.u 6 45 (.u 50 61 (.u 40 58 (.x 49))))))))))) (.u 4 41 (.u 48 42 (.u 5 7 (.b 1 (.b 4 (.u 32 25 (.u 22 22 (.x 31))) (.u 6 45 (.b 0 (.u 24 34 (.x 37)) (.u 2 37 (.u 54 69 (.u 53 67 (.u 52 65 (.u 41 62 (.x 51))))))))) (.u 3 39 (.u 46 53 (.u 45 51 (.u 44 49 (.u 38 37 (.u 55 71 (.u 42 45 (.u 54 69 (.u 53 67 (.u 52 65 (.u 41 62 (.x 51)))))))))))))))))))))

theorem T0_ok : chk F0 T0 [] = true := by decide +kernel

end PEqualNP.Outside.L_lib_28322

theorem PEqualNP.Outside.L_lib_28322 : (
  let N : List (List ℕ) := [[5, 6, 7, 8], [9, 10], [11, 12], [13, 14, 15, 16], [0, 17], [1, 2, 6, 7, 8], [1, 2, 7, 8], [1, 2, 8], [1, 2], [2, 3, 10], [2, 3], [3, 4, 12], [3, 4], [0, 4, 14, 15, 16], [0, 4, 15, 16], [0, 4, 16], [0, 4], [0, 1]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 10 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j))
  ) := by
  dsimp only
  rintro ⟨p, q, hp0, hq0, hstep, hdisj⟩
  classical
  refine PEqualNP.Outside.L_lib_28322.chk_sound PEqualNP.Outside.L_lib_28322.F0 (fun v => if v < 18 then decide (∃ i, p i = v) else decide (∃ j, q j = v - 18)) ?_
    PEqualNP.Outside.L_lib_28322.T0 [] (by simp) PEqualNP.Outside.L_lib_28322.T0_ok
  rw [← PEqualNP.Outside.L_lib_28322.F0_eq]
  refine PEqualNP.Outside.L_lib_28322.cnf_sat PEqualNP.Outside.L_lib_28322.N0 18 5 10 p q _ (PEqualNP.Outside.L_lib_28322.bnd_sound _ _ PEqualNP.Outside.L_lib_28322.N0_bnd) (by norm_num) (by norm_num)
    hp0 hq0 hstep hdisj ?_ ?_
  · intro v hv
    simp only [hv, if_true, decide_eq_true_eq]
  · intro v hv
    simp only [show ¬ (18 + v < 18) by omega, if_false, Nat.add_sub_cancel_left, decide_eq_true_eq]

