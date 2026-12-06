import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26529_aux

def walk (nxt : List ℕ) : ℕ → ℕ → ℕ
  | s, 0 => s
  | s, i + 1 => nxt.getD (walk nxt s i) 0

def chkStep (N : List (List ℕ)) (col nxt : List ℕ) (tag : ℕ) : Bool :=
  (List.range N.length).all (fun v =>
    match col.getD v 0 == tag with
    | true =>
        decide (nxt.getD v 0 < N.length) &&
        decide (nxt.getD v 0 ∈ N.getD v []) &&
        (col.getD (nxt.getD v 0) 0 == tag)
    | false => true)

theorem chkStep_sound (N : List (List ℕ)) (col nxt : List ℕ) (tag : ℕ) (h : chkStep N col nxt tag = true)
    (v : ℕ) (hv : v < N.length) (hc : col.getD v 0 = tag) :
    nxt.getD v 0 < N.length ∧ nxt.getD v 0 ∈ N.getD v [] ∧ col.getD (nxt.getD v 0) 0 = tag := by
  simp only [chkStep, List.all_eq_true, List.mem_range] at h
  have h1 := h v hv
  rw [hc, beq_self_eq_true] at h1
  dsimp only at h1
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
  exact ⟨h1.1.1, h1.1.2, h1.2⟩

theorem walk_inv (N : List (List ℕ)) (col nxt : List ℕ) (s tag : ℕ) (hs : s < N.length) (hcs : col.getD s 0 = tag)
    (hstep : chkStep N col nxt tag = true) :
    ∀ i : ℕ, walk nxt s i < N.length ∧ col.getD (walk nxt s i) 0 = tag ∧
      walk nxt s (i + 1) ∈ N.getD (walk nxt s i) [] := by
  intro i
  induction i with
  | zero =>
    have h0 := chkStep_sound N col nxt tag hstep s hs hcs
    exact ⟨hs, hcs, h0.2.1⟩
  | succ k ih =>
    have hstep_k := chkStep_sound N col nxt tag hstep (walk nxt s k) ih.1 ih.2.1
    have hnext := chkStep_sound N col nxt tag hstep (walk nxt s (k + 1)) hstep_k.1 hstep_k.2.2
    exact ⟨hstep_k.1, hstep_k.2.2, hnext.2.1⟩

theorem walks_sound (N : List (List ℕ)) (col nxt : List ℕ) (s0 s1 : ℕ)
    (hs0 : s0 < N.length) (hs1 : s1 < N.length)
    (hc0 : col.getD s0 0 = 1) (hc1 : col.getD s1 0 = 2)
    (h1 : chkStep N col nxt 1 = true) (h2 : chkStep N col nxt 2 = true) :
    ∃ p q : ℕ → ℕ, p 0 = s0 ∧ q 0 = s1 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  have hp := walk_inv N col nxt s0 1 hs0 hc0 h1
  have hq := walk_inv N col nxt s1 2 hs1 hc1 h2
  refine ⟨walk nxt s0, walk nxt s1, rfl, rfl, fun i => ⟨(hp i).2.2, (hq i).2.2⟩, fun i j heq => ?_⟩
  have c1 := (hp i).2.1
  have c2 := (hq j).2.1
  rw [heq] at c1
  omega

def adjData : List (List ℕ) := [[2, 5], [0, 5], [4, 6], [0, 2, 4], [1, 3], [1, 6], [1, 3]]
def colData : List ℕ := [1, 1, 1, 2, 2, 1, 1]
def nxtData : List ℕ := [2, 0, 6, 4, 3, 1, 1]

theorem h_s0 : 1 < adjData.length := by decide
theorem h_s1 : 3 < adjData.length := by decide
theorem h_c0 : colData.getD 1 0 = 1 := by decide
theorem h_c1 : colData.getD 3 0 = 2 := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem h_step1 : chkStep adjData colData nxtData 1 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem h_step2 : chkStep adjData colData nxtData 2 = true := by decide +kernel

end PEqualNP.Outside.L_lib_26529_aux

theorem PEqualNP.Outside.L_lib_26529 : (
  let N : List (List ℕ) := [[2, 5], [0, 5], [4, 6], [0, 2, 4], [1, 3], [1, 6], [1, 3]]
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 3 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
  ) := by
  exact PEqualNP.Outside.L_lib_26529_aux.walks_sound _ _ _ 1 3
    PEqualNP.Outside.L_lib_26529_aux.h_s0 PEqualNP.Outside.L_lib_26529_aux.h_s1
    PEqualNP.Outside.L_lib_26529_aux.h_c0 PEqualNP.Outside.L_lib_26529_aux.h_c1
    PEqualNP.Outside.L_lib_26529_aux.h_step1 PEqualNP.Outside.L_lib_26529_aux.h_step2
