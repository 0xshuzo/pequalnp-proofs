import Mathlib.Data.Finset.Card
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.IntervalCases
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28885_aux

def NN : List (List ℕ) := [[2, 6], [2, 3], [3, 6], [4, 7, 8, 9], [5, 7, 8], [0, 9], [1, 7], [1, 8], [1, 9], [0, 1, 4]]

def check (E : List (ℕ × ℕ)) (S T : List ℕ) : Bool :=
  decide (0 ∈ S) && decide (1 ∈ T) && S.all (fun v => decide (v ∉ T)) &&
  S.all (fun v => decide (v < 10) && S.any (fun w => decide (w ∈ NN.getD v []) || decide ((v, w) ∈ E))) &&
  T.all (fun v => decide (v < 10) && T.any (fun w => decide (w ∈ NN.getD v []) || decide ((v, w) ∈ E)))

theorem walk (M : List (List ℕ)) (S : List ℕ) (a : ℕ) (ha : a ∈ S)
    (h : ∀ v ∈ S, ∃ w ∈ S, w ∈ M.getD v []) :
    ∃ p : ℕ → ℕ, p 0 = a ∧ ∀ i, p (i + 1) ∈ M.getD (p i) [] ∧ p i ∈ S := by
  classical
  let f : ℕ → ℕ := fun v => if h' : ∃ w ∈ S, w ∈ M.getD v [] then h'.choose else v
  have hf : ∀ v ∈ S, f v ∈ S ∧ f v ∈ M.getD v [] := by
    intro v hv
    have h' := h v hv
    simp only [f, dif_pos h']
    exact h'.choose_spec
  have hp : ∀ i, f^[i] a ∈ S := by
    intro i
    induction i with
    | zero => exact ha
    | succ n ih => rw [Function.iterate_succ_apply']; exact (hf _ ih).1
  refine ⟨fun i => f^[i] a, rfl, fun i => ⟨?_, hp i⟩⟩
  show f^[i+1] a ∈ M.getD (f^[i] a) []
  rw [Function.iterate_succ_apply']
  exact (hf _ (hp i)).2

theorem key (M : List (List ℕ)) (hN : ∀ v : ℕ, v < 10 → ∀ w ∈ NN.getD v [], w ∈ M.getD v [])
    (E : List (ℕ × ℕ)) (hE : ∀ e ∈ E, e.2 ∈ M.getD e.1 []) (S T : List ℕ)
    (hc : check E S T = true) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    Bool.or_eq_true] at hc
  obtain ⟨⟨⟨⟨h0, h1⟩, hd⟩, hS⟩, hT⟩ := hc
  have cl : ∀ U : List ℕ, (∀ x ∈ U, x < 10 ∧ ∃ w ∈ U, w ∈ NN.getD x [] ∨ (x, w) ∈ E) →
      ∀ v ∈ U, ∃ w ∈ U, w ∈ M.getD v [] := by
    intro U hU v hv
    obtain ⟨hv10, w, hw, hw'⟩ := hU v hv
    refine ⟨w, hw, ?_⟩
    rcases hw' with hw' | hw'
    · exact hN v hv10 w hw'
    · exact hE _ hw'
  obtain ⟨p, hp0, hp⟩ := walk M S 0 h0 (cl S hS)
  obtain ⟨q, hq0, hq⟩ := walk M T 1 h1 (cl T hT)
  refine ⟨p, q, hp0, hq0, fun i => ⟨(hp i).1, (hq i).1⟩, ?_⟩
  intro i j hij
  have := hd _ (hp i).2
  rw [hij] at this
  exact this (hq j).2

theorem extra (L : List ℕ) (a b : ℕ) (h : 3 ≤ L.toFinset.card) : ∃ w ∈ L, w ≠ a ∧ w ≠ b := by
  classical
  by_contra hc
  push_neg at hc
  have hsub : L.toFinset ⊆ {a, b} := by
    intro x hx
    rw [List.mem_toFinset] at hx
    by_cases hxa : x = a
    · simp [hxa]
    · simp [hc x hx hxa]
  have := Finset.card_le_card hsub
  have h2 : ({a, b} : Finset ℕ).card ≤ 2 := Finset.card_le_two
  omega

end PEqualNP.Outside.L_lib_28885_aux

open PEqualNP.Outside.L_lib_28885_aux in
theorem PEqualNP.Outside.L_lib_28885 : let N : List (List ℕ) := [[2, 6], [2, 3], [3, 6], [4, 7, 8, 9], [5, 7, 8], [0, 9], [1, 7], [1, 8], [1, 9], [0, 1, 4]]
∀ M : List (List ℕ), M.length = 10 →
  (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ hM
  have hN : ∀ v : ℕ, v < 10 → ∀ w ∈ NN.getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  have ext : ∀ v a b : ℕ, v < 10 → ∃ w ∈ M.getD v [], w < 10 ∧ w ≠ v ∧ w ≠ a ∧ w ≠ b := by
    intro v a b hv
    obtain ⟨w, hw, hwa, hwb⟩ := extra _ a b (hM v hv).2.2
    exact ⟨w, hw, ((hM v hv).2.1 w hw).1, ((hM v hv).2.1 w hw).2, hwa, hwb⟩
  obtain ⟨w0, h0, l0, n0, a0, b0⟩ := ext 0 2 6 (by norm_num)
  interval_cases w0 <;> try omega
  · obtain ⟨w2, h2, l2, n2, a2, b2⟩ := ext 2 3 6 (by norm_num)
    interval_cases w2 <;> try omega
    · exact key M hN [(0, 1), (2, 0)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> assumption) [0, 2, 9] [1, 3, 4, 6, 7, 8] (by decide)
    · exact key M hN [(0, 1), (2, 1)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> assumption) [0, 6, 7, 8, 9] [1, 2] (by decide)
    · exact key M hN [(0, 1), (2, 4)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> assumption) [0, 2, 4, 8, 9] [1, 3, 6, 7] (by decide)
    · exact key M hN [(0, 1), (2, 5)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> assumption) [0, 2, 5] [1, 3, 4, 6, 7, 8, 9] (by decide)
    · obtain ⟨w6, h6, l6, n6, a6, b6⟩ := ext 6 1 7 (by norm_num)
      interval_cases w6 <;> try omega
      · exact key M hN [(0, 1), (2, 7), (6, 0)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) [0, 6, 9] [1, 2, 3, 4, 7, 8] (by decide)
      · exact key M hN [(0, 1), (2, 7), (6, 2)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) [0, 2, 6, 9] [1, 3, 4, 7, 8] (by decide)
      · exact key M hN [(0, 1), (2, 7), (6, 3)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) [0, 3, 6, 9] [1, 2, 4, 7, 8] (by decide)
      · exact key M hN [(0, 1), (2, 7), (6, 4)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) [0, 4, 6, 8, 9] [1, 2, 3, 7] (by decide)
      · exact key M hN [(0, 1), (2, 7), (6, 5)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) [0, 5, 6] [1, 2, 3, 4, 7, 8, 9] (by decide)
      · exact key M hN [(0, 1), (2, 7), (6, 8)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) [0, 6, 8, 9] [1, 2, 3, 4, 7] (by decide)
      · exact key M hN [(0, 1), (2, 7), (6, 9)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) [0, 6, 9] [1, 2, 3, 4, 7, 8] (by decide)
    · exact key M hN [(0, 1), (2, 8)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> assumption) [0, 2, 8, 9] [1, 3, 4, 6, 7] (by decide)
    · exact key M hN [(0, 1), (2, 9)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> assumption) [0, 2, 9] [1, 3, 4, 6, 7, 8] (by decide)
  · exact key M hN [(0, 3)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he; assumption) [0, 3, 7, 8, 9] [1, 2, 6] (by decide)
  · exact key M hN [(0, 4)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he; assumption) [0, 4, 7, 8, 9] [1, 2, 6] (by decide)
  · exact key M hN [(0, 5)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he; assumption) [0, 5, 7, 8, 9] [1, 2, 6] (by decide)
  · exact key M hN [(0, 7)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he; assumption) [0, 7, 8, 9] [1, 2, 6] (by decide)
  · exact key M hN [(0, 8)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he; assumption) [0, 7, 8, 9] [1, 2, 6] (by decide)
  · exact key M hN [(0, 9)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he; assumption) [0, 7, 8, 9] [1, 2, 6] (by decide)
