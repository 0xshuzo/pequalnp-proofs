import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31126

def base : List (List ℕ) := [[3, 4], [7, 8], [19, 20], [1, 4, 5], [2, 5, 6], [1, 2, 6], [1, 2], [2, 8, 9], [0, 9, 10], [2, 10, 11], [0, 11, 12], [2, 12, 13], [0, 13, 14], [2, 14, 15], [0, 15, 16], [2, 16, 17], [0, 17, 18], [0, 2, 18], [0, 2], [0, 20, 21], [1, 21, 22], [0, 22, 23], [1, 23, 24], [0, 24, 25], [1, 25, 26], [0, 26, 27], [1, 27, 28], [0, 28, 29], [1, 29, 30], [0, 30, 31], [1, 31, 32], [0, 32, 33], [1, 33, 34], [0, 1, 34], [0, 1]]

def rightSet : ℕ → List ℕ
  | 7 => [1, 2, 8, 10, 12, 14, 16, 18, 19, 20, 24]
  | 19 => [1, 2, 7, 20, 24]
  | 20 => [0, 3, 4, 5, 6, 20, 22, 24, 26, 28, 30, 32, 34]
  | 24 => [0, 3, 4, 5, 6, 24, 25]
  | _ => [1, 2, 7, 19, 20, 24]

def leftSet (w : ℕ) : List ℕ :=
  (if w = 24 then [1, 2, 7, 17, 19, 20] else List.range 35).filter
    (fun x => !(rightSet w).contains x)

def live (w : ℕ) (S : List ℕ) : Bool :=
  S.all fun x => decide (x < 35) && S.any fun y =>
    (base.getD x []).contains y || (x == 6 && y == w)

theorem cert : ∀ w : Fin 35, w.val ≠ 1 → w.val ≠ 2 → w.val ≠ 6 →
    17 ∈ leftSet w ∧ 24 ∈ rightSet w ∧
    live w (leftSet w) = true ∧ live w (rightSet w) = true := by
  decide +kernel

theorem walk {M : List (List ℕ)} {S : List ℕ} {s : ℕ} (hs : s ∈ S)
    (step : ∀ x ∈ S, ∃ y ∈ S, y ∈ M.getD x []) :
    ∃ p : ℕ → ℕ, p 0 = s ∧ (∀ i, p i ∈ S) ∧ ∀ i, p (i+1) ∈ M.getD (p i) [] := by
  let f (x : {v // v ∈ S}) : {v // v ∈ S} :=
    ⟨(step x x.property).choose, (step x x.property).choose_spec.1⟩
  let p (i : ℕ) := f^[i] ⟨s, hs⟩
  refine ⟨fun i => (p i).val, rfl, fun i => (p i).property, ?_⟩
  intro i
  change (f^[i+1] ⟨s, hs⟩).val ∈ M.getD (p i).val []
  rw [Function.iterate_succ_apply']
  exact (step (p i) (p i).property).choose_spec.2

end PEqualNP.Outside.L_lib_31126

open PEqualNP.Outside.L_lib_31126

theorem PEqualNP.Outside.L_lib_31126 : (let N : List (List ℕ) := [[3, 4], [7, 8], [19, 20], [1, 4, 5], [2, 5, 6], [1, 2, 6], [1, 2], [2, 8, 9], [0, 9, 10], [2, 10, 11], [0, 11, 12], [2, 12, 13], [0, 13, 14], [2, 14, 15], [0, 15, 16], [2, 16, 17], [0, 17, 18], [0, 2, 18], [0, 2], [0, 20, 21], [1, 21, 22], [0, 22, 23], [1, 23, 24], [0, 24, 25], [1, 25, 26], [0, 26, 27], [1, 27, 28], [0, 28, 29], [1, 29, 30], [0, 30, 31], [1, 31, 32], [0, 32, 33], [1, 33, 34], [0, 1, 34], [0, 1]]
∀ M : List (List ℕ), M.length = 35 →
  (∀ v : ℕ, v < 35 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 35 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 17 ∧ q 0 = 24 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  intro N M _ h
  have h6 := h 6 (by decide)
  have extra : ∃ w ∈ M.getD 6 [], w ∉ ([1, 2] : List ℕ) := by
    by_contra! hn
    have sub : (M.getD 6 []).toFinset ⊆ ([1, 2] : List ℕ).toFinset := by
      simpa only [List.subset_def, Finset.subset_iff, List.mem_toFinset] using hn
    have le := Finset.card_le_card sub
    have two : ([1, 2] : List ℕ).toFinset.card = 2 := by decide
    have three := h6.2.2
    omega
  obtain ⟨w, hw, hnot⟩ := extra
  obtain ⟨hlt, hne⟩ := h6.2.1 w hw
  have excluded : w ≠ 1 ∧ w ≠ 2 := by simpa using hnot
  obtain ⟨ha, hb, hA, hB⟩ := cert ⟨w, hlt⟩ excluded.1 excluded.2 hne
  have step (S : List ℕ) (liveS : live w S = true) (x : ℕ) (hx : x ∈ S) :
      ∃ y ∈ S, y ∈ M.getD x [] := by
    simp only [live, List.all_eq_true, List.any_eq_true, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, List.contains_iff_mem] at liveS
    obtain ⟨bound, y, hy, edge⟩ := liveS x hx
    refine ⟨y, hy, ?_⟩
    rcases edge with old | added
    · exact (h x bound).1 y old
    · obtain ⟨rfl, rfl⟩ := added
      exact hw
  obtain ⟨p, hp, pp, ps⟩ := walk ha (step _ hA)
  obtain ⟨q, hq, qq, qs⟩ := walk hb (step _ hB)
  refine ⟨p, q, hp, hq, fun i => ⟨ps i, qs i⟩, ?_⟩
  intro i j eq
  have dis := (List.mem_filter.mp (pp i)).2
  simp [eq, qq j] at dis
