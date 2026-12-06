import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31112

private def left₁ : List ℕ := [1, 2, 17, 27, 31]
private def right₁ : List ℕ :=
  [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23,
   24, 25, 26, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38]
private def left₂ : List ℕ :=
  [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22,
   23, 24, 25, 26, 27, 29, 31, 33, 35, 37]
private def right₂ : List ℕ := [1, 2, 28, 30, 32, 34, 36, 38]

private abbrev Closed (N : List (List ℕ)) (s : List ℕ) :=
  ∀ v ∈ s, v < 39 ∧ (v = 26 ∨ ∃ u ∈ s, u ∈ N.getD v [])

private theorem walk {M N : List (List ℕ)} {s : List ℕ} {a w : ℕ}
    (sub : ∀ v, v < 39 → ∀ u ∈ N.getD v [], u ∈ M.getD v [])
    (edge : w ∈ M.getD 26 []) (start : a ∈ s) (cl : Closed N s)
    (extra : 26 ∈ s → w ∈ s) :
    ∃ p : ℕ → ℕ, p 0 = a ∧ (∀ i, p i ∈ s) ∧ ∀ i, p (i+1) ∈ M.getD (p i) [] := by
  have next (v : {x // x ∈ s}) : ∃ u ∈ s, u ∈ M.getD v.val [] := by
    obtain ⟨bound, eq | ⟨u, hu, he⟩⟩ := cl v.val v.property
    · exact ⟨w, extra (eq ▸ v.property), eq ▸ edge⟩
    · exact ⟨u, hu, sub _ bound _ he⟩
  classical
  let path : ℕ → {x // x ∈ s} := Nat.rec ⟨a, start⟩
    (fun _ v => ⟨(next v).choose, (next v).choose_spec.1⟩)
  exact ⟨fun i => (path i).val, rfl, fun i => (path i).property,
    fun i => (next (path i)).choose_spec.2⟩

end PEqualNP.Outside.L_lib_31112

open PEqualNP.Outside.L_lib_31112 in
theorem PEqualNP.Outside.L_lib_31112 : (let N : List (List ℕ) := [[3, 4], [27, 28], [30, 31], [1, 4, 5], [2, 5, 6], [1, 6, 7], [2, 7, 8], [1, 8, 9], [2, 9, 10], [1, 10, 11], [2, 11, 12], [1, 12, 13], [2, 13, 14], [1, 14, 15], [2, 15, 16], [1, 16, 17], [2, 17, 18], [1, 18, 19], [2, 19, 20], [1, 20, 21], [2, 21, 22], [1, 22, 23], [2, 23, 24], [1, 24, 25], [2, 25, 26], [1, 2, 26], [1, 2], [2, 28, 29], [0, 2, 29], [0, 2], [0, 31, 32], [1, 32, 33], [0, 33, 34], [1, 34, 35], [0, 35, 36], [1, 36, 37], [0, 37, 38], [0, 1, 38], [0, 1]]
∀ M : List (List ℕ), M.length = 39 →
  (∀ v : ℕ, v < 39 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 39 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 17 ∧ q 0 = 32 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  intro N M _ h
  have newEdge : ∃ w ∈ M.getD 26 [], w ∉ ([1, 2] : List ℕ) := by
    by_contra! bad
    have sub : (M.getD 26 []).toFinset ⊆ ([1, 2] : List ℕ).toFinset :=
      fun _ hw => List.mem_toFinset.mpr (bad _ (List.mem_toFinset.mp hw))
    have card := (h 26 (by decide)).2.2.trans (Finset.card_le_card sub)
    exact (by decide : ¬ 3 ≤ ([1, 2] : List ℕ).toFinset.card) card
  obtain ⟨w, edge, fresh⟩ := newEdge
  have pair (a b : List ℕ) (ha : 17 ∈ a) (hb : 32 ∈ b) (dis : ∀ v ∈ a, v ∉ b)
      (ca : Closed N a) (cb : Closed N b) (ea : 26 ∈ a → w ∈ a)
      (eb : 26 ∈ b → w ∈ b) :
      ∃ p q : ℕ → ℕ, p 0 = 17 ∧ q 0 = 32 ∧
        (∀ i, p (i+1) ∈ M.getD (p i) [] ∧ q (i+1) ∈ M.getD (q i) []) ∧
        ∀ i j, p i ≠ q j := by
    have sub := fun v hv => (h v hv).1
    obtain ⟨p, hp, ps, pe⟩ := walk sub edge ha ca ea
    obtain ⟨q, hq, qs, qe⟩ := walk sub edge hb cb eb
    exact ⟨p, q, hp, hq, fun i => ⟨pe i, qe i⟩, fun i j e => dis _ (ps i) (e ▸ qs j)⟩
  have cover : ∀ u ∈ List.range 39, u ∉ ([1, 2] : List ℕ) → u ∈ right₁ ∨ u ∈ left₂ := by
    decide +kernel
  rcases cover w (List.mem_range.mpr ((h 26 (by decide)).2.1 _ edge).1) fresh with hw | hw
  · exact pair left₁ right₁ (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (fun e => False.elim ((by decide : 26 ∉ left₁) e))
      (fun _ => hw)
  · exact pair left₂ right₂ (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (fun _ => hw)
      (fun e => False.elim ((by decide : 26 ∉ right₂) e))
