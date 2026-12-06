import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26526

private def walk (δ : ℕ → ℕ) (v : ℕ) : ℕ → ℕ
  | 0 => v
  | i + 1 => δ (walk δ v i)

private theorem walk_mem {δ : ℕ → ℕ} {S : List ℕ} {v : ℕ} (hv : v ∈ S)
    (hcl : ∀ x ∈ S, δ x ∈ S) : ∀ i, walk δ v i ∈ S := by
  intro i
  induction i with
  | zero => exact hv
  | succ i ih => exact hcl _ ih

private theorem walk_step {δ : ℕ → ℕ} {S : List ℕ} {N : List (List ℕ)}
    (h : ∀ x ∈ S, δ x ∈ N.getD x []) {v : ℕ} (i : ℕ) (hm : walk δ v i ∈ S) :
    walk δ v (i + 1) ∈ N.getD (walk δ v i) [] := h _ hm

end PEqualNP.Outside.L_lib_26526

theorem PEqualNP.Outside.L_lib_26526 : (
  let N : List (List ℕ) := [[1, 6], [2, 6], [0, 4], [1, 2, 4, 5], [0, 5], [0, 3], [0, 3]]
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 3 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
  ) := by
  have hp : ∀ x ∈ [0, 6], (List.lookup x [(0, 6), (6, 0)]).getD x ∈ ([[1, 6], [2, 6], [0, 4], [1, 2, 4, 5], [0, 5], [0, 3], [0, 3]] : List (List ℕ)).getD x [] := by decide
  have hpS : ∀ x ∈ [0, 6], (List.lookup x [(0, 6), (6, 0)]).getD x ∈ [0, 6] := by decide
  have hq : ∀ x ∈ [3, 5], (List.lookup x [(3, 5), (5, 3)]).getD x ∈ ([[1, 6], [2, 6], [0, 4], [1, 2, 4, 5], [0, 5], [0, 3], [0, 3]] : List (List ℕ)).getD x [] := by decide
  have hqS : ∀ x ∈ [3, 5], (List.lookup x [(3, 5), (5, 3)]).getD x ∈ [3, 5] := by decide
  have hd : ∀ a ∈ [0, 6], ∀ b ∈ [3, 5], a ≠ b := by decide
  refine ⟨PEqualNP.Outside.L_lib_26526.walk (fun v => (List.lookup v [(0, 6), (6, 0)]).getD v) 0, PEqualNP.Outside.L_lib_26526.walk (fun v => (List.lookup v [(3, 5), (5, 3)]).getD v) 3, rfl, rfl, fun i => ⟨PEqualNP.Outside.L_lib_26526.walk_step hp i (PEqualNP.Outside.L_lib_26526.walk_mem (by decide) hpS i),
    PEqualNP.Outside.L_lib_26526.walk_step hq i (PEqualNP.Outside.L_lib_26526.walk_mem (by decide) hqS i)⟩, ?_⟩
  intro i j h
  exact hd _ (PEqualNP.Outside.L_lib_26526.walk_mem (by decide) hpS i) _ (PEqualNP.Outside.L_lib_26526.walk_mem (by decide) hqS j) h
