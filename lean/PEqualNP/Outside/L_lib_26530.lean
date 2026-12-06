import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26530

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

end PEqualNP.Outside.L_lib_26530

theorem PEqualNP.Outside.L_lib_26530 : (
  let N : List (List ℕ) := [[1, 5], [2, 5], [3, 4], [0, 4], [1, 2, 3], [0, 4]]
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 4 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
  ) := by
  have hp : ∀ x ∈ [0, 5], (List.lookup x [(0, 5), (5, 0)]).getD x ∈ ([[1, 5], [2, 5], [3, 4], [0, 4], [1, 2, 3], [0, 4]] : List (List ℕ)).getD x [] := by decide
  have hpS : ∀ x ∈ [0, 5], (List.lookup x [(0, 5), (5, 0)]).getD x ∈ [0, 5] := by decide
  have hq : ∀ x ∈ [2, 4], (List.lookup x [(4, 2), (2, 4)]).getD x ∈ ([[1, 5], [2, 5], [3, 4], [0, 4], [1, 2, 3], [0, 4]] : List (List ℕ)).getD x [] := by decide
  have hqS : ∀ x ∈ [2, 4], (List.lookup x [(4, 2), (2, 4)]).getD x ∈ [2, 4] := by decide
  have hd : ∀ a ∈ [0, 5], ∀ b ∈ [2, 4], a ≠ b := by decide
  refine ⟨PEqualNP.Outside.L_lib_26530.walk (fun v => (List.lookup v [(0, 5), (5, 0)]).getD v) 0, PEqualNP.Outside.L_lib_26530.walk (fun v => (List.lookup v [(4, 2), (2, 4)]).getD v) 4, rfl, rfl, fun i => ⟨PEqualNP.Outside.L_lib_26530.walk_step hp i (PEqualNP.Outside.L_lib_26530.walk_mem (by decide) hpS i),
    PEqualNP.Outside.L_lib_26530.walk_step hq i (PEqualNP.Outside.L_lib_26530.walk_mem (by decide) hqS i)⟩, ?_⟩
  intro i j h
  exact hd _ (PEqualNP.Outside.L_lib_26530.walk_mem (by decide) hpS i) _ (PEqualNP.Outside.L_lib_26530.walk_mem (by decide) hqS j) h
