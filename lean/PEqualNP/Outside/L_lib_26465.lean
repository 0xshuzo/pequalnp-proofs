import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26465

private def run {k : ℕ} (next : Fin k → Fin k) (start : Fin k) : ℕ → Fin k
  | 0 => start
  | i + 1 => next (run next start i)

private def pNext (v : Fin 3) : Fin 3 :=
  if h : v.val + 1 < 3 then ⟨v.val + 1, h⟩ else 0

private def qNext (v : Fin 4) : Fin 4 :=
  if h : v.val + 1 < 4 then ⟨v.val + 1, h⟩ else 0

private def pVertex (v : Fin 3) : ℕ := ([1, 3, 7] : List ℕ).getD v.val 0
private def qVertex (v : Fin 4) : ℕ := ([2, 4, 8, 0] : List ℕ).getD v.val 0

private theorem walkEdge {k : ℕ} {adj : List (List ℕ)}
    (vertex : Fin k → ℕ) (next : Fin k → Fin k) (start : Fin k)
    (checked : ∀ v, vertex (next v) ∈ adj.getD (vertex v) []) :
    ∀ i : ℕ, vertex (run next start (i + 1)) ∈ adj.getD (vertex (run next start i)) [] :=
  fun i => checked (run next start i)

private theorem disjoint : ∀ u v, pVertex u ≠ qVertex v := by decide

end PEqualNP.Outside.L_lib_26465

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_lib_26465 : let N : List (List ℕ) := [[2, 3], [0, 3, 5], [3, 4], [4, 7], [1, 8], [0, 6], [0, 2], [1, 4], [0, 1]]
∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 2 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  refine ⟨fun i => PEqualNP.Outside.L_lib_26465.pVertex (PEqualNP.Outside.L_lib_26465.run PEqualNP.Outside.L_lib_26465.pNext 0 i),
    fun i => PEqualNP.Outside.L_lib_26465.qVertex (PEqualNP.Outside.L_lib_26465.run PEqualNP.Outside.L_lib_26465.qNext 0 i), rfl, rfl, ?_, ?_⟩
  · intro i
    exact ⟨PEqualNP.Outside.L_lib_26465.walkEdge PEqualNP.Outside.L_lib_26465.pVertex PEqualNP.Outside.L_lib_26465.pNext 0 (by decide) i,
      PEqualNP.Outside.L_lib_26465.walkEdge PEqualNP.Outside.L_lib_26465.qVertex PEqualNP.Outside.L_lib_26465.qNext 0 (by decide) i⟩
  · intro i j
    exact PEqualNP.Outside.L_lib_26465.disjoint _ _
