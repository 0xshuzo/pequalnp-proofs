import Mathlib
import PEqualNP.Defs

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_152840 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18084767255007068160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[
    ⟨.not, [0]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [4, 9]⟩
  ], 10⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with h | h | h | h | h <;> subst g <;> simp
  · decide
  · first
    | decide
    | intro x
      have hx : x = ![x 0, x 1, x 2, x 3, x 4, x 5] := by
        funext i
        fin_cases i <;> rfl
      rw [hx]
      generalize x 0 = a
      generalize x 1 = b
      generalize x 2 = c
      generalize x 3 = d
      generalize x 4 = e
      generalize x 5 = f
      cases a <;> cases b <;> cases c <;> cases d <;>
        cases e <;> cases f <;> decide
