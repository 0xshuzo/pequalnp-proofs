import Mathlib
import PEqualNP.Defs

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_154341 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18379189044480249855 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [3, 5]⟩,
              ⟨.and, [2, 6]⟩,
              ⟨.not, [7]⟩,
              ⟨.and, [3, 5]⟩,
              ⟨.or, [8, 9]⟩], 10⟩, ?_, ?_, ?_⟩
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
      cases a <;> cases b <;> cases c <;>
        cases d <;> cases e <;> cases f <;> decide
