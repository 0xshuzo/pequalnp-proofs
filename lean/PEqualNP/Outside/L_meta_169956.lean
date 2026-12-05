import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169956_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [5, 3]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [1, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169956_aux

theorem PEqualNP.Outside.L_meta_169956 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14738254667339302912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_169956_aux.C0, PEqualNP.Outside.L_meta_169956_aux.fan, by decide, by decide +kernel⟩
