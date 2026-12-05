import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152624_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.not, [4]⟩, ⟨.not, [0]⟩, ⟨.and, [8, 7]⟩, ⟨.not, [3]⟩, ⟨.or, [9, 10]⟩, ⟨.not, [6]⟩, ⟨.or, [11, 12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152624_aux

theorem PEqualNP.Outside.L_meta_152624 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4611545277717774335 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_152624_aux.C0, PEqualNP.Outside.L_meta_152624_aux.fan, by decide, by decide +kernel⟩
