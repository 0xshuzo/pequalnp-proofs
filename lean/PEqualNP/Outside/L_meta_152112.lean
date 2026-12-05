import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152112_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.and, [0, 6]⟩, ⟨.not, [3]⟩, ⟨.not, [7]⟩, ⟨.and, [9, 1]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152112_aux

theorem PEqualNP.Outside.L_meta_152112 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4966983229319695596 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_152112_aux.C0, PEqualNP.Outside.L_meta_152112_aux.fan, by decide, by decide +kernel⟩
