import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148596_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.or, [6, 2]⟩, ⟨.not, [3]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [10, 8]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148596_aux

theorem PEqualNP.Outside.L_meta_148596 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1081144286034067200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_148596_aux.C0, PEqualNP.Outside.L_meta_148596_aux.fan, by decide, by decide +kernel⟩
