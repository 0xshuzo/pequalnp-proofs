import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152739_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [9, 1]⟩, ⟨.or, [10, 8]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152739_aux

theorem PEqualNP.Outside.L_meta_152739 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18225202294661377260 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_152739_aux.C0, PEqualNP.Outside.L_meta_152739_aux.fan, by decide, by decide +kernel⟩
