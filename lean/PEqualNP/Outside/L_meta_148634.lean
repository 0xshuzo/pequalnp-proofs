import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148634_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.not, [4]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [9, 2]⟩, ⟨.and, [6, 10]⟩, ⟨.and, [8, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148634_aux

theorem PEqualNP.Outside.L_meta_148634 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574462975903318208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_148634_aux.C0, PEqualNP.Outside.L_meta_148634_aux.fan, by decide, by decide +kernel⟩
