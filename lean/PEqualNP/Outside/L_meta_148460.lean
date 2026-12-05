import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148460_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [6, 4]⟩, ⟨.not, [8]⟩, ⟨.or, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148460_aux

theorem PEqualNP.Outside.L_meta_148460 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361700868401070080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_148460_aux.C0, PEqualNP.Outside.L_meta_148460_aux.fan, by decide, by decide +kernel⟩
