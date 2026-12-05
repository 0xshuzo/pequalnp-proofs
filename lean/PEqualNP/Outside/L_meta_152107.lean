import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152107_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [7, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152107_aux

theorem PEqualNP.Outside.L_meta_152107 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4919127337762816000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_152107_aux.C0, PEqualNP.Outside.L_meta_152107_aux.fan, by decide, by decide +kernel⟩
