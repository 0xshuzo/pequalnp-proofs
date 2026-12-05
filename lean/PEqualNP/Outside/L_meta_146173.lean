import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146173_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [5, 1]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [4, 8]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146173_aux

theorem PEqualNP.Outside.L_meta_146173 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974187286282829824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_146173_aux.C0, PEqualNP.Outside.L_meta_146173_aux.fan, by decide, by decide +kernel⟩
