import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142164_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [5, 7]⟩], 8⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142164_aux

theorem PEqualNP.Outside.L_meta_142164 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17072280785811144704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨PEqualNP.Outside.L_meta_142164_aux.C0, PEqualNP.Outside.L_meta_142164_aux.fan, by decide, by decide +kernel⟩
