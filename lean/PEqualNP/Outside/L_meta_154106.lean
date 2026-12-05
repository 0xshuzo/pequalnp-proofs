import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154106_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [4, 1]⟩, ⟨.not, [1]⟩, ⟨.and, [9, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [11, 8]⟩, ⟨.or, [10, 12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154106_aux

theorem PEqualNP.Outside.L_meta_154106 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9223175003082542284 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_154106_aux.C0, PEqualNP.Outside.L_meta_154106_aux.fan, by decide, by decide +kernel⟩
