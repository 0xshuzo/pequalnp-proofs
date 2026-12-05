import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154283_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [7, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154283_aux

theorem PEqualNP.Outside.L_meta_154283 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432388781177893104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_154283_aux.C0, PEqualNP.Outside.L_meta_154283_aux.fan, by decide, by decide +kernel⟩
