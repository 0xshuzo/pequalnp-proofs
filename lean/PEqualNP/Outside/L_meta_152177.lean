import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152177_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [1]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [10, 4]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152177_aux

theorem PEqualNP.Outside.L_meta_152177 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3472275313561632768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_152177_aux.C0, PEqualNP.Outside.L_meta_152177_aux.fan, by decide, by decide +kernel⟩
