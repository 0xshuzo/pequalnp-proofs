import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151386_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.not, [5]⟩, ⟨.not, [2]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [9, 10]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151386_aux

theorem PEqualNP.Outside.L_meta_151386 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17433981649934156033 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_151386_aux.C0, PEqualNP.Outside.L_meta_151386_aux.fan, by decide, by decide +kernel⟩
