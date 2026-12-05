import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151214_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 0]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [3, 2]⟩, ⟨.and, [9, 8]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151214_aux

theorem PEqualNP.Outside.L_meta_151214 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14754017507706701952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_151214_aux.C0, PEqualNP.Outside.L_meta_151214_aux.fan, by decide, by decide +kernel⟩
