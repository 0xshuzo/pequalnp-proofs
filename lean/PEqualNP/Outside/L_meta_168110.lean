import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168110_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.and, [2, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [9, 8]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168110_aux

theorem PEqualNP.Outside.L_meta_168110 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (275954512079530 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_168110_aux.C0, PEqualNP.Outside.L_meta_168110_aux.fan, by decide, by decide +kernel⟩
