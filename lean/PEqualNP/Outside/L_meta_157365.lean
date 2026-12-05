import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157365_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [4]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [3, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157365_aux

theorem PEqualNP.Outside.L_meta_157365 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374950363317989376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_157365_aux.C0, PEqualNP.Outside.L_meta_157365_aux.fan, by decide, by decide +kernel⟩
