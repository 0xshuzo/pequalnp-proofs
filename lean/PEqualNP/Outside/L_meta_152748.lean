import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152748_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 0]⟩, ⟨.or, [6, 5]⟩, ⟨.not, [7]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [9, 1]⟩, ⟨.or, [3, 10]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152748_aux

theorem PEqualNP.Outside.L_meta_152748 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (844437815164930 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_152748_aux.C0, PEqualNP.Outside.L_meta_152748_aux.fan, by decide, by decide +kernel⟩
