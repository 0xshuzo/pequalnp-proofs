import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152253_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 0]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [4, 8]⟩, ⟨.not, [3]⟩, ⟨.and, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152253_aux

theorem PEqualNP.Outside.L_meta_152253 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777081150603264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_152253_aux.C0, PEqualNP.Outside.L_meta_152253_aux.fan, by decide, by decide +kernel⟩
