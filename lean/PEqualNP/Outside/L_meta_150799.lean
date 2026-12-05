import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150799_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.not, [4]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [3, 0]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150799_aux

theorem PEqualNP.Outside.L_meta_150799 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249977906108869120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_150799_aux.C0, PEqualNP.Outside.L_meta_150799_aux.fan, by decide, by decide +kernel⟩
