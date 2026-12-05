import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146873_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.and, [1, 0]⟩, ⟨.not, [2]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [10, 8]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146873_aux

theorem PEqualNP.Outside.L_meta_146873 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (578721348344875008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_146873_aux.C0, PEqualNP.Outside.L_meta_146873_aux.fan, by decide, by decide +kernel⟩
