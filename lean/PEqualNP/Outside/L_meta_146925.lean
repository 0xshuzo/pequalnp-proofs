import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146925_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [1, 9]⟩, ⟨.and, [10, 2]⟩, ⟨.or, [11, 3]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146925_aux

theorem PEqualNP.Outside.L_meta_146925 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18392982082562359232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_146925_aux.C0, PEqualNP.Outside.L_meta_146925_aux.fan, by decide, by decide +kernel⟩
