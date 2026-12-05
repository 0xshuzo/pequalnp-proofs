import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152833_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.not, [0]⟩, ⟨.not, [2]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [7, 10]⟩, ⟨.and, [6, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152833_aux

theorem PEqualNP.Outside.L_meta_152833 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1162102084 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_152833_aux.C0, PEqualNP.Outside.L_meta_152833_aux.fan, by decide, by decide +kernel⟩
