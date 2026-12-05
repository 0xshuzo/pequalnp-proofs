import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152053_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.not, [7]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [4, 11]⟩, ⟨.or, [9, 12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152053_aux

theorem PEqualNP.Outside.L_meta_152053 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6293591364715631616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_152053_aux.C0, PEqualNP.Outside.L_meta_152053_aux.fan, by decide, by decide +kernel⟩
