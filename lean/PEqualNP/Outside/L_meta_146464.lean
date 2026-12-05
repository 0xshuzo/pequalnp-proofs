import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146464_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 0]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [9, 1]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 3]⟩, ⟨.and, [12, 7]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146464_aux

theorem PEqualNP.Outside.L_meta_146464 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3674993371883022848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_146464_aux.C0, PEqualNP.Outside.L_meta_146464_aux.fan, by decide, by decide +kernel⟩
