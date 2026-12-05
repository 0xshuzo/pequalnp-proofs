import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168458_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [0, 5]⟩, ⟨.not, [8]⟩, ⟨.and, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168458_aux

theorem PEqualNP.Outside.L_meta_168458 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3074457342754947072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_168458_aux.C0, PEqualNP.Outside.L_meta_168458_aux.fan, by decide, by decide +kernel⟩
