import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168001_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [2, 8]⟩, ⟨.not, [4]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168001_aux

theorem PEqualNP.Outside.L_meta_168001 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13835339529197780991 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_168001_aux.C0, PEqualNP.Outside.L_meta_168001_aux.fan, by decide, by decide +kernel⟩
