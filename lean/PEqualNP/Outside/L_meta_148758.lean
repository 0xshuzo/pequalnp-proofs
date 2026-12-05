import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148758_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [7, 1]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [10, 6]⟩, ⟨.not, [11]⟩, ⟨.and, [12, 1]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148758_aux

theorem PEqualNP.Outside.L_meta_148758 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889313185045465288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_148758_aux.C0, PEqualNP.Outside.L_meta_148758_aux.fan, by decide, by decide +kernel⟩
