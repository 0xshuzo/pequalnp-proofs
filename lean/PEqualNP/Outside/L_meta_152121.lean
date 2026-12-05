import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152121_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [3, 1]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152121_aux

theorem PEqualNP.Outside.L_meta_152121 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3698919109981188949 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_152121_aux.C0, PEqualNP.Outside.L_meta_152121_aux.fan, by decide, by decide +kernel⟩
