import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171215_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.and, [0, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [5, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [9, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171215_aux

theorem PEqualNP.Outside.L_meta_171215 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15987215724348536695 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_171215_aux.C0, PEqualNP.Outside.L_meta_171215_aux.fan, by decide, by decide +kernel⟩
