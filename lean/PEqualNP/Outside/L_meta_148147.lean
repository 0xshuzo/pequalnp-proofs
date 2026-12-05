import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148147_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.and, [6, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 5]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148147_aux

theorem PEqualNP.Outside.L_meta_148147 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689362059562057728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_148147_aux.C0, PEqualNP.Outside.L_meta_148147_aux.fan, by decide, by decide +kernel⟩
