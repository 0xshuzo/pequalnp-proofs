import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146244_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.or, [6, 3]⟩, ⟨.not, [1]⟩, ⟨.or, [8, 4]⟩, ⟨.not, [7]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146244_aux

theorem PEqualNP.Outside.L_meta_146244 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446518897164104511 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_146244_aux.C0, PEqualNP.Outside.L_meta_146244_aux.fan, by decide, by decide +kernel⟩
