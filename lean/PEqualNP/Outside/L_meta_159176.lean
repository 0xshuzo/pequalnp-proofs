import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159176_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [6, 1]⟩, ⟨.not, [2]⟩, ⟨.not, [3]⟩, ⟨.or, [8, 9]⟩, ⟨.not, [4]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [7, 12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159176_aux

theorem PEqualNP.Outside.L_meta_159176 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (999198633836273117 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_159176_aux.C0, PEqualNP.Outside.L_meta_159176_aux.fan, by decide, by decide +kernel⟩
