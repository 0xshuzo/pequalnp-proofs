import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159260_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [6, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159260_aux

theorem PEqualNP.Outside.L_meta_159260 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_159260_aux.C0, PEqualNP.Outside.L_meta_159260_aux.fan, by decide, by decide +kernel⟩
