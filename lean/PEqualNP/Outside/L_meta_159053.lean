import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159053_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159053_aux

theorem PEqualNP.Outside.L_meta_159053 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18017488141351057920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_159053_aux.C0, PEqualNP.Outside.L_meta_159053_aux.fan, by decide, by decide +kernel⟩
