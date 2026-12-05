import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152576_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.not, [3]⟩, ⟨.not, [2]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [6, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152576_aux

theorem PEqualNP.Outside.L_meta_152576 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4631178457995624517 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_152576_aux.C0, PEqualNP.Outside.L_meta_152576_aux.fan, by decide, by decide +kernel⟩
