import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155097_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.not, [3]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [9, 3]⟩, ⟨.and, [10, 5]⟩, ⟨.or, [8, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155097_aux

theorem PEqualNP.Outside.L_meta_155097 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9823908060837773397 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_155097_aux.C0, PEqualNP.Outside.L_meta_155097_aux.fan, by decide, by decide +kernel⟩
