import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168097_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [5, 2]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [1, 10]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168097_aux

theorem PEqualNP.Outside.L_meta_168097 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4323455641134825471 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_168097_aux.C0, PEqualNP.Outside.L_meta_168097_aux.fan, by decide, by decide +kernel⟩
