import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165650_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.or, [5, 2]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [10, 0]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165650_aux

theorem PEqualNP.Outside.L_meta_165650 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148914691236517207 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165650_aux.C0, PEqualNP.Outside.L_meta_165650_aux.fan, by decide, by decide +kernel⟩

