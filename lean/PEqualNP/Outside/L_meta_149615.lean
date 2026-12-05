import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149615_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [8, 3]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 5]⟩, ⟨.or, [11, 7]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149615_aux

theorem PEqualNP.Outside.L_meta_149615 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9295289990776914048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_149615_aux.C0, PEqualNP.Outside.L_meta_149615_aux.fan, by decide, by decide +kernel⟩
