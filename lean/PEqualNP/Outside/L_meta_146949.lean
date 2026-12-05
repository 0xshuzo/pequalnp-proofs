import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146949_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [11, 0]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146949_aux

theorem PEqualNP.Outside.L_meta_146949 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249978634141608618 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_146949_aux.C0, PEqualNP.Outside.L_meta_146949_aux.fan, by decide, by decide +kernel⟩
