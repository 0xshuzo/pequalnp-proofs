import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146924_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [10, 7]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146924_aux

theorem PEqualNP.Outside.L_meta_146924 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889313185921301756 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_146924_aux.C0, PEqualNP.Outside.L_meta_146924_aux.fan, by decide, by decide +kernel⟩
