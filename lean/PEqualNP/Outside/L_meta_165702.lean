import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165702_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.not, [1]⟩, ⟨.or, [7, 6]⟩, ⟨.not, [5]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165702_aux

theorem PEqualNP.Outside.L_meta_165702 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (57646076089335807 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165702_aux.C0, PEqualNP.Outside.L_meta_165702_aux.fan, by decide, by decide +kernel⟩

