import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168756_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [5, 2]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [0, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168756_aux

theorem PEqualNP.Outside.L_meta_168756 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297679118747181056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_168756_aux.C0, PEqualNP.Outside.L_meta_168756_aux.fan, by decide, by decide +kernel⟩
