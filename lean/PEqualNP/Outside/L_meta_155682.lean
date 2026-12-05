import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155682_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.not, [3]⟩, ⟨.not, [5]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [6, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155682_aux

theorem PEqualNP.Outside.L_meta_155682 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374403900804430591 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_155682_aux.C0, PEqualNP.Outside.L_meta_155682_aux.fan, by decide, by decide +kernel⟩
