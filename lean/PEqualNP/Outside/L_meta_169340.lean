import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169340_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [0]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [0, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [11, 9]⟩, ⟨.or, [10, 12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169340_aux

theorem PEqualNP.Outside.L_meta_169340 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13527424673603588437 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_169340_aux.C0, PEqualNP.Outside.L_meta_169340_aux.fan, by decide, by decide +kernel⟩
