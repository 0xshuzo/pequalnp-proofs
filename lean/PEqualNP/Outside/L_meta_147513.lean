import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147513_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.not, [2]⟩, ⟨.not, [1]⟩, ⟨.not, [3]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [6, 11]⟩, ⟨.or, [12, 5]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147513_aux

theorem PEqualNP.Outside.L_meta_147513 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069499847957 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_147513_aux.C0, PEqualNP.Outside.L_meta_147513_aux.fan, by decide, by decide +kernel⟩
