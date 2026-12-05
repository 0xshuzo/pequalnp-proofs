import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157230_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [9, 5]⟩, ⟨.or, [8, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157230_aux

theorem PEqualNP.Outside.L_meta_157230 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229710103155634368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_157230_aux.C0, PEqualNP.Outside.L_meta_157230_aux.fan, by decide, by decide +kernel⟩
