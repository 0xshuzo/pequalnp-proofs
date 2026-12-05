import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156994_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.or, [6, 2]⟩, ⟨.not, [3]⟩, ⟨.and, [8, 7]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 0]⟩, ⟨.or, [11, 1]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156994_aux

theorem PEqualNP.Outside.L_meta_156994 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17207390840222969550 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_156994_aux.C0, PEqualNP.Outside.L_meta_156994_aux.fan, by decide, by decide +kernel⟩
