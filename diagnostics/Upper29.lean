import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_18878_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def C : Circuit := ⟨[⟨.or, [6, 7]⟩,
  ⟨.or, [8, 12]⟩,
  ⟨.or, [17, 18]⟩,
  ⟨.and, [0, 19]⟩,
  ⟨.or, [7, 9]⟩,
  ⟨.or, [10, 14]⟩,
  ⟨.or, [21, 22]⟩,
  ⟨.and, [1, 23]⟩,
  ⟨.or, [8, 10]⟩,
  ⟨.or, [11, 15]⟩,
  ⟨.or, [25, 26]⟩,
  ⟨.and, [2, 27]⟩,
  ⟨.or, [9, 11]⟩,
  ⟨.or, [12, 16]⟩,
  ⟨.or, [29, 30]⟩,
  ⟨.and, [3, 31]⟩,
  ⟨.or, [6, 11]⟩,
  ⟨.or, [13, 14]⟩,
  ⟨.or, [33, 34]⟩,
  ⟨.and, [4, 35]⟩,
  ⟨.or, [7, 13]⟩,
  ⟨.or, [15, 16]⟩,
  ⟨.or, [37, 38]⟩,
  ⟨.and, [5, 39]⟩,
  ⟨.or, [20, 24]⟩,
  ⟨.or, [41, 28]⟩,
  ⟨.or, [42, 32]⟩,
  ⟨.or, [43, 36]⟩,
  ⟨.or, [44, 40]⟩], 45⟩
theorem mono : Monotone2 C := by
  intro q hq
  simp only [C,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact ⟨Or.inl rfl,le_rfl⟩ | exact ⟨Or.inr rfl,le_rfl⟩
end PEqualNP.Outside.L_meta_18878_aux

open PEqualNP.Outside.L_meta_18878_aux in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_18878_aux.upper29 : ∃ (x1 : PEqualNP.CircuitLowerBounds.Circuit),   PEqualNP.MetaComplexity.Monotone2 x1 ∧     x1.output < (17 : ℕ) + x1.size ∧       x1.size ≤ (29 : ℕ) ∧         (∀ x2 ∈ [(65 : ℕ), (80 : ℕ), (129 : ℕ), (130 : ℕ), (160 : ℕ), (257 : ℕ), (260 : ℕ), (514 : ℕ), (520 : ℕ), (1026 : ℕ), (1028 : ℕ), (2052 : ℕ), (2056 : ℕ), (2064 : ℕ), (4097 : ℕ), (4104 : ℕ), (8208 : ℕ), (8224 : ℕ), (16386 : ℕ), (16400 : ℕ), (32772 : ℕ), (32800 : ℕ), (65544 : ℕ), (65568 : ℕ)], x1.eval (List.ofFn fun (x4 : Fin (17 : ℕ)) => x2.testBit ↑x4) = Bool.true) ∧           ∀ (x2 : Fin (153 : ℕ)),             x1.eval                 (have x3 : ℕ := [(281543717167105 : ℕ), (651160092454932 : ℕ), (985600698181675 : ℕ), (1267221783511097 : ℕ), (1760052214155338 : ℕ), (2305685010485361 : ℕ), (2692893580236939 : ℕ), (3537610689826982 : ℕ), (4523391793434826 : ℕ), (4875373125320963 : ℕ), (5790441807626534 : ℕ), (6265860495411532 : ℕ), (7110594856223088 : ℕ), (9081967958958530 : ℕ), (9346005670588934 : ℕ), (10437219664876067 : ℕ), (11264241484087890 : ℕ), (11968461732612741 : ℕ), (13569900619899585 : ℕ), (14115679579419397 : ℕ), (18022236323324712 : ℕ), (18269601219499016 : ℕ), (18692019943695382 : ℕ), (19501647178892338 : ℕ), (20698483063532672 : ℕ), (21472925960184992 : ℕ), (23672903176834307 : ℕ), (25907935866160450 : ℕ), (27597954511547904 : ℕ), (31556677642882593 : ℕ), (7654115080 : ℕ)].getD (↑x2 / (5 : ℕ)) (0 : ℕ) >>> ((11 : ℕ) * (↑x2 % (5 : ℕ))) % (2048 : ℕ);                 List.ofFn fun (x4 : Fin (17 : ℕ)) => if ↑x4 < (6 : ℕ) then Decidable.decide ([(71 : ℕ), (282 : ℕ), (564 : ℕ), (1128 : ℕ), (417 : ℕ), (1666 : ℕ)].getD ↑x4 (0 : ℕ) &&& x3 = (0 : ℕ)) else x3.testBit (↑x4 - (6 : ℕ))) =               Bool.false := by
  refine ⟨C,mono,by decide +kernel,by decide +kernel,?_,?_⟩
  · decide +kernel
  · decide +kernel
