import PEqualNP.Defs
namespace PhysicalCorners
abbrev Wire (R : Type) := R → Bool
abbrev Byte := BitVec 8
def good (x : Byte) := (114774081696673466689171526354112774266714143337909902877027194397099826085311 : Nat).testBit x.toNat
def da (x : Byte) : Bool := (x &&& 85) != ((x >>> 1) &&& 85)
def db (x : Byte) : Bool := (x &&& 51) != ((x >>> 2) &&& 51)
def bn (b : Bool) : Nat := if b then 1 else 0
def fee {R} (f : Wire R → Byte) (dep : Byte → Bool) (ws : List (Wire R)) : Nat :=
  (ws.map (fun w => bn (dep (f w)))).sum
def tag {R} (s : Fin 8 → R) (w : Wire R) : Byte :=
  (BitVec.ofBoolListLE (List.ofFn (fun i => w (s i)))).cast List.length_ofFn
end PhysicalCorners
namespace ActualCorner
open PhysicalCorners
abbrev X := Fin 12 → Bool
def row (r : Nat) : X := fun i => r.testBit i.val
def sample (rs : List Nat) (i : Fin 8) : X := row (rs.getD i.val 0)
def goal (x : X) : Bool :=
  (x 1 && x 6) || (x 5 && x 6) || (x 0 && x 7) || (x 4 && x 7) || (x 5 && x 7) || (x 3 && x 8) || (x 4 && x 8) || (x 2 && x 9) || (x 3 && x 9) || (x 5 && x 9) || (x 1 && x 10) || (x 2 && x 10) || (x 4 && x 10) || (x 0 && x 11) || (x 1 && x 11) || (x 3 && x 11)
def w0 (x : X) : Bool := (x 0)
def w1 (x : X) : Bool := (x 1)
def w2 (x : X) : Bool := (x 2)
def w3 (x : X) : Bool := (x 3)
def w4 (x : X) : Bool := (x 4)
def w5 (x : X) : Bool := (x 5)
def w6 (x : X) : Bool := (x 6)
def w7 (x : X) : Bool := (x 7)
def w8 (x : X) : Bool := (x 8)
def w9 (x : X) : Bool := (x 9)
def w10 (x : X) : Bool := (x 10)
def w11 (x : X) : Bool := (x 11)
def w12 (x : X) : Bool := ((x 7) || (x 9))
def w13 (x : X) : Bool := ((x 9) || (x 11))
def w14 (x : X) : Bool := ((x 5) || (x 11))
def w15 (x : X) : Bool := ((x 10) || (x 11))
def w18 (x : X) : Bool := ((x 5) || (x 9))
def w22 (x : X) : Bool := ((x 9) || (x 10))
def w23 (x : X) : Bool := ((x 1) || (x 11))
def w24 (x : X) : Bool := ((x 5) || (x 7))
def w25 (x : X) : Bool := ((x 4) || (x 7))
def w26 (x : X) : Bool := ((x 3) || (x 11))
def w31 (x : X) : Bool := ((x 4) || (x 10))
def w33 (x : X) : Bool := ((x 7) || (x 11))
def w37 (x : X) : Bool := ((x 1) || (x 10))
def w38 (x : X) : Bool := ((x 3) || (x 9))
def w47 (x : X) : Bool := ((x 3) || (x 4))
def w48 (x : X) : Bool := (!(x 8) && ((x 3) || (x 4)))
def w51 (x : X) : Bool := ((x 1) || (x 5))
def w56 (x : X) : Bool := (!(x 7) && ((x 4) || (x 5)))
def w67 (x : X) : Bool := (!(x 1) && ((x 10) || (x 11)))
def w78 (x : X) : Bool := (!(x 5) && ((x 7) || (x 9)))
def w95 (x : X) : Bool := ((x 1) || (x 5) || (x 7))
def w135 (x : X) : Bool := (!(x 2) && ((x 9) || (x 10)))
def w138 (x : X) : Bool := ((x 5) || (x 7) || (x 11))
def bank52 : List (Wire X) := [w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w12,w15,w23,w47]
theorem observed52 : bank52.length=15 ∧ bank52.all (fun w => good ((tag (sample [1856, 1857, 1984, 1985, 2576, 2577, 2704, 2705])) w))=true ∧ fee (tag (sample [1856, 1857, 1984, 1985, 2576, 2577, 2704, 2705])) da bank52 ≤ 1 ∧ fee (tag (sample [1856, 1857, 1984, 1985, 2576, 2577, 2704, 2705])) db bank52 ≤ 1 ∧ good ((tag (sample [1856, 1857, 1984, 1985, 2576, 2577, 2704, 2705])) goal)=false := by decide +kernel
def bank53 : List (Wire X) := [w0,w1,w2,w3,w4,w5,w6,w7,w9,w10,w12,w15,w23,w48]
theorem observed53 : bank53.length=14 ∧ bank53.all (fun w => good ((tag (sample [1600, 1601, 1728, 1729, 2576, 2577, 2704, 2705])) w))=true ∧ fee (tag (sample [1600, 1601, 1728, 1729, 2576, 2577, 2704, 2705])) da bank53 ≤ 1 ∧ fee (tag (sample [1600, 1601, 1728, 1729, 2576, 2577, 2704, 2705])) db bank53 ≤ 1 ∧ good ((tag (sample [1600, 1601, 1728, 1729, 2576, 2577, 2704, 2705])) goal)=false := by decide +kernel
def bank60 : List (Wire X) := [w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w13,w26,w31,w51]
theorem observed60 : bank60.length=15 ∧ bank60.all (fun w => good ((tag (sample [1856, 1857, 1984, 1985, 2064, 2065, 2192, 2193])) w))=true ∧ fee (tag (sample [1856, 1857, 1984, 1985, 2064, 2065, 2192, 2193])) da bank60 ≤ 1 ∧ fee (tag (sample [1856, 1857, 1984, 1985, 2064, 2065, 2192, 2193])) db bank60 ≤ 1 ∧ good ((tag (sample [1856, 1857, 1984, 1985, 2064, 2065, 2192, 2193])) goal)=false := by decide +kernel
def bank61 : List (Wire X) := [w0,w1,w2,w3,w4,w5,w6,w7,w9,w10,w15,w18,w23,w48]
theorem observed61 : bank61.length=14 ∧ bank61.all (fun w => good ((tag (sample [1600, 1601, 1728, 1729, 2064, 2065, 2192, 2193])) w))=true ∧ fee (tag (sample [1600, 1601, 1728, 1729, 2064, 2065, 2192, 2193])) da bank61 ≤ 1 ∧ fee (tag (sample [1600, 1601, 1728, 1729, 2064, 2065, 2192, 2193])) db bank61 ≤ 1 ∧ good ((tag (sample [1600, 1601, 1728, 1729, 2064, 2065, 2192, 2193])) goal)=false := by decide +kernel
def bank70 : List (Wire X) := [w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w13,w24,w26,w37]
theorem observed70 : bank70.length=15 ∧ bank70.all (fun w => good ((tag (sample [592, 593, 2640, 2641, 642, 643, 2690, 2691])) w))=true ∧ fee (tag (sample [592, 593, 2640, 2641, 642, 643, 2690, 2691])) da bank70 ≤ 1 ∧ fee (tag (sample [592, 593, 2640, 2641, 642, 643, 2690, 2691])) db bank70 ≤ 1 ∧ good ((tag (sample [592, 593, 2640, 2641, 642, 643, 2690, 2691])) goal)=false := by decide +kernel
def bank74 : List (Wire X) := [w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w13,w25,w26,w51]
theorem observed74 : bank74.length=15 ∧ bank74.all (fun w => good ((tag (sample [592, 593, 2640, 2641, 642, 643, 2690, 2691])) w))=true ∧ fee (tag (sample [592, 593, 2640, 2641, 642, 643, 2690, 2691])) da bank74 ≤ 1 ∧ fee (tag (sample [592, 593, 2640, 2641, 642, 643, 2690, 2691])) db bank74 ≤ 1 ∧ good ((tag (sample [592, 593, 2640, 2641, 642, 643, 2690, 2691])) goal)=false := by decide +kernel
def bank75 : List (Wire X) := [w0,w1,w2,w3,w4,w5,w6,w7,w9,w10,w15,w23,w24,w48]
theorem observed75 : bank75.length=14 ∧ bank75.all (fun w => good ((tag (sample [1088, 1089, 3136, 3137, 1160, 1161, 3208, 3209])) w))=true ∧ fee (tag (sample [1088, 1089, 3136, 3137, 1160, 1161, 3208, 3209])) da bank75 ≤ 1 ∧ fee (tag (sample [1088, 1089, 3136, 3137, 1160, 1161, 3208, 3209])) db bank75 ≤ 1 ∧ good ((tag (sample [1088, 1089, 3136, 3137, 1160, 1161, 3208, 3209])) goal)=false := by decide +kernel
def bank104 : List (Wire X) := [w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w47,w67]
theorem observed104 : bank104.length=15 ∧ bank104.all (fun w => good ((tag (sample [1856, 1857, 1984, 1985, 2576, 2577, 2704, 2705])) w))=true ∧ fee (tag (sample [1856, 1857, 1984, 1985, 2576, 2577, 2704, 2705])) da bank104 ≤ 1 ∧ fee (tag (sample [1856, 1857, 1984, 1985, 2576, 2577, 2704, 2705])) db bank104 ≤ 1 ∧ good ((tag (sample [1856, 1857, 1984, 1985, 2576, 2577, 2704, 2705])) goal)=false := by decide +kernel
def bank105 : List (Wire X) := [w0,w1,w2,w3,w4,w5,w6,w7,w9,w10,w11,w12,w48,w67]
theorem observed105 : bank105.length=14 ∧ bank105.all (fun w => good ((tag (sample [1600, 1601, 1728, 1729, 2576, 2577, 2704, 2705])) w))=true ∧ fee (tag (sample [1600, 1601, 1728, 1729, 2576, 2577, 2704, 2705])) da bank105 ≤ 1 ∧ fee (tag (sample [1600, 1601, 1728, 1729, 2576, 2577, 2704, 2705])) db bank105 ≤ 1 ∧ good ((tag (sample [1600, 1601, 1728, 1729, 2576, 2577, 2704, 2705])) goal)=false := by decide +kernel
def bank130 : List (Wire X) := [w0,w1,w2,w3,w4,w5,w6,w7,w9,w10,w11,w23,w48,w78]
theorem observed130 : bank130.length=14 ∧ bank130.all (fun w => good ((tag (sample [1600, 1601, 1728, 1729, 2080, 2081, 2208, 2209])) w))=true ∧ fee (tag (sample [1600, 1601, 1728, 1729, 2080, 2081, 2208, 2209])) da bank130 ≤ 1 ∧ fee (tag (sample [1600, 1601, 1728, 1729, 2080, 2081, 2208, 2209])) db bank130 ≤ 1 ∧ good ((tag (sample [1600, 1601, 1728, 1729, 2080, 2081, 2208, 2209])) goal)=false := by decide +kernel
def bank131 : List (Wire X) := [w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w22,w26,w56]
theorem observed131 : bank131.length=15 ∧ bank131.all (fun w => good ((tag (sample [896, 898, 960, 962, 1056, 1058, 1120, 1122])) w))=true ∧ fee (tag (sample [896, 898, 960, 962, 1056, 1058, 1120, 1122])) da bank131 ≤ 1 ∧ fee (tag (sample [896, 898, 960, 962, 1056, 1058, 1120, 1122])) db bank131 ≤ 1 ∧ good ((tag (sample [896, 898, 960, 962, 1056, 1058, 1120, 1122])) goal)=false := by decide +kernel
def bank174 : List (Wire X) := [w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w26,w31,w78]
theorem observed174 : bank174.length=15 ∧ bank174.all (fun w => good ((tag (sample [1856, 1857, 1984, 1985, 2080, 2081, 2208, 2209])) w))=true ∧ fee (tag (sample [1856, 1857, 1984, 1985, 2080, 2081, 2208, 2209])) da bank174 ≤ 1 ∧ fee (tag (sample [1856, 1857, 1984, 1985, 2080, 2081, 2208, 2209])) db bank174 ≤ 1 ∧ good ((tag (sample [1856, 1857, 1984, 1985, 2080, 2081, 2208, 2209])) goal)=false := by decide +kernel
def bank273 : List (Wire X) := [w0,w1,w2,w3,w4,w6,w7,w9,w10,w11,w14,w22,w48,w51]
theorem observed273 : bank273.length=14 ∧ bank273.all (fun w => good ((tag (sample [1600, 1601, 1728, 1729, 2064, 2065, 2192, 2193])) w))=true ∧ fee (tag (sample [1600, 1601, 1728, 1729, 2064, 2065, 2192, 2193])) da bank273 ≤ 1 ∧ fee (tag (sample [1600, 1601, 1728, 1729, 2064, 2065, 2192, 2193])) db bank273 ≤ 1 ∧ good ((tag (sample [1600, 1601, 1728, 1729, 2064, 2065, 2192, 2193])) goal)=false := by decide +kernel
def bank274 : List (Wire X) := [w0,w1,w3,w4,w5,w6,w7,w9,w10,w14,w33,w48,w135]
theorem observed274 : bank274.length=13 ∧ bank274.all (fun w => good ((tag (sample [640, 642, 704, 706, 1056, 1058, 1120, 1122])) w))=true ∧ fee (tag (sample [640, 642, 704, 706, 1056, 1058, 1120, 1122])) da bank274 ≤ 1 ∧ fee (tag (sample [640, 642, 704, 706, 1056, 1058, 1120, 1122])) db bank274 ≤ 1 ∧ good ((tag (sample [640, 642, 704, 706, 1056, 1058, 1120, 1122])) goal)=false := by decide +kernel
def bank275 : List (Wire X) := [w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w14,w22,w33,w47]
theorem observed275 : bank275.length=15 ∧ bank275.all (fun w => good ((tag (sample [896, 898, 960, 962, 1056, 1058, 1120, 1122])) w))=true ∧ fee (tag (sample [896, 898, 960, 962, 1056, 1058, 1120, 1122])) da bank275 ≤ 1 ∧ fee (tag (sample [896, 898, 960, 962, 1056, 1058, 1120, 1122])) db bank275 ≤ 1 ∧ good ((tag (sample [896, 898, 960, 962, 1056, 1058, 1120, 1122])) goal)=false := by decide +kernel
def bank276 : List (Wire X) := [w0,w1,w2,w3,w4,w5,w6,w7,w9,w10,w14,w22,w33,w48]
theorem observed276 : bank276.length=14 ∧ bank276.all (fun w => good ((tag (sample [640, 642, 704, 706, 1056, 1058, 1120, 1122])) w))=true ∧ fee (tag (sample [640, 642, 704, 706, 1056, 1058, 1120, 1122])) da bank276 ≤ 1 ∧ fee (tag (sample [640, 642, 704, 706, 1056, 1058, 1120, 1122])) db bank276 ≤ 1 ∧ good ((tag (sample [640, 642, 704, 706, 1056, 1058, 1120, 1122])) goal)=false := by decide +kernel
def bank280 : List (Wire X) := [w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w14,w31,w33,w38]
theorem observed280 : bank280.length=15 ∧ bank280.all (fun w => good ((tag (sample [896, 898, 960, 962, 1056, 1058, 1120, 1122])) w))=true ∧ fee (tag (sample [896, 898, 960, 962, 1056, 1058, 1120, 1122])) da bank280 ≤ 1 ∧ fee (tag (sample [896, 898, 960, 962, 1056, 1058, 1120, 1122])) db bank280 ≤ 1 ∧ good ((tag (sample [896, 898, 960, 962, 1056, 1058, 1120, 1122])) goal)=false := by decide +kernel
def bank301 : List (Wire X) := [w0,w1,w3,w4,w5,w6,w7,w9,w10,w11,w48,w135,w138]
theorem observed301 : bank301.length=13 ∧ bank301.all (fun w => good ((tag (sample [48, 49, 2096, 2097, 130, 131, 2178, 2179])) w))=true ∧ fee (tag (sample [48, 49, 2096, 2097, 130, 131, 2178, 2179])) da bank301 ≤ 1 ∧ fee (tag (sample [48, 49, 2096, 2097, 130, 131, 2178, 2179])) db bank301 ≤ 1 ∧ good ((tag (sample [48, 49, 2096, 2097, 130, 131, 2178, 2179])) goal)=false := by decide +kernel
def bank303 : List (Wire X) := [w0,w1,w2,w3,w4,w5,w6,w7,w9,w10,w11,w22,w48,w95]
theorem observed303 : bank303.length=14 ∧ bank303.all (fun w => good ((tag (sample [514, 515, 642, 643, 2080, 2081, 2208, 2209])) w))=true ∧ fee (tag (sample [514, 515, 642, 643, 2080, 2081, 2208, 2209])) da bank303 ≤ 1 ∧ fee (tag (sample [514, 515, 642, 643, 2080, 2081, 2208, 2209])) db bank303 ≤ 1 ∧ good ((tag (sample [514, 515, 642, 643, 2080, 2081, 2208, 2209])) goal)=false := by decide +kernel
def bank308 : List (Wire X) := [w0,w1,w2,w3,w4,w5,w6,w7,w9,w10,w11,w22,w48,w138]
theorem observed308 : bank308.length=14 ∧ bank308.all (fun w => good ((tag (sample [52, 53, 2100, 2101, 130, 131, 2178, 2179])) w))=true ∧ fee (tag (sample [52, 53, 2100, 2101, 130, 131, 2178, 2179])) da bank308 ≤ 1 ∧ fee (tag (sample [52, 53, 2100, 2101, 130, 131, 2178, 2179])) db bank308 ≤ 1 ∧ good ((tag (sample [52, 53, 2100, 2101, 130, 131, 2178, 2179])) goal)=false := by decide +kernel
def bank309 : List (Wire X) := [w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w22,w47,w138]
theorem observed309 : bank309.length=15 ∧ bank309.all (fun w => good ((tag (sample [52, 53, 2100, 2101, 130, 131, 2178, 2179])) w))=true ∧ fee (tag (sample [52, 53, 2100, 2101, 130, 131, 2178, 2179])) da bank309 ≤ 1 ∧ fee (tag (sample [52, 53, 2100, 2101, 130, 131, 2178, 2179])) db bank309 ≤ 1 ∧ good ((tag (sample [52, 53, 2100, 2101, 130, 131, 2178, 2179])) goal)=false := by decide +kernel
end ActualCorner
