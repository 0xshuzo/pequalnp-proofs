import PEqualNP.Defs

namespace Joint857Endpoint
structure Program where
  gates : List Nat
  positive : Nat
  negative : Nat
def sourceA (g : Nat) := g / 64
def sourceB (g : Nat) := g % 32
def gateValue {n : Nat} (code : Nat) (a b : BitVec n) :=
  if (code / 32) % 2 = 1 then a ||| b else a &&& b
def minorInput : Array (BitVec 9) := #[7,56,448,73,146,292]
def exteriorInput : Array (BitVec 4) := #[1,2,4,0,0,0]
def ordinary (p : Program) : Array (BitVec 9) := p.gates.foldl (fun w g =>
  w.push (gateValue g w[(sourceA g)]! w[(sourceB g)]!)) minorInput
def multiplicity (p : Program) (u : Nat) := (p.gates.map fun g =>
  ((if sourceA g=u then 1 else 0) + (if sourceB g=u then 1 else 0))).sum +
  (if p.positive=u then 1 else 0) + (if p.negative=u then 1 else 0)
def readPort (w : Array (BitVec 4)) (u k i : Nat) : BitVec 4 × Nat :=
  if i=u then (if k%2=1 then 15 else w[i]!, k/2) else (w[i]!,k)
def exterior (p : Program) (u mask : Nat) : BitVec 4 × BitVec 4 := Id.run do
  let mut w := exteriorInput
  let mut k := mask
  for g in p.gates do
    let (a,ka) := readPort w u k (sourceA g)
    let (b,kb) := readPort w u ka (sourceB g)
    w := w.push (gateValue g a b)
    k := kb
  let (a,ka) := readPort w u k p.positive
  let (b,_) := readPort w u ka p.negative
  return (a,b)
def admissible (p : Program) := Id.run do
  let w := ordinary p
  if w[p.positive]! != 84 || w[p.negative]! != 427 then return false
  for u in [:w.size] do
    if w[u]! &&& 427 = 0 then
      for k in [1:2^(multiplicity p u)] do
        if exterior p u k = (7,0) then return false
  return true
def p0 : List Program := [⟨[192,257,224,289,322,354,584,806,712,935,713,1069,689],15,18⟩,
⟨[192,257,224,289,322,354,584,806,712,935,713,685,1136],15,18⟩,
⟨[192,257,224,289,322,354,584,806,712,935,713,688,1133],15,18⟩,
⟨[192,257,224,289,322,681,354,584,870,776,999,779,1134],16,18⟩,
⟨[192,257,224,289,322,681,354,712,870,776,999,779,1134],16,18⟩,
⟨[192,257,224,322,609,676,354,712,870,776,999,779,1134],16,18⟩,
⟨[192,224,322,545,612,354,647,806,580,711,1006,714,1133],16,18⟩,
⟨[192,257,224,322,612,673,354,712,870,776,999,779,1134],16,18⟩,
⟨[192,224,322,548,609,354,647,806,577,711,1006,714,1133],16,18⟩,
⟨[192,257,224,289,322,354,584,712,871,713,998,1068,689],14,18⟩,
⟨[192,257,224,289,322,354,584,712,871,713,998,684,1136],14,18⟩,
⟨[192,257,224,289,322,354,584,712,871,713,998,688,1132],14,18⟩,
⟨[192,257,224,289,322,354,584,712,871,713,1004,1062,689],14,18⟩,
⟨[192,257,224,289,322,678,354,584,776,935,777,1069,753],15,18⟩,
⟨[192,257,224,289,322,678,354,584,776,935,777,749,1136],15,18⟩,
⟨[192,257,224,289,322,354,584,712,871,748,969,1062,689],14,18⟩]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem p0Audit : p0.all admissible = true := by decide +kernel
end Joint857Endpoint
