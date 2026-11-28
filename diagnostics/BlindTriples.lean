import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9815.BlindTriples

def masks : List Nat := [3, 9, 12, 36, 384, 1152, 4352, 12288]
abbrev Fee := Nat × Nat × Nat
def fees : List Fee := [(1,0,21),(4,0,21),(261,0,18),(10,128,17),(8193,4,17),(1028,1,17),(128,0,21),(257,0,19),(4098,128,17),(1280,1,17),(4096,0,21),(136,0,19),(4104,0,19),(40,4096,17),(4232,0,18),(260,0,19),(160,4096,17)]

def fixedRaw (off on_ : Nat) : Nat :=
  ((List.range 14).filter (fun i => (off ||| on_).testBit i)).length

def blocked (a b c : Nat) (f : Fee) : Bool :=
  let off := f.1
  let on_ := f.2.1
  let gates := [a,b,c]
  let fixed := fixedRaw off on_ +
    (gates.filter fun g => (g &&& on_) != 0 || (g &&& off) == g).length
  let liveGates := (gates.filter fun g => (g &&& (off ||| on_)) == 0).length
  decide (20 + liveGates < f.2.2 + fixed)

def covered (a b c : Nat) := fees.any (blocked a b c)
def audit (a b c : Nat) : Bool := !(decide (a < b) && decide (b < c)) || covered a b c
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem allTriples : (masks.all fun a => masks.all fun b => masks.all (audit a b)) = true := by
  decide

theorem witness {a b c : Nat} (ha : a ∈ masks) (hb : b ∈ masks) (hc : c ∈ masks)
    (ab : a < b) (bc : b < c) : ∃ f ∈ fees, blocked a b c f = true := by
  have h1 := List.all_eq_true.mp allTriples a ha
  have h2 := List.all_eq_true.mp h1 b hb
  have h3 := List.all_eq_true.mp h2 c hc
  have ok : fees.any (blocked a b c) = true := by simpa [audit, covered,ab,bc] using h3
  exact List.any_eq_true.mp ok

end PEqualNP.Outside.L_meta_9815.BlindTriples
