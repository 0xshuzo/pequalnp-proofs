import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_120.Oldest
def axis : List (Nat × Bool) := [(7,false), (56,false), (448,false), (3584,false), (9,true), (65,true), (72,true), (513,true), (520,true), (576,true), (18,true), (130,true), (144,true), (1026,true), (1040,true), (1152,true), (36,true), (260,true), (288,true), (2052,true), (2080,true), (2304,true)]
def violates (x : Nat) (s : Nat × Bool) : Bool := (x &&& s.1) == (if s.2 then s.1 else 0)
def labels (x : Nat) : List Nat :=
  ((List.range 22).filter (fun i => violates x (axis.getD i (0,false)))).map (fun i => i+1)
def privatePoints : List Nat := [672, 644, 532, 84, 1289, 1121, 1100, 673, 652, 596, 786, 674, 660, 1122, 1108, 1164, 676, 788, 802, 2132, 2146, 2314]

end PEqualNP.Outside.L_pcx_120.Oldest
namespace PEqualNP.Outside.L_pcx_118.Linear

def smear (s a : Nat) : Nat := a ^^^ (a >>> s)

def parity (a q : Nat) : Bool :=
  (smear 1 (smear 2 (smear 4 (smear 8 (a &&& q))))).testBit 0

theorem smear_xor (s a b : Nat) :
    smear s (a ^^^ b) = smear s a ^^^ smear s b := by
  simp only [smear, Nat.shiftRight_xor_distrib]
  ac_rfl

theorem parity_left (a b q : Nat) :
    parity (a ^^^ b) q = (parity a q ^^ parity b q) := by
  simp only [parity, Nat.and_xor_distrib_right, smear_xor, Nat.testBit_xor]


end PEqualNP.Outside.L_pcx_118.Linear


namespace PEqualNP.Outside.L_pcx_120.RowConflict
open PEqualNP.Outside.L_pcx_120.Oldest PEqualNP.Outside.L_pcx_118.Linear

/-- A raw axiom can supply the root only on its private parity side.
A proper owner is granted its entire chosen parity side. -/
def options (x h : Nat) : List (Nat × Nat) :=
  (labels x).flatMap fun l =>
    let k := l-1
    let y := privatePoints.getD k 0
    (if parity x 7 == parity y 7 then [(k,0)] else []) ++
    (if parity x h && parity y h then [(k,1)] else []) ++
    (if !(parity x (7 ^^^ h)) && !(parity y (7 ^^^ h)) then [(k,2)] else [])

def Routed (own : Nat → Nat) (h x : Nat) : Prop :=
  ∃ p ∈ options x h, own p.1=p.2

private theorem r00 : options 518 56 = [(2,2)] := by decide +kernel
private theorem r01 : options 70 56 = [(3,2)] := by decide +kernel
private theorem r02 : options 28 56 = [(2,0),(3,0)] := by decide +kernel
theorem row0 (own : Nat → Nat) (route : ∀ x, Routed own 56 x) : False := by
  obtain ⟨p,hp,ep⟩ := route 518
  obtain ⟨q,hq,eq⟩ := route 70
  obtain ⟨t,ht,et⟩ := route 28
  rw [r00] at hp
  rw [r01] at hq
  rw [r02] at ht
  simp only [List.mem_singleton] at hp hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  subst p
  subst q
  rcases ht with ht | ht <;> subst t <;> simp_all
private theorem r10 : options 518 448 = [(1,2)] := by decide +kernel
private theorem r11 : options 14 448 = [(3,2)] := by decide +kernel
private theorem r12 : options 196 448 = [(1,0),(3,0)] := by decide +kernel
theorem row1 (own : Nat → Nat) (route : ∀ x, Routed own 448 x) : False := by
  obtain ⟨p,hp,ep⟩ := route 518
  obtain ⟨q,hq,eq⟩ := route 14
  obtain ⟨t,ht,et⟩ := route 196
  rw [r10] at hp
  rw [r11] at hq
  rw [r12] at ht
  simp only [List.mem_singleton] at hp hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  subst p
  subst q
  rcases ht with ht | ht <;> subst t <;> simp_all
private theorem r20 : options 70 3584 = [(1,2)] := by decide +kernel
private theorem r21 : options 14 3584 = [(2,2)] := by decide +kernel
private theorem r22 : options 1540 3584 = [(1,0),(2,0)] := by decide +kernel
theorem row2 (own : Nat → Nat) (route : ∀ x, Routed own 3584 x) : False := by
  obtain ⟨p,hp,ep⟩ := route 70
  obtain ⟨q,hq,eq⟩ := route 14
  obtain ⟨t,ht,et⟩ := route 1540
  rw [r20] at hp
  rw [r21] at hq
  rw [r22] at ht
  simp only [List.mem_singleton] at hp hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  subst p
  subst q
  rcases ht with ht | ht <;> subst t <;> simp_all
end PEqualNP.Outside.L_pcx_120.RowConflict
