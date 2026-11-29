import PEqualNP.Defs
namespace ThreeOwnerCover119
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
structure Entry where
  failureMask : Nat
  collision : Bool
  supplier : Nat
  normal : Nat
  sign : Bool
def deck : List Entry := [
  ⟨7,false,0,1,false⟩,
  ⟨56,false,1,16,false⟩,
  ⟨448,false,2,256,false⟩,
  ⟨3584,false,3,512,false⟩,
  ⟨9,true,0,1,true⟩,
  ⟨18,true,0,1,false⟩,
  ⟨36,true,1,16,false⟩,
  ⟨65,true,0,1,true⟩,
  ⟨130,true,2,256,false⟩,
  ⟨260,true,0,1,false⟩,
  ⟨513,true,0,1,true⟩,
  ⟨1026,true,0,1,false⟩,
  ⟨2052,true,2,256,false⟩,
  ⟨72,true,0,1,false⟩,
  ⟨144,true,2,256,false⟩,
  ⟨288,true,1,16,false⟩,
  ⟨520,true,0,1,false⟩,
  ⟨1040,true,3,512,false⟩,
  ⟨2080,true,3,512,false⟩,
  ⟨576,true,0,1,false⟩,
  ⟨1152,true,3,512,false⟩,
  ⟨2304,true,3,512,false⟩]
def smear (s a : Nat) := a ^^^ (a >>> s)
def parity (a q : Nat) := (smear 1 (smear 2 (smear 4 (smear 8 (a &&& q))))).testBit 0
def covers (r : Entry) (x : Nat) :=
  ((x &&& r.failureMask) == (if r.collision then r.failureMask else 0)) &&
    (parity x r.normal == r.sign)
def accepted (x : Nat) := deck.any (fun r => covers r x)
def frozen (r : Entry) : Bool := if r.supplier == 0 then r.normal == 1 else
  (r.supplier == 1 && r.normal == 16 && !r.sign) ||
  (r.supplier == 2 && r.normal == 256 && !r.sign) ||
  (r.supplier == 3 && r.normal == 512 && !r.sign)
theorem consistent : deck.all frozen = true := by decide +kernel
theorem page0 : ∀ j : Fin 64, accepted (0*64+j.val)=true := by decide +kernel
theorem page1 : ∀ j : Fin 64, accepted (1*64+j.val)=true := by decide +kernel
theorem page2 : ∀ j : Fin 64, accepted (2*64+j.val)=true := by decide +kernel
theorem page3 : ∀ j : Fin 64, accepted (3*64+j.val)=true := by decide +kernel
theorem page4 : ∀ j : Fin 64, accepted (4*64+j.val)=true := by decide +kernel
theorem page5 : ∀ j : Fin 64, accepted (5*64+j.val)=true := by decide +kernel
theorem page6 : ∀ j : Fin 64, accepted (6*64+j.val)=true := by decide +kernel
theorem page7 : ∀ j : Fin 64, accepted (7*64+j.val)=true := by decide +kernel
theorem page8 : ∀ j : Fin 64, accepted (8*64+j.val)=true := by decide +kernel
theorem page9 : ∀ j : Fin 64, accepted (9*64+j.val)=true := by decide +kernel
theorem page10 : ∀ j : Fin 64, accepted (10*64+j.val)=true := by decide +kernel
theorem page11 : ∀ j : Fin 64, accepted (11*64+j.val)=true := by decide +kernel
theorem page12 : ∀ j : Fin 64, accepted (12*64+j.val)=true := by decide +kernel
theorem page13 : ∀ j : Fin 64, accepted (13*64+j.val)=true := by decide +kernel
theorem page14 : ∀ j : Fin 64, accepted (14*64+j.val)=true := by decide +kernel
theorem page15 : ∀ j : Fin 64, accepted (15*64+j.val)=true := by decide +kernel
theorem page16 : ∀ j : Fin 64, accepted (16*64+j.val)=true := by decide +kernel
theorem page17 : ∀ j : Fin 64, accepted (17*64+j.val)=true := by decide +kernel
theorem page18 : ∀ j : Fin 64, accepted (18*64+j.val)=true := by decide +kernel
theorem page19 : ∀ j : Fin 64, accepted (19*64+j.val)=true := by decide +kernel
theorem page20 : ∀ j : Fin 64, accepted (20*64+j.val)=true := by decide +kernel
theorem page21 : ∀ j : Fin 64, accepted (21*64+j.val)=true := by decide +kernel
theorem page22 : ∀ j : Fin 64, accepted (22*64+j.val)=true := by decide +kernel
theorem page23 : ∀ j : Fin 64, accepted (23*64+j.val)=true := by decide +kernel
theorem page24 : ∀ j : Fin 64, accepted (24*64+j.val)=true := by decide +kernel
theorem page25 : ∀ j : Fin 64, accepted (25*64+j.val)=true := by decide +kernel
theorem page26 : ∀ j : Fin 64, accepted (26*64+j.val)=true := by decide +kernel
theorem page27 : ∀ j : Fin 64, accepted (27*64+j.val)=true := by decide +kernel
theorem page28 : ∀ j : Fin 64, accepted (28*64+j.val)=true := by decide +kernel
theorem page29 : ∀ j : Fin 64, accepted (29*64+j.val)=true := by decide +kernel
theorem page30 : ∀ j : Fin 64, accepted (30*64+j.val)=true := by decide +kernel
theorem page31 : ∀ j : Fin 64, accepted (31*64+j.val)=true := by decide +kernel
theorem page32 : ∀ j : Fin 64, accepted (32*64+j.val)=true := by decide +kernel
theorem page33 : ∀ j : Fin 64, accepted (33*64+j.val)=true := by decide +kernel
theorem page34 : ∀ j : Fin 64, accepted (34*64+j.val)=true := by decide +kernel
theorem page35 : ∀ j : Fin 64, accepted (35*64+j.val)=true := by decide +kernel
theorem page36 : ∀ j : Fin 64, accepted (36*64+j.val)=true := by decide +kernel
theorem page37 : ∀ j : Fin 64, accepted (37*64+j.val)=true := by decide +kernel
theorem page38 : ∀ j : Fin 64, accepted (38*64+j.val)=true := by decide +kernel
theorem page39 : ∀ j : Fin 64, accepted (39*64+j.val)=true := by decide +kernel
theorem page40 : ∀ j : Fin 64, accepted (40*64+j.val)=true := by decide +kernel
theorem page41 : ∀ j : Fin 64, accepted (41*64+j.val)=true := by decide +kernel
theorem page42 : ∀ j : Fin 64, accepted (42*64+j.val)=true := by decide +kernel
theorem page43 : ∀ j : Fin 64, accepted (43*64+j.val)=true := by decide +kernel
theorem page44 : ∀ j : Fin 64, accepted (44*64+j.val)=true := by decide +kernel
theorem page45 : ∀ j : Fin 64, accepted (45*64+j.val)=true := by decide +kernel
theorem page46 : ∀ j : Fin 64, accepted (46*64+j.val)=true := by decide +kernel
theorem page47 : ∀ j : Fin 64, accepted (47*64+j.val)=true := by decide +kernel
theorem page48 : ∀ j : Fin 64, accepted (48*64+j.val)=true := by decide +kernel
theorem page49 : ∀ j : Fin 64, accepted (49*64+j.val)=true := by decide +kernel
theorem page50 : ∀ j : Fin 64, accepted (50*64+j.val)=true := by decide +kernel
theorem page51 : ∀ j : Fin 64, accepted (51*64+j.val)=true := by decide +kernel
theorem page52 : ∀ j : Fin 64, accepted (52*64+j.val)=true := by decide +kernel
theorem page53 : ∀ j : Fin 64, accepted (53*64+j.val)=true := by decide +kernel
theorem page54 : ∀ j : Fin 64, accepted (54*64+j.val)=true := by decide +kernel
theorem page55 : ∀ j : Fin 64, accepted (55*64+j.val)=true := by decide +kernel
theorem page56 : ∀ j : Fin 64, accepted (56*64+j.val)=true := by decide +kernel
theorem page57 : ∀ j : Fin 64, accepted (57*64+j.val)=true := by decide +kernel
theorem page58 : ∀ j : Fin 64, accepted (58*64+j.val)=true := by decide +kernel
theorem page59 : ∀ j : Fin 64, accepted (59*64+j.val)=true := by decide +kernel
theorem page60 : ∀ j : Fin 64, accepted (60*64+j.val)=true := by decide +kernel
theorem page61 : ∀ j : Fin 64, accepted (61*64+j.val)=true := by decide +kernel
theorem page62 : ∀ j : Fin 64, accepted (62*64+j.val)=true := by decide +kernel
theorem page63 : ∀ j : Fin 64, accepted (63*64+j.val)=true := by decide +kernel
theorem allBoards (x : Nat) (hx : x < 4096) : ∃ r ∈ deck, covers r x = true := by
  let i : Fin 64 := ⟨x / 64,by omega⟩
  let j : Fin 64 := ⟨x % 64,by omega⟩
  have step (k : Fin 64) : accepted (k.val*64+j.val)=true := by
    fin_cases k
    · exact page0 j
    · exact page1 j
    · exact page2 j
    · exact page3 j
    · exact page4 j
    · exact page5 j
    · exact page6 j
    · exact page7 j
    · exact page8 j
    · exact page9 j
    · exact page10 j
    · exact page11 j
    · exact page12 j
    · exact page13 j
    · exact page14 j
    · exact page15 j
    · exact page16 j
    · exact page17 j
    · exact page18 j
    · exact page19 j
    · exact page20 j
    · exact page21 j
    · exact page22 j
    · exact page23 j
    · exact page24 j
    · exact page25 j
    · exact page26 j
    · exact page27 j
    · exact page28 j
    · exact page29 j
    · exact page30 j
    · exact page31 j
    · exact page32 j
    · exact page33 j
    · exact page34 j
    · exact page35 j
    · exact page36 j
    · exact page37 j
    · exact page38 j
    · exact page39 j
    · exact page40 j
    · exact page41 j
    · exact page42 j
    · exact page43 j
    · exact page44 j
    · exact page45 j
    · exact page46 j
    · exact page47 j
    · exact page48 j
    · exact page49 j
    · exact page50 j
    · exact page51 j
    · exact page52 j
    · exact page53 j
    · exact page54 j
    · exact page55 j
    · exact page56 j
    · exact page57 j
    · exact page58 j
    · exact page59 j
    · exact page60 j
    · exact page61 j
    · exact page62 j
    · exact page63 j
  have eq : i.val*64+j.val = x := by dsimp [i,j]; omega
  have h := step i
  rw [eq] at h
  exact List.any_eq_true.mp h
end ThreeOwnerCover119
