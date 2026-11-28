import PEqualNP.Defs
namespace PEqualNP.Outside.OwnerAxes120
def axis : List (Nat × Bool) := [(7,false), (56,false), (448,false), (3584,false), (9,true), (65,true), (72,true), (513,true), (520,true), (576,true), (18,true), (130,true), (144,true), (1026,true), (1040,true), (1152,true), (36,true), (260,true), (288,true), (2052,true), (2080,true), (2304,true)]
def violates (x : Nat) (s : Nat × Bool) : Bool := (x &&& s.1) == (if s.2 then s.1 else 0)
def labels (x : Nat) : List Nat :=
  ((List.range 22).filter (fun i => violates x (axis.getD i (0,false)))).map (fun i => i+1)

def deck : List (List Nat) := [[672,784,1120,1288,2128,2184],[644,770,1092,1281,2114,2177],[532,546,1036,1057,2058,2065],[84,98,140,161,266,273],[1289,2185],[1121,2129],[1100,2122],[673,785],[652,778],[596,610],[786,2130],[674,2186],[660,2193],[1122,1290],[1108,1297],[1164,1185],[676,1124],[788,1292],[802,1313],[2132,2188],[2146,2209],[2314,2321]]

def pts (k : Nat) := deck.getD k []
def faultDeck (k : Nat) := (pts k).all (fun x => labels x == [k+1])
theorem deckOK : ∀ k : Fin 22, faultDeck k = true := by decide +kernel
def bitVisible (xs : List Nat) (j : Nat) (b : Bool) := xs.any (fun x => x.testBit j == b)
def hullHit (xs : List Nat) (x : Nat) :=
  (List.range 12).all (fun j => bitVisible xs j (x.testBit j))
def fullHull (xs : List Nat) :=
  (List.range 12).all (fun j => bitVisible xs j true && bitVisible xs j false)
def audit (xs : List Nat) : List (Fin 22 × Nat) → Bool
  | [] => fullHull xs
  | (k,x)::rs => (labels x == [k.val+1] && hullHit xs x) && audit (pts k ++ xs) rs
def Box (R : Nat → Prop) : Prop :=
  ∀ x, (∀ j < 12, ∃ a, R a ∧ a.testBit j = x.testBit j) → R x
def Owns (R : Nat → Prop) (k : Fin 22) := ∀ x, labels x = [k.val+1] → R x

theorem private_points {R : Nat → Prop} {k : Fin 22} (h : Owns R k) :
    ∀ x ∈ pts k, R x := by
  intro x hx
  exact h x (beq_iff_eq.mp (List.all_eq_true.mp (deckOK k) x hx))

theorem audit_sound {R : Nat → Prop} (box : Box R)
    (extend : ∀ (k : Fin 22) (x : Nat), labels x = [k.val+1] → R x → Owns R k)
    {xs : List Nat} {rs : List (Fin 22 × Nat)} (ok : audit xs rs=true)
    (inside : ∀ x ∈ xs, R x) : ∀ z, R z := by
  have seen {points : List Nat} (hs : ∀ x ∈ points, R x) {j b}
      (yes : bitVisible points j b=true) : ∃ a, R a ∧ a.testBit j=b := by
    obtain ⟨a,ha,e⟩ := List.any_eq_true.mp yes
    exact ⟨a,hs a ha,beq_iff_eq.mp e⟩
  induction rs generalizing xs with
  | nil =>
    intro z
    apply box z
    intro j hj
    have e := List.all_eq_true.mp (show fullHull xs=true from ok) j (List.mem_range.mpr hj)
    have p := Bool.and_eq_true_iff.mp e
    cases hz : z.testBit j
    · exact seen inside p.2
    · exact seen inside p.1
  | cons q rs ih =>
    obtain ⟨k,x⟩ := q
    simp only [audit,Bool.and_eq_true] at ok
    have inx : R x := box x (fun j hj => seen inside
      (List.all_eq_true.mp ok.1.2 j (List.mem_range.mpr hj)))
    have own := extend k x (beq_iff_eq.mp ok.1.1) inx
    apply ih ok.2
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact private_points own a h
    · exact inside a h
def row0 : List (List (Fin 22 × Nat)) := [[],[],[],[],[(1,1281)],[(1,1281)],[(1,644)],[(1,1281)],[(1,644)],[(1,644)],[(1,770)],[(1,770)],[(1,644)],[(1,770)],[(1,644)],[(1,644)],[(1,644)],[(1,644)],[(1,770)],[(1,644)],[(1,770)],[(1,770)]]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem checked0 : ∀ j : Fin 22, 0 < j.val → audit (pts 0 ++ pts j) (row0.getD j [])=true := by decide +kernel
def row1 : List (List (Fin 22 × Nat)) := [[],[],[],[],[(0,1288)],[(0,672)],[(0,1288)],[(0,672)],[(0,1288)],[(0,672)],[(0,784)],[(0,672)],[(0,784)],[(0,672)],[(0,784)],[(0,672)],[(0,672)],[(0,784)],[(0,672)],[(0,784)],[(0,672)],[(0,784)]]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem checked1 : ∀ j : Fin 22, 1 < j.val → audit (pts 1 ++ pts j) (row1.getD j [])=true := by decide +kernel
def row2 : List (List (Fin 22 × Nat)) := [[],[],[],[],[(0,672)],[(0,1120)],[(0,1120)],[(0,672)],[(0,672)],[(0,1120)],[(0,784)],[(0,672)],[(0,672)],[(0,784)],[(0,784)],[(0,672)],[(0,672)],[(0,784)],[(0,784)],[(0,672)],[(0,672)],[(0,784)]]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem checked2 : ∀ j : Fin 22, 2 < j.val → audit (pts 2 ++ pts j) (row2.getD j [])=true := by decide +kernel
def row3 : List (List (Fin 22 × Nat)) := [[],[],[],[],[(0,1120)],[(0,1120)],[(0,1120)],[(0,672)],[(0,672)],[(0,672)],[(0,672)],[(0,672)],[(0,672)],[(0,1120)],[(0,1120)],[(0,1120)],[(0,672)],[(0,672)],[(0,672)],[(0,2128)],[(0,2128)],[(0,2128)]]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem checked3 : ∀ j : Fin 22, 3 < j.val → audit (pts 3 ++ pts j) (row3.getD j [])=true := by decide +kernel
def row4 : List (List (Fin 22 × Nat)) := [[],[],[],[],[],[(1,1281)],[(0,1288)],[(1,1281)],[(0,1288)],[],[(2,2058)],[(3,161)],[(3,140)],[(2,1057)],[(2,1036)],[(0,1288),(1,644)],[(2,1036)],[(3,140)],[(3,161)],[(2,1036)],[(2,1057)],[(0,1288),(1,770)]]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem checked4 : ∀ j : Fin 22, 4 < j.val → audit (pts 4 ++ pts j) (row4.getD j [])=true := by decide +kernel
def row5 : List (List (Fin 22 × Nat)) := [[],[],[],[],[],[],[(0,1120)],[(2,1057)],[],[(0,1120)],[(3,98)],[(1,2114)],[(3,84)],[(1,1281)],[(0,1120),(1,644)],[(1,1092)],[(3,84)],[(1,1092)],[(3,98)],[(1,1092)],[(0,1120),(1,770)],[(1,1281)]]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem checked5 : ∀ j : Fin 22, 5 < j.val → audit (pts 5 ++ pts j) (row5.getD j [])=true := by decide +kernel
def row6 : List (List (Fin 22 × Nat)) := [[],[],[],[],[],[],[],[],[(2,1036)],[(1,1092)],[(3,84)],[(3,98)],[(0,2128)],[(0,1120),(1,644)],[(0,1288)],[(0,1120)],[(3,98)],[(3,84)],[(0,1120)],[(0,2128),(1,644)],[(0,1120)],[(0,1288)]]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem checked6 : ∀ j : Fin 22, 6 < j.val → audit (pts 6 ++ pts j) (row6.getD j [])=true := by decide +kernel
def row7 : List (List (Fin 22 × Nat)) := [[],[],[],[],[],[],[],[],[(0,672)],[(0,672)],[(2,546)],[(1,770)],[(0,672),(1,644)],[(1,770)],[(2,532)],[(1,644)],[(2,532)],[(1,644)],[(0,672),(1,770)],[(1,644)],[(2,546)],[(1,770)]]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem checked7 : ∀ j : Fin 22, 7 < j.val → audit (pts 7 ++ pts j) (row7.getD j [])=true := by decide +kernel
def row8 : List (List (Fin 22 × Nat)) := [[],[],[],[],[],[],[],[],[],[(1,644)],[(2,532)],[(0,672),(1,644)],[(0,784)],[(2,546)],[(0,784)],[(0,672)],[(2,546)],[(0,784),(1,644)],[(0,672)],[(2,532)],[(0,672)],[(0,784)]]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem checked8 : ∀ j : Fin 22, 8 < j.val → audit (pts 8 ++ pts j) (row8.getD j [])=true := by decide +kernel
def row9 : List (List (Fin 22 × Nat)) := [[],[],[],[],[],[],[],[],[],[],[(0,784),(1,644)],[(1,644)],[(0,672)],[(1,770)],[(0,784)],[(0,672)],[(0,672),(1,644)],[(1,770)],[(0,784)],[(1,644)],[(0,672)],[(0,784)]]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem checked9 : ∀ j : Fin 22, 9 < j.val → audit (pts 9 ++ pts j) (row9.getD j [])=true := by decide +kernel
def row10 : List (List (Fin 22 × Nat)) := [[],[],[],[],[],[],[],[],[],[],[],[(1,770)],[(0,784)],[(1,770)],[(0,784)],[],[(2,532)],[(3,84)],[(3,98)],[(2,532)],[(2,546)],[(0,784),(1,770)]]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem checked10 : ∀ j : Fin 22, 10 < j.val → audit (pts 10 ++ pts j) (row10.getD j [])=true := by decide +kernel
def row11 : List (List (Fin 22 × Nat)) := [[],[],[],[],[],[],[],[],[],[],[],[],[(0,672)],[(2,546)],[],[(0,672)],[(3,98)],[(1,644)],[(3,161)],[(1,644)],[(0,672),(1,770)],[(1,770)]]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem checked11 : ∀ j : Fin 22, 11 < j.val → audit (pts 11 ++ pts j) (row11.getD j [])=true := by decide +kernel
def row12 : List (List (Fin 22 × Nat)) := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(2,532)],[(1,644)],[(3,84)],[(3,140)],[(0,672)],[(0,2128),(1,644)],[(0,672)],[(0,784)]]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem checked12 : ∀ j : Fin 22, 12 < j.val → audit (pts 12 ++ pts j) (row12.getD j [])=true := by decide +kernel
def row13 : List (List (Fin 22 × Nat)) := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(0,1120)],[(0,1120)],[(2,546)],[(1,770)],[(0,1120),(1,770)],[(1,1092)],[(2,1057)],[(1,1281)]]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem checked13 : ∀ j : Fin 22, 13 < j.val → audit (pts 13 ++ pts j) (row13.getD j [])=true := by decide +kernel
def row14 : List (List (Fin 22 × Nat)) := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(1,1092)],[(2,532)],[(0,784),(1,644)],[(0,784)],[(2,1036)],[(0,1120)],[(0,1288)]]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem checked14 : ∀ j : Fin 22, 14 < j.val → audit (pts 14 ++ pts j) (row14.getD j [])=true := by decide +kernel
def row15 : List (List (Fin 22 × Nat)) := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(0,672),(1,644)],[(1,644)],[(0,672)],[(1,1092)],[(0,1120)],[(0,1288)]]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem checked15 : ∀ j : Fin 22, 15 < j.val → audit (pts 15 ++ pts j) (row15.getD j [])=true := by decide +kernel
def row16 : List (List (Fin 22 × Nat)) := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(1,644)],[(0,672)],[(1,644)],[(0,672)],[]]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem checked16 : ∀ j : Fin 22, 16 < j.val → audit (pts 16 ++ pts j) (row16.getD j [])=true := by decide +kernel
def row17 : List (List (Fin 22 × Nat)) := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(0,784)],[(2,532)],[],[(0,784)]]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem checked17 : ∀ j : Fin 22, 17 < j.val → audit (pts 17 ++ pts j) (row17.getD j [])=true := by decide +kernel
def row18 : List (List (Fin 22 × Nat)) := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(2,546)],[(1,770)]]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem checked18 : ∀ j : Fin 22, 18 < j.val → audit (pts 18 ++ pts j) (row18.getD j [])=true := by decide +kernel
def row19 : List (List (Fin 22 × Nat)) := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(0,2128)],[(0,2128)]]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem checked19 : ∀ j : Fin 22, 19 < j.val → audit (pts 19 ++ pts j) (row19.getD j [])=true := by decide +kernel
def row20 : List (List (Fin 22 × Nat)) := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(1,2114)]]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem checked20 : ∀ j : Fin 22, 20 < j.val → audit (pts 20 ++ pts j) (row20.getD j [])=true := by decide +kernel
def row21 : List (List (Fin 22 × Nat)) := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem checked21 : ∀ j : Fin 22, 21 < j.val → audit (pts 21 ++ pts j) (row21.getD j [])=true := by decide +kernel
theorem two_owned {R : Nat → Prop} (box : Box R)
    (extend : ∀ (k : Fin 22) (x : Nat), labels x = [k.val+1] → R x → Owns R k)
    {i j : Fin 22} (different : i < j) (left : Owns R i) (right : Owns R j) : ∀ z, R z := by
  have all : ∀ x ∈ (pts i ++ pts j), R x := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact private_points left x h
    · exact private_points right x h
  fin_cases i
  · exact audit_sound box extend (checked0 j different) all
  · exact audit_sound box extend (checked1 j different) all
  · exact audit_sound box extend (checked2 j different) all
  · exact audit_sound box extend (checked3 j different) all
  · exact audit_sound box extend (checked4 j different) all
  · exact audit_sound box extend (checked5 j different) all
  · exact audit_sound box extend (checked6 j different) all
  · exact audit_sound box extend (checked7 j different) all
  · exact audit_sound box extend (checked8 j different) all
  · exact audit_sound box extend (checked9 j different) all
  · exact audit_sound box extend (checked10 j different) all
  · exact audit_sound box extend (checked11 j different) all
  · exact audit_sound box extend (checked12 j different) all
  · exact audit_sound box extend (checked13 j different) all
  · exact audit_sound box extend (checked14 j different) all
  · exact audit_sound box extend (checked15 j different) all
  · exact audit_sound box extend (checked16 j different) all
  · exact audit_sound box extend (checked17 j different) all
  · exact audit_sound box extend (checked18 j different) all
  · exact audit_sound box extend (checked19 j different) all
  · exact audit_sound box extend (checked20 j different) all
  · exact audit_sound box extend (checked21 j different) all
end PEqualNP.Outside.OwnerAxes120
