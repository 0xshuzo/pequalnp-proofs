import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9750.Symbolic
abbrev Board := Fin 12 → Bool
def gate (d : Nat) (a b : Bool) : Bool :=
  if d=0 then a && b else if d=1 then a || b else if d=2 then a && !b else !a && b
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
def wordBlock0 : Array (Board → Bool) := #[fun x => (x 0),fun x => (x 1),fun x => (x 2),fun x => (x 3),fun x => (x 4),fun x => (x 5),fun x => (x 6),fun x => (x 7)]
def wordBlock1 : Array (Board → Bool) := #[fun x => (x 8),fun x => (x 9),fun x => (x 10),fun x => (x 11),fun x => ((x 7) || (x 9)),fun x => ((x 9) || (x 11)),fun x => ((x 5) || (x 11)),fun x => ((x 10) || (x 11))]
def wordBlock2 : Array (Board → Bool) := #[fun x => ((x 3) || (x 10)),fun x => ((x 4) || (x 11)),fun x => ((x 5) || (x 9)),fun x => ((x 4) || (x 5)),fun x => ((x 4) || (x 9)),fun x => ((x 5) || (x 10)),fun x => ((x 9) || (x 10)),fun x => ((x 1) || (x 11))]
def wordBlock3 : Array (Board → Bool) := #[fun x => ((x 5) || (x 7)),fun x => ((x 4) || (x 7)),fun x => ((x 3) || (x 11)),fun x => ((x 7) || (x 10)),fun x => (!(x 4) && ((x 7) || (x 10))),fun x => ((x 1) || (x 7) || (x 10)),fun x => (!(x 1) && ((x 7) || (x 10))),fun x => ((x 4) || (x 10))]
def wordBlock4 : Array (Board → Bool) := #[fun x => ((x 3) || (x 5)),fun x => ((x 7) || (x 11)),fun x => ((x 1) || (x 4) || (x 10)),fun x => ((x 3) || (x 5) || (x 11)),fun x => (!(x 3) && ((x 5) || (x 11))),fun x => ((x 1) || (x 10)),fun x => ((x 3) || (x 9)),fun x => (!(x 7) && ((x 10) || (x 11)))]
def wordBlock5 : Array (Board → Bool) := #[fun x => ((x 1) || (x 7)),fun x => ((x 1) || (x 9)),fun x => ((x 3) || (x 7)),fun x => ((x 7) || (x 9) || (x 11)),fun x => ((x 1) || (x 4)),fun x => (!(x 10) && ((x 1) || (x 4))),fun x => (!(x 7) && ((x 1) || (x 4))),fun x => ((x 3) || (x 4))]
def wordBlock6 : Array (Board → Bool) := #[fun x => (!(x 8) && ((x 3) || (x 4))),fun x => ((x 4) || (x 7) || (x 10)),fun x => (!(x 5) && ((x 7) || (x 10))),fun x => ((x 1) || (x 5)),fun x => ((x 4) || (x 5) || (x 10)),fun x => ((x 1) || (x 5) || (x 10)),fun x => ((x 1) || (x 4) || (x 7)),fun x => (!(x 10) && ((x 4) || (x 5)))]
def wordBlock7 : Array (Board → Bool) := #[fun x => (!(x 7) && ((x 4) || (x 5))),fun x => ((x 1) || (x 4) || (x 5)),fun x => (!(x 1) && ((x 4) || (x 5))),fun x => (!(x 5) && ((x 1) || (x 4))),fun x => ((x 1) || (x 3)),fun x => (!(x 11) && ((x 1) || (x 3))),fun x => (!(x 9) && ((x 3) || (x 5))),fun x => ((x 1) || (x 7) || (x 9))]
def wordBlock8 : Array (Board → Bool) := #[fun x => ((x 1) || (x 10) || (x 11)),fun x => ((x 4) || (x 5) || (x 7)),fun x => ((x 1) || (x 3) || (x 11)),fun x => (!(x 1) && ((x 10) || (x 11))),fun x => (!(x 9) && ((x 1) || (x 3))),fun x => ((x 3) || (x 10) || (x 11)),fun x => (!(x 4) && ((x 10) || (x 11))),fun x => ((x 1) || (x 3) || (x 9))]
def wordBlock9 : Array (Board → Bool) := #[fun x => ((x 5) || (x 7) || (x 10)),fun x => ((x 4) || (x 10) || (x 11)),fun x => (!(x 1) && ((x 4) || (x 10) || (x 11))),fun x => ((x 7) || (x 9) || (x 10) || (x 11)),fun x => ((x 7) || (x 9) || (x 10)),fun x => (!(x 4) && ((x 7) || (x 9) || (x 10))),fun x => (!(x 5) && ((x 7) || (x 9))),fun x => ((x 4) || (x 7) || (x 9))]
def wordBlock10 : Array (Board → Bool) := #[fun x => ((x 1) || (x 9) || (x 11)),fun x => (!(x 1) && ((x 9) || (x 11))),fun x => ((x 1) || (x 3) || (x 10)),fun x => ((x 3) || (x 7) || (x 9)),fun x => (!(x 9) && ((x 4) || (x 5))),fun x => ((x 10) || (!(x 9) && ((x 4) || (x 5)))),fun x => (!(x 3) && ((x 9) || (x 11))),fun x => ((x 1) || (x 4) || (x 9))]
def wordBlock11 : Array (Board → Bool) := #[fun x => ((x 3) || (x 5) || (x 10)),fun x => ((x 3) || (x 7) || (x 11)),fun x => (!(x 5) && ((x 10) || (x 11))),fun x => (!(x 10) && ((x 3) || (x 5))),fun x => (!(x 1) && ((x 7) || (x 9))),fun x => ((x 3) || (x 4) || (x 10)),fun x => (!(x 11) && ((x 1) || (x 4))),fun x => ((x 1) || (x 5) || (x 7))]
def wordBlock12 : Array (Board → Bool) := #[fun x => (!(x 7) && ((x 1) || (x 4) || (x 9))),fun x => (!(x 9) && ((x 1) || (x 4))),fun x => ((x 7) || (!(x 9) && ((x 1) || (x 4)))),fun x => (!(x 4) && ((x 7) || (x 9))),fun x => ((x 10) || (!(x 4) && ((x 7) || (x 9)))),fun x => ((x 4) || (x 5) || (x 11)),fun x => (!(x 11) && ((x 7) || (x 9) || (x 10))),fun x => (!(x 1) && ((x 7) || (x 9) || (x 10)))]
def wordBlock13 : Array (Board → Bool) := #[fun x => ((x 11) || (!(x 1) && ((x 7) || (x 9) || (x 10)))),fun x => ((x 1) || (x 3) || (x 5)),fun x => (!(x 4) && ((x 1) || (x 3) || (x 5))),fun x => ((x 1) || (x 3) || (x 4)),fun x => (!(x 7) && ((x 1) || (x 3) || (x 5))),fun x => (!(x 9) && ((x 1) || (x 3) || (x 5))),fun x => (!(x 4) && ((x 1) || (x 3))),fun x => (!(x 5) && ((x 1) || (x 3)))]
def wordBlock14 : Array (Board → Bool) := #[fun x => ((x 4) || (!(x 5) && ((x 1) || (x 3)))),fun x => ((x 7) || (!(x 5) && ((x 1) || (x 3)))),fun x => (!(x 11) && ((x 7) || (x 9))),fun x => ((x 10) || (!(x 5) && ((x 1) || (x 3)))),fun x => (!(x 10) && ((x 1) || (x 3))),fun x => (!(x 6) && ((x 1) || (x 5))),fun x => (!(x 10) && ((x 1) || (x 7) || (x 9))),fun x => ((x 1) || (x 3) || (x 7))]
def wordBlock15 : Array (Board → Bool) := #[fun x => (!(x 4) && ((x 1) || (x 3) || (x 7))),fun x => (!(x 9) && ((x 1) || (x 3) || (x 7))),fun x => (!(x 11) && ((x 1) || (x 3) || (x 7))),fun x => (!(x 7) && ((x 1) || (x 3))),fun x => ((x 4) || (!(x 7) && ((x 1) || (x 3)))),fun x => ((x 9) || (!(x 7) && ((x 1) || (x 3)))),fun x => (!(x 3) && ((x 4) || (x 5) || (x 10))),fun x => (!(x 11) && ((x 4) || (x 5) || (x 10)))]
def wordBlock16 : Array (Board → Bool) := #[fun x => (!(x 9) && ((x 4) || (x 5) || (x 10))),fun x => ((x 3) || (!(x 10) && ((x 4) || (x 5)))),fun x => ((x 1) || (!(x 10) && ((x 4) || (x 5)))),fun x => ((x 11) || (!(x 10) && ((x 4) || (x 5)))),fun x => ((x 9) || (!(x 10) && ((x 4) || (x 5)))),fun x => ((x 3) || (!(x 7) && ((x 4) || (x 5)))),fun x => ((x 11) || (!(x 7) && ((x 4) || (x 5)))),fun x => (!(x 2) && ((x 9) || (x 10)))]
def wordBlock17 : Array (Board → Bool) := #[fun x => ((x 1) || (x 9) || (x 10)),fun x => ((x 3) || (x 9) || (x 10)),fun x => ((x 5) || (x 7) || (x 11)),fun x => ((x 1) || (x 5) || (x 9)),fun x => ((x 4) || (x 7) || (x 11)),fun x => ((x 5) || (x 9) || (x 10)),fun x => (!(x 7) && ((x 5) || (x 11))),fun x => (!(x 5) && ((x 1) || (x 9)))]
def wordBlock18 : Array (Board → Bool) := #[fun x => (!(x 11) && ((x 1) || (x 9))),fun x => (!(x 7) && ((x 1) || (x 9))),fun x => (!(x 10) && ((x 1) || (x 9))),fun x => (!(x 5) && ((x 3) || (x 7))),fun x => (!(x 5) && ((x 4) || (x 11))),fun x => ((x 4) || (x 9) || (x 10)),fun x => ((x 3) || (x 4) || (x 7)),fun x => (!(x 5) && ((x 1) || (x 7)))]
def wordBlock19 : Array (Board → Bool) := #[fun x => ((x 3) || (x 5) || (x 7)),fun x => (!(x 4) && ((x 5) || (x 10))),fun x => (!(x 9) && ((x 5) || (x 10))),fun x => (!(x 1) && ((x 5) || (x 10))),fun x => ((x 7) || (!(x 1) && ((x 5) || (x 10)))),fun x => (!(x 4) && ((x 3) || (x 10))),fun x => (!(x 4) && ((x 1) || (x 9))),fun x => (!(x 10) && ((x 1) || (x 3) || (x 7)))]
def wordBlock20 : Array (Board → Bool) := #[fun x => (!(x 10) && ((x 3) || (x 7))),fun x => ((x 9) || (!(x 10) && ((x 3) || (x 7)))),fun x => (!(x 9) && ((x 1) || (x 7))),fun x => ((x 3) || (!(x 9) && ((x 1) || (x 7)))),fun x => ((x 4) || (!(x 9) && ((x 1) || (x 7)))),fun x => ((x 4) || (x 5) || (x 9)),fun x => ((x 7) || (!(x 11) && ((x 1) || (x 9)))),fun x => ((x 4) || (!(x 11) && ((x 1) || (x 9))))]
def wordBlock21 : Array (Board → Bool) := #[fun x => ((x 5) || (!(x 4) && ((x 3) || (x 10)))),fun x => (!(x 9) && ((x 3) || (x 10))),fun x => ((x 5) || (!(x 9) && ((x 3) || (x 10)))),fun x => (!(x 4) && ((x 3) || (x 7))),fun x => ((x 9) || (!(x 4) && ((x 3) || (x 7)))),fun x => ((x 5) || (x 7) || (x 9)),fun x => (!(x 5) && ((x 1) || (x 7) || (x 10)))]
def wordBlock : Nat → Array (Board → Bool)
 | 0 => wordBlock0
 | 1 => wordBlock1
 | 2 => wordBlock2
 | 3 => wordBlock3
 | 4 => wordBlock4
 | 5 => wordBlock5
 | 6 => wordBlock6
 | 7 => wordBlock7
 | 8 => wordBlock8
 | 9 => wordBlock9
 | 10 => wordBlock10
 | 11 => wordBlock11
 | 12 => wordBlock12
 | 13 => wordBlock13
 | 14 => wordBlock14
 | 15 => wordBlock15
 | 16 => wordBlock16
 | 17 => wordBlock17
 | 18 => wordBlock18
 | 19 => wordBlock19
 | 20 => wordBlock20
 | 21 => wordBlock21
 | _ => #[]
def word (i : Nat) (x : Board) := ((wordBlock (i/8))[i%8]?.getD (fun _ => false)) x
structure Rule where
  a : Nat
  b : Nat
  d : Nat
  h : Nat
  law : ∀ x : Board, gate d (word a x) (word b x) = word h x
private theorem truth0 : ∀ (z1 z3 : Bool), gate 1 (z1) (z3) = ((z1) || (z3)) := by decide +kernel
def r0 : Rule := ⟨1,3,1,60, fun x => truth0 (x 1) (x 3)⟩
private theorem truth1 : ∀ (z1 z4 : Bool), gate 1 (z1) (z4) = ((z1) || (z4)) := by decide +kernel
def r1 : Rule := ⟨1,4,1,44, fun x => truth1 (x 1) (x 4)⟩
private theorem truth2 : ∀ (z1 z5 : Bool), gate 1 (z1) (z5) = ((z1) || (z5)) := by decide +kernel
def r2 : Rule := ⟨1,5,1,51, fun x => truth2 (x 1) (x 5)⟩
private theorem truth3 : ∀ (z1 z7 : Bool), gate 1 (z1) (z7) = ((z1) || (z7)) := by decide +kernel
def r3 : Rule := ⟨1,7,1,40, fun x => truth3 (x 1) (x 7)⟩
private theorem truth4 : ∀ (z1 z9 : Bool), gate 1 (z1) (z9) = ((z1) || (z9)) := by decide +kernel
def r4 : Rule := ⟨1,9,1,41, fun x => truth4 (x 1) (x 9)⟩
private theorem truth5 : ∀ (z1 z10 : Bool), gate 1 (z1) (z10) = ((z1) || (z10)) := by decide +kernel
def r5 : Rule := ⟨1,10,1,37, fun x => truth5 (x 1) (x 10)⟩
private theorem truth6 : ∀ (z1 z11 : Bool), gate 1 (z1) (z11) = ((z1) || (z11)) := by decide +kernel
def r6 : Rule := ⟨1,11,1,23, fun x => truth6 (x 1) (x 11)⟩
private theorem truth7 : ∀ (z1 z7 z9 : Bool), gate 1 (z1) ((z7) || (z9)) = ((z1) || (z7) || (z9)) := by decide +kernel
def r7 : Rule := ⟨1,12,1,63, fun x => truth7 (x 1) (x 7) (x 9)⟩
private theorem truth8 : ∀ (z1 z7 z9 : Bool), gate 3 (z1) ((z7) || (z9)) = (!(z1) && ((z7) || (z9))) := by decide +kernel
def r8 : Rule := ⟨1,12,3,92, fun x => truth8 (x 1) (x 7) (x 9)⟩
private theorem truth9 : ∀ (z1 z9 z11 : Bool), gate 1 (z1) ((z9) || (z11)) = ((z1) || (z9) || (z11)) := by decide +kernel
def r9 : Rule := ⟨1,13,1,80, fun x => truth9 (x 1) (x 9) (x 11)⟩
private theorem truth10 : ∀ (z1 z9 z11 : Bool), gate 3 (z1) ((z9) || (z11)) = (!(z1) && ((z9) || (z11))) := by decide +kernel
def r10 : Rule := ⟨1,13,3,81, fun x => truth10 (x 1) (x 9) (x 11)⟩
private theorem truth11 : ∀ (z1 z10 z11 : Bool), gate 1 (z1) ((z10) || (z11)) = ((z1) || (z10) || (z11)) := by decide +kernel
def r11 : Rule := ⟨1,15,1,64, fun x => truth11 (x 1) (x 10) (x 11)⟩
private theorem truth12 : ∀ (z1 z10 z11 : Bool), gate 3 (z1) ((z10) || (z11)) = (!(z1) && ((z10) || (z11))) := by decide +kernel
def r12 : Rule := ⟨1,15,3,67, fun x => truth12 (x 1) (x 10) (x 11)⟩
private theorem truth13 : ∀ (z1 z3 z10 : Bool), gate 1 (z1) ((z3) || (z10)) = ((z1) || (z3) || (z10)) := by decide +kernel
def r13 : Rule := ⟨1,16,1,82, fun x => truth13 (x 1) (x 3) (x 10)⟩
private theorem truth14 : ∀ (z1 z5 z9 : Bool), gate 1 (z1) ((z5) || (z9)) = ((z1) || (z5) || (z9)) := by decide +kernel
def r14 : Rule := ⟨1,18,1,139, fun x => truth14 (x 1) (x 5) (x 9)⟩
private theorem truth15 : ∀ (z1 z4 z5 : Bool), gate 1 (z1) ((z4) || (z5)) = ((z1) || (z4) || (z5)) := by decide +kernel
def r15 : Rule := ⟨1,19,1,57, fun x => truth15 (x 1) (x 4) (x 5)⟩
private theorem truth16 : ∀ (z1 z4 z5 : Bool), gate 3 (z1) ((z4) || (z5)) = (!(z1) && ((z4) || (z5))) := by decide +kernel
def r16 : Rule := ⟨1,19,3,58, fun x => truth16 (x 1) (x 4) (x 5)⟩
private theorem truth17 : ∀ (z1 z4 z9 : Bool), gate 1 (z1) ((z4) || (z9)) = ((z1) || (z4) || (z9)) := by decide +kernel
def r17 : Rule := ⟨1,20,1,87, fun x => truth17 (x 1) (x 4) (x 9)⟩
private theorem truth18 : ∀ (z1 z5 z10 : Bool), gate 1 (z1) ((z5) || (z10)) = ((z1) || (z5) || (z10)) := by decide +kernel
def r18 : Rule := ⟨1,21,1,53, fun x => truth18 (x 1) (x 5) (x 10)⟩
private theorem truth19 : ∀ (z1 z5 z10 : Bool), gate 3 (z1) ((z5) || (z10)) = (!(z1) && ((z5) || (z10))) := by decide +kernel
def r19 : Rule := ⟨1,21,3,155, fun x => truth19 (x 1) (x 5) (x 10)⟩
private theorem truth20 : ∀ (z1 z9 z10 : Bool), gate 1 (z1) ((z9) || (z10)) = ((z1) || (z9) || (z10)) := by decide +kernel
def r20 : Rule := ⟨1,22,1,136, fun x => truth20 (x 1) (x 9) (x 10)⟩
private theorem truth21 : ∀ (z1 z4 z7 : Bool), gate 1 (z1) ((z4) || (z7)) = ((z1) || (z4) || (z7)) := by decide +kernel
def r21 : Rule := ⟨1,25,1,54, fun x => truth21 (x 1) (x 4) (x 7)⟩
private theorem truth22 : ∀ (z1 z3 z11 : Bool), gate 1 (z1) ((z3) || (z11)) = ((z1) || (z3) || (z11)) := by decide +kernel
def r22 : Rule := ⟨1,26,1,66, fun x => truth22 (x 1) (x 3) (x 11)⟩
private theorem truth23 : ∀ (z1 z7 z10 : Bool), gate 1 (z1) ((z7) || (z10)) = ((z1) || (z7) || (z10)) := by decide +kernel
def r23 : Rule := ⟨1,27,1,29, fun x => truth23 (x 1) (x 7) (x 10)⟩
private theorem truth24 : ∀ (z1 z7 z10 : Bool), gate 3 (z1) ((z7) || (z10)) = (!(z1) && ((z7) || (z10))) := by decide +kernel
def r24 : Rule := ⟨1,27,3,30, fun x => truth24 (x 1) (x 7) (x 10)⟩
private theorem truth25 : ∀ (z1 z4 z10 : Bool), gate 1 (z1) ((z4) || (z10)) = ((z1) || (z4) || (z10)) := by decide +kernel
def r25 : Rule := ⟨1,31,1,34, fun x => truth25 (x 1) (x 4) (x 10)⟩
private theorem truth26 : ∀ (z1 z3 z5 : Bool), gate 1 (z1) ((z3) || (z5)) = ((z1) || (z3) || (z5)) := by decide +kernel
def r26 : Rule := ⟨1,32,1,105, fun x => truth26 (x 1) (x 3) (x 5)⟩
private theorem truth27 : ∀ (z1 z3 z9 : Bool), gate 1 (z1) ((z3) || (z9)) = ((z1) || (z3) || (z9)) := by decide +kernel
def r27 : Rule := ⟨1,38,1,71, fun x => truth27 (x 1) (x 3) (x 9)⟩
private theorem truth28 : ∀ (z1 z3 z7 : Bool), gate 1 (z1) ((z3) || (z7)) = ((z1) || (z3) || (z7)) := by decide +kernel
def r28 : Rule := ⟨1,42,1,119, fun x => truth28 (x 1) (x 3) (x 7)⟩
private theorem truth29 : ∀ (z1 z3 z4 : Bool), gate 1 (z1) ((z3) || (z4)) = ((z1) || (z3) || (z4)) := by decide +kernel
def r29 : Rule := ⟨1,47,1,107, fun x => truth29 (x 1) (x 3) (x 4)⟩
private theorem truth30 : ∀ (z1 z4 z5 z10 : Bool), gate 1 (z1) (!(z10) && ((z4) || (z5))) = ((z1) || (!(z10) && ((z4) || (z5)))) := by decide +kernel
def r30 : Rule := ⟨1,55,1,130, fun x => truth30 (x 1) (x 4) (x 5) (x 10)⟩
private theorem truth31 : ∀ (z1 z4 z10 z11 : Bool), gate 3 (z1) ((z4) || (z10) || (z11)) = (!(z1) && ((z4) || (z10) || (z11))) := by decide +kernel
def r31 : Rule := ⟨1,73,3,74, fun x => truth31 (x 1) (x 4) (x 10) (x 11)⟩
private theorem truth32 : ∀ (z1 z7 z9 z10 : Bool), gate 3 (z1) ((z7) || (z9) || (z10)) = (!(z1) && ((z7) || (z9) || (z10))) := by decide +kernel
def r32 : Rule := ⟨1,76,3,103, fun x => truth32 (x 1) (x 7) (x 9) (x 10)⟩
private theorem truth33 : ∀ (z2 z9 z10 : Bool), gate 3 (z2) ((z9) || (z10)) = (!(z2) && ((z9) || (z10))) := by decide +kernel
def r33 : Rule := ⟨2,22,3,135, fun x => truth33 (x 2) (x 9) (x 10)⟩
private theorem truth34 : ∀ (z1 z3 : Bool), gate 1 (z3) (z1) = ((z1) || (z3)) := by decide +kernel
def r34 : Rule := ⟨3,1,1,60, fun x => truth34 (x 1) (x 3)⟩
private theorem truth35 : ∀ (z3 z4 : Bool), gate 1 (z3) (z4) = ((z3) || (z4)) := by decide +kernel
def r35 : Rule := ⟨3,4,1,47, fun x => truth35 (x 3) (x 4)⟩
private theorem truth36 : ∀ (z3 z5 : Bool), gate 1 (z3) (z5) = ((z3) || (z5)) := by decide +kernel
def r36 : Rule := ⟨3,5,1,32, fun x => truth36 (x 3) (x 5)⟩
private theorem truth37 : ∀ (z3 z7 : Bool), gate 1 (z3) (z7) = ((z3) || (z7)) := by decide +kernel
def r37 : Rule := ⟨3,7,1,42, fun x => truth37 (x 3) (x 7)⟩
private theorem truth38 : ∀ (z3 z9 : Bool), gate 1 (z3) (z9) = ((z3) || (z9)) := by decide +kernel
def r38 : Rule := ⟨3,9,1,38, fun x => truth38 (x 3) (x 9)⟩
private theorem truth39 : ∀ (z3 z10 : Bool), gate 1 (z3) (z10) = ((z3) || (z10)) := by decide +kernel
def r39 : Rule := ⟨3,10,1,16, fun x => truth39 (x 3) (x 10)⟩
private theorem truth40 : ∀ (z3 z11 : Bool), gate 1 (z3) (z11) = ((z3) || (z11)) := by decide +kernel
def r40 : Rule := ⟨3,11,1,26, fun x => truth40 (x 3) (x 11)⟩
private theorem truth41 : ∀ (z3 z7 z9 : Bool), gate 1 (z3) ((z7) || (z9)) = ((z3) || (z7) || (z9)) := by decide +kernel
def r41 : Rule := ⟨3,12,1,83, fun x => truth41 (x 3) (x 7) (x 9)⟩
private theorem truth42 : ∀ (z3 z9 z11 : Bool), gate 3 (z3) ((z9) || (z11)) = (!(z3) && ((z9) || (z11))) := by decide +kernel
def r42 : Rule := ⟨3,13,3,86, fun x => truth42 (x 3) (x 9) (x 11)⟩
private theorem truth43 : ∀ (z3 z5 z11 : Bool), gate 1 (z3) ((z5) || (z11)) = ((z3) || (z5) || (z11)) := by decide +kernel
def r43 : Rule := ⟨3,14,1,35, fun x => truth43 (x 3) (x 5) (x 11)⟩
private theorem truth44 : ∀ (z3 z5 z11 : Bool), gate 3 (z3) ((z5) || (z11)) = (!(z3) && ((z5) || (z11))) := by decide +kernel
def r44 : Rule := ⟨3,14,3,36, fun x => truth44 (x 3) (x 5) (x 11)⟩
private theorem truth45 : ∀ (z3 z10 z11 : Bool), gate 1 (z3) ((z10) || (z11)) = ((z3) || (z10) || (z11)) := by decide +kernel
def r45 : Rule := ⟨3,15,1,69, fun x => truth45 (x 3) (x 10) (x 11)⟩
private theorem truth46 : ∀ (z3 z5 z10 : Bool), gate 1 (z3) ((z5) || (z10)) = ((z3) || (z5) || (z10)) := by decide +kernel
def r46 : Rule := ⟨3,21,1,88, fun x => truth46 (x 3) (x 5) (x 10)⟩
private theorem truth47 : ∀ (z3 z9 z10 : Bool), gate 1 (z3) ((z9) || (z10)) = ((z3) || (z9) || (z10)) := by decide +kernel
def r47 : Rule := ⟨3,22,1,137, fun x => truth47 (x 3) (x 9) (x 10)⟩
private theorem truth48 : ∀ (z1 z3 z11 : Bool), gate 1 (z3) ((z1) || (z11)) = ((z1) || (z3) || (z11)) := by decide +kernel
def r48 : Rule := ⟨3,23,1,66, fun x => truth48 (x 1) (x 3) (x 11)⟩
private theorem truth49 : ∀ (z3 z4 z10 : Bool), gate 1 (z3) ((z4) || (z10)) = ((z3) || (z4) || (z10)) := by decide +kernel
def r49 : Rule := ⟨3,31,1,93, fun x => truth49 (x 3) (x 4) (x 10)⟩
private theorem truth50 : ∀ (z3 z7 z11 : Bool), gate 1 (z3) ((z7) || (z11)) = ((z3) || (z7) || (z11)) := by decide +kernel
def r50 : Rule := ⟨3,33,1,89, fun x => truth50 (x 3) (x 7) (x 11)⟩
private theorem truth51 : ∀ (z1 z3 z10 : Bool), gate 1 (z3) ((z1) || (z10)) = ((z1) || (z3) || (z10)) := by decide +kernel
def r51 : Rule := ⟨3,37,1,82, fun x => truth51 (x 1) (x 3) (x 10)⟩
private theorem truth52 : ∀ (z1 z3 z7 : Bool), gate 1 (z3) ((z1) || (z7)) = ((z1) || (z3) || (z7)) := by decide +kernel
def r52 : Rule := ⟨3,40,1,119, fun x => truth52 (x 1) (x 3) (x 7)⟩
private theorem truth53 : ∀ (z1 z3 z9 : Bool), gate 1 (z3) ((z1) || (z9)) = ((z1) || (z3) || (z9)) := by decide +kernel
def r53 : Rule := ⟨3,41,1,71, fun x => truth53 (x 1) (x 3) (x 9)⟩
private theorem truth54 : ∀ (z1 z3 z4 : Bool), gate 1 (z3) ((z1) || (z4)) = ((z1) || (z3) || (z4)) := by decide +kernel
def r54 : Rule := ⟨3,44,1,107, fun x => truth54 (x 1) (x 3) (x 4)⟩
private theorem truth55 : ∀ (z3 z4 z5 z10 : Bool), gate 3 (z3) ((z4) || (z5) || (z10)) = (!(z3) && ((z4) || (z5) || (z10))) := by decide +kernel
def r55 : Rule := ⟨3,52,3,126, fun x => truth55 (x 3) (x 4) (x 5) (x 10)⟩
private theorem truth56 : ∀ (z3 z4 z5 z10 : Bool), gate 1 (z3) (!(z10) && ((z4) || (z5))) = ((z3) || (!(z10) && ((z4) || (z5)))) := by decide +kernel
def r56 : Rule := ⟨3,55,1,129, fun x => truth56 (x 3) (x 4) (x 5) (x 10)⟩
private theorem truth57 : ∀ (z3 z4 z5 z7 : Bool), gate 1 (z3) (!(z7) && ((z4) || (z5))) = ((z3) || (!(z7) && ((z4) || (z5)))) := by decide +kernel
def r57 : Rule := ⟨3,56,1,133, fun x => truth57 (x 3) (x 4) (x 5) (x 7)⟩
private theorem truth58 : ∀ (z1 z3 z7 z9 : Bool), gate 1 (z3) (!(z9) && ((z1) || (z7))) = ((z3) || (!(z9) && ((z1) || (z7)))) := by decide +kernel
def r58 : Rule := ⟨3,162,1,163, fun x => truth58 (x 1) (x 3) (x 7) (x 9)⟩
private theorem truth59 : ∀ (z1 z4 : Bool), gate 1 (z4) (z1) = ((z1) || (z4)) := by decide +kernel
def r59 : Rule := ⟨4,1,1,44, fun x => truth59 (x 1) (x 4)⟩
private theorem truth60 : ∀ (z3 z4 : Bool), gate 1 (z4) (z3) = ((z3) || (z4)) := by decide +kernel
def r60 : Rule := ⟨4,3,1,47, fun x => truth60 (x 3) (x 4)⟩
private theorem truth61 : ∀ (z4 z5 : Bool), gate 1 (z4) (z5) = ((z4) || (z5)) := by decide +kernel
def r61 : Rule := ⟨4,5,1,19, fun x => truth61 (x 4) (x 5)⟩
private theorem truth62 : ∀ (z4 z7 : Bool), gate 1 (z4) (z7) = ((z4) || (z7)) := by decide +kernel
def r62 : Rule := ⟨4,7,1,25, fun x => truth62 (x 4) (x 7)⟩
private theorem truth63 : ∀ (z4 z9 : Bool), gate 1 (z4) (z9) = ((z4) || (z9)) := by decide +kernel
def r63 : Rule := ⟨4,9,1,20, fun x => truth63 (x 4) (x 9)⟩
private theorem truth64 : ∀ (z4 z10 : Bool), gate 1 (z4) (z10) = ((z4) || (z10)) := by decide +kernel
def r64 : Rule := ⟨4,10,1,31, fun x => truth64 (x 4) (x 10)⟩
private theorem truth65 : ∀ (z4 z11 : Bool), gate 1 (z4) (z11) = ((z4) || (z11)) := by decide +kernel
def r65 : Rule := ⟨4,11,1,17, fun x => truth65 (x 4) (x 11)⟩
private theorem truth66 : ∀ (z4 z7 z9 : Bool), gate 1 (z4) ((z7) || (z9)) = ((z4) || (z7) || (z9)) := by decide +kernel
def r66 : Rule := ⟨4,12,1,79, fun x => truth66 (x 4) (x 7) (x 9)⟩
private theorem truth67 : ∀ (z4 z7 z9 : Bool), gate 3 (z4) ((z7) || (z9)) = (!(z4) && ((z7) || (z9))) := by decide +kernel
def r67 : Rule := ⟨4,12,3,99, fun x => truth67 (x 4) (x 7) (x 9)⟩
private theorem truth68 : ∀ (z4 z5 z11 : Bool), gate 1 (z4) ((z5) || (z11)) = ((z4) || (z5) || (z11)) := by decide +kernel
def r68 : Rule := ⟨4,14,1,101, fun x => truth68 (x 4) (x 5) (x 11)⟩
private theorem truth69 : ∀ (z4 z10 z11 : Bool), gate 1 (z4) ((z10) || (z11)) = ((z4) || (z10) || (z11)) := by decide +kernel
def r69 : Rule := ⟨4,15,1,73, fun x => truth69 (x 4) (x 10) (x 11)⟩
private theorem truth70 : ∀ (z4 z10 z11 : Bool), gate 3 (z4) ((z10) || (z11)) = (!(z4) && ((z10) || (z11))) := by decide +kernel
def r70 : Rule := ⟨4,15,3,70, fun x => truth70 (x 4) (x 10) (x 11)⟩
private theorem truth71 : ∀ (z3 z4 z10 : Bool), gate 1 (z4) ((z3) || (z10)) = ((z3) || (z4) || (z10)) := by decide +kernel
def r71 : Rule := ⟨4,16,1,93, fun x => truth71 (x 3) (x 4) (x 10)⟩
private theorem truth72 : ∀ (z3 z4 z10 : Bool), gate 3 (z4) ((z3) || (z10)) = (!(z4) && ((z3) || (z10))) := by decide +kernel
def r72 : Rule := ⟨4,16,3,157, fun x => truth72 (x 3) (x 4) (x 10)⟩
private theorem truth73 : ∀ (z4 z5 z9 : Bool), gate 1 (z4) ((z5) || (z9)) = ((z4) || (z5) || (z9)) := by decide +kernel
def r73 : Rule := ⟨4,18,1,165, fun x => truth73 (x 4) (x 5) (x 9)⟩
private theorem truth74 : ∀ (z4 z5 z10 : Bool), gate 1 (z4) ((z5) || (z10)) = ((z4) || (z5) || (z10)) := by decide +kernel
def r74 : Rule := ⟨4,21,1,52, fun x => truth74 (x 4) (x 5) (x 10)⟩
private theorem truth75 : ∀ (z4 z5 z10 : Bool), gate 3 (z4) ((z5) || (z10)) = (!(z4) && ((z5) || (z10))) := by decide +kernel
def r75 : Rule := ⟨4,21,3,153, fun x => truth75 (x 4) (x 5) (x 10)⟩
private theorem truth76 : ∀ (z4 z9 z10 : Bool), gate 1 (z4) ((z9) || (z10)) = ((z4) || (z9) || (z10)) := by decide +kernel
def r76 : Rule := ⟨4,22,1,149, fun x => truth76 (x 4) (x 9) (x 10)⟩
private theorem truth77 : ∀ (z4 z5 z7 : Bool), gate 1 (z4) ((z5) || (z7)) = ((z4) || (z5) || (z7)) := by decide +kernel
def r77 : Rule := ⟨4,24,1,65, fun x => truth77 (x 4) (x 5) (x 7)⟩
private theorem truth78 : ∀ (z4 z7 z10 : Bool), gate 1 (z4) ((z7) || (z10)) = ((z4) || (z7) || (z10)) := by decide +kernel
def r78 : Rule := ⟨4,27,1,49, fun x => truth78 (x 4) (x 7) (x 10)⟩
private theorem truth79 : ∀ (z4 z7 z10 : Bool), gate 3 (z4) ((z7) || (z10)) = (!(z4) && ((z7) || (z10))) := by decide +kernel
def r79 : Rule := ⟨4,27,3,28, fun x => truth79 (x 4) (x 7) (x 10)⟩
private theorem truth80 : ∀ (z4 z7 z11 : Bool), gate 1 (z4) ((z7) || (z11)) = ((z4) || (z7) || (z11)) := by decide +kernel
def r80 : Rule := ⟨4,33,1,140, fun x => truth80 (x 4) (x 7) (x 11)⟩
private theorem truth81 : ∀ (z1 z4 z10 : Bool), gate 1 (z4) ((z1) || (z10)) = ((z1) || (z4) || (z10)) := by decide +kernel
def r81 : Rule := ⟨4,37,1,34, fun x => truth81 (x 1) (x 4) (x 10)⟩
private theorem truth82 : ∀ (z1 z4 z7 : Bool), gate 1 (z4) ((z1) || (z7)) = ((z1) || (z4) || (z7)) := by decide +kernel
def r82 : Rule := ⟨4,40,1,54, fun x => truth82 (x 1) (x 4) (x 7)⟩
private theorem truth83 : ∀ (z1 z4 z9 : Bool), gate 1 (z4) ((z1) || (z9)) = ((z1) || (z4) || (z9)) := by decide +kernel
def r83 : Rule := ⟨4,41,1,87, fun x => truth83 (x 1) (x 4) (x 9)⟩
private theorem truth84 : ∀ (z1 z4 z9 : Bool), gate 3 (z4) ((z1) || (z9)) = (!(z4) && ((z1) || (z9))) := by decide +kernel
def r84 : Rule := ⟨4,41,3,158, fun x => truth84 (x 1) (x 4) (x 9)⟩
private theorem truth85 : ∀ (z3 z4 z7 : Bool), gate 1 (z4) ((z3) || (z7)) = ((z3) || (z4) || (z7)) := by decide +kernel
def r85 : Rule := ⟨4,42,1,150, fun x => truth85 (x 3) (x 4) (x 7)⟩
private theorem truth86 : ∀ (z3 z4 z7 : Bool), gate 3 (z4) ((z3) || (z7)) = (!(z4) && ((z3) || (z7))) := by decide +kernel
def r86 : Rule := ⟨4,42,3,171, fun x => truth86 (x 3) (x 4) (x 7)⟩
private theorem truth87 : ∀ (z1 z4 z5 : Bool), gate 1 (z4) ((z1) || (z5)) = ((z1) || (z4) || (z5)) := by decide +kernel
def r87 : Rule := ⟨4,51,1,57, fun x => truth87 (x 1) (x 4) (x 5)⟩
private theorem truth88 : ∀ (z1 z3 z4 : Bool), gate 1 (z4) ((z1) || (z3)) = ((z1) || (z3) || (z4)) := by decide +kernel
def r88 : Rule := ⟨4,60,1,107, fun x => truth88 (x 1) (x 3) (x 4)⟩
private theorem truth89 : ∀ (z1 z3 z4 : Bool), gate 3 (z4) ((z1) || (z3)) = (!(z4) && ((z1) || (z3))) := by decide +kernel
def r89 : Rule := ⟨4,60,3,110, fun x => truth89 (x 1) (x 3) (x 4)⟩
private theorem truth90 : ∀ (z4 z7 z9 z10 : Bool), gate 3 (z4) ((z7) || (z9) || (z10)) = (!(z4) && ((z7) || (z9) || (z10))) := by decide +kernel
def r90 : Rule := ⟨4,76,3,77, fun x => truth90 (x 4) (x 7) (x 9) (x 10)⟩
private theorem truth91 : ∀ (z1 z3 z4 z5 : Bool), gate 3 (z4) ((z1) || (z3) || (z5)) = (!(z4) && ((z1) || (z3) || (z5))) := by decide +kernel
def r91 : Rule := ⟨4,105,3,106, fun x => truth91 (x 1) (x 3) (x 4) (x 5)⟩
private theorem truth92 : ∀ (z1 z3 z4 z5 : Bool), gate 1 (z4) (!(z5) && ((z1) || (z3))) = ((z4) || (!(z5) && ((z1) || (z3)))) := by decide +kernel
def r92 : Rule := ⟨4,111,1,112, fun x => truth92 (x 1) (x 3) (x 4) (x 5)⟩
private theorem truth93 : ∀ (z1 z3 z4 z7 : Bool), gate 3 (z4) ((z1) || (z3) || (z7)) = (!(z4) && ((z1) || (z3) || (z7))) := by decide +kernel
def r93 : Rule := ⟨4,119,3,120, fun x => truth93 (x 1) (x 3) (x 4) (x 7)⟩
private theorem truth94 : ∀ (z1 z3 z4 z7 : Bool), gate 1 (z4) (!(z7) && ((z1) || (z3))) = ((z4) || (!(z7) && ((z1) || (z3)))) := by decide +kernel
def r94 : Rule := ⟨4,123,1,124, fun x => truth94 (x 1) (x 3) (x 4) (x 7)⟩
private theorem truth95 : ∀ (z1 z4 z9 z11 : Bool), gate 1 (z4) (!(z11) && ((z1) || (z9))) = ((z4) || (!(z11) && ((z1) || (z9)))) := by decide +kernel
def r95 : Rule := ⟨4,144,1,167, fun x => truth95 (x 1) (x 4) (x 9) (x 11)⟩
private theorem truth96 : ∀ (z1 z4 z7 z9 : Bool), gate 1 (z4) (!(z9) && ((z1) || (z7))) = ((z4) || (!(z9) && ((z1) || (z7)))) := by decide +kernel
def r96 : Rule := ⟨4,162,1,164, fun x => truth96 (x 1) (x 4) (x 7) (x 9)⟩
private theorem truth97 : ∀ (z1 z5 : Bool), gate 1 (z5) (z1) = ((z1) || (z5)) := by decide +kernel
def r97 : Rule := ⟨5,1,1,51, fun x => truth97 (x 1) (x 5)⟩
private theorem truth98 : ∀ (z3 z5 : Bool), gate 1 (z5) (z3) = ((z3) || (z5)) := by decide +kernel
def r98 : Rule := ⟨5,3,1,32, fun x => truth98 (x 3) (x 5)⟩
private theorem truth99 : ∀ (z4 z5 : Bool), gate 1 (z5) (z4) = ((z4) || (z5)) := by decide +kernel
def r99 : Rule := ⟨5,4,1,19, fun x => truth99 (x 4) (x 5)⟩
private theorem truth100 : ∀ (z5 z7 : Bool), gate 1 (z5) (z7) = ((z5) || (z7)) := by decide +kernel
def r100 : Rule := ⟨5,7,1,24, fun x => truth100 (x 5) (x 7)⟩
private theorem truth101 : ∀ (z5 z9 : Bool), gate 1 (z5) (z9) = ((z5) || (z9)) := by decide +kernel
def r101 : Rule := ⟨5,9,1,18, fun x => truth101 (x 5) (x 9)⟩
private theorem truth102 : ∀ (z5 z10 : Bool), gate 1 (z5) (z10) = ((z5) || (z10)) := by decide +kernel
def r102 : Rule := ⟨5,10,1,21, fun x => truth102 (x 5) (x 10)⟩
private theorem truth103 : ∀ (z5 z11 : Bool), gate 1 (z5) (z11) = ((z5) || (z11)) := by decide +kernel
def r103 : Rule := ⟨5,11,1,14, fun x => truth103 (x 5) (x 11)⟩
private theorem truth104 : ∀ (z5 z7 z9 : Bool), gate 3 (z5) ((z7) || (z9)) = (!(z5) && ((z7) || (z9))) := by decide +kernel
def r104 : Rule := ⟨5,12,3,78, fun x => truth104 (x 5) (x 7) (x 9)⟩
private theorem truth105 : ∀ (z5 z10 z11 : Bool), gate 3 (z5) ((z10) || (z11)) = (!(z5) && ((z10) || (z11))) := by decide +kernel
def r105 : Rule := ⟨5,15,3,90, fun x => truth105 (x 5) (x 10) (x 11)⟩
private theorem truth106 : ∀ (z3 z5 z10 : Bool), gate 1 (z5) ((z3) || (z10)) = ((z3) || (z5) || (z10)) := by decide +kernel
def r106 : Rule := ⟨5,16,1,88, fun x => truth106 (x 3) (x 5) (x 10)⟩
private theorem truth107 : ∀ (z4 z5 z11 : Bool), gate 1 (z5) ((z4) || (z11)) = ((z4) || (z5) || (z11)) := by decide +kernel
def r107 : Rule := ⟨5,17,1,101, fun x => truth107 (x 4) (x 5) (x 11)⟩
private theorem truth108 : ∀ (z4 z5 z11 : Bool), gate 3 (z5) ((z4) || (z11)) = (!(z5) && ((z4) || (z11))) := by decide +kernel
def r108 : Rule := ⟨5,17,3,148, fun x => truth108 (x 4) (x 5) (x 11)⟩
private theorem truth109 : ∀ (z4 z5 z9 : Bool), gate 1 (z5) ((z4) || (z9)) = ((z4) || (z5) || (z9)) := by decide +kernel
def r109 : Rule := ⟨5,20,1,165, fun x => truth109 (x 4) (x 5) (x 9)⟩
private theorem truth110 : ∀ (z5 z9 z10 : Bool), gate 1 (z5) ((z9) || (z10)) = ((z5) || (z9) || (z10)) := by decide +kernel
def r110 : Rule := ⟨5,22,1,141, fun x => truth110 (x 5) (x 9) (x 10)⟩
private theorem truth111 : ∀ (z4 z5 z7 : Bool), gate 1 (z5) ((z4) || (z7)) = ((z4) || (z5) || (z7)) := by decide +kernel
def r111 : Rule := ⟨5,25,1,65, fun x => truth111 (x 4) (x 5) (x 7)⟩
private theorem truth112 : ∀ (z3 z5 z11 : Bool), gate 1 (z5) ((z3) || (z11)) = ((z3) || (z5) || (z11)) := by decide +kernel
def r112 : Rule := ⟨5,26,1,35, fun x => truth112 (x 3) (x 5) (x 11)⟩
private theorem truth113 : ∀ (z5 z7 z10 : Bool), gate 1 (z5) ((z7) || (z10)) = ((z5) || (z7) || (z10)) := by decide +kernel
def r113 : Rule := ⟨5,27,1,72, fun x => truth113 (x 5) (x 7) (x 10)⟩
private theorem truth114 : ∀ (z5 z7 z10 : Bool), gate 3 (z5) ((z7) || (z10)) = (!(z5) && ((z7) || (z10))) := by decide +kernel
def r114 : Rule := ⟨5,27,3,50, fun x => truth114 (x 5) (x 7) (x 10)⟩
private theorem truth115 : ∀ (z1 z5 z7 z10 : Bool), gate 3 (z5) ((z1) || (z7) || (z10)) = (!(z5) && ((z1) || (z7) || (z10))) := by decide +kernel
def r115 : Rule := ⟨5,29,3,174, fun x => truth115 (x 1) (x 5) (x 7) (x 10)⟩
private theorem truth116 : ∀ (z4 z5 z10 : Bool), gate 1 (z5) ((z4) || (z10)) = ((z4) || (z5) || (z10)) := by decide +kernel
def r116 : Rule := ⟨5,31,1,52, fun x => truth116 (x 4) (x 5) (x 10)⟩
private theorem truth117 : ∀ (z5 z7 z11 : Bool), gate 1 (z5) ((z7) || (z11)) = ((z5) || (z7) || (z11)) := by decide +kernel
def r117 : Rule := ⟨5,33,1,138, fun x => truth117 (x 5) (x 7) (x 11)⟩
private theorem truth118 : ∀ (z1 z5 z10 : Bool), gate 1 (z5) ((z1) || (z10)) = ((z1) || (z5) || (z10)) := by decide +kernel
def r118 : Rule := ⟨5,37,1,53, fun x => truth118 (x 1) (x 5) (x 10)⟩
private theorem truth119 : ∀ (z1 z5 z7 : Bool), gate 1 (z5) ((z1) || (z7)) = ((z1) || (z5) || (z7)) := by decide +kernel
def r119 : Rule := ⟨5,40,1,95, fun x => truth119 (x 1) (x 5) (x 7)⟩
private theorem truth120 : ∀ (z1 z5 z7 : Bool), gate 3 (z5) ((z1) || (z7)) = (!(z5) && ((z1) || (z7))) := by decide +kernel
def r120 : Rule := ⟨5,40,3,151, fun x => truth120 (x 1) (x 5) (x 7)⟩
private theorem truth121 : ∀ (z1 z5 z9 : Bool), gate 1 (z5) ((z1) || (z9)) = ((z1) || (z5) || (z9)) := by decide +kernel
def r121 : Rule := ⟨5,41,1,139, fun x => truth121 (x 1) (x 5) (x 9)⟩
private theorem truth122 : ∀ (z1 z5 z9 : Bool), gate 3 (z5) ((z1) || (z9)) = (!(z5) && ((z1) || (z9))) := by decide +kernel
def r122 : Rule := ⟨5,41,3,143, fun x => truth122 (x 1) (x 5) (x 9)⟩
private theorem truth123 : ∀ (z3 z5 z7 : Bool), gate 1 (z5) ((z3) || (z7)) = ((z3) || (z5) || (z7)) := by decide +kernel
def r123 : Rule := ⟨5,42,1,152, fun x => truth123 (x 3) (x 5) (x 7)⟩
private theorem truth124 : ∀ (z3 z5 z7 : Bool), gate 3 (z5) ((z3) || (z7)) = (!(z5) && ((z3) || (z7))) := by decide +kernel
def r124 : Rule := ⟨5,42,3,147, fun x => truth124 (x 3) (x 5) (x 7)⟩
private theorem truth125 : ∀ (z1 z4 z5 : Bool), gate 1 (z5) ((z1) || (z4)) = ((z1) || (z4) || (z5)) := by decide +kernel
def r125 : Rule := ⟨5,44,1,57, fun x => truth125 (x 1) (x 4) (x 5)⟩
private theorem truth126 : ∀ (z1 z4 z5 : Bool), gate 3 (z5) ((z1) || (z4)) = (!(z5) && ((z1) || (z4))) := by decide +kernel
def r126 : Rule := ⟨5,44,3,59, fun x => truth126 (x 1) (x 4) (x 5)⟩
private theorem truth127 : ∀ (z1 z3 z5 : Bool), gate 1 (z5) ((z1) || (z3)) = ((z1) || (z3) || (z5)) := by decide +kernel
def r127 : Rule := ⟨5,60,1,105, fun x => truth127 (x 1) (x 3) (x 5)⟩
private theorem truth128 : ∀ (z1 z3 z5 : Bool), gate 3 (z5) ((z1) || (z3)) = (!(z5) && ((z1) || (z3))) := by decide +kernel
def r128 : Rule := ⟨5,60,3,111, fun x => truth128 (x 1) (x 3) (x 5)⟩
private theorem truth129 : ∀ (z3 z4 z5 z10 : Bool), gate 1 (z5) (!(z4) && ((z3) || (z10))) = ((z5) || (!(z4) && ((z3) || (z10)))) := by decide +kernel
def r129 : Rule := ⟨5,157,1,168, fun x => truth129 (x 3) (x 4) (x 5) (x 10)⟩
private theorem truth130 : ∀ (z3 z5 z9 z10 : Bool), gate 1 (z5) (!(z9) && ((z3) || (z10))) = ((z5) || (!(z9) && ((z3) || (z10)))) := by decide +kernel
def r130 : Rule := ⟨5,169,1,170, fun x => truth130 (x 3) (x 5) (x 9) (x 10)⟩
private theorem truth131 : ∀ (z1 z5 z6 : Bool), gate 3 (z6) ((z1) || (z5)) = (!(z6) && ((z1) || (z5))) := by decide +kernel
def r131 : Rule := ⟨6,51,3,117, fun x => truth131 (x 1) (x 5) (x 6)⟩
private theorem truth132 : ∀ (z1 z7 : Bool), gate 1 (z7) (z1) = ((z1) || (z7)) := by decide +kernel
def r132 : Rule := ⟨7,1,1,40, fun x => truth132 (x 1) (x 7)⟩
private theorem truth133 : ∀ (z3 z7 : Bool), gate 1 (z7) (z3) = ((z3) || (z7)) := by decide +kernel
def r133 : Rule := ⟨7,3,1,42, fun x => truth133 (x 3) (x 7)⟩
private theorem truth134 : ∀ (z4 z7 : Bool), gate 1 (z7) (z4) = ((z4) || (z7)) := by decide +kernel
def r134 : Rule := ⟨7,4,1,25, fun x => truth134 (x 4) (x 7)⟩
private theorem truth135 : ∀ (z5 z7 : Bool), gate 1 (z7) (z5) = ((z5) || (z7)) := by decide +kernel
def r135 : Rule := ⟨7,5,1,24, fun x => truth135 (x 5) (x 7)⟩
private theorem truth136 : ∀ (z7 z9 : Bool), gate 1 (z7) (z9) = ((z7) || (z9)) := by decide +kernel
def r136 : Rule := ⟨7,9,1,12, fun x => truth136 (x 7) (x 9)⟩
private theorem truth137 : ∀ (z7 z10 : Bool), gate 1 (z7) (z10) = ((z7) || (z10)) := by decide +kernel
def r137 : Rule := ⟨7,10,1,27, fun x => truth137 (x 7) (x 10)⟩
private theorem truth138 : ∀ (z7 z11 : Bool), gate 1 (z7) (z11) = ((z7) || (z11)) := by decide +kernel
def r138 : Rule := ⟨7,11,1,33, fun x => truth138 (x 7) (x 11)⟩
private theorem truth139 : ∀ (z7 z9 z11 : Bool), gate 1 (z7) ((z9) || (z11)) = ((z7) || (z9) || (z11)) := by decide +kernel
def r139 : Rule := ⟨7,13,1,43, fun x => truth139 (x 7) (x 9) (x 11)⟩
private theorem truth140 : ∀ (z5 z7 z11 : Bool), gate 3 (z7) ((z5) || (z11)) = (!(z7) && ((z5) || (z11))) := by decide +kernel
def r140 : Rule := ⟨7,14,3,142, fun x => truth140 (x 5) (x 7) (x 11)⟩
private theorem truth141 : ∀ (z7 z10 z11 : Bool), gate 3 (z7) ((z10) || (z11)) = (!(z7) && ((z10) || (z11))) := by decide +kernel
def r141 : Rule := ⟨7,15,3,39, fun x => truth141 (x 7) (x 10) (x 11)⟩
private theorem truth142 : ∀ (z5 z7 z9 : Bool), gate 1 (z7) ((z5) || (z9)) = ((z5) || (z7) || (z9)) := by decide +kernel
def r142 : Rule := ⟨7,18,1,173, fun x => truth142 (x 5) (x 7) (x 9)⟩
private theorem truth143 : ∀ (z4 z5 z7 : Bool), gate 1 (z7) ((z4) || (z5)) = ((z4) || (z5) || (z7)) := by decide +kernel
def r143 : Rule := ⟨7,19,1,65, fun x => truth143 (x 4) (x 5) (x 7)⟩
private theorem truth144 : ∀ (z4 z5 z7 : Bool), gate 3 (z7) ((z4) || (z5)) = (!(z7) && ((z4) || (z5))) := by decide +kernel
def r144 : Rule := ⟨7,19,3,56, fun x => truth144 (x 4) (x 5) (x 7)⟩
private theorem truth145 : ∀ (z4 z7 z9 : Bool), gate 1 (z7) ((z4) || (z9)) = ((z4) || (z7) || (z9)) := by decide +kernel
def r145 : Rule := ⟨7,20,1,79, fun x => truth145 (x 4) (x 7) (x 9)⟩
private theorem truth146 : ∀ (z7 z9 z10 : Bool), gate 1 (z7) ((z9) || (z10)) = ((z7) || (z9) || (z10)) := by decide +kernel
def r146 : Rule := ⟨7,22,1,76, fun x => truth146 (x 7) (x 9) (x 10)⟩
private theorem truth147 : ∀ (z3 z7 z11 : Bool), gate 1 (z7) ((z3) || (z11)) = ((z3) || (z7) || (z11)) := by decide +kernel
def r147 : Rule := ⟨7,26,1,89, fun x => truth147 (x 3) (x 7) (x 11)⟩
private theorem truth148 : ∀ (z4 z7 z10 : Bool), gate 1 (z7) ((z4) || (z10)) = ((z4) || (z7) || (z10)) := by decide +kernel
def r148 : Rule := ⟨7,31,1,49, fun x => truth148 (x 4) (x 7) (x 10)⟩
private theorem truth149 : ∀ (z1 z7 z10 : Bool), gate 1 (z7) ((z1) || (z10)) = ((z1) || (z7) || (z10)) := by decide +kernel
def r149 : Rule := ⟨7,37,1,29, fun x => truth149 (x 1) (x 7) (x 10)⟩
private theorem truth150 : ∀ (z1 z7 z9 : Bool), gate 3 (z7) ((z1) || (z9)) = (!(z7) && ((z1) || (z9))) := by decide +kernel
def r150 : Rule := ⟨7,41,3,145, fun x => truth150 (x 1) (x 7) (x 9)⟩
private theorem truth151 : ∀ (z1 z4 z7 : Bool), gate 1 (z7) ((z1) || (z4)) = ((z1) || (z4) || (z7)) := by decide +kernel
def r151 : Rule := ⟨7,44,1,54, fun x => truth151 (x 1) (x 4) (x 7)⟩
private theorem truth152 : ∀ (z1 z4 z7 : Bool), gate 3 (z7) ((z1) || (z4)) = (!(z7) && ((z1) || (z4))) := by decide +kernel
def r152 : Rule := ⟨7,44,3,46, fun x => truth152 (x 1) (x 4) (x 7)⟩
private theorem truth153 : ∀ (z3 z4 z7 : Bool), gate 1 (z7) ((z3) || (z4)) = ((z3) || (z4) || (z7)) := by decide +kernel
def r153 : Rule := ⟨7,47,1,150, fun x => truth153 (x 3) (x 4) (x 7)⟩
private theorem truth154 : ∀ (z1 z5 z7 : Bool), gate 1 (z7) ((z1) || (z5)) = ((z1) || (z5) || (z7)) := by decide +kernel
def r154 : Rule := ⟨7,51,1,95, fun x => truth154 (x 1) (x 5) (x 7)⟩
private theorem truth155 : ∀ (z1 z3 z7 : Bool), gate 1 (z7) ((z1) || (z3)) = ((z1) || (z3) || (z7)) := by decide +kernel
def r155 : Rule := ⟨7,60,1,119, fun x => truth155 (x 1) (x 3) (x 7)⟩
private theorem truth156 : ∀ (z1 z3 z7 : Bool), gate 3 (z7) ((z1) || (z3)) = (!(z7) && ((z1) || (z3))) := by decide +kernel
def r156 : Rule := ⟨7,60,3,123, fun x => truth156 (x 1) (x 3) (x 7)⟩
private theorem truth157 : ∀ (z1 z4 z7 z9 : Bool), gate 3 (z7) ((z1) || (z4) || (z9)) = (!(z7) && ((z1) || (z4) || (z9))) := by decide +kernel
def r157 : Rule := ⟨7,87,3,96, fun x => truth157 (x 1) (x 4) (x 7) (x 9)⟩
private theorem truth158 : ∀ (z1 z4 z7 z9 : Bool), gate 1 (z7) (!(z9) && ((z1) || (z4))) = ((z7) || (!(z9) && ((z1) || (z4)))) := by decide +kernel
def r158 : Rule := ⟨7,97,1,98, fun x => truth158 (x 1) (x 4) (x 7) (x 9)⟩
private theorem truth159 : ∀ (z1 z3 z5 z7 : Bool), gate 3 (z7) ((z1) || (z3) || (z5)) = (!(z7) && ((z1) || (z3) || (z5))) := by decide +kernel
def r159 : Rule := ⟨7,105,3,108, fun x => truth159 (x 1) (x 3) (x 5) (x 7)⟩
private theorem truth160 : ∀ (z1 z3 z5 z7 : Bool), gate 1 (z7) (!(z5) && ((z1) || (z3))) = ((z7) || (!(z5) && ((z1) || (z3)))) := by decide +kernel
def r160 : Rule := ⟨7,111,1,113, fun x => truth160 (x 1) (x 3) (x 5) (x 7)⟩
private theorem truth161 : ∀ (z1 z7 z9 z11 : Bool), gate 1 (z7) (!(z11) && ((z1) || (z9))) = ((z7) || (!(z11) && ((z1) || (z9)))) := by decide +kernel
def r161 : Rule := ⟨7,144,1,166, fun x => truth161 (x 1) (x 7) (x 9) (x 11)⟩
private theorem truth162 : ∀ (z1 z5 z7 z10 : Bool), gate 1 (z7) (!(z1) && ((z5) || (z10))) = ((z7) || (!(z1) && ((z5) || (z10)))) := by decide +kernel
def r162 : Rule := ⟨7,155,1,156, fun x => truth162 (x 1) (x 5) (x 7) (x 10)⟩
private theorem truth163 : ∀ (z3 z4 z8 : Bool), gate 3 (z8) ((z3) || (z4)) = (!(z8) && ((z3) || (z4))) := by decide +kernel
def r163 : Rule := ⟨8,47,3,48, fun x => truth163 (x 3) (x 4) (x 8)⟩
private theorem truth164 : ∀ (z1 z9 : Bool), gate 1 (z9) (z1) = ((z1) || (z9)) := by decide +kernel
def r164 : Rule := ⟨9,1,1,41, fun x => truth164 (x 1) (x 9)⟩
private theorem truth165 : ∀ (z3 z9 : Bool), gate 1 (z9) (z3) = ((z3) || (z9)) := by decide +kernel
def r165 : Rule := ⟨9,3,1,38, fun x => truth165 (x 3) (x 9)⟩
private theorem truth166 : ∀ (z4 z9 : Bool), gate 1 (z9) (z4) = ((z4) || (z9)) := by decide +kernel
def r166 : Rule := ⟨9,4,1,20, fun x => truth166 (x 4) (x 9)⟩
private theorem truth167 : ∀ (z5 z9 : Bool), gate 1 (z9) (z5) = ((z5) || (z9)) := by decide +kernel
def r167 : Rule := ⟨9,5,1,18, fun x => truth167 (x 5) (x 9)⟩
private theorem truth168 : ∀ (z7 z9 : Bool), gate 1 (z9) (z7) = ((z7) || (z9)) := by decide +kernel
def r168 : Rule := ⟨9,7,1,12, fun x => truth168 (x 7) (x 9)⟩
private theorem truth169 : ∀ (z9 z10 : Bool), gate 1 (z9) (z10) = ((z9) || (z10)) := by decide +kernel
def r169 : Rule := ⟨9,10,1,22, fun x => truth169 (x 9) (x 10)⟩
private theorem truth170 : ∀ (z9 z11 : Bool), gate 1 (z9) (z11) = ((z9) || (z11)) := by decide +kernel
def r170 : Rule := ⟨9,11,1,13, fun x => truth170 (x 9) (x 11)⟩
private theorem truth171 : ∀ (z3 z9 z10 : Bool), gate 1 (z9) ((z3) || (z10)) = ((z3) || (z9) || (z10)) := by decide +kernel
def r171 : Rule := ⟨9,16,1,137, fun x => truth171 (x 3) (x 9) (x 10)⟩
private theorem truth172 : ∀ (z3 z9 z10 : Bool), gate 3 (z9) ((z3) || (z10)) = (!(z9) && ((z3) || (z10))) := by decide +kernel
def r172 : Rule := ⟨9,16,3,169, fun x => truth172 (x 3) (x 9) (x 10)⟩
private theorem truth173 : ∀ (z4 z5 z9 : Bool), gate 3 (z9) ((z4) || (z5)) = (!(z9) && ((z4) || (z5))) := by decide +kernel
def r173 : Rule := ⟨9,19,3,84, fun x => truth173 (x 4) (x 5) (x 9)⟩
private theorem truth174 : ∀ (z5 z9 z10 : Bool), gate 1 (z9) ((z5) || (z10)) = ((z5) || (z9) || (z10)) := by decide +kernel
def r174 : Rule := ⟨9,21,1,141, fun x => truth174 (x 5) (x 9) (x 10)⟩
private theorem truth175 : ∀ (z5 z9 z10 : Bool), gate 3 (z9) ((z5) || (z10)) = (!(z9) && ((z5) || (z10))) := by decide +kernel
def r175 : Rule := ⟨9,21,3,154, fun x => truth175 (x 5) (x 9) (x 10)⟩
private theorem truth176 : ∀ (z1 z9 z11 : Bool), gate 1 (z9) ((z1) || (z11)) = ((z1) || (z9) || (z11)) := by decide +kernel
def r176 : Rule := ⟨9,23,1,80, fun x => truth176 (x 1) (x 9) (x 11)⟩
private theorem truth177 : ∀ (z5 z7 z9 : Bool), gate 1 (z9) ((z5) || (z7)) = ((z5) || (z7) || (z9)) := by decide +kernel
def r177 : Rule := ⟨9,24,1,173, fun x => truth177 (x 5) (x 7) (x 9)⟩
private theorem truth178 : ∀ (z4 z7 z9 : Bool), gate 1 (z9) ((z4) || (z7)) = ((z4) || (z7) || (z9)) := by decide +kernel
def r178 : Rule := ⟨9,25,1,79, fun x => truth178 (x 4) (x 7) (x 9)⟩
private theorem truth179 : ∀ (z7 z9 z10 : Bool), gate 1 (z9) ((z7) || (z10)) = ((z7) || (z9) || (z10)) := by decide +kernel
def r179 : Rule := ⟨9,27,1,76, fun x => truth179 (x 7) (x 9) (x 10)⟩
private theorem truth180 : ∀ (z4 z9 z10 : Bool), gate 1 (z9) ((z4) || (z10)) = ((z4) || (z9) || (z10)) := by decide +kernel
def r180 : Rule := ⟨9,31,1,149, fun x => truth180 (x 4) (x 9) (x 10)⟩
private theorem truth181 : ∀ (z3 z5 z9 : Bool), gate 3 (z9) ((z3) || (z5)) = (!(z9) && ((z3) || (z5))) := by decide +kernel
def r181 : Rule := ⟨9,32,3,62, fun x => truth181 (x 3) (x 5) (x 9)⟩
private theorem truth182 : ∀ (z7 z9 z11 : Bool), gate 1 (z9) ((z7) || (z11)) = ((z7) || (z9) || (z11)) := by decide +kernel
def r182 : Rule := ⟨9,33,1,43, fun x => truth182 (x 7) (x 9) (x 11)⟩
private theorem truth183 : ∀ (z1 z9 z10 : Bool), gate 1 (z9) ((z1) || (z10)) = ((z1) || (z9) || (z10)) := by decide +kernel
def r183 : Rule := ⟨9,37,1,136, fun x => truth183 (x 1) (x 9) (x 10)⟩
private theorem truth184 : ∀ (z1 z7 z9 : Bool), gate 1 (z9) ((z1) || (z7)) = ((z1) || (z7) || (z9)) := by decide +kernel
def r184 : Rule := ⟨9,40,1,63, fun x => truth184 (x 1) (x 7) (x 9)⟩
private theorem truth185 : ∀ (z1 z7 z9 : Bool), gate 3 (z9) ((z1) || (z7)) = (!(z9) && ((z1) || (z7))) := by decide +kernel
def r185 : Rule := ⟨9,40,3,162, fun x => truth185 (x 1) (x 7) (x 9)⟩
private theorem truth186 : ∀ (z1 z4 z9 : Bool), gate 1 (z9) ((z1) || (z4)) = ((z1) || (z4) || (z9)) := by decide +kernel
def r186 : Rule := ⟨9,44,1,87, fun x => truth186 (x 1) (x 4) (x 9)⟩
private theorem truth187 : ∀ (z1 z4 z9 : Bool), gate 3 (z9) ((z1) || (z4)) = (!(z9) && ((z1) || (z4))) := by decide +kernel
def r187 : Rule := ⟨9,44,3,97, fun x => truth187 (x 1) (x 4) (x 9)⟩
private theorem truth188 : ∀ (z1 z5 z9 : Bool), gate 1 (z9) ((z1) || (z5)) = ((z1) || (z5) || (z9)) := by decide +kernel
def r188 : Rule := ⟨9,51,1,139, fun x => truth188 (x 1) (x 5) (x 9)⟩
private theorem truth189 : ∀ (z4 z5 z9 z10 : Bool), gate 3 (z9) ((z4) || (z5) || (z10)) = (!(z9) && ((z4) || (z5) || (z10))) := by decide +kernel
def r189 : Rule := ⟨9,52,3,128, fun x => truth189 (x 4) (x 5) (x 9) (x 10)⟩
private theorem truth190 : ∀ (z4 z5 z9 z10 : Bool), gate 1 (z9) (!(z10) && ((z4) || (z5))) = ((z9) || (!(z10) && ((z4) || (z5)))) := by decide +kernel
def r190 : Rule := ⟨9,55,1,132, fun x => truth190 (x 4) (x 5) (x 9) (x 10)⟩
private theorem truth191 : ∀ (z1 z3 z9 : Bool), gate 1 (z9) ((z1) || (z3)) = ((z1) || (z3) || (z9)) := by decide +kernel
def r191 : Rule := ⟨9,60,1,71, fun x => truth191 (x 1) (x 3) (x 9)⟩
private theorem truth192 : ∀ (z1 z3 z9 : Bool), gate 3 (z9) ((z1) || (z3)) = (!(z9) && ((z1) || (z3))) := by decide +kernel
def r192 : Rule := ⟨9,60,3,68, fun x => truth192 (x 1) (x 3) (x 9)⟩
private theorem truth193 : ∀ (z1 z3 z5 z9 : Bool), gate 3 (z9) ((z1) || (z3) || (z5)) = (!(z9) && ((z1) || (z3) || (z5))) := by decide +kernel
def r193 : Rule := ⟨9,105,3,109, fun x => truth193 (x 1) (x 3) (x 5) (x 9)⟩
private theorem truth194 : ∀ (z1 z3 z7 z9 : Bool), gate 3 (z9) ((z1) || (z3) || (z7)) = (!(z9) && ((z1) || (z3) || (z7))) := by decide +kernel
def r194 : Rule := ⟨9,119,3,121, fun x => truth194 (x 1) (x 3) (x 7) (x 9)⟩
private theorem truth195 : ∀ (z1 z3 z7 z9 : Bool), gate 1 (z9) (!(z7) && ((z1) || (z3))) = ((z9) || (!(z7) && ((z1) || (z3)))) := by decide +kernel
def r195 : Rule := ⟨9,123,1,125, fun x => truth195 (x 1) (x 3) (x 7) (x 9)⟩
private theorem truth196 : ∀ (z3 z7 z9 z10 : Bool), gate 1 (z9) (!(z10) && ((z3) || (z7))) = ((z9) || (!(z10) && ((z3) || (z7)))) := by decide +kernel
def r196 : Rule := ⟨9,160,1,161, fun x => truth196 (x 3) (x 7) (x 9) (x 10)⟩
private theorem truth197 : ∀ (z3 z4 z7 z9 : Bool), gate 1 (z9) (!(z4) && ((z3) || (z7))) = ((z9) || (!(z4) && ((z3) || (z7)))) := by decide +kernel
def r197 : Rule := ⟨9,171,1,172, fun x => truth197 (x 3) (x 4) (x 7) (x 9)⟩
private theorem truth198 : ∀ (z1 z10 : Bool), gate 1 (z10) (z1) = ((z1) || (z10)) := by decide +kernel
def r198 : Rule := ⟨10,1,1,37, fun x => truth198 (x 1) (x 10)⟩
private theorem truth199 : ∀ (z3 z10 : Bool), gate 1 (z10) (z3) = ((z3) || (z10)) := by decide +kernel
def r199 : Rule := ⟨10,3,1,16, fun x => truth199 (x 3) (x 10)⟩
private theorem truth200 : ∀ (z4 z10 : Bool), gate 1 (z10) (z4) = ((z4) || (z10)) := by decide +kernel
def r200 : Rule := ⟨10,4,1,31, fun x => truth200 (x 4) (x 10)⟩
private theorem truth201 : ∀ (z5 z10 : Bool), gate 1 (z10) (z5) = ((z5) || (z10)) := by decide +kernel
def r201 : Rule := ⟨10,5,1,21, fun x => truth201 (x 5) (x 10)⟩
private theorem truth202 : ∀ (z7 z10 : Bool), gate 1 (z10) (z7) = ((z7) || (z10)) := by decide +kernel
def r202 : Rule := ⟨10,7,1,27, fun x => truth202 (x 7) (x 10)⟩
private theorem truth203 : ∀ (z9 z10 : Bool), gate 1 (z10) (z9) = ((z9) || (z10)) := by decide +kernel
def r203 : Rule := ⟨10,9,1,22, fun x => truth203 (x 9) (x 10)⟩
private theorem truth204 : ∀ (z10 z11 : Bool), gate 1 (z10) (z11) = ((z10) || (z11)) := by decide +kernel
def r204 : Rule := ⟨10,11,1,15, fun x => truth204 (x 10) (x 11)⟩
private theorem truth205 : ∀ (z7 z9 z10 : Bool), gate 1 (z10) ((z7) || (z9)) = ((z7) || (z9) || (z10)) := by decide +kernel
def r205 : Rule := ⟨10,12,1,76, fun x => truth205 (x 7) (x 9) (x 10)⟩
private theorem truth206 : ∀ (z4 z10 z11 : Bool), gate 1 (z10) ((z4) || (z11)) = ((z4) || (z10) || (z11)) := by decide +kernel
def r206 : Rule := ⟨10,17,1,73, fun x => truth206 (x 4) (x 10) (x 11)⟩
private theorem truth207 : ∀ (z5 z9 z10 : Bool), gate 1 (z10) ((z5) || (z9)) = ((z5) || (z9) || (z10)) := by decide +kernel
def r207 : Rule := ⟨10,18,1,141, fun x => truth207 (x 5) (x 9) (x 10)⟩
private theorem truth208 : ∀ (z4 z5 z10 : Bool), gate 1 (z10) ((z4) || (z5)) = ((z4) || (z5) || (z10)) := by decide +kernel
def r208 : Rule := ⟨10,19,1,52, fun x => truth208 (x 4) (x 5) (x 10)⟩
private theorem truth209 : ∀ (z4 z5 z10 : Bool), gate 3 (z10) ((z4) || (z5)) = (!(z10) && ((z4) || (z5))) := by decide +kernel
def r209 : Rule := ⟨10,19,3,55, fun x => truth209 (x 4) (x 5) (x 10)⟩
private theorem truth210 : ∀ (z4 z9 z10 : Bool), gate 1 (z10) ((z4) || (z9)) = ((z4) || (z9) || (z10)) := by decide +kernel
def r210 : Rule := ⟨10,20,1,149, fun x => truth210 (x 4) (x 9) (x 10)⟩
private theorem truth211 : ∀ (z4 z7 z10 : Bool), gate 1 (z10) ((z4) || (z7)) = ((z4) || (z7) || (z10)) := by decide +kernel
def r211 : Rule := ⟨10,25,1,49, fun x => truth211 (x 4) (x 7) (x 10)⟩
private theorem truth212 : ∀ (z3 z10 z11 : Bool), gate 1 (z10) ((z3) || (z11)) = ((z3) || (z10) || (z11)) := by decide +kernel
def r212 : Rule := ⟨10,26,1,69, fun x => truth212 (x 3) (x 10) (x 11)⟩
private theorem truth213 : ∀ (z3 z5 z10 : Bool), gate 1 (z10) ((z3) || (z5)) = ((z3) || (z5) || (z10)) := by decide +kernel
def r213 : Rule := ⟨10,32,1,88, fun x => truth213 (x 3) (x 5) (x 10)⟩
private theorem truth214 : ∀ (z3 z5 z10 : Bool), gate 3 (z10) ((z3) || (z5)) = (!(z10) && ((z3) || (z5))) := by decide +kernel
def r214 : Rule := ⟨10,32,3,91, fun x => truth214 (x 3) (x 5) (x 10)⟩
private theorem truth215 : ∀ (z3 z9 z10 : Bool), gate 1 (z10) ((z3) || (z9)) = ((z3) || (z9) || (z10)) := by decide +kernel
def r215 : Rule := ⟨10,38,1,137, fun x => truth215 (x 3) (x 9) (x 10)⟩
private theorem truth216 : ∀ (z1 z7 z10 : Bool), gate 1 (z10) ((z1) || (z7)) = ((z1) || (z7) || (z10)) := by decide +kernel
def r216 : Rule := ⟨10,40,1,29, fun x => truth216 (x 1) (x 7) (x 10)⟩
private theorem truth217 : ∀ (z1 z9 z10 : Bool), gate 1 (z10) ((z1) || (z9)) = ((z1) || (z9) || (z10)) := by decide +kernel
def r217 : Rule := ⟨10,41,1,136, fun x => truth217 (x 1) (x 9) (x 10)⟩
private theorem truth218 : ∀ (z1 z9 z10 : Bool), gate 3 (z10) ((z1) || (z9)) = (!(z10) && ((z1) || (z9))) := by decide +kernel
def r218 : Rule := ⟨10,41,3,146, fun x => truth218 (x 1) (x 9) (x 10)⟩
private theorem truth219 : ∀ (z3 z7 z10 : Bool), gate 3 (z10) ((z3) || (z7)) = (!(z10) && ((z3) || (z7))) := by decide +kernel
def r219 : Rule := ⟨10,42,3,160, fun x => truth219 (x 3) (x 7) (x 10)⟩
private theorem truth220 : ∀ (z1 z4 z10 : Bool), gate 1 (z10) ((z1) || (z4)) = ((z1) || (z4) || (z10)) := by decide +kernel
def r220 : Rule := ⟨10,44,1,34, fun x => truth220 (x 1) (x 4) (x 10)⟩
private theorem truth221 : ∀ (z1 z4 z10 : Bool), gate 3 (z10) ((z1) || (z4)) = (!(z10) && ((z1) || (z4))) := by decide +kernel
def r221 : Rule := ⟨10,44,3,45, fun x => truth221 (x 1) (x 4) (x 10)⟩
private theorem truth222 : ∀ (z3 z4 z10 : Bool), gate 1 (z10) ((z3) || (z4)) = ((z3) || (z4) || (z10)) := by decide +kernel
def r222 : Rule := ⟨10,47,1,93, fun x => truth222 (x 3) (x 4) (x 10)⟩
private theorem truth223 : ∀ (z1 z5 z10 : Bool), gate 1 (z10) ((z1) || (z5)) = ((z1) || (z5) || (z10)) := by decide +kernel
def r223 : Rule := ⟨10,51,1,53, fun x => truth223 (x 1) (x 5) (x 10)⟩
private theorem truth224 : ∀ (z1 z3 z10 : Bool), gate 1 (z10) ((z1) || (z3)) = ((z1) || (z3) || (z10)) := by decide +kernel
def r224 : Rule := ⟨10,60,1,82, fun x => truth224 (x 1) (x 3) (x 10)⟩
private theorem truth225 : ∀ (z1 z3 z10 : Bool), gate 3 (z10) ((z1) || (z3)) = (!(z10) && ((z1) || (z3))) := by decide +kernel
def r225 : Rule := ⟨10,60,3,116, fun x => truth225 (x 1) (x 3) (x 10)⟩
private theorem truth226 : ∀ (z1 z7 z9 z10 : Bool), gate 3 (z10) ((z1) || (z7) || (z9)) = (!(z10) && ((z1) || (z7) || (z9))) := by decide +kernel
def r226 : Rule := ⟨10,63,3,118, fun x => truth226 (x 1) (x 7) (x 9) (x 10)⟩
private theorem truth227 : ∀ (z4 z5 z9 z10 : Bool), gate 1 (z10) (!(z9) && ((z4) || (z5))) = ((z10) || (!(z9) && ((z4) || (z5)))) := by decide +kernel
def r227 : Rule := ⟨10,84,1,85, fun x => truth227 (x 4) (x 5) (x 9) (x 10)⟩
private theorem truth228 : ∀ (z4 z7 z9 z10 : Bool), gate 1 (z10) (!(z4) && ((z7) || (z9))) = ((z10) || (!(z4) && ((z7) || (z9)))) := by decide +kernel
def r228 : Rule := ⟨10,99,1,100, fun x => truth228 (x 4) (x 7) (x 9) (x 10)⟩
private theorem truth229 : ∀ (z1 z3 z5 z10 : Bool), gate 1 (z10) (!(z5) && ((z1) || (z3))) = ((z10) || (!(z5) && ((z1) || (z3)))) := by decide +kernel
def r229 : Rule := ⟨10,111,1,115, fun x => truth229 (x 1) (x 3) (x 5) (x 10)⟩
private theorem truth230 : ∀ (z1 z3 z7 z10 : Bool), gate 3 (z10) ((z1) || (z3) || (z7)) = (!(z10) && ((z1) || (z3) || (z7))) := by decide +kernel
def r230 : Rule := ⟨10,119,3,159, fun x => truth230 (x 1) (x 3) (x 7) (x 10)⟩
private theorem truth231 : ∀ (z1 z11 : Bool), gate 1 (z11) (z1) = ((z1) || (z11)) := by decide +kernel
def r231 : Rule := ⟨11,1,1,23, fun x => truth231 (x 1) (x 11)⟩
private theorem truth232 : ∀ (z3 z11 : Bool), gate 1 (z11) (z3) = ((z3) || (z11)) := by decide +kernel
def r232 : Rule := ⟨11,3,1,26, fun x => truth232 (x 3) (x 11)⟩
private theorem truth233 : ∀ (z4 z11 : Bool), gate 1 (z11) (z4) = ((z4) || (z11)) := by decide +kernel
def r233 : Rule := ⟨11,4,1,17, fun x => truth233 (x 4) (x 11)⟩
private theorem truth234 : ∀ (z5 z11 : Bool), gate 1 (z11) (z5) = ((z5) || (z11)) := by decide +kernel
def r234 : Rule := ⟨11,5,1,14, fun x => truth234 (x 5) (x 11)⟩
private theorem truth235 : ∀ (z7 z11 : Bool), gate 1 (z11) (z7) = ((z7) || (z11)) := by decide +kernel
def r235 : Rule := ⟨11,7,1,33, fun x => truth235 (x 7) (x 11)⟩
private theorem truth236 : ∀ (z9 z11 : Bool), gate 1 (z11) (z9) = ((z9) || (z11)) := by decide +kernel
def r236 : Rule := ⟨11,9,1,13, fun x => truth236 (x 9) (x 11)⟩
private theorem truth237 : ∀ (z10 z11 : Bool), gate 1 (z11) (z10) = ((z10) || (z11)) := by decide +kernel
def r237 : Rule := ⟨11,10,1,15, fun x => truth237 (x 10) (x 11)⟩
private theorem truth238 : ∀ (z7 z9 z11 : Bool), gate 1 (z11) ((z7) || (z9)) = ((z7) || (z9) || (z11)) := by decide +kernel
def r238 : Rule := ⟨11,12,1,43, fun x => truth238 (x 7) (x 9) (x 11)⟩
private theorem truth239 : ∀ (z7 z9 z11 : Bool), gate 3 (z11) ((z7) || (z9)) = (!(z11) && ((z7) || (z9))) := by decide +kernel
def r239 : Rule := ⟨11,12,3,114, fun x => truth239 (x 7) (x 9) (x 11)⟩
private theorem truth240 : ∀ (z4 z5 z11 : Bool), gate 1 (z11) ((z4) || (z5)) = ((z4) || (z5) || (z11)) := by decide +kernel
def r240 : Rule := ⟨11,19,1,101, fun x => truth240 (x 4) (x 5) (x 11)⟩
private theorem truth241 : ∀ (z4 z10 z11 : Bool), gate 1 (z11) ((z4) || (z10)) = ((z4) || (z10) || (z11)) := by decide +kernel
def r241 : Rule := ⟨11,31,1,73, fun x => truth241 (x 4) (x 10) (x 11)⟩
private theorem truth242 : ∀ (z3 z5 z11 : Bool), gate 1 (z11) ((z3) || (z5)) = ((z3) || (z5) || (z11)) := by decide +kernel
def r242 : Rule := ⟨11,32,1,35, fun x => truth242 (x 3) (x 5) (x 11)⟩
private theorem truth243 : ∀ (z1 z10 z11 : Bool), gate 1 (z11) ((z1) || (z10)) = ((z1) || (z10) || (z11)) := by decide +kernel
def r243 : Rule := ⟨11,37,1,64, fun x => truth243 (x 1) (x 10) (x 11)⟩
private theorem truth244 : ∀ (z1 z9 z11 : Bool), gate 1 (z11) ((z1) || (z9)) = ((z1) || (z9) || (z11)) := by decide +kernel
def r244 : Rule := ⟨11,41,1,80, fun x => truth244 (x 1) (x 9) (x 11)⟩
private theorem truth245 : ∀ (z1 z9 z11 : Bool), gate 3 (z11) ((z1) || (z9)) = (!(z11) && ((z1) || (z9))) := by decide +kernel
def r245 : Rule := ⟨11,41,3,144, fun x => truth245 (x 1) (x 9) (x 11)⟩
private theorem truth246 : ∀ (z3 z7 z11 : Bool), gate 1 (z11) ((z3) || (z7)) = ((z3) || (z7) || (z11)) := by decide +kernel
def r246 : Rule := ⟨11,42,1,89, fun x => truth246 (x 3) (x 7) (x 11)⟩
private theorem truth247 : ∀ (z1 z4 z11 : Bool), gate 3 (z11) ((z1) || (z4)) = (!(z11) && ((z1) || (z4))) := by decide +kernel
def r247 : Rule := ⟨11,44,3,94, fun x => truth247 (x 1) (x 4) (x 11)⟩
private theorem truth248 : ∀ (z4 z5 z10 z11 : Bool), gate 3 (z11) ((z4) || (z5) || (z10)) = (!(z11) && ((z4) || (z5) || (z10))) := by decide +kernel
def r248 : Rule := ⟨11,52,3,127, fun x => truth248 (x 4) (x 5) (x 10) (x 11)⟩
private theorem truth249 : ∀ (z4 z5 z10 z11 : Bool), gate 1 (z11) (!(z10) && ((z4) || (z5))) = ((z11) || (!(z10) && ((z4) || (z5)))) := by decide +kernel
def r249 : Rule := ⟨11,55,1,131, fun x => truth249 (x 4) (x 5) (x 10) (x 11)⟩
private theorem truth250 : ∀ (z4 z5 z7 z11 : Bool), gate 1 (z11) (!(z7) && ((z4) || (z5))) = ((z11) || (!(z7) && ((z4) || (z5)))) := by decide +kernel
def r250 : Rule := ⟨11,56,1,134, fun x => truth250 (x 4) (x 5) (x 7) (x 11)⟩
private theorem truth251 : ∀ (z1 z3 z11 : Bool), gate 1 (z11) ((z1) || (z3)) = ((z1) || (z3) || (z11)) := by decide +kernel
def r251 : Rule := ⟨11,60,1,66, fun x => truth251 (x 1) (x 3) (x 11)⟩
private theorem truth252 : ∀ (z1 z3 z11 : Bool), gate 3 (z11) ((z1) || (z3)) = (!(z11) && ((z1) || (z3))) := by decide +kernel
def r252 : Rule := ⟨11,60,3,61, fun x => truth252 (x 1) (x 3) (x 11)⟩
private theorem truth253 : ∀ (z7 z9 z10 z11 : Bool), gate 1 (z11) ((z7) || (z9) || (z10)) = ((z7) || (z9) || (z10) || (z11)) := by decide +kernel
def r253 : Rule := ⟨11,76,1,75, fun x => truth253 (x 7) (x 9) (x 10) (x 11)⟩
private theorem truth254 : ∀ (z7 z9 z10 z11 : Bool), gate 3 (z11) ((z7) || (z9) || (z10)) = (!(z11) && ((z7) || (z9) || (z10))) := by decide +kernel
def r254 : Rule := ⟨11,76,3,102, fun x => truth254 (x 7) (x 9) (x 10) (x 11)⟩
private theorem truth255 : ∀ (z1 z7 z9 z10 z11 : Bool), gate 1 (z11) (!(z1) && ((z7) || (z9) || (z10))) = ((z11) || (!(z1) && ((z7) || (z9) || (z10)))) := by decide +kernel
def r255 : Rule := ⟨11,103,1,104, fun x => truth255 (x 1) (x 7) (x 9) (x 10) (x 11)⟩
private theorem truth256 : ∀ (z1 z3 z7 z11 : Bool), gate 3 (z11) ((z1) || (z3) || (z7)) = (!(z11) && ((z1) || (z3) || (z7))) := by decide +kernel
def r256 : Rule := ⟨11,119,3,122, fun x => truth256 (x 1) (x 3) (x 7) (x 11)⟩
private theorem truth257 : ∀ (z7 z9 z10 z11 : Bool), gate 1 ((z7) || (z9)) ((z10) || (z11)) = ((z7) || (z9) || (z10) || (z11)) := by decide +kernel
def r257 : Rule := ⟨12,15,1,75, fun x => truth257 (x 7) (x 9) (x 10) (x 11)⟩
private theorem truth258 : ∀ (z7 z9 z10 z11 : Bool), gate 1 ((z7) || (z11)) ((z9) || (z10)) = ((z7) || (z9) || (z10) || (z11)) := by decide +kernel
def r258 : Rule := ⟨33,22,1,75, fun x => truth258 (x 7) (x 9) (x 10) (x 11)⟩
def ruleBlock0 : Array Rule := #[r0,r1,r2,r3,r4,r5,r6,r7]
def ruleBlock1 : Array Rule := #[r8,r9,r10,r11,r12,r13,r14,r15]
def ruleBlock2 : Array Rule := #[r16,r17,r18,r19,r20,r21,r22,r23]
def ruleBlock3 : Array Rule := #[r24,r25,r26,r27,r28,r29,r30,r31]
def ruleBlock4 : Array Rule := #[r32,r33,r34,r35,r36,r37,r38,r39]
def ruleBlock5 : Array Rule := #[r40,r41,r42,r43,r44,r45,r46,r47]
def ruleBlock6 : Array Rule := #[r48,r49,r50,r51,r52,r53,r54,r55]
def ruleBlock7 : Array Rule := #[r56,r57,r58,r59,r60,r61,r62,r63]
def ruleBlock8 : Array Rule := #[r64,r65,r66,r67,r68,r69,r70,r71]
def ruleBlock9 : Array Rule := #[r72,r73,r74,r75,r76,r77,r78,r79]
def ruleBlock10 : Array Rule := #[r80,r81,r82,r83,r84,r85,r86,r87]
def ruleBlock11 : Array Rule := #[r88,r89,r90,r91,r92,r93,r94,r95]
def ruleBlock12 : Array Rule := #[r96,r97,r98,r99,r100,r101,r102,r103]
def ruleBlock13 : Array Rule := #[r104,r105,r106,r107,r108,r109,r110,r111]
def ruleBlock14 : Array Rule := #[r112,r113,r114,r115,r116,r117,r118,r119]
def ruleBlock15 : Array Rule := #[r120,r121,r122,r123,r124,r125,r126,r127]
def ruleBlock16 : Array Rule := #[r128,r129,r130,r131,r132,r133,r134,r135]
def ruleBlock17 : Array Rule := #[r136,r137,r138,r139,r140,r141,r142,r143]
def ruleBlock18 : Array Rule := #[r144,r145,r146,r147,r148,r149,r150,r151]
def ruleBlock19 : Array Rule := #[r152,r153,r154,r155,r156,r157,r158,r159]
def ruleBlock20 : Array Rule := #[r160,r161,r162,r163,r164,r165,r166,r167]
def ruleBlock21 : Array Rule := #[r168,r169,r170,r171,r172,r173,r174,r175]
def ruleBlock22 : Array Rule := #[r176,r177,r178,r179,r180,r181,r182,r183]
def ruleBlock23 : Array Rule := #[r184,r185,r186,r187,r188,r189,r190,r191]
def ruleBlock24 : Array Rule := #[r192,r193,r194,r195,r196,r197,r198,r199]
def ruleBlock25 : Array Rule := #[r200,r201,r202,r203,r204,r205,r206,r207]
def ruleBlock26 : Array Rule := #[r208,r209,r210,r211,r212,r213,r214,r215]
def ruleBlock27 : Array Rule := #[r216,r217,r218,r219,r220,r221,r222,r223]
def ruleBlock28 : Array Rule := #[r224,r225,r226,r227,r228,r229,r230,r231]
def ruleBlock29 : Array Rule := #[r232,r233,r234,r235,r236,r237,r238,r239]
def ruleBlock30 : Array Rule := #[r240,r241,r242,r243,r244,r245,r246,r247]
def ruleBlock31 : Array Rule := #[r248,r249,r250,r251,r252,r253,r254,r255]
def ruleBlock32 : Array Rule := #[r256,r257,r258]
def ruleBlock : Nat → Array Rule
 | 0 => ruleBlock0
 | 1 => ruleBlock1
 | 2 => ruleBlock2
 | 3 => ruleBlock3
 | 4 => ruleBlock4
 | 5 => ruleBlock5
 | 6 => ruleBlock6
 | 7 => ruleBlock7
 | 8 => ruleBlock8
 | 9 => ruleBlock9
 | 10 => ruleBlock10
 | 11 => ruleBlock11
 | 12 => ruleBlock12
 | 13 => ruleBlock13
 | 14 => ruleBlock14
 | 15 => ruleBlock15
 | 16 => ruleBlock16
 | 17 => ruleBlock17
 | 18 => ruleBlock18
 | 19 => ruleBlock19
 | 20 => ruleBlock20
 | 21 => ruleBlock21
 | 22 => ruleBlock22
 | 23 => ruleBlock23
 | 24 => ruleBlock24
 | 25 => ruleBlock25
 | 26 => ruleBlock26
 | 27 => ruleBlock27
 | 28 => ruleBlock28
 | 29 => ruleBlock29
 | 30 => ruleBlock30
 | 31 => ruleBlock31
 | 32 => ruleBlock32
 | _ => #[]
def rule (i : Nat) := (ruleBlock (i/8))[i%8]?.getD r0
def left (e : Nat) := e % 32
def right (e : Nat) := (e / 32) % 32
def op (e : Nat) := (e / 1024) % 4
def row (e : Nat) := rule (e / 4096)
def valid (B : List Nat) (e : Nat) : Bool :=
  decide (left e < B.length ∧ right e < B.length) &&
    (B.getD (left e) 0 == (row e).a) && (B.getD (right e) 0 == (row e).b) &&
    (op e == (row e).d)
def ids (B : List Nat) : List Nat → List Nat
  | [] => B
  | e::t => ids (B ++ [(row e).h]) t
def ok (B : List Nat) : List Nat → Bool
  | [] => true
  | e::t => valid B e && ok (B ++ [(row e).h]) t
def physical (x : Board) (B : List Bool) : List Nat → List Bool
  | [] => B
  | e::t => physical x
      (B ++ [gate (op e) (B.getD (left e) (word 0 x)) (B.getD (right e) (word 0 x))]) t

theorem getWord (B : List Nat) (x : Board) (j : Nat) :
    (B.map (fun v => word v x)).getD j (word 0 x) = word (B.getD j 0) x := by
  induction B generalizing j with
  | nil => simp [List.getD_eq_getElem?_getD]
  | cons a B ih => cases j with
    | zero => rfl
    | succ j => exact ih j

theorem physical_ok (x : Board) (B : List Nat) (t : List Nat) (h : ok B t = true) :
    physical x (B.map (fun v => word v x)) t = (ids B t).map (fun v => word v x) := by
  induction t generalizing B with
  | nil => rfl
  | cons e t ih =>
    simp only [ok,Bool.and_eq_true] at h
    have v := h.1
    simp only [valid,Bool.and_eq_true,beq_iff_eq] at v
    rcases v with ⟨⟨⟨_,ha⟩,hb⟩,hd⟩
    simp only [physical,ids,getWord,ha,hb,hd,(row e).law]
    simpa only [List.map_append,List.map_cons,List.map_nil] using ih (B ++ [(row e).h]) h.2

def select {α : Type} (mask : Nat) : List α → List α
  | [] => []
  | a::t => if mask.testBit 0 then a :: select (mask/2) t else select (mask/2) t
theorem select_map {α β : Type} (f : α → β) (mask : Nat) (a : List α) :
    select mask (a.map f) = (select mask a).map f := by
  induction a generalizing mask with
  | nil => rfl
  | cons a t ih =>
    by_cases h : mask.testBit 0 <;> simp [select,h,ih]

structure Call where
  dest : Nat
  perm : Nat
  live : Nat
  ops : List Nat
def perms : Array (List Nat) := #[[0,3,2,1,5,4,8,7,6,10,9,11],[0,4,2,5,1,3,8,11,6,9,10,7],[0,5,2,4,3,1,6,11,8,10,9,7],[2,1,0,4,3,5,6,9,8,7,11,10],[2,3,0,5,1,4,8,10,6,7,11,9],[2,4,0,1,5,3,8,9,6,11,7,10],[2,5,0,3,4,1,6,10,8,11,7,9],[6,7,8,9,10,11,0,1,2,3,4,5],[6,9,8,7,11,10,2,1,0,4,3,5],[6,10,8,11,7,9,2,5,0,3,4,1],[6,11,8,10,9,7,0,5,2,4,3,1],[8,7,6,10,9,11,0,3,2,1,5,4],[8,9,6,11,7,10,2,4,0,1,5,3],[8,10,6,7,11,9,2,3,0,5,1,4],[8,11,6,9,10,7,0,4,2,5,1,3],[0,1,2,3,4,5,6,7,8,9,10,11]]
def bankBlock0 : Array (List Nat) := #[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 15, 16, 17],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17, 18],[0, 1, 2, 3, 6, 7, 8, 11, 19, 20, 21, 22],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 23]]
def bankBlock1 : Array (List Nat) := #[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 15, 16, 23],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 23, 24],[0, 1, 2, 3, 6, 8, 9, 11, 19, 21, 25, 26, 27],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 18, 23],[0, 1, 2, 3, 6, 8, 9, 11, 19, 21, 25, 27],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 17],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 21, 26, 27],[0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 15, 16, 18]]
def bankBlock2 : Array (List Nat) := #[[0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 15, 16, 20],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 28],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 29],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 30],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 31],[0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 13, 19, 21, 26],[0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 14, 31, 32, 33],[0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 13, 14, 31, 32]]
def bankBlock3 : Array (List Nat) := #[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 34],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 31, 35],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 31, 36],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 37],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17, 38, 39],[0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 13, 19, 21, 38],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 16],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 25]]
def bankBlock4 : Array (List Nat) := #[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 40],[0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 13, 19, 21, 41],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 42],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 43],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17, 39],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 44],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 45],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 46]]
def bankBlock5 : Array (List Nat) := #[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 47],[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 13, 14, 48],[0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 14, 32, 33],[0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 13, 14, 32],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 35],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 36],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 26],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 23]]
def bankBlock6 : Array (List Nat) := #[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 26, 27, 31],[0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 15, 18, 37],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 26, 49],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 26, 28],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 23, 47],[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 15, 23, 48],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 26, 50],[0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 15, 18, 32]]
def bankBlock7 : Array (List Nat) := #[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 26, 29],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 26, 30],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 26, 31],[0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 13, 19, 24, 26],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 26, 31, 51],[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 15, 18, 23, 48],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 26, 52],[0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 18, 23, 32]]
def bankBlock8 : Array (List Nat) := #[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 26, 34],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 21, 26],[0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 17, 18, 32, 33],[0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 17, 18, 32],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 26, 53],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 26, 37],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 24, 26, 37],[0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 13, 19, 24, 38]]
def bankBlock9 : Array (List Nat) := #[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 25, 26],[0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 15, 19, 23, 24],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 25, 26, 51],[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 15, 23, 24, 48],[0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 18, 32, 37],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 26, 54],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 24, 26],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 26, 40]]
def bankBlock10 : Array (List Nat) := #[[0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 19, 22, 24, 41],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 19, 26],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 26, 55],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 26, 56],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 26, 57],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 26, 58],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 26, 44],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 26, 45]]
def bankBlock11 : Array (List Nat) := #[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 26, 46],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 26, 59],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 26, 51],[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 15, 23, 48],[0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 18, 32],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 60],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 51]]
def bankBlock12 : Array (List Nat) := #[[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 27, 48],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 19, 33, 61],[0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 22, 45, 62],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 63],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 64],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 65, 66],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 61, 65],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 67]]
def bankBlock13 : Array (List Nat) := #[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 47, 67],[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 48, 67],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 56, 68],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 56, 61],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 47],[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 15, 48],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 69],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 70]]
def bankBlock14 : Array (List Nat) := #[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 55, 71],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 55, 68],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 69],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 26, 72],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 74],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 56, 71],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 75],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 75]]
def bankBlock15 : Array (List Nat) := #[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 23],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 26, 37],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 23],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 21, 23],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 23, 76],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 26, 76],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 26, 77],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 26, 58]]
def bankBlock16 : Array (List Nat) := #[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 23, 47],[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 23, 48],[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 23, 48, 78],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 22, 26, 56],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 32, 37],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 23, 79],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 26, 52],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 65, 80]]
def bankBlock17 : Array (List Nat) := #[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 26, 55],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 65, 81],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 82],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 56, 80],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 23, 32],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 23, 83],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 26, 84],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 26, 85]]
def bankBlock18 : Array (List Nat) := #[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 66],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 26, 65],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 65, 86],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 26, 65],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 26, 56],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16]]
def bankBlock19 : Array (List Nat) := #[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 17, 76],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 42, 59],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 21, 60],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 51],[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 27, 41, 48],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 20, 33, 61],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 42, 87],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17, 33, 88]]
def bankBlock20 : Array (List Nat) := #[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 87, 89],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 42, 90],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17, 33, 91],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 92, 93],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17, 32, 33],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17, 33, 62],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 17, 32],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 42, 94]]
def bankBlock21 : Array (List Nat) := #[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 93],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 26, 95],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 78, 93],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 42, 45],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 26],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 26, 31],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 26, 31, 78],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 21, 26]]
def bankBlock22 : Array (List Nat) := #[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 26, 59],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 31, 60],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 26, 51],[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 23, 27, 48],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 18, 33, 61],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 26, 87],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 26, 96],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 26, 97]]
def bankBlock23 : Array (List Nat) := #[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 26, 98],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 26, 79],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 26, 46],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 26, 100],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 26, 45],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 21],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 60],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 42, 101]]
def bankBlock24 : Array (List Nat) := #[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 21, 47],[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 21, 48],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 76],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 102],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 103],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 104],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 76],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 76, 102]]
def bankBlock25 : Array (List Nat) := #[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 106],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 107],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 61, 76],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 22, 107],[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 48, 76],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 108],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 109],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 110]]
def bankBlock26 : Array (List Nat) := #[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 112],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 110],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 78, 110],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 113],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 22, 110],[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 48, 114],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 115],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 60]]
def bankBlock27 : Array (List Nat) := #[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 116],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 50, 68],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 56, 81],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 61],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 56, 86],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 51],[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 27, 48],[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 27, 48, 51]]
def bankBlock28 : Array (List Nat) := #[[0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 48, 117],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 33, 101],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 47, 51],[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 48, 51],[0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 48, 51, 78],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 22, 33, 61],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 33, 61],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 63]]
def bankBlock29 : Array (List Nat) := #[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 118],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 87],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 120],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 22, 119],[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 48, 63],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 121],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 122],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 123]]
def bankBlock30 : Array (List Nat) := #[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 124],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 22, 123],[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 48, 90],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 125],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 47],[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 48],[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 48, 67],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 22, 56]]
def bankBlock31 : Array (List Nat) := #[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 32],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 79],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 71],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 126],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 127],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 128],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 68],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 129]]
def bankBlock32 : Array (List Nat) := #[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 130],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 131],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 132],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 65],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 56],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 133],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 134],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 22]]
def bankBlock33 : Array (List Nat) := #[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17, 33],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17, 22, 33],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 16, 22, 33],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 16, 17, 22, 33],[0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 16, 22, 33, 41],[0, 1, 2, 5, 7, 8, 9, 10, 11, 20, 42, 47, 117],[0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 16, 20, 22, 33],[0, 1, 2, 5, 7, 8, 9, 10, 11, 17, 42, 47, 117]]
def bankBlock34 : Array (List Nat) := #[[0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 21, 48, 51],[0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 14, 22, 48, 51],[0, 1, 3, 4, 5, 6, 7, 9, 10, 14, 33, 48, 135],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 22, 33, 47],[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 14, 22, 33, 48],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17, 33, 136],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17, 33, 137],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17, 18, 33]]
def bankBlock35 : Array (List Nat) := #[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 31, 33, 38],[0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 14, 31, 33, 51],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 16, 33],[0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 14, 20, 22, 51],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17, 33, 38],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 20, 33],[0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 17, 21, 33, 51],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17, 33, 53]]
def bankBlock36 : Array (List Nat) := #[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 33, 38],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 17, 33],[0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 16, 22, 41],[0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 16, 20, 22],[0, 1, 2, 5, 6, 7, 8, 11, 16, 20, 22, 47],[0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 14, 33, 51],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 33, 47],[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 14, 33, 48]]
def bankBlock37 : Array (List Nat) := #[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 22, 33],[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 48, 51],[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 22, 48, 51],[0, 1, 3, 4, 5, 6, 7, 9, 10, 11, 33, 48, 135],[0, 1, 3, 4, 5, 7, 9, 10, 11, 48, 117, 135],[0, 1, 3, 4, 5, 6, 7, 9, 10, 11, 48, 135, 138],[0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 22, 48, 117],[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 22, 48, 95]]
def bankBlock38 : Array (List Nat) := #[[0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 48, 117],[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 48, 139],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 22, 33, 47],[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 22, 33, 48],[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 22, 48, 138],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 22, 47, 138],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 22, 140],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17, 33, 141]]
def bankBlock39 : Array (List Nat) := #[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 93, 95],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 93, 139],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 22, 42],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 22, 42],[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 21, 40, 48],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 22, 23, 42],[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 18, 40, 48],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 17, 22, 42]]
def bankBlock40 : Array (List Nat) := #[[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 14, 40, 48],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 22, 142],[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 48, 143],[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 40, 48],[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 22, 40, 48],[0, 1, 3, 4, 5, 6, 7, 9, 10, 11, 40, 48, 135],[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 48, 144],[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 48, 145]]
def bankBlock41 : Array (List Nat) := #[[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 48, 136],[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 48, 146],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 22, 40, 47],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 22, 147],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 42, 136],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 22, 148],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 42, 149],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 22, 150]]
def bankBlock42 : Array (List Nat) := #[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17, 33, 139],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 22, 151],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 22, 26],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 22, 24, 26],[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 18, 23, 48],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 22, 25, 26],[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 23, 24, 48],[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 23, 48]]
def bankBlock43 : Array (List Nat) := #[[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 22, 23, 48],[0, 1, 3, 4, 5, 6, 7, 9, 10, 11, 23, 48, 135],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 22, 23, 47],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 26, 149],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 26, 139],[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 48],[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 22, 48],[0, 1, 3, 4, 5, 6, 7, 9, 10, 11, 48, 135]]
def bankBlock44 : Array (List Nat) := #[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 22, 47],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 93],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 42],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 37, 42],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 37, 42],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 20, 23, 42],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 37, 42, 152],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 26, 153]]
def bankBlock45 : Array (List Nat) := #[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 17, 37, 42],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 26, 154],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 26, 156],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 26, 141],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 34, 42],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 49],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 41, 42],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 21, 41, 42]]
def bankBlock46 : Array (List Nat) := #[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 41, 42],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 42, 144],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 42, 139],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 42, 143],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 21, 23, 42],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 42, 146],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 142, 157],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 42, 158]]
def bankBlock47 : Array (List Nat) := #[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 42, 52],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 23, 42],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 23, 42],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 23, 31, 42],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 42, 73],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 54],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 42, 119],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 42, 159]]
def bankBlock48 : Array (List Nat) := #[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 158],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 161],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 163],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 164],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 42],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 42, 165],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 20, 42],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 42, 152]]
def bankBlock49 : Array (List Nat) := #[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 144],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 166],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 167],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 17, 42],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 157],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 168],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 170],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 172]]
def bankBlock50 : Array (List Nat) := #[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 26],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 26, 31],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 24, 26, 37],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 26, 173],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 26, 37],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 26, 37],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 26, 165],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 26, 174]]
def bankBlock51 : Array (List Nat) := #[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 25, 26]]
def bankBlock : Nat → Array (List Nat)
 | 0 => bankBlock0
 | 1 => bankBlock1
 | 2 => bankBlock2
 | 3 => bankBlock3
 | 4 => bankBlock4
 | 5 => bankBlock5
 | 6 => bankBlock6
 | 7 => bankBlock7
 | 8 => bankBlock8
 | 9 => bankBlock9
 | 10 => bankBlock10
 | 11 => bankBlock11
 | 12 => bankBlock12
 | 13 => bankBlock13
 | 14 => bankBlock14
 | 15 => bankBlock15
 | 16 => bankBlock16
 | 17 => bankBlock17
 | 18 => bankBlock18
 | 19 => bankBlock19
 | 20 => bankBlock20
 | 21 => bankBlock21
 | 22 => bankBlock22
 | 23 => bankBlock23
 | 24 => bankBlock24
 | 25 => bankBlock25
 | 26 => bankBlock26
 | 27 => bankBlock27
 | 28 => bankBlock28
 | 29 => bankBlock29
 | 30 => bankBlock30
 | 31 => bankBlock31
 | 32 => bankBlock32
 | 33 => bankBlock33
 | 34 => bankBlock34
 | 35 => bankBlock35
 | 36 => bankBlock36
 | 37 => bankBlock37
 | 38 => bankBlock38
 | 39 => bankBlock39
 | 40 => bankBlock40
 | 41 => bankBlock41
 | 42 => bankBlock42
 | 43 => bankBlock43
 | 44 => bankBlock44
 | 45 => bankBlock45
 | 46 => bankBlock46
 | 47 => bankBlock47
 | 48 => bankBlock48
 | 49 => bankBlock49
 | 50 => bankBlock50
 | 51 => bankBlock51
 | _ => #[]
def src (c : Call) := perms[c.perm]?.getD []
def dst (c : Call) := (bankBlock (c.dest/8))[c.dest%8]?.getD []
def check (c : Call) :=
  ok (src c) c.ops && decide ((select c.live (ids (src c) c.ops)).Perm (dst c))
theorem replay {c : Call} (h : check c = true) (x : Board) :
    (select c.live (physical x ((src c).map (fun v => word v x)) c.ops)).Perm
      ((dst c).map (fun v => word v x)) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [physical_ok x (src c) c.ops h.1,select_map]
  exact h.2.map _

def funcGate (d : Nat) (a b : Board → Bool) : Board → Bool := fun x => gate d (a x) (b x)
def physicalF (B : List (Board → Bool)) : List Nat → List (Board → Bool)
  | [] => B
  | e::t => physicalF (B ++ [funcGate (op e) (B.getD (left e) (word 0)) (B.getD (right e) (word 0))]) t
theorem getFunc (B : List Nat) (i : Nat) : (B.map word).getD i (word 0) = word (B.getD i 0) := by
  induction B generalizing i with
  | nil => simp [List.getD_eq_getElem?_getD]
  | cons a B ih => cases i with
    | zero => rfl
    | succ i => exact ih i
theorem funcLaw (r : Rule) : funcGate r.d (word r.a) (word r.b) = word r.h := by
  funext x
  exact r.law x
theorem physicalF_ok (B : List Nat) (t : List Nat) (h : ok B t = true) :
    physicalF (B.map word) t = (ids B t).map word := by
  induction t generalizing B with
  | nil => rfl
  | cons e t ih =>
    simp only [ok,Bool.and_eq_true] at h
    have v := h.1
    simp only [valid,Bool.and_eq_true,beq_iff_eq] at v
    rcases v with ⟨⟨⟨_,ha⟩,hb⟩,hd⟩
    simp only [physicalF,ids,getFunc,ha,hb,hd,funcLaw]
    simpa only [List.map_append,List.map_cons,List.map_nil] using ih (B ++ [(row e).h]) h.2

theorem functionalReplay {c : Call} (h : check c = true) :
    (select c.live (physicalF ((src c).map word) c.ops)).Perm ((dst c).map word) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [physicalF_ok (src c) c.ops h.1,select_map]
  exact h.2.map _

def batch0 : List Call := [
⟨0,15,4095,[]⟩,
⟨1,7,8191,[558177]⟩,
⟨2,14,16381,[967777,959777]⟩,
⟨3,9,32757,[836705,816417,955715]⟩,
⟨4,9,65525,[836705,816417,955715,558244]⟩,
⟨5,10,65525,[971873,955681,816451,685284]⟩,
⟨5,9,65525,[836705,816417,955715,685285]⟩,
⟨6,1,63989,[250977,259361,419139,693577]⟩,
⟨7,9,32757,[836705,816417,947555]⟩,
⟨8,9,65525,[836705,816417,947555,558244]⟩,
⟨9,9,65525,[836705,816417,947555,554212]⟩,
⟨10,2,128501,[406625,419105,255331,165092,828777]⟩,
⟨11,9,65525,[836705,816417,947555,685285]⟩,
⟨12,2,62965,[406625,419105,255331,828777]⟩,
⟨10,2,128501,[406625,419105,255331,828777,165092]⟩,
⟨13,10,32765,[971873,955681,689316]⟩,
⟨4,9,65525,[836705,816417,558244,955715]⟩,
⟨8,9,65525,[836705,816417,558244,947555]⟩,
⟨14,13,65517,[828513,824609,967844,951524]⟩,
⟨15,9,65501,[836705,816417,558244,685285]⟩,
⟨16,8,65501,[689249,681249,971940,816453]⟩,
⟨17,14,49149,[967777,959777,828580,327111]⟩,
⟨18,14,49149,[967777,959777,828580,95690]⟩,
⟨19,14,49149,[967777,959777,828580,101834]⟩,
⟨20,14,32765,[967777,959777,820452]⟩,
⟨5,10,65525,[971873,955681,685284,816451]⟩,
⟨9,9,65525,[836705,816417,554212,947555]⟩,
⟨14,13,65517,[828513,824609,951524,967844]⟩,
⟨21,2,65405,[406625,419105,165092,968007]⟩,
⟨22,6,65021,[402529,423201,263396,963913]⟩,
⟨23,6,65021,[402529,423201,263396,968041]⟩,
⟨10,2,128501,[406625,419105,165092,828777,255331]⟩]
theorem checked0 : batch0.all check = true := by decide +kernel
def batch1 : List Call := [
⟨24,14,49149,[967777,959777,820452,103882]⟩,
⟨25,14,57341,[967777,959777,820452,177579]⟩,
⟨26,14,57341,[967777,959777,820452,183723]⟩,
⟨27,14,32765,[967777,959777,812356]⟩,
⟨28,10,61437,[971873,955681,677188,580997]⟩,
⟨18,14,49149,[967777,959777,812356,611781]⟩,
⟨29,2,64509,[406625,419105,156996,968007]⟩,
⟨24,14,49149,[967777,959777,812356,333255]⟩,
⟨30,14,32765,[967777,959777,816484]⟩,
⟨31,14,32765,[967777,959777,550117]⟩,
⟨5,9,65525,[836705,816417,685285,955715]⟩,
⟨11,9,65525,[836705,816417,685285,947555]⟩,
⟨15,9,65501,[836705,816417,685285,558244]⟩,
⟨32,14,32765,[967777,959777,542021]⟩,
⟨16,8,65501,[689249,681249,816453,971940]⟩,
⟨18,14,49149,[967777,959777,542021,886212]⟩,
⟨33,2,64509,[406625,419105,17733,968007]⟩,
⟨34,14,32765,[967777,959777,546149]⟩,
⟨35,14,28669,[967777,959777,570757]⟩,
⟨36,10,28669,[971873,955681,580997]⟩,
⟨28,10,61437,[971873,955681,580997,677188]⟩,
⟨37,14,32765,[967777,959777,243015]⟩,
⟨21,2,65405,[406625,419105,968007,165092]⟩,
⟨29,2,64509,[406625,419105,968007,156996]⟩,
⟨24,14,49149,[967777,959777,243015,902596]⟩,
⟨38,14,49149,[967777,959777,243015,908740]⟩,
⟨33,2,64509,[406625,419105,968007,17733]⟩,
⟨39,14,49149,[967777,959777,243015,626117]⟩,
⟨40,14,32765,[967777,959777,247143]⟩,
⟨41,14,49148,[967777,959777,247143,671168]⟩,
⟨42,6,32253,[402529,423201,963913]⟩,
⟨6,1,63989,[250977,259361,693577,419139]⟩]
theorem checked1 : batch1.all check = true := by decide +kernel
def batch2 : List Call := [
⟨22,6,65021,[402529,423201,963913,263396]⟩,
⟨43,6,32253,[402529,423201,968041]⟩,
⟨12,2,62965,[406625,419105,828777,255331]⟩,
⟨23,6,65021,[402529,423201,968041,263396]⟩,
⟨44,14,24573,[967777,959777,177579]⟩,
⟨25,14,57341,[967777,959777,177579,820452]⟩,
⟨45,14,24573,[967777,959777,183723]⟩,
⟨26,14,57341,[967777,959777,183723,820452]⟩,
⟨46,14,16381,[967777,951649]⟩,
⟨7,10,32757,[971873,947553,816451]⟩,
⟨47,10,32765,[971873,947553,689316]⟩,
⟨8,10,65525,[971873,947553,689316,816451]⟩,
⟨48,13,65517,[828513,820577,967844,951524]⟩,
⟨14,14,65517,[967777,951649,828580,824612]⟩,
⟨49,8,65501,[689249,685409,971940,812261]⟩,
⟨15,8,65501,[689249,685409,971940,816453]⟩,
⟨50,14,49149,[967777,951649,828580,320967]⟩,
⟨51,14,49149,[967777,951649,828580,327111]⟩,
⟨52,10,65533,[971873,947553,689316,247113]⟩,
⟨53,10,98297,[971873,947553,689316,247113,671202]⟩,
⟨54,14,49149,[967777,951649,828580,470473]⟩,
⟨55,8,63485,[689249,685409,971940,148842]⟩,
⟨56,14,49149,[967777,951649,828580,95690]⟩,
⟨57,14,49149,[967777,951649,828580,101834]⟩,
⟨58,14,32765,[967777,951649,820452]⟩,
⟨11,10,65525,[971873,947553,685284,816451]⟩,
⟨48,13,65517,[828513,820577,951524,967844]⟩,
⟨50,14,49149,[967777,951649,820452,607685]⟩,
⟨59,2,65405,[406625,410977,165092,968007]⟩,
⟨60,14,65533,[967777,951649,820452,398665]⟩,
⟨61,10,98297,[971873,947553,685284,247113,671202]⟩,
⟨25,14,57341,[967777,951649,820452,460201]⟩]
theorem checked2 : batch2.all check = true := by decide +kernel
def batch3 : List Call := [
⟨62,14,49149,[967777,951649,820452,476617]⟩,
⟨63,8,63485,[689249,685409,947428,148842]⟩,
⟨64,14,49149,[967777,951649,820452,103882]⟩,
⟨65,14,32765,[967777,951649,824612]⟩,
⟨14,14,65517,[967777,951649,824612,828580]⟩,
⟨21,14,65021,[967777,951649,824612,251175]⟩,
⟨62,14,49149,[967777,951649,824612,304583]⟩,
⟨66,6,65021,[402529,415073,267556,963913]⟩,
⟨67,6,63485,[402529,415073,267556,558442]⟩,
⟨68,14,49149,[967777,951649,824612,75210]⟩,
⟨69,14,32765,[967777,951649,812356]⟩,
⟨70,14,65533,[967777,951649,812356,554277]⟩,
⟨56,14,49149,[967777,951649,812356,611781]⟩,
⟨71,2,64509,[406625,410977,156996,968007]⟩,
⟨64,14,49149,[967777,951649,812356,333255]⟩,
⟨68,14,49149,[967777,951649,812356,484809]⟩,
⟨72,14,32765,[967777,951649,550117]⟩,
⟨9,10,65525,[971873,947553,554213,816451]⟩,
⟨49,8,65501,[689249,685409,812261,971940]⟩,
⟨50,14,49149,[967777,951649,550117,865732]⟩,
⟨73,2,65405,[406625,410977,25829,972071]⟩,
⟨74,14,65533,[967777,951649,550117,398665]⟩,
⟨75,10,98297,[971873,947553,554213,247113,671202]⟩,
⟨76,6,63485,[402529,415073,21733,558442]⟩,
⟨10,1,127989,[250977,255329,165093,828778,419139]⟩,
⟨77,14,49149,[967777,951649,550117,87498]⟩,
⟨78,14,32765,[967777,951649,554277]⟩,
⟨70,14,65533,[967777,951649,554277,812356]⟩,
⟨59,14,65021,[967777,951649,554277,251175]⟩,
⟨63,6,63485,[402529,415073,25893,558442]⟩,
⟨79,14,32765,[967777,951649,542021]⟩,
⟨15,8,65501,[689249,685409,816453,971940]⟩]
theorem checked3 : batch3.all check = true := by decide +kernel
def batch4 : List Call := [
⟨56,14,49149,[967777,951649,542021,886212]⟩,
⟨29,12,64509,[697441,677217,824645,251207]⟩,
⟨77,14,49149,[967777,951649,542021,337351]⟩,
⟨80,2,64509,[406625,410977,17733,832841]⟩,
⟨81,14,32765,[967777,951649,251175]⟩,
⟨21,14,65021,[967777,951649,251175,824612]⟩,
⟨62,14,49149,[967777,951649,251175,853444]⟩,
⟨82,14,49149,[967777,951649,251175,859588]⟩,
⟨73,2,65405,[406625,410977,972071,25829]⟩,
⟨59,14,65021,[967777,951649,251175,554277]⟩,
⟨83,14,49149,[967777,951649,251175,593349]⟩,
⟨55,6,63485,[402529,415073,836903,558442]⟩,
⟨84,14,49149,[967777,951649,251175,62922]⟩,
⟨85,14,49149,[967777,951649,251175,69066]⟩,
⟨86,14,32765,[967777,951649,243015]⟩,
⟨59,2,65405,[406625,410977,968007,165092]⟩,
⟨71,2,64509,[406625,410977,968007,156996]⟩,
⟨64,14,49149,[967777,951649,243015,902596]⟩,
⟨87,14,49149,[967777,951649,243015,908740]⟩,
⟨29,12,64509,[697441,677217,251207,824645]⟩,
⟨77,14,49149,[967777,951649,243015,619973]⟩,
⟨88,14,49149,[967777,951649,243015,626117]⟩,
⟨84,14,49149,[967777,951649,243015,513481]⟩,
⟨89,14,49149,[967777,951649,243015,519625]⟩,
⟨90,14,32765,[967777,951649,398665]⟩,
⟨91,10,49145,[971873,947553,247113,671170]⟩,
⟨53,10,114681,[971873,947553,247113,671170,689316]⟩,
⟨61,10,114681,[971873,947553,247113,671170,685284]⟩,
⟨75,10,114681,[971873,947553,247113,671170,554213]⟩,
⟨52,10,65533,[971873,947553,247113,689316]⟩,
⟨60,14,65533,[967777,951649,398665,820452]⟩,
⟨66,6,65021,[402529,415073,963913,267556]⟩]
theorem checked4 : batch4.all check = true := by decide +kernel
def batch5 : List Call := [
⟨68,14,49149,[967777,951649,398665,914884]⟩,
⟨74,14,65533,[967777,951649,398665,550117]⟩,
⟨80,2,64509,[406625,410977,832841,17733]⟩,
⟨84,14,49149,[967777,951649,398665,357831]⟩,
⟨44,14,24573,[967777,951649,460201]⟩,
⟨92,6,30717,[402529,415073,558442]⟩,
⟨12,1,62453,[250977,255329,828778,419139]⟩,
⟨55,8,63485,[689249,685409,148842,971940]⟩,
⟨63,8,63485,[689249,685409,148842,947428]⟩,
⟨67,6,63485,[402529,415073,558442,267556]⟩,
⟨76,6,63485,[402529,415073,558442,21733]⟩,
⟨63,6,63485,[402529,415073,558442,25893]⟩,
⟨55,6,63485,[402529,415073,558442,836903]⟩,
⟨2,12,16375,[697441,959811]⟩,
⟨46,12,16375,[697441,951651]⟩,
⟨93,7,16383,[558177,836772]⟩,
⟨13,10,32765,[971873,689316,955681]⟩,
⟨47,10,32765,[971873,689316,947553]⟩,
⟨13,9,32759,[836705,558244,955715]⟩,
⟨47,9,32759,[836705,558244,947555]⟩,
⟨47,8,32751,[689249,971940,947428]⟩,
⟨13,8,32751,[689249,971940,955684]⟩,
⟨47,7,32735,[558177,836772,947429]⟩,
⟨13,7,32735,[558177,836772,955717]⟩,
⟨94,7,32767,[558177,836772,1319]⟩,
⟨55,9,65375,[836705,558244,402727,685285]⟩,
⟨94,8,32767,[689249,971940,1351]⟩,
⟨95,7,32767,[558177,836772,9575]⟩,
⟨96,11,49150,[562273,697508,144743,671168]⟩,
⟨97,1,57215,[250977,1188,963943,1035687]⟩,
⟨98,3,116607,[5217,148644,693607,744871,908683]⟩,
⟨97,15,59391,[1121,251044,566631,1035659]⟩]
theorem checked5 : batch5.all check = true := by decide +kernel
def batch6 : List Call := [
⟨99,7,32767,[558177,836772,30087]⟩,
⟨100,7,24575,[558177,836772,46503]⟩,
⟨50,14,57341,[967777,828580,320935,951649]⟩,
⟨50,12,57335,[697441,562340,320935,951651]⟩,
⟨101,15,53247,[1121,251044,587175,1029515]⟩,
⟨102,15,53247,[1121,251044,587175,1035659]⟩,
⟨103,7,24575,[558177,836772,52647]⟩,
⟨17,14,57341,[967777,828580,327079,959777]⟩,
⟨51,14,57341,[967777,828580,327079,951649]⟩,
⟨17,12,57335,[697441,562340,327079,959811]⟩,
⟨51,12,57335,[697441,562340,327079,951651]⟩,
⟨97,1,57215,[250977,1188,1035687,963943]⟩,
⟨104,7,57343,[558177,836772,52647,144713]⟩,
⟨105,7,90107,[558177,836772,52647,144713,671202]⟩,
⟨106,15,53247,[1121,251044,593319,789897]⟩,
⟨106,0,53247,[140385,406692,593319,789898]⟩,
⟨102,1,53247,[250977,1188,1035687,587147]⟩,
⟨107,15,53247,[1121,251044,593319,1035659]⟩,
⟨98,3,116607,[5217,148644,744871,908683,693607]⟩,
⟨108,7,32767,[558177,836772,144713]⟩,
⟨52,10,65533,[971873,689316,247113,947553]⟩,
⟨109,7,49147,[558177,836772,144713,671170]⟩,
⟨53,10,114681,[971873,689316,247113,671170,947553]⟩,
⟨53,9,114675,[836705,558244,144713,671170,947555]⟩,
⟨53,8,114667,[689249,971940,247113,671170,947428]⟩,
⟨53,7,114651,[558177,836772,144713,671170,947429]⟩,
⟨105,7,106491,[558177,836772,144713,671170,52647]⟩,
⟨105,9,110587,[836705,558244,144713,671170,52619]⟩,
⟨52,9,65527,[836705,558244,144713,947555]⟩,
⟨52,8,65519,[689249,971940,247113,947428]⟩,
⟨52,7,65503,[558177,836772,144713,947429]⟩,
⟨104,7,57343,[558177,836772,144713,52647]⟩]
theorem checked6 : batch6.all check = true := by decide +kernel
def batch7 : List Call := [
⟨104,9,61439,[836705,558244,144713,52619]⟩,
⟨94,9,32767,[836705,558244,140649]⟩,
⟨110,9,32767,[836705,558244,185737]⟩,
⟨111,10,28671,[971873,689316,290185]⟩,
⟨54,13,61423,[828513,967844,470409,951524]⟩,
⟨57,11,61407,[562273,697508,101769,951525]⟩,
⟨19,11,61407,[562273,697508,101769,959813]⟩,
⟨106,15,53247,[1121,251044,789897,593319]⟩,
⟨112,2,53247,[406625,140452,859529,783786]⟩,
⟨113,15,53247,[1121,251044,789897,859562]⟩,
⟨110,7,32767,[558177,836772,185769]⟩,
⟨111,8,24575,[689249,971940,290217]⟩,
⟨94,10,32767,[971873,689316,140650]⟩,
⟨110,10,32767,[971873,689316,185738]⟩,
⟨111,9,28671,[836705,558244,290186]⟩,
⟨110,8,32767,[689249,971940,185770]⟩,
⟨114,8,24575,[689249,971940,185770]⟩,
⟨18,14,57341,[967777,828580,95658,959777]⟩,
⟨56,14,57341,[967777,828580,95658,951649]⟩,
⟨115,12,57335,[697441,562340,464298,951651]⟩,
⟨116,7,40959,[558177,836772,284074,130503]⟩,
⟨112,2,53247,[406625,140452,783786,859529]⟩,
⟨117,2,53247,[406625,140452,783786,593291]⟩,
⟨111,7,24575,[558177,836772,290218]⟩,
⟨100,9,28671,[836705,558244,46475]⟩,
⟨103,9,28671,[836705,558244,52619]⟩,
⟨99,9,32767,[836705,558244,30123]⟩,
⟨118,7,32767,[558177,836772,1054124]⟩,
⟨119,7,20479,[558177,836772,1054124]⟩,
⟨120,8,16383,[689249,947428]⟩,
⟨20,14,32765,[967777,820452,959777]⟩,
⟨58,14,32765,[967777,820452,951649]⟩]
theorem checked7 : batch7.all check = true := by decide +kernel
def batch8 : List Call := [
⟨31,12,32759,[697441,550116,959811]⟩,
⟨72,12,32759,[697441,550116,951651]⟩,
⟨47,8,32751,[689249,947428,971940]⟩,
⟨121,7,32767,[558177,812260,951589]⟩,
⟨122,8,32767,[689249,947428,816453]⟩,
⟨8,8,65487,[689249,947428,816453,971940]⟩,
⟨123,8,32767,[689249,947428,824677]⟩,
⟨124,8,32767,[689249,947428,841093]⟩,
⟨125,13,28671,[828513,951524,734597]⟩,
⟨84,2,61311,[406625,165092,62853,968007]⟩,
⟨126,13,45055,[828513,951524,734597,372171]⟩,
⟨127,2,28671,[406625,165092,68997]⟩,
⟨85,2,61311,[406625,165092,68997,968007]⟩,
⟨100,7,24575,[558177,812260,996773]⟩,
⟨81,2,32639,[406625,165092,968007]⟩,
⟨128,8,32767,[689249,947428,247113]⟩,
⟨22,6,65021,[402529,263396,963913,423201]⟩,
⟨60,14,65533,[967777,820452,398665,951649]⟩,
⟨129,8,49147,[689249,947428,247113,671170]⟩,
⟨61,10,114681,[971873,685284,247113,671170,947553]⟩,
⟨75,9,114675,[836705,554212,144713,671170,947555]⟩,
⟨53,8,114667,[689249,947428,247113,671170,971940]⟩,
⟨130,8,110587,[689249,947428,247113,671170,429451]⟩,
⟨74,12,65527,[697441,550116,9545,951651]⟩,
⟨52,8,65519,[689249,947428,247113,971940]⟩,
⟨131,2,61439,[406625,165092,832841,593291]⟩,
⟨130,8,110587,[689249,947428,247113,429451,671170]⟩,
⟨132,4,32767,[148577,21732,558441]⟩,
⟨23,6,65021,[402529,263396,968041,423201]⟩,
⟨25,14,49149,[967777,820452,402793,992705]⟩,
⟨76,4,63479,[148577,21732,558441,415075]⟩,
⟨133,8,32767,[689249,947428,271753]⟩]
theorem checked8 : batch8.all check = true := by decide +kernel
def batch9 : List Call := [
⟨134,2,28671,[406625,165092,853385]⟩,
⟨62,2,61311,[406625,165092,853385,968007]⟩,
⟨135,12,53247,[697441,550116,38281,456106]⟩,
⟨136,2,28671,[406625,165092,859529]⟩,
⟨54,13,61423,[828513,951524,470409,967844]⟩,
⟨82,2,61311,[406625,165092,859529,968007]⟩,
⟨137,12,53247,[697441,550116,44425,456106]⟩,
⟨138,7,24575,[558177,812260,210345]⟩,
⟨62,14,57341,[967777,820452,476585,951649]⟩,
⟨77,12,57335,[697441,550116,87465,951651]⟩,
⟨139,1,53247,[250977,25828,722345,593291]⟩,
⟨140,8,32767,[689249,947428,148842]⟩,
⟨63,8,63485,[689249,947428,148842,685409]⟩,
⟨141,8,32767,[689249,947428,169354]⟩,
⟨142,2,28671,[406625,165092,712074]⟩,
⟨57,13,61423,[828513,951524,101770,967844]⟩,
⟨143,2,45055,[406625,165092,712074,931273]⟩,
⟨144,8,24575,[689249,947428,198058]⟩,
⟨24,14,57341,[967777,820452,103850,959777]⟩,
⟨64,14,57341,[967777,820452,103850,951649]⟩,
⟨145,12,57335,[697441,550116,456106,951651]⟩,
⟨135,12,53247,[697441,550116,456106,38281]⟩,
⟨137,12,53247,[697441,550116,456106,44425]⟩,
⟨146,12,53247,[697441,550116,456106,175499]⟩,
⟨147,2,28671,[406625,165092,587147]⟩,
⟨50,13,61423,[828513,951524,320907,967844]⟩,
⟨101,15,53247,[1121,255204,1029515,456101]⟩,
⟨148,2,28671,[406625,165092,593291]⟩,
⟨51,13,61423,[828513,951524,327051,967844]⟩,
⟨102,15,53247,[1121,255204,1035659,456101]⟩,
⟨83,2,61311,[406625,165092,593291,968007]⟩,
⟨131,2,61439,[406625,165092,593291,832841]⟩]
theorem checked9 : batch9.all check = true := by decide +kernel
def batch10 : List Call := [
⟨139,1,53247,[250977,25828,593291,722345]⟩,
⟨146,12,53247,[697441,550116,175499,456106]⟩,
⟨149,7,16383,[558177,816420]⟩,
⟨65,14,32765,[967777,824612,951649]⟩,
⟨32,12,32759,[697441,541988,959811]⟩,
⟨79,12,32759,[697441,541988,951651]⟩,
⟨13,8,32751,[689249,955684,971940]⟩,
⟨122,7,32767,[558177,816420,947429]⟩,
⟨150,7,32767,[558177,816420,955717]⟩,
⟨4,7,65487,[558177,816420,955717,836772]⟩,
⟨151,7,32767,[558177,816420,959845]⟩,
⟨152,8,28671,[689249,955684,841093]⟩,
⟨153,3,28671,[5217,152868,519557]⟩,
⟨37,5,32255,[242785,423204,697639]⟩,
⟨154,0,32767,[140385,419108,558407]⟩,
⟨155,7,32767,[558177,816420,9575]⟩,
⟨156,11,49150,[562273,673060,144743,671168]⟩,
⟨157,15,59391,[1121,259364,566631,1035659]⟩,
⟨158,3,28671,[5217,152868,763271]⟩,
⟨159,6,60927,[402529,267556,873863,963913]⟩,
⟨160,3,53247,[5217,152868,763271,1009066]⟩,
⟨161,9,28671,[836705,546084,433543]⟩,
⟨162,6,60927,[402529,267556,880007,963913]⟩,
⟨163,7,53247,[558177,816420,36231,292266]⟩,
⟨138,7,24575,[558177,816420,54695]⟩,
⟨164,6,32255,[402529,267556,963913]⟩,
⟨66,6,65021,[402529,267556,963913,415073]⟩,
⟨80,1,65015,[250977,17700,693577,410979]⟩,
⟨159,6,60927,[402529,267556,963913,873863]⟩,
⟨162,6,60927,[402529,267556,963913,880007]⟩,
⟨165,6,60927,[402529,267556,963913,744843]⟩,
⟨166,6,32767,[402529,267556,558442]⟩]
theorem checked10 : batch10.all check = true := by decide +kernel
def batch11 : List Call := [
⟨67,6,63485,[402529,267556,558442,415073]⟩,
⟨167,3,28671,[5217,152868,1015178]⟩,
⟨19,13,61423,[828513,959780,101770,967844]⟩,
⟨39,5,60927,[242785,423204,626058,697639]⟩,
⟨168,7,24575,[558177,816420,292266]⟩,
⟨68,14,57341,[967777,824612,75178,951649]⟩,
⟨169,12,57335,[697441,541988,488874,951651]⟩,
⟨160,3,53247,[5217,152868,1009066,763271]⟩,
⟨163,7,53247,[558177,816420,292266,36231]⟩,
⟨170,7,53247,[558177,816420,292266,429451]⟩,
⟨171,3,28671,[5217,152868,908683]⟩,
⟨17,13,61423,[828513,959780,327051,967844]⟩,
⟨38,5,60927,[242785,423204,908683,697639]⟩,
⟨157,15,59391,[1121,259364,1035659,566631]⟩,
⟨139,1,53247,[250977,17700,593291,1000871]⟩,
⟨165,6,60927,[402529,267556,744843,963913]⟩,
⟨170,7,53247,[558177,816420,429451,292266]⟩,
⟨172,8,16383,[689249,951620]⟩,
⟨27,14,32765,[967777,812356,959777]⟩,
⟨69,14,32765,[967777,812356,951649]⟩,
⟨78,12,32759,[697441,554308,951651]⟩,
⟨121,8,32767,[689249,951620,812261]⟩,
⟨173,7,32767,[558177,820548,951589]⟩,
⟨70,14,65533,[967777,812356,554277,951649]⟩,
⟨70,12,65527,[697441,554308,812325,951651]⟩,
⟨174,7,61439,[558177,820548,951589,429451]⟩,
⟨175,8,32767,[689249,951620,824677]⟩,
⟨125,8,28671,[689249,951620,841093]⟩,
⟨176,3,28671,[5217,165188,519557]⟩,
⟨28,10,61437,[971873,677188,580997,955681]⟩,
⟨89,3,60415,[5217,165188,519557,697671]⟩,
⟨114,8,24575,[689249,951620,869797]⟩]
theorem checked11 : batch11.all check = true := by decide +kernel
def batch12 : List Call := [
⟨177,15,32767,[1121,263492,558375]⟩,
⟨86,3,31743,[5217,165188,697671]⟩,
⟨178,8,32767,[689249,951620,9575]⟩,
⟨179,13,49150,[828513,947524,144743,671168]⟩,
⟨180,0,59391,[140385,415044,566631,1035659]⟩,
⟨181,3,28671,[5217,165188,763271]⟩,
⟨160,3,53247,[5217,165188,763271,603561]⟩,
⟨182,3,45055,[5217,165188,763271,646601]⟩,
⟨183,3,28671,[5217,165188,769415]⟩,
⟨163,7,53247,[558177,820548,36231,202153]⟩,
⟨184,3,45055,[5217,165188,769415,648649]⟩,
⟨144,8,24575,[689249,951620,91559]⟩,
⟨140,4,32767,[148577,25924,558441]⟩,
⟨185,8,28671,[689249,951620,271753]⟩,
⟨77,3,60415,[5217,165188,619913,697671]⟩,
⟨135,12,53247,[697441,554308,38281,316839]⟩,
⟨186,3,28671,[5217,165188,626057]⟩,
⟨112,2,53247,[406625,156996,859529,112037]⟩,
⟨187,8,45055,[689249,951620,277897,935365]⟩,
⟨88,3,60415,[5217,165188,626057,697671]⟩,
⟨137,12,53247,[697441,554308,44425,316839]⟩,
⟨168,7,24575,[558177,820548,202153]⟩,
⟨188,3,28671,[5217,165188,908683]⟩,
⟨174,7,61439,[558177,820548,429451,951589]⟩,
⟨117,2,53247,[406625,156996,593291,112037]⟩,
⟨87,3,60415,[5217,165188,908683,697671]⟩,
⟨180,0,59391,[140385,415044,1035659,566631]⟩,
⟨146,12,53247,[697441,554308,175499,316839]⟩,
⟨170,7,53247,[558177,820548,429451,202153]⟩,
⟨189,7,16383,[558177,824676]⟩,
⟨30,14,32765,[967777,816484,959777]⟩,
⟨34,12,32759,[697441,546148,959811]⟩]
theorem checked12 : batch12.all check = true := by decide +kernel
def batch13 : List Call := [
⟨35,8,28655,[689249,959844,976260]⟩,
⟨123,7,32767,[558177,824676,947429]⟩,
⟨175,7,32767,[558177,824676,951589]⟩,
⟨151,8,32767,[689249,959844,816453]⟩,
⟨152,13,28671,[828513,955748,734597]⟩,
⟨154,7,32767,[558177,824676,1319]⟩,
⟨190,0,32767,[140385,423268,558407]⟩,
⟨191,2,28671,[406625,152932,984455]⟩,
⟨192,7,32767,[558177,824676,144713]⟩,
⟨193,7,49147,[558177,824676,144713,671170]⟩,
⟨194,7,16383,[558177,841092]⟩,
⟨124,7,32767,[558177,841092,947429]⟩,
⟨195,7,24575,[558177,841092,1043877]⟩,
⟨196,7,24575,[558177,841092,134567]⟩,
⟨197,7,40959,[558177,841092,134567,1045957]⟩,
⟨198,7,12287,[558177,841092]⟩,
⟨35,12,28663,[697441,570756,959811]⟩,
⟨35,8,28655,[689249,976260,959844]⟩,
⟨125,11,28671,[562273,734596,951525]⟩,
⟨125,7,28671,[558177,841092,951589]⟩,
⟨152,7,28671,[558177,841092,955717]⟩,
⟨152,11,28671,[562273,734596,955749]⟩,
⟨119,7,20479,[558177,841092,1037733]⟩,
⟨199,7,28671,[558177,841092,1043877]⟩,
⟨200,0,20479,[140385,521604,376229]⟩,
⟨201,15,28671,[1121,361860,558375]⟩,
⟨84,1,61311,[250977,62852,967975,165093]⟩,
⟨84,5,60927,[242785,513412,697639,165157]⟩,
⟨202,7,45055,[558177,841092,1319,1035717]⟩,
⟨203,3,28671,[5217,222596,693607]⟩,
⟨204,11,45054,[562273,734596,144743,671168]⟩,
⟨205,0,20479,[140385,521604,654759]⟩]
theorem checked13 : batch13.all check = true := by decide +kernel
def batch14 : List Call := [
⟨203,15,28671,[1121,361860,693577]⟩,
⟨205,4,20479,[148577,107908,654761]⟩,
⟨206,0,20479,[140385,521604,794026]⟩,
⟨126,7,53247,[558177,841092,372138,951589]⟩,
⟨206,4,20479,[148577,107908,794027]⟩,
⟨207,15,12287,[1121,368004]⟩,
⟨36,9,28663,[836705,580996,955715]⟩,
⟨127,1,28671,[250977,68996,165093]⟩,
⟨176,5,28671,[242785,519556,165157]⟩,
⟨153,5,28671,[242785,519556,152901]⟩,
⟨208,0,20479,[140385,527748,378277]⟩,
⟨209,15,28671,[1121,368004,558375]⟩,
⟨85,1,61311,[250977,68996,967975,165093]⟩,
⟨89,5,60927,[242785,519556,697639,165157]⟩,
⟨210,15,45055,[1121,368004,558375,429509]⟩,
⟨211,0,20479,[140385,527748,656807]⟩,
⟨212,15,28671,[1121,368004,693577]⟩,
⟨213,8,45051,[689249,982404,247113,671170]⟩,
⟨214,0,20479,[140385,527748,939433]⟩,
⟨120,7,16383,[558177,947429]⟩,
⟨172,7,16383,[558177,951589]⟩,
⟨149,8,16383,[689249,816453]⟩,
⟨189,8,16383,[689249,824677]⟩,
⟨194,8,16383,[689249,841093]⟩,
⟨198,8,12287,[689249,841093]⟩,
⟨207,0,12287,[140385,368005]⟩,
⟨215,15,16383,[1121,558375]⟩,
⟨81,14,32765,[967777,251175,951649]⟩,
⟨37,12,32759,[697441,242983,959811]⟩,
⟨86,12,32759,[697441,242983,951651]⟩,
⟨94,7,32767,[558177,1319,836772]⟩,
⟨37,5,32255,[242785,697639,423204]⟩]
theorem checked14 : batch14.all check = true := by decide +kernel
def batch15 : List Call := [
⟨177,15,32767,[1121,558375,263492]⟩,
⟨154,7,32767,[558177,1319,824676]⟩,
⟨201,15,28671,[1121,558375,361860]⟩,
⟨209,15,28671,[1121,558375,368004]⟩,
⟨138,7,24575,[558177,1319,918948]⟩,
⟨216,7,24575,[558177,1319,925092]⟩,
⟨82,14,57341,[967777,251175,859556,951649]⟩,
⟨39,12,57335,[697441,242983,626084,959811]⟩,
⟨88,12,57335,[697441,242983,626084,951651]⟩,
⟨217,0,53247,[140385,562471,470436,789898]⟩,
⟨218,1,53247,[250977,967975,44452,593291]⟩,
⟨81,1,32639,[250977,967975,165093]⟩,
⟨86,5,32255,[242785,697639,165157]⟩,
⟨154,15,32767,[1121,558375,419141]⟩,
⟨190,15,32767,[1121,558375,423269]⟩,
⟨219,7,24575,[558177,1319,1035685]⟩,
⟨83,14,57341,[967777,251175,593317,951649]⟩,
⟨38,12,57335,[697441,242983,908709,959811]⟩,
⟨87,12,57335,[697441,242983,908709,951651]⟩,
⟨202,7,53247,[558177,1319,1035685,841092]⟩,
⟨210,15,53247,[1121,558375,429477,368004]⟩,
⟨139,14,53247,[967777,251175,593317,38282]⟩,
⟨218,14,53247,[967777,251175,593317,44426]⟩,
⟨220,1,53247,[250977,967975,175525,593291]⟩,
⟨94,15,32767,[1121,558375,836970]⟩,
⟨138,15,28671,[1121,558375,918922]⟩,
⟨216,15,28671,[1121,558375,925066]⟩,
⟨201,7,24575,[558177,1319,361898]⟩,
⟨209,7,24575,[558177,1319,368042]⟩,
⟨219,15,28671,[1121,558375,1035659]⟩,
⟨215,0,16383,[140385,558407]⟩,
⟨221,7,16383,[558177,9575]⟩]
theorem checked15 : batch15.all check = true := by decide +kernel
def batch16 : List Call := [
⟨222,11,24574,[562273,144743,671136]⟩,
⟨41,14,57340,[967777,247143,671136,959777]⟩,
⟨41,12,57334,[697441,247143,671136,959811]⟩,
⟨96,11,57342,[562273,144743,671136,697508]⟩,
⟨156,11,57342,[562273,144743,671136,673060]⟩,
⟨179,13,57342,[828513,144743,671136,947524]⟩,
⟨204,11,53246,[562273,144743,671136,734596]⟩,
⟨179,11,57342,[562273,144743,671136,947493]⟩,
⟨156,13,57342,[828513,144743,671136,673093]⟩,
⟨204,13,53246,[828513,144743,671136,734597]⟩,
⟨223,11,57342,[562273,144743,671136,9545]⟩,
⟨224,7,90106,[558177,9575,540064,144713,671202]⟩,
⟨40,14,32765,[967777,247143,959777]⟩,
⟨40,12,32759,[697441,247143,959811]⟩,
⟨95,7,32767,[558177,9575,836772]⟩,
⟨155,7,32767,[558177,9575,816420]⟩,
⟨178,8,32767,[689249,9575,951620]⟩,
⟨203,3,28671,[5217,693607,222596]⟩,
⟨178,7,32767,[558177,9575,951589]⟩,
⟨155,8,32767,[689249,9575,816453]⟩,
⟨203,5,28671,[242785,693607,222597]⟩,
⟨225,1,28543,[250977,963943,984455]⟩,
⟨226,7,32767,[558177,9575,144713]⟩,
⟨223,11,57342,[562273,144743,9545,671136]⟩,
⟨227,7,49147,[558177,9575,144713,671170]⟩,
⟨224,7,106490,[558177,9575,144713,671170,540064]⟩,
⟨228,7,108539,[558177,9575,144713,671170,429451]⟩,
⟨229,15,59391,[1121,566631,693577,1035659]⟩,
⟨228,7,108539,[558177,9575,144713,429451,671170]⟩,
⟨230,15,26623,[1121,566631,1035659]⟩,
⟨97,15,59391,[1121,566631,1035659,251044]⟩,
⟨157,15,59391,[1121,566631,1035659,259364]⟩]
theorem checked16 : batch16.all check = true := by decide +kernel
def batch17 : List Call := [
⟨180,0,59391,[140385,566631,1035659,415044]⟩,
⟨180,15,59391,[1121,566631,1035659,415013]⟩,
⟨157,0,59391,[140385,566631,1035659,259397]⟩,
⟨229,15,59391,[1121,566631,1035659,693577]⟩,
⟨231,7,16383,[558177,30087]⟩,
⟨99,7,32767,[558177,30087,836772]⟩,
⟨232,7,24575,[558177,30087,929188]⟩,
⟨232,8,24575,[689249,30087,929189]⟩,
⟨233,3,12287,[5217,763271]⟩,
⟨158,3,28671,[5217,763271,152868]⟩,
⟨181,3,28671,[5217,763271,165188]⟩,
⟨191,2,28671,[406625,984455,152932]⟩,
⟨234,15,20479,[1121,636295,384420]⟩,
⟨181,5,28671,[242785,763271,165157]⟩,
⟨158,5,28671,[242785,763271,152901]⟩,
⟨191,1,28671,[250977,984455,152933]⟩,
⟨234,0,20479,[140385,636295,384421]⟩,
⟨225,1,28543,[250977,984455,963943]⟩,
⟨235,15,28671,[1121,636295,693577]⟩,
⟨236,7,45051,[558177,30087,144713,671170]⟩,
⟨159,6,60927,[402529,873863,963913,267556]⟩,
⟨160,3,45055,[5217,763271,566601,206276]⟩,
⟨159,4,60415,[148577,873863,566601,267589]⟩,
⟨237,15,20479,[1121,636295,798121]⟩,
⟨182,3,53247,[5217,763271,646569,165188]⟩,
⟨237,0,20479,[140385,636295,798122]⟩,
⟨238,15,20479,[1121,636295,1052075]⟩,
⟨239,15,12287,[1121,642439]⟩,
⟨161,9,28671,[836705,433543,546084]⟩,
⟨183,3,28671,[5217,769415,165188]⟩,
⟨240,15,20479,[1121,642439,386468]⟩,
⟨183,5,28671,[242785,769415,165157]⟩]
theorem checked17 : batch17.all check = true := by decide +kernel
def batch18 : List Call := [
⟨161,10,28671,[971873,433543,546117]⟩,
⟨240,0,20479,[140385,642439,386469]⟩,
⟨241,15,28671,[1121,642439,693577]⟩,
⟨242,9,45051,[836705,433543,144713,671170]⟩,
⟨162,6,60927,[402529,880007,963913,267556]⟩,
⟨163,7,45055,[558177,36231,144713,910788]⟩,
⟨162,4,60415,[148577,880007,566601,267589]⟩,
⟨243,15,20479,[1121,642439,800169]⟩,
⟨184,3,53247,[5217,769415,648617,165188]⟩,
⟨243,0,20479,[140385,642439,800170]⟩,
⟨244,7,16383,[558177,144713]⟩,
⟨42,6,32253,[402529,963913,423201]⟩,
⟨90,14,32765,[967777,398665,951649]⟩,
⟨245,7,24571,[558177,144713,671138]⟩,
⟨91,10,57337,[971873,247113,671138,947553]⟩,
⟨91,9,57331,[836705,144713,671138,947555]⟩,
⟨109,7,57339,[558177,144713,671138,836772]⟩,
⟨129,8,57339,[689249,247113,671138,947428]⟩,
⟨193,7,57339,[558177,144713,671138,824676]⟩,
⟨204,7,53243,[558177,144713,671138,841092]⟩,
⟨213,8,53243,[689249,247113,671138,982404]⟩,
⟨129,7,57339,[558177,144713,671138,947429]⟩,
⟨193,8,57339,[689249,247113,671138,824677]⟩,
⟨204,8,53243,[689249,247113,671138,841093]⟩,
⟨213,7,53243,[558177,144713,671138,982405]⟩,
⟨227,7,57339,[558177,144713,671138,9575]⟩,
⟨236,7,53243,[558177,144713,671138,30087]⟩,
⟨242,9,53243,[836705,144713,671138,433543]⟩,
⟨246,9,53243,[836705,144713,671138,52619]⟩,
⟨105,9,118779,[836705,144713,671138,52619,558244]⟩,
⟨130,8,118779,[689249,247113,671138,429451,947428]⟩,
⟨130,7,118779,[558177,144713,671138,429451,947429]⟩]
theorem checked18 : batch18.all check = true := by decide +kernel
def batch19 : List Call := [
⟨228,7,116731,[558177,144713,671138,429451,9575]⟩,
⟨42,4,31735,[148577,566601,423235]⟩,
⟨90,12,32759,[697441,9545,951651]⟩,
⟨108,7,32767,[558177,144713,836772]⟩,
⟨128,8,32767,[689249,247113,947428]⟩,
⟨164,6,32255,[402529,963913,267556]⟩,
⟨192,7,32767,[558177,144713,824676]⟩,
⟨203,15,28671,[1121,693577,361860]⟩,
⟨212,15,28671,[1121,693577,368004]⟩,
⟨168,7,24575,[558177,144713,910756]⟩,
⟨128,7,32767,[558177,144713,947429]⟩,
⟨164,4,31743,[148577,566601,267589]⟩,
⟨192,8,32767,[689249,247113,824677]⟩,
⟨203,0,28671,[140385,832841,361861]⟩,
⟨212,0,28671,[140385,832841,368005]⟩,
⟨226,7,32767,[558177,144713,9575]⟩,
⟨235,15,28671,[1121,693577,636295]⟩,
⟨241,15,28671,[1121,693577,642439]⟩,
⟨201,7,24575,[558177,144713,120231]⟩,
⟨247,1,28671,[250977,693577,593291]⟩,
⟨246,9,53243,[836705,144713,52619,671138]⟩,
⟨104,9,61439,[836705,144713,52619,558244]⟩,
⟨131,2,61439,[406625,832841,593291,165092]⟩,
⟨165,6,60927,[402529,963913,744843,267556]⟩,
⟨170,7,53247,[558177,144713,429451,910756]⟩,
⟨131,1,61439,[250977,693577,593291,165093]⟩,
⟨165,4,60415,[148577,566601,744843,267589]⟩,
⟨229,15,59391,[1121,693577,1035659,566631]⟩,
⟨202,15,53247,[1121,693577,1035659,599463]⟩,
⟨248,4,16383,[148577,558441]⟩,
⟨43,6,32253,[402529,968041,423201]⟩,
⟨44,14,24573,[967777,402793,992673]⟩]
theorem checked19 : batch19.all check = true := by decide +kernel
def batch20 : List Call := [
⟨92,4,30711,[148577,558441,415075]⟩,
⟨94,9,32767,[836705,140649,558244]⟩,
⟨132,4,32767,[148577,558441,21732]⟩,
⟨140,4,32767,[148577,558441,25924]⟩,
⟨140,7,32767,[558177,148841,947429]⟩,
⟨166,4,32767,[148577,558441,267589]⟩,
⟨94,0,32767,[140385,836969,558407]⟩,
⟨249,8,16383,[689249,271753]⟩,
⟨110,9,32767,[836705,185737,558244]⟩,
⟨133,8,32767,[689249,271753,947428]⟩,
⟨141,7,32767,[558177,169353,947429]⟩,
⟨250,15,12287,[1121,783753]⟩,
⟨134,2,28671,[406625,853385,165092]⟩,
⟨185,8,28671,[689249,271753,951620]⟩,
⟨251,2,20479,[406625,853385,228772]⟩,
⟨138,0,28671,[140385,918921,558407]⟩,
⟨252,2,20479,[406625,853385,1019303]⟩,
⟨253,2,20479,[406625,853385,777642]⟩,
⟨254,15,12287,[1121,789897]⟩,
⟨111,10,28671,[971873,290185,689316]⟩,
⟨136,2,28671,[406625,859529,165092]⟩,
⟨186,3,28671,[5217,626057,165188]⟩,
⟨255,2,20479,[406625,859529,230820]⟩,
⟨142,1,28671,[250977,712073,165093]⟩,
⟨167,5,28671,[242785,1015177,152901]⟩,
⟨256,2,20479,[406625,859529,124325]⟩,
⟨187,8,53247,[689249,277897,935333,951620]⟩,
⟨216,0,28671,[140385,925065,558407]⟩,
⟨257,2,20479,[406625,859529,1021351]⟩,
⟨258,2,20479,[406625,859529,779690]⟩,
⟨143,1,53247,[250977,712073,931242,165093]⟩,
⟨248,6,16383,[402529,558442]⟩]
theorem checked20 : batch20.all check = true := by decide +kernel
def batch21 : List Call := [
⟨249,7,16383,[558177,271754]⟩,
⟨250,0,12287,[140385,783754]⟩,
⟨254,0,12287,[140385,789898]⟩,
⟨259,1,12287,[250977,587147]⟩,
⟨100,9,28671,[836705,46475,558244]⟩,
⟨147,2,28671,[406625,587147,165092]⟩,
⟨147,1,28671,[250977,587147,165093]⟩,
⟨260,1,12287,[250977,593291]⟩,
⟨103,9,28671,[836705,52619,558244]⟩,
⟨148,2,28671,[406625,593291,165092]⟩,
⟨171,3,28671,[5217,908683,152868]⟩,
⟨188,3,28671,[5217,908683,165188]⟩,
⟨261,2,20479,[406625,593291,234916]⟩,
⟨148,1,28671,[250977,593291,165093]⟩,
⟨188,5,28671,[242785,908683,165157]⟩,
⟨171,5,28671,[242785,908683,152901]⟩,
⟨261,1,20479,[250977,593291,234917]⟩,
⟨219,15,28671,[1121,1035659,558375]⟩,
⟨219,0,28671,[140385,1035659,558407]⟩,
⟨230,15,26623,[1121,1035659,566631]⟩,
⟨262,1,20479,[250977,593291,1025447]⟩,
⟨247,1,28671,[250977,593291,693577]⟩,
⟨263,8,8191,[693409]⟩,
⟨264,14,16381,[963745,955617]⟩,
⟨265,14,32765,[963745,955617,693379]⟩,
⟨266,10,65525,[963745,959713,832643,816451]⟩,
⟨266,13,65517,[832673,816353,566403,959780]⟩,
⟨267,13,65517,[832673,816353,566403,955748]⟩,
⟨268,8,65501,[693409,672993,566403,816453]⟩,
⟨269,0,114397,[144545,152801,9347,259397,540104]⟩,
⟨270,12,65501,[693409,681185,963715,816485]⟩,
⟨271,0,114397,[144545,152801,9347,267621,540104]⟩]
theorem checked21 : batch21.all check = true := by decide +kernel
def batch22 : List Call := [
⟨272,6,48893,[398497,419041,144515,671176]⟩,
⟨269,0,114397,[144545,152801,9347,540104,259397]⟩,
⟨271,0,114397,[144545,152801,9347,540104,267621]⟩,
⟨273,2,114429,[398497,423137,246915,671176,832841]⟩,
⟨274,10,179961,[963745,959713,832643,138696,247113,671234]⟩,
⟨275,10,65533,[963745,959713,832643,247113]⟩,
⟨276,10,98297,[963745,959713,832643,247113,671202]⟩,
⟨274,10,212729,[963745,959713,832643,247113,671202,138696]⟩,
⟨273,2,114429,[398497,423137,246915,832841,671176]⟩,
⟨277,14,49149,[963745,955617,693379,83402]⟩,
⟨278,14,49149,[963745,955617,693379,193995]⟩,
⟨279,14,32765,[963745,955617,685347]⟩,
⟨280,10,65533,[963745,959713,820515,677188]⟩,
⟨22,10,65405,[963745,959713,820515,402759]⟩,
⟨281,2,65405,[398497,423137,263459,963943]⟩,
⟨66,14,65021,[963745,955617,685347,402793]⟩,
⟨282,10,32765,[963745,959713,816451]⟩,
⟨266,10,65525,[963745,959713,816451,832643]⟩,
⟨277,14,49149,[963745,955617,673091,890308]⟩,
⟨283,2,64509,[398497,423137,259395,832841]⟩,
⟨284,14,32765,[963745,955617,677219]⟩,
⟨278,14,49149,[963745,955617,677219,882116]⟩,
⟨80,8,63485,[693409,672993,554339,251241]⟩,
⟨285,10,32765,[963745,959713,681252]⟩,
⟨266,13,65517,[832673,816353,959780,566403]⟩,
⟨286,6,65021,[398497,419041,267556,963913]⟩,
⟨287,14,49149,[963745,955617,824612,75210]⟩,
⟨159,14,49149,[963745,955617,824612,189899]⟩,
⟨288,10,32765,[963745,959713,677188]⟩,
⟨280,10,65533,[963745,959713,677188,820515]⟩,
⟨277,14,49149,[963745,955617,812356,751043]⟩,
⟨287,14,49149,[963745,955617,812356,484809]⟩]
theorem checked22 : batch22.all check = true := by decide +kernel
def batch23 : List Call := [
⟨289,14,32765,[963745,955617,816484]⟩,
⟨267,13,65517,[832673,816353,955748,566403]⟩,
⟨278,14,49149,[963745,955617,816484,701891]⟩,
⟨159,14,49149,[963745,955617,816484,435657]⟩,
⟨35,10,28669,[963745,959713,746884]⟩,
⟨290,8,32733,[693409,672993,816453]⟩,
⟨268,8,65501,[693409,672993,816453,566403]⟩,
⟨6,9,64349,[832673,824545,681285,406855]⟩,
⟨291,12,32733,[693409,681185,816485]⟩,
⟨270,12,65501,[693409,681185,816485,963715]⟩,
⟨292,4,63325,[144545,160993,259429,832871]⟩,
⟨42,10,32637,[963745,959713,402759]⟩,
⟨293,2,32637,[398497,423137,963943]⟩,
⟨281,2,65405,[398497,423137,963943,263459]⟩,
⟨292,4,63325,[144545,160993,832871,259429]⟩,
⟨294,10,32765,[963745,959713,247113]⟩,
⟨295,10,49145,[963745,959713,247113,671170]⟩,
⟨276,10,114681,[963745,959713,247113,671170,832643]⟩,
⟨275,10,65533,[963745,959713,247113,832643]⟩,
⟨283,2,64509,[398497,423137,832841,259395]⟩,
⟨286,6,65021,[398497,419041,963913,267556]⟩,
⟨287,14,49149,[963745,955617,398665,914884]⟩,
⟨164,14,32765,[963745,955617,402793]⟩,
⟨225,10,24573,[963745,959713,279977]⟩,
⟨264,10,16381,[963745,955681]⟩,
⟨296,7,16383,[566433,693379]⟩,
⟨265,14,32765,[963745,693379,955617]⟩,
⟨265,10,32765,[963745,832643,955681]⟩,
⟨265,12,32759,[693409,963715,955619]⟩,
⟨265,9,32759,[832673,963715,955715]⟩,
⟨265,8,32751,[693409,566403,955684]⟩,
⟨265,13,32751,[832673,566403,955748]⟩]
theorem checked23 : batch23.all check = true := by decide +kernel
def batch24 : List Call := [
⟨265,7,32735,[566433,693379,955717]⟩,
⟨265,11,32735,[566433,832643,955749]⟩,
⟨297,0,28607,[144545,9347,671110]⟩,
⟨272,4,61367,[144545,398467,671110,419043]⟩,
⟨272,1,61367,[246945,398467,671110,419139]⟩,
⟨272,0,61359,[144545,9347,671110,419108]⟩,
⟨272,5,61359,[246945,9347,671110,419172]⟩,
⟨223,0,61375,[144545,9347,671110,562471]⟩,
⟨227,0,61375,[144545,9347,671110,558407]⟩,
⟨298,4,61375,[144545,398467,671110,832871]⟩,
⟨299,12,94142,[693409,963715,138630,247143,671200]⟩,
⟨274,12,225206,[693409,963715,138630,247143,671200,959811]⟩,
⟨274,13,225198,[832673,566403,138630,144743,671200,959780]⟩,
⟨300,3,216766,[9377,246915,540038,693607,138720,671144]⟩,
⟨301,12,217022,[693409,963715,138630,247143,671200,480682]⟩,
⟨273,4,126903,[144545,398467,671110,832871,423235]⟩,
⟨273,5,126895,[246945,9347,671110,693607,423204]⟩,
⟨302,3,118463,[9377,246915,540038,693607,671144]⟩,
⟨300,3,216766,[9377,246915,540038,693607,671144,138720]⟩,
⟨303,5,118719,[246945,9347,671110,693607,632234]⟩,
⟨301,12,217022,[693409,963715,138630,247143,480682,671200]⟩,
⟨304,15,52927,[9377,144515,540038,671144]⟩,
⟨224,15,118463,[9377,144515,540038,671144,558375]⟩,
⟨224,0,118463,[144545,9347,671110,540072,558407]⟩,
⟨302,3,118463,[9377,246915,540038,671144,693607]⟩,
⟨302,15,118463,[9377,144515,540038,671144,693577]⟩,
⟨224,1,118463,[246945,398467,671110,540072,689513]⟩,
⟨224,2,118463,[398497,246915,540038,671144,689514]⟩,
⟨298,0,61375,[144545,9347,671110,832841]⟩,
⟨227,1,61375,[246945,398467,671110,689513]⟩,
⟨223,1,61375,[246945,398467,671110,828778]⟩,
⟨305,0,53183,[144545,9347,671110,771498]⟩]
theorem checked24 : batch24.all check = true := by decide +kernel
def batch25 : List Call := [
⟨303,5,118719,[246945,9347,671110,632234,693607]⟩,
⟨305,4,53183,[144545,398467,671110,771499]⟩,
⟨226,15,32767,[9377,144515,558375]⟩,
⟨226,0,32767,[144545,9347,558407]⟩,
⟨306,11,32767,[566433,832643,144743]⟩,
⟨307,11,49150,[566433,832643,144743,671168]⟩,
⟨276,14,114684,[963745,693379,247143,671168,959777]⟩,
⟨276,12,114678,[693409,963715,247143,671168,959811]⟩,
⟨276,13,114670,[832673,566403,144743,671168,959780]⟩,
⟨276,11,114654,[566433,832643,144743,671168,959813]⟩,
⟨299,12,110526,[693409,963715,247143,671168,138630]⟩,
⟨299,11,106238,[566433,832643,144743,671168,138664]⟩,
⟨308,12,106494,[693409,963715,247143,671168,480682]⟩,
⟨301,12,233406,[693409,963715,247143,671168,480682,138630]⟩,
⟨275,14,65533,[963745,693379,247143,959777]⟩,
⟨275,12,65527,[693409,963715,247143,959811]⟩,
⟨275,13,65519,[832673,566403,144743,959780]⟩,
⟨275,11,65503,[566433,832643,144743,959813]⟩,
⟨298,4,61375,[144545,398467,832871,671110]⟩,
⟨298,3,57087,[9377,246915,693607,671144]⟩,
⟨309,12,57343,[693409,963715,247143,480682]⟩,
⟨308,12,106494,[693409,963715,247143,480682,671168]⟩,
⟨303,5,118719,[246945,9347,693607,632234,671110]⟩,
⟨310,14,28671,[963745,693379,329095]⟩,
⟨311,9,61431,[832673,963715,451975,955715]⟩,
⟨278,13,61423,[832673,566403,193927,955748]⟩,
⟨305,3,52991,[9377,246915,771463,671144]⟩,
⟨312,15,53247,[9377,144515,632199,910762]⟩,
⟨313,3,53247,[9377,246915,771463,910763]⟩,
⟨297,15,24319,[9377,144515,671144]⟩,
⟨306,7,32767,[566433,693379,144713]⟩,
⟨226,1,32767,[246945,398467,689513]⟩]
theorem checked25 : batch25.all check = true := by decide +kernel
def batch26 : List Call := [
⟨226,2,32767,[398497,246915,689514]⟩,
⟨310,9,24575,[832673,963715,329130]⟩,
⟨310,11,28671,[566433,832643,329099]⟩,
⟨310,13,24575,[832673,566403,329131]⟩,
⟨119,7,20479,[566433,693379,1058220]⟩,
⟨314,13,16383,[832673,546019]⟩,
⟨285,14,32765,[963745,681187,959777]⟩,
⟨265,12,32759,[693409,955619,963715]⟩,
⟨315,9,32767,[832673,959715,546084]⟩,
⟨268,7,65511,[566433,672995,816420,693379]⟩,
⟨316,0,61375,[144545,13539,419108,671110]⟩,
⟨269,15,126887,[9377,152803,259364,540038,144515]⟩,
⟨317,13,32767,[832673,546019,947524]⟩,
⟨318,0,61375,[144545,13539,415044,671110]⟩,
⟨319,12,32767,[693409,955619,546148]⟩,
⟨270,11,65511,[566433,816355,681316,832643]⟩,
⟨320,0,61375,[144545,13539,423268,671110]⟩,
⟨271,15,126887,[9377,152803,267620,540038,144515]⟩,
⟨152,12,28671,[693409,955619,599428]⟩,
⟨321,9,24575,[832673,959715,576932]⟩,
⟨322,5,53183,[246945,17635,503204,671110]⟩,
⟨282,11,32735,[566433,816355,959813]⟩,
⟨289,11,32735,[566433,816355,955749]⟩,
⟨323,0,28607,[144545,13539,671110]⟩,
⟨272,4,61367,[144545,419043,671110,398467]⟩,
⟨316,0,61375,[144545,13539,671110,419108]⟩,
⟨318,0,61375,[144545,13539,671110,415044]⟩,
⟨320,0,61375,[144545,13539,671110,423268]⟩,
⟨322,5,53183,[246945,17635,671110,503204]⟩,
⟨41,1,61247,[246945,423139,671110,967975]⟩,
⟨295,1,61247,[246945,423139,671110,963943]⟩,
⟨324,0,61375,[144545,13539,671110,832841]⟩]
theorem checked26 : batch26.all check = true := by decide +kernel
def batch27 : List Call := [
⟨325,0,94139,[144545,13539,671110,832841,138722]⟩,
⟨274,9,225203,[832673,959715,138630,144713,671202,963715]⟩,
⟨274,1,225083,[246945,423139,671110,693577,138722,963943]⟩,
⟨273,1,126903,[246945,423139,671110,693577,398467]⟩,
⟨276,1,126783,[246945,423139,671110,693577,963943]⟩,
⟨193,4,61375,[144545,419043,671110,558441]⟩,
⟨326,5,53183,[246945,17635,671110,1007017]⟩,
⟨156,5,61375,[246945,17635,671110,562538]⟩,
⟨236,0,53183,[144545,13539,671110,755114]⟩,
⟨327,5,53183,[246945,17635,671110,617898]⟩,
⟨328,5,53183,[246945,17635,671110,890283]⟩,
⟨329,5,53183,[246945,17635,671110,896427]⟩,
⟨40,1,32639,[246945,423139,967975]⟩,
⟨294,1,32639,[246945,423139,963943]⟩,
⟨330,0,32767,[144545,13539,832841]⟩,
⟨324,8,49147,[693409,541923,247113,671170]⟩,
⟨275,9,65527,[832673,959715,144713,963715]⟩,
⟨324,0,61375,[144545,13539,832841,671110]⟩,
⟨275,1,65407,[246945,423139,693577,963943]⟩,
⟨192,4,32767,[144545,419043,558441]⟩,
⟨331,13,24575,[832673,546019,511401]⟩,
⟨326,5,53183,[246945,17635,1007017,671110]⟩,
⟨155,6,32767,[398497,160995,558442]⟩,
⟨332,13,28671,[832673,546019,83338]⟩,
⟨235,8,24575,[693409,541923,214442]⟩,
⟨333,12,24575,[693409,955619,445866]⟩,
⟨327,5,53183,[246945,17635,617898,671110]⟩,
⟨334,13,28671,[832673,546019,312715]⟩,
⟨278,12,61431,[693409,955619,193931,963715]⟩,
⟨335,13,24575,[832673,546019,349611]⟩,
⟨336,7,57311,[566433,672995,497067,955717]⟩,
⟨328,5,53183,[246945,17635,890283,671110]⟩]
theorem checked27 : batch27.all check = true := by decide +kernel
def batch28 : List Call := [
⟨337,8,24575,[693409,541923,495019]⟩,
⟨329,5,53183,[246945,17635,896427,671110]⟩,
⟨338,9,16383,[832673,951587]⟩,
⟨279,14,32765,[963745,685347,955617]⟩,
⟨339,9,32767,[832673,951587,554212]⟩,
⟨340,1,61375,[246945,415011,25828,671110]⟩,
⟨61,1,126783,[246945,415011,25828,671110,972103]⟩,
⟨61,5,126399,[246945,25891,414948,671110,972137]⟩,
⟨60,2,65407,[398497,263459,165092,968007]⟩,
⟨60,6,65023,[398497,165155,263396,968041]⟩,
⟨341,8,32767,[693409,550179,951620]⟩,
⟨280,10,65533,[963745,820515,677188,959713]⟩,
⟨280,7,65503,[566433,677155,820548,959845]⟩,
⟨342,4,61375,[144545,410915,25924,671110]⟩,
⟨75,4,125887,[144545,410915,25924,671110,836935]⟩,
⟨75,5,126399,[246945,25891,410948,671110,972137]⟩,
⟨74,3,64511,[9377,255267,165188,697671]⟩,
⟨74,6,65023,[398497,165155,255300,968041]⟩,
⟨317,12,32767,[693409,947491,546148]⟩,
⟨125,9,28671,[832673,951587,599428]⟩,
⟨284,7,32735,[566433,677155,955717]⟩,
⟨288,7,32735,[566433,677155,959845]⟩,
⟨343,5,28607,[246945,25891,671110]⟩,
⟨340,1,61375,[246945,415011,671110,25828]⟩,
⟨342,4,61375,[144545,410915,671110,25924]⟩,
⟨318,1,61375,[246945,415011,671110,13668]⟩,
⟨129,5,61375,[246945,25891,671110,689479]⟩,
⟨344,5,61375,[246945,25891,671110,693607]⟩,
⟨345,5,94142,[246945,25891,671110,693607,138720]⟩,
⟨91,5,60863,[246945,25891,671110,972137]⟩,
⟨179,5,61375,[246945,25891,671110,562538]⟩,
⟨128,5,32767,[246945,25891,689479]⟩]
theorem checked28 : batch28.all check = true := by decide +kernel
def batch29 : List Call := [
⟨346,5,32767,[246945,25891,693607]⟩,
⟨344,12,49150,[693409,947491,247143,671168]⟩,
⟨281,2,65405,[398497,263459,963943,423137]⟩,
⟨344,5,61375,[246945,25891,693607,671110]⟩,
⟨90,6,32255,[398497,165155,968041]⟩,
⟨178,6,32767,[398497,165155,558442]⟩,
⟨347,9,28671,[832673,951587,312714]⟩,
⟨348,6,28671,[398497,165155,771467]⟩,
⟨314,8,16383,[693409,546115]⟩,
⟨338,12,16383,[693409,951651]⟩,
⟨198,8,12287,[693409,599427]⟩,
⟨338,13,16383,[832673,951524]⟩,
⟨314,9,16383,[832673,546084]⟩,
⟨338,8,16383,[693409,951620]⟩,
⟨314,12,16383,[693409,546148]⟩,
⟨198,9,12287,[832673,599428]⟩,
⟨264,7,16351,[566433,955717]⟩,
⟨264,11,16351,[566433,955749]⟩,
⟨349,0,12223,[144545,671110]⟩,
⟨297,0,28607,[144545,671110,9347]⟩,
⟨323,0,28607,[144545,671110,13539]⟩,
⟨343,5,28607,[246945,671110,25891]⟩,
⟨323,5,28607,[246945,671110,13635]⟩,
⟨343,0,28607,[144545,671110,25955]⟩,
⟨343,1,28607,[246945,671110,25828]⟩,
⟨323,4,28607,[144545,671110,13604]⟩,
⟨343,4,28607,[144545,671110,25924]⟩,
⟨323,1,28607,[246945,671110,13668]⟩,
⟨222,0,28607,[144545,671110,562471]⟩,
⟨245,0,28607,[144545,671110,558407]⟩,
⟨350,4,28607,[144545,671110,832871]⟩,
⟨351,4,44990,[144545,671110,832871,138688]⟩]
theorem checked29 : batch29.all check = true := by decide +kernel
def batch30 : List Call := [
⟨299,12,110526,[693409,138630,247143,671168,963715]⟩,
⟨345,5,110526,[246945,671110,693607,138688,25891]⟩,
⟨325,5,110526,[246945,671110,693607,138688,13635]⟩,
⟨325,4,110526,[144545,671110,832871,138688,13604]⟩,
⟨345,4,110526,[144545,671110,832871,138688,25924]⟩,
⟨299,4,110526,[144545,671110,832871,138688,566601]⟩,
⟨298,4,61375,[144545,671110,832871,398467]⟩,
⟨295,1,61247,[246945,671110,963943,423139]⟩,
⟨344,5,61375,[246945,671110,693607,25891]⟩,
⟨324,5,61375,[246945,671110,693607,13635]⟩,
⟨328,5,44991,[246945,671110,693607,83395]⟩,
⟨324,4,61375,[144545,671110,832871,13604]⟩,
⟨344,4,61375,[144545,671110,832871,25924]⟩,
⟨295,0,59327,[144545,671110,566631,423268]⟩,
⟨307,0,61375,[144545,671110,566631,832841]⟩,
⟨204,4,44991,[144545,671110,832871,599497]⟩,
⟨204,5,44991,[246945,671110,693607,599498]⟩,
⟨350,0,28607,[144545,671110,832841]⟩,
⟨245,1,28607,[246945,671110,689513]⟩,
⟨222,1,28607,[246945,671110,828778]⟩,
⟨221,15,16383,[9377,558375]⟩,
⟨244,0,16383,[144545,558407]⟩,
⟨352,4,16383,[144545,832871]⟩,
⟨350,12,24574,[693409,247143,671136]⟩,
⟨293,2,32637,[398497,963943,423137]⟩,
⟨294,14,32765,[963745,247143,959777]⟩,
⟨306,11,32767,[566433,144743,832643]⟩,
⟨294,1,32639,[246945,963943,423139]⟩,
⟨346,5,32767,[246945,693607,25891]⟩,
⟨330,5,32767,[246945,693607,13635]⟩,
⟨203,5,28671,[246945,693607,120195]⟩,
⟨335,13,24575,[832673,144743,628131]⟩]
theorem checked30 : batch30.all check = true := by decide +kernel
def batch31 : List Call := [
⟨330,4,32767,[144545,832871,13604]⟩,
⟨346,4,32767,[144545,832871,25924]⟩,
⟨294,0,30719,[144545,566631,423268]⟩,
⟨203,4,28671,[144545,832871,120196]⟩,
⟨294,11,32735,[566433,144743,959813]⟩,
⟨293,15,30687,[9377,566631,423269]⟩,
⟨350,4,28607,[144545,832871,671110]⟩,
⟨306,0,32767,[144545,566631,832841]⟩,
⟨203,12,24575,[693409,247143,120233]⟩,
⟨203,13,24575,[832673,144743,120234]⟩,
⟨353,4,12287,[144545,910727]⟩,
⟨310,14,28671,[963745,329095,693379]⟩,
⟨332,8,28671,[693409,83335,546115]⟩,
⟨347,12,28671,[693409,312711,951651]⟩,
⟨348,3,28671,[9377,771463,165188]⟩,
⟨334,12,28671,[693409,312711,546148]⟩,
⟨352,0,16383,[144545,832841]⟩,
⟨244,1,16383,[246945,689513]⟩,
⟨353,0,12287,[144545,910729]⟩,
⟨221,2,16383,[398497,689514]⟩,
⟨353,1,12287,[246945,910730]⟩,
⟨353,5,12287,[246945,910731]⟩,
⟨354,0,8191,[152801]⟩,
⟨2,10,16381,[959713,967809]⟩,
⟨264,14,16381,[955617,963745]⟩,
⟨314,11,16383,[546017,832643]⟩,
⟨149,13,16383,[816353,558243]⟩,
⟨355,0,16383,[152801,21795]⟩,
⟨20,10,32765,[959713,820515,967809]⟩,
⟨279,14,32765,[955617,685347,963745]⟩,
⟨65,9,32759,[824545,951587,967843]⟩,
⟨175,9,32767,[824545,951587,558244]⟩]
theorem checked31 : batch31.all check = true := by decide +kernel
def batch32 : List Call := [
⟨356,0,32767,[152801,21795,415044]⟩,
⟨9,13,65517,[816353,554275,947524,836737]⟩,
⟨280,10,65533,[959713,820515,677188,963745]⟩,
⟨9,4,64383,[160993,410915,25924,836935]⟩,
⟨280,2,65407,[423137,263459,156996,963943]⟩,
⟨357,12,32767,[681185,947491,546148]⟩,
⟨5,14,65517,[955617,685347,816484,971905]⟩,
⟨358,0,32767,[152801,21795,505220]⟩,
⟨134,6,28671,[419041,165155,304516]⟩,
⟨359,6,28671,[419041,165155,310660]⟩,
⟨26,2,61311,[423137,263459,183684,968007]⟩,
⟨332,11,24575,[546017,812323,751012]⟩,
⟨357,5,32767,[259297,25891,152901]⟩,
⟨360,0,32767,[152801,21795,267621]⟩,
⟨361,9,28671,[824545,951587,720261]⟩,
⟨362,6,45055,[419041,165155,81285,665034]⟩,
⟨20,2,32639,[423137,263459,968007]⟩,
⟨279,1,32639,[267489,415011,963943]⟩,
⟨65,6,32255,[419041,165155,968041]⟩,
⟨175,6,32767,[419041,165155,558442]⟩,
⟨358,11,32767,[546017,812323,505226]⟩,
⟨134,9,28671,[824545,951587,304522]⟩,
⟨359,9,28671,[824545,951587,310666]⟩,
⟨332,0,24575,[152801,21795,751018]⟩,
⟨363,6,28671,[419041,165155,714123]⟩,
⟨68,9,61431,[824545,951587,75147,967843]⟩,
⟨361,6,28671,[419041,165155,720267]⟩,
⟨364,11,24575,[546017,812323,333227]⟩,
⟨24,10,57341,[959713,820515,103851,967809]⟩,
⟨135,8,53247,[672993,550179,456107,1000836]⟩,
⟨365,2,57215,[423137,263459,607659,968007]⟩,
⟨366,0,16383,[152801,17731]⟩]
theorem checked32 : batch32.all check = true := by decide +kernel
def batch33 : List Call := [
⟨30,10,32765,[959713,816451,967809]⟩,
⟨282,10,32765,[959713,816451,963745]⟩,
⟨285,12,32759,[681185,959811,963715]⟩,
⟨151,10,32767,[959713,816451,689316]⟩,
⟨367,0,32767,[152801,17731,419108]⟩,
⟨368,0,32767,[152801,17731,423268]⟩,
⟨369,8,28671,[672993,546115,1006980]⟩,
⟨370,0,24575,[152801,17731,497060]⟩,
⟨277,14,57341,[955617,673091,890276,963745]⟩,
⟨312,15,53247,[13537,161091,292260,488837]⟩,
⟨287,1,57215,[267489,419139,75172,963943]⟩,
⟨160,8,53247,[672993,546115,1009060,341385]⟩,
⟨371,0,24575,[152801,17731,503204]⟩,
⟨372,6,32767,[419041,152899,25893]⟩,
⟨367,6,32767,[419041,152899,17765]⟩,
⟨332,8,28671,[672993,546115,890245]⟩,
⟨373,8,28671,[672993,546115,896389]⟩,
⟨374,4,53247,[160993,423235,298373,576937]⟩,
⟨158,0,24575,[152801,17731,341413]⟩,
⟨375,0,24575,[152801,17731,347557]⟩,
⟨285,2,32639,[423137,259395,963943]⟩,
⟨282,4,31743,[160993,423235,566601]⟩,
⟨151,4,32767,[160993,423235,558441]⟩,
⟨158,8,28671,[672993,546115,341385]⟩,
⟨375,8,28671,[672993,546115,347529]⟩,
⟨332,0,24575,[152801,17731,890281]⟩,
⟨373,0,24575,[152801,17731,896425]⟩,
⟨30,4,31743,[160993,423235,968042]⟩,
⟨371,8,28671,[672993,546115,503179]⟩,
⟨376,11,24575,[546017,824643,304555]⟩,
⟨369,0,24575,[152801,17731,1007019]⟩,
⟨377,0,16383,[152801,25955]⟩]
theorem checked33 : batch33.all check = true := by decide +kernel
def batch34 : List Call := [
⟨27,10,32765,[959713,812387,967809]⟩,
⟨284,14,32765,[955617,677219,963745]⟩,
⟨123,9,32767,[824545,947555,558244]⟩,
⟨372,0,32767,[152801,25955,419108]⟩,
⟨378,0,32767,[152801,25955,415044]⟩,
⟨11,4,64383,[160993,415075,25924,836935]⟩,
⟨185,12,28671,[681185,951651,595332]⟩,
⟨334,11,24575,[546017,820579,738724]⟩,
⟨379,0,32767,[152801,25955,263461]⟩,
⟨357,0,32767,[152801,25955,259397]⟩,
⟨347,12,28671,[681185,951651,861573]⟩,
⟨380,11,24575,[546017,820579,988581]⟩,
⟨18,10,57341,[959713,812387,611749,967809]⟩,
⟨381,2,57215,[423137,255331,87461,968007]⟩,
⟨31,2,32639,[423137,255331,968007]⟩,
⟨317,0,32767,[152801,25955,832841]⟩,
⟨79,15,30719,[13537,165219,697705]⟩,
⟨181,12,28671,[681185,951651,71049]⟩,
⟨364,11,24575,[546017,820579,103849]⟩,
⟨376,11,24575,[546017,820579,476586]⟩,
⟨382,0,16383,[152801,116099]⟩,
⟨383,0,24575,[152801,116099,945577]⟩,
⟨233,3,12287,[17633,341379]⟩,
⟨384,3,12287,[17633,347523]⟩,
⟨375,3,28671,[17633,347523,152868]⟩,
⟨385,11,20479,[546017,900483,804260]⟩,
⟨333,1,28671,[267489,445827,693577]⟩,
⟨386,7,20479,[541921,761219,239017]⟩,
⟨387,7,20479,[541921,761219,394666]⟩,
⟨189,9,16383,[824545,558244]⟩,
⟨366,3,16383,[17633,152868]⟩,
⟨388,0,16383,[152801,415044]⟩]
theorem checked34 : batch34.all check = true := by decide +kernel
def batch35 : List Call := [
⟨7,13,32749,[816353,947524,836737]⟩,
⟨288,10,32765,[959713,677188,963745]⟩,
⟨122,13,32767,[816353,947524,558243]⟩,
⟨356,0,32767,[152801,415044,21795]⟩,
⟨378,0,32767,[152801,415044,25955]⟩,
⟨181,3,28671,[17633,165188,341379]⟩,
⟨370,0,24575,[152801,415044,58787]⟩,
⟨378,11,32767,[546017,685380,947493]⟩,
⟨360,1,32767,[267489,21828,152933]⟩,
⟨348,3,28671,[17633,165188,497029]⟩,
⟨389,0,24575,[152801,415044,300453]⟩,
⟨7,4,31615,[160993,25924,836935]⟩,
⟨288,2,32639,[423137,156996,963943]⟩,
⟨122,4,32767,[160993,25924,558441]⟩,
⟨181,8,28671,[672993,951620,341385]⟩,
⟨370,11,24575,[546017,685380,58793]⟩,
⟨389,11,24575,[546017,685380,300459]⟩,
⟨390,11,16383,[546017,681316]⟩,
⟨3,13,32749,[816353,955748,836737]⟩,
⟨289,14,32765,[955617,816484,963745]⟩,
⟨289,13,32751,[816353,955748,566403]⟩,
⟨150,13,32767,[816353,955748,558243]⟩,
⟨357,12,32767,[681185,546148,947491]⟩,
⟨368,0,32767,[152801,423268,17731]⟩,
⟨191,2,28671,[423137,152932,279939]⟩,
⟨334,11,24575,[546017,681316,861603]⟩,
⟨357,11,32767,[546017,681316,947493]⟩,
⟨368,2,32767,[423137,152932,17733]⟩,
⟨334,12,28671,[681185,546148,861573]⟩,
⟨191,0,24575,[152801,423268,279973]⟩,
⟨34,2,32639,[423137,152932,968007]⟩,
⟨290,3,30591,[17633,161124,693607]⟩]
theorem checked35 : batch35.all check = true := by decide +kernel
def batch36 : List Call := [
⟨315,0,32767,[152801,423268,832841]⟩,
⟨158,12,28671,[681185,546148,71049]⟩,
⟨158,11,24575,[546017,681316,71081]⟩,
⟨34,0,30719,[152801,423268,697706]⟩,
⟨389,11,24575,[546017,681316,447914]⟩,
⟨391,0,16383,[152801,505220]⟩,
⟨358,0,32767,[152801,505220,21795]⟩,
⟨250,3,12287,[17633,218500]⟩,
⟨392,8,12287,[672993,1006980]⟩,
⟨359,6,28671,[419041,310660,165155]⟩,
⟨369,8,28671,[672993,1006980,546115]⟩,
⟨393,8,20479,[672993,1006980,660899]⟩,
⟨45,2,28543,[423137,183684,968007]⟩,
⟨331,0,28671,[152801,511364,832841]⟩,
⟨394,8,20479,[672993,1006980,390569]⟩,
⟨377,11,16383,[546017,947493]⟩,
⟨390,0,16383,[152801,259397]⟩,
⟨395,0,16383,[152801,267621]⟩,
⟨32,10,32765,[959713,542053,967809]⟩,
⟨291,12,32733,[681185,816485,693409]⟩,
⟨319,11,32767,[546017,955749,832643]⟩,
⟨32,7,32735,[541921,959845,697507]⟩,
⟨360,0,32767,[152801,267621,21795]⟩,
⟨367,6,32767,[419041,17765,152899]⟩,
⟨191,1,28671,[267489,152933,439683]⟩,
⟨380,11,24575,[546017,955749,845219]⟩,
⟨367,3,32767,[17633,419173,152868]⟩,
⟨360,1,32767,[267489,152933,21828]⟩,
⟨191,0,24575,[152801,267621,439716]⟩,
⟨32,2,32639,[423137,13669,968007]⟩,
⟨291,4,30591,[160993,259429,832871]⟩,
⟨319,0,32767,[152801,267621,832841]⟩]
theorem checked36 : batch36.all check = true := by decide +kernel
def batch37 : List Call := [
⟨32,15,30719,[13537,423269,697705]⟩,
⟨191,14,28671,[955617,546149,439689]⟩,
⟨191,11,24575,[546017,955749,439722]⟩,
⟨353,4,12287,[160993,292229]⟩,
⟨396,4,12287,[160993,298373]⟩,
⟨321,10,28671,[959713,576901,832643]⟩,
⟨361,9,28671,[824545,720261,951587]⟩,
⟨373,8,28671,[672993,896389,546115]⟩,
⟨397,4,20479,[160993,298373,529827]⟩,
⟨371,3,28671,[17633,503173,152868]⟩,
⟨337,15,28671,[13537,494981,693577]⟩,
⟨398,13,20479,[816353,707973,533929]⟩,
⟨399,0,20479,[152801,355717,808362]⟩,
⟨362,6,53247,[419041,81285,665002,165155]⟩,
⟨2,2,16255,[423137,968007]⟩,
⟨264,1,16255,[267489,963943]⟩,
⟨314,0,16383,[152801,832841]⟩,
⟨149,4,16383,[160993,558441]⟩,
⟨382,11,16383,[546017,116105]⟩,
⟨233,8,12287,[672993,341385]⟩,
⟨384,8,12287,[672993,347529]⟩,
⟨189,6,16383,[419041,558442]⟩,
⟨391,11,16383,[546017,505226]⟩,
⟨250,8,12287,[672993,218506]⟩,
⟨392,3,12287,[17633,1006986]⟩,
⟨353,13,12287,[816353,292235]⟩,
⟨396,13,12287,[816353,298379]⟩,
⟨400,4,8191,[165185]⟩,
⟨46,10,16381,[951617,967809]⟩,
⟨338,10,16383,[951617,832643]⟩,
⟨120,14,16383,[947521,689315]⟩,
⟨355,15,16383,[21825,152803]⟩]
theorem checked37 : batch37.all check = true := by decide +kernel
def batch38 : List Call := [
⟨401,9,16383,[820545,951587]⟩,
⟨58,10,32765,[951617,820515,967809]⟩,
⟨58,9,32759,[820545,951587,967843]⟩,
⟨173,9,32767,[820545,951587,558244]⟩,
⟨402,4,32767,[165185,410915,21732]⟩,
⟨70,13,65519,[812353,554275,951524,967844]⟩,
⟨70,4,64511,[165185,410915,21732,968042]⟩,
⟨378,12,32767,[685377,947491,546148]⟩,
⟨147,6,28671,[410945,165155,316804]⟩,
⟨347,10,24575,[951617,820515,738724]⟩,
⟨402,6,32767,[410945,165155,21733]⟩,
⟨378,14,32767,[947521,685347,546149]⟩,
⟨347,9,28671,[820545,951587,738693]⟩,
⟨147,4,24575,[165185,410915,316837]⟩,
⟨339,4,32767,[165185,410915,832871]⟩,
⟨134,9,28671,[820545,951587,476551]⟩,
⟨134,10,24575,[951617,820515,476583]⟩,
⟨78,6,32255,[410945,165155,968041]⟩,
⟨78,4,31743,[165185,410915,968042]⟩,
⟨403,6,28671,[410945,165155,726411]⟩,
⟨64,9,61431,[820545,951587,103819,967843]⟩,
⟨403,4,24575,[165185,410915,726443]⟩,
⟨404,15,16383,[21825,165219]⟩,
⟨69,10,32765,[951617,812387,967809]⟩,
⟨121,10,32767,[951617,812387,689316]⟩,
⟨405,4,32767,[165185,415075,21732]⟩,
⟨379,3,32767,[25921,263523,152868]⟩,
⟨348,4,24575,[165185,415075,58788]⟩,
⟨402,15,32767,[21825,165219,410853]⟩,
⟨405,15,32767,[21825,165219,415013]⟩,
⟨406,4,24575,[165185,415075,300453]⟩,
⟨56,10,57341,[951617,812387,611749,967809]⟩]
theorem checked38 : batch38.all check = true := by decide +kernel
def batch39 : List Call := [
⟨407,10,40959,[951617,812387,611749,474567]⟩,
⟨121,15,32767,[21825,165219,558375]⟩,
⟨363,4,24575,[165185,415075,849319]⟩,
⟨69,15,30719,[21825,165219,697705]⟩,
⟨403,4,24575,[165185,415075,583081]⟩,
⟨250,0,12287,[156993,112003]⟩,
⟨172,10,16383,[951617,689316]⟩,
⟨404,4,16383,[165185,21732]⟩,
⟨377,3,16383,[25921,152868]⟩,
⟨388,2,16383,[415041,152932]⟩,
⟨259,5,12287,[255297,456068]⟩,
⟨401,1,16383,[263489,165093]⟩,
⟨408,4,16383,[165185,255269]⟩,
⟨72,10,32765,[951617,550181,967809]⟩,
⟨341,7,32767,[550209,951589,693379]⟩,
⟨72,7,32735,[550209,951589,697507]⟩,
⟨356,15,32767,[21825,415013,152803]⟩,
⟨405,15,32767,[21825,415013,165219]⟩,
⟨185,7,28671,[550209,951589,730499]⟩,
⟨147,4,24575,[165185,255269,456099]⟩,
⟨405,2,32767,[415041,21797,165092]⟩,
⟨356,2,32767,[415041,21797,152932]⟩,
⟨147,5,28671,[255297,165157,456068]⟩,
⟨185,10,24575,[951617,550181,730532]⟩,
⟨72,5,32255,[255297,165157,697639]⟩,
⟨341,4,32767,[165185,255269,832871]⟩,
⟨185,5,28671,[255297,165157,730503]⟩,
⟨147,10,24575,[951617,550181,456103]⟩,
⟨72,4,31743,[165185,255269,968042]⟩,
⟨147,7,28671,[550209,951589,456075]⟩,
⟨185,4,24575,[165185,255269,730539]⟩,
⟨377,14,16383,[947521,546149]⟩]
theorem checked39 : batch39.all check = true := by decide +kernel
def batch40 : List Call := [
⟨353,1,12287,[263489,202117]⟩,
⟨120,3,16383,[25921,689447]⟩,
⟨338,4,16383,[165185,832871]⟩,
⟨250,8,12287,[677185,112007]⟩,
⟨172,4,16383,[165185,558441]⟩,
⟨353,9,12287,[820545,202121]⟩,
⟨46,4,15359,[165185,968042]⟩,
⟨259,7,12287,[550209,456075]⟩]
theorem checked40 : batch40.all check = true := by decide +kernel
def batches : List (List Call) := [batch0,batch1,batch2,batch3,batch4,batch5,batch6,batch7,batch8,batch9,batch10,batch11,batch12,batch13,batch14,batch15,batch16,batch17,batch18,batch19,batch20,batch21,batch22,batch23,batch24,batch25,batch26,batch27,batch28,batch29,batch30,batch31,batch32,batch33,batch34,batch35,batch36,batch37,batch38,batch39,batch40]
theorem all_checked : batches.all (fun b => b.all check) = true := by
  simp only [batches,List.all_cons,List.all_nil,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,checked10,checked11,checked12,checked13,checked14,checked15,checked16,checked17,checked18,checked19,checked20,checked21,checked22,checked23,checked24,checked25,checked26,checked27,checked28,checked29,checked30,checked31,checked32,checked33,checked34,checked35,checked36,checked37,checked38,checked39,checked40] <;> rfl
theorem all_calls {b c} (hb : b ∈ batches) (hc : c ∈ b) (x : Board) :
    (select c.live (physical x ((src c).map (fun v => word v x)) c.ops)).Perm
      ((dst c).map (fun v => word v x)) :=
  replay (List.all_eq_true.mp (List.all_eq_true.mp all_checked b hb) c hc) x
theorem all_functional {b c} (hb : b ∈ batches) (hc : c ∈ b) :
    (select c.live (physicalF ((src c).map word) c.ops)).Perm ((dst c).map word) :=
  functionalReplay (List.all_eq_true.mp (List.all_eq_true.mp all_checked b hb) c hc)
end PEqualNP.Outside.L_meta_9750.Symbolic
