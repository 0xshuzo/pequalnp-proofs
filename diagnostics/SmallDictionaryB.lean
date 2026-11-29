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
end PEqualNP.Outside.L_meta_9750.Symbolic
