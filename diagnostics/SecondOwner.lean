import PEqualNP.Defs
namespace EarlyOwners9822
def truth (r : Nat) : Bool := (r.testBit 1 && r.testBit 2) || (r.testBit 3 && r.testBit 4) || (r.testBit 0 && r.testBit 4) || (r.testBit 0 && r.testBit 5) || (r.testBit 1 && r.testBit 6) || (r.testBit 2 && r.testBit 7) || (r.testBit 3 && r.testBit 8) || (r.testBit 4 && r.testBit 9) || (r.testBit 5 && r.testBit 7) || (r.testBit 7 && r.testBit 9) || (r.testBit 6 && r.testBit 9) || (r.testBit 6 && r.testBit 8) || (r.testBit 5 && r.testBit 8)
def packed (w i : Nat) : Nat := (w >>> (10*i)) % 1024
def apart (A B : Nat) : Bool := A &&& B == 0
def inside (A B : Nat) : Bool := A &&& B == A
def face (u a b : Nat) := truth (u ||| a ||| b)
def witness (U A w : Nat) : Bool :=
  let u := packed w 0; let a := packed w 1; let b := packed w 2; let c := packed w 3
  let x := packed w 4; let y := packed w 5; let z := packed w 6
  inside u U && inside a A && inside b A && inside c A &&
  apart x (U ||| A) && apart y (U ||| A) && apart z (U ||| A) &&
  (face u a x != face u b x) && (face u a y != face u c y) && (face u b z != face u c z)
theorem three (H : Nat → Bool) (D : Nat → Bool → Bool) (u a b c x y z : Nat)
    (ok : ∀ p∈[a,b,c], ∀ r∈[x,y,z], D r (H p)=face u p r)
    (p : face u a x ≠ face u b x) (q : face u a y ≠ face u c y) (r : face u b z ≠ face u c z) : False := by
  have h (i j v : Nat) (ha : i∈[a,b,c]) (hb : j∈[a,b,c]) (hv : v∈[x,y,z]) (e : H i=H j) :
      face u i v=face u j v := by rw [←ok i ha v hv,←ok j hb v hv,e]
  have ab : H a≠H b := fun e => p (h _ _ _ (by simp) (by simp) (by simp) e)
  have ac : H a≠H c := fun e => q (h _ _ _ (by simp) (by simp) (by simp) e)
  have bc : H b≠H c := fun e => r (h _ _ _ (by simp) (by simp) (by simp) e)
  cases ha : H a <;> cases hb : H b <;> cases hc : H c <;> simp_all
def edges : List Nat := [6, 17, 24, 33, 66, 132, 160, 264, 288, 320, 528, 576, 640]
def goodPair (A : Nat) := edges.any (fun p => inside p A)
def exceptional (U A : Nat) := (U==48 || U==272) && A==9
def trivial (A : Nat) := A==0 || (A &&& (A-1))==0
def values1 : Array Nat := #[0x0,0x4040040200200000,0x2040020200400000,0x4020040400200000,0x2020020400400000,0x4200040800200000,0x2200020800400000,0x10200100800800000,0x4040040200200000,0x2040020200400000,0x8200080801000000,0x4020040400200000,0x2020020400400000,0x80008021000400000,0x2008101000800000,0x2040020200400000,0x2008081001000000,0x2020020400400000,0x2008801002000000,0x2200020800400000,0x10200100800800000,0x2040020200400000,0x8200080801000000,0x2020020400400000,0x20010042000200000,0x4010102000800000,0x4040040200200000,0x4010082001000000,0x4020040400200000,0x2010022004000000,0x2008101000800000,0x2008081001000000,0x4020044000200000,0x2020024000400000,0x20020084001000000,0x4020040400200000,0x2020020400400000,0x4020044008000000,0x20010042000200000,0x4010082001000000,0x4020040400200000,0x4040048000200000,0x2040028000400000,0x40040108000800000,0x4040040200200000,0x2040020200400000,0x10040808002000000,0x4200040800200000,0x2200020800400000,0x10200100800800000,0x4040040200200000,0x2040020200400000,0x8040088010000000,0x4020044000200000,0x2020024000400000]
def index1 : Nat → Nat
 | 0 => 0xc000b000a000000090008000700000006000500000000000000000000000000040003000000000002000100000000000000000000
 | 1 => 0x170000001600000015000000140000001300000012000000000000000000000011000000100000000f0000000e0000000d00000000
 | 2 => 0x1c001b00000000001a00190000000000180000
 | 3 => 0x1f000000000000001e000000000000001d
 | 4 => 0x240023002200000000000000000000002100200000
 | 5 => 0x0
 | 6 => 0x28002700000000000000000000000000260025
 | 7 => 0x0
 | 8 => 0x330032003100000030002f002e000000000000000000000000000000000000002d002c002b0000002a00290000
 | 9 => 0x0
 | 10 => 0x0
 | 11 => 0x0
 | 12 => 0x3600350034
 | 13 => 0x0
 | 14 => 0x0
 | 15 => 0x0
 | _ => 0
def check1 (a : Nat) := !apart a 1 || trivial a || goodPair a || exceptional 1 a || witness 1 a ((values1[(index1 (a/64) >>> (8*(a%64)))%256]?).getD 0)
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8000 in
theorem page1_0 : ∀ a : Fin 64, check1 (0+a.val)=true := by decide +kernel
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8000 in
theorem page1_1 : ∀ a : Fin 64, check1 (64+a.val)=true := by decide +kernel
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8000 in
theorem page1_2 : ∀ a : Fin 64, check1 (128+a.val)=true := by decide +kernel
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8000 in
theorem page1_3 : ∀ a : Fin 64, check1 (192+a.val)=true := by decide +kernel
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8000 in
theorem page1_4 : ∀ a : Fin 64, check1 (256+a.val)=true := by decide +kernel
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8000 in
theorem page1_5 : ∀ a : Fin 64, check1 (320+a.val)=true := by decide +kernel
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8000 in
theorem page1_6 : ∀ a : Fin 64, check1 (384+a.val)=true := by decide +kernel
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8000 in
theorem page1_7 : ∀ a : Fin 64, check1 (448+a.val)=true := by decide +kernel
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8000 in
theorem page1_8 : ∀ a : Fin 64, check1 (512+a.val)=true := by decide +kernel
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8000 in
theorem page1_9 : ∀ a : Fin 64, check1 (576+a.val)=true := by decide +kernel
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8000 in
theorem page1_10 : ∀ a : Fin 64, check1 (640+a.val)=true := by decide +kernel
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8000 in
theorem page1_11 : ∀ a : Fin 64, check1 (704+a.val)=true := by decide +kernel
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8000 in
theorem page1_12 : ∀ a : Fin 64, check1 (768+a.val)=true := by decide +kernel
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8000 in
theorem page1_13 : ∀ a : Fin 64, check1 (832+a.val)=true := by decide +kernel
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8000 in
theorem page1_14 : ∀ a : Fin 64, check1 (896+a.val)=true := by decide +kernel
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8000 in
theorem page1_15 : ∀ a : Fin 64, check1 (960+a.val)=true := by decide +kernel
end EarlyOwners9822
