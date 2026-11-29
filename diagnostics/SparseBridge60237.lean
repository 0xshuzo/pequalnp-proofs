import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_60237
def op (d : Bool) (a b : ℕ) : ℕ := bif d then a ||| b else a &&& b
def addressBits : Nat := ([0x55000000000000,0x54000,0x5300000520,0x14684f0000000000000,0x4e0000,0x0,0x4d0000000000004c,0x12c04a00000,0x4900000488f1a2c4870,0xa0c0000000000000000,0x3f000000,0x3e000003d00f1,0xdba0000000000003900,0xe1bb60000035,0x1a3364c582f5cb56,0x2b0000000000002a000,0x2900a13a600000250,0x2446890a03e78e9,0xc000001b0068c982e58,0xa9426488901e3868c16,0x284880e182840608080] : List Nat).foldl (fun a b => (a <<< 76) ||| b) 0
def compactAddr (i : Nat) : Nat := (addressBits >>> (7 * i)) &&& 127
def inflateRows (w : Nat) : Nat := (BitVec.ofBoolListLE
  (List.ofFn (fun i : Fin 256 => w.testBit (compactAddr i.val)))).toNat
lemma inflate_bit (w i : Nat) : (inflateRows w).testBit i =
    (if i < 256 then w.testBit (compactAddr i) else false) := by
  change (BitVec.ofBoolListLE (List.ofFn (fun j : Fin 256 => w.testBit (compactAddr j.val)))).getLsbD i = _
  simp only [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  by_cases h : i < 256 <;> simp [h]
lemma inflate_xor (a b : Nat) : inflateRows (a ^^^ b) = inflateRows a ^^^ inflateRows b := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases h : j < 256 <;> simp [inflate_bit, Nat.testBit_xor, h]
lemma inflate_op (d : Bool) (a b : Nat) : inflateRows (op d a b) = op d (inflateRows a) (inflateRows b) := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases h : j < 256 <;> cases d <;> simp [inflate_bit,h,op,Nat.testBit_or,Nat.testBit_and]
end PEqualNP.Outside.L_meta_60237
