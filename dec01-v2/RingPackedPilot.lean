import Mathlib

namespace RingPacked

set_option maxRecDepth 100000
set_option maxHeartbeats 48000000

def cellWeight : ℕ → ℕ
  | 24 => 1
  | 34 => 1
  | 42 => 7
  | 46 => 7
  | 52 => 7
  | 56 => 7
  | 67 => 2
  | 77 => 2
  | 84 => 7
  | 87 => 5
  | 88 => 5
  | 94 => 7
  | 97 => 5
  | 98 => 5
  | 104 => 5
  | 114 => 5
  | 121 => 2
  | 122 => 5
  | 124 => 5
  | 131 => 2
  | 132 => 5
  | 134 => 5
  | 141 => 5
  | 144 => 3
  | 148 => 2
  | 151 => 5
  | 154 => 3
  | 158 => 2
  | _ => 0


def repeatBlock (span base : Nat) : Nat → Nat
  | 0 => base
  | k+1 => let v := repeatBlock span base k
           v ||| (v <<< (span*2^k))

def flag (r : Nat) (pos : Bool) : Nat :=
  let d := 2048 * 2^r
  let ones := 2^d - 1
  repeatBlock (2*d) (if pos then ones <<< d else ones) (8-r)

def valid := repeatBlock 2048 (2^1152-1) 9

def row (p j r : Nat) : Nat :=
  let d := 2048 * 2^r
  let lo := p &&& flag r false
  let hi := p &&& flag r true
  let c := hi >>> d
  let even := j%2=0
  let zero := if (j=0 ∨ j=10) ∧ r=0 then (lo ||| c) <<< 128
    else if (even ∧ r=0) ∨ (¬even ∧ r=8) then lo ||| (c <<< 128)
    else let v := if even then r-1 else r+1
         (lo &&& flag v false) ||| (((lo &&& flag v true) ||| c) <<< 128)
  let one := (hi ||| (lo <<< d)) <<< cellWeight (20*r+j)
  (zero ||| one) &&& valid

def run (s j0 : Nat) : Nat :=
  (List.range 180).foldl (fun p z =>
    let j := (j0+1+z/9)%20
    let r := if j%2=0 then z%9 else 8-z%9
    row p j r) (2^(2048*s))

def badMask := (List.range 9).foldl (fun v k =>
    v ||| ((2^31-1) <<< (32+128*k))) 0

def closing (s j : Nat) : Nat := ((run s j) >>> (2048*s)) &&& badMask

theorem sample : closing 0 0 = 0 := by decide +kernel

end RingPacked
