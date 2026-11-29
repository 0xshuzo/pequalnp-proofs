import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_17751.Endpoint
def first (A B : Nat) : Bool := (!(A.testBit 0) || B &&& 80 == B) && (!(A.testBit 1) || B &&& 48 == B) && (!(A.testBit 2) || B &&& 88 == B) && (!(A.testBit 3) || B &&& 36 == B) && (!(A.testBit 4) || B &&& 39 == B) && (!(A.testBit 5) || B &&& 26 == B) && (!(A.testBit 6) || B &&& 5 == B) && ((A.testBit 2 && B.testBit 4) || (A.testBit 4 && B.testBit 2))
def second (A B : Nat) : Bool := (!(A.testBit 0) || B &&& 80 == B) && (!(A.testBit 1) || B &&& 48 == B) && (!(A.testBit 2) || B &&& 72 == B) && (!(A.testBit 3) || B &&& 36 == B) && (!(A.testBit 4) || B &&& 35 == B) && (!(A.testBit 5) || B &&& 90 == B) && (!(A.testBit 6) || B &&& 37 == B) && ((A.testBit 5 && B.testBit 6) || (A.testBit 6 && B.testBit 5))
def edges (A B : Nat) : Nat := (if ((A.testBit 0 && B.testBit 4) || (A.testBit 4 && B.testBit 0)) then 256 else 0) + (if ((A.testBit 0 && B.testBit 6) || (A.testBit 6 && B.testBit 0)) then 512 else 0) + (if ((A.testBit 1 && B.testBit 4) || (A.testBit 4 && B.testBit 1)) then 1024 else 0) + (if ((A.testBit 1 && B.testBit 5) || (A.testBit 5 && B.testBit 1)) then 2048 else 0) + (if ((A.testBit 2 && B.testBit 3) || (A.testBit 3 && B.testBit 2)) then 4096 else 0) + (if ((A.testBit 2 && B.testBit 6) || (A.testBit 6 && B.testBit 2)) then 8192 else 0) + (if ((A.testBit 3 && B.testBit 5) || (A.testBit 5 && B.testBit 3)) then 16384 else 0) + (if ((A.testBit 4 && B.testBit 5) || (A.testBit 5 && B.testBit 4)) then 32768 else 0)
def freeArm (A : Nat) : Bool := (A &&& 5 == A) || (A &&& 12 == A) || (A &&& 17 == A) || (A &&& 26 == A) || (A &&& 35 == A) || (A &&& 36 == A) || (A &&& 48 == A) || (A &&& 66 == A) || (A &&& 72 == A) || (A &&& 80 == A) || (A &&& 96 == A)
def ent (w h : Nat) : Bool := w &&& h == w
def firstMenu : List Nat := [53248,34048,12288,8960]
def secondMenu : List Nat := [8704,28672,33536,51200]
def pop11 (k : Nat) : Nat := (if k.testBit 0 then 1 else 0) + (if k.testBit 1 then 1 else 0) + (if k.testBit 2 then 1 else 0) + (if k.testBit 3 then 1 else 0) + (if k.testBit 4 then 1 else 0) + (if k.testBit 5 then 1 else 0) + (if k.testBit 6 then 1 else 0) + (if k.testBit 7 then 1 else 0) + (if k.testBit 8 then 1 else 0) + (if k.testBit 9 then 1 else 0) + (if k.testBit 10 then 1 else 0)
def pop16 (k : Nat) : Nat := (if k.testBit 0 then 1 else 0) + (if k.testBit 1 then 1 else 0) + (if k.testBit 2 then 1 else 0) + (if k.testBit 3 then 1 else 0) + (if k.testBit 4 then 1 else 0) + (if k.testBit 5 then 1 else 0) + (if k.testBit 6 then 1 else 0) + (if k.testBit 7 then 1 else 0) + (if k.testBit 8 then 1 else 0) + (if k.testBit 9 then 1 else 0) + (if k.testBit 10 then 1 else 0) + (if k.testBit 11 then 1 else 0) + (if k.testBit 12 then 1 else 0) + (if k.testBit 13 then 1 else 0) + (if k.testBit 14 then 1 else 0) + (if k.testBit 15 then 1 else 0)
def missed (K : Nat) : Nat := (if !K.testBit 0 && !K.testBit 9 then 1 else 0) + (if !K.testBit 0 && !K.testBit 10 then 2 else 0) + (if !K.testBit 1 && !K.testBit 4 then 4 else 0) + (if !K.testBit 1 && !K.testBit 8 then 8 else 0) + (if !K.testBit 2 && !K.testBit 5 then 16 else 0) + (if !K.testBit 2 && !K.testBit 10 then 32 else 0) + (if !K.testBit 3 && !K.testBit 6 then 64 else 0) + (if !K.testBit 3 && !K.testBit 7 then 128 else 0) + (if !K.testBit 4 && !K.testBit 8 then 256 else 0) + (if !K.testBit 4 && !K.testBit 10 then 512 else 0) + (if !K.testBit 5 && !K.testBit 8 then 1024 else 0) + (if !K.testBit 5 && !K.testBit 9 then 2048 else 0) + (if !K.testBit 6 && !K.testBit 7 then 4096 else 0) + (if !K.testBit 6 && !K.testBit 10 then 8192 else 0) + (if !K.testBit 7 && !K.testBit 9 then 16384 else 0) + (if !K.testBit 8 && !K.testBit 9 then 32768 else 0)

def checkFirst (A B : Nat) : Bool := !first A B ||
  (firstMenu.any (ent (edges A B)) &&
    (!(ent 34048 (edges A B)) || !(freeArm A && freeArm B)))
def checkSecond (A B : Nat) : Bool := !second A B || secondMenu.any (ent (edges A B))
def profile (i j K : Nat) : Bool :=
  let a := firstMenu.getD i 0
  let b := secondMenu.getD j 0
  let m := a ||| b
  !(ent (missed K) m) || (pop11 K + 4 > pop16 m + 3) ||
    (a == 34048 && b == 28672 && pop11 K == 5 && pop16 m == 6 &&
      (K == 1067 || K == 1550 || K == 1578))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem arms0 : ∀ (l : Fin 16) (b : Fin 128), (checkFirst (0*16+l.val) b.val && checkSecond (0*16+l.val) b.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem arms1 : ∀ (l : Fin 16) (b : Fin 128), (checkFirst (1*16+l.val) b.val && checkSecond (1*16+l.val) b.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem arms2 : ∀ (l : Fin 16) (b : Fin 128), (checkFirst (2*16+l.val) b.val && checkSecond (2*16+l.val) b.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem arms3 : ∀ (l : Fin 16) (b : Fin 128), (checkFirst (3*16+l.val) b.val && checkSecond (3*16+l.val) b.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem arms4 : ∀ (l : Fin 16) (b : Fin 128), (checkFirst (4*16+l.val) b.val && checkSecond (4*16+l.val) b.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem arms5 : ∀ (l : Fin 16) (b : Fin 128), (checkFirst (5*16+l.val) b.val && checkSecond (5*16+l.val) b.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem arms6 : ∀ (l : Fin 16) (b : Fin 128), (checkFirst (6*16+l.val) b.val && checkSecond (6*16+l.val) b.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem arms7 : ∀ (l : Fin 16) (b : Fin 128), (checkFirst (7*16+l.val) b.val && checkSecond (7*16+l.val) b.val) = true := by decide +kernel
theorem arms : ∀ (p : Fin 8) (l : Fin 16) (b : Fin 128), (checkFirst (p.val*16+l.val) b.val && checkSecond (p.val*16+l.val) b.val) = true := by
  intro p
  fin_cases p
  · exact arms0
  · exact arms1
  · exact arms2
  · exact arms3
  · exact arms4
  · exact arms5
  · exact arms6
  · exact arms7
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem price0 : ∀ (l : Fin 256) (i j : Fin 4), profile i.val j.val (0*256+l.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem price1 : ∀ (l : Fin 256) (i j : Fin 4), profile i.val j.val (1*256+l.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem price2 : ∀ (l : Fin 256) (i j : Fin 4), profile i.val j.val (2*256+l.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem price3 : ∀ (l : Fin 256) (i j : Fin 4), profile i.val j.val (3*256+l.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem price4 : ∀ (l : Fin 256) (i j : Fin 4), profile i.val j.val (4*256+l.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem price5 : ∀ (l : Fin 256) (i j : Fin 4), profile i.val j.val (5*256+l.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem price6 : ∀ (l : Fin 256) (i j : Fin 4), profile i.val j.val (6*256+l.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem price7 : ∀ (l : Fin 256) (i j : Fin 4), profile i.val j.val (7*256+l.val) = true := by decide +kernel
theorem price : ∀ (p : Fin 8) (l : Fin 256) (i j : Fin 4), profile i.val j.val (p.val*256+l.val) = true := by
  intro p
  fin_cases p
  · exact price0
  · exact price1
  · exact price2
  · exact price3
  · exact price4
  · exact price5
  · exact price6
  · exact price7
end PEqualNP.Outside.L_meta_17751.Endpoint
