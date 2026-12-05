import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_134_aux.ReaderGeometry

def leftP : Array Nat := #[0,0,0,0,1,1,1,2,2,3]
def rightP : Array Nat := #[1,2,3,4,2,3,4,3,4,4]
def worlds : Array Nat := #[432,720,864,480,624,912,181,709,805,229,565,901,122,458,794,218,314,842,111,399,543,159,303,591,396,708,840,456,588,900,157,721,793,217,541,913,110,482,806,230,302,866,123,435,567,183,315,627,300,564,792,312,540,804,109,625,841,121,589,865,158,434,902,182,398,914,219,483,711,231,459,723,108,180,216,120,156,228,301,433,457,313,397,481,542,626,710,566,590,722,795,867,903,807,843,915,387,705,834,450,579,897,151,724,790,214,535,916,107,488,809,233,299,872,126,444,573,189,318,636,291,561,786,306,531,801,103,628,838,118,583,868,155,440,905,185,395,920,222,492,717,237,462,732,99,177,210,114,147,225,295,436,454,310,391,484,539,632,713,569,587,728,798,876,909,813,846,924,267,525,774,270,519,777,91,604,850,94,595,856,167,428,929,173,419,932,246,504,753,249,498,756,75,141,198,78,135,201,283,412,466,286,403,472,551,620,737,557,611,740,822,888,945,825,882,948,27,45,54,30,39,57,331,364,370,334,355,376,647,668,689,653,659,692,966,984,993,969,978,996]
def word (x p : Nat) := (x >>> (2*p)) &&& 3
def synd (x p : Nat) := (word x leftP[p]!) ^^^ (word x rightP[p]!)
def atBoard (l r : Nat) := worlds[6*l+r]!

def valid (l r : Nat) : Bool :=
 let x := atBoard l r
 word x leftP[l/4]! == l%4 && ((List.range 10).all fun k => (synd x k == 0) == (k == l/4))
def isBlock (l k : Nat) : Bool :=
 let a := atBoard l (3*k)
 let b := atBoard l (3*k+1)
 let c := atBoard l (3*k+2)
 (a ^^^ b ^^^ c) == 341*(l%4)

theorem private_geometry :
    (worlds.toList.eraseDups.length == 240 &&
    ((List.range 40).all fun l => (List.range 6).all (valid l)) &&
    ((List.range 40).all fun l => isBlock l 0 && isBlock l 1)) = true := by decide +kernel

/-- Maximal two-slice region when resolving the low bit raw for pair (0,1)
against a clause whose failures imply collision d. -/
def flat (d t x : Nat) : Bool :=
 word x 1 == 0 &&
 ((word x 0 == 0 && synd x d == t) || (word x 0 == 1 && synd x d == 0))
def hits (d t l : Nat) := ((List.range 6).filter fun r => flat d t (atBoard l r)).length
def foreign (d t : Nat) := (List.range 40).filter fun l => l != 0 && hits d t l != 0
def numerator (d t base l : Nat) : Nat :=
 if l ≥ 40 then 0 else if l%4 != base then hits d t l else
  3*((List.range 2).filter (fun k => (List.range 3).any (fun i=>flat d t (atBoard l (3*k+i))))).length
def monochrome (a b c : Nat) : Nat :=
 (6-a)*(6-b)*(6-c) + a*(6-b)*(6-c) + (6-a)*b*(6-c) + (6-a)*(6-b)*c
def count (d t : Nat) : Nat :=
 let f := foreign d t
 ((List.range 4).map fun h => monochrome (numerator d t h 0)
     (numerator d t h (f.getD 0 40)) (numerator d t h (f.getD 1 40))).sum
def geometry (d t : Nat) : Bool :=
 let f := foreign d t
 f.length ≤ 2 && hits d t 0 == 2 && (f.map (hits d t)).sum == 2 &&
 (f.all fun l => l/4 == d) && count d t ≥ 576

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 20000 in
theorem same_pair_premise :
    ((List.range 9).all fun j => (List.range 3).all fun k => geometry (j+1) (k+1))=true := by
  decide +kernel

/-- The 64-point ambiguity of a raw reader is measured by the collisions
on the pivot-opposite slice. The two fixed words there are 1 and 0. -/
def quotient (x : Nat) := (4 * word x 0) + (word x 2 ^^^ word x 3 ^^^ word x 4)
def includes (sub x : Nat) : Bool :=
 word x 1 == 0 && word x 0 ≤ 1 && sub.testBit (quotient x)
def space (sub : Nat) : Bool :=
 sub.testBit 0 && (List.range 8).all (fun x => (List.range 8).all (fun y =>
   !(sub.testBit x && sub.testBit y) || sub.testBit (x ^^^ y)))
def foreignMass (sub k : Nat) :=
 (List.range 4).any fun h => (List.range 6).any (fun r=>includes sub (atBoard (4*k+h) r))
def seenPairs (sub : Nat) := ((List.range 9).filter fun j=>foreignMass sub (j+1)).length
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 20000 in
theorem large_single_reader :
    ((List.range 256).filter space).length=16 ∧
    ((List.range 256).all fun s => !(space s) || seenPairs s==0 || 3≤seenPairs s)=true := by
  decide +kernel

end PEqualNP.Outside.L_pcx_134_aux.ReaderGeometry
