import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_134_aux.ReaderDiagonals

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


def anchors : Array Nat := #[0,4,28]
def foreignHit (w j i : Nat) : Bool :=
  let raw := anchors[i/4]!
  let p := leftP[raw/4]!
  let q := rightP[raw/4]!
  let v := if i%4<2 then p else q
  let u := if i%4<2 then q else p
  raw != j && word w u==0 && (word w v &&& (if i%2==0 then 2 else 1))==0
def mask (j w : Nat) := ((List.range 12).map fun i => if foreignHit w j i then 1 <<< i else 0).sum
def optionMask (j t : Nat) :=
  if t<6 then mask j (atBoard j t) else
    let k:=3*(t-6)
    mask j (atBoard j k) ||| mask j (atBoard j (k+1)) ||| mask j (atBoard j (k+2))
def lut : Array Nat := #[0,64,128,128,0,64,192,192,0,16,512,0,0,2064,528,2064,0,32,256,0,0,1056,288,1056,0,2048,256,0,512,1024,2304,1536,2048,4,1032,8,1024,2052,3084,3084,0,1,256,0,256,1,257,257,0,2,512,0,512,2,514,514,0,0,0,0,0,0,0,0,640,4,328,8,320,644,972,972,0,1,1040,0,1040,1,1041,1041,0,2,2080,0,2080,2,2082,2082,0,0,0,0,0,0,0,0,128,4,72,8,64,132,204,204,512,1,16,0,2064,1,529,2065,256,2,32,0,1056,2,290,1058,256,0,2048,512,1024,0,2304,1536,2048,17,1058,34,1024,2065,3123,3123,0,68,256,0,256,68,324,324,0,136,512,0,512,136,648,648,0,0,0,0,0,0,0,0,512,1,258,2,256,513,771,771,0,4,1056,0,1024,132,1060,1156,0,8,2064,0,2048,72,2072,2120,0,128,16,0,32,64,144,96,0,1,2,2,0,1,3,3,512,4,32,0,2048,132,548,2180,256,8,16,0,1024,72,280,1096,256,128,2064,512,1056,64,2448,1632,0,16,32,32,0,16,48,48,0,64,2,0,0,72,66,72,0,128,1,0,0,132,129,132,0,8,1,0,2,4,9,6,1024,2064,32,1056,2048,16,3120,3120,256,64,2,256,0,72,322,328,512,128,1,512,0,132,641,644,0,8,1,0,2,4,9,6,256,512,0,256,512,0,768,768,1024,128,2,1056,0,8,1154,1064,2048,64,1,2064,0,4,2113,2068,32,72,1,16,2,132,105,150]
def refTable : Array Nat := #[2,4,4,3,4,3,2,4,2,3,2,3,4,1,3,4,3,4,4,1,3,1,3,1,4,3,2,4,2,4,4,3,2,3,2,3,3,4,4,1,4,1,3,4,3,1,3,1,4,3,2,4,2,4,4,3,2,4,4,3,3,4,4,1,4,1,3,4,4,1,3,4,2,4,4,3,4,3,2,4,4,3,2,4,4,1,3,4,3,4,4,1,3,4,4,1,2,3,2,3,2,4,4,3,2,4,4,3,3,1,3,1,4,1,3,4,4,1,3,4,2,3,2,3,4,3,2,4,4,3,2,4,3,1,3,1,3,4,4,1,3,4,4,1]

set_option maxHeartbeats 5000000 in
theorem masks : ((List.range 40).all fun j => (List.range 8).all fun t =>
    lut[8*j+t]! == optionMask j t)=true := by decide +kernel

def choice (j h m : Nat) : Bool :=
  if j%4==h then ((List.range 2).any fun t => lut[8*j+(t+6)]! &&& m == 0)
  else ((List.range 6).any fun t => lut[8*j+t]! &&& m == 0)
def possible (i k : Nat) : Bool := refTable[12*i+k]!<4
def test (i k : Nat) : Bool :=
  !possible i k || (List.range 40).all (fun j=>choice j (refTable[12*i+k]!) ((1 <<< i) ||| (1 <<< k)))

set_option maxHeartbeats 5000000 in
theorem refCheck : ((List.range 12).all fun i => (List.range 12).all fun k => test i k)=true := by decide +kernel

theorem reference_sound {i k : Nat} (hi : i<12) (hk : k<12) (h : possible i k=true) :
    ∃ z<4, ∀ j<40, choice j z ((1 <<< i) ||| (1 <<< k))=true := by
  have a := List.all_eq_true.mp (List.all_eq_true.mp refCheck i (List.mem_range.mpr hi)) k (List.mem_range.mpr hk)
  have b : ((List.range 40).all fun j => choice j (refTable[12*i+k]!) ((1 <<< i) ||| (1 <<< k)))=true := by
    simpa [test,h] using a
  refine ⟨_,by simpa [possible] using h,?_⟩
  intro j hj
  exact List.all_eq_true.mp b j (List.mem_range.mpr hj)

theorem diagonals : possible 0 3=true ∧ possible 1 2=true := by decide +kernel

theorem disjoint_same_hole (x y : Fin 4) : possible x.val (8+y.val)=true := by
  fin_cases x <;> fin_cases y <;> decide +kernel

theorem shared_same_hole (x y z : Fin 4) : possible x.val y.val=true ∨
    possible x.val (4+z.val)=true ∨ possible y.val (4+z.val)=true := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> decide +kernel

theorem half_charge {T : Type} [DecidableEq T] (L R : Finset T) (m : Nat)
    (left : L.card ≤ m) (right : R.card ≤ m) : (L∪R).card ≤ 2*m := by
  have cap := Finset.card_union_le L R
  omega

end PEqualNP.Outside.L_pcx_134_aux.ReaderDiagonals
