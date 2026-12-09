import Mathlib
namespace ParityTree.NinePrice
def localMin (m l : Nat) : Nat :=
  let d:=m/l
  (2*d+1)*m-d*(d+1)*l

def scan (t m : Nat) : Nat → Nat
  | 0 => 10000000
  | k+1 => min (localMin m (k+1)+t*(k+1)) (scan t m k)

def floorCost (t m : Nat) := if t=0 ∨ m=0 then 0 else scan t m 83

theorem scan_le (t m l n : Nat) (pos : 0<l) (le : l≤n) :
    scan t m n≤localMin m l+t*l := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases same : l=n+1
    · rw [same,scan];exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih (by omega))

def numerator (r u : Nat) : ℤ := 256*(r:ℤ)*u-256*r-80*(r:ℤ)^2
def cap (r u : Nat) : ℤ := min (numerator r u/48) (numerator (256-r) (83-u)/48)
def delta (r x : Nat) : ℤ := ((r:ℤ)-2*x)^2
end ParityTree.NinePrice
namespace ParityTree.FrontierFee
open NinePrice
structure Fee where
  paid : Nat
  branch : Nat
  a : Nat
  b : Nat
  m : Nat
  deriving DecidableEq

def data : Nat → Fee
 | 1 => ⟨4,0,49,0,0⟩
 | 2 => ⟨4,0,81,0,0⟩
 | 3 => ⟨4,0,128,0,0⟩
 | 4 => ⟨5,0,196,0,0⟩
 | 5 => ⟨5,0,225,0,0⟩
 | 6 => ⟨5,0,256,0,0⟩
 | 7 => ⟨6,0,361,0,0⟩
 | 8 => ⟨6,0,400,0,0⟩
 | 9 => ⟨6,0,160,0,0⟩
 | 10 => ⟨7,0,576,0,0⟩
 | 11 => ⟨7,0,196,0,0⟩
 | 12 => ⟨7,0,225,0,0⟩
 | 13 => ⟨8,0,256,0,0⟩
 | 14 => ⟨8,0,256,0,0⟩
 | 15 => ⟨8,0,289,0,0⟩
 | 16 => ⟨9,0,324,0,0⟩
 | 17 => ⟨9,0,324,0,0⟩
 | 18 => ⟨9,0,324,0,0⟩
 | 19 => ⟨9,0,324,0,0⟩
 | 20 => ⟨10,0,400,0,0⟩
 | 21 => ⟨10,0,400,0,0⟩
 | 22 => ⟨10,0,400,0,0⟩
 | 23 => ⟨11,0,441,0,0⟩
 | 24 => ⟨11,0,484,0,0⟩
 | 25 => ⟨11,0,484,0,0⟩
 | 26 => ⟨12,0,529,0,0⟩
 | 27 => ⟨12,0,529,0,0⟩
 | 28 => ⟨12,0,529,0,0⟩
 | 29 => ⟨13,0,625,0,0⟩
 | 30 => ⟨13,0,625,0,0⟩
 | 31 => ⟨13,0,625,0,0⟩
 | 32 => ⟨14,0,729,0,0⟩
 | 33 => ⟨14,0,729,0,0⟩
 | 34 => ⟨14,0,702,0,0⟩
 | 35 => ⟨14,0,702,0,0⟩
 | 36 => ⟨15,0,870,0,0⟩
 | 37 => ⟨15,0,841,0,0⟩
 | 38 => ⟨15,0,812,0,0⟩
 | 39 => ⟨15,0,784,0,0⟩
 | 40 => ⟨16,0,1024,0,0⟩
 | 41 => ⟨16,0,990,0,0⟩
 | 42 => ⟨16,0,961,0,0⟩
 | 43 => ⟨16,0,900,0,0⟩
 | 44 => ⟨17,0,1296,0,0⟩
 | 45 => ⟨17,0,1225,0,0⟩
 | 46 => ⟨17,0,1156,0,0⟩
 | 47 => ⟨17,0,1089,0,0⟩
 | 48 => ⟨18,0,2025,0,0⟩
 | 49 => ⟨18,0,2025,0,0⟩
 | 50 => ⟨18,0,1600,0,0⟩
 | 51 => ⟨18,0,1444,0,0⟩
 | 52 => ⟨19,1,14,20,19⟩
 | 53 => ⟨19,1,11,15,21⟩
 | 54 => ⟨19,1,6,8,24⟩
 | 55 => ⟨20,1,15,21,20⟩
 | 56 => ⟨20,1,12,17,22⟩
 | 57 => ⟨20,1,7,10,25⟩
 | 58 => ⟨21,1,16,23,21⟩
 | 59 => ⟨21,1,13,18,23⟩
 | 60 => ⟨21,1,8,12,26⟩
 | 61 => ⟨22,1,17,24,22⟩
 | 62 => ⟨22,1,14,20,24⟩
 | 63 => ⟨22,1,10,14,27⟩
 | 64 => ⟨23,1,18,26,23⟩
 | 65 => ⟨23,1,15,21,25⟩
 | 66 => ⟨23,0,676,0,0⟩
 | 67 => ⟨23,0,529,0,0⟩
 | 68 => ⟨24,1,16,23,26⟩
 | 69 => ⟨24,0,729,0,0⟩
 | 70 => ⟨24,0,576,0,0⟩
 | 71 => ⟨25,0,676,1,0⟩
 | 72 => ⟨25,0,812,0,0⟩
 | 73 => ⟨25,0,576,0,0⟩
 | 74 => ⟨26,0,682,1,0⟩
 | 75 => ⟨26,0,625,1,0⟩
 | 76 => ⟨26,0,676,0,0⟩
 | 77 => ⟨27,0,702,1,0⟩
 | 78 => ⟨27,0,676,1,0⟩
 | 79 => ⟨27,0,729,0,0⟩
 | 80 => ⟨27,0,625,0,0⟩
 | 81 => ⟨28,0,702,1,0⟩
 | 82 => ⟨28,0,676,1,0⟩
 | 83 => ⟨28,0,650,0,0⟩
 | 84 => ⟨29,0,756,1,0⟩
 | 85 => ⟨29,0,702,0,0⟩
 | 86 => ⟨29,0,676,0,0⟩
 | 87 => ⟨30,0,812,1,0⟩
 | 88 => ⟨30,0,784,1,0⟩
 | 89 => ⟨30,0,729,0,0⟩
 | 90 => ⟨31,0,900,1,0⟩
 | 91 => ⟨31,0,841,1,0⟩
 | 92 => ⟨31,0,756,0,0⟩
 | 93 => ⟨32,0,961,1,0⟩
 | 94 => ⟨32,0,900,1,0⟩
 | 95 => ⟨32,0,812,0,0⟩
 | 96 => ⟨32,0,784,0,0⟩
 | 97 => ⟨33,0,1024,1,0⟩
 | 98 => ⟨33,0,870,0,0⟩
 | 99 => ⟨33,0,841,0,0⟩
 | 101 => ⟨34,0,1089,1,0⟩
 | 102 => ⟨34,0,900,0,0⟩
 | 105 => ⟨35,0,1089,0,0⟩
 | r => ⟨(5*r+31)/16,2,0,0,0⟩

def primary (r u : Nat) := numerator r u / 48
def tariff (r : Nat) (R : Fee) (x : Nat) : ℤ :=
    ((floorCost R.a x+floorCost R.a (r-x):Nat):ℤ)+(R.b:ℤ)*delta r x
def budget (r u : Nat) (R : Fee) : ℤ := ((256*r+R.a*u:Nat):ℤ)+(R.b:ℤ)*primary r u

def localOK (r : Nat) : Prop :=
 let R := data r
 let u := R.paid-1
 (0<R.paid ∧ R.paid≤84) ∧
 if R.branch=2 then 16*R.paid≤5*r+31
 else if R.branch=1 then
    (0<R.m ∧ R.a+2*R.m≤r+1 ∧ 2*R.a+R.b<r ∧ 256<(36-u)*R.m ∧
     numerator r u < 48*((R.a:ℤ)+1)^2 ∧ numerator r u < 24*((R.b:ℤ)+1)^2)
 else ∀ x : Fin 109,x.val≤r → delta r x.val+8*((r%2:Nat):ℤ)≤primary r u →
     budget r u R < 9*tariff r R x.val
instance (r : Nat) : Decidable (localOK r) := by unfold localOK; infer_instance

private theorem table0 : ∀ r : Fin 109,localOK r.val := by decide +kernel
theorem checked (r : Nat) (hr : r≤108) : localOK r := table0 ⟨r,by omega⟩
private theorem defaults : ∀ a : Fin 146,(data (109+a.val)).branch=2 ∧ 16*(data (109+a.val)).paid≤5*(109+a.val)+31 := by decide +kernel
theorem large (r : Nat) (ha : 108<r) (hb : r≤254) : (data r).branch=2 ∧ 16*(data r).paid≤5*r+31 := by
  simpa only [show 109+(r-109)=r by omega] using defaults ⟨r-109,by omega⟩
private theorem totals : ∀ a : Fin 86,∀ b : Fin 129,0<a.val → a.val≤b.val → b.val≤256-a.val-b.val →
    a.val+b.val≤255 → 86≤(data a.val).paid+(data b.val).paid+(data (256-a.val-b.val)).paid := by decide +kernel
theorem threeCounts (a b c : Nat) (a0 : 0<a) (ab : a≤b) (bc : b≤c) (tot : a+b+c=256) :
    86≤(data a).paid+(data b).paid+(data c).paid := by
  have ha : a<86 := by omega
  have hb : b<129 := by omega
  have s:=totals ⟨a,ha⟩ ⟨b,hb⟩ a0 ab (by change b≤256-a-b;omega) (by change a+b≤255;omega)
  simpa only [show 256-a-b=c by omega] using s
end ParityTree.FrontierFee
