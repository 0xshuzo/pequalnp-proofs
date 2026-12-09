
import Mathlib

namespace ParityTree.NinePrice
structure Rate where
  a : Nat
  b : Nat
  ta : Nat
  tb : Nat
  c : Nat
deriving Inhabited
def rate : Nat → Nat → Rate
  | 2, 2 => ⟨1,0,81,0,0⟩
  | 4, 3 => ⟨1,0,160,0,0⟩
  | 5, 3 => ⟨1,0,81,0,0⟩
  | 6, 3 => ⟨1,0,100,0,0⟩
  | 7, 4 => ⟨1,0,128,0,0⟩
  | 8, 4 => ⟨1,0,128,0,0⟩
  | 9, 4 => ⟨1,0,160,0,0⟩
  | 10, 5 => ⟨1,0,196,0,0⟩
  | 11, 5 => ⟨1,0,196,0,0⟩
  | 12, 5 => ⟨1,0,196,0,0⟩
  | 13, 6 => ⟨1,0,225,0,0⟩
  | 14, 6 => ⟨1,0,256,0,0⟩
  | 15, 6 => ⟨1,0,256,0,0⟩
  | 16, 6 => ⟨1,0,256,0,0⟩
  | 16, 7 => ⟨1,0,289,0,0⟩
  | 17, 7 => ⟨1,0,289,0,0⟩
  | 18, 7 => ⟨1,0,289,0,0⟩
  | 20, 8 => ⟨1,0,361,0,0⟩
  | 21, 8 => ⟨1,0,361,0,0⟩
  | 22, 8 => ⟨1,0,361,0,0⟩
  | 23, 9 => ⟨1,0,400,0,0⟩
  | 24, 9 => ⟨1,0,400,0,0⟩
  | 25, 9 => ⟨1,0,400,0,0⟩
  | 26, 10 => ⟨1,0,484,0,0⟩
  | 27, 10 => ⟨1,0,484,0,0⟩
  | 28, 10 => ⟨1,0,484,0,0⟩
  | 29, 11 => ⟨1,0,529,0,0⟩
  | 30, 11 => ⟨1,0,529,0,0⟩
  | 31, 11 => ⟨1,0,529,0,0⟩
  | 32, 11 => ⟨1,0,529,0,0⟩
  | 32, 12 => ⟨1,0,625,0,0⟩
  | 33, 12 => ⟨1,0,625,0,0⟩
  | 34, 12 => ⟨1,0,625,0,0⟩
  | 35, 12 => ⟨1,0,576,0,0⟩
  | 36, 13 => ⟨1,0,682,0,0⟩
  | 37, 13 => ⟨1,0,676,0,0⟩
  | 38, 13 => ⟨1,0,650,0,0⟩
  | 39, 14 => ⟨1,0,784,0,0⟩
  | 40, 14 => ⟨1,0,784,0,0⟩
  | 41, 14 => ⟨1,0,756,0,0⟩
  | 42, 15 => ⟨1,0,961,0,0⟩
  | 43, 15 => ⟨1,0,900,0,0⟩
  | 44, 15 => ⟨1,0,870,0,0⟩
  | 45, 16 => ⟨1,0,1225,0,0⟩
  | 46, 16 => ⟨1,0,1156,0,0⟩
  | 47, 16 => ⟨1,0,1089,0,0⟩
  | 48, 16 => ⟨1,0,961,0,0⟩
  | 48, 17 => ⟨1,0,2025,0,0⟩
  | 49, 17 => ⟨1,0,2025,0,0⟩
  | 50, 17 => ⟨1,0,1600,0,0⟩
  | 51, 17 => ⟨1,0,1444,0,0⟩
  | 52, 18 => ⟨0,1,0,784,0⟩
  | 53, 18 => ⟨0,1,0,841,1⟩
  | 54, 18 => ⟨0,1,0,841,2⟩
  | 55, 19 => ⟨0,1,0,756,0⟩
  | 56, 19 => ⟨0,1,0,812,1⟩
  | 57, 19 => ⟨0,1,0,812,1⟩
  | 58, 20 => ⟨0,1,0,756,0⟩
  | 59, 20 => ⟨0,1,0,784,1⟩
  | 60, 20 => ⟨0,1,0,784,1⟩
  | 61, 21 => ⟨0,1,0,729,0⟩
  | 62, 21 => ⟨0,1,0,756,1⟩
  | 63, 21 => ⟨0,1,0,784,1⟩
  | 64, 21 => ⟨1,0,484,0,0⟩
  | 64, 22 => ⟨0,1,0,702,0⟩
  | 65, 22 => ⟨0,1,0,756,1⟩
  | 66, 22 => ⟨1,0,676,0,0⟩
  | 67, 22 => ⟨1,0,529,0,0⟩
  | 68, 23 => ⟨0,1,0,729,1⟩
  | 69, 23 => ⟨1,0,729,0,0⟩
  | 70, 23 => ⟨1,0,576,0,0⟩
  | 71, 24 => ⟨1,0,625,0,1⟩
  | 72, 24 => ⟨1,0,812,0,0⟩
  | 73, 24 => ⟨1,0,576,0,0⟩
  | 74, 25 => ⟨1,0,625,0,1⟩
  | 75, 25 => ⟨1,0,625,0,1⟩
  | 76, 25 => ⟨1,0,676,0,0⟩
  | 77, 26 => ⟨1,0,756,0,0⟩
  | 78, 26 => ⟨1,0,676,0,1⟩
  | 79, 26 => ⟨1,0,729,0,0⟩
  | 80, 26 => ⟨1,0,625,0,0⟩
  | 80, 27 => ⟨1,0,676,0,0⟩
  | 81, 27 => ⟨1,0,702,0,1⟩
  | 82, 27 => ⟨1,0,676,0,1⟩
  | 83, 27 => ⟨1,0,650,0,0⟩
  | 84, 28 => ⟨1,0,756,0,1⟩
  | 85, 28 => ⟨1,0,702,0,0⟩
  | 86, 28 => ⟨1,0,676,0,0⟩
  | 87, 29 => ⟨1,0,756,0,0⟩
  | 88, 29 => ⟨1,0,784,0,1⟩
  | 89, 29 => ⟨1,0,729,0,0⟩
  | 90, 30 => ⟨1,0,812,0,0⟩
  | 91, 30 => ⟨1,0,841,0,1⟩
  | 92, 30 => ⟨1,0,756,0,0⟩
  | 93, 31 => ⟨1,0,870,0,0⟩
  | 94, 31 => ⟨1,0,900,0,1⟩
  | 95, 31 => ⟨1,0,812,0,0⟩
  | 96, 31 => ⟨1,0,784,0,0⟩
  | 96, 32 => ⟨1,0,961,0,0⟩
  | 97, 32 => ⟨1,0,990,0,1⟩
  | 98, 32 => ⟨1,0,870,0,0⟩
  | 99, 32 => ⟨1,0,841,0,0⟩
  | 100, 33 => ⟨0,1,0,870,0⟩
  | 101, 33 => ⟨1,0,1089,0,1⟩
  | 102, 33 => ⟨1,0,900,0,0⟩
  | 103, 34 => ⟨0,1,0,812,0⟩
  | 104, 34 => ⟨0,1,0,930,1⟩
  | 105, 34 => ⟨1,0,1089,0,0⟩
  | 106, 35 => ⟨0,1,0,784,0⟩
  | 107, 35 => ⟨0,1,0,870,1⟩
  | 108, 35 => ⟨0,1,0,870,1⟩
  | 109, 36 => ⟨0,1,0,756,0⟩
  | 110, 36 => ⟨0,1,0,812,1⟩
  | 111, 36 => ⟨0,1,0,841,1⟩
  | 112, 36 => ⟨0,1,0,841,0⟩
  | 112, 37 => ⟨0,1,0,729,0⟩
  | 113, 37 => ⟨0,1,0,784,1⟩
  | 114, 37 => ⟨0,1,0,812,1⟩
  | 115, 37 => ⟨0,1,0,812,1⟩
  | 116, 38 => ⟨0,1,0,756,1⟩
  | 117, 38 => ⟨0,1,0,784,1⟩
  | 118, 38 => ⟨0,1,0,784,1⟩
  | 119, 39 => ⟨0,1,0,784,0⟩
  | 120, 39 => ⟨0,1,0,756,1⟩
  | 121, 39 => ⟨0,1,0,756,1⟩
  | 122, 40 => ⟨0,1,0,676,0⟩
  | 123, 40 => ⟨0,1,0,729,1⟩
  | 124, 40 => ⟨1,1,682,756,1⟩
  | 125, 41 => ⟨0,1,0,650,0⟩
  | 126, 41 => ⟨0,1,0,702,1⟩
  | 127, 41 => ⟨1,0,676,0,1⟩
  | 128, 41 => ⟨1,0,650,0,0⟩
  | 128, 42 => ⟨1,0,682,0,0⟩
  | _,_ => ⟨0,0,0,0,0⟩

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
def charge (R : Rate) (r x : Nat) : ℤ :=
  ((R.a*(floorCost R.ta x+floorCost R.ta (r-x))+
    R.b*(floorCost R.tb (128-x)+floorCost R.tb (128-(r-x))):Nat):ℤ) + (R.c:ℤ)*delta r x
def budget (R : Rate) (r u : Nat) : ℤ :=
  ((R.a*(256*r+R.ta*u)+R.b*(256*(256-r)+R.tb*(83-u)):Nat):ℤ) + (R.c:ℤ)*cap r u

def valid (r u : Nat) : Prop :=
  0<r → 0<u → u<83 → (9*(r%2):Nat)≤cap r u →
  ∀ x : Fin 129, x.val≤r → delta r x+8*(r%2:Nat)≤cap r u →
    budget (rate r u) r u < 9*charge (rate r u) r x

instance (r u : Nat) : Decidable (valid r u) := by unfold valid;infer_instance

end ParityTree.NinePrice
namespace ParityTree.NinePrice
private theorem paritySq (r x : Nat) : ((r%2:Nat):ℤ) ≤ delta r x := by
  unfold delta
  rcases eq_or_ne ((r:ℤ)-2*x) 0 with z|nz
  · have e : r%2=0 := by omega
    simp [z,e]
  · have h:1≤((r:ℤ)-2*x)^2 := by
      rcases lt_or_gt_of_ne nz with neg|pos
      · nlinarith only [mul_nonneg (show (0:ℤ) ≤ -((r:ℤ)-2*x)-1 by omega) (show (0:ℤ) ≤ 1-((r:ℤ)-2*x) by omega)]
      · nlinarith only [mul_nonneg (show (0:ℤ) ≤ ((r:ℤ)-2*x)-1 by omega) (show (0:ℤ) ≤ ((r:ℤ)-2*x)+1 by omega)]
    omega

private theorem otherEight (f : Fin 9 → ℤ) (m : ℤ) (b : ∀ i,m≤f i) (i : Fin 9) :
    f i+8*m ≤ ∑ j,f j := by
  have term (j : Fin 9) : (if j=i then f i else m)≤f j := by by_cases eq:j=i <;> simp [eq,b]
  have z:=Finset.sum_le_sum (s:=Finset.univ) (fun j _ => term j)
  rw [Finset.sum_ite] at z
  have h : (Finset.univ.filter (fun j : Fin 9 => ¬j=i)).card=8 := by fin_cases i <;> decide +kernel
  have one : (Finset.univ.filter (fun j : Fin 9 => j=i)).card=1 := by fin_cases i <;> decide +kernel
  simpa [h,one,mul_comm] using z

theorem eliminate_given (checked : ∀ r u : Nat,r≤128 → u<83 → valid r u) (r u : Nat) (x : Fin 9 → Nat) (hr : 0<r) (hR : r≤128) (hu : 0<u) (hU : u<83)
    (hx : ∀ i,x i≤r) (energy : (∑ i,delta r (x i))≤cap r u)
    (near : ∀ t,(∑ i,(floorCost t (x i)+floorCost t (r-x i))) ≤ 256*r+t*u)
    (far : ∀ t,(∑ i,(floorCost t (128-x i)+floorCost t (128-(r-x i)))) ≤ 256*(256-r)+t*(83-u)) : False := by
  classical
  let R:=rate r u
  have nonneg:=fun i => paritySq r (x i)
  have nine:=Finset.sum_le_sum (s:=Finset.univ) (fun i _ => nonneg i)
  have minMass : ((9*(r%2):Nat):ℤ)≤cap r u := by
    refine le_trans ?_ energy
    simpa [Finset.sum_const] using nine
  have strong (i : Fin 9) : budget R r u < 9*charge R r (x i) := by
    have side : delta r (x i)+8*((r%2:Nat):ℤ) ≤ cap r u := (otherEight _ _ nonneg i).trans energy
    exact checked r u hR hU hr hu hU minMass ⟨x i,by have :=hx i;omega⟩ (hx i) side
  have low:=Finset.sum_lt_sum_of_nonempty (s:=Finset.univ) Finset.univ_nonempty (fun i _ => strong i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Int.nsmul_eq_mul,←Finset.mul_sum] at low
  have roof : (∑ i,charge R r (x i)) ≤ budget R r u := by
    let N:=fun i => floorCost R.ta (x i)+floorCost R.ta (r-x i)
    let F:=fun i => floorCost R.tb (128-x i)+floorCost R.tb (128-(r-x i))
    have boundN: (∑ i,N i) ≤ 256*r+R.ta*u := near _
    have boundF: (∑ i,F i) ≤ 256*(256-r)+R.tb*(83-u) := far _
    have natBound := Nat.add_le_add (Nat.mul_le_mul_left R.a boundN) (Nat.mul_le_mul_left R.b boundF)
    have cast : (((R.a*(∑ i,N i)+R.b*(∑ i,F i)):Nat):ℤ) ≤ ((R.a*(256*r+R.ta*u)+R.b*(256*(256-r)+R.tb*(83-u)):Nat):ℤ) := by exact_mod_cast natBound
    have last:=mul_le_mul_of_nonneg_left energy (show (0:ℤ)≤R.c by exact_mod_cast Nat.zero_le R.c)
    have rhs:=add_le_add cast last
    change (∑ i,(((R.a*N i+R.b*F i:Nat):ℤ)+(R.c:ℤ)*delta r (x i)))≤_
    rw [Finset.sum_add_distrib,←Nat.cast_sum,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum]
    exact rhs
  omega
end ParityTree.NinePrice
