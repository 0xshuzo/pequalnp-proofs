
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

set_option maxRecDepth 8192 in
private theorem block0 : ∀ j : Fin 8, ∀ u : Fin 83, valid (0+j.val) u.val := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block1 : ∀ j : Fin 8, ∀ u : Fin 83, valid (8+j.val) u.val := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block2 : ∀ j : Fin 8, ∀ u : Fin 83, valid (16+j.val) u.val := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block3 : ∀ j : Fin 8, ∀ u : Fin 83, valid (24+j.val) u.val := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block4 : ∀ j : Fin 8, ∀ u : Fin 83, valid (32+j.val) u.val := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block5 : ∀ j : Fin 8, ∀ u : Fin 83, valid (40+j.val) u.val := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block6 : ∀ j : Fin 8, ∀ u : Fin 83, valid (48+j.val) u.val := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block7 : ∀ j : Fin 8, ∀ u : Fin 83, valid (56+j.val) u.val := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block8 : ∀ j : Fin 8, ∀ u : Fin 83, valid (64+j.val) u.val := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block9 : ∀ j : Fin 8, ∀ u : Fin 83, valid (72+j.val) u.val := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block10 : ∀ j : Fin 8, ∀ u : Fin 83, valid (80+j.val) u.val := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block11 : ∀ j : Fin 8, ∀ u : Fin 83, valid (88+j.val) u.val := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block12 : ∀ j : Fin 8, ∀ u : Fin 83, valid (96+j.val) u.val := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block13 : ∀ j : Fin 8, ∀ u : Fin 83, valid (104+j.val) u.val := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block14 : ∀ j : Fin 8, ∀ u : Fin 83, valid (112+j.val) u.val := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block15 : ∀ j : Fin 8, ∀ u : Fin 83, valid (120+j.val) u.val := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block16 : ∀ j : Fin 1, ∀ u : Fin 83, valid (128+j.val) u.val := by decide +kernel

theorem checked (r u : Nat) (hr : r≤128) (hu : u<83) : valid r u := by
  let w : Fin 83 := ⟨u,hu⟩
  by_cases h0 : r<8
  · obtain ⟨j,hj⟩ : ∃ j : Fin 8, 0+j.val=r := ⟨⟨r-0,by omega⟩,by dsimp;omega⟩
    simpa only [hj,w] using block0 j w
  by_cases h1 : r<16
  · obtain ⟨j,hj⟩ : ∃ j : Fin 8, 8+j.val=r := ⟨⟨r-8,by omega⟩,by dsimp;omega⟩
    simpa only [hj,w] using block1 j w
  by_cases h2 : r<24
  · obtain ⟨j,hj⟩ : ∃ j : Fin 8, 16+j.val=r := ⟨⟨r-16,by omega⟩,by dsimp;omega⟩
    simpa only [hj,w] using block2 j w
  by_cases h3 : r<32
  · obtain ⟨j,hj⟩ : ∃ j : Fin 8, 24+j.val=r := ⟨⟨r-24,by omega⟩,by dsimp;omega⟩
    simpa only [hj,w] using block3 j w
  by_cases h4 : r<40
  · obtain ⟨j,hj⟩ : ∃ j : Fin 8, 32+j.val=r := ⟨⟨r-32,by omega⟩,by dsimp;omega⟩
    simpa only [hj,w] using block4 j w
  by_cases h5 : r<48
  · obtain ⟨j,hj⟩ : ∃ j : Fin 8, 40+j.val=r := ⟨⟨r-40,by omega⟩,by dsimp;omega⟩
    simpa only [hj,w] using block5 j w
  by_cases h6 : r<56
  · obtain ⟨j,hj⟩ : ∃ j : Fin 8, 48+j.val=r := ⟨⟨r-48,by omega⟩,by dsimp;omega⟩
    simpa only [hj,w] using block6 j w
  by_cases h7 : r<64
  · obtain ⟨j,hj⟩ : ∃ j : Fin 8, 56+j.val=r := ⟨⟨r-56,by omega⟩,by dsimp;omega⟩
    simpa only [hj,w] using block7 j w
  by_cases h8 : r<72
  · obtain ⟨j,hj⟩ : ∃ j : Fin 8, 64+j.val=r := ⟨⟨r-64,by omega⟩,by dsimp;omega⟩
    simpa only [hj,w] using block8 j w
  by_cases h9 : r<80
  · obtain ⟨j,hj⟩ : ∃ j : Fin 8, 72+j.val=r := ⟨⟨r-72,by omega⟩,by dsimp;omega⟩
    simpa only [hj,w] using block9 j w
  by_cases h10 : r<88
  · obtain ⟨j,hj⟩ : ∃ j : Fin 8, 80+j.val=r := ⟨⟨r-80,by omega⟩,by dsimp;omega⟩
    simpa only [hj,w] using block10 j w
  by_cases h11 : r<96
  · obtain ⟨j,hj⟩ : ∃ j : Fin 8, 88+j.val=r := ⟨⟨r-88,by omega⟩,by dsimp;omega⟩
    simpa only [hj,w] using block11 j w
  by_cases h12 : r<104
  · obtain ⟨j,hj⟩ : ∃ j : Fin 8, 96+j.val=r := ⟨⟨r-96,by omega⟩,by dsimp;omega⟩
    simpa only [hj,w] using block12 j w
  by_cases h13 : r<112
  · obtain ⟨j,hj⟩ : ∃ j : Fin 8, 104+j.val=r := ⟨⟨r-104,by omega⟩,by dsimp;omega⟩
    simpa only [hj,w] using block13 j w
  by_cases h14 : r<120
  · obtain ⟨j,hj⟩ : ∃ j : Fin 8, 112+j.val=r := ⟨⟨r-112,by omega⟩,by dsimp;omega⟩
    simpa only [hj,w] using block14 j w
  by_cases h15 : r<128
  · obtain ⟨j,hj⟩ : ∃ j : Fin 8, 120+j.val=r := ⟨⟨r-120,by omega⟩,by dsimp;omega⟩
    simpa only [hj,w] using block15 j w
  have h : 128+(0 : Fin 1).val=r := by change 128+0=r;omega
  simpa only [h,w] using block16 0 w
end ParityTree.NinePrice
