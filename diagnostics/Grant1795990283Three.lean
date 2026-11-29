import PEqualNP.Defs
import Mathlib

namespace Private20580

def row (i : Nat) : Nat := ([4072437107, 1493772957, 3292776642, 492324922, 460948155, 2827494032, 1959853349, 267266, 1752803493, 3596250906, 1951792035, 609258522, 810590224, 1751485141, 278923061, 1582655758, 1790444708, 11539544, 4098338624, 11563857, 2827756176, 1088018364, 1076106374, 1409646722, 1754378169, 1356724126, 1429242046, 683770104, 1791536798, 2793803392, 542149656, 284168272] : List Nat).getD i 0

def donor (i : Nat) : Nat × Nat := ([(2148139009, 11538512), (268702784, 541106176), (537928704, 537133696), (268468752, 33554442), (805371905, 578814976), (67108890, 285212696), (305135666, 524944), (34380, 71321600), (35668032, 8389892), (16777474, 75777), (17473, 268435745), (71368960, 1075839108), (134488068, 4292672), (2147488272, 273678352), (420479008, 679477376), (548880, 2097681), (67143688, 68157442), (1073744128, 541100032), (35652673, 1074811136), (8389636, 1140883586), (1049121, 2148016128), (537133572, 2214725632), (35651600, 4292616), (1090652160, 1049624), (34111488, 24832), (220200960, 32824), (42238976, 268763136), (17039872, 1073743616), (65816, 135790624), (37748865, 267266), (268476418, 1207961604)] : List (Nat × Nat)).getD i (0,0)

def pool (i : Nat) : List Nat := ([[620, 998], [205, 399, 605], [329, 658], [153, 289], [537, 906], [35, 120], [39, 804, 915], [78, 218], [202, 458, 674], [48, 256, 781, 784], [192, 320], [711, 834], [432, 582], [388], [189, 891], [149, 457], [378], [971], [204, 684, 830], [65, 94, 743], [671], [593, 954], [144, 803, 815], [547, 788], [488], [837, 867], [752, 754], [298, 606, 777], [275, 517], [714, 722], [34, 507, 907]] : List (List Nat)).getD i []

def cell (i j : Nat) : Bool := (row i).testBit j
def hit (A : Nat × Nat) (w : Nat) : Bool := A.1.testBit (w/32) && A.2.testBit (w%32)
def valid (A : Nat × Nat) : Prop := ∀ i j, A.1.testBit i = true → A.2.testBit j = true → cell i j = true
def clashes (x y : Nat) : Bool := !(cell (x/32) (y%32) && cell (y/32) (x%32))
def priv (i w : Nat) : Bool := cell (w/32) (w%32) && (List.range 31).all (fun j => j == i || !hit (donor j) w)
def triple (i j k : Nat) : Bool :=
  (pool i).any (fun x => (pool j).any (fun y => (pool k).any (fun z => clashes x y && (clashes x z && clashes y z))))
def fixedRow (i : Nat) : Bool := (List.range 31).all (fun j => (List.range 31).all (fun k =>
  if i < j ∧ j < k then triple i j k else true))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma allPrivate : (List.range 31).all (fun i => (pool i).all (priv i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rowCheck0 : fixedRow 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rowCheck1 : fixedRow 1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rowCheck2 : fixedRow 2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rowCheck3 : fixedRow 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rowCheck4 : fixedRow 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rowCheck5 : fixedRow 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rowCheck6 : fixedRow 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rowCheck7 : fixedRow 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rowCheck8 : fixedRow 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rowCheck9 : fixedRow 9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rowCheck10 : fixedRow 10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rowCheck11 : fixedRow 11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rowCheck12 : fixedRow 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rowCheck13 : fixedRow 13 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rowCheck14 : fixedRow 14 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rowCheck15 : fixedRow 15 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rowCheck16 : fixedRow 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rowCheck17 : fixedRow 17 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rowCheck18 : fixedRow 18 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rowCheck19 : fixedRow 19 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rowCheck20 : fixedRow 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rowCheck21 : fixedRow 21 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rowCheck22 : fixedRow 22 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rowCheck23 : fixedRow 23 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rowCheck24 : fixedRow 24 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rowCheck25 : fixedRow 25 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rowCheck26 : fixedRow 26 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rowCheck27 : fixedRow 27 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rowCheck28 : fixedRow 28 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rowCheck29 : fixedRow 29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rowCheck30 : fixedRow 30 = true := by decide +kernel
lemma everyRow (i : Nat) (hi : i < 31) : fixedRow i = true := by
  interval_cases i <;> first
    | exact rowCheck0
    | exact rowCheck1
    | exact rowCheck2
    | exact rowCheck3
    | exact rowCheck4
    | exact rowCheck5
    | exact rowCheck6
    | exact rowCheck7
    | exact rowCheck8
    | exact rowCheck9
    | exact rowCheck10
    | exact rowCheck11
    | exact rowCheck12
    | exact rowCheck13
    | exact rowCheck14
    | exact rowCheck15
    | exact rowCheck16
    | exact rowCheck17
    | exact rowCheck18
    | exact rowCheck19
    | exact rowCheck20
    | exact rowCheck21
    | exact rowCheck22
    | exact rowCheck23
    | exact rowCheck24
    | exact rowCheck25
    | exact rowCheck26
    | exact rowCheck27
    | exact rowCheck28
    | exact rowCheck29
    | exact rowCheck30

lemma clash_excludes {a : Nat × Nat} {x y : Nat} (ha : valid a) (h : clashes x y = true)
    (hx : hit a x = true) (hy : hit a y = true) : False := by
  obtain ⟨hx₁,hx₂⟩ := Bool.and_eq_true_iff.mp hx
  obtain ⟨hy₁,hy₂⟩ := Bool.and_eq_true_iff.mp hy
  simp [clashes, ha _ _ hx₁ hy₂, ha _ _ hy₁ hx₂] at h

theorem no_three_to_two (i j k : Nat) (hij : i < j) (hjk : j < k) (hk : k < 31)
    (A B : Nat × Nat) (ha : valid A) (hb : valid B)
    (repair : ∀ w, cell (w/32) (w%32) = true →
      (∀ n < 31, n ≠ i → n ≠ j → n ≠ k → hit (donor n) w = false) →
      hit A w = true ∨ hit B w = true) : False := by
  have hi : i < 31 := by omega
  have hj : j < 31 := by omega
  have hrow := everyRow i hi
  have hcheck := List.all_eq_true.mp (List.all_eq_true.mp hrow j (List.mem_range.mpr hj)) k (List.mem_range.mpr hk)
  have htr : triple i j k = true := by simpa [hij,hjk] using hcheck
  obtain ⟨x,hx,hx'⟩ := List.any_eq_true.mp htr
  obtain ⟨y,hy,hy'⟩ := List.any_eq_true.mp hx'
  obtain ⟨z,hz,hz'⟩ := List.any_eq_true.mp hy'
  obtain ⟨hxy,hxz'⟩ := Bool.and_eq_true_iff.mp hz'
  obtain ⟨hxz,hyz⟩ := Bool.and_eq_true_iff.mp hxz'
  have covered {e w : Nat} (he : e < 31) (hw : w ∈ pool e) (rel : e=i ∨ e=j ∨ e=k) :
      hit A w = true ∨ hit B w = true := by
    have pv := List.all_eq_true.mp (List.all_eq_true.mp allPrivate e (List.mem_range.mpr he)) w hw
    obtain ⟨yes,ex⟩ := Bool.and_eq_true_iff.mp pv
    apply repair w yes
    intro n hn ni nj nk
    have nn : n ≠ e := by rcases rel with h|h|h <;> omega
    have v := List.all_eq_true.mp ex n (List.mem_range.mpr hn)
    simpa [nn] using v
  have cx := covered hi hx (Or.inl rfl)
  have cy := covered hj hy (Or.inr (Or.inl rfl))
  have cz := covered hk hz (Or.inr (Or.inr rfl))
  rcases cx with h|h <;> rcases cy with h'|h' <;> rcases cz with h''|h'' <;> first
    | exact clash_excludes ha hxy h h'
    | exact clash_excludes hb hxy h h'
    | exact clash_excludes ha hxz h h''
    | exact clash_excludes hb hxz h h''
    | exact clash_excludes ha hyz h' h''
    | exact clash_excludes hb hyz h' h''

end Private20580
