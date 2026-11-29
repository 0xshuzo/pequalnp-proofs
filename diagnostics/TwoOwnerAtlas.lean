import PEqualNP.Defs
namespace PEqualNP.Outside.Lpcx119Pivot
def raw : List (Nat × Bool) := [(7,false),(56,false),(448,false),(3584,false),(9,true),(65,true),(72,true),(513,true),(520,true),(576,true),(18,true),(130,true),(144,true),(1026,true),(1040,true),(1152,true),(36,true),(260,true),(288,true),(2052,true),(2080,true),(2304,true)]
def ref : List Nat := [672,644,532,84,1289,1121,1100,673,652,596,786,674,660,1122,1108,1164,676,788,802,2132,2146,2314]
def faults (x : Nat) := (List.range 22).filter (fun k =>
  let (m,edge) := raw.getD k (0,false)
  if edge then (x &&& m)==m else (x &&& m)==0)
def clear (m x : Nat) : Bool := (faults x).all (fun k => !m.testBit k)
def phase (φ : Nat → Bool) (m : Nat) : Prop := ∀ x, clear m x = true →
  ∃ k ∈ faults x, φ (x ^^^ ref.getD k 0) = false
def pick : List (Nat × Bool) → Nat → Nat × Bool
  | [],_ => (0,false)
  | v::s,n =>
    let q := pick s (n/2)
    if n%2=1 then (v.1 ^^^ q.1, v.2 ^^ q.2) else q

theorem pick_sound (φ : Nat → Bool) (lin : ∀ x y, φ (x ^^^ y) = (φ x ^^ φ y))
    (zero : φ 0=false) (st : List (Nat × Bool)) (n : Nat)
    (ok : ∀ v∈st, φ v.1 = v.2) : φ (pick st n).1 = (pick st n).2 := by
  induction st generalizing n with
  | nil => exact zero
  | cons v st ih =>
    have h := ih (n/2) (fun u hu => ok u (by simp [hu]))
    have hv := ok v (by simp)
    by_cases b : n%2=1 <;> simp [pick,b,lin,h,hv]

def localCheck (st : List (Nat × Bool)) (w d : Nat) (b : Bool) (c : Nat) :=
  let q := pick st (c/2)
  if c%2=1 then q == (w,true) else q == (w ^^^ d,b)

theorem local_sound (φ : Nat → Bool) (lin : ∀ x y, φ (x ^^^ y) = (φ x ^^ φ y))
    (zero : φ 0=false) (st : List (Nat × Bool)) (ok : ∀ v∈st, φ v.1 = v.2)
    {w d c : Nat} {b : Bool} (hw : φ w=false) (hc : localCheck st w d b c = true) : φ d=b := by
  have eq := pick_sound φ lin zero st (c/2) ok
  unfold localCheck at hc
  dsimp only at hc
  split at hc
  · have p := beq_iff_eq.mp hc
    rw [p] at eq
    simp [hw] at eq
  · have p := beq_iff_eq.mp hc
    rw [p] at eq
    simpa [lin,hw] using eq

inductive T where
  | close (cs : List Nat)
  | step (x d : Nat) (b : Bool) (cs : List Nat) (next : T)
  | fork (d : Nat) (off onBranch : T)

def run (m : Nat) : T → List (Nat × Bool) → Bool
  | .close cs, st =>
    cs.any (fun c => pick st c == (0,true)) ||
    (List.range 12).all (fun i => cs.any (fun c => pick st c == (2^i,false)))
  | .step x d b cs next,st =>
    clear m x && (faults x).all (fun k => cs.any (localCheck st (x ^^^ ref.getD k 0) d b)) &&
      run m next ((d,b)::st)
  | .fork d a b, st => run m a ((d,false)::st) && run m b ((d,true)::st)

theorem sound (m : Nat) (φ : Nat → Bool) (lin : ∀ x y, φ (x ^^^ y) = (φ x ^^ φ y))
    (zero : φ 0=false) (nonzero : ∃ i<12, φ (2^i)=true) (valid : phase φ m)
    (tr : T) (st : List (Nat × Bool)) (ok : ∀ v∈st, φ v.1=v.2)
    (h : run m tr st=true) : False := by
  induction tr generalizing st with
  | close cs =>
    simp only [run,Bool.or_eq_true] at h
    rcases h with hc | hu
    · obtain ⟨c,_,hc⟩ := List.any_eq_true.mp hc
      have p := beq_iff_eq.mp hc
      have eq := pick_sound φ lin zero st c ok
      rw [p] at eq
      simp [zero] at eq
    · obtain ⟨i,hi,ht⟩ := nonzero
      obtain ⟨c,_,hc⟩ := List.any_eq_true.mp (List.all_eq_true.mp hu i (List.mem_range.mpr hi))
      have eq := pick_sound φ lin zero st c ok
      rw [beq_iff_eq.mp hc] at eq
      simp [ht] at eq
  | step x d b cs next ih =>
    simp only [run,Bool.and_eq_true] at h
    obtain ⟨k,hk,w⟩ := valid x h.1.1
    obtain ⟨c,_,hc⟩ := List.any_eq_true.mp (List.all_eq_true.mp h.1.2 k hk)
    have hd := local_sound φ lin zero st ok w hc
    apply ih ((d,b)::st) _ h.2
    intro v hv
    rcases List.mem_cons.mp hv with rfl | old
    · exact hd
    · exact ok _ old
  | fork d a b ia ib =>
    simp only [run,Bool.and_eq_true] at h
    cases eq : φ d with
    | false =>
      apply ia ((d,false)::st) _ h.1
      intro v hv
      rcases List.mem_cons.mp hv with rfl | old
      · exact eq
      · exact ok _ old
    | true =>
      apply ib ((d,true)::st) _ h.2
      intro v hv
      rcases List.mem_cons.mp hv with rfl | old
      · exact eq
      · exact ok _ old

def tree0 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 586 5 false [4,16,48] (.step 612 3 false [96,130] (.step 598 1 false [2,32] (.step 624 8 false [256,642] (.step 708 64 false [0,514] (.step 1540 512 false [644,1666] (.close [1,2,290,4,2596,97,8,40,145,1554,532,24])))))))))))))
theorem actual0 : run 0 tree0 [] = true := by decide +kernel
def tree1 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 586 5 false [4,16,48] (.step 612 3 false [96,130] (.step 598 1 false [2,32] (.step 626 8 false [644,704] (.step 708 64 false [0,514] (.step 1540 512 false [644,1666] (.close [1,2,290,4,2596,97,8,40,145,1554,532,24])))))))))))))
theorem actual1 : run 1 tree1 [] = true := by decide +kernel
def tree2 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 586 5 false [4,16,48] (.step 612 3 false [96,130] (.step 598 1 false [2,32] (.step 626 8 false [644,704] (.step 724 64 false [0,776] (.step 1548 512 false [640,1666] (.close [1,2,290,4,2596,97,8,40,145,1554,532,24])))))))))))))
theorem actual2 : run 3 tree2 [] = true := by decide +kernel
def tree3 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 586 5 false [4,16,48] (.step 612 3 false [96,130] (.step 598 1 false [2,32] (.step 624 8 false [256,642] (.step 708 64 false [0,514] (.step 1540 512 false [644,1666] (.close [1,2,290,4,2596,97,8,40,145,1554,532,24])))))))))))))
theorem actual3 : run 16 tree3 [] = true := by decide +kernel
def tree4 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 586 5 false [4,16,48] (.step 612 3 false [96,130] (.step 598 1 false [2,32] (.step 626 8 false [644,704] (.step 708 64 false [0,514] (.step 1540 512 false [644,1666] (.close [1,2,290,4,2596,97,8,40,145,1554,532,24])))))))))))))
theorem actual4 : run 17 tree4 [] = true := by decide +kernel
def tree5 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1092 1539 false [12] (.step 2114 2565 false [24] (.step 586 5 false [4,16,48] (.step 612 3 false [96,130] (.step 598 1 false [2,32] (.step 624 8 false [256,642] (.step 708 64 false [0,514] (.step 1604 512 false [644,1664] (.close [1,2,290,4,2596,97,8,40,145,1554,532,24])))))))))))))
theorem actual5 : run 20 tree5 [] = true := by decide +kernel
def tree6 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 586 5 false [4,16,48] (.step 612 3 false [96,130] (.step 598 1 false [2,32] (.step 624 8 false [256,642] (.step 708 64 false [0,514] (.step 1540 512 false [644,1666] (.close [1,2,290,4,2596,97,8,40,145,1554,532,24])))))))))))))
theorem actual6 : run 48 tree6 [] = true := by decide +kernel
def tree7 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 586 5 false [4,16,48] (.step 612 3 false [96,130] (.step 598 1 false [2,32] (.step 626 8 false [644,704] (.step 708 64 false [0,514] (.step 1540 512 false [644,1666] (.close [1,2,290,4,2596,97,8,40,145,1554,532,24])))))))))))))
theorem actual7 : run 49 tree7 [] = true := by decide +kernel
def tree8 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 586 5 false [4,16,48] (.step 612 3 false [96,130] (.step 598 1 false [2,32] (.step 624 8 false [256,642] (.step 724 64 false [0,776] (.step 1548 512 false [640,1666] (.close [1,2,290,4,2596,97,8,40,145,1554,532,24])))))))))))))
theorem actual8 : run 50 tree8 [] = true := by decide +kernel
def tree9 : T := (.step 546 54 false [0] (.step 770 390 false [0] (.step 1036 1560 false [0] (.step 1057 27 false [10] (.step 1092 195 false [6] (.step 2058 2565 false [4] (.step 586 5 false [4,8,24] (.step 612 3 false [8,130] (.step 598 1 false [2,144] (.step 624 8 false [96,578] (.step 708 64 false [0,194] (.step 1540 512 false [516,898] (.close [1,2,1186,4,2340,97,8,40,785,146,276,24])))))))))))))
theorem actual9 : run 56 tree9 [] = true := by decide +kernel
def tree10 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 658 6 false [0,56,64] (.step 678 2 false [0,2] (.step 688 9 false [66,320] (.step 896 65 false [64,706] (.step 1028 1 false [324,834] (.step 1540 512 false [650,1670] (.close [1,2,6,10,2616,16,48,147,1556,308,115,536])))))))))))))
theorem actual10 : run 112 tree10 [] = true := by decide +kernel
def tree11 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 586 5 false [4,16,48] (.step 612 3 false [96,130] (.step 598 1 false [2,32] (.step 624 8 false [256,642] (.step 708 64 false [0,514] (.step 1540 512 false [644,1666] (.close [1,2,290,4,2596,97,8,40,145,1554,532,24])))))))))))))
theorem actual11 : run 176 tree11 [] = true := by decide +kernel
def tree12 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 586 5 false [4,16,48] (.step 612 3 false [96,130] (.step 598 1 false [2,32] (.step 626 8 false [644,704] (.step 708 64 false [0,514] (.step 1540 512 false [644,1666] (.close [1,2,290,4,2596,97,8,40,145,1554,532,24])))))))))))))
theorem actual12 : run 177 tree12 [] = true := by decide +kernel
def tree13 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 586 5 false [4,16,48] (.step 612 3 false [96,130] (.step 598 1 false [2,32] (.step 624 8 false [256,642] (.step 724 64 false [0,776] (.step 1548 512 false [640,1666] (.close [1,2,290,4,2596,97,8,40,145,1554,532,24])))))))))))))
theorem actual13 : run 178 tree13 [] = true := by decide +kernel
def tree14 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 586 5 false [4,16,48] (.step 612 3 false [96,130] (.step 598 1 false [2,32] (.step 626 8 false [644,704] (.step 724 64 false [0,776] (.step 1548 512 false [640,1666] (.close [1,2,290,4,2596,97,8,40,145,1554,532,24])))))))))))))
theorem actual14 : run 179 tree14 [] = true := by decide +kernel
def tree15 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 658 6 false [0,56,64] (.step 678 2 false [0,2] (.step 688 9 false [66,320] (.step 896 65 false [64,706] (.step 1028 1 false [324,834] (.step 1540 512 false [650,1670] (.close [1,2,6,10,2616,16,48,147,1556,308,115,536])))))))))))))
theorem actual15 : run 192 tree15 [] = true := by decide +kernel
def tree16 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 658 6 false [0,56,64] (.step 678 2 false [0,2] (.step 692 9 false [66,326] (.step 898 65 false [68,706] (.step 1028 1 false [324,834] (.step 1540 512 false [650,1670] (.close [1,2,6,10,2616,16,48,147,1556,308,115,536])))))))))))))
theorem actual16 : run 193 tree16 [] = true := by decide +kernel
def tree17 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 658 6 false [0,56,64] (.step 678 2 false [0,2] (.step 688 9 false [66,320] (.step 896 65 false [64,706] (.step 1028 1 false [324,834] (.step 1540 512 false [650,1670] (.close [1,2,6,10,2616,16,48,147,1556,308,115,536])))))))))))))
theorem actual17 : run 208 tree17 [] = true := by decide +kernel
def tree18 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 658 6 false [0,56,64] (.step 678 2 false [0,2] (.step 688 9 false [66,320] (.step 896 65 false [64,706] (.step 1028 1 false [324,834] (.step 1540 512 false [650,1670] (.close [1,2,6,10,2616,16,48,147,1556,308,115,536])))))))))))))
theorem actual18 : run 240 tree18 [] = true := by decide +kernel
def tree19 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 658 6 false [0,56,64] (.step 678 2 false [0,2] (.step 692 9 false [66,326] (.step 898 65 false [68,706] (.step 1028 1 false [324,834] (.step 1540 512 false [650,1670] (.close [1,2,6,10,2616,16,48,147,1556,308,115,536])))))))))))))
theorem actual19 : run 241 tree19 [] = true := by decide +kernel
def tree20 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 658 6 false [0,56,64] (.step 678 2 false [0,2] (.step 688 9 false [66,320] (.step 896 65 false [64,706] (.step 1028 1 false [324,834] (.step 1540 512 false [650,1670] (.close [1,2,6,10,2616,16,48,147,1556,308,115,536])))))))))))))
theorem actual20 : run 480 tree20 [] = true := by decide +kernel
def tree21 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 658 6 false [0,56,64] (.step 678 2 false [0,2] (.step 692 9 false [66,326] (.step 898 65 false [68,706] (.step 1028 1 false [324,834] (.step 1540 512 false [650,1670] (.close [1,2,6,10,2616,16,48,147,1556,308,115,536])))))))))))))
theorem actual21 : run 481 tree21 [] = true := by decide +kernel
def tree22 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 658 6 false [0,56,64] (.step 678 2 false [0,2] (.step 688 9 false [66,320] (.step 896 65 false [64,706] (.step 1028 1 false [324,834] (.step 1540 512 false [650,1670] (.close [1,2,6,10,2616,16,48,147,1556,308,115,536])))))))))))))
theorem actual22 : run 496 tree22 [] = true := by decide +kernel
def tree23 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 658 6 false [0,56,64] (.step 678 2 false [0,2] (.step 692 9 false [66,326] (.step 898 65 false [68,706] (.step 1028 1 false [324,834] (.step 1540 512 false [650,1670] (.close [1,2,6,10,2616,16,48,147,1556,308,115,536])))))))))))))
theorem actual23 : run 497 tree23 [] = true := by decide +kernel
def tree24 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 658 6 false [0,56,64] (.step 678 2 false [0,2] (.step 692 9 false [66,326] (.step 916 65 false [76,388] (.step 1044 1 false [2,72] (.step 1556 512 false [6,146] (.close [1,2,6,10,2616,16,48,147,1556,308,115,536])))))))))))))
theorem actual24 : run 499 tree24 [] = true := by decide +kernel
def tree25 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 658 6 false [0,56,64] (.step 678 2 false [0,2] (.step 688 9 false [66,320] (.step 896 65 false [64,706] (.step 1028 1 false [324,834] (.step 1540 512 false [650,1670] (.close [1,2,6,10,2616,16,48,147,1556,308,115,536])))))))))))))
theorem actual25 : run 1008 tree25 [] = true := by decide +kernel
def tree26 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 586 5 false [4,16,48] (.step 612 3 false [96,130] (.step 614 1 false [192,260] (.step 624 8 false [256,642] (.step 708 64 false [0,514] (.step 1540 512 false [644,1666] (.close [1,2,290,4,2596,97,8,40,145,1554,532,24])))))))))))))
theorem actual26 : run 1040 tree26 [] = true := by decide +kernel
def tree27 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 586 5 false [4,16,48] (.step 612 3 false [96,130] (.step 614 1 false [192,260] (.step 628 8 false [256,648] (.step 708 64 false [0,514] (.step 1540 512 false [644,1666] (.close [1,2,290,4,2596,97,8,40,145,1554,532,24])))))))))))))
theorem actual27 : run 1041 tree27 [] = true := by decide +kernel
def tree28 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1092 1539 false [12] (.step 2114 2565 false [24] (.step 586 5 false [4,16,48] (.step 612 3 false [96,130] (.step 614 1 false [192,260] (.step 624 8 false [256,642] (.step 708 64 false [0,514] (.step 1604 512 false [644,1664] (.close [1,2,290,4,2596,97,8,40,145,1554,532,24])))))))))))))
theorem actual28 : run 1044 tree28 [] = true := by decide +kernel
def tree29 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 586 5 false [4,16,48] (.step 612 3 false [96,130] (.step 614 1 false [192,260] (.step 624 8 false [256,642] (.step 708 64 false [0,514] (.step 1540 512 false [644,1666] (.close [1,2,290,4,2596,97,8,40,145,1554,532,24])))))))))))))
theorem actual29 : run 1056 tree29 [] = true := by decide +kernel
def tree30 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 586 5 false [4,16,48] (.step 612 3 false [96,130] (.step 614 1 false [192,260] (.step 624 8 false [256,642] (.step 708 64 false [0,514] (.step 1540 512 false [644,1666] (.close [1,2,290,4,2596,97,8,40,145,1554,532,24])))))))))))))
theorem actual30 : run 1072 tree30 [] = true := by decide +kernel
def tree31 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 649 5 false [0,60,80] (.step 612 3 false [96,130] (.step 614 1 false [192,260] (.step 624 8 false [256,642] (.step 708 64 false [0,514] (.step 1540 512 false [644,1666] (.close [1,2,290,4,2596,97,8,40,145,1554,532,24])))))))))))))
theorem actual31 : run 1120 tree31 [] = true := by decide +kernel
def tree32 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 804 6 false [0,56,64] (.step 678 2 false [0,2] (.step 688 9 false [66,320] (.step 896 65 false [64,706] (.step 1028 1 false [324,834] (.step 1540 512 false [650,1670] (.close [1,2,6,10,2616,16,48,147,1556,308,115,536])))))))))))))
theorem actual32 : run 1136 tree32 [] = true := by decide +kernel
def tree33 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 586 5 false [4,16,48] (.step 612 3 false [96,130] (.step 614 1 false [192,260] (.step 624 8 false [256,642] (.step 708 64 false [0,514] (.step 1540 512 false [644,1666] (.close [1,2,290,4,2596,97,8,40,145,1554,532,24])))))))))))))
theorem actual33 : run 1184 tree33 [] = true := by decide +kernel
def tree34 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 586 5 false [4,16,48] (.step 612 3 false [96,130] (.step 614 1 false [192,260] (.step 624 8 false [256,642] (.step 708 64 false [0,514] (.step 1540 512 false [644,1666] (.close [1,2,290,4,2596,97,8,40,145,1554,532,24])))))))))))))
theorem actual34 : run 1200 tree34 [] = true := by decide +kernel
def tree35 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 586 5 false [4,16,48] (.step 612 3 false [96,130] (.step 614 1 false [192,260] (.step 628 8 false [256,648] (.step 708 64 false [0,514] (.step 1540 512 false [644,1666] (.close [1,2,290,4,2596,97,8,40,145,1554,532,24])))))))))))))
theorem actual35 : run 1201 tree35 [] = true := by decide +kernel
def tree36 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 804 6 false [0,56,64] (.step 678 2 false [0,2] (.step 688 9 false [66,320] (.step 896 65 false [64,706] (.step 1028 1 false [324,834] (.step 1540 512 false [650,1670] (.close [1,2,6,10,2616,16,48,147,1556,308,115,536])))))))))))))
theorem actual36 : run 1216 tree36 [] = true := by decide +kernel
def tree37 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 804 6 false [0,56,64] (.step 678 2 false [0,2] (.step 688 9 false [66,320] (.step 896 65 false [64,706] (.step 1028 1 false [324,834] (.step 1540 512 false [650,1670] (.close [1,2,6,10,2616,16,48,147,1556,308,115,536])))))))))))))
theorem actual37 : run 1232 tree37 [] = true := by decide +kernel
def tree38 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 804 6 false [0,56,64] (.step 678 2 false [0,2] (.step 688 9 false [66,320] (.step 896 65 false [64,706] (.step 1028 1 false [324,834] (.step 1540 512 false [650,1670] (.close [1,2,6,10,2616,16,48,147,1556,308,115,536])))))))))))))
theorem actual38 : run 1504 tree38 [] = true := by decide +kernel
def tree39 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 804 6 false [0,56,64] (.step 678 2 false [0,2] (.step 688 9 false [66,320] (.step 896 65 false [64,706] (.step 1028 1 false [324,834] (.step 1540 512 false [650,1670] (.close [1,2,6,10,2616,16,48,147,1556,308,115,536])))))))))))))
theorem actual39 : run 1520 tree39 [] = true := by decide +kernel
def tree40 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 649 5 false [0,60,80] (.step 677 1 false [0,2] (.step 680 8 false [0,322] (.step 768 2 false [448,838] (.step 896 64 false [136,1412] (.step 1540 512 false [648,1666] (.close [1,2,290,4,97,8,2600,16,48,149,1558,540])))))))))))))
theorem actual40 : run 1536 tree40 [] = true := by decide +kernel
def tree41 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 804 6 false [0,56,64] (.step 678 2 false [0,2] (.step 688 9 false [66,320] (.step 896 65 false [64,706] (.step 1028 1 false [324,834] (.step 1540 512 false [650,1670] (.close [1,2,6,10,2616,16,48,147,1556,308,115,536])))))))))))))
theorem actual41 : run 1552 tree41 [] = true := by decide +kernel
def tree42 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 649 5 false [0,60,80] (.step 677 1 false [0,2] (.step 680 8 false [0,322] (.step 768 2 false [448,838] (.step 896 64 false [136,1412] (.step 1540 512 false [648,1666] (.close [1,2,290,4,97,8,2600,16,48,149,1558,540])))))))))))))
theorem actual42 : run 1568 tree42 [] = true := by decide +kernel
def tree43 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 804 6 false [0,56,64] (.step 678 2 false [0,2] (.step 688 9 false [66,320] (.step 896 65 false [64,706] (.step 1028 1 false [324,834] (.step 1540 512 false [650,1670] (.close [1,2,6,10,2616,16,48,147,1556,308,115,536])))))))))))))
theorem actual43 : run 1584 tree43 [] = true := by decide +kernel
def tree44 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 649 5 false [0,60,80] (.step 677 1 false [0,2] (.step 680 8 false [0,322] (.step 768 2 false [448,838] (.step 896 64 false [136,1412] (.step 1540 512 false [648,1666] (.close [1,2,290,4,97,8,2600,16,48,149,1558,540])))))))))))))
theorem actual44 : run 1632 tree44 [] = true := by decide +kernel
def tree45 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1092 1539 false [12] (.step 2114 2565 false [24] (.step 649 5 false [0,60,80] (.step 677 1 false [0,2] (.step 680 8 false [0,322] (.step 768 2 false [448,838] (.step 896 64 false [136,1412] (.step 1668 512 false [8,148] (.close [1,2,290,4,97,8,2600,16,48,149,1558,540])))))))))))))
theorem actual45 : run 1636 tree45 [] = true := by decide +kernel
def tree46 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 804 6 false [0,56,64] (.step 678 2 false [0,2] (.step 688 9 false [66,320] (.step 896 65 false [64,706] (.step 1028 1 false [324,834] (.step 1540 512 false [650,1670] (.close [1,2,6,10,2616,16,48,147,1556,308,115,536])))))))))))))
theorem actual46 : run 1648 tree46 [] = true := by decide +kernel
def tree47 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1092 1539 false [12] (.step 2114 2565 false [24] (.step 804 6 false [0,56,64] (.step 678 2 false [0,2] (.step 688 9 false [66,320] (.step 896 65 false [64,706] (.step 1156 1 false [4,72] (.step 1668 512 false [10,146] (.close [1,2,6,10,2616,16,48,147,1556,308,115,536])))))))))))))
theorem actual47 : run 1652 tree47 [] = true := by decide +kernel
def tree48 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 804 6 false [0,56,64] (.step 678 2 false [0,2] (.step 688 9 false [66,320] (.step 896 65 false [64,706] (.step 1028 1 false [324,834] (.step 1540 512 false [650,1670] (.close [1,2,6,10,2616,16,48,147,1556,308,115,536])))))))))))))
theorem actual48 : run 1744 tree48 [] = true := by decide +kernel
def tree49 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 586 5 false [4,16,48] (.step 612 3 false [96,130] (.step 614 1 false [192,260] (.step 624 8 false [256,642] (.step 708 64 false [0,514] (.step 1540 512 false [644,1666] (.close [1,2,290,4,2596,97,8,40,145,1554,532,24])))))))))))))
theorem actual49 : run 3120 tree49 [] = true := by decide +kernel
def tree50 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 593 5 false [0,68,112] (.step 612 3 false [96,130] (.step 614 1 false [192,260] (.step 624 8 false [256,642] (.step 708 64 false [0,514] (.step 1540 512 false [644,1666] (.close [1,2,290,4,2596,97,8,40,145,1554,532,24])))))))))))))
theorem actual50 : run 3152 tree50 [] = true := by decide +kernel
def tree51 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 586 5 false [4,16,48] (.step 612 3 false [96,130] (.step 614 1 false [192,260] (.step 624 8 false [256,642] (.step 708 64 false [0,514] (.step 1540 512 false [644,1666] (.close [1,2,290,4,2596,97,8,40,145,1554,532,24])))))))))))))
theorem actual51 : run 3216 tree51 [] = true := by decide +kernel
def tree52 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 586 5 false [4,16,48] (.step 612 3 false [96,130] (.step 614 1 false [192,260] (.step 624 8 false [256,642] (.step 708 64 false [0,514] (.step 1540 512 false [644,1666] (.close [1,2,290,4,2596,97,8,40,145,1554,532,24])))))))))))))
theorem actual52 : run 3248 tree52 [] = true := by decide +kernel
def tree53 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 586 5 false [4,16,48] (.step 612 3 false [96,130] (.step 614 1 false [192,260] (.step 628 8 false [256,648] (.step 708 64 false [0,514] (.step 1540 512 false [644,1666] (.close [1,2,290,4,2596,97,8,40,145,1554,532,24])))))))))))))
theorem actual53 : run 3249 tree53 [] = true := by decide +kernel
def tree54 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 804 6 false [0,56,64] (.step 692 11 false [32,162] (.step 774 2 false [66,228] (.step 896 65 false [64,710] (.step 1028 1 false [332,834] (.step 1540 512 false [666,1670] (.close [1,2,6,8,40,139,1548,300,107,528,2608,26])))))))))))))
theorem actual54 : run 3264 tree54 [] = true := by decide +kernel
def tree55 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 593 5 false [0,68,112] (.step 612 3 false [96,130] (.step 614 1 false [192,260] (.step 624 8 false [256,642] (.step 708 64 false [0,514] (.step 1540 512 false [644,1666] (.close [1,2,290,4,2596,97,8,40,145,1554,532,24])))))))))))))
theorem actual55 : run 3344 tree55 [] = true := by decide +kernel
def tree56 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 804 6 false [0,56,64] (.step 692 11 false [32,162] (.step 774 2 false [66,228] (.step 896 65 false [64,710] (.step 1028 1 false [332,834] (.step 1540 512 false [666,1670] (.close [1,2,6,8,40,139,1548,300,107,528,2608,26])))))))))))))
theorem actual56 : run 3360 tree56 [] = true := by decide +kernel
def tree57 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 593 5 false [0,68,112] (.step 612 3 false [96,130] (.step 614 1 false [192,260] (.step 624 8 false [256,642] (.step 708 64 false [0,514] (.step 1540 512 false [644,1666] (.close [1,2,290,4,2596,97,8,40,145,1554,532,24])))))))))))))
theorem actual57 : run 3392 tree57 [] = true := by decide +kernel
def tree58 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 593 5 false [0,68,112] (.step 612 3 false [96,130] (.step 614 1 false [192,260] (.step 624 8 false [256,642] (.step 708 64 false [0,514] (.step 1540 512 false [644,1666] (.close [1,2,290,4,2596,97,8,40,145,1554,532,24])))))))))))))
theorem actual58 : run 3408 tree58 [] = true := by decide +kernel
def tree59 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 593 5 false [0,68,112] (.step 612 3 false [96,130] (.step 614 1 false [192,260] (.step 624 8 false [256,642] (.step 724 64 false [0,776] (.step 1556 512 false [2,144] (.close [1,2,290,4,2596,97,8,40,145,1554,532,24])))))))))))))
theorem actual59 : run 3410 tree59 [] = true := by decide +kernel
def tree60 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 804 6 false [0,56,64] (.step 692 11 false [32,162] (.step 774 2 false [66,228] (.step 896 65 false [64,710] (.step 1028 1 false [332,834] (.step 1540 512 false [666,1670] (.close [1,2,6,8,40,139,1548,300,107,528,2608,26])))))))))))))
theorem actual60 : run 3552 tree60 [] = true := by decide +kernel
def tree61 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 804 6 false [0,56,64] (.step 692 11 false [32,162] (.step 774 2 false [66,228] (.step 896 65 false [64,710] (.step 1028 1 false [332,834] (.step 1540 512 false [666,1670] (.close [1,2,6,8,40,139,1548,300,107,528,2608,26])))))))))))))
theorem actual61 : run 3840 tree61 [] = true := by decide +kernel
def tree62 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 804 6 false [0,56,64] (.step 692 11 false [32,162] (.step 774 2 false [66,228] (.step 896 65 false [64,710] (.step 1028 1 false [332,834] (.step 1540 512 false [666,1670] (.close [1,2,6,8,40,139,1548,300,107,528,2608,26])))))))))))))
theorem actual62 : run 3888 tree62 [] = true := by decide +kernel
def tree63 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 804 6 false [0,56,64] (.step 692 11 false [32,162] (.step 774 2 false [66,228] (.step 896 65 false [64,710] (.step 1028 1 false [332,834] (.step 1540 512 false [666,1670] (.close [1,2,6,8,40,139,1548,300,107,528,2608,26])))))))))))))
theorem actual63 : run 3968 tree63 [] = true := by decide +kernel
def tree64 : T := (.step 546 54 false [0] (.step 770 390 false [0] (.step 1036 1560 false [0] (.step 1057 27 false [10] (.step 1092 195 false [6] (.step 2058 2565 false [4] (.step 804 6 false [0,32,64] (.step 692 11 false [16,146] (.step 774 2 false [34,132] (.step 896 65 false [288,870] (.step 1028 1 false [268,450] (.step 1540 512 false [538,902] (.close [1,2,6,8,40,779,140,1196,107,272,2352,26])))))))))))))
theorem actual64 : run 3976 tree64 [] = true := by decide +kernel
def tree65 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 586 5 false [4,16,48] (.step 612 3 false [96,130] (.step 614 1 false [192,260] (.step 624 8 false [256,642] (.step 708 64 false [0,514] (.step 1540 512 false [644,1666] (.close [1,2,290,4,2596,97,8,40,145,1554,532,24])))))))))))))
theorem actual65 : run 11440 tree65 [] = true := by decide +kernel
def tree66 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 586 5 false [4,16,48] (.step 612 3 false [96,130] (.step 614 1 false [192,260] (.step 628 8 false [256,648] (.step 708 64 false [0,514] (.step 1540 512 false [644,1666] (.close [1,2,290,4,2596,97,8,40,145,1554,532,24])))))))))))))
theorem actual66 : run 11441 tree66 [] = true := by decide +kernel
def tree67 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 586 5 false [4,16,48] (.step 612 3 false [96,130] (.step 614 1 false [192,260] (.step 628 8 false [256,648] (.step 724 64 false [0,776] (.step 1548 512 false [640,1666] (.close [1,2,290,4,2596,97,8,40,145,1554,532,24])))))))))))))
theorem actual67 : run 11443 tree67 [] = true := by decide +kernel
def tree68 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 804 6 false [0,56,64] (.step 692 11 false [32,162] (.step 774 2 false [66,228] (.step 896 65 false [64,710] (.step 1028 1 false [332,834] (.step 1540 512 false [666,1670] (.close [1,2,6,8,40,139,1548,300,107,528,2608,26])))))))))))))
theorem actual68 : run 11456 tree68 [] = true := by decide +kernel
def tree69 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 804 6 false [0,56,64] (.step 692 11 false [32,162] (.step 774 2 false [66,228] (.step 900 65 false [74,262] (.step 1028 1 false [332,834] (.step 1540 512 false [666,1670] (.close [1,2,6,8,40,139,1548,300,107,528,2608,26])))))))))))))
theorem actual69 : run 11457 tree69 [] = true := by decide +kernel
def tree70 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 804 6 false [0,56,64] (.step 692 11 false [32,162] (.step 774 2 false [66,228] (.step 900 65 false [74,262] (.step 1028 1 false [332,834] (.step 1540 512 false [666,1670] (.close [1,2,6,8,40,139,1548,300,107,528,2608,26])))))))))))))
theorem actual70 : run 11505 tree70 [] = true := by decide +kernel
def tree71 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 593 5 false [0,68,112] (.step 612 3 false [96,130] (.step 614 1 false [192,260] (.step 624 8 false [256,642] (.step 708 64 false [0,514] (.step 1540 512 false [644,1666] (.close [1,2,290,4,2596,97,8,40,145,1554,532,24])))))))))))))
theorem actual71 : run 11600 tree71 [] = true := by decide +kernel
def tree72 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 593 5 false [0,68,112] (.step 612 3 false [96,130] (.step 614 1 false [192,260] (.step 628 8 false [256,648] (.step 708 64 false [0,514] (.step 1540 512 false [644,1666] (.close [1,2,290,4,2596,97,8,40,145,1554,532,24])))))))))))))
theorem actual72 : run 11601 tree72 [] = true := by decide +kernel
def tree73 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 593 5 false [0,68,112] (.step 612 3 false [96,130] (.step 614 1 false [192,260] (.step 628 8 false [256,648] (.step 724 64 false [0,776] (.step 1556 512 false [2,144] (.close [1,2,290,4,2596,97,8,40,145,1554,532,24])))))))))))))
theorem actual73 : run 11603 tree73 [] = true := by decide +kernel
def tree74 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 804 6 false [0,56,64] (.step 692 11 false [32,162] (.step 774 2 false [66,228] (.step 896 65 false [64,710] (.step 1028 1 false [332,834] (.step 1540 512 false [666,1670] (.close [1,2,6,8,40,139,1548,300,107,528,2608,26])))))))))))))
theorem actual74 : run 11744 tree74 [] = true := by decide +kernel
def tree75 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 804 6 false [0,56,64] (.step 692 11 false [32,162] (.step 774 2 false [66,228] (.step 900 65 false [74,262] (.step 1028 1 false [332,834] (.step 1540 512 false [666,1670] (.close [1,2,6,8,40,139,1548,300,107,528,2608,26])))))))))))))
theorem actual75 : run 11745 tree75 [] = true := by decide +kernel
def tree76 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 804 6 false [0,56,64] (.step 692 11 false [32,162] (.step 774 2 false [66,228] (.step 900 65 false [74,262] (.step 1028 1 false [332,834] (.step 1540 512 false [666,1670] (.close [1,2,6,8,40,139,1548,300,107,528,2608,26])))))))))))))
theorem actual76 : run 11761 tree76 [] = true := by decide +kernel
def tree77 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 804 6 false [0,56,64] (.step 692 11 false [32,162] (.step 916 67 false [36,192] (.step 550 2 false [386,520] (.step 1044 1 false [6,66] (.step 1556 512 false [14,134] (.close [1,2,4,36,135,1544,296,103,14,528,2608,22])))))))))))))
theorem actual77 : run 11763 tree77 [] = true := by decide +kernel
def tree78 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 804 6 false [0,56,64] (.step 678 2 false [0,2] (.step 816 9 false [64,166] (.step 896 65 false [64,706] (.step 1028 1 false [324,834] (.step 1540 512 false [650,1670] (.close [1,2,6,10,2616,16,48,147,1556,308,115,536])))))))))))))
theorem actual78 : run 12480 tree78 [] = true := by decide +kernel
def tree79 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 804 6 false [0,56,64] (.step 678 2 false [0,2] (.step 816 9 false [64,166] (.step 896 65 false [64,706] (.step 1028 1 false [324,834] (.step 1540 512 false [650,1670] (.close [1,2,6,10,2616,16,48,147,1556,308,115,536])))))))))))))
theorem actual79 : run 12576 tree79 [] = true := by decide +kernel
def tree80 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 804 6 false [0,56,64] (.step 678 2 false [0,2] (.step 816 9 false [64,166] (.step 896 65 false [64,706] (.step 1028 1 false [324,834] (.step 1540 512 false [650,1670] (.close [1,2,6,10,2616,16,48,147,1556,308,115,536])))))))))))))
theorem actual80 : run 12768 tree80 [] = true := by decide +kernel
def tree81 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 804 6 false [0,56,64] (.step 678 2 false [0,2] (.step 816 9 false [64,166] (.step 896 65 false [64,706] (.step 1028 1 false [324,834] (.step 1540 512 false [650,1670] (.close [1,2,6,10,2616,16,48,147,1556,308,115,536])))))))))))))
theorem actual81 : run 13104 tree81 [] = true := by decide +kernel
def tree82 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 804 6 false [0,56,64] (.step 1140 11 false [72,162] (.step 774 2 false [66,228] (.step 900 65 false [74,262] (.step 1028 1 false [332,834] (.step 1540 512 false [666,1670] (.close [1,2,6,8,40,139,1548,300,107,528,2608,26])))))))))))))
theorem actual82 : run 15601 tree82 [] = true := by decide +kernel
def tree83 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 804 6 false [0,56,64] (.step 790 2 false [0,2] (.step 816 9 false [64,166] (.step 896 65 false [64,706] (.step 1028 1 false [324,834] (.step 1540 512 false [650,1670] (.close [1,2,6,10,2616,16,48,147,1556,308,115,536])))))))))))))
theorem actual83 : run 31200 tree83 [] = true := by decide +kernel
def tree84 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 804 6 false [0,56,64] (.step 790 2 false [0,2] (.step 816 9 false [64,166] (.step 896 65 false [64,706] (.step 1028 1 false [324,834] (.step 1540 512 false [650,1670] (.close [1,2,6,10,2616,16,48,147,1556,308,115,536])))))))))))))
theorem actual84 : run 31440 tree84 [] = true := by decide +kernel
def tree85 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 804 6 false [0,56,64] (.step 1188 3 false [8,162] (.step 614 1 false [192,262] (.step 628 8 false [256,652] (.step 740 64 false [0,1816] (.step 1572 512 false [1666,2224] (.close [1,2,4,8,145,1554,306,532,2612,113,24,56])))))))))))))
theorem actual85 : run 32243 tree85 [] = true := by decide +kernel
def tree86 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 586 5 false [4,16,48] (.step 780 3 false [32,114] (.step 654 1 false [2,320] (.step 624 8 false [256,642] (.step 708 64 false [0,514] (.step 1540 512 false [644,1666] (.close [1,2,290,4,2596,97,8,40,145,1554,532,24])))))))))))))
theorem actual86 : run 66576 tree86 [] = true := by decide +kernel
def tree87 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 586 5 false [4,16,48] (.step 780 3 false [32,114] (.step 654 1 false [2,320] (.step 668 8 false [0,132] (.step 708 64 false [0,514] (.step 1540 512 false [644,1666] (.close [1,2,290,4,2596,97,8,40,145,1554,532,24])))))))))))))
theorem actual87 : run 66577 tree87 [] = true := by decide +kernel
def tree88 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1092 1539 false [12] (.step 2114 2565 false [24] (.step 586 5 false [4,16,48] (.step 780 3 false [32,114] (.step 654 1 false [2,320] (.step 624 8 false [256,642] (.step 708 64 false [0,514] (.step 1604 512 false [644,1664] (.close [1,2,290,4,2596,97,8,40,145,1554,532,24])))))))))))))
theorem actual88 : run 66580 tree88 [] = true := by decide +kernel
def tree89 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 586 5 false [4,16,48] (.step 780 3 false [32,114] (.step 654 1 false [2,320] (.step 624 8 false [256,642] (.step 708 64 false [0,514] (.step 1540 512 false [644,1666] (.close [1,2,290,4,2596,97,8,40,145,1554,532,24])))))))))))))
theorem actual89 : run 66592 tree89 [] = true := by decide +kernel
def tree90 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 586 5 false [4,16,48] (.step 780 3 false [32,114] (.step 654 1 false [2,320] (.step 624 8 false [256,642] (.step 708 64 false [0,514] (.step 1540 512 false [644,1666] (.close [1,2,290,4,2596,97,8,40,145,1554,532,24])))))))))))))
theorem actual90 : run 66608 tree90 [] = true := by decide +kernel
def tree91 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 649 5 false [0,60,80] (.step 780 3 false [32,114] (.step 654 1 false [2,320] (.step 624 8 false [256,642] (.step 708 64 false [0,514] (.step 1540 512 false [644,1666] (.close [1,2,290,4,2596,97,8,40,145,1554,532,24])))))))))))))
theorem actual91 : run 66656 tree91 [] = true := by decide +kernel
def tree92 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 1162 6 false [0,84,96] (.step 916 67 false [18,96] (.step 1038 2 false [80,322] (.step 560 9 false [262,640] (.step 1028 1 false [322,844] (.step 1540 512 false [646,1690] (.close [1,2,6,8,40,139,524,2604,107,1552,304,26])))))))))))))
theorem actual92 : run 66672 tree92 [] = true := by decide +kernel
def tree93 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 586 5 false [4,16,48] (.step 780 3 false [32,114] (.step 654 1 false [2,320] (.step 624 8 false [256,642] (.step 708 64 false [0,514] (.step 1540 512 false [644,1666] (.close [1,2,290,4,2596,97,8,40,145,1554,532,24])))))))))))))
theorem actual93 : run 66720 tree93 [] = true := by decide +kernel
def tree94 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 586 5 false [4,16,48] (.step 780 3 false [32,114] (.step 654 1 false [2,320] (.step 624 8 false [256,642] (.step 708 64 false [0,514] (.step 1540 512 false [644,1666] (.close [1,2,290,4,2596,97,8,40,145,1554,532,24])))))))))))))
theorem actual94 : run 66736 tree94 [] = true := by decide +kernel
def tree95 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 586 5 false [4,16,48] (.step 780 3 false [32,114] (.step 654 1 false [2,320] (.step 668 8 false [0,132] (.step 708 64 false [0,514] (.step 1540 512 false [644,1666] (.close [1,2,290,4,2596,97,8,40,145,1554,532,24])))))))))))))
theorem actual95 : run 66737 tree95 [] = true := by decide +kernel
def tree96 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 1162 6 false [0,84,96] (.step 916 67 false [18,96] (.step 1038 2 false [80,322] (.step 560 9 false [262,640] (.step 1028 1 false [322,844] (.step 1540 512 false [646,1690] (.close [1,2,6,8,40,139,524,2604,107,1552,304,26])))))))))))))
theorem actual96 : run 66752 tree96 [] = true := by decide +kernel
def tree97 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 1162 6 false [0,84,96] (.step 916 67 false [18,96] (.step 1038 2 false [80,322] (.step 560 9 false [262,640] (.step 1028 1 false [322,844] (.step 1540 512 false [646,1690] (.close [1,2,6,8,40,139,524,2604,107,1552,304,26])))))))))))))
theorem actual97 : run 66768 tree97 [] = true := by decide +kernel
def tree98 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 1162 6 false [0,84,96] (.step 916 67 false [18,96] (.step 1038 2 false [80,322] (.step 560 9 false [262,640] (.step 1028 1 false [322,844] (.step 1540 512 false [646,1690] (.close [1,2,6,8,40,139,524,2604,107,1552,304,26])))))))))))))
theorem actual98 : run 67040 tree98 [] = true := by decide +kernel
def tree99 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 1162 6 false [0,84,96] (.step 916 67 false [18,96] (.step 1038 2 false [80,322] (.step 560 9 false [262,640] (.step 1028 1 false [322,844] (.step 1540 512 false [646,1690] (.close [1,2,6,8,40,139,524,2604,107,1552,304,26])))))))))))))
theorem actual99 : run 67056 tree99 [] = true := by decide +kernel
def tree100 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 649 5 false [0,60,80] (.step 780 3 false [32,114] (.step 654 1 false [2,320] (.step 668 8 false [0,132] (.step 896 64 false [132,1410] (.step 1540 512 false [644,1666] (.close [1,2,290,4,2596,97,8,40,145,1554,532,24])))))))))))))
theorem actual100 : run 67072 tree100 [] = true := by decide +kernel
def tree101 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 1162 6 false [0,84,96] (.step 916 67 false [18,96] (.step 1038 2 false [80,322] (.step 560 9 false [262,640] (.step 1028 1 false [322,844] (.step 1540 512 false [646,1690] (.close [1,2,6,8,40,139,524,2604,107,1552,304,26])))))))))))))
theorem actual101 : run 67088 tree101 [] = true := by decide +kernel
def tree102 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 649 5 false [0,60,80] (.step 780 3 false [32,114] (.step 654 1 false [2,320] (.step 668 8 false [0,132] (.step 896 64 false [132,1410] (.step 1540 512 false [644,1666] (.close [1,2,290,4,2596,97,8,40,145,1554,532,24])))))))))))))
theorem actual102 : run 67104 tree102 [] = true := by decide +kernel
def tree103 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 1162 6 false [0,84,96] (.step 916 67 false [18,96] (.step 1038 2 false [80,322] (.step 560 9 false [262,640] (.step 1028 1 false [322,844] (.step 1540 512 false [646,1690] (.close [1,2,6,8,40,139,524,2604,107,1552,304,26])))))))))))))
theorem actual103 : run 67120 tree103 [] = true := by decide +kernel
def tree104 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 649 5 false [0,60,80] (.step 780 3 false [32,114] (.step 654 1 false [2,320] (.step 668 8 false [0,132] (.step 896 64 false [132,1410] (.step 1540 512 false [644,1666] (.close [1,2,290,4,2596,97,8,40,145,1554,532,24])))))))))))))
theorem actual104 : run 67168 tree104 [] = true := by decide +kernel
def tree105 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1092 1539 false [12] (.step 2114 2565 false [24] (.step 649 5 false [0,60,80] (.step 780 3 false [32,114] (.step 654 1 false [2,320] (.step 668 8 false [0,132] (.step 896 64 false [132,1410] (.step 1668 512 false [4,144] (.close [1,2,290,4,2596,97,8,40,145,1554,532,24])))))))))))))
theorem actual105 : run 67172 tree105 [] = true := by decide +kernel
def tree106 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 1162 6 false [0,84,96] (.step 916 67 false [18,96] (.step 1038 2 false [80,322] (.step 560 9 false [262,640] (.step 1028 1 false [322,844] (.step 1540 512 false [646,1690] (.close [1,2,6,8,40,139,524,2604,107,1552,304,26])))))))))))))
theorem actual106 : run 67184 tree106 [] = true := by decide +kernel
def tree107 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1092 1539 false [12] (.step 2114 2565 false [24] (.step 1162 6 false [0,84,96] (.step 916 67 false [18,96] (.step 1294 2 false [80,356] (.step 688 9 false [130,640] (.step 1156 1 false [2,68] (.step 1668 512 false [6,138] (.close [1,2,6,8,40,139,524,2604,107,1552,304,26])))))))))))))
theorem actual107 : run 67188 tree107 [] = true := by decide +kernel
def tree108 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 1162 6 false [0,84,96] (.step 916 67 false [18,96] (.step 1038 2 false [80,322] (.step 560 9 false [262,640] (.step 1028 1 false [322,844] (.step 1540 512 false [646,1690] (.close [1,2,6,8,40,139,524,2604,107,1552,304,26])))))))))))))
theorem actual108 : run 67280 tree108 [] = true := by decide +kernel
def tree109 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 586 5 false [4,16,48] (.step 780 3 false [32,114] (.step 598 1 false [2,32] (.step 624 8 false [256,642] (.step 708 64 false [0,514] (.step 1540 512 false [644,1666] (.close [1,2,290,4,2596,97,8,40,145,1554,532,24])))))))))))))
theorem actual109 : run 67632 tree109 [] = true := by decide +kernel
def tree110 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 586 5 false [4,16,48] (.step 780 3 false [32,114] (.step 661 1 false [0,258] (.step 624 8 false [256,642] (.step 708 64 false [0,514] (.step 1540 512 false [644,1666] (.close [1,2,290,4,2596,97,8,40,145,1554,532,24])))))))))))))
theorem actual110 : run 68656 tree110 [] = true := by decide +kernel
def tree111 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 586 5 false [4,16,48] (.step 780 3 false [32,114] (.step 668 8 false [0,66] (.step 582 1 false [130,384] (.step 708 64 false [0,516] (.step 1540 512 false [648,1666] (.close [1,2,290,4,36,97,8,2600,145,1554,20,536])))))))))))))
theorem actual111 : run 76977 tree111 [] = true := by decide +kernel
def tree112 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 658 6 false [0,56,64] (.step 790 2 false [0,2] (.step 688 9 false [66,320] (.step 896 65 false [64,706] (.step 1028 1 false [324,834] (.step 1540 512 false [650,1670] (.close [1,2,6,10,2616,16,48,147,1556,308,115,536])))))))))))))
theorem actual112 : run 98832 tree112 [] = true := by decide +kernel
def tree113 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 2316 6 false [0,18,24] (.step 916 67 false [18,96] (.step 1038 2 false [80,322] (.step 560 9 false [262,640] (.step 1028 1 false [322,844] (.step 1540 512 false [646,1690] (.close [1,2,6,8,40,139,524,2604,107,1552,304,26])))))))))))))
theorem actual113 : run 99856 tree113 [] = true := by decide +kernel
def tree114 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1092 1539 false [12] (.step 2114 2565 false [24] (.step 649 5 false [0,60,80] (.step 780 3 false [32,114] (.step 782 1 false [64,228] (.step 680 8 false [0,642] (.step 896 64 false [132,1410] (.step 1792 512 false [1928,3460] (.close [1,2,290,4,2596,97,8,40,145,1554,532,24])))))))))))))
theorem actual114 : run 105060 tree114 [] = true := by decide +kernel
def tree115 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1092 1539 false [12] (.step 2114 2565 false [24] (.step 1106 6 false [0,12,64] (.step 790 2 false [0,2] (.step 816 9 false [64,166] (.step 896 65 false [64,706] (.step 1280 1 false [960,1732] (.step 1792 512 false [1922,3466] (.close [1,2,6,10,2616,16,48,147,1556,308,115,536])))))))))))))
theorem actual115 : run 105076 tree115 [] = true := by decide +kernel
def tree116 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1092 1539 false [12] (.step 2114 2565 false [24] (.step 2316 6 false [0,18,24] (.step 1294 2 false [40,178] (.step 816 9 false [64,166] (.step 896 65 false [64,706] (.step 1280 1 false [960,1732] (.step 1792 512 false [1922,3466] (.close [1,2,6,10,2616,16,48,147,1556,308,115,536])))))))))))))
theorem actual116 : run 106100 tree116 [] = true := by decide +kernel
def tree117 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 586 5 false [4,16,48] (.step 801 3 false [0,114] (.step 661 1 false [0,258] (.step 624 8 false [256,642] (.step 708 64 false [0,514] (.step 1540 512 false [644,1666] (.close [1,2,290,4,2596,97,8,40,145,1554,532,24])))))))))))))
theorem actual117 : run 199728 tree117 [] = true := by decide +kernel
def tree118 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 586 5 false [4,16,48] (.step 810 8 false [0,210] (.step 580 3 false [66,192] (.step 582 1 false [132,384] (.step 708 64 false [0,520] (.step 1540 512 false [656,1666] (.close [1,2,290,4,36,97,137,1546,12,16,2608,536])))))))))))))
theorem actual118 : run 208049 tree118 [] = true := by decide +kernel
def tree119 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 593 5 false [0,68,112] (.step 801 3 false [0,114] (.step 675 1 false [0,2] (.step 624 8 false [256,642] (.step 736 64 false [0,1796] (.step 1568 512 false [1666,2184] (.close [1,2,290,4,2596,97,8,40,145,1554,532,24])))))))))))))
theorem actual119 : run 218450 tree119 [] = true := by decide +kernel
def tree120 : T := (.step 546 54 false [0] (.step 770 390 false [0] (.step 1036 1560 false [0] (.step 1057 27 false [10] (.step 1092 195 false [6] (.step 2058 2565 false [4] (.step 658 6 false [0,32,64] (.step 818 11 false [16,146] (.step 646 2 false [0,290] (.step 896 65 false [288,870] (.step 1028 1 false [268,450] (.step 1540 512 false [538,902] (.close [1,2,6,8,40,779,140,1196,107,272,2352,26])))))))))))))
theorem actual120 : run 254856 tree120 [] = true := by decide +kernel
def tree121 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 586 5 false [4,16,48] (.step 810 8 false [0,210] (.step 580 3 false [66,192] (.step 582 1 false [132,384] (.step 708 64 false [0,520] (.step 1540 512 false [656,1666] (.close [1,2,290,4,36,97,137,1546,12,16,2608,536])))))))))))))
theorem actual121 : run 732337 tree121 [] = true := by decide +kernel
def tree122 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 586 5 false [4,16,48] (.step 810 8 false [0,210] (.step 866 64 false [0,292] (.step 524 3 false [128,386] (.step 526 1 false [256,772] (.step 1548 512 false [640,1672] (.close [1,2,34,97,133,6,8,296,1548,16,2608,532])))))))))))))
theorem actual122 : run 732339 tree122 [] = true := by decide +kernel
def tree123 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 1169 6 false [4,16,48] (.step 1329 11 false [40,178] (.step 1156 3 false [2,16] (.step 582 1 false [134,384] (.step 708 64 false [0,524] (.step 1540 512 false [664,1666] (.close [1,2,4,137,1546,298,12,44,105,528,2608,24])))))))))))))
theorem actual123 : run 732353 tree123 [] = true := by decide +kernel
def tree124 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 1169 6 false [4,16,48] (.step 1329 11 false [40,178] (.step 1156 3 false [2,16] (.step 582 1 false [134,384] (.step 708 64 false [0,524] (.step 1540 512 false [664,1666] (.close [1,2,4,137,1546,298,12,44,105,528,2608,24])))))))))))))
theorem actual124 : run 732401 tree124 [] = true := by decide +kernel
def tree125 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 593 5 false [0,68,112] (.step 801 3 false [0,114] (.step 661 1 false [0,258] (.step 689 8 false [132,640] (.step 708 64 false [0,514] (.step 1540 512 false [644,1666] (.close [1,2,290,4,2596,97,8,40,145,1554,532,24])))))))))))))
theorem actual125 : run 732497 tree125 [] = true := by decide +kernel
def tree126 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 593 5 false [0,68,112] (.step 801 3 false [0,114] (.step 661 1 false [0,258] (.step 689 8 false [132,640] (.step 724 64 false [0,776] (.step 1556 512 false [2,144] (.close [1,2,290,4,2596,97,8,40,145,1554,532,24])))))))))))))
theorem actual126 : run 732499 tree126 [] = true := by decide +kernel
def tree127 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 1169 6 false [4,16,48] (.step 1329 11 false [40,178] (.step 1156 3 false [2,16] (.step 582 1 false [134,384] (.step 708 64 false [0,524] (.step 1540 512 false [664,1666] (.close [1,2,4,137,1546,298,12,44,105,528,2608,24])))))))))))))
theorem actual127 : run 732641 tree127 [] = true := by decide +kernel
def tree128 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 1169 6 false [4,16,48] (.step 1329 11 false [40,178] (.step 1156 3 false [2,16] (.step 582 1 false [134,384] (.step 708 64 false [0,524] (.step 1540 512 false [664,1666] (.close [1,2,4,137,1546,298,12,44,105,528,2608,24])))))))))))))
theorem actual128 : run 732657 tree128 [] = true := by decide +kernel
def tree129 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 1169 6 false [4,16,48] (.step 1329 11 false [40,178] (.step 1441 67 false [208,356] (.step 1044 3 false [2,32] (.step 1045 1 false [6,66] (.step 1556 512 false [12,132] (.close [1,2,133,38,6,1544,296,101,12,528,2608,20])))))))))))))
theorem actual129 : run 732659 tree129 [] = true := by decide +kernel
def tree130 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 2337 6 false [2,8,80] (.step 1329 11 false [40,178] (.step 1156 3 false [2,16] (.step 582 1 false [134,384] (.step 708 64 false [0,524] (.step 1540 512 false [664,1666] (.close [1,2,4,137,1546,298,12,44,105,528,2608,24])))))))))))))
theorem actual130 : run 736497 tree130 [] = true := by decide +kernel
def tree131 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 1162 6 false [0,84,96] (.step 930 67 false [18,96] (.step 1038 2 false [80,322] (.step 1058 1 false [6,546] (.step 1066 8 false [14,1094] (.step 1570 512 false [28,2188] (.close [1,2,4,8,40,141,526,2606,1552,304,109,28])))))))))))))
theorem actual131 : run 742899 tree131 [] = true := by decide +kernel
def tree132 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.step 2337 6 false [2,8,80] (.step 1441 67 false [104,178] (.step 2082 3 false [2,268] (.step 2083 1 false [6,538] (.step 2090 8 false [12,1076] (.step 2594 512 false [24,2152] (.close [1,2,4,137,522,2602,12,44,105,1552,304,24])))))))))))))
theorem actual132 : run 753139 tree132 [] = true := by decide +kernel
def tree133 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.fork 517 (.step 100 6 false [98,128] (.step 86 2 false [0,38] (.step 112 9 false [270,640] (.step 132 1 false [28,514] (.step 196 64 false [58,1030] (.close [96,1,2,6,8,1547,524,176,24,58,283,2588])))))) (.step 10 69 false [32,35] (.step 1572 0 true [215,277] (.close [1]))))))))))
theorem actual133 : run 798912 tree133 [] = true := by decide +kernel
def tree134 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.fork 72 (.step 514 13 false [32,98] (.step 516 6 false [66,198] (.step 518 2 false [134,398] (.step 1028 1 false [334,862] (.step 1540 512 false [670,1726] (.close [1,2,4,135,1592,12,79,2576,304,536,62,30])))))) (.step 28 520 false [0,3] (.step 196 0 true [7,133] (.close [1]))))))))))
theorem actual134 : run 998641 tree134 [] = true := by decide +kernel
end PEqualNP.Outside.Lpcx119Pivot
