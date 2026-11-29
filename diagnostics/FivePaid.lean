import PEqualNP.Outside.L_meta_9752

namespace PEqualNP.Outside.L_meta_9750.DeletionPrices
open PEqualNP.Outside.L_meta_9752.Engine

def names (xs : List (Nat × Nat × Nat)) : List (Sig × Row × Row) :=
  xs.map (fun x => (inputs.getD x.1 zero,Fin.ofNat 2048 x.2.1,Fin.ofNat 2048 x.2.2))
theorem priced (T : Sig) (mask q prior L off on : Nat) (swaps : List Nat)
    (xs : List (Nat × Nat × Nat)) (lower : Face true q prior)
    (valid : checkLift (swaps.map swapRows ++ fixRows off on) T (varsX mask)
      (varsX q) (graphGoal q) (names xs)=true)
    (pt : properB T=true) (pg : properB (graphGoal q)=true)
    (fee : L ≤ prior + ((names xs).map Prod.fst).toFinset.card) :
    Lower true (varsX mask) T L := by
  intro p bank reached hit
  exact fee.trans (lift_ok valid (proper_of _ pt) (proper_of _ pg) lower p bank reached hit)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
def face0 : Sig := 0xfffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffefffefffffffefffffffefffffffefffefffefffffffefffffffefffffffefffffffefffffffefffffffefffffefefffffefefffffffafffffffafffffffafffafffafffffffafffffffafffffafafafafafafffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffefffeffffffeeffffffeeffffffeeffeeffeefffffffefffffffcfffffffefffffffcfffffffefffffffcfffffefefffffcfcfffffffafffffff0fffffffafff0fff0ffffffaaffffff00ffffaaaa00000000
theorem price_face0 : Lower true (varsX 2047) face0 17 :=
  priced face0 2047 2047 17 17 0 0 [] [] h4063_17
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def face1 : Sig := 0xfffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffefffefffffffefffffffefffffffefffefffefffffffefffffffefffffffefffffffefffffffefffffffefffffefefffffefefffffffafffffffafffffffafffafffafffffffafffffffafffffafafafafafafffffffefffffffefffffffcfffffffcfffffffefffffffefffffffcfffffffcfffffffefffffffefffffffcfffcfffcffffffeeffffffeeffffffccffccffccfffffffefffffffefffffffcfffffffcfffffffefffffffefffffcfcfffffcfcfffffffafffffffafffffff0fff0fff0ffffffaaffffffaaffff000000000000
theorem price_face1 : Lower true (varsX 2047) face1 16 :=
  priced face1 2047 1023 15 16 32 0 [32, 33, 50, 67, 165, 134, 135, 152, 169] [(5, 16, 48)] h2015_15
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def face2 : Sig := 0xfffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffefffefffffffefffffffefffffffefffefffefffffffefffffffefffffffefffffffefffffffefffffffefffffefefffffefefffffffefffffffefffffffefffefffefffffffefffffffefffffefefefefefefffffffefffffffefffffffcfffffffcfffffffefffffffefffffffcfffffffcfffffffefffffffefffffffcfffcfffcffffffeeffffffeeffffffccffccffccfffffffefffffffafffffffcfffffff0fffffffefffffffafffffcfcfffff0f0fffffffefffffffafffffffcfff0fff0ffffffeeffffffaaffffcccc00000000
theorem price_face2 : Lower true (varsX 2047) face2 17 :=
  priced face2 2047 2047 17 17 0 0 [16, 50, 134, 169] [] h4063_17
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def face3 : Sig := 0xfffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffefffefffffffefffffffefffffffefffefffefffffffefffffffefffffffefffffffefffffffefffffffefffffefefffffefeffffffeeffffffeeffffffeeffeeffeeffffffeeffffffeeffffeeeeeeeeeeeefffffffefffffffefffffffcfffffffcfffffffefffffffefffffffcfffffffcfffffffefffffffefffffffcfffcfffcfffffffefffffffefffffffcfffcfffcfffffffefffffffafffffffcfffffff0fffffffefffffffafffffcfcfffff0f0ffffffeeffffffaaffffffccff00ff00ffffffeeffffffaaffffcccc00000000
theorem price_face3 : Lower true (varsX 2047) face3 16 :=
  priced face3 2047 1023 15 16 128 0 [32, 49, 101, 134, 167] [(7, 8, 136)] h2015_15
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def face4 : Sig := 0xfffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffefffefffffffefffffffefffffffefffefffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffeffffffeeffffffeeffffffeeffeeffeeffffffeeffffffeeffffffeeffeeffeefffffffefffffffefffffffcfffffffcfffffffefffffffefffffffcfffffffcfffffffefffffffefffffffcfffcfffcfffffefefffffefefffffcfcfcfcfcfcfffffffefffffffafffffffcfffffff0fffffffefffffffafffffffcfffffff0ffffffeeffffffaaffffffccff00ff00ffffeeeeffffaaaaffffcccc00000000
theorem price_face4 : Lower true (varsX 2047) face4 16 :=
  priced face4 2047 1023 15 16 128 0 [49, 101, 167, 169] [(7, 8, 136)] h2015_15
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def face5 : Sig := 0xfffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffefffefffefffeffffffeeffffffeeffffffeeffffffeeffffffeeffffffeeffeeffeeffeeffeefffffffefffffffefffffffcfffffffcfffffffefffffffefffffffcfffffffcfffffffefffffffefffffffcfffffffcfffffefefffffefefffffcfcfffffcfcfffffffefffffffafffffffcfffffff0fffffffefffffffafffcfffcfff0fff0ffffffeeffffffaaffffffccffffff00ffffeeeeffffaaaacccccccc00000000
theorem price_face5 : Lower true (varsX 2047) face5 16 :=
  priced face5 2047 1023 15 16 32 0 [165, 166, 167, 168, 169] [(5, 2, 34)] h2015_15
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def face6 : Sig := 0xfffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffefffffffefffffffffffffffefffffffefffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffefffeffffffffffffffeeffffffeeffffffeeffffffffffffffeeffeeffeeffeeffeefffffffffffffffefffffffffffffffcfffffffffffffffefffffffffffffffcfffffffffffffffefffffffcfffffffcfffffffffffffefefffffcfcfffffcfcfffffffffffffffafffffffffffffff0fffffffffffffffafffffffffff0fff0ffffffffffffffaaffffff00ffffff00ffffffffffffaaaa0000000000000000
theorem price_face6 : Lower true (varsX 2047) face6 17 :=
  priced face6 2047 2047 17 17 0 0 [80, 97, 114, 131, 148, 165, 166, 167, 168, 169] [] h4063_17
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def face7 : Sig := 0xfffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffefffffffefffffffffffffffefffffffefffffffefffffffffffffffefffffffffffffffefffffffffffefffefffffffffffefffeffffffffffffffeeffffffeeffffffeeffffffffffeeffeeffeeffeeffeeffeefffffffffffffffcfffffffffffffffcfffffffffffffffcfffffffffffffffcfffffffffffffffcfffffffcfffffffcfffffffffffffcfcfffffcfcfffffcfcfffffffffffffffcfffffffffffffff0fffffffffffcfffcfffffffffff0fff0ffffffffffffffccffffff00ffffff00ffffffffcccccccc0000000000000000
theorem price_face7 : Lower true (varsX 2047) face7 16 :=
  priced face7 2047 1023 15 16 1 0 [160, 49, 50, 67, 164, 165, 118, 167] [(0, 1024, 1025)] h2015_15
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def face8 : Sig := 0xfffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffefffffffefffffffffffffffefffffffffffffffefffffffffffefffefffffffffffefffeffffffffffffffeeffffffffffffffeeffffffffffeeffeeffeeffeeffeeffeefffffffffffffffefffffffffffffffefffffffffffffffcfffffffffffffffcfffffffffffffefefffffffffffffefefffffffffffffcfcfffffcfcfffffcfcfffffffffffffffefffffffffffffffafffffffffffcfffcfffffffffff0fff0ffffffffffffeeeeffffffffffffaaaaffffffffcccccccc0000000000000000
theorem price_face8 : Lower true (varsX 2047) face8 17 :=
  priced face8 2047 2047 17 17 0 0 [80, 129, 114, 99, 164, 149, 134, 151] [] h4063_17
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def face9 : Sig := 0xfffffffffffffffefffffffffffffffefffffffffffffffefffffffefffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffefffffffeffffffffffffffeeffffffffffffffeeffffffffffffffeeffffffeeffffffeeffffffffffffffeeffffffffffffffeeffffffffffeeffeeffeeffeeffeeffeefffffffffffffffefffffffffffffffefffffffffffffffcfffffffcfffffffcfffffffffffffefefffffffffffffefefffffffffffffcfcfffffcfcfffffcfcffffffffffffffeeffffffffffffffaaffffffffffffffccffffff00ffffff00ffffffffffffeeeeffffffffffffaaaaffffffffcccccccc0000000000000000
theorem price_face9 : Lower true (varsX 2047) face9 16 :=
  priced face9 2047 1023 15 16 4 0 [16, 49, 162, 165, 118, 135, 168, 169] [(2, 512, 516)] h2015_15
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def face10 : Sig := 0xfffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffefffefffffffffffefffeffffffffffffffeeffffffffffffffeeffffffffffffffeeffffffeeffffffeeffffffffffffffeeffffffffffffffeeffffffffffeeffeeffeeffeeffeeffeefffffffffffffffefffffffffffffffafffffffffffffffcfffffffffffffff0fffffffffffffffefffffffffffffffafffffffffffcfffcfffffffffff0fff0ffffffffffffffeeffffffffffffffaaffffffffffffffccffffff00ffffff00ffffffffffffeeeeffffffffffffaaaaffffffffcccccccc0000000000000000
theorem price_face10 : Lower true (varsX 2047) face10 16 :=
  priced face10 2047 1023 15 16 4 0 [16, 162, 164, 165, 166, 135, 169] [(2, 512, 516)] h2015_15
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def face11 : Sig := 0xfffffffffffffffefffffffffffffffefffffffffffffffcfffffffffffffffcfffffffffffffffefffffffffffffffefffffffffffffffcfffffffffffffffcfffffffffffffffefffffffffffffffefffffffffffffffcfffffffcfffffffcfffffffffffffefefffffffffffffefefffffffffffffcfcfffffcfcfffffcfcfffffffffffffffefffffffffffffffafffffffffffffffcfffffffffffffff0fffffffffffffffefffffffffffffffafffffffffffcfffcfffffffffff0fff0ffffffffffffffeeffffffffffffffaaffffffffffffffccffffff00ffffff00ffffffffffffeeeeffffffffffffaaaaffffffffcccccccc0000000000000000
theorem price_face11 : Lower true (varsX 2047) face11 16 :=
  priced face11 2047 1023 15 16 1 0 [160, 161, 162, 163, 164, 165, 166, 167, 168, 169] [(0, 128, 129)] h2015_15
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def deletion (k : Nat) : Sig :=
  let x := fun i : Nat => if i = k then zero else inputs.getD (if i < k then i else i-1) zero
  (x 0 &&& x 7) ||| (x 0 &&& x 11) ||| (x 1 &&& x 6) ||| (x 1 &&& x 10) ||| (x 1 &&& x 11) ||| (x 2 &&& x 9) ||| (x 2 &&& x 10) ||| (x 3 &&& x 8) ||| (x 3 &&& x 9) ||| (x 3 &&& x 11) ||| (x 4 &&& x 7) ||| (x 4 &&& x 8) ||| (x 4 &&& x 10) ||| (x 5 &&& x 6) ||| (x 5 &&& x 7) ||| (x 5 &&& x 9)
theorem exact0 : Lower true (varsX 2047) (deletion 0) 17 := by
  rw [show deletion 0 = face0 by decide +kernel]
  exact price_face0
theorem exact1 : Lower true (varsX 2047) (deletion 1) 16 := by
  rw [show deletion 1 = face1 by decide +kernel]
  exact price_face1
theorem exact2 : Lower true (varsX 2047) (deletion 2) 17 := by
  rw [show deletion 2 = face2 by decide +kernel]
  exact price_face2
theorem exact3 : Lower true (varsX 2047) (deletion 3) 16 := by
  rw [show deletion 3 = face3 by decide +kernel]
  exact price_face3
theorem exact4 : Lower true (varsX 2047) (deletion 4) 16 := by
  rw [show deletion 4 = face4 by decide +kernel]
  exact price_face4
theorem exact5 : Lower true (varsX 2047) (deletion 5) 16 := by
  rw [show deletion 5 = face5 by decide +kernel]
  exact price_face5
theorem exact6 : Lower true (varsX 2047) (deletion 6) 17 := by
  rw [show deletion 6 = face6 by decide +kernel]
  exact price_face6
theorem exact7 : Lower true (varsX 2047) (deletion 7) 16 := by
  rw [show deletion 7 = face7 by decide +kernel]
  exact price_face7
theorem exact8 : Lower true (varsX 2047) (deletion 8) 17 := by
  rw [show deletion 8 = face8 by decide +kernel]
  exact price_face8
theorem exact9 : Lower true (varsX 2047) (deletion 9) 16 := by
  rw [show deletion 9 = face9 by decide +kernel]
  exact price_face9
theorem exact10 : Lower true (varsX 2047) (deletion 10) 16 := by
  rw [show deletion 10 = face10 by decide +kernel]
  exact price_face10
theorem exact11 : Lower true (varsX 2047) (deletion 11) 16 := by
  rw [show deletion 11 = face11 by decide +kernel]
  exact price_face11
namespace ActualStates
abbrev Board := Fin 12 → Bool
def posted (x : Board) : Bool := (x 0 && x 7) || (x 0 && x 11) || (x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9)
def inputAt (q : Nat) (i : Fin 12) : Sig :=
  if i.val=q then zero else inputs.getD (if i.val < q then i.val else i.val-1) zero
def embed (q : Nat) (r : Row) : Board := fun i => observe (inputAt q i) r
theorem restricted_posted (q : Nat) : restrictRows (embed q) posted = observe (deletion q) := by
  funext r
  simp only [restrictRows,embed,posted,observe,bit,deletion,inputAt,BitVec.getLsbD_and,BitVec.getLsbD_or]
  all_goals rfl

inductive Code where
  | pin (i : Fin 12)
  | gate (op : Nat) (a b : Code)
def val : Code → Wire Board
  | .pin i => fun x => x i
  | .gate d a b => comb d (val a) (val b)
def projected (q : Nat) : Code → Sig
  | .pin i => inputAt q i
  | .gate d a b => bin d (projected q a) (projected q b)
theorem restricted_code (q : Nat) (c : Code) :
    restrictRows (embed q) (val c) = observe (projected q c) := by
  induction c with
  | pin i => rfl
  | gate d a b ia ib => rw [val,projected,restrict_comb,ia,ib,obs_bin]
theorem restricted_codes (q : Nat) (cs : List Code) :
    (cs.map val).map (restrictRows (embed q)) = (cs.map (projected q)).map observe := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons,restricted_code,ih]
def hasWord (roots : List Sig) (w : Sig) : Bool := freeWord roots w || roots.contains (neg w)
theorem hasWord_ok {roots w} (h : hasWord roots w=true) :
    Available true (roots.map observe) (observe w) := by
  have hh : freeWord roots w = true ∨ roots.contains (neg w) = true := by simpa only [hasWord,Bool.or_eq_true] using h
  rcases hh with h | h
  · exact freeWord_ok h
  · have mem : neg w ∈ roots := by simpa only [List.contains_eq_mem,decide_eq_true_eq] using h
    exact Or.inr (Or.inr ⟨rfl,by rw [←obs_neg]; exact List.mem_map_of_mem mem⟩)
def fixed (w : Sig) := w==zero || w==one
theorem fixed_mass (xs : List Sig) : xs.countP fixed ≤ mass (xs.map observe) := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih =>
    rw [List.map_cons,mass_cons,List.countP_cons]
    by_cases h : fixed a = true
    · have hc : Constant (observe a) := by
        have two : a=zero ∨ a=one := by simpa only [fixed,Bool.or_eq_true,beq_iff_eq] using h
        rcases two with rfl | rfl
        · exact ⟨false,funext bit_zero⟩
        · exact ⟨true,funext bit_one⟩
      simp only [h,ite_true,cost,if_pos hc]
      omega
    · simp only [h,Bool.false_eq_true,ite_false]
      omega

def freeCheck (q : Nat) (cs : List Code) :=
  (cs.map (projected q)).all (hasWord (varsX 2047))
theorem price_run {cs : List Code} {q k L : Nat}
    (run : Run true posted k (cs.map val))
    (proper' : properB (deletion q) = true)
    (price : Lower true (varsX 2047) (deletion q) L)
    (bank : freeCheck q cs = true) :
    L + (cs.map (projected q)).countP fixed ≤ k := by
  have supply' : supply true ((varsX 2047).map observe) ((cs.map val).map (restrictRows (embed q))) := by
    rw [restricted_codes]
    intro v hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    exact hasWord_ok (List.all_eq_true.mp bank _ hw)
  have le := projected_bound (embed q) run (by rw [restricted_posted]; exact observe_proper (proper_of _ proper'))
    (p:=0) Reach.start supply' (by rw [restricted_posted]; exact price)
  rw [restricted_codes] at le
  have c := fixed_mass (cs.map (projected q))
  omega
abbrev Plan := List (Bool × Sig × Sig)
def extendPool (w : List Sig) (s : Bool × Sig × Sig) :=
  prime s.1 s.2.1 s.2.2 :: w
def rebuilt (w : List Sig) : Plan → List Sig
  | [] => w
  | s::ss => rebuilt (extendPool w s) ss
def payOK (w : List Sig) : Plan → Bool
  | [] => true
  | s::ss => (hasWord w s.2.1 && hasWord w s.2.2) && payOK (extendPool w s) ss

theorem rebuild {roots w : List Sig} {n : Nat} (t : Plan)
    (r : Reach true (roots.map observe) n (w.map observe)) (ok : payOK w t=true) :
    Reach true (roots.map observe) (n+t.length) ((rebuilt w t).map observe) := by
  induction t generalizing w n with
  | nil => simpa [rebuilt] using r
  | cons s t ih =>
    simp only [payOK,Bool.and_eq_true] at ok
    have r' := Reach.two s.1 r (hasWord_ok ok.1.1) (hasWord_ok ok.1.2)
    have ep : observe (prime s.1 s.2.1 s.2.2) = combine s.1 (observe s.2.1) (observe s.2.2) := by
      funext j
      cases s.1 <;> simp [prime,observe,combine,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    have r'' : Reach true (roots.map observe) (n+1) ((extendPool w s).map observe) := by
      simpa only [extendPool,List.map_cons,ep] using r'
    have e := ih r'' ok.2
    simpa only [rebuilt,List.length_cons, Nat.add_right_comm, Nat.add_assoc, Nat.add_comm] using e

theorem paidBound {cs : List Code} {q k L : Nat} (t : Plan)
    (run : Run true posted k (cs.map val)) (proper' : properB (deletion q) = true)
    (price : Lower true (varsX 2047) (deletion q) L)
    (ok : payOK (varsX 2047) t=true)
    (valid : (cs.map (projected q)).all (hasWord (rebuilt (varsX 2047) t)) = true) :
    L + (cs.map (projected q)).countP fixed ≤ t.length + k := by
  have r := rebuild t (Reach.start (roots := (varsX 2047).map observe) (u := true)) ok
  have sup : supply true ((rebuilt (varsX 2047) t).map observe)
      ((cs.map val).map (restrictRows (embed q))) := by
    rw [restricted_codes]
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact hasWord_ok (List.all_eq_true.mp valid _ hb)
  have le := projected_bound (embed q) run (by rw [restricted_posted]; exact observe_proper (proper_of _ proper'))
    r sup (by rw [restricted_posted]; exact price)
  rw [restricted_codes] at le
  have mc := fixed_mass (cs.map (projected q))
  omega
def s12 : Code := .gate 1 (Code.pin 1) (Code.pin 3)
def s13 : Code := .gate 1 (Code.pin 1) (Code.pin 9)
def s14 : Code := .gate 1 (Code.pin 3) (Code.pin 11)
def s15 : Code := .gate 1 (Code.pin 4) (Code.pin 7)
def s16 : Code := .gate 1 (Code.pin 9) (Code.pin 11)
def s17 : Code := .gate 3 (Code.pin 0) (Code.pin 4)
def plan : Plan := [(true,projected 0 (Code.pin 1),projected 0 (Code.pin 3)),(true,projected 0 (Code.pin 1),projected 0 (Code.pin 9)),(true,projected 0 (Code.pin 3),projected 0 (Code.pin 11)),(true,projected 0 (Code.pin 4),projected 0 (Code.pin 7)),(true,projected 0 (Code.pin 9),projected 0 (Code.pin 11))]
def testBank : List Code := [Code.pin 0,Code.pin 2,Code.pin 5,Code.pin 6,Code.pin 7,Code.pin 8,Code.pin 10,s12,s13,s14,s15,s16,s17]
theorem closed {k} (run : Run true posted k (testBank.map val)) : 13 ≤ k := by
  have h := paidBound (q:=0) plan run (by decide +kernel) exact0
    (by decide +kernel) (by decide +kernel)
  have finitePart : 13 + plan.length ≤ 17 + (testBank.map (projected 0)).countP fixed := by decide +kernel
  omega
end ActualStates
end PEqualNP.Outside.L_meta_9750.DeletionPrices
