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
def initial (a b : Fin 12) (d m : Nat) : List Code :=
  .gate d (.pin a) (.pin b) :: (((List.finRange 12).filter (fun i =>
    (i != a || m.testBit 0) && (i != b || m.testBit 1))).map Code.pin)

theorem firstAnd {k} (run : Run true posted k ((initial 0 1 0 3).map val)) : 19 ≤ k := by
  have bound := price_run (q:=0) run (by decide +kernel) exact0 (by decide +kernel)
  exact (by decide +kernel : 19 ≤ 17 + ((initial 0 1 0 3).map (projected 0)).countP fixed).trans bound

theorem run_agree {R u g k ws} (run : @Run R u g k ws) (x y : R) :
    (∀ v ∈ ws, v x = v y) → g x = g y := by
  induction run using Run.ind with
  | stop => exact fun h => h _ (by simp)
  | perm eq _ ih => exact fun h => ih (fun v hv => h v (eq.mem_iff.mp hv))
  | @two s a b rest op hd ka kb _ ih =>
    intro h
    apply ih
    intro v hv
    rcases List.mem_cons.mp hv with rfl | htail
    · have ha := h a (by simp)
      have hb := h b (by simp)
      simp only [comb,combine,inv]
      split_ifs <;> simp_all
    · rcases mem_kept htail with rfl | htail
      · exact h _ (by simp)
      · rcases mem_kept htail with rfl | hr
        · exact h _ (by simp)
        · exact h _ (by simp [hr])
def sample (r : Nat) : Board := fun i => r.testBit i.val
def collision (cs : List Code) (row : Nat × Nat) :=
  let a := sample row.1
  let b := sample row.2
  (posted a != posted b) && cs.all (fun c => val c a == val c b)
theorem collision_no_run {cs k rs} (run : Run true posted k (cs.map val))
    (bad : collision cs rs=true) : False := by
  have facts : posted (sample rs.1) ≠ posted (sample rs.2) ∧
      ∀ c ∈ cs, val c (sample rs.1) = val c (sample rs.2) := by
    simpa only [collision,Bool.and_eq_true,bne_iff_ne,List.all_eq_true,beq_iff_eq] using bad
  apply facts.1
  apply run_agree run
  intro v hv
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hv
  exact facts.2 c hc
def lowVertex (i : Fin 12) := i.val==0 || i.val==2 || i.val==6 || i.val==8
def lowerAt (i : Fin 12) := if lowVertex i then 17 else 16
def exceptional (a b : Fin 12) (d : Fin 4) := d.val==1 && !lowVertex a && !lowVertex b
def pick (a b : Fin 12) (d : Fin 4) :=
  if d.val==3 || (d.val==1 && !lowVertex a) then b else a
def priceCheck (a b : Fin 12) (d : Fin 4) :=
  let q := pick a b d
  let cs := initial a b d.val 3
  freeCheck q.val cs && decide (17 < lowerAt q + (cs.map (projected q.val)).countP fixed)
def hint0 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,2,2,36,0,0,6,2,2,6,0,0,36,76,78,76,6,41,6,6,78,6,41,41,76,30,30,36,6,18,6,6,30,6,18,18,36,6,7,6,21,21,162,7,7,162,6,21,6,6,9,6,3,3,178,9,9,178,3,3,6,6,13,6,5,5,36,13,13,36,5,5,6,33,33,162,6,8,6,6,33,6,8,8,162,6,29,6,19,19,36,29,29,36,6,19,6,6,56,6,43,43,76,56,56,76,6,43,6,6,103,6,91,91,107,103,103,107,6,91,6,6,164,6,154,154,162,162,164,162,6,154,6]
def hint1 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,52,1,0,41,0,0,52,0,1,41,1,24,24,38,0,18,0,0,24,0,18,18,38,0,16,0,1,7,1,1,16,1,0,7,0,0,3,0,9,9,88,3,3,88,0,9,0,27,27,88,0,5,0,0,27,0,5,5,88,0,12,0,8,8,14,12,12,14,0,8,0,0,23,0,19,19,38,23,23,38,0,19,0,0,48,0,43,43,50,48,48,50,0,43,0,0,94,0,88,91,88,88,94,88,0,91,0,0,160,0,154,154,155,155,160,155,0,154,0]
def hint2 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,41,42,41,18,18,90,42,42,90,18,18,41,31,31,71,7,7,41,31,31,41,7,7,71,41,45,41,3,3,90,45,45,90,3,3,41,41,49,41,5,5,52,49,49,52,5,5,41,32,32,41,8,8,78,32,32,78,8,8,41,41,62,41,19,19,71,62,62,71,19,19,41,53,53,90,41,43,41,41,53,41,43,43,90,41,103,41,90,91,90,90,103,90,41,91,41,41,168,41,154,154,196,168,168,196,41,154,41]
def hint3 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,18,21,18,7,7,42,21,21,42,7,7,18,18,34,18,3,3,20,20,34,20,3,3,18,18,22,18,5,5,24,22,22,24,5,5,18,15,15,18,8,8,30,15,15,30,8,8,18,25,25,42,18,19,18,18,25,18,19,19,42,18,46,18,42,43,42,42,46,42,18,43,18,18,96,18,91,91,120,96,96,120,18,91,18,18,157,18,154,154,158,157,157,158,18,154,18]
def hint4 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,3,7,4,4,21,3,3,21,4,4,7,7,13,7,5,5,16,13,13,16,5,5,7,10,10,21,7,8,7,7,10,7,8,8,21,7,19,7,21,25,21,19,19,21,7,25,7,7,48,7,43,43,58,48,48,58,7,43,7,7,91,7,92,93,92,91,91,92,7,93,7,7,160,7,154,154,175,160,160,175,7,154,7]
def hint5 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,13,9,3,5,3,3,13,3,5,5,9,3,8,3,9,10,9,8,8,9,3,10,3,3,23,3,19,19,34,23,23,34,3,19,3,3,43,3,45,46,45,43,43,45,3,46,3,3,94,3,91,91,100,94,94,100,3,91,3,3,154,3,157,157,167,154,154,167,3,157,3]
def hint6 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,8,5,12,12,13,8,8,13,5,12,5,5,19,5,22,23,22,19,19,22,5,23,5,5,43,5,48,48,49,43,43,49,5,48,5,5,91,5,94,94,101,91,91,101,5,94,5,5,154,5,160,160,166,154,154,166,5,160,5]
def hint7 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,19,8,28,29,28,19,19,28,8,29,8,8,43,8,56,56,57,43,43,57,8,56,8,8,91,8,103,103,105,91,91,105,8,103,8,8,154,8,168,168,169,154,154,169,8,168,8]
def hint8 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,19,43,19,61,61,62,43,43,62,19,61,19,19,91,19,114,114,119,91,91,119,19,114,19,19,154,19,176,176,182,154,154,182,19,176,19]
def hint9 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,43,91,43,130,130,132,91,91,132,43,130,43,43,154,43,194,194,197,154,154,197,43,194,43]
def hint10 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,91,154,91,219,219,221,154,154,221,91,219,91]
def hint11 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def givenRows : Array (Nat × Nat) := #[(79,77),(91,89),(94,92),(109,77),(125,93),(127,63),(143,142),(158,142),(159,31),(174,142),(175,47),(191,63),(205,77),(206,142),(206,204),(213,85),(220,204),(221,93),(271,263),(303,47),(303,295),(311,295),(327,263),(333,77),(333,325),(341,85),(341,325),(357,293),(391,263),(398,142),(398,390),(402,386),(419,291),(422,294),(422,390),(453,325),(453,452),(454,390),(454,452),(460,452),(484,452),(535,531),(539,531),(543,31),(544,1313),(563,531),(567,55),(575,63),(589,77),(595,531),(595,593),(597,85),(597,593),(601,89),(601,593),(625,593),(654,142),(658,530),(658,642),(712,200),(720,592),(775,263),(787,531),(787,771),(803,291),(803,771),(805,293),(835,771),(835,833),(836,324),(837,325),(837,833),(848,832),(864,832),(865,833),(899,771),(899,898),(902,390),(902,898),(906,898),(930,898),(961,833),(962,898),(964,452),(976,960),(1026,1313),(1040,593),(1040,1097),(1066,1064),(1067,1065),(1069,1065),(1071,47),(1081,1065),(1087,63),(1101,77),(1101,1097),(1109,85),(1112,1096),(1113,1097),(1117,93),(1128,1096),(1129,1065),(1129,1097),(1162,138),(1162,1160),(1192,1064),(1225,1097),(1225,1224),(1226,1224),(1228,204),(1228,1224),(1232,1216),(1240,1224),(1256,1224),(1315,291),(1315,1313),(1317,293),(1317,1313),(1318,294),(1321,1065),(1321,1313),(1329,1313),(1349,325),(1353,1345),(1376,1312),(1377,1345),(1409,1281),(1440,1312),(1476,452),(1480,1224),(1553,529),(1555,531),(1569,1057),(1576,1064),(1609,1097),(1616,592),(1617,1601),(1666,642),(1672,1160),(1729,1601),(1736,1728),(1760,1728),(1795,771),(1801,1793),(1824,1312),(1825,1793),(1859,1857),(1864,1856),(1922,898),(1922,1920),(1936,1920),(1988,1984),(2050,2340),(2056,2132),(2079,31),(2098,2096),(2102,2100),(2103,55),(2108,2100),(2111,63),(2125,77),(2133,85),(2133,2132),(2134,2132),(2140,92),(2140,2132),(2164,2100),(2164,2132),(2186,138),(2212,2084),(2228,2100),(2252,204),(2252,2244),(2256,2128),(2260,2132),(2260,2244),(2311,263),(2341,293),(2341,2340),(2342,294),(2342,2340),(2348,2340),(2356,2100),(2356,2340),(2369,321),(2373,325),(2374,2372),(2384,2368),(2400,2368),(2404,2372),(2438,390),(2464,2336),(2502,2500),(2504,2496),(2578,530),(2578,2576),(2580,2576),(2608,2096),(2608,2576),(2641,593),(2641,2640),(2644,2132),(2648,2640),(2690,642),(2704,2576),(2756,2244),(2768,2640),(2784,2752),(2817,769),(2820,2308),(2848,2336),(2881,2880),(2888,2880),(2896,2640),(2896,2880),(2946,898),(2946,2944),(2960,2944),(2976,2944),(3112,1064),(3112,3104),(3120,2096),(3120,3104),(3137,1089),(3140,2116),(3152,2128),(3168,3104),(3272,1224),(3296,3264),(3329,1281),(3332,2308),(3344,3328),(3361,1313),(3361,3360),(3362,3360),(3364,2340),(3364,3360),(3393,3392),(3424,3360),(3464,3456),(3488,3360),(3488,3456),(3524,2500),(3524,3520),(3600,2576),(3680,3648),(3778,3776),(3784,3776),(3872,3360),(3905,1857),(3906,3904),(4033,4032),(4048,4032)]
def hints : Array (Array Nat) := #[hint0,hint1,hint2,hint3,hint4,hint5,hint6,hint7,hint8,hint9,hint10,hint11]
def oracle (a b : Fin 12) (d m : Fin 4) : Nat × Nat :=
  givenRows.getD ((hints.getD a.val #[]).getD ((b.val*4+d.val)*3+m.val) 0) (0,0)
theorem rows0 : ∀ (b : Fin 12) (d m : Fin 4), (0 : Fin 12) < b → m ≠ 3 → collision (initial 0 b d.val m.val) (oracle 0 b d m) = true := by decide +kernel
theorem fees0 : ∀ (b : Fin 12) (d : Fin 4), (0 : Fin 12) < b → exceptional 0 b d = false → priceCheck 0 b d = true := by decide +kernel
theorem rows1 : ∀ (b : Fin 12) (d m : Fin 4), (1 : Fin 12) < b → m ≠ 3 → collision (initial 1 b d.val m.val) (oracle 1 b d m) = true := by decide +kernel
theorem fees1 : ∀ (b : Fin 12) (d : Fin 4), (1 : Fin 12) < b → exceptional 1 b d = false → priceCheck 1 b d = true := by decide +kernel
theorem rows2 : ∀ (b : Fin 12) (d m : Fin 4), (2 : Fin 12) < b → m ≠ 3 → collision (initial 2 b d.val m.val) (oracle 2 b d m) = true := by decide +kernel
theorem fees2 : ∀ (b : Fin 12) (d : Fin 4), (2 : Fin 12) < b → exceptional 2 b d = false → priceCheck 2 b d = true := by decide +kernel
theorem rows3 : ∀ (b : Fin 12) (d m : Fin 4), (3 : Fin 12) < b → m ≠ 3 → collision (initial 3 b d.val m.val) (oracle 3 b d m) = true := by decide +kernel
theorem fees3 : ∀ (b : Fin 12) (d : Fin 4), (3 : Fin 12) < b → exceptional 3 b d = false → priceCheck 3 b d = true := by decide +kernel
theorem rows4 : ∀ (b : Fin 12) (d m : Fin 4), (4 : Fin 12) < b → m ≠ 3 → collision (initial 4 b d.val m.val) (oracle 4 b d m) = true := by decide +kernel
theorem fees4 : ∀ (b : Fin 12) (d : Fin 4), (4 : Fin 12) < b → exceptional 4 b d = false → priceCheck 4 b d = true := by decide +kernel
theorem rows5 : ∀ (b : Fin 12) (d m : Fin 4), (5 : Fin 12) < b → m ≠ 3 → collision (initial 5 b d.val m.val) (oracle 5 b d m) = true := by decide +kernel
theorem fees5 : ∀ (b : Fin 12) (d : Fin 4), (5 : Fin 12) < b → exceptional 5 b d = false → priceCheck 5 b d = true := by decide +kernel
theorem rows6 : ∀ (b : Fin 12) (d m : Fin 4), (6 : Fin 12) < b → m ≠ 3 → collision (initial 6 b d.val m.val) (oracle 6 b d m) = true := by decide +kernel
theorem fees6 : ∀ (b : Fin 12) (d : Fin 4), (6 : Fin 12) < b → exceptional 6 b d = false → priceCheck 6 b d = true := by decide +kernel
theorem rows7 : ∀ (b : Fin 12) (d m : Fin 4), (7 : Fin 12) < b → m ≠ 3 → collision (initial 7 b d.val m.val) (oracle 7 b d m) = true := by decide +kernel
theorem fees7 : ∀ (b : Fin 12) (d : Fin 4), (7 : Fin 12) < b → exceptional 7 b d = false → priceCheck 7 b d = true := by decide +kernel
theorem rows8 : ∀ (b : Fin 12) (d m : Fin 4), (8 : Fin 12) < b → m ≠ 3 → collision (initial 8 b d.val m.val) (oracle 8 b d m) = true := by decide +kernel
theorem fees8 : ∀ (b : Fin 12) (d : Fin 4), (8 : Fin 12) < b → exceptional 8 b d = false → priceCheck 8 b d = true := by decide +kernel
theorem rows9 : ∀ (b : Fin 12) (d m : Fin 4), (9 : Fin 12) < b → m ≠ 3 → collision (initial 9 b d.val m.val) (oracle 9 b d m) = true := by decide +kernel
theorem fees9 : ∀ (b : Fin 12) (d : Fin 4), (9 : Fin 12) < b → exceptional 9 b d = false → priceCheck 9 b d = true := by decide +kernel
theorem rows10 : ∀ (b : Fin 12) (d m : Fin 4), (10 : Fin 12) < b → m ≠ 3 → collision (initial 10 b d.val m.val) (oracle 10 b d m) = true := by decide +kernel
theorem fees10 : ∀ (b : Fin 12) (d : Fin 4), (10 : Fin 12) < b → exceptional 10 b d = false → priceCheck 10 b d = true := by decide +kernel
theorem rows11 : ∀ (b : Fin 12) (d m : Fin 4), (11 : Fin 12) < b → m ≠ 3 → collision (initial 11 b d.val m.val) (oracle 11 b d m) = true := by decide +kernel
theorem fees11 : ∀ (b : Fin 12) (d : Fin 4), (11 : Fin 12) < b → exceptional 11 b d = false → priceCheck 11 b d = true := by decide +kernel
theorem bothRetained (a b : Fin 12) (d m : Fin 4) (lt : a < b) {k}
    (run : Run true posted k ((initial a b d.val m.val).map val)) : m = 3 := by
  by_contra hm
  apply collision_no_run run (rs:=oracle a b d m)
  fin_cases a <;> first
  | exact rows0 b d m lt hm
  | exact rows1 b d m lt hm
  | exact rows2 b d m lt hm
  | exact rows3 b d m lt hm
  | exact rows4 b d m lt hm
  | exact rows5 b d m lt hm
  | exact rows6 b d m lt hm
  | exact rows7 b d m lt hm
  | exact rows8 b d m lt hm
  | exact rows9 b d m lt hm
  | exact rows10 b d m lt hm
  | exact rows11 b d m lt hm
theorem prices (q : Fin 12) : Lower true (varsX 2047) (deletion q.val) (lowerAt q) := by
  fin_cases q <;> first
  | exact exact0
  | exact exact1
  | exact exact2
  | exact exact3
  | exact exact4
  | exact exact5
  | exact exact6
  | exact exact7
  | exact exact8
  | exact exact9
  | exact exact10
  | exact exact11
theorem properAll : ∀ q : Fin 12, properB (deletion q.val)=true := by decide +kernel

theorem firstFrontier (a b : Fin 12) (d m : Fin 4) (lt : a < b) {k}
    (run : Run true posted k ((initial a b d.val m.val).map val)) (budget : k ≤ 17) :
    m=3 ∧ exceptional a b d=true := by
  have keep := bothRetained a b d m lt run
  subst m
  refine ⟨rfl,?_⟩
  by_contra h
  have hf : exceptional a b d=false := by cases he : exceptional a b d <;> simp_all
  have ok : priceCheck a b d=true := by
    fin_cases a <;> first
    | exact fees0 b d lt hf
    | exact fees1 b d lt hf
    | exact fees2 b d lt hf
    | exact fees3 b d lt hf
    | exact fees4 b d lt hf
    | exact fees5 b d lt hf
    | exact fees6 b d lt hf
    | exact fees7 b d lt hf
    | exact fees8 b d lt hf
    | exact fees9 b d lt hf
    | exact fees10 b d lt hf
    | exact fees11 b d lt hf
  let q := pick a b d
  have facts : freeCheck q.val (initial a b d.val 3)=true ∧
      17 < lowerAt q + ((initial a b d.val 3).map (projected q.val)).countP fixed := by
    simpa only [priceCheck,q,Bool.and_eq_true,decide_eq_true_eq] using ok
  have fee := price_run run (properAll q) (prices q) facts.1
  change lowerAt q + ((initial a b d.val 3).map (projected q.val)).countP fixed ≤ k at fee
  exact (Nat.not_lt_of_ge (le_trans fee budget)) facts.2
end ActualStates
end PEqualNP.Outside.L_meta_9750.DeletionPrices
