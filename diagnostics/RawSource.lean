import PEqualNP.Outside.L_meta_9752

namespace PEqualNP.Outside.L_meta_9750_aux.Raw
open PEqualNP.Outside.L_meta_9752.Engine

def names (xs : List (Nat × Nat × Nat)) : List (Sig × Row × Row) :=
  xs.map (fun x => (inputs.getD x.1 zero,Fin.ofNat 2048 x.2.1,Fin.ofNat 2048 x.2.2))
theorem priced (T : Sig) (mask q prior L off on : Nat) (swaps : List Nat)
    (xs : List (Nat × Nat × Nat)) (lower : Face false q prior)
    (valid : checkLift (swaps.map swapRows ++ fixRows off on) T (varsX mask)
      (varsX q) (graphGoal q) (names xs)=true)
    (pt : properB T=true) (pg : properB (graphGoal q)=true)
    (fee : L ≤ prior + ((names xs).map Prod.fst).toFinset.card) :
    Lower false (varsX mask) T L := by
  intro p bank reached hit
  exact fee.trans (lift_ok valid (proper_of _ pt) (proper_of _ pg) lower p bank reached hit)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
def face0 : Sig := 0xfffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffefffefffffffefffffffefffffffefffefffefffffffefffffffefffffffefffffffefffffffefffffffefffffefefffffefefffffffafffffffafffffffafffafffafffffffafffffffafffffafafafafafafffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffefffeffffffeeffffffeeffffffeeffeeffeefffffffefffffffcfffffffefffffffcfffffffefffffffcfffffefefffffcfcfffffffafffffff0fffffffafff0fff0ffffffaaffffff00ffffaaaa00000000
theorem price_face0 : Lower false (varsX 2047) face0 18 :=
  priced face0 2047 2047 18 18 0 0 [] [] m4063_18
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def face2 : Sig := 0xfffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffefffefffffffefffffffefffffffefffefffefffffffefffffffefffffffefffffffefffffffefffffffefffffefefffffefefffffffefffffffefffffffefffefffefffffffefffffffefffffefefefefefefffffffefffffffefffffffcfffffffcfffffffefffffffefffffffcfffffffcfffffffefffffffefffffffcfffcfffcffffffeeffffffeeffffffccffccffccfffffffefffffffafffffffcfffffff0fffffffefffffffafffffcfcfffff0f0fffffffefffffffafffffffcfff0fff0ffffffeeffffffaaffffcccc00000000
theorem price_face2 : Lower false (varsX 2047) face2 18 :=
  priced face2 2047 2047 18 18 0 0 [16, 50, 134, 169] [] m4063_18
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def face6 : Sig := 0xfffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffefffffffefffffffffffffffefffffffefffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffefffeffffffffffffffeeffffffeeffffffeeffffffffffffffeeffeeffeeffeeffeefffffffffffffffefffffffffffffffcfffffffffffffffefffffffffffffffcfffffffffffffffefffffffcfffffffcfffffffffffffefefffffcfcfffffcfcfffffffffffffffafffffffffffffff0fffffffffffffffafffffffffff0fff0ffffffffffffffaaffffff00ffffff00ffffffffffffaaaa0000000000000000
theorem price_face6 : Lower false (varsX 2047) face6 18 :=
  priced face6 2047 2047 18 18 0 0 [80, 97, 114, 131, 148, 165, 166, 167, 168, 169] [] m4063_18
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def face8 : Sig := 0xfffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffefffffffefffffffffffffffefffffffffffffffefffffffffffefffefffffffffffefffeffffffffffffffeeffffffffffffffeeffffffffffeeffeeffeeffeeffeeffeefffffffffffffffefffffffffffffffefffffffffffffffcfffffffffffffffcfffffffffffffefefffffffffffffefefffffffffffffcfcfffffcfcfffffcfcfffffffffffffffefffffffffffffffafffffffffffcfffcfffffffffff0fff0ffffffffffffeeeeffffffffffffaaaaffffffffcccccccc0000000000000000
theorem price_face8 : Lower false (varsX 2047) face8 18 :=
  priced face8 2047 2047 18 18 0 0 [80, 129, 114, 99, 164, 149, 134, 151] [] m4063_18
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def deletion (k : Nat) : Sig :=
  let x := fun i : Nat => if i = k then zero else inputs.getD (if i < k then i else i-1) zero
  (x 0 &&& x 7) ||| (x 0 &&& x 11) ||| (x 1 &&& x 6) ||| (x 1 &&& x 10) ||| (x 1 &&& x 11) ||| (x 2 &&& x 9) ||| (x 2 &&& x 10) ||| (x 3 &&& x 8) ||| (x 3 &&& x 9) ||| (x 3 &&& x 11) ||| (x 4 &&& x 7) ||| (x 4 &&& x 8) ||| (x 4 &&& x 10) ||| (x 5 &&& x 6) ||| (x 5 &&& x 7) ||| (x 5 &&& x 9)
theorem exact0 : Lower false (varsX 2047) (deletion 0) 18 := by
  rw [show deletion 0 = face0 by decide +kernel]
  exact price_face0
theorem exact2 : Lower false (varsX 2047) (deletion 2) 18 := by
  rw [show deletion 2 = face2 by decide +kernel]
  exact price_face2
theorem exact6 : Lower false (varsX 2047) (deletion 6) 18 := by
  rw [show deletion 6 = face6 by decide +kernel]
  exact price_face6
theorem exact8 : Lower false (varsX 2047) (deletion 8) 18 := by
  rw [show deletion 8 = face8 by decide +kernel]
  exact price_face8
abbrev Board := Fin 12 → Bool
def posted (x : Board) : Bool := (x 0 && x 7) || (x 0 && x 11) || (x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9)
def inputAt (q : Nat) (i : Fin 12) : Sig :=
  if i.val=q then zero else inputs.getD (if i.val < q then i.val else i.val-1) zero
def embed (q : Nat) (r : Row) : Board := fun i => observe (inputAt q i) r
theorem restricted_posted (q : Nat) : restrictRows (embed q) posted = observe (deletion q) := by
  funext r
  simp only [restrictRows,embed,posted,observe,bit,deletion,inputAt,BitVec.getLsbD_and,BitVec.getLsbD_or]
  all_goals rfl

def raw (i : Fin 12) : Wire Board := fun x => x i

theorem single_fee {R} (ws : List (Wire R)) {a} (ha : a ∈ ws) (hc : Constant a) :
    1 ≤ mass ws := by
  induction ws with
  | nil => simp at ha
  | cons c cs ih =>
    rw [mass_cons]
    rcases List.mem_cons.mp ha with rfl | ha
    · simp [cost,hc]
    · have h := ih ha
      omega

theorem double_fee {R} (ws : List (Wire R)) {a b} (neq : a ≠ b)
    (ha : a ∈ ws) (hb : b ∈ ws) (ac : Constant a) (bc : Constant b) :
    2 ≤ mass ws := by
  induction ws with
  | nil => simp at ha
  | cons c cs ih =>
    rw [mass_cons]
    rcases List.mem_cons.mp ha with rfl | ha
    · have hb' : b ∈ cs := (List.mem_cons.mp hb).resolve_left (Ne.symm neq)
      have h := single_fee cs hb' bc
      simp only [cost,if_pos ac]
      omega
    · rcases List.mem_cons.mp hb with rfl | hb
      · have h := single_fee cs ha ac
        simp only [cost,if_pos bc]
        omega
      · have h := ih ha hb
        omega

def low (q : Fin 12) : Prop := q.val=0 ∨ q.val=2 ∨ q.val=6 ∨ q.val=8
theorem lower_low (q : Fin 12) (hq : low q) : Lower false (varsX 2047) (deletion q.val) 18 := by
  rcases hq with h | h | h | h
  · rw [h]; exact exact0
  · rw [h]; exact exact2
  · rw [h]; exact exact6
  · rw [h]; exact exact8

theorem pin_constant (q : Fin 12) :
    restrictRows (embed q.val) (raw q) = fun _ => false := by
  funext r
  change observe (inputAt q.val q) r = false
  simp only [inputAt, if_pos rfl]
  exact bit_zero r

theorem inv_constant (q : Fin 12) :
    restrictRows (embed q.val) (inv (raw q)) = fun _ => true := by
  funext r
  change !(restrictRows (embed q.val) (raw q) r) = true
  rw [pin_constant]
  rfl

theorem both_rails {q : Fin 12} (hq : low q) {ws : List (Wire Board)} {s}
    (h : Run false posted s ws) (bank : ∀ a ∈ ws, (∃ i, a=raw i) ∨ a=inv (raw q))
    (pos : raw q ∈ ws) (negmem : inv (raw q) ∈ ws) : 20 ≤ s := by
  let proj := restrictRows (embed q.val)
  have sup : supply false ((varsX 2047).map observe) (ws.map proj) := by
    intro v hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    rcases bank a ha with ⟨i,rfl⟩ | rfl
    · have free : ∀ p i : Fin 12, freeWord (varsX 2047) (inputAt p.val i)=true := by decide +kernel
      exact freeWord_ok (free q i)
    · exact Or.inr (Or.inl ⟨true,inv_constant q⟩)
  have proper' : ∀ p : Fin 12, properB (deletion p.val)=true := by decide +kernel
  have bound := projected_bound (embed q.val) h
    (by rw [restricted_posted]; exact observe_proper (proper_of _ (proper' q)))
    (p:=0) Reach.start sup (by rw [restricted_posted]; exact lower_low q hq)
  have a : (fun _ : Row => false) ∈ ws.map proj := by
    simpa only [proj,pin_constant] using (List.mem_map_of_mem (f:=proj) pos)
  have b : (fun _ : Row => true) ∈ ws.map proj := by
    simpa only [proj,inv_constant] using (List.mem_map_of_mem (f:=proj) negmem)
  have n : (fun _ : Row => false) ≠ (fun _ : Row => true) := by
    intro eq
    exact Bool.noConfusion (congrFun eq 0)
  have fee := double_fee (ws.map proj) n a b ⟨false,rfl⟩ ⟨true,rfl⟩
  change 18 + mass (ws.map proj) ≤ 0 + s at bound
  omega

end PEqualNP.Outside.L_meta_9750_aux.Raw
