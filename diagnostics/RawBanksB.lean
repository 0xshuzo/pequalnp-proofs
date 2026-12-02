import PEqualNP.Outside.L_meta_9732
import PEqualNP.Outside.L_meta_9752
namespace PEqualNP.Outside.L_meta_9750_aux.RunCompile
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_9752.Engine

def Good (g : Gate) := g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length≤2

def tap {R : Type} (inp : R → List Bool) (pre : List Gate) (i : Nat) : Wire R :=
  fun r => (⟨pre,i⟩ : Circuit).eval (inp r)

def KnownAt {R : Type} (inp : R → List Bool) (n : Nat) (pre : List Gate) (a : Wire R) :=
  ∃ i < n+pre.length,tap inp pre i = a

def wiresLen (gs : List Gate) (w : List Bool) :
    ((⟨gs,0⟩ : Circuit).wires w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [Circuit.wires]
  | cons g gs ih =>
    change ((⟨gs,0⟩ : Circuit).wires (w++[_])).length = _
    rw [ih]
    simp [Nat.add_comm,Nat.add_assoc,Nat.add_left_comm]

def physicalGate (op i j : Nat) : Gate := ⟨if op=0 then .and else .or,[i,j]⟩

theorem keepTap {R : Type} (inp : R → List Bool) (n : Nat) (lengths : ∀ r,(inp r).length=n)
    (pre : List Gate) (g : Gate) (i : Nat) (before : i < n+pre.length) :
    tap inp (pre++[g]) i = tap inp pre i := by
  funext r
  let w := (⟨pre,0⟩ : Circuit).wires (inp r)
  have le : i<w.length := by simpa [w,wiresLen,lengths r] using before
  simp only [tap,Circuit.eval,Circuit.wires,List.foldl_append,List.foldl_cons,List.foldl_nil]
  change (w++[_]).getD i false = w.getD i false
  simp [List.getD_eq_getElem?_getD,List.getElem?_append_left le]

theorem newTap {R : Type} (inp : R → List Bool) (n : Nat) (lengths : ∀ r,(inp r).length=n)
    (pre : List Gate) (op i j : Nat) (h : allowed false op) :
    tap inp (pre++[physicalGate op i j]) (n+pre.length)=comb op (tap inp pre i) (tap inp pre j) := by
  have two : op=0 ∨ op=1 := by
    rcases h with h | h
    · omega
    · exact Bool.noConfusion h.1
  funext r
  let w := (⟨pre,0⟩ : Circuit).wires (inp r)
  have wl : w.length=n+pre.length := by simp [w,wiresLen,lengths r]
  have atEnd (b : Bool) : (w++[b]).getD (n+pre.length) false=b := by
    rw [←wl]
    simp [List.getD_eq_getElem?_getD]
  rcases two with rfl | rfl <;>
    simp only [tap,physicalGate,Circuit.eval,Circuit.wires,List.foldl_append,List.foldl_cons,List.foldl_nil] <;>
    change (w++[_]).getD (n+pre.length) false = _ <;>
    rw [atEnd] <;> simp [comb,combine,GateOp.eval,tap,w,Circuit.eval,Circuit.wires]

/-- Compile a positive live-set run with arbitrary sharing onto existing physical wires. -/
theorem compile {R : Type} {T : Wire R} {s ws} (run : Run false T s ws)
    (inp : R → List Bool) (n : Nat) (lengths : ∀ r,(inp r).length=n)
    (pre : List Gate) (good : ∀ g∈pre,Good g) (sup : ∀ a∈ws,KnownAt inp n pre a) :
    ∃ C : Circuit, Monotone2 C ∧ C.size=pre.length+s ∧ ∀ r,C.eval (inp r)=T r := by
  induction run using Run.ind generalizing pre with
  | stop =>
    obtain ⟨i,_,v⟩ := sup T (by simp)
    exact ⟨⟨pre,i⟩,good,by simp [Circuit.size],fun r => congrFun v r⟩
  | perm p _ ih => exact ih pre good (fun a ha => sup a (p.mem_iff.mp ha))
  | @two s a b rest op allow ka kb _ ih =>
    obtain ⟨i,hi,ai⟩ := sup a (by simp)
    obtain ⟨j,hj,bj⟩ := sup b (by simp)
    let g := physicalGate op i j
    have ggood : Good g := by by_cases h : op=0 <;> simp [g,Good,physicalGate,h]
    have good' : ∀ z ∈ pre++[g], Good z := by
      intro z hz
      rcases List.mem_append.mp hz with h | h
      · exact good z h
      · obtain rfl := List.mem_singleton.mp h
        exact ggood
    have more : ∀ v∈comb op a b :: kept ka a (kept kb b rest),KnownAt inp n (pre++[g]) v := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | h
      · exact ⟨n+pre.length,by simp,by simpa [g,ai,bj] using newTap inp n lengths pre op i j allow⟩
      · have member : v∈a::b::rest := by
          rcases mem_kept h with rfl|h
          · simp
          · rcases mem_kept h with rfl|h <;> simp_all
        obtain ⟨l,hl,e⟩ := sup v member
        exact ⟨l,by simp <;> omega,(keepTap inp n lengths pre g l hl).trans e⟩
    obtain ⟨C,cok,count,fit⟩ := ih (pre++[g]) good' more
    exact ⟨C,cok,by rw [count]; simp <;> omega,fit⟩
end PEqualNP.Outside.L_meta_9750_aux.RunCompile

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
    rcases List.mem_cons.mp ha with rfl | tailA
    · have hb' : b ∈ cs := (List.mem_cons.mp hb).resolve_left (Ne.symm neq)
      have h := single_fee cs hb' bc
      simp only [cost,if_pos ac]
      omega
    · rcases List.mem_cons.mp hb with rfl | tailB
      · have h := single_fee cs tailA ac
        simp only [cost,if_pos bc]
        omega
      · have h := ih tailA tailB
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

def pairs : List (Fin 12 × Fin 12) := [(0, 7), (0, 11), (1, 6), (1, 10), (1, 11), (2, 9), (2, 10), (3, 8), (3, 9), (3, 11), (4, 7), (4, 8), (4, 10), (5, 6), (5, 7), (5, 9)]
def edges : List (Nat × Nat) := [(0, 7), (0, 11), (1, 6), (1, 10), (1, 11), (2, 9), (2, 10), (3, 8), (3, 9), (3, 11), (4, 7), (4, 8), (4, 10), (5, 6), (5, 7), (5, 9)]
theorem as_dnf (x : Fin 12 → Bool) :
    posted x=true ↔ ∃ u v : Fin 12, (u.val,v.val)∈edges ∧ x u=true ∧ x v=true := by
  have value : posted x = pairs.any (fun p => x p.1 && x p.2) := by
    dsimp [posted,pairs,List.any]
    simp only [Bool.or_false,Bool.or_assoc]
  rw [value,List.any_eq_true]
  have ident : ∀u v : Fin 12, (u,v)∈pairs ↔ (u.val,v.val)∈edges := by decide
  constructor
  · rintro ⟨⟨u,v⟩,m,h⟩
    exact ⟨u,v,(ident u v).mp m,(Bool.and_eq_true_iff.mp h).1,(Bool.and_eq_true_iff.mp h).2⟩
  · rintro ⟨u,v,h,a,b⟩
    exact ⟨(u,v),(ident u v).mpr h,Bool.and_eq_true_iff.mpr ⟨a,b⟩⟩

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_9732_aux
open PEqualNP.Outside.L_meta_9750_aux.RunCompile

def mate (q : Fin 12) : Fin 12 := Fin.ofNat 12 (([7,6,9,8,7,6,1,0,3,2,1,0] : List Nat).getD q.val 0)
def single (q : Fin 12) : Board := fun i => decide (i=mate q)
def pair (q : Fin 12) : Board := fun i => decide (i=q) || single q i

theorem rising : ∀ q : Fin 12, posted (single q)=false ∧ posted (pair q)=true := by decide +kernel

theorem follows {R} {x y : R} {T : Wire R} {s ws} (run : Run false T s ws)
    (h : ∀ a ∈ ws, a x=true → a y=true) : T x=true → T y=true := by
  induction run using Run.ind with
  | stop => exact h _ (by simp)
  | perm p _ ih => exact ih (fun a ha => h a (p.mem_iff.mp ha))
  | @two s a b rest op allow ka kb _ ih =>
    apply ih
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · have ha := h a (by simp)
      have hb := h b (by simp)
      have hop : op=0 ∨ op=1 := by
        rcases allow with l | l
        · omega
        · exact Bool.noConfusion l.1
      rcases hop with rfl | rfl <;> cases a x <;> cases a y <;> cases b x <;> cases b y <;> simp_all [comb,combine]
    · rcases mem_kept hv with rfl|hv
      · exact h _ (by simp)
      · rcases mem_kept hv with rfl|hv
        · exact h _ (by simp)
        · exact h _ (by simp [hv])

theorem positive_used {q : Fin 12} {ws : List (Wire Board)} {s}
    (h : Run false posted s ws) (bank : ∀ a ∈ ws, (∃ i, a=raw i) ∨ a=inv (raw q)) :
    raw q ∈ ws := by
  by_contra no
  have fall : ∀ a ∈ ws, a (pair q)=true → a (single q)=true := by
    intro a ha
    rcases bank a ha with ⟨i,rfl⟩ | rfl
    · have neq : i≠q := by rintro rfl; exact no ha
      simp [raw,pair,neq]
    · simp [inv,raw,pair]
  have yes := follows h fall (rising q).2
  rw [(rising q).1] at yes
  exact Bool.noConfusion yes

theorem raw_only {ws : List (Wire Board)} {s} (h : Run false posted s ws)
    (bank : ∀ a ∈ ws, ∃ i, a=raw i) : 21 ≤ s := by
  have provided : ∀ a ∈ ws,KnownAt (fun x : Board => List.ofFn x) 12 [] a := by
    intro a ha
    obtain ⟨i,rfl⟩ := bank a ha
    refine ⟨i.val,by simpa using i.isLt,?_⟩
    funext x
    change (List.ofFn x).getD i.val false=x i
    simp only [List.getD_eq_getElem?_getD,List.getElem?_ofFn,dif_pos i.isLt,Option.getD_some]
  obtain ⟨C,good,len,works⟩ := compile h (fun x => List.ofFn x) 12 (by simp) [] (by simp) provided
  by_contra! small
  apply g12_lb_21 C good (by simp at len; omega)
  intro x
  rw [works x]
  exact as_dnf x

/-- A positive suffix supplied by the raw pins and the complement of any one
low-degree pin needs at least twenty binary gates, allowing arbitrary sharing. -/
theorem one_raw_not {q : Fin 12} (hq : low q) {ws : List (Wire Board)} {s}
    (h : Run false posted s ws) (bank : ∀ a ∈ ws, (∃ i, a=raw i) ∨ a=inv (raw q)) :
    20 ≤ s := by
  by_cases used : inv (raw q) ∈ ws
  · exact both_rails hq h bank (positive_used h bank) used
  · have allraw : ∀ a ∈ ws, ∃ i,a=raw i := by
      intro a ha
      exact (bank a ha).resolve_right (fun eq => used (eq ▸ ha))
    have fee := raw_only h allraw
    omega
end PEqualNP.Outside.L_meta_9750_aux.Raw
