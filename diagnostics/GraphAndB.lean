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
      rcases hop with rfl | rfl
      · simpa [comb,combine] using (fun hxy : a x=true ∧ b x=true => And.intro (ha hxy.1) (hb hxy.2))
      · simpa [comb,combine] using (fun hxy : a x=true ∨ b x=true => hxy.imp ha hb)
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
namespace PEqualNP.Outside.L_meta_9750.Binary
open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_meta_9752.Engine (Wire inv comb combine kept Run)
abbrev Sig := BitVec 4096
def zero : Sig := 0
def one : Sig := BitVec.allOnes 4096
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d<2 ∨ (u=true ∧ d<4)
def flipOp (d : Nat) := if d=2 then 3 else if d=3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d=0 ∨ d=1 ∨ (u=true ∧ d=2) ∨ (u=true ∧ d=3) := by
  rcases h with h | ⟨h,j⟩
  · omega
  · have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [bin,flipOp,BitVec.and_comm,BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d)=d := by
  rcases allowed_four h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  all_goals simp_all [flipOp,allowed]

def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0,S => S={target} ∧ proper target
  | k+1,S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S=insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl,hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k+1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k+1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => simpa using hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k+1 := by
  induction h using Live.ind with
  | stop hp => simp
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Fin 4096) (a : Sig) : Bool := a.getLsbD i.val
theorem bit_zero (i) : bit i zero = false := by simp [bit,zero]
theorem bit_one (i) : bit i one = true := by unfold bit one; rw [BitVec.getLsbD_allOnes]; simp
theorem bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp [bit,neg,i.isLt]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d=0 then bit i a && bit i b else if d=1 then bit i a || bit i b else
      if d=2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp [bit]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a=b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j,hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp [nrm,h]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp [neg]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg,neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_,?_⟩
  · rintro rfl
    exact h.2 (by simp [neg,zero,one])
  · rintro rfl
    exact h.1 (by simp [neg,zero,one])
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> simp [prime,bit]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e<4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm,bit_prime,ha,hb,bit_bin,bit_neg,Bool.true_and,Bool.false_and,Bool.and_true,Bool.and_false,Bool.false_or,
        Bool.or_false,Bool.true_or,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases hx : bit i a <;> cases hy : bit i b <;> simp [hx,hy,bit_neg,bit_prime]
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute (gs : List Gate) (w : List Sig) : List Sig :=
  gs.foldl (fun l g => l ++ [gv l g]) w
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply bit_ext <;> intro i <;>
    simp [bit_bin,bit_zero,bit_one]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by simp [neg,zero,one]
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz,ho⟩),hz,ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u=true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩ := bin_laws a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩ := bin_laws b
  by_cases he : a=b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h,bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (by simp)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _ => ⟨norm_ne_one a,norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v=zero ∨ v=one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
theorem get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]
def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → isNot g=false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g=false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> simp [bit_prime,bit_zero,bit_one]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> simp))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp at hl
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl,h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl,h⟩)
  · cases u
    · exact absurd (mono rfl) (by simp [isNot])
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp [gv,neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c=1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' S', k' ≤ k+c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha
theorem extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → ∀ g ∈ gs, isNot g=false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0,{target},by simp,Live.stop hp,by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩ := ih (w++[gv w g]) (fun a ha => legal a (by simp [ha]))
      (fun hu a ha => mono hu a (by simp [ha])) hout
    have rep := gate_rep u w g (legal g (by simp)) (fun hu => mono hu g (by simp))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1)=1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp [h.1],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩ := pull_gate ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp [hn] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg,bit_zero]
    | cons a l => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l++[g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w++[gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit i g w (hg g (by simp))]

abbrev Row := Fin 4096
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]; simp [r.isLt]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact bit_table (observe v) ⟨j,hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by
  funext r
  exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by
  funext r
  exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) :
    observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r
  simp only [observe,bit_bin,comb]
  split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k <;> simp [kept,hn,ha]
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by
  cases k <;> simp [kept]
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp) hv
      simpa [eqv]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := by simp [rest]
    have ar : a ∉ rest := by simp [rest]
    have br : b ∉ rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by cases h : kb <;> simp [mid,kept,h,hab,ar]
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin,kept_fin,er]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases aj : j=a <;>
        by_cases bj : j=b <;> simp_all [ka,kb]
    have hf : bin d a b ∉ tail := by
      intro hz
      exact fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b::tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by simp [ht])
    change Run _ _ _ ((bin d a b::kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons,map_kept,map_kept,obs_bin] at progress
    have perm : (a::b::rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab,ar,br,hr]) hv
      ext j
      by_cases ja : j=a <;> by_cases jb : j=b <;> simp_all [er]
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
open PEqualNP.MetaComplexity

/-- Each physical monotone circuit computing a nonconstant table on 4096 rows gives
a connected positive run supplied by a sublist of its original input signals. -/
theorem arbitrary_sources (C : Circuit) (mono : Monotone2 C) (xs : List (Wire Row))
    (goal : Wire Row) (nonconst : ¬PEqualNP.Outside.L_meta_9752.Engine.Constant goal)
    (correct : ∀ r,C.eval (xs.map (fun x => x r))=goal r) :
    ∃ k ws, k≤C.size ∧ Run false goal k ws ∧ ∀ a∈ws,a∈xs := by
  classical
  let T := table goal
  let roots := xs.map table
  have observed : ∀ r : Row, roots.map (bit r) = xs.map (fun x => x r) := by
    intro r
    simp [roots,List.map_map,Function.comp_def,bit_table]
  have proper' : proper T := by
    constructor
    · intro h
      apply nonconst
      refine ⟨false,?_⟩
      funext r
      change goal r=false
      rw [←bit_table goal r,show table goal=zero from h,bit_zero]
    · intro h
      apply nonconst
      refine ⟨true,?_⟩
      funext r
      change goal r=true
      rw [←bit_table goal r,show table goal=one from h,bit_one]
  have legal : FanInTwo C := by
    intro g hg
    obtain ⟨ops,num⟩ := mono g hg
    refine ⟨?_,num⟩
    rcases ops with o|o
    · exact Or.inl o
    · exact Or.inr (Or.inl o)
  have noNot : ∀g∈C.gates,isNot g=false := by
    intro g hg
    obtain ⟨ops,_⟩ := mono g hg
    have op : g.op=GateOp.and ∨ g.op=GateOp.or := by simpa using ops
    rcases op with o|o <;> simp [isNot,o]
  have eq : (execute C.gates roots).getD C.output zero=T := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let r : Row := ⟨j,hj⟩
    change bit r ((execute C.gates roots).getD C.output zero)=bit r T
    rw [←b_read,execute_bits _ _ _ (fun g hg => (legal g hg).1),observed]
    exact (correct r).trans (bit_table goal r).symm
  have out := get_rep (u:=false) (execute C.gates roots) C.output
  rw [eq] at out
  change T ∈ (execute C.gates roots).map (nrm false) ∨ ¬proper T at out
  obtain ⟨k,S,num,live,subset⟩ := extract C.gates roots legal (fun _ => noNot) proper' (out.resolve_right (fun no => no proper'))
  have run := list_run live S.toList S.nodup_toList (by simp)
  have target : observe T = goal := observe_table goal
  rw [target] at run
  refine ⟨k,S.toList.map observe,num.trans ?_,run,?_⟩
  · exact List.countP_le_length
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    have mem : b ∈ roots := by simpa [nrm_false] using subset b (by simpa using hb)
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp mem
    simpa [observe_table] using hc

/-- Equivalence-based extraction keeps the original row type in the conclusion. -/
theorem source_table {R : Type} (e : R ≃ Row) (C : Circuit) (mono : Monotone2 C)
    (xs : List (Wire R)) (target : Wire R) (nonconst : ¬PEqualNP.Outside.L_meta_9752.Engine.Constant target)
    (correct : ∀ r,C.eval (xs.map (fun x => x r))=target r) :
    ∃ k ws,k≤C.size ∧ Run false target k ws ∧ ∀ a∈ws,a∈xs := by
  let onRows (v : Wire R) : Wire Row := fun r => v (e.symm r)
  let back := PEqualNP.Outside.L_meta_9752.Engine.restrictRows e
  have undo (v : Wire R) : back (onRows v)=v := by funext x; simp [back,onRows,PEqualNP.Outside.L_meta_9752.Engine.restrictRows]
  have nc : ¬PEqualNP.Outside.L_meta_9752.Engine.Constant (onRows target) := by
    rintro ⟨b,h⟩
    apply nonconst
    refine ⟨b,?_⟩
    funext x
    simpa [onRows] using congrFun h (e x)
  obtain ⟨k,ws,hk,run,sub⟩ := arbitrary_sources C mono (xs.map onRows) (onRows target) nc
    (by intro r; simpa [onRows,List.map_map,Function.comp_def] using correct (e.symm r))
  have pulled := PEqualNP.Outside.L_meta_9752.Engine.restrict_run e run
  change Run false (back (onRows target)) k (ws.map back) at pulled
  rw [undo] at pulled
  refine ⟨k,ws.map back,hk,pulled,?_⟩
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (sub b hb)
  simpa only [undo] using hv

end PEqualNP.Outside.L_meta_9750.Binary
namespace PEqualNP.Outside.L_meta_9750_aux.Raw
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_9752.Engine

def signals (q : Fin 12) := List.ofFn raw ++ [inv (raw q)]

theorem eval_inputs (q : Fin 12) (x : Board) :
    (signals q).map (fun z => z x) = List.ofFn x ++ [!(x q)] := by
  simp only [signals,List.map_append,List.map_ofFn,List.map_singleton,Function.comp_def,raw,inv]

/-- Every physical AND/OR suffix with arbitrary sharing that receives the raw bank
and a free complementary copy of a degree-two input has size at least 20. -/
theorem physical_raw_low (q : Fin 12) (hq : low q) (C : Circuit) (mono : Monotone2 C)
    (correct : ∀ x : Board,C.eval (List.ofFn x ++ [!(x q)])=posted x) : 20 ≤ C.size := by
  classical
  let e : Board ≃ Fin 4096 := Fintype.equivOfCardEq (by simp [Board])
  have nc : ¬Constant posted := by
    rintro ⟨b,h⟩
    have a := (congrFun h (single q)).symm.trans (rising q).1
    have c := (congrFun h (pair q)).symm.trans (rising q).2
    exact Bool.noConfusion (a.symm.trans c)
  obtain ⟨k,ws,ks,exec,sub⟩ := PEqualNP.Outside.L_meta_9750.Binary.source_table e C mono (signals q) posted nc
    (by intro x; rw [eval_inputs]; exact correct x)
  apply (one_raw_not hq exec ?_).trans ks
  intro a ha
  have v := sub a ha
  change a ∈ List.ofFn raw ++ [inv (raw q)] at v
  rcases List.mem_append.mp v with m|m
  · obtain ⟨i,hi⟩ := List.mem_ofFn.mp m
    exact Or.inl ⟨i,hi.symm⟩
  · exact Or.inr (List.mem_singleton.mp m)

end PEqualNP.Outside.L_meta_9750_aux.Raw
namespace PEqualNP.Outside.L_meta_9750_aux.Raw
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_9732_aux PEqualNP.Outside.L_meta_9752.Engine PEqualNP.Outside.L_meta_9750_aux.RunCompile
def face1 : Sig := 0xfffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffefffefffffffefffffffefffffffefffefffefffffffefffffffefffffffefffffffefffffffefffffffefffffefefffffefefffffffafffffffafffffffafffafffafffffffafffffffafffffafafafafafafffffffefffffffefffffffcfffffffcfffffffefffffffefffffffcfffffffcfffffffefffffffefffffffcfffcfffcffffffeeffffffeeffffffccffccffccfffffffefffffffefffffffcfffffffcfffffffefffffffefffffcfcfffffcfcfffffffafffffffafffffff0fff0fff0ffffffaaffffffaaffff000000000000
theorem price_face1 : Lower false (varsX 2047) face1 17 :=
  priced face1 2047 1023 16 17 32 0 [32, 33, 50, 67, 165, 134, 135, 152, 169] [(5, 16, 48)] m2015_16
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def face3 : Sig := 0xfffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffefffefffffffefffffffefffffffefffefffefffffffefffffffefffffffefffffffefffffffefffffffefffffefefffffefeffffffeeffffffeeffffffeeffeeffeeffffffeeffffffeeffffeeeeeeeeeeeefffffffefffffffefffffffcfffffffcfffffffefffffffefffffffcfffffffcfffffffefffffffefffffffcfffcfffcfffffffefffffffefffffffcfffcfffcfffffffefffffffafffffffcfffffff0fffffffefffffffafffffcfcfffff0f0ffffffeeffffffaaffffffccff00ff00ffffffeeffffffaaffffcccc00000000
theorem price_face3 : Lower false (varsX 2047) face3 17 :=
  priced face3 2047 1023 16 17 128 0 [32, 49, 101, 134, 167] [(7, 8, 136)] m2015_16
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def face4 : Sig := 0xfffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffefffefffffffefffffffefffffffefffefffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffeffffffeeffffffeeffffffeeffeeffeeffffffeeffffffeeffffffeeffeeffeefffffffefffffffefffffffcfffffffcfffffffefffffffefffffffcfffffffcfffffffefffffffefffffffcfffcfffcfffffefefffffefefffffcfcfcfcfcfcfffffffefffffffafffffffcfffffff0fffffffefffffffafffffffcfffffff0ffffffeeffffffaaffffffccff00ff00ffffeeeeffffaaaaffffcccc00000000
theorem price_face4 : Lower false (varsX 2047) face4 17 :=
  priced face4 2047 1023 16 17 128 0 [49, 101, 167, 169] [(7, 8, 136)] m2015_16
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def face5 : Sig := 0xfffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffefffefffefffeffffffeeffffffeeffffffeeffffffeeffffffeeffffffeeffeeffeeffeeffeefffffffefffffffefffffffcfffffffcfffffffefffffffefffffffcfffffffcfffffffefffffffefffffffcfffffffcfffffefefffffefefffffcfcfffffcfcfffffffefffffffafffffffcfffffff0fffffffefffffffafffcfffcfff0fff0ffffffeeffffffaaffffffccffffff00ffffeeeeffffaaaacccccccc00000000
theorem price_face5 : Lower false (varsX 2047) face5 17 :=
  priced face5 2047 1023 16 17 32 0 [165, 166, 167, 168, 169] [(5, 2, 34)] m2015_16
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def face7 : Sig := 0xfffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffefffffffefffffffffffffffefffffffefffffffefffffffffffffffefffffffffffffffefffffffffffefffefffffffffffefffeffffffffffffffeeffffffeeffffffeeffffffffffeeffeeffeeffeeffeeffeefffffffffffffffcfffffffffffffffcfffffffffffffffcfffffffffffffffcfffffffffffffffcfffffffcfffffffcfffffffffffffcfcfffffcfcfffffcfcfffffffffffffffcfffffffffffffff0fffffffffffcfffcfffffffffff0fff0ffffffffffffffccffffff00ffffff00ffffffffcccccccc0000000000000000
theorem price_face7 : Lower false (varsX 2047) face7 17 :=
  priced face7 2047 1023 16 17 1 0 [160, 49, 50, 67, 164, 165, 118, 167] [(0, 1024, 1025)] m2015_16
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def face9 : Sig := 0xfffffffffffffffefffffffffffffffefffffffffffffffefffffffefffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffefffffffeffffffffffffffeeffffffffffffffeeffffffffffffffeeffffffeeffffffeeffffffffffffffeeffffffffffffffeeffffffffffeeffeeffeeffeeffeeffeefffffffffffffffefffffffffffffffefffffffffffffffcfffffffcfffffffcfffffffffffffefefffffffffffffefefffffffffffffcfcfffffcfcfffffcfcffffffffffffffeeffffffffffffffaaffffffffffffffccffffff00ffffff00ffffffffffffeeeeffffffffffffaaaaffffffffcccccccc0000000000000000
theorem price_face9 : Lower false (varsX 2047) face9 17 :=
  priced face9 2047 1023 16 17 4 0 [16, 49, 162, 165, 118, 135, 168, 169] [(2, 512, 516)] m2015_16
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def face10 : Sig := 0xfffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffefffefffffffffffefffeffffffffffffffeeffffffffffffffeeffffffffffffffeeffffffeeffffffeeffffffffffffffeeffffffffffffffeeffffffffffeeffeeffeeffeeffeeffeefffffffffffffffefffffffffffffffafffffffffffffffcfffffffffffffff0fffffffffffffffefffffffffffffffafffffffffffcfffcfffffffffff0fff0ffffffffffffffeeffffffffffffffaaffffffffffffffccffffff00ffffff00ffffffffffffeeeeffffffffffffaaaaffffffffcccccccc0000000000000000
theorem price_face10 : Lower false (varsX 2047) face10 17 :=
  priced face10 2047 1023 16 17 4 0 [16, 162, 164, 165, 166, 135, 169] [(2, 512, 516)] m2015_16
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def face11 : Sig := 0xfffffffffffffffefffffffffffffffefffffffffffffffcfffffffffffffffcfffffffffffffffefffffffffffffffefffffffffffffffcfffffffffffffffcfffffffffffffffefffffffffffffffefffffffffffffffcfffffffcfffffffcfffffffffffffefefffffffffffffefefffffffffffffcfcfffffcfcfffffcfcfffffffffffffffefffffffffffffffafffffffffffffffcfffffffffffffff0fffffffffffffffefffffffffffffffafffffffffffcfffcfffffffffff0fff0ffffffffffffffeeffffffffffffffaaffffffffffffffccffffff00ffffff00ffffffffffffeeeeffffffffffffaaaaffffffffcccccccc0000000000000000
theorem price_face11 : Lower false (varsX 2047) face11 17 :=
  priced face11 2047 1023 16 17 1 0 [160, 161, 162, 163, 164, 165, 166, 167, 168, 169] [(0, 128, 129)] m2015_16
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem exact1 : Lower false (varsX 2047) (deletion 1) 17 := by
  rw [show deletion 1 = face1 by decide +kernel]
  exact price_face1
theorem exact3 : Lower false (varsX 2047) (deletion 3) 17 := by
  rw [show deletion 3 = face3 by decide +kernel]
  exact price_face3
theorem exact4 : Lower false (varsX 2047) (deletion 4) 17 := by
  rw [show deletion 4 = face4 by decide +kernel]
  exact price_face4
theorem exact5 : Lower false (varsX 2047) (deletion 5) 17 := by
  rw [show deletion 5 = face5 by decide +kernel]
  exact price_face5
theorem exact7 : Lower false (varsX 2047) (deletion 7) 17 := by
  rw [show deletion 7 = face7 by decide +kernel]
  exact price_face7
theorem exact9 : Lower false (varsX 2047) (deletion 9) 17 := by
  rw [show deletion 9 = face9 by decide +kernel]
  exact price_face9
theorem exact10 : Lower false (varsX 2047) (deletion 10) 17 := by
  rw [show deletion 10 = face10 by decide +kernel]
  exact price_face10
theorem exact11 : Lower false (varsX 2047) (deletion 11) 17 := by
  rw [show deletion 11 = face11 by decide +kernel]
  exact price_face11
def andPin (q r : Fin 12) : Wire Board := fun x => x q && x r
def andSources (q r : Fin 12) (a : Wire Board) :=
  (∃ i,a=raw i) ∨ a=andPin q r ∨ a=inv (andPin q r)

theorem low17 (q : Fin 12) : Lower false (varsX 2047) (deletion q.val) 17 := by
  have bounds := q.isLt
  have casesQ : q.val=0 ∨ q.val=1 ∨ q.val=2 ∨ q.val=3 ∨ q.val=4 ∨ q.val=5 ∨ q.val=6 ∨ q.val=7 ∨ q.val=8 ∨ q.val=9 ∨ q.val=10 ∨ q.val=11 := by omega
  rcases casesQ with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq
  · rw [eq]
    exact fun p bs hp hit => Nat.le_trans (by decide : 17≤18) (exact0 p bs hp hit)
  · rw [eq]
    exact exact1
  · rw [eq]
    exact fun p bs hp hit => Nat.le_trans (by decide : 17≤18) (exact2 p bs hp hit)
  · rw [eq]
    exact exact3
  · rw [eq]
    exact exact4
  · rw [eq]
    exact exact5
  · rw [eq]
    exact fun p bs hp hit => Nat.le_trans (by decide : 17≤18) (exact6 p bs hp hit)
  · rw [eq]
    exact exact7
  · rw [eq]
    exact fun p bs hp hit => Nat.le_trans (by decide : 17≤18) (exact8 p bs hp hit)
  · rw [eq]
    exact exact9
  · rw [eq]
    exact exact10
  · rw [eq]
    exact exact11

theorem raw_tap (i : Fin 12) :
    tap (fun x : Board => List.ofFn x) [] i.val=raw i := by
  funext x
  change (List.ofFn x).getD i.val false=x i
  simp only [List.getD_eq_getElem?_getD,List.getElem?_ofFn,dif_pos i.isLt,Option.getD_some]

theorem and_only {q r : Fin 12} {ws : List (Wire Board)} {s}
    (h : Run false posted s ws) (bank : ∀ a ∈ ws,(∃i,a=raw i) ∨ a=andPin q r) : 20 ≤ s := by
  let gate := physicalGate 0 q.val r.val
  let inp := fun x : Board => List.ofFn x
  have lens : ∀x,(inp x).length=12 := by simp [inp]
  have supplied : ∀a∈ws,KnownAt inp 12 [gate] a := by
    intro a ha
    rcases bank a ha with ⟨i,rfl⟩|rfl
    · refine ⟨i.val,by simp; omega,?_⟩
      exact (keepTap inp 12 lens [] gate i.val (by simpa using i.isLt)).trans (raw_tap i)
    · refine ⟨12,by change 12 < 13; decide,?_⟩
      have hh := newTap inp 12 lens [] 0 q.val r.val (by left;decide)
      change tap inp [gate] 12=comb 0 (tap inp [] q.val) (tap inp [] r.val) at hh
      rw [show tap inp [] q.val=raw q from raw_tap q,show tap inp [] r.val=raw r from raw_tap r] at hh
      exact hh
  have gg : ∀g∈[gate],Good g := by
    intro g hg
    obtain rfl := List.mem_singleton.mp hg
    simp [gate,Good,physicalGate]
  obtain ⟨C,cmono,len,cor⟩ := compile h inp 12 lens [gate] gg supplied
  by_contra! small
  apply g12_lb_21 C cmono (by simp at len;omega)
  intro x
  change C.eval (inp x)=true ↔ G12Edge x
  rw [cor x]
  exact as_dnf x

theorem and_projection (q r : Fin 12) :
    restrictRows (embed q.val) (andPin q r) = fun _ => false := by
  funext t
  have z : embed q.val t q=false := congrFun (pin_constant q) t
  change (embed q.val t q && embed q.val t r)=false
  simp [z]

theorem and_inv_projection (q r : Fin 12) :
    restrictRows (embed q.val) (inv (andPin q r)) = fun _ => true := by
  funext t
  change !(restrictRows (embed q.val) (andPin q r) t)=true
  rw [and_projection]
  rfl

theorem and_positive {q r : Fin 12} {ws : List (Wire Board)} {s} (run : Run false posted s ws)
    (bank : ∀a∈ws,andSources q r a) : raw q∈ws ∨ andPin q r∈ws := by
  by_contra! no
  have fall : ∀a∈ws,a (pair q)=true → a (single q)=true := by
    intro a ha
    rcases bank a ha with ⟨i,rfl⟩ | pa | rfl
    · have ne : i≠q := by rintro rfl; exact no.1 ha
      simp [raw,pair,ne]
    · exact False.elim (no.2 (pa ▸ ha))
    · have lift (i : Fin 12) (on : single q i=true) : pair q i=true := by simp [pair,on]
      intro claimed
      cases h : andPin q r (single q) with
      | false => simp [inv,h]
      | true =>
        have both : single q q=true ∧ single q r=true := Bool.and_eq_true_iff.mp h
        have atPair : andPin q r (pair q)=true := Bool.and_eq_true_iff.mpr ⟨lift q both.1,lift r both.2⟩
        simp [inv,atPair] at claimed
  have yes := follows run fall (rising q).2
  rw [(rising q).1] at yes
  exact Bool.noConfusion yes

theorem and_inverted {q r : Fin 12} {ws : List (Wire Board)} {s}
    (run : Run false posted s ws) (bank : ∀a∈ws,andSources q r a) : 19 ≤ s := by
  by_cases used : inv (andPin q r) ∈ ws
  · let proj := restrictRows (embed q.val)
    have sup : supply false ((varsX 2047).map observe) (ws.map proj) := by
      intro v hv
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
      rcases bank a ha with ⟨i,rfl⟩ | rfl | rfl
      · have valid : ∀p i : Fin 12,freeWord (varsX 2047) (inputAt p.val i)=true := by decide +kernel
        exact freeWord_ok (valid q i)
      · exact Or.inr (Or.inl ⟨false,and_projection q r⟩)
      · exact Or.inr (Or.inl ⟨true,and_inv_projection q r⟩)
    have proper' : ∀p : Fin 12,properB (deletion p.val)=true := by decide +kernel
    have le := projected_bound (embed q.val) run
      (by rw [restricted_posted];exact observe_proper (proper_of _ (proper' q)))
      (p:=0) Reach.start sup (by rw [restricted_posted];exact low17 q)
    have a : (fun _ : Row => false) ∈ ws.map proj := by
      rcases and_positive run bank with ha|ha
      · simpa only [proj,pin_constant] using (List.mem_map_of_mem (f:=proj) ha)
      · simpa only [proj,and_projection] using (List.mem_map_of_mem (f:=proj) ha)
    have b : (fun _ : Row => true) ∈ ws.map proj := by
      simpa only [proj,and_inv_projection] using (List.mem_map_of_mem (f:=proj) used)
    have ne : (fun _ : Row => false) ≠ (fun _ : Row => true) := by
      intro eq; exact Bool.noConfusion (congrFun eq 0)
    have fee := double_fee (ws.map proj) ne a b ⟨false,rfl⟩ ⟨true,rfl⟩
    change 17+mass (ws.map proj)≤0+s at le
    omega
  · have allpos : ∀a∈ws,(∃i,a=raw i) ∨ a=andPin q r := by
      intro a ha
      rcases bank a ha with h|h|h
      · exact Or.inl h
      · exact Or.inr h
      · exact False.elim (used (h ▸ ha))
    have fee := and_only run allpos
    omega

end PEqualNP.Outside.L_meta_9750_aux.Raw
namespace PEqualNP.Outside.L_meta_9750_aux.Raw
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_9752.Engine

def andSigns (q r : Fin 12) := List.ofFn raw ++ [andPin q r,inv (andPin q r)]

theorem physical_and_inverted (q r : Fin 12) (C : Circuit) (mono : Monotone2 C)
    (correct : ∀x : Board,C.eval (List.ofFn x ++ [x q && x r,!(x q && x r)])=posted x) : 19 ≤ C.size := by
  classical
  let e : Board ≃ Fin 4096 := Fintype.equivOfCardEq (by simp [Board])
  have nc : ¬Constant posted := by
    rintro ⟨b,h⟩
    have a := (congrFun h (single q)).symm.trans (rising q).1
    have c := (congrFun h (pair q)).symm.trans (rising q).2
    exact Bool.noConfusion (a.symm.trans c)
  obtain ⟨k,ws,ks,exec,sub⟩ := PEqualNP.Outside.L_meta_9750.Binary.source_table e C mono (andSigns q r) posted nc
    (by intro x; simpa only [andSigns,List.map_append,List.map_ofFn,List.map_cons,List.map_nil,Function.comp_def,raw,inv,andPin] using correct x)
  apply (and_inverted (q:=q) (r:=r) exec ?_).trans ks
  intro a ha
  have v := sub a ha
  change a ∈ List.ofFn raw ++ [andPin q r,inv (andPin q r)] at v
  rcases List.mem_append.mp v with m|m
  · obtain ⟨i,hi⟩ := List.mem_ofFn.mp m
    exact Or.inl ⟨i,hi.symm⟩
  · exact Or.inr (by simpa only [List.mem_cons,List.mem_singleton] using m)

end PEqualNP.Outside.L_meta_9750_aux.Raw
