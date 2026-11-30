import PEqualNP.Outside.L_meta_9732

namespace PEqualNP.Outside.L_meta_9750.SparseFan
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def good (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2
def readGate (g : Gate) (w : List Bool) := g.op.eval (g.inputs.map fun i => w.getD i false)
def stage (w : List Bool) (g : Gate) := w ++ [readGate g w]
def run (gs : List Gate) (w : List Bool) := gs.foldl stage w
def below (a b : List Bool) : Prop :=
  a.length = b.length ∧ ∀ i, a.getD i false = true → b.getD i false = true
theorem extend {a b : List Bool} {v w : Bool} (h : below a b) (hv : v=true → w=true) :
    below (a++[v]) (b++[w]) := by
  refine ⟨by simp [h.1], ?_⟩
  intro i
  by_cases lt : i<a.length
  · have lt' : i<b.length := h.1 ▸ lt
    simpa [List.getD_eq_getElem?_getD,List.getElem?_append_left lt,
      List.getElem?_append_left lt'] using h.2 i
  · by_cases eq : i=a.length
    · subst i
      have last (l : List Bool) (x : Bool) : (l++[x]).getD l.length false=x := by
        simp [List.getD_eq_getElem?_getD]
      rw [last,h.1,last]
      exact hv
    · have lo : (a++[v]).length ≤ i := by simp; omega
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none lo]
theorem gate_mono {a b : List Bool} {g : Gate} (h : below a b) (hg : good g) :
    readGate g a=true → readGate g b=true := by
  have op : g.op=GateOp.and ∨ g.op=GateOp.or := by simpa using hg.1
  rcases op with ha | ho
  · simp only [readGate,ha,GateOp.eval,List.all_map,List.all_eq_true,Function.comp_apply,id_eq]
    intro ht i hi
    exact h.2 i (ht i hi)
  · simp only [readGate,ho,GateOp.eval,List.any_map,List.any_eq_true,Function.comp_apply,id_eq]
    rintro ⟨i,hi,hh⟩
    exact ⟨i,hi,h.2 i hh⟩
theorem run_mono {a b : List Bool} (gs : List Gate) (ok : ∀ g ∈ gs, good g)
    (h : below a b) : below (run gs a) (run gs b) := by
  induction gs generalizing a b with
  | nil => exact h
  | cons g gs ih =>
    exact ih (fun t ht => ok _ (by simp [ht])) (extend h (gate_mono h (ok _ (by simp))))


def finish (post : List Gate) (out : Nat) (w : List Bool) (bit : Bool) :=
  (run post (w ++ [bit])).getD out false

abbrev Inp := Fin 12 → Bool
def pairOn (e : Fin 12 × Fin 12) : Inp := fun v => decide (v=e.1 ∨ v=e.2)
def onEdge (e : Fin 12 × Fin 12) (x : Inp) := x e.1 && x e.2
def graph (E : List (Fin 12 × Fin 12)) (x : Inp) := E.any (fun e => onEdge e x)
def increasing (h : Inp → Bool) := ∀ x y, (∀ i, x i=true → y i=true) → h x=true → h y=true

theorem retained (pre : List Gate) (w : List Bool) : ∃ t, run pre w=w++t := by
  induction pre generalizing w with
  | nil => exact ⟨[],by simp [run]⟩
  | cons g gs ih =>
    obtain ⟨t,ht⟩ := ih (stage w g)
    exact ⟨[readGate g w]++t,by simpa [run,stage,List.append_assoc] using ht⟩

theorem rawRead (pre : List Gate) (x : Inp) (i : Fin 12) :
    (run pre (List.ofFn x)).getD i.val false=x i := by
  obtain ⟨t,ht⟩ := retained pre (List.ofFn x)
  rw [ht]
  have lt : i.val < (List.ofFn x).length := by simpa using i.isLt
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_left lt]
  fin_cases i <;> rfl

def exceptAt (slot : Nat) (a b : List Bool) : Prop :=
  a.length=b.length ∧ ∀ i, i≠slot → a.getD i false=b.getD i false

theorem appendSame {s : Nat} {a b : List Bool} (h : exceptAt s a b) (z : Bool) :
    exceptAt s (a++[z]) (b++[z]) := by
  refine ⟨by simp [h.1],?_⟩
  intro i hi
  by_cases lt : i<a.length
  · have lt' : i<b.length := h.1 ▸ lt
    simpa [List.getD_eq_getElem?_getD,List.getElem?_append_left lt,List.getElem?_append_left lt'] using h.2 i hi
  · by_cases eqn : i=a.length
    · subst i
      have last (l : List Bool) : (l++[z]).getD l.length false=z := by simp [List.getD_eq_getElem?_getD]
      rw [last,h.1,last]
    · have h1 : (a++[z]).length ≤ i := by simp; omega
      have h2 : (b++[z]).length ≤ i := by rw [List.length_append,←h.1]; simp; omega
      rw [List.getD_eq_default _ _ h1,List.getD_eq_default _ _ h2]

theorem freshSlot (w : List Bool) (a b : Bool) : exceptAt w.length (w++[a]) (w++[b]) := by
  refine ⟨by simp,?_⟩
  intro i hi
  by_cases lt : i<w.length
  · simp [List.getD_eq_getElem?_getD,List.getElem?_append_left lt]
  · have h1 : (w++[a]).length ≤ i := by simp; omega
    have h2 : (w++[b]).length ≤ i := by simp; omega
    rw [List.getD_eq_default _ _ h1,List.getD_eq_default _ _ h2]

theorem ignoresSlot {s : Nat} (gs : List Gate) (ok : ∀ t∈gs,s∉t.inputs)
    (a b : List Bool) (agree : exceptAt s a b) : exceptAt s (run gs a) (run gs b) := by
  induction gs generalizing a b with
  | nil => exact agree
  | cons t ts ih =>
    have eqn : readGate t a=readGate t b := by
      apply congrArg t.op.eval
      apply List.map_congr_left
      intro j hj
      exact agree.2 j (fun e => ok t (by simp) (e ▸ hj))
    apply ih (fun q h => ok q (by simp [h])) (stage a t) (stage b t)
    simp only [stage,eqn]
    exact appendSame agree _

def finishMasked (post : List Gate) (out : Nat) (w : List Bool) (rail q : Bool) :=
  finish post out (w++[rail]) (q && rail)

theorem neutralMasked (post : List Gate) (out : Nat) (w : List Bool) (rail q : Bool)
    (indep : ∀ g∈post,w.length∉g.inputs) (away : out≠w.length) :
    finishMasked post out w rail q=finish post out (w++[false]) (q && rail) := by
  exact (ignoresSlot post indep _ _ (appendSame (freshSlot w rail false) (q && rail))).2 out away

theorem rawBankBelow (pre : List Gate) (ok : ∀ g∈pre,good g) (x y : Inp)
    (h : ∀ i,x i=true → y i=true) :
    below (run pre (List.ofFn x)) (run pre (List.ofFn y)) := by
  apply run_mono _ ok
  refine ⟨by simp,?_⟩
  intro i hi
  by_cases lt : i<12
  · let j : Fin 12 := ⟨i,lt⟩
    have a := rawRead [] x j
    have b := rawRead [] y j
    change (List.ofFn x).getD i false=x j at a
    change (List.ofFn y).getD i false=y j at b
    exact b.trans (h j (a.symm.trans hi))
  · have lo : (List.ofFn x).length ≤ i := by simpa using Nat.le_of_not_gt lt
    have z : (List.ofFn x).getD i false = false := List.getD_eq_default _ _ lo
    exact Bool.noConfusion (z.symm.trans hi)

/-- If the single inverter is read as !h AND q, supply the neighbors of q.
The repaired gate q AND (a OR b) dominates the old answer on edge rows and
is always false on independent inputs. A different positive row may be used. -/
theorem incident (E : List (Fin 12 × Fin 12)) (q a b : Fin 12)
    (locals : ∀ e ∈ E, q=e.1 ∨ q=e.2 →
      (a=e.1 ∨ a=e.2) ∨ (b=e.1 ∨ b=e.2))
    (supported : ∀ x : Inp, (x q && (x a || x b)) = true → graph E x=true)
    (pre post : List Gate) (hp : ∀ g∈pre, good g) (hs : ∀ g∈post,good g)
    (out : Nat) (h : Inp → Bool)
    (bank : Inp → List Bool) (bankEq : ∀ x,bank x=run pre (List.ofFn x))
    (indep : ∀ x g,g∈post → (bank x).length∉g.inputs)
    (away : ∀ x,out≠(bank x).length)
    (old : ∀ x, finishMasked post out (bank x) (!(h x)) (x q)=graph E x) :
    ∀ x, finishMasked post out (bank x) (x a || x b) (x q)=graph E x := by
  intro x
  rw [neutralMasked _ _ _ _ _ (indep x) (away x)]
  have H (y : Inp) : finish post out (bank y++[false]) (y q && !(h y))=graph E y := by
    rw [← neutralMasked _ _ _ _ _ (indep y) (away y)]
    exact old y
  cases hx : graph E x with
  | false =>
    have zero : (x q && (x a || x b))=false := by
      cases hh : x q && (x a || x b) with
      | false => rfl
      | true => exact Bool.noConfusion (hx.symm.trans (supported x hh))
    rw [zero]
    have le := (run_mono post hs (extend
      (a:=bank x++[false]) (b:=bank x++[false]) ⟨rfl,fun _ z=>z⟩
      (v:=false) (w:=x q && !(h x)) (by simp))).2 out
    cases hn : finish post out (bank x ++ [false]) false with
    | false => rfl
    | true => exact Bool.noConfusion ((le hn).symm.trans ((H x).trans hx))
  | true =>
    obtain ⟨e,he,hit⟩ := List.any_eq_true.mp hx
    let y := pairOn e
    have act := Bool.and_eq_true_iff.mp hit
    have xy (i) : y i=true → x i=true := by
      intro hi
      rcases (show i=e.1 ∨ i=e.2 by simpa [y,pairOn] using hi) with rfl|rfl
      · exact act.1
      · exact act.2
    have hy : graph E y=true := List.any_eq_true.mpr
      ⟨e,he,by simp [onEdge,y,pairOn]⟩
    have G : below (bank y++[false]) (bank x++[false]) := by
      rw [bankEq,bankEq]
      exact extend (rawBankBelow pre hp y x xy) (fun z=>z)
    have flag : (y q && !(h y))=true → (x q && (x a || x b))=true := by
      intro t
      have tq := (Bool.and_eq_true_iff.mp t).1
      have aq : q=e.1 ∨ q=e.2 := by simpa [y,pairOn] using tq
      have loc := locals _ he aq
      apply Bool.and_eq_true_iff.mpr
      refine ⟨xy q tq,?_⟩
      rcases loc with ha|hb
      · have on : y a=true := by simpa [y,pairOn] using ha
        simp [xy a on]
      · have on : y b=true := by simpa [y,pairOn] using hb
        simp [xy b on]
    exact (run_mono post hs (extend G flag)).2 out ((H y).trans hy)
end PEqualNP.Outside.L_meta_9750.SparseFan
namespace PEqualNP.Outside.L_meta_9750.SparseFan
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def paired (pre post : List Gate) (first : Gate) (q : Fin 12) (out : Nat) : Circuit :=
  ⟨pre++first::(⟨.and,[q.val,12+pre.length]⟩ : Gate)::post,out⟩

theorem runLength (gs : List Gate) (w : List Bool) :
    (run gs w).length=w.length+gs.length := by
  induction gs generalizing w with
  | nil => simp [run]
  | cons g gs ih =>
    change (run gs (stage w g)).length=_
    rw [ih]
    simp [stage,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem pairedEval (pre post : List Gate) (first : Gate) (q : Fin 12)
    (out : Nat) (x : Inp) :
    (paired pre post first q out).eval (List.ofFn x) =
    let w := run pre (List.ofFn x)
    finishMasked post out w (readGate first w) (x q) := by
  let w := run pre (List.ofFn x)
  let v := readGate first w
  have len : w.length=12+pre.length := by simp [w,runLength]
  have raw : (w++[v]).getD q.val false=x q := by
    have hl : q.val<w.length := by rw [len]; omega
    have h := rawRead pre x q
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_append_left hl] using h
  have last : (w++[v]).getD (12+pre.length) false=v := by
    rw [← len]
    simp [List.getD_eq_getElem?_getD]
  have use : readGate (⟨.and,[q.val,12+pre.length]⟩ : Gate) (w++[v])=(x q && v) := by
    change (((w++[v]).getD q.val false) && (((w++[v]).getD (12+pre.length) false) && true)) = _
    rw [raw,last,Bool.and_true]
  change ((pre++first::(⟨.and,[q.val,12+pre.length]⟩ : Gate)::post).foldl stage
    (List.ofFn x)).getD out false=_
  rw [List.foldl_append]
  change (run post ((w++[v])++[readGate (⟨.and,[q.val,12+pre.length]⟩ : Gate) (w++[v])])).getD out false=_
  rw [use] <;> rfl

theorem physicalFan (E : List (Fin 12 × Fin 12)) (q a b : Fin 12)
    (locals : ∀ e ∈ E, q=e.1 ∨ q=e.2 → (a=e.1 ∨ a=e.2) ∨ (b=e.1 ∨ b=e.2))
    (supported : ∀ x : Inp, (x q && (x a || x b))=true → graph E x=true)
    (pre post : List Gate) (hp : ∀ g∈pre,good g) (hs : ∀ g∈post,good g)
    (wire out : Nat) (fresh : ∀ g∈post,12+pre.length∉g.inputs)
    (away : out≠12+pre.length)
    (old : ∀ x, (paired pre post ⟨.not,[wire]⟩ q out).eval (List.ofFn x)=graph E x) :
    let C := paired pre post ⟨.or,[a.val,b.val]⟩ q out
    Monotone2 C ∧ C.size=(paired pre post ⟨.not,[wire]⟩ q out).size ∧
      ∀ x,C.eval (List.ofFn x)=graph E x := by
  refine ⟨?_,by simp [paired,Circuit.size],?_⟩
  · intro g hg
    change g∈pre++_::_::post at hg
    rcases List.mem_append.mp hg with h|h
    · exact hp g h
    · rcases List.mem_cons.mp h with rfl|h
      · simp
      · rcases List.mem_cons.mp h with rfl|h
        · simp
        · exact hs g h
  · let bank (x : Inp) := run pre (List.ofFn x)
    have len (x) : (bank x).length=12+pre.length := by simp [bank,runLength]
    have prev (x) := old x
    have hh (x) : finishMasked post out (bank x) (!((bank x).getD wire false)) (x q)=graph E x := by
      have oldx := prev x
      rw [pairedEval] at oldx
      simpa [readGate,GateOp.eval,bank] using oldx
    have result := incident E q a b locals supported pre post hp hs out
      (fun x=>(bank x).getD wire false) bank (fun _=>rfl)
      (fun x g hg=>by rw [len]; exact fresh g hg)
      (fun x=>by rw [len]; exact away) hh
    intro x
    rw [pairedEval]
    have aa := rawRead pre x a
    have bb := rawRead pre x b
    have port : readGate (⟨.or,[a.val,b.val]⟩ : Gate) (bank x) = (x a || x b) := by
      change ((run pre (List.ofFn x)).getD a.val false || ((run pre (List.ofFn x)).getD b.val false || false)) = _
      rw [aa,bb,Bool.or_false]
    change finishMasked post out (bank x) (readGate _ (bank x)) (x q) = graph E x
    rw [port]
    exact result x
end PEqualNP.Outside.L_meta_9750.SparseFan
namespace PEqualNP.Outside.L_meta_9750.SparseFan
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def board : List (Fin 12 × Fin 12) :=
 [(0,7),(0,11),(1,6),(1,10),(1,11),(2,9),(2,10),(3,8),
  (3,9),(3,11),(4,7),(4,8),(4,10),(5,6),(5,7),(5,9)]
def stars : List (Fin 12 × Fin 12 × Fin 12) := [(0,7,11),(2,9,10),(6,1,5),(8,3,4)]
def shape (q a b : Fin 12) : Prop :=
 (∀ e ∈ board, q=e.1 ∨ q=e.2 → (a=e.1 ∨ a=e.2) ∨ (b=e.1 ∨ b=e.2)) ∧
 ((q,a)∈board ∨ (a,q)∈board) ∧ ((q,b)∈board ∨ (b,q)∈board)

theorem fourShapes (q a b : Fin 12) (h : (q,a,b)∈stars) : shape q a b := by
  simp only [stars,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> simp [shape,board] <;> decide

theorem localSound (q a b : Fin 12) (h : shape q a b) (x : Inp)
    (yes : (x q && (x a || x b))=true) : graph board x=true := by
  obtain ⟨hq,hrest⟩ := Bool.and_eq_true_iff.mp yes
  have put (v : Fin 12) (adj : (q,v)∈board ∨ (v,q)∈board) (bit : x v=true) :
      graph board x=true := by
    apply List.any_eq_true.mpr
    rcases adj with f|f
    · exact ⟨(q,v),f,by simp [onEdge,hq,bit]⟩
    · exact ⟨(v,q),f,by simp [onEdge,hq,bit]⟩
  cases ha : x a with
  | true => exact put a h.2.1 ha
  | false =>
    have hb : x b=true := by simpa [ha] using hrest
    exact put b h.2.2 hb

theorem boardFan (q a b : Fin 12) (h : (q,a,b)∈stars) (pre post : List Gate)
    (hp : ∀ g∈pre,good g) (hs : ∀ g∈post,good g) (wire out : Nat)
    (fresh : ∀ g∈post,12+pre.length∉g.inputs) (away : out≠12+pre.length)
    (old : ∀ x, (paired pre post ⟨.not,[wire]⟩ q out).eval (List.ofFn x)=graph board x) :
    ∃ C : Circuit, Monotone2 C ∧ C.size=(paired pre post ⟨.not,[wire]⟩ q out).size ∧
      ∀ x,C.eval (List.ofFn x)=graph board x :=
  ⟨_,physicalFan board q a b (fourShapes q a b h).1 (localSound q a b (fourShapes q a b h))
       pre post hp hs wire out fresh away old⟩
end PEqualNP.Outside.L_meta_9750.SparseFan
namespace PEqualNP.Outside.L_meta_9750.SparseFan
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_9732_aux

theorem sameEdges : ∀ u v : Fin 12, ((u,v) ∈ board ↔ (u.val,v.val)∈edgeList) := by decide
theorem actualGraph (x : Inp) : graph board x=true ↔ G12Edge x := by
  constructor
  · intro ht
    obtain ⟨⟨u,v⟩,mem,on⟩ := List.any_eq_true.mp ht
    have hh := Bool.and_eq_true_iff.mp on
    exact ⟨u,v,(sameEdges u v).mp mem,hh.1,hh.2⟩
  · rintro ⟨u,v,mem,hu,hv⟩
    exact List.any_eq_true.mpr ⟨(u,v),(sameEdges u v).mpr mem,by simp [onEdge,hu,hv]⟩

theorem barredDegreeTwo (q a b : Fin 12) (h : (q,a,b)∈stars) (pre post : List Gate)
    (hp : ∀ g∈pre,good g) (hs : ∀ g∈post,good g) (wire out : Nat)
    (fresh : ∀ g∈post,12+pre.length∉g.inputs) (away : out≠12+pre.length)
    (old : ∀ x, (paired pre post ⟨.not,[wire]⟩ q out).eval (List.ofFn x)=graph board x) :
    21 ≤ (paired pre post ⟨.not,[wire]⟩ q out).size := by
  obtain ⟨C,hm,hsize,hf⟩ := boardFan q a b h pre post hp hs wire out fresh away old
  by_contra! low
  apply g12_lb_21 C hm (by omega)
  intro x
  rw [hf]
  exact actualGraph x
end PEqualNP.Outside.L_meta_9750.SparseFan
namespace PEqualNP.Outside.L_meta_9750.SparseFan
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_9732_aux

def onePort (pre post : List Gate) (g : Gate) (out : Nat) : Circuit :=
  ⟨pre ++ g :: post,out⟩

theorem readOne (pre post : List Gate) (g : Gate) (out : Nat) (x : Inp) :
    (onePort pre post g out).eval (List.ofFn x) =
    let w := run pre (List.ofFn x)
    finish post out w (readGate g w) := by
  change ((pre ++ g :: post).foldl stage (List.ofFn x)).getD out false = _
  rw [List.foldl_append]
  rfl

theorem portOrder (post : List Gate) (hs : ∀ g∈post,good g)
    (w : List Bool) (out : Nat) {a b : Bool} (ab : a=true → b=true) :
    finish post out w a=true → finish post out w b=true :=
  (run_mono post hs (extend ⟨rfl,fun _ h => h⟩ ab)).2 out

theorem repairGate (pre post : List Gate) (old new : Gate) (out : Nat)
    (hs : ∀ g∈post,good g)
    (yes : ∀ x, graph board x = true → readGate old (run pre (List.ofFn x)) = true →
      readGate new (run pre (List.ofFn x)) = true)
    (no : ∀ x, graph board x = false → readGate new (run pre (List.ofFn x)) = true →
      readGate old (run pre (List.ofFn x)) = true)
    (fits : ∀ x, (onePort pre post old out).eval (List.ofFn x) = graph board x) :
    ∀ x, (onePort pre post new out).eval (List.ofFn x) = graph board x := by
  intro x
  have source := fits x
  rw [readOne] at source ⊢
  cases goal : graph board x with
  | true =>
    apply portOrder post hs _ out (yes x goal)
    exact source.trans goal
  | false =>
    cases e : finish post out (run pre (List.ofFn x)) (readGate new (run pre (List.ofFn x))) with
    | false => rfl
    | true =>
      have bad := portOrder post hs _ out (no x goal) e
      rw [source,goal] at bad
      contradiction

theorem pricedRepair (pre post : List Gate) (old new : Gate) (out : Nat)
    (hp : ∀ g∈pre,good g) (hs : ∀ g∈post,good g) (newOK : good new)
    (yes : ∀ x, graph board x = true → readGate old (run pre (List.ofFn x)) = true →
      readGate new (run pre (List.ofFn x)) = true)
    (no : ∀ x, graph board x = false → readGate new (run pre (List.ofFn x)) = true →
      readGate old (run pre (List.ofFn x)) = true)
    (fits : ∀ x, (onePort pre post old out).eval (List.ofFn x) = graph board x) :
    21 ≤ (onePort pre post old out).size := by
  have goodC : Monotone2 (onePort pre post new out) := by
    intro g hg
    change g∈pre++new::post at hg
    rcases List.mem_append.mp hg with h|h
    · exact hp _ h
    · rcases List.mem_cons.mp h with rfl|h
      · exact newOK
      · exact hs _ h
  by_contra! low
  have size : (onePort pre post new out).size = (onePort pre post old out).size := by
    simp [onePort,Circuit.size]
  apply g12_lb_21 _ goodC (by omega)
  intro x
  rw [repairGate _ _ _ _ _ hs yes no fits x]
  exact actualGraph x

end PEqualNP.Outside.L_meta_9750.SparseFan
