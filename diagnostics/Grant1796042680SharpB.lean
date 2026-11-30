import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9829.Read
abbrev V := Fin 2
abbrev X := V → Bool
def flip (x : X) (i : V) : X := Function.update x i (!x i)
def dep (f : X → Bool) (i : V) : Prop := ∃ x, f (flip x i) ≠ f x
def gate (kind a b : Bool) := if kind then (a && b) else (a || b)
inductive T where
  | raw (v : V)
  | ext (p : Bool → Bool)
  | neg (a : T)
  | bin (kind : Bool) (a b : T)
def ev : T → Bool → X → Bool
  | .raw v, _, x => x v
  | .ext p, e, _ => p e
  | .neg a, e, x => !ev a e x
  | .bin k a b, e, x => gate k (ev a e x) (ev b e x)
def owns : T → V → Prop
  | .raw v, i => i=v
  | .ext _, _ => False
  | .neg a, i => owns a i
  | .bin _ a b, i => owns a i ∨ owns b i
def unique : T → Prop
  | .raw _ | .ext _ => True
  | .neg a => unique a
  | .bin _ a b => unique a ∧ unique b ∧ ∀ i, owns a i → owns b i → False

theorem agree (t : T) (e : Bool) (x y : X)
    (eqn : ∀ i, owns t i → x i = y i) : ev t e x = ev t e y := by
  induction t with
  | raw i => exact eqn i rfl
  | ext p => rfl
  | neg a ih => exact congrArg Bool.not (ih eqn)
  | bin k a b ia ib =>
    exact congrArg₂ (gate k) (ia fun i hi => eqn i (Or.inl hi)) (ib fun i hi => eqn i (Or.inr hi))

theorem quiet (t : T) (e : Bool) (i : V) (hi : ¬ owns t i) (x : X) :
    ev t e (flip x i) = ev t e x := by
  apply agree
  intro j hj
  have ne : j ≠ i := fun eq => hi (eq ▸ hj)
  simp [flip,Function.update_of_ne ne]
theorem liveLeft {k a b e i} (m : dep (ev (.bin k a b) e) i) (s : ¬owns b i) :
    dep (ev a e) i := by
  obtain ⟨x,h⟩ := m
  refine ⟨x,fun eq => h ?_⟩
  exact congrArg₂ (gate k) eq (quiet b e i s x)
theorem liveRight {k a b e i} (m : dep (ev (.bin k a b) e) i) (s : ¬owns a i) :
    dep (ev b e) i := by
  obtain ⟨x,h⟩ := m
  refine ⟨x,fun eq => h ?_⟩
  exact congrArg₂ (gate k) (quiet a e i s x) eq

theorem neutralL {k c p q : Bool} (h : gate k c p ≠ gate k c q) :
    ∀ z, gate k c z = z := by cases k <;> cases c <;> simp_all [gate]
theorem neutralR {k c p q : Bool} (h : gate k p c ≠ gate k q c) :
    ∀ z, gate k z c = z := by cases k <;> cases c <;> simp_all [gate]

theorem invariant (t : T) (u : unique t) (nonempty : ∃ i, owns t i)
    (allLive : ∀ i, owns t i → ∀ e, dep (ev t e) i) : ev t false = ev t true := by
  induction t with
  | raw i => rfl
  | ext p => obtain ⟨i,h⟩ := nonempty; exact h.elim
  | neg a ih =>
    have equal := ih u nonempty (by
      intro i h e
      obtain ⟨r,ne⟩ := allLive i h e
      exact ⟨r,fun eq => ne (congrArg Bool.not eq)⟩)
    funext x; exact congrArg Bool.not (congrFun equal x)
  | bin k a b ia ib =>
    obtain ⟨ua,ub,dis⟩ := u
    have la : ∀ i, owns a i → ∀ e, dep (ev a e) i :=
      fun i h e => liveLeft (allLive i (Or.inl h) e) (dis i h)
    have lb : ∀ i, owns b i → ∀ e, dep (ev b e) i :=
      fun i h e => liveRight (allLive i (Or.inr h) e) (fun h' => dis i h' h)
    by_cases pa : ∃ i, owns a i
    · have ea := ia ua pa la
      by_cases pb : ∃ i, owns b i
      · have eb := ib ub pb lb
        funext x; exact congrArg₂ (gate k) (congrFun ea x) (congrFun eb x)
      · obtain ⟨i,hi⟩ := pa
        have pass (e : Bool) (x : X) : ev (.bin k a b) e x = ev a e x := by
          obtain ⟨r,ne⟩ := allLive i (Or.inl hi) e
          change gate k _ _ ≠ gate k _ _ at ne
          have fixed (s : X) : ev b e s = ev b e x := agree b e s x fun j hj => (pb ⟨j,hj⟩).elim
          rw [fixed (flip r i),fixed r] at ne
          exact neutralR ne _
        funext x; exact (pass false x).trans ((congrFun ea x).trans (pass true x).symm)
    · have pb : ∃ i, owns b i := by
        obtain ⟨i,h⟩ := nonempty
        exact ⟨i,Or.resolve_left h (fun z => pa ⟨i,z⟩)⟩
      have eb := ib ub pb lb
      obtain ⟨i,hi⟩ := pb
      have pass (e : Bool) (x : X) : ev (.bin k a b) e x = ev b e x := by
        obtain ⟨r,ne⟩ := allLive i (Or.inr hi) e
        change gate k _ _ ≠ gate k _ _ at ne
        have fixed (s : X) : ev a e s = ev a e x := agree a e s x fun j hj => (pa ⟨j,hj⟩).elim
        rw [fixed (flip r i),fixed r] at ne
        exact neutralL ne _
      funext x; exact (pass false x).trans ((congrFun eb x).trans (pass true x).symm)

abbrev Board := Fin 24 → Bool
def graph (x : Board) : Bool := (x 0 && x 15) || (x 0 && x 21) || (x 0 && x 23) || (x 1 && x 16) || (x 1 && x 22) || (x 2 && x 13) || (x 2 && x 17) || (x 2 && x 23) || (x 3 && x 13) || (x 3 && x 14) || (x 3 && x 18) || (x 4 && x 14) || (x 4 && x 15) || (x 4 && x 19) || (x 5 && x 13) || (x 5 && x 15) || (x 5 && x 16) || (x 5 && x 20) || (x 6 && x 14) || (x 6 && x 16) || (x 6 && x 17) || (x 6 && x 21) || (x 7 && x 15) || (x 7 && x 17) || (x 7 && x 18) || (x 7 && x 22) || (x 8 && x 16) || (x 8 && x 18) || (x 8 && x 19) || (x 8 && x 23) || (x 9 && x 17) || (x 9 && x 19) || (x 9 && x 20) || (x 10 && x 18) || (x 10 && x 20) || (x 10 && x 21) || (x 11 && x 13) || (x 11 && x 19) || (x 11 && x 21) || (x 11 && x 22) || (x 12 && x 14) || (x 12 && x 20) || (x 12 && x 22) || (x 12 && x 23)
abbrev K := Fin 44
abbrev I := Fin 24
def leftPin (k : K) : I := (#[0,0,0,1,1,2,2,2,3,3,3,4,4,4,5,5,5,5,6,6,6,6,7,7,7,7,8,8,8,8,9,9,9,10,10,10,11,11,11,11,12,12,12,12] : Array I)[k.val]!
def rightPin (k : K) : I := (#[15,21,23,16,22,13,17,23,13,14,18,14,15,19,13,15,16,20,14,16,17,21,15,17,18,22,16,18,19,23,17,19,20,18,20,21,13,19,21,22,14,20,22,23] : Array I)[k.val]!
def extraPt (k : K) : I := (#[4,6,2,5,7,3,6,0,2,4,7,3,0,8,2,0,1,9,3,1,2,0,0,2,3,1,1,3,4,0,2,4,5,3,5,0,2,4,0,1,3,5,1,0] : Array I)[k.val]!
def extraLn (k : K) : I := (#[21,15,15,22,16,17,13,13,14,13,13,15,14,14,15,13,13,13,16,14,14,14,17,15,15,15,18,16,16,16,19,17,17,20,18,18,19,13,13,13,20,14,14,14] : Array I)[k.val]!

def point (k : K) (i : V) := if i=0 then leftPin k else rightPin k
def setting (k : K) (e : Bool) (r : X) : Board := fun i =>
  if i=leftPin k then r 0 else if i=rightPin k then r 1 else
    e && decide (i=extraPt k ∨ i=extraLn k)
def desired (e : Bool) (r : X) := if e then (r 0 || r 1) else (r 0 && r 1)
def assignment (a b : Bool) : X := fun i => if i=0 then a else b
theorem audit : ∀ (k : K) (e a b : Bool), graph (setting k e (assignment a b))=desired e (assignment a b) := by decide +kernel
theorem distinct : ∀k, leftPin k ≠ rightPin k := by decide +kernel
theorem model (k : K) (e : Bool) (r : X) : graph (setting k e r)=desired e r := by
  have h : r=assignment (r 0) (r 1) := by funext i; fin_cases i <;> rfl
  rw [h]
  exact audit _ _ _ _
theorem needs (e : Bool) (i : V) : dep (desired e) i := by
  refine ⟨fun _ => !e,?_⟩
  fin_cases i <;> cases e <;> decide
theorem different (k : K) (t : T) (h : ∀e r, ev t e r=graph (setting k e r)) : ¬unique t := by
  intro u
  have eqn (e : Bool) : ev t e=desired e := funext (fun r => (h e r).trans (model k e r))
  have l (e : Bool) (i : V) : dep (ev t e) i := by rw [eqn]; exact needs e i
  have touch : owns t 0 := by
    by_contra ns
    obtain ⟨r,ne⟩ := l false 0
    exact ne (quiet _ _ _ ns _)
  have eq := invariant t u ⟨0,touch⟩ (fun i _ e => l e i)
  rw [eqn,eqn] at eq
  have bad := congrFun eq (assignment true false)
  exact Bool.false_ne_true bad
inductive Expr where
  | pin (v : I)
  | cst (b : Bool)
  | inv (t : Expr)
  | op (q : Bool) (s t : Expr)
def evalF : Expr → Board → Bool
  | .pin v,x => x v
  | .cst b,_ => b
  | .inv t,x => !evalF t x
  | .op q s t,x => gate q (evalF s x) (evalF t x)
def count : Expr → I → Nat
  | .pin v,i => if i=v then 1 else 0
  | .cst _,_ => 0
  | .inv t,i => count t i
  | .op _ s t,i => count s i+count t i
def restrict (k : K) : Expr → T
  | .pin i => if i=leftPin k then .raw 0 else if i=rightPin k then .raw 1 else
        .ext (fun e => e && decide (i=extraPt k ∨ i=extraLn k))
  | .cst b => .ext (fun _ => b)
  | .inv t => .neg (restrict k t)
  | .op q s t => .bin q (restrict k s) (restrict k t)

theorem restrictOK (k : K) (t : Expr) (e : Bool) (r : X) :
    ev (restrict k t) e r=evalF t (setting k e r) := by
  induction t with
  | pin i =>
    by_cases l : i=leftPin k <;> by_cases h : i=rightPin k <;> simp [restrict,evalF,ev,setting,l,h,(distinct k).symm]
  | cst b => rfl
  | inv t ih => exact congrArg Bool.not ih
  | op q a b ia ib => exact congrArg₂ (gate q) ia ib
theorem owned (k : K) (t : Expr) (i : V) :
    owns (restrict k t) i ↔ 0<count t (point k i) := by
  induction t with
  | pin v =>
    have ne := distinct k
    fin_cases i <;> by_cases a : v=leftPin k <;> by_cases b : v=rightPin k <;>
      simp_all [restrict,owns,count,point,eq_comm]
  | cst => simp [restrict,owns,count]
  | inv t ih => exact ih
  | op q a b ia ib =>
    change (_ ∨ _) ↔ 0<count a _ + count b _
    rw [ia,ib]; omega
theorem uniqueOfCounts (k : K) (t : Expr) (bound : ∀i : V,count t (point k i)≤1) : unique (restrict k t) := by
  induction t with
  | pin v =>
    by_cases l : v=leftPin k
    · rw [restrict,if_pos l]; exact True.intro
    · by_cases h : v=rightPin k
      · rw [restrict,if_neg l,if_pos h]; exact True.intro
      · rw [restrict,if_neg l,if_neg h]; exact True.intro
  | cst b => trivial
  | inv t ih => exact ih bound
  | op q a b ia ib =>
    have h (i : V) : count a (point k i)+count b (point k i)≤1 := bound i
    exact ⟨ia (fun i => Nat.le_trans (Nat.le_add_right _ _) (h i)),
      ib (fun i => Nat.le_trans (Nat.le_add_left _ _) (h i)),
      fun i hi hj => by have l := (owned k a i).mp hi; have r := (owned k b i).mp hj; have f := h i; omega⟩
theorem cover (t : Expr) (correct : ∀x,evalF t x=graph x) (k : K) :
    2≤count t (leftPin k) ∨ 2≤count t (rightPin k) := by
  by_contra! no
  apply different k (restrict k t) (fun e r => (restrictOK k t e r).trans (correct _))
  apply uniqueOfCounts
  intro i
  fin_cases i
  · change count t (leftPin k)≤1; omega
  · change count t (rightPin k)≤1; omega
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def foldExpr (q : Bool) (xs : List Expr) := xs.foldr (Expr.op q) (.cst q)
theorem foldExprOK (q : Bool) (xs : List Expr) (b : Board) :
    evalF (foldExpr q xs) b = if q then xs.all (fun s => evalF s b) else xs.any (fun s => evalF s b) := by
  induction xs with
  | nil => cases q <;> rfl
  | cons t xs ih =>
    change gate q (evalF t b) (evalF (foldExpr q xs) b)=_
    rw [ih]; cases q <;> rfl
def lowerOp (op : GateOp) (xs : List Expr) : Expr :=
  match op with
  | .and => foldExpr true xs
  | .or => foldExpr false xs
  | .not => .inv (xs.headD (.cst false))
  | _ => .cst false
theorem lowerOpOK (g : GateOp) (xs : List Expr) (b : Board) (hg : g=.and ∨ g=.or ∨ g=.not) :
    evalF (lowerOp g xs) b = g.eval (xs.map (fun t => evalF t b)) := by
  rcases hg with rfl|rfl|rfl
  · simp [lowerOp,foldExprOK,GateOp.eval,List.all_map,Function.comp_def]
  · simp [lowerOp,foldExprOK,GateOp.eval,List.any_map,Function.comp_def]
  · cases xs <;> rfl
def push (W : List Expr) (g : Gate) := W++[lowerOp g.op (g.inputs.map fun j => W.getD j (.cst false))]
def init := (List.finRange 24).map Expr.pin
def tree (C : Circuit) := (C.gates.foldl push init).getD C.output (.cst false)
theorem getEval (W : List Expr) (b : Board) (i : Nat) :
    evalF (W.getD i (.cst false)) b=(W.map (fun t => evalF t b)).getD i false := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases W[i]? <;> rfl
theorem foldOK (C : List Gate) (b : Board) (W : List Expr)
    (legal : ∀g∈C,g.op=.and ∨ g.op=.or ∨ g.op=.not) :
    ((C.foldl push W).map (fun t => evalF t b)) =
      C.foldl (fun Z g => Z++[g.op.eval (g.inputs.map fun j => Z.getD j false)]) (W.map (fun t => evalF t b)) := by
  induction C generalizing W with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons,List.foldl_cons,ih _ (fun v hv => legal _ (List.mem_cons_of_mem _ hv))]
    congr 1
    simp [push,lowerOpOK _ _ _ (legal g (by simp)),List.map_map,Function.comp_def]
    apply congrArg g.op.eval
    apply List.map_congr_left
    intro j hj
    cases W[j]? <;> rfl
theorem treeOK (C : Circuit) (hf : FanInTwo C) (b : Board) :
    evalF (tree C) b = C.eval (List.ofFn b) := by
  unfold tree
  rw [getEval,foldOK _ b _ (by
    intro g hg
    rcases (hf _ hg).1 with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h))]
  simp [init,List.finRange,List.map_map,Function.comp_def,evalF,Circuit.eval,Circuit.wires,List.map_ofFn]

theorem physicalCover (C : Circuit) (hf : FanInTwo C)
    (correct : ∀b : Board,C.eval (List.ofFn b)=graph b) (k : K) :
    2≤count (tree C) (leftPin k) ∨ 2≤count (tree C) (rightPin k) :=
  cover _ (fun b => (treeOK C hf b).trans (correct b)) k
def mt (i : Fin 11) : K := (#[5,9,0,3,20,24,13,17,35,39,29] : Array K)[i.val]!

def repeated (t : Expr) : Finset I := Finset.univ.filter (fun i => 2≤count t i)
theorem eleven (t : Expr) (correct : ∀b : Board, evalF t b=graph b) : 11≤(repeated t).card := by
  classical
  let pick (i : Fin 11) := if 2≤count t (leftPin (mt i)) then leftPin (mt i) else rightPin (mt i)
  have hit (i : Fin 11) : pick i∈repeated t := by
    simp only [repeated,Finset.mem_filter,Finset.mem_univ,true_and]
    dsimp [pick]
    split
    · assumption
    · exact (cover t correct (mt i)).resolve_left (by assumption)
  have ne : ∀ i j : Fin 11, i≠j →
      leftPin (mt i) ≠ leftPin (mt j) ∧ leftPin (mt i) ≠ rightPin (mt j) ∧
      rightPin (mt i) ≠ leftPin (mt j) ∧ rightPin (mt i) ≠ rightPin (mt j) := by decide +kernel
  have hinj : Function.Injective pick := by
    intro i j he
    by_contra hn
    obtain ⟨a,b,c,d⟩ := ne i j hn
    dsimp [pick] at he
    split_ifs at he <;> contradiction
  have hs : Finset.univ.image pick ⊆ repeated t := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact hit i
  simpa only [Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_fin]
    using Finset.card_le_card hs

theorem physicalEleven (C : Circuit) (hf : FanInTwo C) (correct : ∀x : Board,C.eval (List.ofFn x)=graph x) :
    11≤(repeated (tree C)).card := eleven _ (fun b => (treeOK C hf b).trans (correct b))
def witness : Circuit := ⟨[⟨.or,[15,21]⟩,⟨.or,[24,23]⟩,⟨.and,[0,25]⟩,⟨.or,[16,22]⟩,⟨.and,[1,27]⟩,⟨.or,[13,17]⟩,⟨.or,[29,23]⟩,⟨.and,[2,30]⟩,⟨.or,[13,14]⟩,⟨.or,[32,18]⟩,⟨.and,[3,33]⟩,⟨.or,[14,15]⟩,⟨.or,[35,19]⟩,⟨.and,[4,36]⟩,⟨.or,[13,15]⟩,⟨.or,[38,16]⟩,⟨.or,[39,20]⟩,⟨.and,[5,40]⟩,⟨.or,[14,16]⟩,⟨.or,[42,17]⟩,⟨.or,[43,21]⟩,⟨.and,[6,44]⟩,⟨.or,[15,17]⟩,⟨.or,[46,18]⟩,⟨.or,[47,22]⟩,⟨.and,[7,48]⟩,⟨.or,[16,18]⟩,⟨.or,[50,19]⟩,⟨.or,[51,23]⟩,⟨.and,[8,52]⟩,⟨.or,[17,19]⟩,⟨.or,[54,20]⟩,⟨.and,[9,55]⟩,⟨.or,[18,20]⟩,⟨.or,[57,21]⟩,⟨.and,[10,58]⟩,⟨.or,[13,19]⟩,⟨.or,[60,21]⟩,⟨.or,[61,22]⟩,⟨.and,[11,62]⟩,⟨.or,[14,20]⟩,⟨.or,[64,22]⟩,⟨.or,[65,23]⟩,⟨.and,[12,66]⟩,⟨.or,[26,28]⟩,⟨.or,[68,31]⟩,⟨.or,[69,34]⟩,⟨.or,[70,37]⟩,⟨.or,[71,41]⟩,⟨.or,[72,45]⟩,⟨.or,[73,49]⟩,⟨.or,[74,53]⟩,⟨.or,[75,56]⟩,⟨.or,[76,59]⟩,⟨.or,[77,63]⟩,⟨.or,[78,67]⟩],79⟩
theorem sharpReads : (repeated (tree witness)).card=11 ∧ witness.size=56 := by decide +kernel
end PEqualNP.Outside.L_meta_9829.Read
