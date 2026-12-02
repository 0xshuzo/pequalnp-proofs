import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

namespace PEqualNP.Outside.L_meta_19158.Paid

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem wires_eq_foldl (C : Circuit) (x : List Bool) :
    C.wires x = C.gates.foldl step x := rfl

theorem step_length (w : List Bool) (g : Gate) :
    (step w g).length = w.length + 1 := by
  simp [step]

theorem foldl_length (gs : List Gate) (w : List Bool) :
    (gs.foldl step w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, ih, step_length, List.length_cons]
    omega

theorem getD_append_left {l1 l2 : List Bool} {i : ℕ} (hi : i < l1.length) :
    (l1 ++ l2).getD i false = l1.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem step_getD_lt (w : List Bool) (g : Gate) {i : ℕ} (hi : i < w.length) :
    (step w g).getD i false = w.getD i false :=
  getD_append_left hi

theorem step_getD_last (w : List Bool) (g : Gate) :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [step, List.getD_eq_getElem?_getD]

theorem foldl_getD_lt (gs : List Gate) (w : List Bool) {i : ℕ} (hi : i < w.length) :
    (gs.foldl step w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hlt : i < (step w g).length := by rw [step_length]; omega
    rw [ih (step w g) hlt, step_getD_lt w g hi]

def GateOK (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

structure Stock where
  gates : List Gate
  legal : ∀ g ∈ gates, GateOK g

variable {X : Type}
def Stock.has (s : Stock) (w : X → List Bool) (n : ℕ) (f : X → Bool) : Prop :=
  ∃ i < n+s.gates.length, ∀ x, (s.gates.foldl step (w x)).getD i false = f x

structure Grows (w : X → List Bool) (n : ℕ) (s t : Stock) (cost : ℕ) : Prop where
  keep : ∀ f, s.has w n f → t.has w n f
  size : t.gates.length ≤ s.gates.length + cost

theorem unchanged (w : X → List Bool) (n : ℕ) (s : Stock) : Grows w n s s 0 :=
  ⟨fun _ h => h, by simp⟩

theorem compose {w : X → List Bool} {n a b : ℕ} {s t u : Stock}
    (h : Grows w n s t a) (g : Grows w n t u b) : Grows w n s u (a+b) :=
  ⟨fun f hf => g.keep f (h.keep f hf),by have := h.size; have := g.size; omega⟩

def add (s : Stock) (g : Gate) (hg : GateOK g) : Stock :=
  ⟨s.gates ++ [g],by
    intro q hq
    rcases List.mem_append.mp hq with h | h
    · exact s.legal _ h
    · have eq := List.mem_singleton.mp h
      exact eq.symm ▸ hg⟩

theorem emit (w : X → List Bool) (n : ℕ) (len : ∀ x,(w x).length = n)
    (s : Stock) (g : Gate) (hg : GateOK g) :
    Grows w n s (add s g hg) 1 ∧ (add s g hg).has w n
      (fun x => g.op.eval (g.inputs.map fun i => (s.gates.foldl step (w x)).getD i false)) := by
  have length (x : X) : (s.gates.foldl step (w x)).length = n+s.gates.length := by
    rw [foldl_length,len]
  constructor
  · constructor
    · intro f ⟨i,hi,eval⟩
      refine ⟨i,by simp [add] <;> omega,?_⟩
      intro x
      simp only [add,List.foldl_append,List.foldl_cons,List.foldl_nil]
      rw [step_getD_lt _ _ (by rw [length]; exact hi), eval]
    · simp [add]
  · refine ⟨n+s.gates.length,by simp [add] <;> omega,?_⟩
    intro x
    simp only [add,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [←length x,step_getD_last]

theorem binary (w : X → List Bool) (n : ℕ) (len : ∀ x,(w x).length = n) (s : Stock)
    (f g : X → Bool) (hf : s.has w n f) (hg : s.has w n g) (both : Bool) :
    ∃ t, Grows w n s t 1 ∧ t.has w n (fun x => if both then f x && g x else f x || g x) := by
  obtain ⟨i,_,ei⟩ := hf
  obtain ⟨j,_,ej⟩ := hg
  cases both
  · let gate : Gate := ⟨.or,[i,j]⟩
    have ok : GateOK gate := by simp [gate,GateOK]
    obtain ⟨ext,calcGate⟩ := emit w n len s gate ok
    refine ⟨_,ext,?_⟩
    obtain ⟨o,ho,go⟩ := calcGate
    refine ⟨o,ho,?_⟩
    intro x
    rw [go]
    simp only [gate,GateOp.eval,List.map_cons,List.map_nil,List.any_cons,List.any_nil,
      List.all_cons,List.all_nil,id_eq,Bool.or_false,Bool.and_true,ei,ej]
    all_goals rfl
  · let gate : Gate := ⟨.and,[i,j]⟩
    have ok : GateOK gate := by simp [gate,GateOK]
    obtain ⟨ext,calcGate⟩ := emit w n len s gate ok
    refine ⟨_,ext,?_⟩
    obtain ⟨o,ho,go⟩ := calcGate
    refine ⟨o,ho,?_⟩
    intro x
    rw [go]
    simp only [gate,GateOp.eval,List.map_cons,List.map_nil,List.any_cons,List.any_nil,
      List.all_cons,List.all_nil,id_eq,Bool.or_false,Bool.and_true,ei,ej]
    all_goals rfl

def signal (a : X → List Bool) (g : Gate) (x : X) :=
  g.op.eval (g.inputs.map fun i => (a x).getD i false)

def supplied (s : Stock) (w : X → List Bool) (n : ℕ) :
    (X → List Bool) → List Gate → Prop
  | _, [] => True
  | a, g::gs => (g.op = .not → s.has w n (signal a g)) ∧
      supplied s w n (fun x => step (a x) g) gs

local instance notDec (op : GateOp) : Decidable (op = .not) := by
  cases op <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

def charges : List Gate → ℕ
  | [] => 0
  | g::gs => (if g.op = .not then 0 else 1) + charges gs

theorem charges_le (gs : List Gate) : charges gs ≤ gs.length := by
  induction gs with
  | nil => simp [charges]
  | cons g gs ih => simp only [charges,List.length_cons]; split <;> omega

theorem charges_lt {gs : List Gate} (h : ∃ g ∈ gs, g.op = .not) : charges gs < gs.length := by
  induction gs with
  | nil => simp at h
  | cons g gs ih =>
    by_cases hn : g.op = .not
    · simp [charges,hn]; have := charges_le gs; omega
    · obtain ⟨k,hk,hkn⟩ := h
      rcases List.mem_cons.mp hk with rfl | hm
      · exact (hn hkn).elim
      · have H := ih ⟨k,hm,hkn⟩
        simp [charges,hn]; omega

theorem lookup_large (v : List Bool) (i : ℕ) (h : v.length ≤ i) : v.getD i false = false := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]

theorem compileBank (w : X → List Bool) (n : ℕ) (hw : ∀ x,(w x).length=n) (base : Stock)
    (gs : List Gate) (a : X → List Bool) (l : ℕ) (ha : ∀ x,(a x).length=l)
    (leg : ∀ g ∈ gs, (g.op = .not ∨ GateOK g))
    (sup : supplied base w n a gs) (s : Stock)
    (keep : ∀ f,base.has w n f → s.has w n f)
    (stored : ∀ i < l,s.has w n (fun x => (a x).getD i false)) :
    ∃ t, Grows w n s t (charges gs) ∧ ∀ i < l+gs.length,
      t.has w n (fun x => (gs.foldl step (a x)).getD i false) := by
  classical
  induction gs generalizing a l s with
  | nil => exact ⟨s,unchanged w n s,by simpa using stored⟩
  | cons g gs ih =>
    have H := leg g (by simp)
    obtain ⟨current,later⟩ := sup
    have advance : ∃ u, Grows w n s u (if g.op=.not then 0 else 1) ∧ u.has w n (signal a g) := by
      by_cases neg : g.op=.not
      · exact ⟨s,by simpa [neg] using unchanged w n s,keep _ (current neg)⟩
      · have ok := H.resolve_left neg
        let rt (i : ℕ) := if h : i<l then (stored i h).choose else n+s.gates.length
        have eval (i : ℕ) (x : X) :
            (s.gates.foldl step (w x)).getD (rt i) false = (a x).getD i false := by
          by_cases h : i<l
          · simpa [rt,h] using (stored i h).choose_spec.2 x
          · simp only [rt,dif_neg h]
            rw [lookup_large _ _ (by rw [foldl_length,hw]),lookup_large _ _ (by rw [ha]; omega)]
        let g' : Gate := ⟨g.op,g.inputs.map rt⟩
        have ok' : GateOK g' := ⟨ok.1,by simpa [g'] using ok.2⟩
        obtain ⟨gr,calcG⟩ := emit w n hw s g' ok'
        refine ⟨_,by simpa [neg] using gr,?_⟩
        convert calcG using 1
        funext x
        simp only [g',signal,List.map_map,Function.comp_def]
        congr 1
        apply List.map_congr_left
        intro i _
        exact (eval i x).symm
    obtain ⟨u,su,ug⟩ := advance
    have allnew : ∀ i < l+1,u.has w n (fun x => (step (a x) g).getD i false) := by
      intro i hi
      by_cases hh : i<l
      · convert su.keep _ (stored i hh) using 1
        funext x
        exact step_getD_lt (a x) g (by rw [ha]; exact hh)
      · have eq : i = l := by omega
        subst i
        convert ug using 1
        funext x
        rw [← ha x,step_getD_last]
        rfl
    obtain ⟨t,ut,all⟩ := ih (fun x => step (a x) g) (l+1)
      (fun x => by rw [step_length,ha]) (fun k hk => leg k (List.mem_cons_of_mem _ hk))
      later u (fun f hf => su.keep _ (keep f hf)) allnew
    refine ⟨t,compose su ut,?_⟩
    intro i hi
    exact all i (by simp only [List.length_cons] at hi; omega)

def board {n : ℕ} (p : Fin n × Fin n) := oneEach p.1 p.2

theorem bank_price {n s : ℕ} (hn : 3≤n) (A : Fin n → Fin n → Bool) (C : Circuit)
    (legal : FanInTwo C) (size : C.size≤s) (rep : Represents A C)
    (B : Stock) (cover : supplied B (@board n) (n+n) (@board n) C.gates)
    (budget : B.gates.length + charges C.gates ≤ s+(2*n-5)) :
    RepSizeAtMost A (s+(2*n-5)) := by
  let w := @board n
  have hw (x : Fin n × Fin n) : (w x).length = n+n := by simp [w,board,oneEach]
  have ok (g : Gate) (hg : g∈C.gates) : g.op=.not ∨ GateOK g := by
    obtain ⟨op,len⟩ := legal g hg
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at op
    rcases op with h|h|h
    · exact Or.inr ⟨by simp [h],len⟩
    · exact Or.inr ⟨by simp [h],len⟩
    · exact Or.inl h
  have raw (i : ℕ) (hi : i<n+n) : B.has w (n+n) (fun x => (w x).getD i false) := by
    refine ⟨i,by omega,fun x => foldl_getD_lt _ _ (by rw [hw];exact hi)⟩
  obtain ⟨t,cost,out⟩ := compileBank w (n+n) hw B C.gates w (n+n) hw ok cover B (fun _ z=>z) raw
  have bound : t.gates.length ≤ s+(2*n-5) := cost.size.trans budget
  by_cases good : C.output < n+n+C.gates.length
  · obtain ⟨j,hj,ev⟩ := out C.output good
    refine ⟨⟨t.gates,j⟩,t.legal,bound,?_⟩
    intro u v
    exact (ev (u,v)).trans (rep u v)
  · refine ⟨⟨t.gates,n+n+t.gates.length⟩,t.legal,bound,?_⟩
    intro u v
    rw [← rep u v]
    change (t.gates.foldl step (w (u,v))).getD _ false =
      (C.gates.foldl step (w (u,v))).getD _ false
    rw [lookup_large _ _ (by rw [foldl_length,hw]),lookup_large _ _ (by rw [foldl_length,hw];omega)]

inductive Tree (m : ℕ) where
  | leaf (port : Fin m)
  | fork (both : Bool) (left right : Tree m)

def Tree.nodes : Tree m → ℕ
  | .leaf _ => 0
  | .fork _ a b => a.nodes+b.nodes+1

def Tree.leaves : Tree m → ℕ
  | .leaf _ => 1
  | .fork _ a b => a.leaves+b.leaves

theorem Tree.balance (T : Tree m) : T.leaves=T.nodes+1 := by
  induction T with
  | leaf i => rfl
  | fork op a b ih jh => simp only [leaves,nodes,ih,jh]; omega

def Tree.read (w : X → List Bool) : Tree m → X → Bool
  | .leaf p,x => (w x).getD p.val false
  | .fork both a b,x => if both then a.read w x && b.read w x else a.read w x || b.read w x

def Tree.seen (w : X → List Bool) (f : X → Bool) : Tree m → Prop
  | .leaf p => f=(Tree.leaf p).read w
  | .fork op a b => f=(Tree.fork op a b).read w ∨ a.seen w f ∨ b.seen w f

theorem Tree.rootSeen (w : X → List Bool) (T : Tree m) : T.seen w (T.read w) := by
  cases T with
  | leaf p => rfl
  | fork op a b => exact Or.inl rfl

theorem rawHas (w : X → List Bool) (m : ℕ) (len : ∀ x,(w x).length=m)
    (s : Stock) (p : Fin m) : s.has w m ((Tree.leaf p).read w) := by
  exact ⟨p.val,by have := p.isLt; omega,fun x => foldl_getD_lt _ _ (by rw [len];exact p.isLt)⟩

theorem treeBuild (w : X → List Bool) (m : ℕ) (len : ∀ x,(w x).length=m)
    (T : Tree m) (s : Stock) :
    ∃ t,Grows w m s t T.nodes ∧ ∀ f,T.seen w f → t.has w m f := by
  induction T generalizing s with
  | leaf p =>
    refine ⟨s,unchanged w m s,?_⟩
    intro f h
    change f = _ at h
    subst f
    exact rawHas w m len s p
  | fork op a b ih jh =>
    obtain ⟨s1,e1,u1⟩ := ih s
    obtain ⟨s2,e2,u2⟩ := jh s1
    obtain ⟨s3,e3,u3⟩ := binary w m len s2 (a.read w) (b.read w)
      (e2.keep _ (u1 _ (a.rootSeen w))) (u2 _ (b.rootSeen w)) op
    refine ⟨s3,compose (compose e1 e2) e3,?_⟩
    intro f hf
    rcases hf with h|h|h
    · exact h.symm ▸ u3
    · exact e3.keep _ (e2.keep _ (u1 _ h))
    · exact e3.keep _ (u2 _ h)

def leavesTotal (ts : List (Tree m)) : ℕ := (ts.map Tree.leaves).sum

def nodeTotal (ts : List (Tree m)) : ℕ := (ts.map Tree.nodes).sum

theorem forestBalance (ts : List (Tree m)) : leavesTotal ts = nodeTotal ts+ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change t.leaves+leavesTotal ts = t.nodes+nodeTotal ts+(ts.length+1)
    rw [t.balance,ih]
    omega

theorem forestBuild (w : X → List Bool) (m : ℕ) (len : ∀ x,(w x).length=m)
    (ts : List (Tree m)) (s : Stock) :
    ∃ t,Grows w m s t (nodeTotal ts) ∧ ∀ T∈ts,∀ f,T.seen w f → t.has w m f := by
  induction ts generalizing s with
  | nil => exact ⟨s,unchanged w m s,by simp⟩
  | cons t ts ih =>
    obtain ⟨s1,e1,u1⟩ := treeBuild w m len t s
    obtain ⟨s2,e2,u2⟩ := ih s1
    refine ⟨s2,compose e1 e2,?_⟩
    intro T hT f hf
    rcases List.mem_cons.mp hT with rfl|hm
    · exact e2.keep _ (u1 _ hf)
    · exact u2 _ hm _ hf

def compatible (w : X → List Bool) (ts : List (Tree m)) :
    (X → List Bool) → List Gate → Prop
  | _, [] => True
  | a,g::gs => (g.op=.not → ∃ T∈ts,T.seen w (signal a g)) ∧
      compatible w ts (fun x => step (a x) g) gs

theorem supplyOfForest (B : Stock) (w : X → List Bool) (ts : List (Tree m))
    (seen : ∀ T∈ts,∀ f,T.seen w f → B.has w m f) (a : X → List Bool) (gs : List Gate)
    (h : compatible w ts a gs) : supplied B w m a gs := by
  induction gs generalizing a with
  | nil => trivial
  | cons g gs ih =>
    obtain ⟨first,tail⟩ := h
    refine ⟨?_,ih _ tail⟩
    intro ng
    obtain ⟨T,ht,matchG⟩ := first ng
    exact seen T ht _ matchG

theorem forest_price {n s : ℕ} (hn : 3≤n) (A : Fin n → Fin n → Bool) (C : Circuit)
    (legal : FanInTwo C) (size : C.size≤s) (rep : Represents A C)
    (ts : List (Tree (n+n))) (cover : compatible (@board n) ts (@board n) C.gates)
    (account : nodeTotal ts+charges C.gates ≤ s+(2*n-5)) :
    RepSizeAtMost A (s+(2*n-5)) := by
  let empty : Stock := ⟨[],by simp⟩
  obtain ⟨B,grow,seen⟩ := forestBuild (@board n) (n+n) (fun p => by simp [board,oneEach]) ts empty
  have Bcost : B.gates.length ≤ nodeTotal ts := by simpa [empty] using grow.size
  exact bank_price hn A C legal size rep B (supplyOfForest B board ts seen board C.gates cover) (by omega)

theorem four_roots {n s : ℕ} (hn : 3≤n) (A : Fin n → Fin n → Bool) (C : Circuit)
    (legal : FanInTwo C) (size : C.size≤s) (rep : Represents A C)
    (ts : List (Tree (n+n))) (cover : compatible (@board n) ts (@board n) C.gates)
    (leaves : leavesTotal ts ≤ 2*n) (roots : 4≤ts.length)
    (active : ∃ g∈C.gates,g.op=.not) : RepSizeAtMost A (s+(2*n-5)) := by
  apply forest_price hn A C legal size rep ts cover
  have h := forestBalance ts
  have c := charges_lt active
  change C.gates.length ≤ s at size
  omega

end PEqualNP.Outside.L_meta_19158.Paid
