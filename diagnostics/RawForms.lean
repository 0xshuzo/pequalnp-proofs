import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_48506_aux.Raw
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
deriving instance DecidableEq for GateOp
def W (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x
def signal (s : List Bool) (k : Nat) := s.getD k false
def atGate (g : Gate) (s : List Bool) := g.op.eval (g.inputs.map (signal s))
def Rel (s t : List Bool) := ∀ i,signal s i=true → signal t i=true
def Mono (g : Gate) := (g.op=.and ∨ g.op=.or) ∧ g.inputs.length≤2
theorem snoc_signal (s : List Bool) (v : Bool) (i : Nat) :
    signal (s++[v]) i = if i=s.length then v else signal s i := by
  unfold signal
  rcases lt_trichotomy i s.length with h|h|h
  · rw [ite_eq_right (by omega)]
    simp [List.getD_eq_getElem?_getD,List.getElem?_append_left h]
  · subst i
    simp [List.getD_eq_getElem?_getD]
  · rw [ite_eq_right (by omega)]
    rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]

theorem snoc {s t : List Bool} {x y : Bool} (len : s.length=t.length) (h : Rel s t)
    (v : x=true → y=true) : Rel (s++[x]) (t++[y]) := by
  intro i
  rw [snoc_signal,snoc_signal,←len]
  split <;> first | exact v | exact h i
lemma step {g : Gate} {s t : List Bool} (h : Rel s t) (mono : Mono g) :
    atGate g s=true → atGate g t=true := by
  rcases mono.1 with o|o
  · simp only [atGate,o,GateOp.eval,List.all_eq_true,List.mem_map,id_eq]
    intro all v hv
    obtain ⟨k,hk,rfl⟩ := hv
    exact h k (all _ ⟨k,hk,rfl⟩)
  · simp only [atGate,o,GateOp.eval,List.any_eq_true,List.mem_map,id_eq]
    rintro ⟨v,⟨k,hk,rfl⟩,on⟩
    exact ⟨_,⟨k,hk,rfl⟩,h k on⟩
theorem flow (gs : List Gate) (s t : List Bool) (good : ∀ g∈gs,Mono g)
    (len : s.length=t.length) (h : Rel s t) : Rel (W gs s) (W gs t) := by
  induction gs generalizing s t with
  | nil => exact h
  | cons g gs ih =>
    change Rel (W gs (s++[atGate g s])) (W gs (t++[atGate g t]))
    exact ih _ _ (fun g hg => good g (by simp [hg])) (by simp [len]) (snoc len h (step h (good g (by simp))))
lemma splitEval (pre post : List Gate) (q : Gate) (out : Nat) (x : List Bool) :
    (Circuit.mk (pre++q::post) out).eval x=signal (W post (W pre x++[atGate q (W pre x)])) out := by
  change signal (W (pre++q::post) x) out=_
  simp only [W,List.foldl_append,List.foldl_cons]
  rfl
def Condition {n : Nat} (f : (Fin n→Bool)→Bool) (pre : List Gate) (q h : Gate) :=
  ∀ x : Fin n→Bool, let w := W pre (List.ofFn x)
    (f x=true → atGate q w=true → atGate h w=true) ∧ (f x=false → atGate h w=true → atGate q w=true)
theorem replace {n : Nat} (f : (Fin n→Bool)→Bool) (pre post : List Gate) (q h : Gate) (out : Nat)
    (src : ∀ x : Fin n→Bool,(Circuit.mk (pre++q::post) out).eval (List.ofFn x)=f x)
    (before : ∀ g∈pre,Mono g) (after : ∀ g∈post,Mono g) (mh : Mono h)
    (inter : Condition f pre q h) :
    let D := Circuit.mk (pre++h::post) out
    Monotone2 D ∧ D.size=(Circuit.mk (pre++q::post) out).size ∧
       ∀ x : Fin n→Bool,D.eval (List.ofFn x)=f x := by
  refine ⟨?_,?_,?_⟩
  · intro g hg
    have mem : g∈pre++h::post := hg
    have mono : Mono g := by
      rcases List.mem_append.mp mem with left|right
      · exact before g left
      rcases List.mem_cons.mp right with rfl|later
      · exact mh
      · exact after g later
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using (show (g.op=.and ∨ g.op=.or) ∧ g.inputs.length≤2 from mono)
  · simp [Circuit.size]
  · intro x
    rw [splitEval]
    have orig:=src x
    rw [splitEval] at orig
    let w:=W pre (List.ofFn x)
    have refl : Rel w w := fun _ h => h
    cases truth : f x with
    | true =>
      have rel := snoc (s:=w) (t:=w) rfl refl ((inter x).1 truth)
      have next := flow post _ _ after (by simp) rel
      exact next out (orig.trans truth)
    | false =>
      have rel := snoc (s:=w) (t:=w) rfl refl ((inter x).2 truth)
      have next := flow post _ _ after (by simp) rel
      apply Bool.eq_false_iff.mpr
      intro yes
      have actual:=next out yes
      rw [orig,truth] at actual
      contradiction
def target (x : Fin 6→Bool) := Nat.testBit (4276677320 * 2^32 + 4206946432) (∑ i : Fin 6, if x i then 2^(i:Nat) else 0)
def placements : List (Gate×Gate) := [(⟨.and,[1,0]⟩,⟨.or,[3,2]⟩),(⟨.and,[2,0]⟩,⟨.or,[3,1]⟩),(⟨.and,[2,1]⟩,⟨.or,[3,0]⟩),(⟨.and,[3,0]⟩,⟨.or,[2,1]⟩),(⟨.and,[3,1]⟩,⟨.or,[2,0]⟩),(⟨.and,[3,2]⟩,⟨.or,[1,0]⟩),(⟨.and,[4,2]⟩,⟨.or,[3,1]⟩),(⟨.and,[4,3]⟩,⟨.or,[2,0]⟩),(⟨.and,[5,0]⟩,⟨.or,[3,1]⟩),(⟨.and,[5,1]⟩,⟨.or,[2,0]⟩),(⟨.or,[1,0]⟩,⟨.and,[3,2]⟩),(⟨.or,[2,0]⟩,⟨.and,[3,1]⟩),(⟨.or,[2,1]⟩,⟨.and,[3,0]⟩),(⟨.or,[3,0]⟩,⟨.and,[2,1]⟩),(⟨.or,[3,1]⟩,⟨.and,[2,0]⟩),(⟨.or,[3,2]⟩,⟨.and,[1,0]⟩),(⟨.or,[4,0]⟩,⟨.and,[2,1]⟩),(⟨.or,[4,1]⟩,⟨.and,[3,0]⟩),(⟨.or,[5,2]⟩,⟨.and,[3,0]⟩),(⟨.or,[5,3]⟩,⟨.and,[2,1]⟩)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem exactChecks : ∀ e∈placements, Condition target [e.1] ⟨.not,[6]⟩ e.2 ∧ Mono e.1 ∧ Mono e.2 := by
  intro e member
  simp only [placements,List.mem_cons,List.mem_nil_iff,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold Condition Mono <;> decide +kernel
theorem rawPlacement (e : Gate×Gate) (member : e∈placements) (post : List Gate) (out : Nat)
    (after : ∀ g∈post,Mono g)
    (src : ∀ x : Fin 6→Bool,(Circuit.mk ([e.1]++⟨.not,[6]⟩::post) out).eval (List.ofFn x)=target x) :
    ∃ D : Circuit,Monotone2 D ∧ D.size=(Circuit.mk ([e.1]++⟨.not,[6]⟩::post) out).size ∧
       ∀ x : Fin 6→Bool,D.eval (List.ofFn x)=target x := by
  obtain ⟨c,m,h⟩:=exactChecks e member
  exact ⟨_,replace target [e.1] post ⟨.not,[6]⟩ e.2 out src (by intro g hg; simpa using (List.mem_singleton.mp hg ▸ m)) after h c⟩
def RelOn (K : Nat → Prop) (s t : List Bool) := ∀ i,K i → signal s i=true → signal t i=true
lemma snocOn {K : Nat → Prop} {s t : List Bool} {x y : Bool} (len : s.length=t.length) (h : RelOn K s t)
    (v : x=true → y=true) : RelOn K (s++[x]) (t++[y]) := by
  intro i hi
  rw [snoc_signal,snoc_signal,←len]
  split <;> first | exact v | exact h i hi
lemma stepOn {K : Nat → Prop} {g : Gate} {s t : List Bool} (h : RelOn K s t) (mono : Mono g)
    (read : ∀ i∈g.inputs,K i) : atGate g s=true → atGate g t=true := by
  rcases mono.1 with o|o
  · simp only [atGate,o,GateOp.eval,List.all_eq_true,List.mem_map,id_eq]
    intro all v hv
    obtain ⟨k,hk,rfl⟩ := hv
    exact h k (read k hk) (all _ ⟨k,hk,rfl⟩)
  · simp only [atGate,o,GateOp.eval,List.any_eq_true,List.mem_map,id_eq]
    rintro ⟨v,⟨k,hk,rfl⟩,on⟩
    exact ⟨_,⟨k,hk,rfl⟩,h k (read k hk) on⟩
theorem flowOn (K : Nat→Prop) (gs : List Gate) (s t : List Bool) (good : ∀ g∈gs,Mono g)
    (read : ∀ g∈gs,∀ i∈g.inputs,K i) (len : s.length=t.length) (h : RelOn K s t) :
    RelOn K (W gs s) (W gs t) := by
  induction gs generalizing s t with
  | nil => exact h
  | cons g gs ih =>
    change RelOn K (W gs (s++[atGate g s])) (W gs (t++[atGate g t]))
    exact ih _ _ (fun g hg => good g (by simp [hg])) (fun g hg => read g (by simp [hg]))
      (by simp [len]) (snocOn len h (stepOn h (good g (by simp)) (read g (by simp))))
def Sensitive (K : Nat→Prop) (middle : List Gate) (w : List Bool) :=
  ∃ i,K i ∧ signal (W middle (w++[false])) i ≠ signal (W middle (w++[true])) i
lemma sensitiveFlow (K : Nat→Prop) (middle : List Gate) (w : List Bool) (old newVal : Bool)
    (mid : ∀ g∈middle,Mono g) (localRule : Sensitive K middle w → old=true → newVal=true) :
    RelOn K (W middle (w++[old])) (W middle (w++[newVal])) := by
  by_cases active : Sensitive K middle w
  · have step := snoc (s:=w) (t:=w) rfl (fun _ z=>z) (localRule active)
    exact fun i _ => flow middle _ _ mid (by simp) step i
  · intro i hi
    have same : signal (W middle (w++[false])) i = signal (W middle (w++[true])) i :=
      by by_contra neq; exact active ⟨i,hi,neq⟩
    cases old <;> cases newVal <;> simp_all
lemma wAppend (a b : List Gate) (w : List Bool) : W (a++b) w=W b (W a w) := by simp [W,List.foldl_append]
lemma wLength (a : List Gate) (w : List Bool) : (W a w).length=w.length+a.length := by
  induction a generalizing w with
  | nil => simp [W]
  | cons g a ih => change (W a (w++[atGate g w])).length=_; rw [ih]; simp; omega
def LateCondition {n : Nat} (K : Nat→Prop) (f : (Fin n→Bool)→Bool) (pre middle : List Gate) (q h : Gate) :=
  ∀ x : Fin n→Bool, let w := W pre (List.ofFn x)
    Sensitive K middle w →
      (f x=true → atGate q w=true → atGate h w=true) ∧ (f x=false → atGate h w=true → atGate q w=true)
theorem delayedReplace {n : Nat} (K : Nat→Prop) (f : (Fin n→Bool)→Bool) (pre mid post : List Gate) (q h : Gate) (out : Nat)
    (src : ∀ x : Fin n→Bool,(Circuit.mk (pre++q::(mid++post)) out).eval (List.ofFn x)=f x)
    (before : ∀ g∈pre,Mono g) (during : ∀ g∈mid,Mono g) (after : ∀ g∈post,Mono g) (mh : Mono h)
    (read : ∀ g∈post,∀ i∈g.inputs,K i) (obs : K out) (inter : LateCondition K f pre mid q h) :
    let D := Circuit.mk (pre++h::(mid++post)) out
    Monotone2 D ∧ D.size=(Circuit.mk (pre++q::(mid++post)) out).size ∧
       ∀ x : Fin n→Bool,D.eval (List.ofFn x)=f x := by
  refine ⟨?_,?_,?_⟩
  · intro g hg
    have mem : g∈pre++h::(mid++post) := hg
    have mono : Mono g := by
      rcases List.mem_append.mp mem with left|right
      · exact before g left
      rcases List.mem_cons.mp right with rfl|later
      · exact mh
      rcases List.mem_append.mp later with m|p
      · exact during g m
      · exact after g p
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using (show (g.op=.and ∨ g.op=.or) ∧ g.inputs.length≤2 from mono)
  · simp [Circuit.size]
  · intro x
    rw [splitEval,wAppend]
    have orig:=src x
    rw [splitEval,wAppend] at orig
    let w:=W pre (List.ofFn x)
    cases truth : f x with
    | true =>
      have rel := sensitiveFlow K mid w (atGate q w) (atGate h w) during (fun active => (inter x active).1 truth)
      have next := flowOn K post _ _ after read (by simp [wLength]) rel
      exact next out obs (orig.trans truth)
    | false =>
      have rel := sensitiveFlow K mid w (atGate h w) (atGate q w) during (fun active => (inter x active).2 truth)
      have next := flowOn K post _ _ after read (by simp [wLength]) rel
      apply Bool.eq_false_iff.mpr
      intro yes
      have actual:=next out obs yes
      rw [orig,truth] at actual
      contradiction


lemma soleSensitive (w : List Bool) (b : Gate) (K : Nat→Prop) (drop : ¬ K w.length)
    (h : Sensitive K [b] w) : atGate b (w++[false]) ≠ atGate b (w++[true]) := by
  intro eq
  obtain ⟨i,hi,neq⟩:=h
  have n : i≠w.length := fun e => drop (e ▸ hi)
  apply neq
  change signal ((w++[false])++[atGate b (w++[false])]) i = signal ((w++[true])++[atGate b (w++[true])]) i
  simp only [snoc_signal,List.length_append,List.length_singleton,eq,if_neg n]

abbrev CE := Nat × Gate × Gate
def consumers : List CE := [(0,⟨.and,[6,1]⟩,⟨.or,[3,2]⟩),(0,⟨.or,[6,1]⟩,⟨.and,[3,2]⟩),(0,⟨.and,[6,2]⟩,⟨.or,[3,1]⟩),(0,⟨.or,[6,2]⟩,⟨.and,[3,1]⟩),(0,⟨.and,[6,3]⟩,⟨.or,[2,1]⟩),(0,⟨.or,[6,3]⟩,⟨.and,[2,1]⟩),(0,⟨.or,[6,4]⟩,⟨.and,[2,1]⟩),(0,⟨.and,[6,5]⟩,⟨.or,[3,1]⟩),(1,⟨.and,[6,0]⟩,⟨.or,[3,2]⟩),(1,⟨.or,[6,0]⟩,⟨.and,[3,2]⟩),(1,⟨.and,[6,2]⟩,⟨.or,[3,0]⟩),(1,⟨.or,[6,2]⟩,⟨.and,[3,0]⟩),(1,⟨.and,[6,3]⟩,⟨.or,[2,0]⟩),(1,⟨.or,[6,3]⟩,⟨.and,[2,0]⟩),(1,⟨.or,[6,4]⟩,⟨.and,[3,0]⟩),(1,⟨.and,[6,5]⟩,⟨.or,[2,0]⟩),(2,⟨.and,[6,0]⟩,⟨.or,[3,1]⟩),(2,⟨.or,[6,0]⟩,⟨.and,[3,1]⟩),(2,⟨.and,[6,1]⟩,⟨.or,[3,0]⟩),(2,⟨.or,[6,1]⟩,⟨.and,[3,0]⟩),(2,⟨.and,[6,3]⟩,⟨.or,[1,0]⟩),(2,⟨.or,[6,3]⟩,⟨.and,[1,0]⟩),(2,⟨.and,[6,4]⟩,⟨.or,[3,1]⟩),(2,⟨.or,[6,5]⟩,⟨.and,[3,0]⟩),(3,⟨.and,[6,0]⟩,⟨.or,[2,1]⟩),(3,⟨.or,[6,0]⟩,⟨.and,[2,1]⟩),(3,⟨.and,[6,1]⟩,⟨.or,[2,0]⟩),(3,⟨.or,[6,1]⟩,⟨.and,[2,0]⟩),(3,⟨.and,[6,2]⟩,⟨.or,[1,0]⟩),(3,⟨.or,[6,2]⟩,⟨.and,[1,0]⟩),(3,⟨.and,[6,4]⟩,⟨.or,[2,0]⟩),(3,⟨.or,[6,5]⟩,⟨.and,[2,1]⟩),(4,⟨.or,[6,0]⟩,⟨.and,[2,1]⟩),(4,⟨.or,[6,1]⟩,⟨.and,[3,0]⟩),(4,⟨.and,[6,2]⟩,⟨.or,[3,1]⟩),(4,⟨.and,[6,3]⟩,⟨.or,[2,0]⟩),(5,⟨.and,[6,0]⟩,⟨.or,[3,1]⟩),(5,⟨.and,[6,1]⟩,⟨.or,[2,0]⟩),(5,⟨.or,[6,2]⟩,⟨.and,[3,0]⟩),(5,⟨.or,[6,3]⟩,⟨.and,[2,1]⟩)]
def conditional (e : CE) := Mono e.2.1 ∧ Mono e.2.2 ∧ ∀ x : Fin 6→Bool,
  let w := List.ofFn x
  atGate e.2.1 (w++[false]) ≠ atGate e.2.1 (w++[true]) →
    (target x=true → atGate ⟨.not,[e.1]⟩ w=true → atGate e.2.2 w=true) ∧
    (target x=false → atGate e.2.2 w=true → atGate ⟨.not,[e.1]⟩ w=true)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem consumerChecks : ∀ e∈consumers, conditional e := by
  intro e member
  simp only [consumers,List.mem_cons,List.mem_nil_iff,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold conditional Mono <;> decide +kernel

theorem rawConsumer (e : CE) (member : e∈consumers) (post : List Gate) (out : Nat)
    (after : ∀ g∈post,Mono g) (skip : ∀ g∈post,6∉g.inputs) (obs : out≠6)
    (src : ∀ x : Fin 6→Bool,(Circuit.mk (⟨.not,[e.1]⟩::e.2.1::post) out).eval (List.ofFn x)=target x) :
    ∃ D : Circuit, Monotone2 D ∧ D.size=(Circuit.mk (⟨.not,[e.1]⟩::e.2.1::post) out).size ∧
      ∀ x : Fin 6→Bool,D.eval (List.ofFn x)=target x := by
  obtain ⟨mb,mh,ok⟩:=consumerChecks e member
  refine ⟨_,delayedReplace (fun i=>i≠6) target [] [e.2.1] post ⟨.not,[e.1]⟩ e.2.2 out src
    (by simp) ?_ after mh ?_ obs ?_⟩
  · intro g hg
    have eq := List.mem_singleton.mp hg
    exact eq ▸ mb
  · intro g hg i hi eq
    exact skip g hg (eq ▸ hi)
  · intro x w active
    apply ok x
    exact soleSensitive (List.ofFn x) e.2.1 (fun i=>i≠6) (by simp) active

end PEqualNP.Outside.L_meta_48506_aux.Raw
