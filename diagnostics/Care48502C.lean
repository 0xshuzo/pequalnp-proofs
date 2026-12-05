import PEqualNP.Defs
namespace Mask48502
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

def address (x : Fin 6 → Bool) := ∑ i : Fin 6, if x i then 2^(i:Nat) else 0
def target (x : Fin 6 → Bool) := Nat.testBit (4276677320 * 2^32 + 3940608128) (address x)
lemma initialSignal (gs : List Gate) (w : List Bool) (i : Nat) (h : i<w.length) :
    signal (W gs w) i=signal w i := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change signal (W gs (w++[atGate g w])) i=signal w i
    rw [ih _ (by simp; omega),snoc_signal,if_neg (by omega)]
lemma rawEval (g : Gate) (pre : List Gate) (x : Fin 6→Bool) (raw : ∀j∈g.inputs,j<6) :
    atGate g (W pre (List.ofFn x))=atGate g (List.ofFn x) := by
  unfold atGate
  congr 1
  apply List.map_congr_left
  intro i hi
  exact initialSignal pre _ i (by simpa using raw i hi)

abbrev Word := BitVec 64
def goal : Word := 0xfee8eac8eae0e880
def gates : Fin 38 → Gate := ![⟨.or,[]⟩,⟨.and,[]⟩,⟨.and,[0]⟩,⟨.and,[1]⟩,⟨.and,[2]⟩,⟨.and,[3]⟩,⟨.and,[4]⟩,⟨.and,[5]⟩,⟨.and,[0,1]⟩,⟨.or,[0,1]⟩,⟨.and,[0,2]⟩,⟨.or,[0,2]⟩,⟨.and,[0,3]⟩,⟨.or,[0,3]⟩,⟨.and,[0,4]⟩,⟨.or,[0,4]⟩,⟨.and,[0,5]⟩,⟨.or,[0,5]⟩,⟨.and,[1,2]⟩,⟨.or,[1,2]⟩,⟨.and,[1,3]⟩,⟨.or,[1,3]⟩,⟨.and,[1,4]⟩,⟨.or,[1,4]⟩,⟨.and,[1,5]⟩,⟨.or,[1,5]⟩,⟨.and,[2,3]⟩,⟨.or,[2,3]⟩,⟨.and,[2,4]⟩,⟨.or,[2,4]⟩,⟨.and,[2,5]⟩,⟨.or,[2,5]⟩,⟨.and,[3,4]⟩,⟨.or,[3,4]⟩,⟨.and,[3,5]⟩,⟨.or,[3,5]⟩,⟨.and,[4,5]⟩,⟨.or,[4,5]⟩]
def code : Fin 38 → Word := ![0x0,0xffffffffffffffff,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000,0x8888888888888888,0xeeeeeeeeeeeeeeee,0xa0a0a0a0a0a0a0a0,0xfafafafafafafafa,0xaa00aa00aa00aa00,0xffaaffaaffaaffaa,0xaaaa0000aaaa0000,0xffffaaaaffffaaaa,0xaaaaaaaa00000000,0xffffffffaaaaaaaa,0xc0c0c0c0c0c0c0c0,0xfcfcfcfcfcfcfcfc,0xcc00cc00cc00cc00,0xffccffccffccffcc,0xcccc0000cccc0000,0xffffccccffffcccc,0xcccccccc00000000,0xffffffffcccccccc,0xf000f000f000f000,0xfff0fff0fff0fff0,0xf0f00000f0f00000,0xfffff0f0fffff0f0,0xf0f0f0f000000000,0xfffffffff0f0f0f0,0xff000000ff000000,0xffffff00ffffff00,0xff00ff0000000000,0xffffffffff00ff00,0xffff000000000000,0xffffffffffff0000]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem gateFacts : ∀ j, Mono (gates j) ∧ (∀ i∈(gates j).inputs,i<6) ∧
    ∀ x : Fin 6→Bool, atGate (gates j) (List.ofFn x) = (code j).getLsbD (address x) := by
  unfold Mono
  decide +kernel
set_option maxHeartbeats 0 in
theorem rows : ∀ x : Fin 6→Bool, address x < 64 ∧ target x=goal.getLsbD (address x) := by decide +kernel

def admits (w : Word) (j : Fin 38) : Prop :=
  (goal &&& ~~~w &&& ~~~(code j))=0 ∧ (~~~goal &&& w &&& code j)=0

lemma atBits {y w h : Word} {r : Nat} (rr : r<64)
    (a : (y &&& ~~~w &&& ~~~h)=0) (b : (~~~y &&& w &&& h)=0) :
    (y.getLsbD r=true → w.getLsbD r=false → h.getLsbD r=true) ∧
    (y.getLsbD r=false → h.getLsbD r=true → w.getLsbD r=false) := by
  have p := congrArg (fun z : Word => z.getLsbD r) a
  have q := congrArg (fun z : Word => z.getLsbD r) b
  simp only [BitVec.getLsbD_and,BitVec.getLsbD_not,rr,decide_true,Bool.true_and] at p q
  cases hy : y.getLsbD r <;> cases hw : w.getLsbD r <;> cases hh : h.getLsbD r <;> simp_all

theorem maskReplacement (w : Word) (j : Fin 38) (ad : admits w j)
    (pre post : List Gate) (idx out : Nat)
    (wire : ∀ x : Fin 6→Bool,signal (W pre (List.ofFn x)) idx=w.getLsbD (address x))
    (before : ∀ g∈pre,Mono g) (after : ∀ g∈post,Mono g)
    (correct : ∀ x : Fin 6→Bool,(Circuit.mk (pre++⟨.not,[idx]⟩::post) out).eval (List.ofFn x)=target x) :
    let C:=Circuit.mk (pre++gates j::post) out
    Monotone2 C ∧ C.size=(Circuit.mk (pre++⟨.not,[idx]⟩::post) out).size ∧
      ∀ x : Fin 6→Bool,C.eval (List.ofFn x)=target x := by
  obtain ⟨mono,raw,eval⟩:=gateFacts j
  apply replace target pre post ⟨.not,[idx]⟩ (gates j) out correct before after mono
  intro x
  have inv : atGate ⟨.not,[idx]⟩ (W pre (List.ofFn x)) = !(w.getLsbD (address x)) := by
    change Bool.not (signal (W pre (List.ofFn x)) idx) = Bool.not (w.getLsbD (address x))
    rw [wire]
  dsimp only
  rw [inv,rawEval _ _ _ raw,eval,(rows x).2]
  simpa only [Bool.not_eq_true'] using (atBits (rows x).1 ad.1 ad.2)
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



lemma careBits {y w h s : Word} {r : Nat} (rr : r<64) (live : s.getLsbD r=true)
    (a : (y &&& ~~~w &&& ~~~h &&& s)=0) (b : (~~~y &&& w &&& h &&& s)=0) :
    (y.getLsbD r=true → w.getLsbD r=false → h.getLsbD r=true) ∧
    (y.getLsbD r=false → h.getLsbD r=true → w.getLsbD r=false) := by
  have p := congrArg (fun z : Word => z.getLsbD r) a
  have q := congrArg (fun z : Word => z.getLsbD r) b
  simp only [BitVec.getLsbD_and,BitVec.getLsbD_not,rr,decide_true,Bool.true_and,live,Bool.and_true] at p q
  cases hy : y.getLsbD r <;> cases hw : w.getLsbD r <;> cases hh : h.getLsbD r <;> simp_all

theorem bankReplacement (K : Nat→Prop) (pre mid post : List Gate) (idx out : Nat)
    (h : Gate) (v z s : Word)
    (wire : ∀ x : Fin 6→Bool,signal (W pre (List.ofFn x)) idx = v.getLsbD (address x))
    (replacement : ∀ x : Fin 6→Bool,atGate h (W pre (List.ofFn x)) = z.getLsbD (address x))
    (care : ∀ x : Fin 6→Bool,Sensitive K mid (W pre (List.ofFn x)) → s.getLsbD (address x)=true)
    (onBits : (goal &&& ~~~v &&& ~~~z &&& s)=0) (offBits : (~~~goal &&& v &&& z &&& s)=0)
    (before : ∀ g∈pre,Mono g) (middle : ∀ g∈mid,Mono g) (after : ∀ g∈post,Mono g) (mh : Mono h)
    (read : ∀ g∈post,∀ i∈g.inputs,K i) (obs : K out)
    (correct : ∀ x : Fin 6→Bool,(Circuit.mk (pre++⟨.not,[idx]⟩::(mid++post)) out).eval (List.ofFn x)=target x) :
    let D := Circuit.mk (pre++h::(mid++post)) out
    Monotone2 D ∧ D.size=(Circuit.mk (pre++⟨.not,[idx]⟩::(mid++post)) out).size ∧
    ∀ x : Fin 6→Bool,D.eval (List.ofFn x)=target x := by
  apply delayedReplace K target pre mid post ⟨.not,[idx]⟩ h out correct before middle after mh read obs
  intro x
  dsimp only
  intro active
  have inv : atGate ⟨.not,[idx]⟩ (W pre (List.ofFn x)) = !(v.getLsbD (address x)) := by
    change Bool.not (signal (W pre (List.ofFn x)) idx) = Bool.not (v.getLsbD (address x))
    rw [wire]
  rw [inv,replacement,(rows x).2]
  simpa only [Bool.not_eq_true'] using (careBits (rows x).1 (care x active) onBits offBits)
end Mask48502
