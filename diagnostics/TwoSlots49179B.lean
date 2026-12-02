import PEqualNP.Defs
namespace Interp49179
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
def target (x : Fin 6→Bool) := Nat.testBit (4276676736 * 2^32 + 3939033088) (∑ i : Fin 6, if x i then 2^(i:Nat) else 0)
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

abbrev Block := Gate × Gate × Gate × Gate
def firstOld (e : Block) := e.1
def secondOld (e : Block) := e.2.1
def firstNew (e : Block) := e.2.2.1
def secondNew (e : Block) := e.2.2.2
def value (g h : Gate) (s : List Bool) := atGate h (s++[atGate g s])
def valid (e : Block) := Mono (firstNew e) ∧ Mono (secondNew e) ∧ ∀ x : Fin 6 → Bool,
  let s := List.ofFn x
  (target x=true → value (firstOld e) (secondOld e) s=true → value (firstNew e) (secondNew e) s=true) ∧
  (target x=false → value (firstNew e) (secondNew e) s=true → value (firstOld e) (secondOld e) s=true)
def members : List Block := [(⟨.not,[0]⟩,⟨.or,[6,1]⟩,⟨.and,[2,3]⟩,⟨.or,[1,6]⟩),(⟨.not,[0]⟩,⟨.or,[6,2]⟩,⟨.and,[1,4]⟩,⟨.or,[2,6]⟩),(⟨.not,[0]⟩,⟨.and,[6,3]⟩,⟨.or,[2,4]⟩,⟨.and,[3,6]⟩),(⟨.not,[0]⟩,⟨.or,[6,3]⟩,⟨.and,[1,4]⟩,⟨.or,[3,6]⟩),(⟨.not,[0]⟩,⟨.and,[6,4]⟩,⟨.or,[1,3]⟩,⟨.and,[4,6]⟩),(⟨.not,[0]⟩,⟨.or,[6,4]⟩,⟨.and,[2,3]⟩,⟨.or,[4,6]⟩),(⟨.not,[1]⟩,⟨.or,[6,0]⟩,⟨.and,[2,3]⟩,⟨.or,[0,6]⟩),(⟨.not,[1]⟩,⟨.and,[6,2]⟩,⟨.or,[3,4]⟩,⟨.and,[2,6]⟩),(⟨.not,[1]⟩,⟨.or,[6,2]⟩,⟨.and,[0,4]⟩,⟨.or,[2,6]⟩),(⟨.not,[1]⟩,⟨.or,[6,3]⟩,⟨.and,[0,4]⟩,⟨.or,[3,6]⟩),(⟨.not,[1]⟩,⟨.and,[6,4]⟩,⟨.or,[0,2]⟩,⟨.and,[4,6]⟩),(⟨.not,[1]⟩,⟨.or,[6,4]⟩,⟨.and,[2,3]⟩,⟨.or,[4,6]⟩),(⟨.not,[2]⟩,⟨.or,[6,0]⟩,⟨.and,[1,3]⟩,⟨.or,[0,6]⟩),(⟨.not,[2]⟩,⟨.and,[6,1]⟩,⟨.or,[3,4]⟩,⟨.and,[1,6]⟩),(⟨.not,[2]⟩,⟨.or,[6,1]⟩,⟨.and,[0,3]⟩,⟨.or,[1,6]⟩),(⟨.not,[2]⟩,⟨.and,[6,3]⟩,⟨.or,[0,1]⟩,⟨.and,[3,6]⟩),(⟨.not,[2]⟩,⟨.or,[6,3]⟩,⟨.and,[1,4]⟩,⟨.or,[3,6]⟩),(⟨.not,[2]⟩,⟨.or,[6,4]⟩,⟨.and,[0,3]⟩,⟨.or,[4,6]⟩),(⟨.not,[3]⟩,⟨.and,[6,0]⟩,⟨.or,[2,4]⟩,⟨.and,[0,6]⟩),(⟨.not,[3]⟩,⟨.or,[6,0]⟩,⟨.and,[1,2]⟩,⟨.or,[0,6]⟩),(⟨.not,[3]⟩,⟨.or,[6,1]⟩,⟨.and,[0,2]⟩,⟨.or,[1,6]⟩),(⟨.not,[3]⟩,⟨.and,[6,2]⟩,⟨.or,[0,1]⟩,⟨.and,[2,6]⟩),(⟨.not,[3]⟩,⟨.or,[6,2]⟩,⟨.and,[0,4]⟩,⟨.or,[2,6]⟩),(⟨.not,[3]⟩,⟨.or,[6,4]⟩,⟨.and,[0,2]⟩,⟨.or,[4,6]⟩),(⟨.not,[4]⟩,⟨.and,[6,0]⟩,⟨.or,[1,3]⟩,⟨.and,[0,6]⟩),(⟨.not,[4]⟩,⟨.or,[6,0]⟩,⟨.and,[1,2]⟩,⟨.or,[0,6]⟩),(⟨.not,[4]⟩,⟨.and,[6,1]⟩,⟨.or,[0,2]⟩,⟨.and,[1,6]⟩),(⟨.not,[4]⟩,⟨.or,[6,1]⟩,⟨.and,[0,3]⟩,⟨.or,[1,6]⟩),(⟨.not,[4]⟩,⟨.or,[6,2]⟩,⟨.and,[0,1]⟩,⟨.or,[2,6]⟩),(⟨.not,[4]⟩,⟨.or,[6,3]⟩,⟨.and,[0,1]⟩,⟨.or,[3,6]⟩),(⟨.and,[0,1]⟩,⟨.not,[6]⟩,⟨.and,[2,3]⟩,⟨.or,[4,6]⟩),(⟨.or,[0,1]⟩,⟨.not,[6]⟩,⟨.and,[0,0]⟩,⟨.and,[2,3]⟩),(⟨.and,[0,2]⟩,⟨.not,[6]⟩,⟨.and,[1,4]⟩,⟨.or,[3,6]⟩),(⟨.or,[0,2]⟩,⟨.not,[6]⟩,⟨.and,[0,0]⟩,⟨.and,[1,4]⟩),(⟨.and,[0,3]⟩,⟨.not,[6]⟩,⟨.and,[0,0]⟩,⟨.or,[2,4]⟩),(⟨.or,[0,3]⟩,⟨.not,[6]⟩,⟨.and,[1,2]⟩,⟨.and,[4,6]⟩),(⟨.and,[0,4]⟩,⟨.not,[6]⟩,⟨.and,[0,0]⟩,⟨.or,[1,3]⟩),(⟨.or,[0,4]⟩,⟨.not,[6]⟩,⟨.and,[1,2]⟩,⟨.and,[3,6]⟩),(⟨.and,[1,2]⟩,⟨.not,[6]⟩,⟨.and,[0,0]⟩,⟨.or,[3,4]⟩),(⟨.or,[1,2]⟩,⟨.not,[6]⟩,⟨.and,[0,3]⟩,⟨.and,[4,6]⟩),(⟨.and,[1,3]⟩,⟨.not,[6]⟩,⟨.and,[0,4]⟩,⟨.or,[2,6]⟩),(⟨.or,[1,3]⟩,⟨.not,[6]⟩,⟨.and,[0,0]⟩,⟨.and,[0,4]⟩),(⟨.and,[1,4]⟩,⟨.not,[6]⟩,⟨.and,[0,0]⟩,⟨.or,[0,2]⟩),(⟨.or,[1,4]⟩,⟨.not,[6]⟩,⟨.and,[0,2]⟩,⟨.and,[3,6]⟩),(⟨.and,[2,3]⟩,⟨.not,[6]⟩,⟨.and,[0,0]⟩,⟨.or,[0,1]⟩),(⟨.or,[2,3]⟩,⟨.not,[6]⟩,⟨.and,[0,1]⟩,⟨.and,[4,6]⟩),(⟨.and,[2,4]⟩,⟨.not,[6]⟩,⟨.and,[0,3]⟩,⟨.or,[1,6]⟩),(⟨.or,[2,4]⟩,⟨.not,[6]⟩,⟨.and,[0,0]⟩,⟨.and,[0,3]⟩),(⟨.and,[3,4]⟩,⟨.not,[6]⟩,⟨.and,[1,2]⟩,⟨.or,[0,6]⟩),(⟨.or,[3,4]⟩,⟨.not,[6]⟩,⟨.and,[0,0]⟩,⟨.and,[1,2]⟩)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked : ∀ e∈members, valid e := by
  intro e mem
  simp only [members,List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold valid Mono <;> decide +kernel

theorem twoSignals (s : List Bool) (x y v w : Bool) (upd : v=true → w=true) :
    RelOn (fun i=>i≠s.length) ((s++[x])++[v]) ((s++[y])++[w]) := by
  intro i hi
  simp only [snoc_signal,List.length_append,List.length_singleton]
  split
  · exact upd
  · simp [if_neg hi]
theorem twoEval (g h : Gate) (post : List Gate) (x : List Bool) (out : Nat) :
    (Circuit.mk (g::h::post) out).eval x=signal (W post ((x++[atGate g x])++[value g h x])) out := by
  rfl
theorem physical (e : Block) (he : e∈members) (post : List Gate) (out : Nat)
    (after : ∀ g∈post,Mono g) (skip : ∀ g∈post,6∉g.inputs) (obs : out≠6)
    (src : ∀ x : Fin 6→Bool,(Circuit.mk (firstOld e::secondOld e::post) out).eval (List.ofFn x)=target x) :
    ∃ D : Circuit, Monotone2 D ∧ D.size=(Circuit.mk (firstOld e::secondOld e::post) out).size ∧
      ∀ x : Fin 6→Bool,D.eval (List.ofFn x)=target x := by
  obtain ⟨m,n,inter⟩ := checked e he
  refine ⟨⟨firstNew e::secondNew e::post,out⟩,?_,rfl,?_⟩
  · intro g hg
    change g∈firstNew e::secondNew e::post at hg
    have hg' : Mono g := by
      rcases List.mem_cons.mp hg with rfl|hs
      · exact m
      rcases List.mem_cons.mp hs with rfl|hs
      · exact n
      exact after g hs
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using (show (g.op=.and ∨ g.op=.or) ∧ g.inputs.length≤2 from hg')
  · intro x
    rw [twoEval]
    have orig:=src x
    rw [twoEval] at orig
    let s:=List.ofFn x
    let K := fun i : Nat => i≠s.length
    have obs' : K out := by simpa [K,s] using obs
    have read : ∀ g∈post,∀ i∈g.inputs,K i := by
      intro g hg i hin eq
      have h : i=6 := by simpa [s] using eq
      exact skip g hg (h ▸ hin)
    cases truth : target x with
    | true =>
      have rel := twoSignals s (atGate (firstOld e) s) (atGate (firstNew e) s) _ _ ((inter x).1 truth)
      have next := flowOn K post _ _ after read (by simp) rel
      exact next out obs' (orig.trans truth)
    | false =>
      have rel := twoSignals s (atGate (firstNew e) s) (atGate (firstOld e) s) _ _ ((inter x).2 truth)
      have next := flowOn K post _ _ after read (by simp) rel
      apply Bool.eq_false_iff.mpr
      intro yes
      have actual:=next out obs' yes
      rw [orig,truth] at actual
      contradiction
end Interp49179
