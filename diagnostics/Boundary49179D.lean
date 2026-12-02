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

def board (r : Fin 64) (i : Fin 6) : Bool := r.val.testBit i.val
def negMax : List (Fin 64) := [7,11,21,26,28,35,37,38,41,42,44,49,50,52,56]
def posMin : List (Fin 64) := [13,14,19,22,25,39,43,53,58,60]
def Below (x y : Fin 6 → Bool) := ∀ i,x i=true → y i=true
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem capNeg : ∀ x : Fin 6→Bool,target x=false →
      ∃ r : Fin 64,r∈negMax ∧ Below x (board r) := by
  unfold Below
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem capPos : ∀ x : Fin 6→Bool,target x=true →
      ∃ r : Fin 64,r∈posMin ∧ Below (board r) x := by
  unfold Below
  decide +kernel

theorem rawOrder {x y : Fin 6→Bool} (h : Below x y) : Rel (List.ofFn x) (List.ofFn y) := by
  intro i hi
  by_cases idx : i<6
  · have a : i<(List.ofFn x).length := by simpa
    have b : i<(List.ofFn y).length := by simpa
    simp only [signal,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem a,Option.getD_some,List.getElem_ofFn] at hi
    simp only [signal,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem b,Option.getD_some,List.getElem_ofFn]
    exact h ⟨i,idx⟩ hi
  · have a : (List.ofFn x).length ≤ i := by simpa using Nat.le_of_not_gt idx
    unfold signal at hi
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none a] at hi
    contradiction

def GoodOutput (f : (Fin 6→Bool)→Bool) (sz : Nat) :=
  ∃ D : Circuit, Monotone2 D ∧ D.size=sz ∧ ∀ x : Fin 6→Bool,D.eval (List.ofFn x)=f x
theorem boundaryCross (pre post : List Gate) (a out : Nat)
    (before : ∀ g∈pre,Mono g) (after : ∀ g∈post,Mono g)
    (correct : ∀ x : Fin 6→Bool,(Circuit.mk (pre++⟨.not,[a]⟩::post) out).eval (List.ofFn x)=target x) :
    GoodOutput target (Circuit.mk (pre++⟨.not,[a]⟩::post) out).size ∨
      (∃ r : Fin 64,r∈negMax ∧ signal (W pre (List.ofFn (board r))) a=true) ∧
      (∃ r : Fin 64,r∈posMin ∧ signal (W pre (List.ofFn (board r))) a=false) := by
  classical
  by_cases n : ∃ r : Fin 64,r∈negMax ∧ signal (W pre (List.ofFn (board r))) a=true
  · by_cases p : ∃ r : Fin 64,r∈posMin ∧ signal (W pre (List.ofFn (board r))) a=false
    · exact Or.inr ⟨n,p⟩
    · left
      apply Exists.intro (Circuit.mk (pre++⟨.or,[]⟩::post) out)
      apply replace target pre post ⟨.not,[a]⟩ ⟨.or,[]⟩ out correct before after (by unfold Mono; decide)
      intro x
      constructor
      · intro positive flip
        obtain ⟨r,ir,le⟩ := capPos x positive
        have old : signal (W pre (List.ofFn (board r))) a=true := by
          cases h : signal (W pre (List.ofFn (board r))) a with
          | true => rfl
          | false => exact (p ⟨r,ir,h⟩).elim
        have next := flow pre _ _ before (by simp) (rawOrder le) a old
        change !(signal (W pre (List.ofFn x)) a) = true at flip
        rw [next] at flip
        contradiction
      · intro _ off
        change false=true at off
        contradiction
  · left
    apply Exists.intro (Circuit.mk (pre++⟨.and,[]⟩::post) out)
    apply replace target pre post ⟨.not,[a]⟩ ⟨.and,[]⟩ out correct before after (by unfold Mono; decide)
    intro x
    constructor
    · intro _ _; rfl
    · intro negative _
      obtain ⟨r,ir,le⟩ := capNeg x negative
      change !(signal (W pre (List.ofFn x)) a) = true
      cases h : signal (W pre (List.ofFn x)) a with
      | false => rfl
      | true =>
        have next := flow pre _ _ before (by simp) (rawOrder le) a h
        exact (n ⟨r,ir,next⟩).elim
end Interp49179
