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
def minMask : Fin 12 → Nat := ![7, 11, 13, 14, 22, 25, 28, 35, 38, 41, 53, 58]
def maxMask : Fin 12 → Nat := ![6, 9, 19, 21, 26, 37, 42, 44, 49, 50, 52, 56]

abbrev Board := Fin 6 → Bool
def row (m : Nat) : Board := fun i=>Nat.testBit m i.val
def Below (x y : Board) := ∀ i, x i=true → y i=true
instance (x y : Board) : Decidable (Below x y) := by unfold Below; infer_instance
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem rowsCover : (∀ x : Board, target x=true → ∃ j : Fin 12, Below (row (minMask j)) x) ∧
  (∀ x : Board,target x=false → ∃ j : Fin 12, Below x (row (maxMask j))) := by decide +kernel

theorem rawRel {x y : Board} (le : Below x y) : Rel (List.ofFn x) (List.ofFn y) := by
  intro i
  by_cases hi : i<6
  · interval_cases i <;> first | exact le 0 | exact le 1 | exact le 2 | exact le 3 | exact le 4 | exact le 5
  · simp [signal,List.getD_eq_getElem?_getD,List.getElem?_eq_none,hi]
def tape (pre : List Gate) (x : Board) := W pre (List.ofFn x)
theorem tapeRel {x y : Board} (le : Below x y) (pre : List Gate) (pos : ∀ g∈pre,Mono g) :
    Rel (tape pre x) (tape pre y) := flow pre _ _ pos (by simp) (rawRel le)


def Front (x : Board) := (∃ j,x=row (minMask j)) ∨ (∃ j,x=row (maxMask j))
set_option maxHeartbeats 0 in
theorem labels : (∀ j,target (row (minMask j))=true) ∧ (∀ j,target (row (maxMask j))=false) := by decide +kernel

theorem extend (c : Circuit) (mc : Monotone2 c)
    (test : ∀ x : Board,Front x → c.eval (List.ofFn x)=target x) :
    ∀ x : Board,c.eval (List.ofFn x)=target x := by
  have move {x y : Board} (le : Below x y) : c.eval (List.ofFn x)=true → c.eval (List.ofFn y)=true := by
    apply tapeRel le c.gates _ c.output
    intro g hg
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff,Mono] using mc g hg
  intro x
  cases h : target x with
  | true =>
    obtain ⟨j,le⟩:=rowsCover.1 x h
    exact move le ((test _ (Or.inl ⟨j,rfl⟩)).trans (labels.1 j))
  | false =>
    obtain ⟨j,le⟩:=rowsCover.2 x h
    apply Bool.eq_false_iff.mpr
    intro y
    have r:=move le y
    have v:=(test _ (Or.inr ⟨j,rfl⟩)).trans (labels.2 j)
    simp_all
theorem frontierReplace (K : Nat→Prop) (pre mid post : List Gate) (q h : Gate) (out : Nat)
    (src : ∀ x : Fin 6→Bool,(Circuit.mk (pre++q::(mid++post)) out).eval (List.ofFn x)=target x)
    (before : ∀ g∈pre,Mono g) (during : ∀ g∈mid,Mono g) (after : ∀ g∈post,Mono g) (mh : Mono h)
    (read : ∀ g∈post,∀ i∈g.inputs,K i) (obs : K out) (inter : ∀ x : Board, Front x → let w:=W pre (List.ofFn x)
      Sensitive K mid w → (target x=true → atGate q w=true → atGate h w=true) ∧
                             (target x=false → atGate h w=true → atGate q w=true)) :
    let D := Circuit.mk (pre++h::(mid++post)) out
    Monotone2 D ∧ D.size=(Circuit.mk (pre++q::(mid++post)) out).size ∧
       ∀ x : Fin 6→Bool,D.eval (List.ofFn x)=target x := by
  have constructed : Monotone2 (Circuit.mk (pre++h::(mid++post)) out) := by
    intro g hg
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
  refine ⟨constructed,by simp [Circuit.size],?_⟩
  apply extend _ constructed
  intro x front
  rw [splitEval,wAppend]

  have orig:=src x
  rw [splitEval,wAppend] at orig
  let w:=W pre (List.ofFn x)
  cases truth : target x with
  | true =>
    have rel := sensitiveFlow K mid w (atGate q w) (atGate h w) during (fun active => (inter x front active).1 truth)
    have next := flowOn K post _ _ after read (by simp [wLength]) rel
    exact next out obs (orig.trans truth)
  | false =>
    have rel := sensitiveFlow K mid w (atGate h w) (atGate q w) during (fun active => (inter x front active).2 truth)
    have next := flowOn K post _ _ after read (by simp [wLength]) rel
    apply Bool.eq_false_iff.mpr
    intro yes
    have actual:=next out obs yes
    rw [orig,truth] at actual
    contradiction
end PEqualNP.Outside.L_meta_48506_aux.Raw
