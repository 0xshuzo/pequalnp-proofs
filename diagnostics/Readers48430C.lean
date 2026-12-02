import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_48430.Separator
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def positiveGate (g : Gate) := g.op = .and ∨ g.op = .or
def val (w : List Bool) (g : Gate) := g.op.eval (g.inputs.map (fun i => w.getD i false))
def step (w : List Bool) (g : Gate) := w ++ [val w g]
def below (u v : List Bool) := u.length = v.length ∧ ∀ i, u.getD i false ≤ v.getD i false

theorem snoc {u v : List Bool} (ord : below u v) {a b : Bool} (h : a ≤ b) :
    below (u ++ [a]) (v ++ [b]) := by
  obtain ⟨len, le⟩ := ord
  constructor
  · simp [len]
  · intro i
    by_cases hi : i < u.length
    · rw [List.getD_append _ _ _ _ hi, List.getD_append _ _ _ _ (len ▸ hi)]
      exact le i
    · have hv : v.length ≤ i := by omega
      rw [List.getD_append_right _ _ _ _ (by omega : u.length ≤ i),
          List.getD_append_right _ _ _ _ hv, len]
      cases (i - v.length) <;> simp_all

private theorem band {a b c d : Bool} (h : a ≤ b) (k : c ≤ d) : (a && c) ≤ (b && d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all
private theorem bor {a b c d : Bool} (h : a ≤ b) (k : c ≤ d) : (a || c) ≤ (b || d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

theorem gate_mono {u v : List Bool} (ord : below u v) {g : Gate} (hg : positiveGate g) :
    val u g ≤ val v g := by
  rcases g with ⟨o, ins⟩
  rcases hg with h | h
  · change o = .and at h
    subst o
    change (ins.map _).all id ≤ (ins.map _).all id
    induction ins with
    | nil => simp
    | cons i is ih => exact band (ord.2 i) ih
  · change o = .or at h
    subst o
    change (ins.map _).any id ≤ (ins.map _).any id
    induction ins with
    | nil => simp
    | cons i is ih => exact bor (ord.2 i) ih

theorem suffix_mono (gs : List Gate) (hp : ∀ g ∈ gs, positiveGate g) {u v : List Bool} (ord : below u v) :
    below (gs.foldl step u) (gs.foldl step v) := by
  induction gs generalizing u v with
  | nil => exact ord
  | cons g gs ih =>
    exact ih (fun t ht => hp t (by simp [ht]))
      (snoc ord (gate_mono ord (hp g (by simp))))

theorem clamp (K : Bool → Bool) (inc : Monotone K) (a b : Bool)
    (keep : K a = a → b = a) : K b = K a := by
  have mono := inc (show false ≤ true by decide)
  cases a <;> cases b <;> cases h : K false <;> cases k : K true <;> simp_all
  all_goals exact (show ¬(true ≤ false) by decide) mono

theorem replace {α : Type*} (input : α → List Bool) (F : α → Bool)
    (pre tail : List Gate) (o : ℕ) (a b : Gate)
    (hp : ∀ g ∈ tail, positiveGate g)
    (fit : ∀ x, (Circuit.mk (pre ++ a :: tail) o).eval (input x) = F x)
    (separates : ∀ x, let w := pre.foldl step (input x)
      F x = val w a → val w b = val w a) :
    ∀ x, (Circuit.mk (pre ++ b :: tail) o).eval (input x) = F x := by
  intro x
  let w := pre.foldl step (input x)
  let K (z : Bool) := (tail.foldl step (w ++ [z])).getD o false
  have inc : Monotone K := by
    intro v v' hv
    exact (suffix_mono tail hp (snoc (u := w) (v := w) ⟨rfl, fun _ => le_rfl⟩ hv)).2 o
  have eqn (g : Gate) : (Circuit.mk (pre ++ g :: tail) o).eval (input x) = K (val w g) := by
    change ((pre ++ g :: tail).foldl step (input x)).getD o false = _
    rw [List.foldl_append]
    rfl
  rw [eqn b]
  have ha := (eqn a).symm.trans (fit x)
  exact (clamp K inc _ _ (fun h => separates x (ha.symm.trans h))).trans ha

def target (x : Fin 6 → Bool) := Nat.testBit (4276808392 * 2 ^ 32 + 4005619712)
  (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
def header (o : Bool) (i j : ℕ) : Gate := ⟨if o then .or else .and, [i,j]⟩
def invert : Gate := ⟨.not,[6]⟩
abbrev Rule := Bool × ℕ × ℕ × Bool × ℕ × ℕ
def rules : List Rule := [(false,0,3,true,1,4),
  (false,0,5,true,1,3),
  (false,1,2,true,3,5),
  (false,1,3,true,0,2),
  (false,2,3,true,0,1),
  (false,3,4,true,0,1),
  (true,0,1,false,2,3),
  (true,0,2,false,1,3),
  (true,1,3,false,0,5),
  (true,1,4,false,0,3),
  (true,1,5,false,0,3),
  (true,3,5,false,1,2)]

def firstGate (r : Rule) := header r.1 r.2.1 r.2.2.1
def substituteGate (r : Rule) := header r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem geometry : ∀ a : Fin rules.length, ∀ x : Fin 6 → Bool,
    let w := step (List.ofFn x) (firstGate rules[a])
    target x = val w invert → val w (substituteGate rules[a]) = val w invert := by decide +kernel

theorem headerReplacement (a : Fin rules.length) (tail : List Gate) (o : ℕ)
    (pos : ∀ g ∈ tail, positiveGate g)
    (fits : ∀ x, (Circuit.mk (firstGate rules[a] :: invert :: tail) o).eval (List.ofFn x) = target x) :
    ∀ x, (Circuit.mk (firstGate rules[a] :: substituteGate rules[a] :: tail) o).eval (List.ofFn x) = target x :=
  replace List.ofFn target [firstGate rules[a]] tail o invert (substituteGate rules[a]) pos fits (geometry a)

theorem prefix_len (p : List Gate) (v : List Bool) :
    (p.foldl step v).length = v.length + p.length := by
  induction p generalizing v with
  | nil => simp
  | cons a p ih =>
    simp only [List.foldl_cons, List.length_cons, ih]
    simp [step] <;> omega

theorem prefix_read (p : List Gate) (v : List Bool) (i : ℕ) (hi : i < v.length) :
    (p.foldl step v).getD i false = v.getD i false := by
  induction p generalizing v with
  | nil => rfl
  | cons a p ih =>
    rw [List.foldl_cons, ih _ (by simpa [step] using (show i < v.length + 1 by omega))]
    exact List.getD_append _ _ _ _ hi

theorem geometryRaw : ∀ a : Fin rules.length, ∀ x : Fin 6 → Bool,
    target x = !(val (List.ofFn x) (firstGate rules[a])) →
    val (List.ofFn x) (substituteGate rules[a]) = !(val (List.ofFn x) (firstGate rules[a])) := by
  decide +kernel

theorem header_ports : ∀ a : Fin rules.length,
    (∀ i ∈ (firstGate rules[a]).inputs, i < 6) ∧
    (∀ i ∈ (substituteGate rules[a]).inputs, i < 6) := by decide +kernel

theorem raw_read (p : List Gate) (g : Gate) (x : Fin 6 → Bool)
    (hr : ∀ i ∈ g.inputs, i < 6) :
    val (p.foldl step (List.ofFn x)) g = val (List.ofFn x) g := by
  unfold val
  congr 1
  apply List.map_congr_left
  intro i hi
  exact prefix_read p _ i (by simpa using hr i hi)

theorem inverter_value (p q : List Gate) (g : Gate) (x : Fin 6 → Bool) :
    let u := (p ++ g :: q).foldl step (List.ofFn x)
    val u ⟨.not,[6 + p.length]⟩ = !(val (p.foldl step (List.ofFn x)) g) := by
  let v := p.foldl step (List.ofFn x)
  have hv : v.length = 6 + p.length := by simp [v, prefix_len]
  change (!(((p ++ g :: q).foldl step (List.ofFn x)).getD (6 + p.length) false)) = !(val v g)
  rw [List.foldl_append]
  change (!((q.foldl step (step v g)).getD (6 + p.length) false)) = _
  rw [prefix_read _ _ _ (by simp [step,hv]), ← hv]
  simp [step,List.getD_eq_getElem?_getD]

theorem anyPosition (a : Fin rules.length) (p q s : List Gate) (o : ℕ)
    (positive : ∀ g ∈ s, positiveGate g)
    (fit : ∀ x, (Circuit.mk ((p ++ firstGate rules[a] :: q) ++ ⟨.not,[6+p.length]⟩ :: s) o).eval
      (List.ofFn x) = target x) :
    ∀ x, (Circuit.mk ((p ++ firstGate rules[a] :: q) ++ substituteGate rules[a] :: s) o).eval
      (List.ofFn x) = target x := by
  apply replace _ _ _ _ _ _ _ positive fit
  intro x
  dsimp only
  rw [inverter_value, raw_read p _ x (header_ports a).1,
      raw_read _ _ x (header_ports a).2]
  exact geometryRaw a x

end PEqualNP.Outside.L_meta_48430.Separator

namespace PEqualNP.Outside.L_meta_48430.Interpolation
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
def target (x : Fin 6→Bool) := Nat.testBit (4276808392 * 2^32 + 4005619712) (∑ i : Fin 6, if x i then 2^(i:Nat) else 0)
def placements : List (Gate×Gate) := [(⟨.and,[0,3]⟩,⟨.or,[1,4]⟩),(⟨.and,[0,5]⟩,⟨.or,[1,3]⟩),(⟨.and,[1,2]⟩,⟨.or,[3,5]⟩),(⟨.and,[1,3]⟩,⟨.or,[0,2]⟩),(⟨.and,[2,3]⟩,⟨.or,[0,1]⟩),(⟨.and,[3,4]⟩,⟨.or,[0,1]⟩),(⟨.or,[0,1]⟩,⟨.and,[2,3]⟩),(⟨.or,[0,2]⟩,⟨.and,[1,3]⟩),(⟨.or,[1,3]⟩,⟨.and,[0,5]⟩),(⟨.or,[1,4]⟩,⟨.and,[0,3]⟩),(⟨.or,[1,5]⟩,⟨.and,[0,3]⟩),(⟨.or,[3,5]⟩,⟨.and,[1,2]⟩)]
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem exactChecks : ∀ e∈placements, Condition target [e.1] ⟨.not,[6]⟩ e.2 ∧ Mono e.1 ∧ Mono e.2 := by
  intro e member
  simp only [placements,List.mem_cons,List.mem_nil_iff,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold Condition Mono <;> decide +kernel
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

abbrev Family := Nat × Gate × List (Bool × Nat)
def families : List Family := [(0,⟨.and,[4,3]⟩,[(false,0),(true,1),(true,2)]),
(0,⟨.or,[4,1]⟩,[(false,3),(false,5),(true,0)]),
(1,⟨.and,[3,0]⟩,[(false,1),(true,4),(true,5)]),
(1,⟨.and,[3,2]⟩,[(false,1),(true,0)]),
(1,⟨.and,[5,0]⟩,[(false,1),(true,3)]),
(1,⟨.or,[2,0]⟩,[(false,3),(false,5),(true,1)]),
(1,⟨.or,[5,3]⟩,[(false,0),(false,2),(true,1)]),
(2,⟨.and,[3,1]⟩,[(false,2),(true,0)]),
(2,⟨.or,[1,0]⟩,[(false,3),(true,2)]),
(2,⟨.or,[5,3]⟩,[(false,1),(true,2)]),
(3,⟨.and,[2,1]⟩,[(false,3),(true,0),(true,5)]),
(3,⟨.and,[5,0]⟩,[(false,3),(true,1),(true,2)]),
(3,⟨.or,[1,0]⟩,[(false,2),(false,4),(true,3)]),
(3,⟨.or,[2,0]⟩,[(false,1),(true,3)]),
(3,⟨.or,[4,1]⟩,[(false,0),(true,3)]),
(4,⟨.and,[2,1]⟩,[(false,4),(true,0)]),
(4,⟨.and,[3,0]⟩,[(false,4),(true,1)]),
(4,⟨.or,[1,0]⟩,[(false,3),(true,4)]),
(4,⟨.or,[5,3]⟩,[(false,0),(true,4)]),
(5,⟨.and,[2,1]⟩,[(false,5),(true,3)]),
(5,⟨.and,[3,0]⟩,[(false,5),(true,1)]),
(5,⟨.or,[3,1]⟩,[(false,0),(true,5)])]
def qInv (r : Family) : Gate := ⟨.not,[r.1]⟩
def qSub (r : Family) := r.2.1
def permitted (z : Nat) (r : Family) (g : Gate) :=
  ∃ e∈r.2.2, g.op=(if e.1 then GateOp.or else GateOp.and) ∧
     (g.inputs=[z,e.2] ∨ g.inputs=[e.2,z])
def bad (f old newBit : Bool) := f=old ∧ newBit≠old
def validFamily (r : Family) := Mono (qSub r) ∧ (∀ j∈(qSub r).inputs,j<6) ∧ r.1<6 ∧
  ∀ x : Fin 6→Bool, let w := List.ofFn x
    bad (target x) (atGate (qInv r) w) (atGate (qSub r) w) →
       ∀ e∈r.2.2, e.2<6 ∧ signal w e.2=e.1
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem finiteFamilies : ∀ i : Fin families.length,validFamily families[i] := by
  unfold validFamily bad Mono
  decide +kernel

theorem absorbedStep (z : Nat) (raw l r : List Bool) (g : Gate) (fam : Family)
    (lo : ∀ j,j<6 → signal l j=signal raw j) (hi : ∀ j,j<6 → signal r j=signal raw j)
    (eqs : ∀ j,j≠z → signal l j=signal r j)
    (read : z∈g.inputs → permitted z fam g)
    (pins : ∀ e∈fam.2.2,e.2<6 ∧ signal raw e.2=e.1) : atGate g l=atGate g r := by
  by_cases hz : z∈g.inputs
  · obtain ⟨⟨p,j⟩,hp,op,pair⟩:=read hz
    obtain ⟨hj,hpval⟩:=pins _ hp
    have lj : signal l j=p := (lo j hj).trans hpval
    have rj : signal r j=p := (hi j hj).trans hpval
    rcases pair with pair|pair <;> cases p <;> simp_all [atGate,GateOp.eval]
  · unfold atGate
    congr 1
    apply List.map_congr_left
    intro j hj
    exact eqs j (by rintro rfl; exact hz hj)

theorem absorbedTape (z : Nat) (raw : List Bool) (fam : Family) (gs : List Gate) (l r : List Bool)
    (base : 6≤l.length) (len : l.length=r.length)
    (lo : ∀ j,j<6 → signal l j=signal raw j) (hi : ∀ j,j<6 → signal r j=signal raw j)
    (eqs : ∀ j,j≠z → signal l j=signal r j)
    (read : ∀ g∈gs,z∈g.inputs → permitted z fam g)
    (pins : ∀ e∈fam.2.2,e.2<6 ∧ signal raw e.2=e.1) :
    ∀ j,j≠z → signal (W gs l) j=signal (W gs r) j := by
  induction gs generalizing l r with
  | nil => exact eqs
  | cons g gs ih =>
    change ∀ j,j≠z → signal (W gs (l++[atGate g l])) j=signal (W gs (r++[atGate g r])) j
    have gate := absorbedStep z raw l r g fam lo hi eqs (read _ (by simp)) pins
    apply ih _ _ (by simp; omega) (by simp [len])
    · intro j hj; rw [snoc_signal,if_neg (by omega : j≠l.length)]; exact lo j hj
    · intro j hj; rw [snoc_signal,if_neg (by omega : j≠r.length)]; exact hi j hj
    · intro j hj
      rw [snoc_signal,snoc_signal,←len]
      split <;> first | exact gate | exact eqs j hj
    · intro h hh; exact read h (by simp [hh])

theorem manyReaders (i : Fin families.length) (pre post : List Gate) (out : Nat)
    (before : ∀ g∈pre,Mono g) (after : ∀ g∈post,Mono g) (obs : out≠6+pre.length)
    (read : ∀ g∈post,6+pre.length∈g.inputs → permitted (6+pre.length) families[i] g)
    (src : ∀ x : Fin 6→Bool,(Circuit.mk (pre++qInv families[i]::post) out).eval (List.ofFn x)=target x) :
    ∃ D : Circuit, Monotone2 D ∧ D.size=(Circuit.mk (pre++qInv families[i]::post) out).size ∧
      ∀ x : Fin 6→Bool,D.eval (List.ofFn x)=target x := by
  let fam:=families[i]
  let z:=6+pre.length
  obtain ⟨mh,hsub,hin,check⟩:=finiteFamilies i
  have K : LateCondition (fun j=>j≠z) target pre post (qInv fam) (qSub fam) := by
    intro x
    let raw := List.ofFn x
    let w := W pre raw
    have len : w.length=z := by simp [w,wLength,raw,z]
    have rawRead (j : Nat) (hj : j<6) : signal w j=signal raw j :=
      Separator.prefix_read pre _ j (by simpa [raw] using hj)
    have old : atGate (qInv fam) w=atGate (qInv fam) raw :=
      Separator.raw_read pre _ x (by
        intro j hj
        have h : j=fam.1 := by simpa [qInv] using hj
        exact h.symm ▸ hin)
    have newBit : atGate (qSub fam) w=atGate (qSub fam) raw := Separator.raw_read pre _ x hsub
    change Sensitive (fun j=>j≠z) post w →
      (target x=true → atGate (qInv fam) w=true → atGate (qSub fam) w=true) ∧
      (target x=false → atGate (qSub fam) w=true → atGate (qInv fam) w=true)
    intro sen
    by_cases h : bad (target x) (atGate (qInv fam) w) (atGate (qSub fam) w)
    · have hraw : bad (target x) (atGate (qInv fam) raw) (atGate (qSub fam) raw) := by rwa [←old,←newBit]
      have pin := check x hraw
      obtain ⟨j,hj,hne⟩:=sen
      apply False.elim
      apply hne
      apply absorbedTape z raw fam post (w++[false]) (w++[true])
      · simp [len,z]; omega
      · simp
      · intro k hk; rw [snoc_signal,if_neg (by unfold z at len; omega : k≠w.length)]; exact rawRead k hk
      · intro k hk; rw [snoc_signal,if_neg (by unfold z at len; omega : k≠w.length)]; exact rawRead k hk
      · intro k hk; simp only [snoc_signal,len,if_neg hk]
      · exact read
      · exact pin
      · exact hj
    · change (target x=true → atGate (qInv fam) w=true → atGate (qSub fam) w=true) ∧
          (target x=false → atGate (qSub fam) w=true → atGate (qInv fam) w=true)
      unfold bad at h
      cases a : target x <;> cases b : atGate (qInv fam) w <;> cases c : atGate (qSub fam) w <;> simp_all
  refine ⟨Circuit.mk (pre++qSub fam::post) out, ?_⟩
  simpa only [List.append_nil] using (delayedReplace (fun j=>j≠z) target pre post [] (qInv fam) (qSub fam) out
    (by simpa using src) before after (by simp) mh (by simp) obs K)
end PEqualNP.Outside.L_meta_48430.Interpolation
