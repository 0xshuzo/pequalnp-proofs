import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_8526_aux.Guard
open PEqualNP.AndCount
private theorem sideTrue_congr {n k : ℕ} (U B : Finset (Fin n)) (F : Finset (Fin k)) (i : Fin k)
    (val val' : Fin k → Bool) (h : ∀ j : Fin k, j < i → val j = val' j) :
    AndCountCircuit.sideTrue U B F i val = AndCountCircuit.sideTrue U B F i val' := by
  unfold AndCountCircuit.sideTrue
  rw [decide_eq_decide]
  constructor
  · rintro (h1 | ⟨j, hj, hlt, hv⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨j, hj, hlt, by rw [← h j hlt]; exact hv⟩
  · rintro (h1 | ⟨j, hj, hlt, hv⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨j, hj, hlt, by rw [h j hlt]; exact hv⟩

private theorem fuel_indep {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) :
    ∀ (d d' : ℕ) (i : Fin C.size), i.val < d → i.val < d' →
      C.gateValFuel U d i = C.gateValFuel U d' i := by
  intro d
  induction d with
  | zero =>
    intro d' i h
    exact absurd h (Nat.not_lt_zero _)
  | succ e ih =>
    intro d' i h h'
    cases d' with
    | zero => exact absurd h' (Nat.not_lt_zero _)
    | succ e' =>
      have key : ∀ j : Fin C.size, j < i → C.gateValFuel U e j = C.gateValFuel U e' j := by
        intro j hj
        have hji : j.val < i.val := hj
        exact ih e' j (by omega) (by omega)
      show (AndCountCircuit.sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateValFuel U e) &&
          AndCountCircuit.sideTrue U (C.rightVars i) (C.rightGates i) i (C.gateValFuel U e)) =
        (AndCountCircuit.sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateValFuel U e') &&
          AndCountCircuit.sideTrue U (C.rightVars i) (C.rightGates i) i (C.gateValFuel U e'))
      rw [sideTrue_congr U (C.leftVars i) (C.leftGates i) i _ _ key,
        sideTrue_congr U (C.rightVars i) (C.rightGates i) i _ _ key]

private theorem gateVal_eq {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) (i : Fin C.size) :
    C.gateVal U i =
      (AndCountCircuit.sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateVal U) &&
        AndCountCircuit.sideTrue U (C.rightVars i) (C.rightGates i) i (C.gateVal U)) := by
  have hi : i.val < C.size := i.2
  obtain ⟨e, he⟩ : ∃ e, C.size = e + 1 := ⟨C.size - 1, by omega⟩
  have key : ∀ j : Fin C.size, j < i → C.gateValFuel U e j = C.gateVal U j := by
    intro j hj
    have hji : j.val < i.val := hj
    exact fuel_indep C U e C.size j (by omega) j.2
  have h1 : C.gateVal U i = C.gateValFuel U (e + 1) i :=
    fuel_indep C U C.size (e + 1) i i.2 (by omega)
  rw [h1]
  show (AndCountCircuit.sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateValFuel U e) &&
      AndCountCircuit.sideTrue U (C.rightVars i) (C.rightGates i) i (C.gateValFuel U e)) = _
  rw [sideTrue_congr U (C.leftVars i) (C.leftGates i) i _ _ key,
    sideTrue_congr U (C.rightVars i) (C.rightGates i) i _ _ key]

private def signal {n k : ℕ} (U A : Finset (Fin n)) (P : Finset (Fin k))
    (val : Fin k → Bool) : Prop :=
  (∃ v ∈ A, v ∈ U) ∨ ∃ j ∈ P, val j = true

private theorem gate_spec {n : ℕ} (C : AndCountCircuit n) (hw : C.WellFormed)
    (U : Finset (Fin n)) (i : Fin C.size) :
    C.gateVal U i = true ↔ signal U (C.leftVars i) (C.leftGates i) (C.gateVal U) ∧
      signal U (C.rightVars i) (C.rightGates i) (C.gateVal U) := by
  rw [gateVal_eq, Bool.and_eq_true]
  simp only [signal, AndCountCircuit.sideTrue, decide_eq_true_eq]
  constructor
  · rintro ⟨hl, hr⟩
    refine ⟨?_, ?_⟩
    · rcases hl with h | ⟨j, hj, _, hv⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, hj, hv⟩
    · rcases hr with h | ⟨j, hj, _, hv⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, hj, hv⟩
  · rintro ⟨hl, hr⟩
    refine ⟨?_, ?_⟩
    · rcases hl with h | ⟨j, hj, hv⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, hj, (hw i).1 j hj, hv⟩
    · rcases hr with h | ⟨j, hj, hv⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, hj, (hw i).2 j hj, hv⟩

private theorem gateValFuel_mono {n : ℕ} (C : AndCountCircuit n) {U W : Finset (Fin n)}
    (hUW : U ⊆ W) :
    ∀ (d : ℕ) (i : Fin C.size), C.gateValFuel U d i = true → C.gateValFuel W d i = true := by
  intro d
  induction d with
  | zero => intro i h; cases h
  | succ d ih =>
    intro i h
    simp only [AndCountCircuit.gateValFuel, AndCountCircuit.sideTrue, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    refine ⟨?_, ?_⟩
    · rcases h.1 with ⟨v, hv, hu⟩ | ⟨j, hj, hlt, hval⟩
      · exact Or.inl ⟨v, hv, hUW hu⟩
      · exact Or.inr ⟨j, hj, hlt, ih j hval⟩
    · rcases h.2 with ⟨v, hv, hu⟩ | ⟨j, hj, hlt, hval⟩
      · exact Or.inl ⟨v, hv, hUW hu⟩
      · exact Or.inr ⟨j, hj, hlt, ih j hval⟩

private theorem gateVal_mono {n : ℕ} (C : AndCountCircuit n) {U W : Finset (Fin n)}
    (hUW : U ⊆ W) (i : Fin C.size) (h : C.gateVal U i = true) : C.gateVal W i = true :=
  gateValFuel_mono C hUW C.size i h

abbrev V := Fin 42
abbrev rel (a b : V) : Prop := a.val < 21 ∧ 21 ≤ b.val ∧ (b.val+21-a.val)%21 ∈ ([0,5,7,17,20]:List ℕ)
def G : SimpleGraph V := SimpleGraph.fromRel rel
def free (U:Finset V) := ∀a∈U,∀b∈U,¬G.Adj a b
def Safe (C:AndCountCircuit 42) (i:Fin C.size) := ∀U:Finset V,free U → C.gateVal U i=false
def refs (C:AndCountCircuit 42) (i:Fin C.size) (s:Bool) := if s then C.leftGates i else C.rightGates i
def vars (C:AndCountCircuit 42) (i:Fin C.size) (s:Bool) := if s then C.leftVars i else C.rightVars i
def arm (C:AndCountCircuit 42) (i:Fin C.size) (s:Bool) (U:Finset V) :=
  signal U (vars C i s) (refs C i s) (C.gateVal U)
theorem armBoth (C:AndCountCircuit 42) (wf:C.WellFormed) (i:Fin C.size) (s:Bool) (U:Finset V) :
 C.gateVal U i=true ↔ arm C i s U ∧ arm C i (!s) U := by
 cases s <;> simpa only [arm,refs,vars,Bool.false_eq_true,ite_false,ite_true,Bool.not_false,Bool.not_true,
  and_comm] using gate_spec C wf U i
theorem armMono (C:AndCountCircuit 42) (i:Fin C.size) (s:Bool) (U W:Finset V) (sub:U⊆W) :
 arm C i s U → arm C i s W := by
 rintro (⟨v,hv,vu⟩|⟨j,hj,on⟩)
 · exact Or.inl ⟨v,hv,sub vu⟩
 · exact Or.inr ⟨j,hj,gateVal_mono C sub j on⟩
theorem cross (C:AndCountCircuit 42) (wf:C.WellFormed) (i:Fin C.size) (safe:Safe C i)
 (s:Bool) {U W:Finset V} (u:free U) (w:free W) (left:arm C i s U) (right:arm C i (!s) W) :
 ∃a∈U,∃b∈W,G.Adj a b := by
 classical
 by_contra! no
 have cold : free (U∪W) := by
   intro a ha b hb
   rcases Finset.mem_union.mp ha with ha|ha <;> rcases Finset.mem_union.mp hb with hb|hb
   · exact u a ha b hb
   · exact no a ha b hb
   · exact fun e=>no b hb a ha e.symm
   · exact w a ha b hb
 have on := (armBoth C wf i s (U∪W)).2 ⟨armMono C i s U _ Finset.subset_union_left left,
   armMono C i (!s) W _ Finset.subset_union_right right⟩
 rw [safe _ cold] at on
 contradiction
theorem outputSafe (C:AndCountCircuit 42) (hc:C.Computes G) (i:Fin C.size) (oi:i∈C.outGates) : Safe C i := by
 intro U neg
 apply Bool.eq_false_iff.mpr
 intro hi
 have hit:C.eval U=true := by
   simp only [AndCountCircuit.eval,decide_eq_true_eq]
   exact Or.inr ⟨i,oi,hi⟩
 obtain ⟨a,ha,b,hb,edge⟩:=(hc U).1 hit
 exact neg a ha b hb edge
theorem firstSafe (C:AndCountCircuit 42) (hc:C.Computes G) (empty:C.outVars=∅)
    (a b:V) (e:G.Adj a b) :
 ∃i:Fin C.size, Safe C i ∧ C.gateVal {a,b} i=true ∧
   ∀ (j : Fin C.size), (j < i) → C.gateVal {a,b} j=true → ¬Safe C j := by
 classical
 have acc: C.eval {a,b}=true := (hc _).2 ⟨a,by simp,b,by simp,e⟩
 simp only [AndCountCircuit.eval,decide_eq_true_eq,empty,Finset.notMem_empty,false_and,exists_false,false_or] at acc
 obtain ⟨o,ho,on⟩:=acc
 let T := Finset.univ.filter fun i:Fin C.size=>Safe C i ∧ C.gateVal {a,b} i=true
 have nt:T.Nonempty:=⟨o,Finset.mem_filter.mpr ⟨Finset.mem_univ _,outputSafe C hc o ho,on⟩⟩
 let i:=T.min' nt
 obtain ⟨si,ti⟩:=(Finset.mem_filter.mp (Finset.min'_mem T nt)).2
 refine ⟨i,si,ti,?_⟩
 intro j lt on sj
 have h:i≤j:=Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,sj,on⟩)
 exact (not_le_of_gt lt) h

def color (v:V) : Bool := decide (v.val<21)
def adj (a b:V) := rel a b ∨ rel b a
lemma adjIff (a b:V) : G.Adj a b ↔ adj a b := by
 rw [G,SimpleGraph.fromRel_adj]
 refine and_iff_right_of_imp ?_
 rintro (h|h) rfl <;> omega
lemma colNe {a b:V} (h:adj a b) : color a≠color b := by
 rcases h with h|h
 · simp [color,h.1,not_lt_of_ge h.2.1]
 · simp [color,h.1,not_lt_of_ge h.2.1]
instance : DecidableRel adj := fun a b => by unfold adj rel; infer_instance
def common8528 (a b:V) : Finset V := Finset.univ.filter fun v=>adj v a ∧ adj v b
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 14000 in
theorem cFour : ∀ a b:V, a≠b → (common8528 a b).card≤1 := by decide +kernel
lemma pairFree {a b:V} (na:¬adj a b) : free {a,b} := by
 rintro u hu v hv e
 simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
 rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
 · exact G.loopless.irrefl _ e
 · exact na ((adjIff _ _).1 e)
 · exact na ((adjIff _ _).1 e.symm)
 · exact G.loopless.irrefl _ e
lemma singleFree (v:V) : free {v} := by
 intro a ha b hb e
 obtain rfl:=Finset.mem_singleton.mp ha
 obtain rfl:=Finset.mem_singleton.mp hb
 exact G.loopless.irrefl _ e

noncomputable def rawOpposite (C:AndCountCircuit 42) (j:Fin C.size) : Finset V :=
 open Classical in (Finset.univ:Finset (Fin C.size × Bool)).biUnion fun t=>
   if Safe C t.1 ∧ j∈refs C t.1 t.2 then vars C t.1 (!t.2) else ∅

theorem rawGuard (C:AndCountCircuit 42) (wf:C.WellFormed) {j:Fin C.size} {v:V}
 (hv:v∈rawOpposite C j) {U:Finset V} (bad:free U) (on:C.gateVal U j=true) :
 ∃u∈U,adj v u := by
 classical
 obtain ⟨⟨i,s⟩,_,mem⟩:=Finset.mem_biUnion.mp hv
 split at mem
 next hc =>
  have left : arm C i s U := Or.inr ⟨j,hc.2,on⟩
  have right : arm C i (!s) {v} := Or.inl ⟨v,mem,Finset.mem_singleton_self _⟩
  obtain ⟨u,hu,t,ht,e⟩:=cross C wf i hc.1 s bad (singleFree v) left right
  obtain rfl:=Finset.mem_singleton.mp ht
  exact ⟨u,hu,(adjIff _ _).mp e.symm⟩
 next => simp at mem

theorem twoFaults (C:AndCountCircuit 42) (wf:C.WellFormed) (j:Fin C.size)
  (a b c d:V) (nac:a≠c) (nbd:b≠d) (ca:color a=true) (cb:color b=false)
  (cc:color c=true) (cd:color d=false) (ab:¬adj a b) (de:¬adj c d)
  (one:C.gateVal {a,b} j=true) (two:C.gateVal {c,d} j=true) :
  rawOpposite C j ⊆ common8528 a c ∪ common8528 b d := by
  intro v hv
  have fst:=rawGuard C wf hv (pairFree ab) one
  have snd:=rawGuard C wf hv (pairFree de) two
  have unpack {x y:V} (H:∃u∈({x,y}:Finset V),adj v u) : adj v x ∨ adj v y := by
    obtain ⟨u,hu,edge⟩:=H
    rcases Finset.mem_insert.mp hu with rfl|r
    · exact Or.inl edge
    · obtain rfl:=Finset.mem_singleton.mp r
      exact Or.inr edge
  replace fst:=unpack fst
  replace snd:=unpack snd
  have same : ∀{x y:V},adj v x → adj v y → color x=color y := by
    intro x y hx hy
    exact (Bool.eq_not_of_ne (colNe hx).symm).trans (Bool.eq_not_of_ne (colNe hy).symm).symm
  rcases fst with h|h <;> rcases snd with k|k
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,k⟩)
  · have z:=same h k;rw [ca,cd] at z;contradiction
  · have z:=same h k;rw [cb,cc] at z;contradiction
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,k⟩)
theorem guardsTwo (C:AndCountCircuit 42) (wf:C.WellFormed) (j:Fin C.size)
  (a b c d:V) (nac:a≠c) (nbd:b≠d) (ca:color a=true) (cb:color b=false)
  (cc:color c=true) (cd:color d=false) (ab:¬adj a b) (de:¬adj c d)
  (one:C.gateVal {a,b} j=true) (two:C.gateVal {c,d} j=true) :
  (rawOpposite C j).card≤2 := by
  have c:=Finset.card_le_card (twoFaults C wf j a b c d nac nbd ca cb cc cd ab de one two)
  exact c.trans ((Finset.card_union_le ..).trans (Nat.add_le_add (cFour _ _ nac) (cFour _ _ nbd)))


def onShore (k:Bool) (U:Finset V) := ∀ v∈U,color v=k
lemma shoreFree {k:Bool} {U:Finset V} (h:onShore k U) : free U := by
  intro a ha b hb e
  exact colNe ((adjIff _ _).1 e) ((h a ha).trans (h b hb).symm)
theorem markedShore (C:AndCountCircuit 42) (wf:C.WellFormed) (i:Fin C.size) (safe:Safe C i)
    (s:Bool) {p l:V} (hp:color p=true) (hl:color l=false) (mark:vars C i s={p,l})
    {k:Bool} {U:Finset V} (h:onShore k U) : ¬ arm C i (!s) U := by
  intro t
  have cold (v:V) (mem:v∈vars C i s) (hk:color v=k) : False := by
    have left : arm C i s {v} := Or.inl ⟨v,mem,by simp⟩
    obtain ⟨a,ha,b,hb,e⟩:=cross C wf i safe s (singleFree v) (shoreFree h) left t
    obtain rfl:=Finset.mem_singleton.mp ha
    exact colNe ((adjIff _ _).1 e) (hk.trans (h b hb).symm)
  cases k
  · exact cold l (by simp [mark]) hl
  · exact cold p (by simp [mark]) hp

theorem markedSource (C:AndCountCircuit 42) (wf:C.WellFormed) (i:Fin C.size) (safe:Safe C i)
    (s:Bool) {p l:V} (hp:color p=true) (hl:color l=false) (mark:vars C i s={p,l})
    (T:Finset V) (on:C.gateVal T i=true) :
    ∃ j∈refs C i (!s), C.gateVal T j=true ∧ ∀ (k:Bool) (U:Finset V),onShore k U → C.gateVal U j=false := by
  obtain ⟨_,other⟩:=(armBoth C wf i s T).1 on
  rcases other with ⟨v,hv,_⟩|⟨j,hj,hon⟩
  · have off:=markedShore C wf i safe s hp hl mark (k:=color v) (U:={v})
      (by intro a ha; obtain rfl:=Finset.mem_singleton.mp ha; rfl)
    exact (off (Or.inl ⟨v,hv,by simp⟩)).elim
  · refine ⟨j,hj,hon,?_⟩
    intro k U h
    apply Bool.eq_false_iff.mpr
    intro b
    exact markedShore C wf i safe s hp hl mark h (Or.inr ⟨j,hj,b⟩)

def badDyad (C:AndCountCircuit 42) (j:Fin C.size) (b:V×V) :=
  color b.1=true ∧ color b.2=false ∧ ¬adj b.1 b.2 ∧ C.gateVal {b.1,b.2} j=true
def guardPair (C:AndCountCircuit 42) (j:Fin C.size) (e:V×V) :=
  color e.1=true ∧ color e.2=false ∧ adj e.1 e.2 ∧ e.1∈rawOpposite C j ∧ e.2∈rawOpposite C j
theorem markAt (C:AndCountCircuit 42) (i j:Fin C.size) (s:Bool) (e:V×V)
    (safe:Safe C i) (read:j∈refs C i (!s)) (mark:vars C i s={e.1,e.2})
    (p:color e.1=true) (l:color e.2=false) (flag:adj e.1 e.2) : guardPair C j e := by
  classical
  have inside (v:V) (hv:v∈vars C i s) : v∈rawOpposite C j := by
    apply Finset.mem_biUnion.mpr
    refine ⟨(i,!s), Finset.mem_univ _, ?_⟩
    simpa [safe,read] using hv
  exact ⟨p,l,flag,inside e.1 (by simp [mark]),inside e.2 (by simp [mark])⟩
lemma adjRev {v w:V} (h:adj v w) : adj w v := h.symm
theorem guardPencil (C:AndCountCircuit 42) (wf:C.WellFormed) (j:Fin C.size)
    {e b:V×V} (mark:guardPair C j e) (fault:badDyad C j b) : adj e.1 b.2 ∧ adj e.2 b.1 := by
  obtain ⟨ep,el,_,pm,lm⟩:=mark
  obtain ⟨xp,yl,absent,on⟩:=fault
  have side (v:V) (hv:v∈rawOpposite C j) : adj v b.1 ∨ adj v b.2 := by
    obtain ⟨w,hw,a⟩:=rawGuard C wf hv (pairFree absent) on
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl <;> simp_all
  exact ⟨(side _ pm).resolve_left (fun h=>colNe h (ep.trans xp.symm)),
    (side _ lm).resolve_right (fun h=>colNe h (el.trans yl.symm))⟩

lemma uniqPoint {p q a b:V} (pq:p≠q) (pa:adj p a) (qa:adj q a) (pb:adj p b) (qb:adj q b) : a=b :=
  Finset.card_le_one.mp (cFour _ _ pq) a
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,adjRev pa,adjRev qa⟩) b
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,adjRev pb,adjRev qb⟩)
theorem sharedFaultUnique (C:AndCountCircuit 42) (wf:C.WellFormed) (j:Fin C.size)
    {e f b d:V×V} (hf:e.1≠f.1) (hs:e.2≠f.2) (me:guardPair C j e) (mf:guardPair C j f)
    (bad1:badDyad C j b) (bad2:badDyad C j d) : b=d := by
  obtain ⟨eb,be⟩:=guardPencil C wf j me bad1
  obtain ⟨fb,bf⟩:=guardPencil C wf j mf bad1
  obtain ⟨ed,de⟩:=guardPencil C wf j me bad2
  obtain ⟨fd,df⟩:=guardPencil C wf j mf bad2
  exact Prod.ext (uniqPoint hs be bf de df) (uniqPoint hf eb fb ed fd)


def touches (v : V) (U : Finset V) := ∃ x ∈ U, G.Adj v x
def allowed (p l : V) (U : Finset V) := ¬free U ∨ (touches p U ∧ touches l U)

theorem insertFree (v : V) (U : Finset V) :
    free (insert v U) ↔ free U ∧ ¬touches v U := by
  constructor
  · intro h
    exact ⟨fun a ha b hb => h a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb),
      fun ⟨x,hx,edge⟩ => h v (Finset.mem_insert_self ..) x (Finset.mem_insert_of_mem hx) edge⟩
  · rintro ⟨hu,hn⟩ a ha b hb e
    by_cases av : a = v
    · subst a
      by_cases bv : b = v
      · subst b
        exact G.loopless.irrefl _ e
      · exact hn ⟨b,(Finset.mem_insert.mp hb).resolve_left bv,e⟩
    · have au := (Finset.mem_insert.mp ha).resolve_left av
      by_cases bv : b = v
      · subst b
        exact hn ⟨a,au,e.symm⟩
      · exact hu a au b ((Finset.mem_insert.mp hb).resolve_left bv) e

theorem residualIff (p l : V) (Q : Finset V → Prop) (mono : ∀ U W, U ⊆ W → Q U → Q W) :
    (∀ U, (p∈U ∨ l∈U) → Q U → ¬free U) ↔ ∀ U, Q U → allowed p l U := by
  classical
  constructor
  · intro force U hQ
    by_cases hu : free U
    · right
      have hit (v : V) (mem : v = p ∨ v = l) : touches v U := by
        by_contra no
        have bad := (insertFree v U).2 ⟨hu,no⟩
        have m : p ∈ insert v U ∨ l ∈ insert v U := by
          rcases mem with rfl|rfl
          · exact Or.inl (Finset.mem_insert_self ..)
          · exact Or.inr (Finset.mem_insert_self ..)
        exact force _ m (mono _ _ (Finset.subset_insert ..) hQ) bad
      exact ⟨hit _ (Or.inl rfl),hit _ (Or.inr rfl)⟩
    · exact Or.inl hu
  · intro force U mem on hu
    rcases force U on with n | ⟨⟨x,hx,px⟩,⟨y,hy,ly⟩⟩
    · exact n hu
    · rcases mem with pU|lU
      · exact hu _ pU _ hx px
      · exact hu _ lU _ hy ly

theorem physicalResidual (C : AndCountCircuit 42) (wf : C.WellFormed) (i : Fin C.size)
    (safe : Safe C i) (s : Bool) {p l : V} (mark : vars C i s = {p,l})
    (U : Finset V) (on : arm C i (!s) U) : allowed p l U := by
  apply (residualIff p l (arm C i (!s)) (armMono C i (!s))).1 _ U on
  intro W mem other cold
  have host : arm C i s W := by
    rcases mem with hp|hl
    · exact Or.inl ⟨p,by simp [mark],hp⟩
    · exact Or.inl ⟨l,by simp [mark],hl⟩
  have yes := (armBoth C wf i s W).2 ⟨host,other⟩
  rw [safe W cold] at yes
  contradiction

theorem hasFault (C : AndCountCircuit 42) (wf : C.WellFormed) (i j : Fin C.size)
    (safe : Safe C i) (s : Bool) {p l : V} (mark : vars C i s = {p,l})
    (hj : j ∈ refs C i (!s)) (no : ¬Safe C j) :
    ∃ U : Finset V, free U ∧ C.gateVal U j = true ∧ touches p U ∧ touches l U := by
  classical
  unfold Safe at no
  push_neg at no
  obtain ⟨U,neg,on⟩ := no
  have v : C.gateVal U j = true := by cases h : C.gateVal U j <;> simp_all
  exact ⟨U,neg,v,(physicalResidual C wf i safe s mark U (Or.inr ⟨j,hj,v⟩)).resolve_left (fun x=>x neg)⟩

end PEqualNP.Outside.L_meta_8526_aux.Guard
