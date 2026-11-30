import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_8528.Transfer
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
def mutual (a b:V) : Finset V := Finset.univ.filter fun v=>adj v a ∧ adj v b
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 14000 in
theorem cFour : ∀ a b:V, a≠b → (mutual a b).card≤1 := by decide +kernel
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
  rawOpposite C j ⊆ mutual a c ∪ mutual b d := by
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

end PEqualNP.Outside.L_meta_8528.Transfer
