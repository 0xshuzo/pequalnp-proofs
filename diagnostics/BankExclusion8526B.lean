import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_8526_aux.Lock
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
theorem exclusiveRead (C:AndCountCircuit 42) (wf:C.WellFormed) (empty:C.outVars=∅)
    (disj:∀i,Disjoint (C.leftVars i) (C.rightVars i))
    (U:Finset V) (v:V) (neg:C.eval U=false) (pos:C.eval (insert v U)=true) :
    ∃ i:Fin C.size, ∃ s:Bool, v∈vars C i s ∧ ¬arm C i s U ∧ arm C i (!s) U := by
  classical
  let X := insert v U
  have hi (W:Finset V) : C.eval W=true ↔ ∃j∈C.outGates,C.gateVal W j=true := by
    simp [AndCountCircuit.eval,empty]
  obtain ⟨o,ho,ox⟩ := (hi X).1 pos
  have no : C.gateVal U o=false := Bool.eq_false_iff.mpr fun h =>
    Bool.eq_false_iff.mp neg ((hi U).2 ⟨o,ho,h⟩)
  let T := Finset.univ.filter fun i:Fin C.size=> C.gateVal U i=false ∧ C.gateVal X i=true
  have nt : T.Nonempty := ⟨o,Finset.mem_filter.mpr ⟨Finset.mem_univ _,no,ox⟩⟩
  let i := T.min' nt
  have here:= (Finset.mem_filter.mp (Finset.min'_mem T nt)).2
  have before (j:Fin C.size) (lt:j < i) (jx:C.gateVal X j=true) : C.gateVal U j=true := by
    cases e:C.gateVal U j with
    | true => rfl
    | false =>
      have ij : i≤j := Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e,jx⟩)
      exact (not_le_of_gt lt ij).elim
  have flip (s:Bool) (cold:¬arm C i s U) : v∈vars C i s := by
    have on := ((armBoth C wf i s X).1 here.2).1
    rcases on with ⟨w,hw,wx⟩ | ⟨j,hj,jx⟩
    · rcases Finset.mem_insert.mp wx with eq|mem
      · simpa only [eq] using hw
      · exact (cold (Or.inl ⟨w,hw,mem⟩)).elim
    · have lt : j < i := by
        cases s
        · exact (wf i).2 j hj
        · exact (wf i).1 j hj
      exact (cold (Or.inr ⟨j,hj,before j lt jx⟩)).elim
  by_cases l : arm C i true U
  · have r : ¬arm C i false U := by
      intro hit
      exact Bool.eq_false_iff.mp here.1 ((armBoth C wf i true U).2 ⟨l,hit⟩)
    exact ⟨i,false,flip false r,r,l⟩
  · by_cases r : arm C i false U
    · exact ⟨i,true,flip true l,l,r⟩
    · exact (Finset.disjoint_left.mp (disj i) (flip true l) (flip false r)).elim

def color (v:V) : Bool := decide (v.val<21)
def adj (a b:V) := rel a b ∨ rel b a
instance (x y:V) : Decidable (adj x y) := by unfold adj; infer_instance
lemma adjIff (a b:V) : G.Adj a b ↔ adj a b := by
 rw [G,SimpleGraph.fromRel_adj]
 refine and_iff_right_of_imp ?_
 rintro (h|h) rfl <;> omega
lemma colNe {a b:V} (h:adj a b) : color a≠color b := by
 rcases h with h|h
 · simp [color,h.1,not_lt_of_ge h.2.1]
 · simp [color,h.1,not_lt_of_ge h.2.1]

def setBits (bits:Nat) : Finset V := Finset.univ.filter fun v=>bits.testBit v.val
def bankA : Array Nat := #[16513,33026,66052,132104,264208,528416,1056832,2097151,34359738369,137438953476,549755813904,2199023255616,4194560,16778240,67112960,268451840,1073807360,4295229440,17180917760]
def bankB : Array Nat := #[34630270976,69260541952,138521083904,277042167808,554084335616,1108168671232,2216337342464,4398044413952,68719476738,274877906952,1099511627808,2097280,8389120,33556480,134225920,536903680,2147614720,8590458880,0]
def bank (i:Fin 19) (s:Bool) := setBits (if s then bankA[i.val]! else bankB[i.val]!)
structure Row where
  mask : Nat
  a : V
  b : V
  j : Fin 19
  deriving Inhabited
def sample : Array Row := #[
  ⟨1923805609985,41,7,11⟩,
  ⟨4112364,0,1,8⟩,
  ⟨4392623276048,24,11,13⟩,
  ⟨34340559,4,5,10⟩,
  ⟨3608863115618,12,13,14⟩,
  ⟨5189755904,0,36,8⟩,
  ⟨3254077358212,22,9,12⟩,
  ⟨143326001,2,3,9⟩,
  ⟨1263056225306,8,23,12⟩,
  ⟨654180487272,10,25,13⟩,
  ⟨2214192874244,4,5,10⟩,
  ⟨2886297736592,0,1,8⟩,
  ⟨352192580184,16,17,16⟩,
  ⟨569101095429,6,7,11⟩,
  ⟨449669767232,39,5,10⟩,
  ⟨1101233555584,0,1,8⟩,
  ⟨1328218898603,8,23,12⟩,
  ⟨1374792294968,6,21,11⟩,
  ⟨2251100326964,12,27,14⟩,
  ⟨384761339906,6,21,11⟩,
  ⟨2626284961792,0,36,8⟩,
  ⟨3297178025988,22,9,12⟩,
  ⟨1373374513155,14,15,15⟩,
  ⟨1373374513155,14,15,15⟩,
  ⟨823207657477,41,7,11⟩,
  ⟨1371201863691,14,15,15⟩,
  ⟨1918386569233,41,7,11⟩,
  ⟨1913030443041,41,7,11⟩,
  ⟨1351891288131,14,15,15⟩,
  ⟨3804376334466,14,15,15⟩,
  ⟨1837335838977,14,15,15⟩,
  ⟨1750396305921,2,38,9⟩,
  ⟨1851730691073,41,7,11⟩,
  ⟨1230168393729,41,7,11⟩,
  ⟨810872213505,41,7,11⟩,
  ⟨1347206258689,6,7,11⟩,
  ⟨770606907393,41,7,11⟩,
  ⟨1266000363523,26,27,14⟩,
  ⟨1709048922113,2,38,9⟩,
  ⟨1769165946881,41,7,11⟩,
  ⟨1339648376833,41,7,11⟩,
  ⟨205802438657,41,7,11⟩,
  ⟨686688305153,6,7,11⟩,
  ⟨3297178025988,22,9,12⟩,
  ⟨1923805609985,41,7,11⟩,
  ⟨1923805609985,41,7,11⟩,
  ⟨1923805609985,41,21,11⟩,
  ⟨1923805609985,41,7,11⟩,
  ⟨3297178025988,22,23,12⟩,
  ⟨1923805609985,41,21,11⟩,
  ⟨1646415314954,22,23,12⟩,
  ⟨1923805609985,41,7,11⟩,
  ⟨1923805609985,41,7,11⟩,
  ⟨1923805609985,41,7,11⟩,
  ⟨1923805609985,41,7,11⟩,
  ⟨1923805609985,41,21,11⟩,
  ⟨1923805609985,41,7,11⟩,
  ⟨1923805609985,41,21,11⟩,
  ⟨1923805609985,41,7,11⟩,
  ⟨1923805609985,41,7,11⟩,
  ⟨3297178025988,22,9,12⟩,
  ⟨1923805609985,41,7,11⟩,
  ⟨1923805609985,41,7,11⟩,
  ⟨3297178025988,22,9,12⟩
]

def valid (r:Row) : Prop :=
  (∀x∈setBits r.mask,∀y∈setBits r.mask,¬adj x y) ∧
  (∃x∈setBits r.mask,adj r.a x) ∧ (∃x∈setBits r.mask,adj r.b x) ∧
  (∀(i:Fin 19)(s:Bool),r.a∈bank i s → Disjoint (bank i s) (setBits r.mask) → i=r.j ∧ s=true) ∧
  (∀(i:Fin 19)(s:Bool),r.b∈bank i s → Disjoint (bank i s) (setBits r.mask) → i=r.j ∧ s=false)
instance (r:Row) : Decidable (valid r) := by unfold valid; infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok0 : valid sample[0]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok1 : valid sample[1]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok2 : valid sample[2]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok3 : valid sample[3]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok4 : valid sample[4]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok5 : valid sample[5]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok6 : valid sample[6]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok7 : valid sample[7]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok8 : valid sample[8]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok9 : valid sample[9]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok10 : valid sample[10]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok11 : valid sample[11]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok12 : valid sample[12]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok13 : valid sample[13]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok14 : valid sample[14]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok15 : valid sample[15]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok16 : valid sample[16]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok17 : valid sample[17]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok18 : valid sample[18]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok19 : valid sample[19]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok20 : valid sample[20]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok21 : valid sample[21]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok22 : valid sample[22]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok23 : valid sample[23]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok24 : valid sample[24]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok25 : valid sample[25]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok26 : valid sample[26]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok27 : valid sample[27]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok28 : valid sample[28]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok29 : valid sample[29]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok30 : valid sample[30]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok31 : valid sample[31]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok32 : valid sample[32]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok33 : valid sample[33]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok34 : valid sample[34]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok35 : valid sample[35]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok36 : valid sample[36]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok37 : valid sample[37]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok38 : valid sample[38]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok39 : valid sample[39]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok40 : valid sample[40]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok41 : valid sample[41]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok42 : valid sample[42]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok43 : valid sample[43]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok44 : valid sample[44]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok45 : valid sample[45]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok46 : valid sample[46]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok47 : valid sample[47]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok48 : valid sample[48]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok49 : valid sample[49]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok50 : valid sample[50]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok51 : valid sample[51]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok52 : valid sample[52]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok53 : valid sample[53]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok54 : valid sample[54]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok55 : valid sample[55]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok56 : valid sample[56]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok57 : valid sample[57]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok58 : valid sample[58]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok59 : valid sample[59]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok60 : valid sample[60]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok61 : valid sample[61]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok62 : valid sample[62]! := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ok63 : valid sample[63]! := by decide +kernel

theorem validAll (i:Fin 64) : valid sample[i.val]! := by
  fin_cases i
  · exact ok0
  · exact ok1
  · exact ok2
  · exact ok3
  · exact ok4
  · exact ok5
  · exact ok6
  · exact ok7
  · exact ok8
  · exact ok9
  · exact ok10
  · exact ok11
  · exact ok12
  · exact ok13
  · exact ok14
  · exact ok15
  · exact ok16
  · exact ok17
  · exact ok18
  · exact ok19
  · exact ok20
  · exact ok21
  · exact ok22
  · exact ok23
  · exact ok24
  · exact ok25
  · exact ok26
  · exact ok27
  · exact ok28
  · exact ok29
  · exact ok30
  · exact ok31
  · exact ok32
  · exact ok33
  · exact ok34
  · exact ok35
  · exact ok36
  · exact ok37
  · exact ok38
  · exact ok39
  · exact ok40
  · exact ok41
  · exact ok42
  · exact ok43
  · exact ok44
  · exact ok45
  · exact ok46
  · exact ok47
  · exact ok48
  · exact ok49
  · exact ok50
  · exact ok51
  · exact ok52
  · exact ok53
  · exact ok54
  · exact ok55
  · exact ok56
  · exact ok57
  · exact ok58
  · exact ok59
  · exact ok60
  · exact ok61
  · exact ok62
  · exact ok63
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem rowsCover : ∀x y:V,¬adj x y → ∃i:Fin 22,
    (sample[i.val]!).mask.testBit x.val=true ∧ (sample[i.val]!).mask.testBit y.val=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem rowsStars : ∀x:V,let r:=sample[22+x.val]!;
    r.mask.testBit x.val=true ∧ ¬adj x r.a ∧ ¬adj x r.b := by decide +kernel
def flip (b s:Bool) := if b then !s else s
lemma flipOpp : ∀u a b:Bool,flip u a=true → flip u b=false → a= !b := by decide
theorem physicalLock (C:AndCountCircuit 42) (wf:C.WellFormed) (correct:C.Computes G) (empty:C.outVars=∅)
    (dis:∀i,Disjoint (C.leftVars i) (C.rightVars i)) (extra:Fin C.size)
    (ix:Fin 19→Fin C.size) (sgn:Fin 19→Bool) (covers:∀i,i≠extra→∃j,ix j=i)
    (rep:∀j s,vars C (ix j) s=bank j (flip (sgn j) s))
    (r:Row) (ok:valid r) :
    ∃s:Bool,(r.a∈vars C extra s ∨ r.b∈vars C extra s) ∧ Disjoint (vars C extra s) (setBits r.mask) := by
  let U:=setBits r.mask
  obtain ⟨neg,ea,eb,uniqA,uniqB⟩:=ok
  have off : C.eval U=false := by
    apply Bool.eq_false_iff.mpr
    intro on
    obtain ⟨x,hx,y,hy,edge⟩:=(correct U).1 on
    exact neg x hx y hy ((adjIff _ _).1 edge)
  have extend (v:V) (pos:∃x∈U,adj v x) : C.eval (insert v U)=true := by
    obtain ⟨x,hx,edge⟩:=pos
    exact (correct _).2 ⟨v,Finset.mem_insert_self _ _,x,Finset.mem_insert_of_mem hx,(adjIff _ _).2 edge⟩
  have rawCold (i:Fin C.size) (s:Bool) (no:¬arm C i s U) : Disjoint (vars C i s) U :=
    Finset.disjoint_left.mpr fun x hx hu=>no (Or.inl ⟨x,hx,hu⟩)
  obtain ⟨ka,sa,ha,ca,wa⟩:=exclusiveRead C wf empty dis U r.a off (extend _ ea)
  obtain ⟨kb,sb,hb,cb,wb⟩:=exclusiveRead C wf empty dis U r.b off (extend _ eb)
  by_cases ae:ka=extra
  · subst ka
    exact ⟨sa,Or.inl ha,rawCold _ _ ca⟩
  by_cases be:kb=extra
  · subst kb
    exact ⟨sb,Or.inr hb,rawCold _ _ cb⟩
  obtain ⟨ia,rfl⟩:=covers ka ae
  obtain ⟨ib,rfl⟩:=covers kb be
  have da:=rawCold _ _ ca
  have db:=rawCold _ _ cb
  rw [rep] at ha hb da db
  obtain ⟨iaeq,ta⟩:=uniqA ia _ ha da
  obtain ⟨ibeq,fb⟩:=uniqB ib _ hb db
  rw [iaeq] at ta ca
  rw [ibeq] at fb wb
  have sides:=flipOpp (sgn r.j) sa sb ta fb
  rw [sides] at ca
  exact (ca wb).elim

def canRepair (A B:Finset V) (r:Row) :=
  ((r.a∈A ∨ r.b∈A) ∧ Disjoint A (setBits r.mask)) ∨
  ((r.a∈B ∨ r.b∈B) ∧ Disjoint B (setBits r.mask))

theorem branchNecessary (A B:Finset V)
    (pairRows:∀x y:V,¬adj x y → ∃r:Row,valid r ∧ x∈setBits r.mask ∧ y∈setBits r.mask)
    (repairs:∀r,valid r → canRepair A B r) : ∀x∈A,∀y∈B,adj x y := by
  intro x hx y hy
  by_contra no
  obtain ⟨r,ok,xu,yu⟩:=pairRows x y no
  obtain ha|hb:=repairs r ok
  · exact Finset.disjoint_left.mp ha.2 hx xu
  · exact Finset.disjoint_left.mp hb.2 hy yu

theorem noStar (A B:Finset V) (c:V) (small:∀v∈A,v=c) (subset:∀v∈B,adj c v)
    (starRows:∀v:V,∃r:Row,valid r ∧ v∈setBits r.mask ∧ ¬adj v r.a ∧ ¬adj v r.b)
    (repairs:∀r,valid r → canRepair A B r) : False := by
  obtain ⟨r,ok,cu,ca,cb⟩:=starRows c
  obtain h|h:=repairs r ok
  · obtain a|b:=h.1
    · exact Finset.disjoint_left.mp h.2 a ((small _ a).symm ▸ cu)
    · exact Finset.disjoint_left.mp h.2 b ((small _ b).symm ▸ cu)
  · exact h.1.elim (fun a=>ca (subset _ a)) (fun b=>cb (subset _ b))

theorem noEmpty (A:Finset V)
    (pairRows:∀x y:V,¬adj x y → ∃r:Row,valid r ∧ x∈setBits r.mask ∧ y∈setBits r.mask)
    (repairs:∀r,valid r → canRepair A ∅ r) : False := by
  have existsRow (v:V) : ∃r:Row,valid r ∧ v∈setBits r.mask := by
    obtain ⟨r,ok,vu,_⟩ := pairRows v v (by intro h; exact G.loopless.irrefl v ((adjIff _ _).2 h))
    exact ⟨r,ok,vu⟩
  by_cases ne:A.Nonempty
  · obtain ⟨v,hv⟩:=ne
    obtain ⟨r,ok,vu⟩:=existsRow v
    have rr:=repairs r ok
    simp [canRepair] at rr
    exact Finset.disjoint_left.mp rr.2 hv vu
  · obtain ⟨r,ok,_⟩:=existsRow 0
    have rr:=repairs r ok
    rw [Finset.not_nonempty_iff_eq_empty.mp ne] at rr
    simpa [canRepair] using rr

def common (x y:V) := Finset.univ.filter fun z:V => adj x z ∧ adj y z
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem thin : ∀x y:V,x≠y → (common x y).card≤1 := by decide +kernel

theorem bankImpossible (A B:Finset V)
    (pairRows:∀x y:V,¬adj x y → ∃r:Row,valid r ∧ x∈setBits r.mask ∧ y∈setBits r.mask)
    (starRows:∀v:V,∃r:Row,valid r ∧ v∈setBits r.mask ∧ ¬adj v r.a ∧ ¬adj v r.b)
    (repairs:∀r,valid r → canRepair A B r) : False := by
  have swapped (r:Row) (ok:valid r) : canRepair B A r := (repairs r ok).symm
  by_cases aa:A.Nonempty
  · obtain ⟨x,hx⟩:=aa
    by_cases bb:B.Nonempty
    · obtain ⟨y,hy⟩:=bb
      have all:=branchNecessary A B pairRows repairs
      by_cases small:∀v∈A,v=x
      · exact noStar A B x small (all x hx) starRows repairs
      push_neg at small
      obtain ⟨z,hz,zx⟩:=small
      have sub:B⊆common z x:=fun b hb=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,all z hz b hb,all x hx b hb⟩
      have card := (Finset.card_le_card sub).trans (thin z x zx)
      apply noStar B A y (fun v hv=>Finset.card_le_one.mp card v hv y hy) _ starRows swapped
      intro v hv
      exact (all v hv y hy).symm
    · rw [Finset.not_nonempty_iff_eq_empty.mp bb] at repairs
      exact noEmpty A pairRows repairs
  · rw [Finset.not_nonempty_iff_eq_empty.mp aa] at swapped
    exact noEmpty B pairRows swapped
theorem printedNonedges (x y:V) (no:¬adj x y) :
    ∃r:Row,valid r ∧ x∈setBits r.mask ∧ y∈setBits r.mask := by
  obtain ⟨i,hx,hy⟩:=rowsCover x y no
  let k:Fin 64 := ⟨i.val,by have := i.isLt; omega⟩
  refine ⟨sample[i.val]!,validAll k,?_,?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩

theorem printedCenters (v:V) :
    ∃r:Row,valid r ∧ v∈setBits r.mask ∧ ¬adj v r.a ∧ ¬adj v r.b := by
  let k:Fin 64 := ⟨22+v.val,by have := v.isLt; omega⟩
  obtain ⟨hv,ha,hb⟩:=rowsStars v
  exact ⟨sample[22+v.val]!,validAll k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩,ha,hb⟩

theorem impossibleUnderAnyAdditionalGate (C:AndCountCircuit 42) (wf:C.WellFormed)
    (correct:C.Computes G) (empty:C.outVars=∅)
    (dis:∀i,Disjoint (C.leftVars i) (C.rightVars i)) (extra:Fin C.size)
    (ix:Fin 19→Fin C.size) (sgn:Fin 19→Bool) (covers:∀i,i≠extra→∃j,ix j=i)
    (rep:∀j s,vars C (ix j) s=bank j (flip (sgn j) s)) : False := by
  apply bankImpossible (vars C extra true) (vars C extra false) printedNonedges printedCenters
  intro r ok
  obtain ⟨s,h⟩:=physicalLock C wf correct empty dis extra ix sgn covers rep r ok
  cases s
  · exact Or.inr h
  · exact Or.inl h
end PEqualNP.Outside.L_meta_8526_aux.Lock
