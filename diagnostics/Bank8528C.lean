import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_8528.Bank

open PEqualNP.AndCount

abbrev V := Fin 42

abbrev rel (a b : V) : Prop :=
  a.val < 21 ∧ 21 ≤ b.val ∧ (b.val + 21 - a.val) % 21 ∈ ([0, 5, 7, 17, 20] : List ℕ)

abbrev adj (a b : V) : Prop := rel a b ∨ rel b a

def graph : SimpleGraph V := SimpleGraph.fromRel rel

def color (v : V) : Bool := decide (v.val < 21)

lemma edge_iff (a b : V) : graph.Adj a b ↔ adj a b := by
  rw [graph, SimpleGraph.fromRel_adj]
  refine and_iff_right_of_imp ?_
  rintro (h | h) rfl <;> omega

lemma adj_symm {a b : V} : adj a b → adj b a := Or.symm

lemma adj_color {a b : V} (h : adj a b) : color a ≠ color b := by
  rcases h with h | h
  · simp [color, h.1, not_lt_of_ge h.2.1]
  · simp [color, h.1, not_lt_of_ge h.2.1]

def raw (C : AndCountCircuit 42) (i : Fin C.size) (s : Bool) : Finset V :=
  if s then C.leftVars i else C.rightVars i

def part (C : AndCountCircuit 42) (i : Fin C.size) (s t : Bool) : Finset V :=
  (raw C i s).filter fun v => color v = t

lemma hit_transfer (C : AndCountCircuit 42) (U W : Finset V)
    (h : ∀ i s v, v ∈ raw C i s → v ∈ U → ∃ w ∈ raw C i s, w ∈ W) :
    ∀ d i, C.gateValFuel U d i = true → C.gateValFuel W d i = true := by
  intro d
  induction d with
  | zero => simp [AndCountCircuit.gateValFuel]
  | succ d ih =>
    intro i hi
    have transfer (s : Bool) (F : Finset (Fin C.size))
        (hs : AndCountCircuit.sideTrue U (raw C i s) F i (C.gateValFuel U d) = true) :
        AndCountCircuit.sideTrue W (raw C i s) F i (C.gateValFuel W d) = true := by
      unfold AndCountCircuit.sideTrue at hs ⊢
      rw [decide_eq_true_eq] at hs ⊢
      rcases hs with ⟨v, hv, hvU⟩ | ⟨j, hj, hji, hjU⟩
      · exact Or.inl (h i s v hv hvU)
      · exact Or.inr ⟨j, hj, hji, ih j hjU⟩
    simp only [AndCountCircuit.gateValFuel, Bool.and_eq_true] at hi ⊢
    exact ⟨transfer true _ hi.1, transfer false _ hi.2⟩


instance : DecidableRel graph.Adj := by unfold graph; infer_instance
def hood (v : V) : Finset V := Finset.univ.filter (fun b => graph.Adj v b)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem deg : ∀ v:V, (hood v).card = 5 := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma commonBound : ∀v w:V, v≠w → (hood v ∩ hood w).card ≤ 1 := by decide +kernel
lemma neighbor (v : V) (W : Finset V) (away : v∉W) (few : W.card≤4) :
    ∃b, graph.Adj v b ∧ ∀w∈W, ¬graph.Adj w b := by
  classical
  by_contra! all
  let U := W.biUnion fun w => hood v ∩ hood w
  have cap : U.card≤W.card*1 := by
    apply Finset.card_biUnion_le_card_mul
    intro w hw
    apply commonBound
    rintro rfl
    exact away hw
  have subset : hood v ⊆ U := by
    intro b hb
    obtain ⟨w,hw,edge⟩ := all b (Finset.mem_filter.mp hb).2
    exact Finset.mem_biUnion.mpr ⟨w,hw,Finset.mem_inter.mpr ⟨hb,Finset.mem_filter.mpr ⟨Finset.mem_univ _,edge⟩⟩⟩
  have h := Finset.card_le_card subset
  rw [deg] at h
  omega
def readers (C:AndCountCircuit 42) (v:V) : Finset (Fin C.size) :=
  Finset.univ.filter fun i => v∈C.leftVars i ∨ v∈C.rightVars i
def independent (I:Finset V) := ∀a∈I,∀b∈I,¬graph.Adj a b

theorem separates_all (C : AndCountCircuit 42) (correct : C.Computes graph)
    (dis : ∀i,Disjoint (C.leftVars i) (C.rightVars i))
    (v:V) (few : (readers C v).card ≤ 4) (I:Finset V) (indep: independent I) (hv:v∉I) :
    ∃i s, v∈raw C i s ∧ Disjoint (raw C i s) I := by
  classical
  by_contra! fail
  have alt (i:Fin C.size) (s:Bool) (a:v∈raw C i s) : ∃w∈I,w∈raw C i s := by
    by_contra! empty
    apply fail i s a
    exact Finset.disjoint_left.mpr (fun w hw hi => empty w hi hw)
  let R := readers C v
  have chooseOne (j:R) : ∃w∈I,∀s,v∈raw C j.val s → w∈raw C j.val s := by
    obtain hl|hr := (Finset.mem_filter.mp j.property).2
    · obtain ⟨w,wi,wl⟩ := alt j.val true hl
      refine ⟨w,wi,?_⟩
      intro s hs
      cases s
      · exact False.elim (Finset.disjoint_left.mp (dis j.val) hl hs)
      · exact wl
    · obtain ⟨w,wi,wr⟩ := alt j.val false hr
      refine ⟨w,wi,?_⟩
      intro s hs
      cases s
      · exact wr
      · exact False.elim (Finset.disjoint_left.mp (dis j.val) hs hr)
  choose f hi same using chooseOne
  let W := Finset.univ.image f
  have sub : W ⊆ I := by
    intro w hw
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hw
    exact hi j
  have bound : W.card ≤ 4 := by
    calc
      W.card ≤ (Finset.univ : Finset R).card := Finset.card_image_le
      _ = R.card := by simp
      _ ≤ 4 := few
  obtain ⟨b,vb,none⟩ := neighbor v W (fun h => hv (sub h)) bound
  let J := insert b W
  have neg : independent J := by
    intro x hx y hy e
    rcases Finset.mem_insert.mp hx with rfl|xw <;> rcases Finset.mem_insert.mp hy with rfl|yw
    · exact graph.loopless.irrefl _ e
    · exact none _ yw e.symm
    · exact none _ xw e
    · exact indep _ (sub xw) _ (sub yw) e
  have pos := (correct {v,b}).mpr ⟨v,by simp,b,by simp,vb⟩
  have push (i:Fin C.size) (s:Bool) (u:V) (hr:u∈raw C i s) (hu:u∈({v,b}:Finset V)) :
      ∃w∈raw C i s,w∈J := by
    rcases Finset.mem_insert.mp hu with rfl|single
    · have mem : i∈R := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _,?_⟩
        cases s
        · exact Or.inr hr
        · exact Or.inl hr
      let j : R := ⟨i,mem⟩
      exact ⟨f j,same j s hr,Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)⟩
    · have ub := Finset.mem_singleton.mp single
      exact ⟨u,hr,Finset.mem_insert.mpr (Or.inl ub)⟩
  have outEmpty : C.outVars = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    have ev : C.eval {a} = true := by
      rw [AndCountCircuit.eval,decide_eq_true_eq]
      exact Or.inl ⟨a,ha,by simp⟩
    obtain ⟨x,hx,y,hy,e⟩ := (correct _).mp ev
    simp only [Finset.mem_singleton] at hx hy
    rw [hx,hy] at e
    exact graph.loopless.irrefl a e
  have ev : C.eval J = true := by
    simp only [AndCountCircuit.eval,decide_eq_true_eq,outEmpty,Finset.notMem_empty,false_and,
      exists_false,false_or] at pos ⊢
    obtain ⟨i,hi0,vpos⟩ := pos
    exact ⟨i,hi0,hit_transfer C {v,b} J push C.size i vpos⟩
  obtain ⟨x,hx,y,hy,e⟩ := (correct _).mp ev
  exact neg _ hx _ hy e
def K : Finset (Finset V) := {{0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20},{21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41},{0,3,4,5,6,8,9,12,13,15,16,18,19},{1,2,7,10,11,14,17,20},{22,24,27,28,33,35,36,38,41},{21,23,25,26,29,30,31,32,34,37,39,40},{0,5,7,9,10,12,13,14,15,18,20},{8},{23,34,35},{24,26,28,29,30,33,39,41},{19,40},{11,32},{6,27},{16,36}}
def forced : Finset V := {0,5,7,9,10,12,13,14,15,18,20}
def uncovered : Finset V := {21,22,23,24,25,26,28,29,30,31,33,34,35,37,38,39,41}

def shelf (v w:V) := insert w ((Finset.univ:Finset V).filter fun z =>
  color z=true ∧ z≠v ∧ ¬graph.Adj z w)
def lineRow (v:V) := (Finset.univ:Finset V).filter fun z=>color z=false ∧ z≠v
def claim (v:V) (R:Finset (Finset V)) := R.filter fun A=>v∈A
lemma shelfAway {v w:V} (ne:w≠v) : v∉shelf v w := by simp [shelf,Ne.symm ne]
lemma shelfInd (v w:V) : independent (shelf v w) := by
  intro a ha b hb edge
  simp only [shelf,Finset.mem_insert,Finset.mem_filter,Finset.mem_univ,true_and] at ha hb
  rcases ha with rfl|ha <;> rcases hb with rfl|hb
  · exact graph.loopless.irrefl _ edge
  · exact hb.2.2 edge.symm
  · exact ha.2.2 edge
  · exact adj_color ((edge_iff _ _).1 edge) (ha.1.trans hb.1.symm)
lemma lineInd (v:V) : independent (lineRow v) := by
  intro a ha b hb e
  exact adj_color ((edge_iff _ _).1 e) ((Finset.mem_filter.mp ha).2.1.trans (Finset.mem_filter.mp hb).2.1.symm)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem finiteSlot : ∀ A∈K,
  (∀ v w:V,v∈forced → w≠v → v∈A → (A∩shelf v w).Nonempty) ∧
  (∀ v:V,v∈uncovered → v∈A → (A∩lineRow v).Nonempty) := by
  intro A h
  simp only [K,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem finiteBank :
  K.card=14 ∧ forced.card=11 ∧ uncovered.card=17 ∧
  (∀ v∈forced,v≠41 ∧ (claim v K).card=3 ∧ ∀w:V,w≠v → ∀ A∈K,v∈A → ¬Disjoint A (shelf v w)) ∧
  (∀ v∈uncovered,color v=false ∧ ∀ A∈K,v∈A → ¬Disjoint A (lineRow v)) ∧
  Disjoint forced uncovered := by
  have count : (K.card=14 ∧ forced.card=11 ∧ uncovered.card=17) ∧
    (∀ v:V,v∈forced → v≠41 ∧ (claim v K).card=3) ∧
    (∀ v:V,v∈uncovered → color v=false) ∧ (∀ v:V,v∈forced → v∉uncovered) := by
      decide +kernel
  refine ⟨count.1.1,count.1.2.1,count.1.2.2,?_,?_,Finset.disjoint_left.mpr (fun {v} hv => count.2.2.2 v hv)⟩
  · intro v hv
    refine ⟨(count.2.1 v hv).1,(count.2.1 v hv).2,?_⟩
    intro w ne A ha mem off
    obtain ⟨x,hx⟩:=(finiteSlot A ha).1 v w hv ne mem
    exact Finset.disjoint_left.mp off (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2
  · intro v hv
    refine ⟨count.2.2.1 v hv,?_⟩
    intro A ha mem off
    obtain ⟨x,hx⟩:=(finiteSlot A ha).2 v hv mem
    exact Finset.disjoint_left.mp off (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2

def allRaw (C:AndCountCircuit 42) : Finset (Finset V) :=
  Finset.univ.image fun z : Fin C.size × Bool =>raw C z.1 z.2
lemma rawMem (C:AndCountCircuit 42) (i:Fin C.size) (s:Bool) : raw C i s∈allRaw C :=
  Finset.mem_image.mpr ⟨(i,s),Finset.mem_univ _,rfl⟩
lemma incidenceCap (C:AndCountCircuit 42) (dis:∀i,Disjoint (C.leftVars i) (C.rightVars i)) (v:V) :
    (claim v (allRaw C)).card≤(readers C v).card := by
  classical
  let pick (i:Fin C.size) := if v∈C.leftVars i then C.leftVars i else C.rightVars i
  have sub : claim v (allRaw C) ⊆ (readers C v).image pick := by
    intro A h
    obtain ⟨ha,hv⟩:=Finset.mem_filter.mp h
    obtain ⟨⟨i,s⟩,_,rfl⟩:=Finset.mem_image.mp ha
    cases s
    · change v∈C.rightVars i at hv
      have n:v∉C.leftVars i:=fun h=>Finset.disjoint_left.mp (dis i) h hv
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr hv⟩,by simp [pick,n,raw]⟩
    · change v∈C.leftVars i at hv
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl hv⟩,by simp [pick,hv,raw]⟩
  exact (Finset.card_le_card sub).trans Finset.card_image_le

def separates (R:Finset (Finset V)) := ∀ v I,independent I → v∉I → ∃ A∈R,v∈A ∧ Disjoint A I
lemma forcedOne (R:Finset (Finset V)) (known:K⊆R) (sep:separates R)
    (cap:∀v,(claim v R).card≤4) (v:V) (hv:v∈forced) : ({v}:Finset V)∈R\K := by
  classical
  obtain ⟨ne,three,block⟩:=finiteBank.2.2.2.1 v hv
  let E := claim v R \ claim v K
  have sub:claim v K⊆claim v R := by
    intro A h
    obtain ⟨a,b⟩:=Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨known a,b⟩
  have one:E.card≤1 := by
    rw [show E=claim v R \ claim v K from rfl,Finset.card_sdiff_of_subset sub,three]
    have := cap v
    omega
  have find (w:V) (away:w≠v) : ∃ A∈E, Disjoint A (shelf v w) := by
    obtain ⟨A,hR,has,off⟩:=sep v _ (shelfInd v w) (shelfAway away)
    have no:A∉K:=fun q=>block w away A q has off
    refine ⟨A,Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hR,has⟩,?_⟩,off⟩
    exact fun h=>no (Finset.mem_filter.mp h).1
  obtain ⟨A,hA,_⟩:=find 41 ne.symm
  obtain ⟨ar,ak⟩:=Finset.mem_sdiff.mp hA
  obtain ⟨aR,mv⟩:=Finset.mem_filter.mp ar
  have single : A={v} := by
    ext w
    simp only [Finset.mem_singleton]
    constructor
    · intro hw
      by_contra other
      obtain ⟨B,hB,off⟩:=find w other
      have AB:=Finset.card_le_one.mp one A hA B hB
      exact Finset.disjoint_left.mp off (AB ▸ hw) (Finset.mem_insert_self _ _)
    · rintro rfl; exact mv
  rw [←single]
  exact Finset.mem_sdiff.mpr ⟨aR,fun h=>ak (Finset.mem_filter.mpr ⟨h,mv⟩)⟩

theorem bankFloor (R:Finset (Finset V)) (known:K⊆R) (sep:separates R) (cap:∀v,(claim v R).card≤4) :
    42≤R.card := by
  classical
  let E:=R\K
  have lines (v:↥uncovered) : ∃ A:↥E,v.val∈A.val ∧ Disjoint A.val (lineRow v.val) := by
    obtain ⟨A,hR,av,dis⟩:=sep v.val (lineRow v.val) (lineInd v.val) (by simp [lineRow])
    have no:A∉K:=fun h=>(finiteBank.2.2.2.2.1 v.val v.property).2 A h av dis
    exact ⟨⟨A,Finset.mem_sdiff.mpr ⟨hR,no⟩⟩,av,dis⟩
  choose L mark off using lines
  let alloc : (↥forced ⊕ ↥uncovered) → ↥E := Sum.elim (fun v=>⟨{v.val},forcedOne R known sep cap _ v.property⟩) L
  have cross (v:↥forced) (w:↥uncovered) (eq:({v.val}:Finset V)=(L w).val) : False := by
    have mv:=mark w
    rw [←eq] at mv
    have z:=Finset.mem_singleton.mp mv
    exact Finset.disjoint_left.mp finiteBank.2.2.2.2.2 v.property (z ▸ w.property)
  have inject : Function.Injective alloc := by
    intro a b eq
    rcases a with v|v <;> rcases b with w|w
    · have h:({v.val}:Finset V)={w.val}:=congrArg Subtype.val eq
      exact congrArg Sum.inl (Subtype.ext (Finset.singleton_inj.mp h))
    · exact (cross v w (congrArg Subtype.val eq)).elim
    · exact (cross w v (congrArg Subtype.val eq.symm)).elim
    · have h:(L v).val=(L w).val:=congrArg Subtype.val eq
      congr 1
      apply Subtype.ext
      by_contra ne
      have other:v.val∈lineRow w.val:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,(finiteBank.2.2.2.2.1 _ v.property).1,ne⟩
      exact Finset.disjoint_left.mp (off w) (h ▸ mark v) other
  have h:=Fintype.card_le_of_injective alloc inject
  have bound : forced.card+uncovered.card≤E.card := by simpa [Fintype.card_sum] using h
  rw [show E=R\K from rfl,Finset.card_sdiff_of_subset known,finiteBank.1,finiteBank.2.1,finiteBank.2.2.1] at bound
  omega

theorem physicalBankFloor (C:AndCountCircuit 42) (correct:C.Computes graph)
    (dis:∀i,Disjoint (C.leftVars i) (C.rightVars i)) (cap:∀v,(readers C v).card≤4)
    (known:K⊆allRaw C) : 21≤C.size := by
  have sep : separates (allRaw C) := by
    intro v I h away
    obtain ⟨i,s,m,q⟩:=separates_all C correct dis v (cap _) I h away
    exact ⟨_,rawMem C i s,m,q⟩
  have lower:=bankFloor _ known sep (fun v=>(incidenceCap C dis v).trans (cap v))
  have upper : (allRaw C).card ≤ C.size*2 := by
    simpa [allRaw] using (Finset.card_image_le (s:=Finset.univ) (f:=fun z:Fin C.size × Bool=>raw C z.1 z.2))
  omega

end PEqualNP.Outside.L_meta_8528.Bank
