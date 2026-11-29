import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_8528.Raw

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
end PEqualNP.Outside.L_meta_8528.Raw
namespace PEqualNP.Outside.L_meta_8528.Raw
open PEqualNP.AndCount
def shore (b:Bool) (S:Finset V) := S.filter (fun x=>color x=b)
theorem shoreSplit (S:Finset V) : (shore true S).card+(shore false S).card=S.card := by
  have sum := Finset.card_filter_add_card_filter_not (s:=S) (fun v=>color v=true)
  have eq : S.filter (fun v=>¬color v=true) = shore false S := by
    ext v
    cases h : color v <;> simp [shore,h]
  simpa only [eq,shore] using sum
def privateCells (b:Bool) (S:Finset V) := if (shore b S).card=1 then shore b S else ∅
def priv (S:Finset V) := privateCells true S ∪ privateCells false S
def one (n:Nat) : Nat := if n=1 then 1 else 0
lemma cost (S:Finset V) : (priv S).card≤one (shore true S).card+one (shore false S).card := by
  have eq (b:Bool) : (privateCells b S).card=one (shore b S).card := by
    by_cases h:(shore b S).card=1 <;> simp [privateCells,one,h]
  exact (Finset.card_union_le _ _).trans (le_of_eq (congrArg₂ Nat.add (eq true) (eq false)))
lemma privateSide (C:AndCountCircuit 42) (correct:C.Computes graph)
    (dis:∀i,Disjoint (C.leftVars i) (C.rightVars i)) (v:V) (few:(readers C v).card≤4) :
    ∃i s,v∈priv (raw C i s) := by
  classical
  let I := (shore (color v) Finset.univ).erase v
  have indep : independent I := by
    intro a ha b hb
    have ea := (Finset.mem_filter.mp (Finset.mem_erase.mp ha).2).2
    have eb := (Finset.mem_filter.mp (Finset.mem_erase.mp hb).2).2
    exact fun edge=> (adj_color ((edge_iff _ _).mp edge)) (ea.trans eb.symm)
  obtain ⟨i,s,mem,clear⟩ := separates_all C correct dis v few I indep (Finset.notMem_erase _ _)
  have eq : shore (color v) (raw C i s)={v} := by
    ext y
    simp only [shore,Finset.mem_filter,Finset.mem_singleton]
    constructor
    · rintro ⟨yr,ys⟩
      by_contra ne
      exact Finset.disjoint_left.mp clear yr (Finset.mem_erase.mpr ⟨ne,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ys⟩⟩)
    · rintro rfl
      exact ⟨mem,rfl⟩
  have pc : v∈privateCells (color v) (raw C i s) := by simp [privateCells,eq]
  refine ⟨i,s,?_⟩
  cases c:color v
  · exact Finset.mem_union_right _ (c ▸ pc)
  · exact Finset.mem_union_left _ (c ▸ pc)

def rawFlags (A B:Finset V) : Finset (V×V) := (A ×ˢ B).filter (fun x=>graph.Adj x.1 x.2)
lemma crossCap (A B:Finset V) (a:A.card≤3) (b:B.card≤3) :
    (rawFlags A B).card ≤ min 8 (A.card*B.card) := by
  classical
  have product := Finset.card_filter_le (A ×ˢ B) (fun x=>graph.Adj x.1 x.2)
  rw [Finset.card_product] at product
  apply le_min _ product
  by_contra! too
  have cuts : A.card=3 ∧ B.card=3 ∧ (rawFlags A B).card=9 := by
    change (rawFlags A B).card ≤ A.card * B.card at product
    interval_cases A.card <;> interval_cases B.card <;> norm_num at * <;> omega
  have equal : rawFlags A B = A ×ˢ B := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by simp [cuts.1,cuts.2.1,cuts.2.2])
  obtain ⟨u,hu,v,hv,uv⟩ := Finset.one_lt_card.mp (show 1<A.card by omega)
  have sub : B⊆hood u ∩ hood v := by
    intro z hz
    have each (x:V) (hx:x∈A): z∈hood x := by
      have mem : (x,z) ∈ rawFlags A B := equal.symm ▸ Finset.mem_product.mpr ⟨hx,hz⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp mem).2⟩
    exact Finset.mem_inter.mpr ⟨each u hu,each v hv⟩
  have final := (Finset.card_le_card sub).trans (commonBound u v uv)
  omega

def births (A B:Finset V) := rawFlags (shore true A) (shore false B) ∪ rawFlags (shore true B) (shore false A)
set_option maxHeartbeats 1000000 in
theorem numeric : ∀a b c d:Fin 4,a.val+b.val≤3 → c.val+d.val≤3 →
    2*(min 8 (a.val*d.val)+min 8 (c.val*b.val))+3*(one a.val+one b.val+(one c.val+one d.val)) ≤16 := by decide +kernel
theorem amount (A B:Finset V) (wa:A.card≤3) (wb:B.card≤3) :
    2*(births A B).card + 3*((priv A).card+(priv B).card) ≤16 := by
  let a := (shore true A).card
  let b := (shore false A).card
  let c := (shore true B).card
  let d := (shore false B).card
  have ab : a+b≤3 := (shoreSplit A).le.trans wa
  have cd : c+d≤3 := (shoreSplit B).le.trans wb
  have aa := crossCap (shore true A) (shore false B) (by change a≤3; omega) (by change d≤3; omega)
  have bb := crossCap (shore true B) (shore false A) (by change c≤3; omega) (by change b≤3; omega)
  have hits := Finset.card_union_le (rawFlags (shore true A) (shore false B)) (rawFlags (shore true B) (shore false A))
  change (births A B).card≤_ at hits
  change _≤min 8 (a*d) at aa
  change _≤min 8 (c*b) at bb
  have pa : (priv A).card≤one a+one b := cost A
  have pb : (priv B).card≤one c+one d := cost B
  have low := numeric ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨d,by omega⟩ ab cd
  change 2*(min 8 (a*d)+min 8 (c*b))+3*(one a+one b+(one c+one d))≤16 at low
  omega
end PEqualNP.Outside.L_meta_8528.Raw
