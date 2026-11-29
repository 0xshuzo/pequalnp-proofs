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
def choice (A B D : Finset V) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B, ∃ d ∈ D, ¬graph.Adj a b ∧ ¬graph.Adj a d ∧ ¬graph.Adj b d

theorem rot {A B D : Finset V} (h : choice B D A) : choice A B D := by
  obtain ⟨b,hb,d,hd,a,ha,n1,n2,n3⟩ := h
  exact ⟨a,ha,b,hb,d,hd,fun j=>n2 j.symm,fun j=>n3 j.symm,n1⟩

def wing (A : Finset V) (t : Bool) := A.filter (fun v=>color v=t)

lemma majority (A : Finset V) (big : 3≤A.card) : ∃t:Bool,2≤(wing A t).card := by
  have sum := Finset.card_filter_add_card_filter_not (s:=A) (fun v=>color v=true)
  have eq : A.filter (fun v=>¬color v=true) = wing A false := by
    ext v
    cases h : color v <;> simp [wing,h]
  rw [eq] at sum
  change (wing A true).card + (wing A false).card = A.card at sum
  by_cases yes : 2≤(wing A true).card
  · exact ⟨true,yes⟩
  · exact ⟨false,by omega⟩

lemma sameColour {a b:V} (h:color a=color b) : ¬graph.Adj a b :=
  fun j=>(adj_color (edge_iff _ _ |>.mp j)) h

theorem twoMajor (A B D : Finset V) (t:Bool) (a2:2≤(wing A t).card)
    (b2:2≤(wing B t).card) (d3:3≤D.card) : choice A B D := by
  classical
  obtain ⟨a,ha,x,hx,ax⟩ := Finset.one_lt_card.mp (show 1<(wing A t).card by omega)
  obtain ⟨b,hb,y,hy,b_y⟩ := Finset.one_lt_card.mp (show 1<(wing B t).card by omega)
  have few : ((hood a ∩ hood x) ∪ (hood b ∩ hood y)).card ≤ 2 :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add (commonBound a x ax) (commonBound b y b_y))
  have out : ∃d∈D,d∉((hood a ∩ hood x) ∪ (hood b ∩ hood y)) := by
    by_contra! no
    have le := Finset.card_le_card (show D ⊆ _ from fun d hd=>no d hd)
    omega
  obtain ⟨d,hd,out⟩ := out
  have selectTwo (p q:V) (out: d∉hood p ∩ hood q) :
      ∃ r:V, (r=p ∨ r=q) ∧ ¬graph.Adj r d := by
    by_cases yes : graph.Adj p d
    · refine ⟨q,Or.inr rfl,?_⟩
      intro qd
      exact out (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,yes⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,qd⟩⟩)
    · exact ⟨p,Or.inl rfl,yes⟩
  obtain ⟨v,vchoice,vd⟩ := selectTwo a x (fun h=>out (Finset.mem_union_left _ h))
  obtain ⟨w,wchoice,wd⟩ := selectTwo b y (fun h=>out (Finset.mem_union_right _ h))
  have av : v∈wing A t := vchoice.elim (fun e=> e.symm ▸ ha) (fun e=> e.symm ▸ hx)
  have bw : w∈wing B t := wchoice.elim (fun e=> e.symm ▸ hb) (fun e=> e.symm ▸ hy)
  obtain ⟨av,vt⟩ := Finset.mem_filter.mp av
  obtain ⟨bw,wt⟩ := Finset.mem_filter.mp bw
  exact ⟨v,av,w,bw,d,hd,sameColour (vt.trans wt.symm),vd,wd⟩

theorem triple (A B D : Finset V) (a:3≤A.card) (b:3≤B.card) (d:3≤D.card) :
    choice A B D := by
  obtain ⟨x,hx⟩ := majority A a
  obtain ⟨y,hy⟩ := majority B b
  obtain ⟨z,hz⟩ := majority D d
  by_cases e:x=y
  · subst y; exact twoMajor A B D x hx hy d
  by_cases f:y=z
  · subst z; exact rot (twoMajor B D A y hy hz a)
  have g:z=x := by cases x <;> cases y <;> cases z <;> simp_all
  subst z
  exact rot (rot (twoMajor D A B x hz hx b))

end PEqualNP.Outside.L_meta_8528.Raw
namespace PEqualNP.Outside.L_meta_8528.Raw
open PEqualNP.AndCount
def pick (C:AndCountCircuit 42) (v:V) (j:Fin C.size) : Bool := decide (v∈C.leftVars j)
lemma readIndex (C:AndCountCircuit 42) {v:V} {j:Fin C.size} {s:Bool}
    (contains : v∈raw C j s) : j∈readers C v := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  cases s
  · exact Or.inr contains
  · exact Or.inl contains
lemma readAt (C:AndCountCircuit 42) {v:V} {j:Fin C.size} (hj:j∈readers C v) :
    v∈raw C j (pick C v j) := by
  obtain h|h := (Finset.mem_filter.mp hj).2
  · simpa [pick,h,raw] using h
  · by_cases z:v∈C.leftVars j
    · simpa [pick,z,raw] using z
    · simpa [pick,z,raw] using h
lemma readSide (C:AndCountCircuit 42) (dis:∀i,Disjoint (C.leftVars i) (C.rightVars i))
    {v:V} {j:Fin C.size} {s:Bool} (mem:v∈raw C j s) : s=pick C v j := by
  cases s
  · have no : v∉C.leftVars j := fun h=>Finset.disjoint_left.mp (dis j) h mem
    simp [pick,no]
  · change v∈C.leftVars j at mem
    simp [pick,mem]

lemma isolated (w:V) : independent {w} := by
  intro x hx y hy
  have h : x=w := Finset.mem_singleton.mp hx
  have g : y=w := Finset.mem_singleton.mp hy
  rw [h,g]
  exact graph.loopless.irrefl _
lemma joinInd {s:Finset V} {x:V} (hs:independent s) (ok:∀a∈s,¬graph.Adj x a) :
    independent (insert x s) := by
  intro a ha b hb e
  rcases Finset.mem_insert.mp ha with rfl|ah <;> rcases Finset.mem_insert.mp hb with rfl|bh
  · exact graph.loopless.irrefl _ e
  · exact ok _ bh e
  · exact ok _ ah e.symm
  · exact hs _ ah _ bh e
theorem markedPort (C : AndCountCircuit 42) (correct:C.Computes graph)
    (dis:∀i,Disjoint (C.leftVars i) (C.rightVars i)) (v w:V) (edge:graph.Adj v w)
    (few:(readers C v).card≤4) (j:Fin C.size) (s:Bool)
    (mark:raw C j s={v,w}) :
    ∃ i:Fin C.size,i≠j ∧ v∈raw C i (pick C v i) ∧ ((raw C i (pick C v i)) \ hood w).card≤2 := by
  classical
  have vj : v∈raw C j s := by rw [mark]; simp
  have wj : w∈raw C j s := by rw [mark]; simp
  have away : v≠w := fun e=>by subst w; exact graph.loopless.irrefl v edge
  let R := (readers C v).erase j
  have rsize : R.card≤3 := by
    have h := Finset.card_erase_add_one (readIndex C vj)
    change ((readers C v).erase j).card≤3
    omega
  obtain ⟨k,t,vt,disj⟩ := separates_all C correct dis v few {w} (isolated w) (by simpa using away)
  have kj : k≠j := by
    rintro rfl
    have eq := (readSide C dis vt).trans (readSide C dis vj).symm
    exact Finset.disjoint_left.mp disj (eq.symm ▸ wj) (by simp)
  let base : R := ⟨k,Finset.mem_erase.mpr ⟨kj,readIndex C vt⟩⟩
  letI : Nonempty R := ⟨base⟩
  let toIndex (q:R) : Fin 3 := Fin.castLE (by simpa using rsize : Fintype.card R ≤ 3) (Fintype.equivFin R q)
  have inx : Function.Injective toIndex := by
    intro a b e
    apply (Fintype.equivFin R).injective
    have h : (toIndex a).val = (toIndex b).val := congrArg (fun i : Fin 3 => i.val) e
    exact Fin.ext h
  let fromIndex : Fin 3 → R := Function.invFun toIndex
  have back (a:R) : fromIndex (toIndex a)=a := Function.leftInverse_invFun inx a
  let A (q:R) := raw C q.val (pick C v q.val) \ hood w
  by_contra! no
  have large (q:R) : 3≤(A q).card := by
    obtain ⟨ne,hq⟩ := Finset.mem_erase.mp q.property
    exact no q.val ne (readAt C hq)
  obtain ⟨a,ha,b,hb,d,hd,ab,ad,bd⟩ := triple (A (fromIndex 0)) (A (fromIndex 1))
    (A (fromIndex 2)) (large _) (large _) (large _)
  let B : Finset V := {a,b,d,w}
  have outside (q:R) {x:V} (hx:x∈A q) : ¬graph.Adj w x := by
    intro e
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩)
  have aa := outside _ ha
  have bb := outside _ hb
  have dd := outside _ hd
  have bInd : independent B := by
    apply joinInd (x:=a)
    · apply joinInd (x:=b)
      · apply joinInd (isolated w)
        simpa using (show ¬graph.Adj d w from fun e=>dd e.symm)
      · intro z hz
        simp only [Finset.mem_insert,Finset.mem_singleton] at hz
        rcases hz with rfl|rfl
        · exact bd
        · exact fun e=>bb e.symm
    · intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl
      · exact ab
      · exact ad
      · exact fun e=>aa e.symm
  have vOut : v∉B := by
    intro hv
    simp only [B,Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with h|h|h|h
    · exact aa (h ▸ edge.symm)
    · exact bb (h ▸ edge.symm)
    · exact dd (h ▸ edge.symm)
    · exact away h
  obtain ⟨i,u,vi,clear⟩ := separates_all C correct dis v few B bInd vOut
  by_cases ij:i=j
  · subst j
    have eq := (readSide C dis vi).trans (readSide C dis vj).symm
    exact Finset.disjoint_left.mp clear (eq.symm ▸ wj) (by simp [B])
  · let q:R := ⟨i,Finset.mem_erase.mpr ⟨ij,readIndex C vi⟩⟩
    have feed : ∀ n:Fin 3, ∃z∈B,z∈A (fromIndex n) := by
      intro n
      fin_cases n
      · exact ⟨a,by simp [B],ha⟩
      · exact ⟨b,by simp [B],hb⟩
      · exact ⟨d,by simp [B],hd⟩
    obtain ⟨z,zb,zA⟩ := feed (toIndex q)
    rw [back] at zA
    have zr := (Finset.mem_sdiff.mp zA).1
    rw [readSide C dis vi] at clear
    exact Finset.disjoint_left.mp clear zr zb
end PEqualNP.Outside.L_meta_8528.Raw
