import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_8526_aux.Raw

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
end PEqualNP.Outside.L_meta_8526_aux.Raw
namespace PEqualNP.Outside.L_meta_8526_aux.Raw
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

end PEqualNP.Outside.L_meta_8526_aux.Raw
namespace PEqualNP.Outside.L_meta_8526_aux.Raw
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
end PEqualNP.Outside.L_meta_8526_aux.Raw
namespace PEqualNP.Outside.L_meta_8526_aux.Raw
open PEqualNP.AndCount
def every4 (i j k l : Fin 4) := ∀ n : Fin 4, n=i ∨ n=j ∨ n=k ∨ n=l
instance {i j k l : Fin 4} : Decidable (every4 i j k l) := by unfold every4; infer_instance

def pat3 (g : Fin 4 → Bool → Bool) := ∃i j k l : Fin 4, every4 i j k l ∧
  ∃t : Bool, g i t=true ∧ g j t=true ∧ g k t=true
def pat2 (g : Fin 4 → Bool → Bool) := ∃i j k l : Fin 4, every4 i j k l ∧
  g i false=false ∧ g j false=false ∧ g k true=false ∧ g l true=false
instance {g : Fin 4 → Bool → Bool} : Decidable (pat3 g) := by unfold pat3; infer_instance
instance {g : Fin 4 → Bool → Bool} : Decidable (pat2 g) := by unfold pat2; infer_instance
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem classify : ∀ g : Fin 4 → Bool → Bool, (∀i, g i false=true ∨ g i true=true) →
    pat3 g ∨ pat2 g := by decide +kernel

def hits (I A : Finset V) := ∃x∈I,x∈A
def joint (A B D E : Finset V) := ∃ I : Finset V, independent I ∧
  hits I A ∧ hits I B ∧ hits I D ∧ hits I E
lemma buildJoint {A B D E : Finset V} {a b d e : V} (aa:a∈A) (bb:b∈B) (dd:d∈D) (ee:e∈E)
    (ab:¬graph.Adj a b) (ad:¬graph.Adj a d) (ae:¬graph.Adj a e)
    (bd:¬graph.Adj b d) (be:¬graph.Adj b e) (de:¬graph.Adj d e) : joint A B D E := by
  have ide : independent {d,e} := joinInd (isolated e) (by simpa using de)
  have ibe : independent {b,d,e} := joinInd ide (by simpa using ⟨bd,be⟩)
  have iae : independent {a,b,d,e} := joinInd ibe (by simpa using ⟨ab,ad,ae⟩)
  exact ⟨_,iae,⟨a,by simp,aa⟩,⟨b,by simp,bb⟩,⟨d,by simp,dd⟩,⟨e,by simp,ee⟩⟩
lemma threeMajor (A B D E : Finset V) (t:Bool) (ha:2≤(wing A t).card)
    (hb:2≤(wing B t).card) (hd:2≤(wing D t).card) (he:4≤E.card) : joint A B D E := by
  classical
  obtain ⟨a,aa,a',aa',da⟩ := Finset.one_lt_card.mp (show 1<(wing A t).card by omega)
  obtain ⟨b,bb,b',bb',db⟩ := Finset.one_lt_card.mp (show 1<(wing B t).card by omega)
  obtain ⟨d,dd,d',dd',ds⟩ := Finset.one_lt_card.mp (show 1<(wing D t).card by omega)
  let H := ((hood a ∩ hood a') ∪ (hood b ∩ hood b')) ∪ (hood d ∩ hood d')
  have bound : H.card≤3 := by
    have h1 := Finset.card_union_le (hood a∩hood a') (hood b∩hood b')
    have h2 := Finset.card_union_le ((hood a∩hood a')∪(hood b∩hood b')) (hood d∩hood d')
    have h3 := commonBound a a' da
    have h4 := commonBound b b' db
    have h5 := commonBound d d' ds
    dsimp [H]
    omega
  have outside : ∃e∈E,e∉H := by
    by_contra! h
    have h' := Finset.card_le_card (show E⊆H from h)
    omega
  obtain ⟨e,ee,out⟩ := outside
  have choose {S : Finset V} {x y : V} (xx:x∈wing S t) (yy:y∈wing S t) (away:e∉hood x∩hood y) :
      ∃u∈S,color u=t ∧ ¬graph.Adj u e := by
    obtain ⟨dx,cx⟩:=Finset.mem_filter.mp xx
    obtain ⟨dy,cy⟩:=Finset.mem_filter.mp yy
    by_cases h : graph.Adj x e
    · refine ⟨y,dy,cy,fun he => away (Finset.mem_inter.mpr ⟨?_,?_⟩)⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
    · exact ⟨x,dx,cx,h⟩
  have outs : (e∉hood a∩hood a' ∧ e∉hood b∩hood b') ∧ e∉hood d∩hood d' := by
    simpa [H,not_or] using out
  obtain ⟨x,xs,xc,xe⟩:=choose aa aa' outs.1.1
  obtain ⟨y,ys,yc,ye⟩:=choose bb bb' outs.1.2
  obtain ⟨z,zs,zc,ze⟩:=choose dd dd' outs.2
  exact buildJoint xs ys zs ee (sameColour (xc.trans yc.symm)) (sameColour (xc.trans zc.symm)) xe
    (sameColour (yc.trans zc.symm)) ye ze

lemma wingSum (A:Finset V) : (wing A true).card+(wing A false).card=A.card := by
  have h := Finset.card_filter_add_card_filter_not (s:=A) (fun v=>color v=true)
  have eq : A.filter (fun v=>¬color v=true) = wing A false := by
    ext v
    cases e : color v <;> simp [wing,e]
  rw [eq] at h
  exact h
def twoThree := ∀ A B D E : Finset V,
  3≤(wing A true).card → 3≤(wing B true).card →
  3≤(wing D false).card → 3≤(wing E false).card → joint A B D E
theorem fourth (geo : twoThree) (S : Fin 4→Finset V) (big : ∀i,4≤(S i).card) :
    ∃I : Finset V, independent I ∧ ∀i,hits I (S i) := by
  let g := fun i t => decide (2≤(wing (S i) t).card)
  have any (i : Fin 4) : g i false=true ∨ g i true=true := by
    have z := wingSum (S i)
    have h := big i
    simp [g]
    omega
  have finish (i j k l:Fin 4) (scope:every4 i j k l) (h:joint (S i) (S j) (S k) (S l)) :
      ∃I : Finset V, independent I ∧ ∀i,hits I (S i) := by
    obtain ⟨I,ind,h1,h2,h3,h4⟩:=h
    refine ⟨I,ind,fun a => ?_⟩
    rcases scope a with rfl|rfl|rfl|rfl <;> assumption
  rcases classify g any with case1|case2
  · obtain ⟨i,j,k,l,scope,t,m1,m2,m3⟩:=case1
    exact finish i j k l scope (threeMajor _ _ _ _ t (of_decide_eq_true m1)
      (of_decide_eq_true m2) (of_decide_eq_true m3) (big l))
  · obtain ⟨i,j,k,l,scope,m1,m2,m3,m4⟩:=case2
    have pos (i:Fin 4) (h:g i false=false) : 3≤(wing (S i) true).card := by
      have hw := wingSum (S i)
      have hd := big i
      simp [g] at h
      omega
    have neg (i:Fin 4) (h:g i true=false) : 3≤(wing (S i) false).card := by
      have hw := wingSum (S i)
      have hd := big i
      simp [g] at h
      omega
    exact finish i j k l scope (geo _ _ _ _ (pos i m1) (pos j m2) (neg k m3) (neg l m4))

theorem narrowArm (geo : twoThree) (C : AndCountCircuit 42) (correct : C.Computes graph)
    (dis : ∀j,Disjoint (C.leftVars j) (C.rightVars j)) (v:V) (cap:(readers C v).card≤4) :
    ∃j s, v∈raw C j s ∧ (raw C j s).card≤4 := by
  classical
  by_contra! fail
  let R := readers C v
  obtain ⟨j,s,hj,_⟩ := separates_all C correct dis v cap ∅ (by intro a ha; simp at ha) (by simp)
  have rj : j∈R := readIndex C hj
  letI : Nonempty R := ⟨⟨j,rj⟩⟩
  let e := Fintype.equivFin R
  have pos : 0<Fintype.card R := Fintype.card_pos
  have lim : Fintype.card R≤4 := by simpa [R] using cap
  let idx (i:Fin 4) : R := e.symm ⟨i.val%Fintype.card R,Nat.mod_lt _ pos⟩
  have sur : Function.Surjective idx := by
    intro k
    refine ⟨⟨(e k).val,Nat.lt_of_lt_of_le (e k).isLt lim⟩,?_⟩
    simp [idx,Nat.mod_eq_of_lt (e k).isLt]
  let S (i:Fin 4) := (raw C (idx i).val (pick C v (idx i).val)).erase v
  have big (i:Fin 4) : 4≤(S i).card := by
    have a:=readAt C (idx i).property
    have b:=fail _ _ a
    simp only [S,Finset.card_erase_of_mem a]
    omega
  obtain ⟨I,ind,hit⟩ := fourth geo S big
  let W := I.erase v
  obtain ⟨q,t,qm,miss⟩:=separates_all C correct dis v cap W
    (fun a ha b hb=>ind a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)) (by simp [W])
  let k : R := ⟨q,readIndex C qm⟩
  obtain ⟨i,ei⟩ := sur k
  obtain ⟨a,ai,as'⟩:=hit i
  have qeq : (idx i).val=q := congrArg Subtype.val ei
  have am : a∈(raw C q (pick C v q)).erase v := by simpa [S,qeq] using as'
  obtain ⟨av,inc⟩:=Finset.mem_erase.mp am
  exact Finset.disjoint_left.mp miss ((readSide C dis qm).symm ▸ inc) (Finset.mem_erase.mpr ⟨av,ai⟩)
end PEqualNP.Outside.L_meta_8526_aux.Raw
