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
def escapes (C:AndCountCircuit 42) (v w:V) :=
  (readers C v).filter fun j=>w∉raw C j (pick C v j)
def residue (C:AndCountCircuit 42) (v w:V) (j:Fin C.size) :=
  (raw C j (pick C v j)).filter fun x=>x≠v ∧ ¬graph.Adj w x

theorem escapeTest (C:AndCountCircuit 42) (correct:C.Computes graph)
    (dis:∀i,Disjoint (C.leftVars i) (C.rightVars i)) {v w:V} (ne:v≠w)
    (few:(readers C v).card≤4) (I:Finset V) (free:independent I)
    (ok:∀x∈I,x≠v ∧ ¬graph.Adj w x) :
    ∃j∈escapes C v w, Disjoint (residue C v w j) I := by
  have full : independent (insert w I) := joinInd free (fun x hx=>(ok x hx).2)
  have miss : v∉insert w I := by
    intro h
    rcases Finset.mem_insert.mp h with e|hi
    · exact ne e
    · exact (ok v hi).1 rfl
  obtain ⟨j,s,hv,clr⟩:=separates_all C correct dis v few _ full miss
  rw [readSide C dis hv] at clr hv
  refine ⟨j,Finset.mem_filter.mpr ⟨readIndex C hv,?_⟩,?_⟩
  · intro h
    exact Finset.disjoint_left.mp clr h (by simp)
  · apply Finset.disjoint_left.mpr
    intro x h hI
    exact Finset.disjoint_left.mp clr (Finset.mem_filter.mp h).1 (Finset.mem_insert_of_mem hI)

theorem twoChoices (A B:Finset V) (twoA:2≤A.card) (twoB:2≤B.card) :
    ∃a∈A,∃b∈B,¬graph.Adj a b := by
  by_contra! h
  obtain ⟨a,ha,c,hc,ac⟩:=Finset.one_lt_card.mp (show 1<A.card by omega)
  have sub : B⊆hood a ∩ hood c := by
    intro b hb
    exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h a ha b hb⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,h c hc b hb⟩⟩
  have lim := (Finset.card_le_card sub).trans (commonBound a c ac)
  omega

theorem smallEscape (C:AndCountCircuit 42) (correct:C.Computes graph)
    (dis:∀i,Disjoint (C.leftVars i) (C.rightVars i)) {v w:V} (ne:v≠w)
    (few:(readers C v).card≤4) (j:Fin C.size) (s:Bool) (hv:v∈raw C j s) (hw:w∈raw C j s) :
    ∃i∈escapes C v w, (residue C v w i).card < (escapes C v w).card := by
  classical
  let R:=escapes C v w
  let A:=residue C v w
  have sub : R⊆(readers C v).erase j := by
    intro k hk
    obtain ⟨kr,kw⟩ := Finset.mem_filter.mp hk
    apply Finset.mem_erase.mpr
    refine ⟨?_,kr⟩
    rintro rfl
    rw [readSide C dis hv] at hw
    exact kw hw
  have c := Finset.card_erase_add_one (readIndex C hv)
  have le := Finset.card_le_card sub
  have low : R.card≤3 := by omega
  have test (I:Finset V) (ind:independent I)
      (fresh:∀x∈I,∃i,x∈A i) (hits:∀i∈R,∃x∈I,x∈A i) : False := by
    have ok (x:V) (hx:x∈I) : x≠v ∧ ¬graph.Adj w x := by
      obtain ⟨i,hi⟩:=fresh x hx
      exact (Finset.mem_filter.mp hi).2
    obtain ⟨k,hk,hdis⟩:=escapeTest C correct dis ne few I ind ok
    obtain ⟨x,hi,hx⟩:=hits k hk
    exact Finset.disjoint_left.mp hdis hx hi
  change ∃i∈R,(A i).card<R.card
  by_contra! all
  have nonempty : R.Nonempty := by
    obtain ⟨k,hk,_⟩ := escapeTest C correct dis ne few ∅ (by intro x hx; simp at hx)
      (by intro x hx; simp at hx)
    exact ⟨k,hk⟩
  have pos := Finset.card_pos.mpr nonempty
  by_cases one:R.card=1
  · obtain ⟨k,eq⟩ := Finset.card_eq_one.mp one
    have kr:k∈R := by simp [eq]
    obtain ⟨x,hx⟩:=Finset.card_pos.mp (show 0<(A k).card from pos.trans_le (all k kr))
    apply test {x} (isolated x)
    · intro a ha
      simp only [Finset.mem_singleton] at ha
      exact ⟨k,ha.symm ▸ hx⟩
    · intro i hi
      have ik : i=k := by simpa [eq] using hi
      subst i
      exact ⟨x,by simp,hx⟩
  by_cases two:R.card=2
  · obtain ⟨k,l,kl,eq⟩ := Finset.card_eq_two.mp two
    have kr:k∈R:=by simp [eq]
    have lr:l∈R:=by simp [eq]
    obtain ⟨x,hx,y,hy,xy⟩:=twoChoices (A k) (A l) (two ▸ all k kr) (two ▸ all l lr)
    apply test {x,y} (joinInd (isolated y) (by intro a ha; simp only [Finset.mem_singleton] at ha; simpa [ha] using xy))
    · intro a ha
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact ⟨k,hx⟩
      · exact ⟨l,hy⟩
    · intro a ha
      rw [eq] at ha
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact ⟨x,by simp,hx⟩
      · exact ⟨y,by simp,hy⟩
  have three:R.card=3 := by omega
  letI : Nonempty R := ⟨⟨nonempty.choose,nonempty.choose_spec⟩⟩
  let f : R ≃ Fin 3 := (Fintype.equivFin R).trans (finCongr (by simpa using three))
  let atIdx (n:Fin 3) := A (f.symm n).val
  have big (n:Fin 3) : 3≤(atIdx n).card := three ▸ all _ (f.symm n).property
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := triple _ _ _ (big 0) (big 1) (big 2)
  have ind2 : independent {y,z} := joinInd (isolated z) (by simpa using yz)
  have ind3 : independent {x,y,z} := joinInd ind2 (by simpa using ⟨xy,xz⟩)
  apply test {x,y,z} ind3
  · intro a ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact ⟨_,hx⟩
    · exact ⟨_,hy⟩
    · exact ⟨_,hz⟩
  · intro i hi
    let a:R:=⟨i,hi⟩
    have h (n:Fin 3) : ∃u∈({x,y,z}:Finset V),u∈atIdx n := by
      fin_cases n
      · exact ⟨x,by simp,hx⟩
      · exact ⟨y,by simp,hy⟩
      · exact ⟨z,by simp,hz⟩
    simpa [atIdx,a] using h (f a)
end PEqualNP.Outside.L_meta_8526_aux.Raw
