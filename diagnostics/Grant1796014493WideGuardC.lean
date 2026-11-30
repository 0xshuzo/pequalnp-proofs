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
namespace PEqualNP.Outside.L_meta_8528.Product
open PEqualNP.AndCount PEqualNP.AndCount.AndCountCircuit
theorem fuel_witness {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) :
    ∀ (d : ℕ) (i : Fin C.size), C.gateValFuel U d i = true →
      ∃ k : Fin C.size, (∃ v ∈ C.leftVars k, v ∈ U) ∧ (∃ v ∈ C.rightVars k, v ∈ U) := by
  intro d
  induction d with
  | zero =>
    intro i h
    simp [AndCountCircuit.gateValFuel] at h
  | succ d ih =>
    intro i h
    simp only [AndCountCircuit.gateValFuel, Bool.and_eq_true,
      AndCountCircuit.sideTrue, decide_eq_true_eq] at h
    obtain ⟨hl, hr⟩ := h
    rcases hl with hl | ⟨j, _, _, hj⟩
    · rcases hr with hr | ⟨j, _, _, hj⟩
      · exact ⟨i, hl, hr⟩
      · exact ih j hj
    · exact ih j hj



theorem edgeCover {n:Nat} (G:SimpleGraph (Fin n)) (C:AndCountCircuit n)
    (_wf:C.WellFormed) (correct:C.Computes G) (out:C.outVars=∅)
    (dis:∀i,Disjoint (C.leftVars i) (C.rightVars i)) (u v:Fin n) (uv:G.Adj u v) :
    ∃ i, (u∈C.leftVars i ∧ v∈C.rightVars i) ∨ (v∈C.leftVars i ∧ u∈C.rightVars i) := by
  classical
  have ev := (correct {u,v}).mpr ⟨u,by simp,v,by simp,uv⟩
  simp only [AndCountCircuit.eval,decide_eq_true_eq,out,Finset.notMem_empty,false_and,
      exists_false,false_or] at ev
  obtain ⟨i,_,on⟩ := ev
  obtain ⟨j,⟨a,ha,ay⟩,⟨b,hb,by'⟩⟩ := fuel_witness C {u,v} C.size i on
  refine ⟨j,?_⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at ay by'
  rcases ay with rfl|rfl <;> rcases by' with rfl|rfl
  · exact False.elim (Finset.disjoint_left.mp (dis j) ha hb)
  · exact Or.inl ⟨ha,hb⟩
  · exact Or.inr ⟨ha,hb⟩
  · exact False.elim (Finset.disjoint_left.mp (dis j) ha hb)
end PEqualNP.Outside.L_meta_8528.Product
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
  change 8<(rawFlags A B).card at too
  have cuts : A.card=3 ∧ B.card=3 ∧ (rawFlags A B).card=9 := by
    change (rawFlags A B).card ≤ A.card * B.card at product
    have aa:A.card=3 := by
      by_contra ne
      have aa':A.card≤2:=by omega
      have h:A.card*B.card≤2*3:=Nat.mul_le_mul aa' b
      omega
    have bb:B.card=3 := by
      by_contra ne
      have bb':B.card≤2:=by omega
      have h:A.card*B.card≤3*2:=Nat.mul_le_mul a bb'
      omega
    rw [aa,bb] at product
    exact ⟨aa,bb,by omega⟩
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
namespace PEqualNP.Outside.L_meta_8528.Raw
open PEqualNP.AndCount
def flags : Finset (V×V) := (Finset.univ : Finset (V×V)).filter (fun x=>color x.1=true ∧ color x.2=false ∧ graph.Adj x.1 x.2)
set_option maxRecDepth 8000 in
theorem flagTotal : flags.card = 105 := by decide +kernel
def charge (C:AndCountCircuit 42) (i:Fin C.size) := 2*(births (C.leftVars i) (C.rightVars i)).card+
  3*((priv (C.leftVars i)).card+(priv (C.rightVars i)).card)
theorem mass (C:AndCountCircuit 42) (wf:C.WellFormed) (correct:C.Computes graph) (out:C.outVars=∅)
    (dis:∀i,Disjoint (C.leftVars i) (C.rightVars i)) (few:∀v,(readers C v).card≤4) :
    336≤∑i,charge C i := by
  classical
  let fs (i:Fin C.size) := births (C.leftVars i) (C.rightVars i)
  let us (i:Fin C.size) := priv (C.leftVars i) ∪ priv (C.rightVars i)
  have allF : flags⊆Finset.univ.biUnion fs := by
    rintro ⟨u,v⟩ huv
    obtain ⟨cu,cv,uv⟩ := (Finset.mem_filter.mp huv).2
    obtain ⟨i,ir⟩ := Product.edgeCover graph C wf correct out dis u v uv
    refine Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,?_⟩
    have hit (A B:Finset V) (a:u∈A) (b:v∈B) : (u,v)∈rawFlags (shore true A) (shore false B) :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨a,cu⟩,Finset.mem_filter.mpr ⟨b,cv⟩⟩,uv⟩
    rcases ir with ⟨a,b⟩ | ⟨a,b⟩
    · exact Finset.mem_union_left _ (hit _ _ a b)
    · exact Finset.mem_union_right _ (hit _ _ b a)
  have allU : (Finset.univ : Finset V) ⊆ Finset.univ.biUnion us := by
    intro v _
    obtain ⟨i,s,h⟩ := privateSide C correct dis v (few v)
    refine Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,?_⟩
    cases s
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ h
  have f := (Finset.card_le_card allF).trans (Finset.card_biUnion_le (s:=Finset.univ) (t:=fs))
  rw [flagTotal] at f
  have p := (Finset.card_le_card allU).trans (Finset.card_biUnion_le (s:=Finset.univ) (t:=us))
  have lim := Finset.sum_le_sum (s:=Finset.univ) (fun (i:Fin C.size) _=>Finset.card_union_le (priv (C.leftVars i)) (priv (C.rightVars i)))
  change 42≤∑i,(us i).card at p
  change (∑i,(us i).card) ≤ _ at lim
  have equality : (∑i,charge C i) = 2*(∑i,(fs i).card)+3*∑i,((priv (C.leftVars i)).card+(priv (C.rightVars i)).card) := by
    simp only [charge,fs,Nat.mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  rw [equality]
  omega

theorem wideGate (C:AndCountCircuit 42) (wf:C.WellFormed) (correct:C.Computes graph) (out:C.outVars=∅)
    (dis:∀i,Disjoint (C.leftVars i) (C.rightVars i)) (few:∀v,(readers C v).card≤4) (size:C.size=20) :
    ∃i,4≤(C.leftVars i).card ∨ 4≤(C.rightVars i).card := by
  by_contra! all
  have small (i:Fin C.size) (_:i∈(Finset.univ : Finset (Fin C.size))) : charge C i ≤16 :=
    amount _ _ (by have := (all i).1; omega) (by have := (all i).2; omega)
  have le := Finset.sum_le_sum small
  have value : (∑_i:Fin C.size,(16:Nat))=320 := by simp [size]
  rw [value] at le
  have large := mass C wf correct out dis few
  omega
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
theorem twoDistinguish (C:AndCountCircuit 42) (correct:C.Computes graph)
    (dis:∀ i,Disjoint (C.leftVars i) (C.rightVars i)) (v w u:V) (v_w:v≠w) (v_u:v≠u)
    (few:(readers C v).card≤4)
    (block:∀i s,v∈raw C i s → w∈raw C i s ∨ u∈raw C i s) : graph.Adj u w := by
  classical
  by_contra negative
  have neg : independent {u,w} := by
    intro a ha b hb e
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · exact graph.loopless.irrefl _ e
    · exact negative e
    · exact negative e.symm
    · exact graph.loopless.irrefl _ e
  obtain ⟨i,s,mem,clear⟩ := separates_all C correct dis v few {u,w} neg (by simp [v_w,v_u])
  cases block i s mem with
  | inl h => exact Finset.disjoint_left.mp clear h (by simp)
  | inr h => exact Finset.disjoint_left.mp clear h (by simp)

def hasSingleton (C:AndCountCircuit 42) (v:V) : Prop :=
  ∃ (i:Fin C.size) (b:Bool), raw C i b = {v}

theorem pairGuard (C:AndCountCircuit 42) (correct:C.Computes graph)
    (dis:∀i,Disjoint (C.leftVars i) (C.rightVars i)) (v:V)
    (fv:(readers C v).card≤2) (absent:¬hasSingleton C v)
    (j:Fin C.size) (s:Bool) (vj:v∈raw C j s) (big:3≤(raw C j s).card) :
    ∃ (k:Fin C.size) (t:Bool) (w:V), k≠j ∧ w≠v ∧
      raw C k t={v,w} ∧ ∀u∈raw C j s,u≠v → graph.Adj u w := by
  classical
  let A:=raw C j s
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0<(A.erase v).card by
    rw [Finset.card_erase_of_mem vj]; change 0<(raw C j s).card-1; omega)
  obtain ⟨uv,um⟩ := Finset.mem_erase.mp hu
  have f4:(readers C v).card≤4:= by omega
  obtain ⟨k,t,vk,clear⟩ := separates_all C correct dis v f4 {u} (isolated u) (by simpa using uv.symm)
  have kj:k≠j := by
    rintro rfl
    have ts:t=s := (readSide C dis vk).trans (readSide C dis vj).symm
    subst t
    exact Finset.disjoint_left.mp clear um (by simp)
  let R:=(readers C v).erase j
  have r1:R.card≤1 := by
    have h:=Finset.card_erase_add_one (readIndex C vj)
    change ((readers C v).erase j).card≤1
    omega
  have kr:k∈R:=Finset.mem_erase.mpr ⟨kj,readIndex C vk⟩
  have cross (w:V) (wk:w∈raw C k t) (wv:w≠v) (x:V) (xa:x∈A) (xv:x≠v) : graph.Adj x w := by
    apply twoDistinguish C correct dis v w x wv.symm xv.symm f4
    intro i b vi
    by_cases ij:i=j
    · subst i
      have bs:b=s := (readSide C dis vi).trans (readSide C dis vj).symm
      subst b
      exact Or.inr xa
    · have ik:=Finset.card_le_one.mp r1 i (Finset.mem_erase.mpr ⟨ij,readIndex C vi⟩) k kr
      subst i
      have bt:b=t := (readSide C dis vi).trans (readSide C dis vk).symm
      subst b
      exact Or.inl wk
  obtain ⟨w,wk,wv⟩ : ∃w∈raw C k t,w≠v := by
    by_contra! none
    exact absent ⟨k,t,Finset.ext (fun a=> by
      constructor
      · intro ah; exact Finset.mem_singleton.mpr (none a ah)
      · intro ah; rwa [Finset.mem_singleton.mp ah])⟩
  refine ⟨k,t,w,kj,wv,?_,cross w wk wv⟩
  ext a
  simp only [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro ak
    by_cases av:a=v
    · exact Or.inl av
    · right
      by_contra aw
      have sub:A.erase v⊆hood a ∩ hood w := by
        intro x hx
        obtain ⟨xv,xa⟩ := Finset.mem_erase.mp hx
        exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(cross a ak av x xa xv).symm⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,(cross w wk wv x xa xv).symm⟩⟩
      have le:=(Finset.card_le_card sub).trans (commonBound a w aw)
      rw [Finset.card_erase_of_mem vj] at le
      change (raw C j s).card-1≤1 at le
      omega
  · rintro (rfl|rfl)
    · exact vk
    · exact wk

theorem sevenForcesSingleton (C:AndCountCircuit 42) (correct:C.Computes graph)
    (dis:∀i,Disjoint (C.leftVars i) (C.rightVars i)) (v:V)
    (fv:(readers C v).card≤2) (j:Fin C.size) (s:Bool) (vj:v∈raw C j s)
    (big:7≤(raw C j s).card) : hasSingleton C v := by
  by_contra absent
  obtain ⟨k,t,w,_,_,_,cross⟩:=pairGuard C correct dis v fv absent j s vj (by omega)
  have sub:(raw C j s).erase v⊆hood w := by
    intro x hx
    obtain ⟨xv,xa⟩ := Finset.mem_erase.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(cross x xa xv).symm⟩
  have le:=Finset.card_le_card sub
  rw [deg,Finset.card_erase_of_mem vj] at le
  omega

theorem commonGuard (A:Finset V) (v v' w w':V) (vh:v∈A) (vh':v'∈A) (big:4≤A.card)
    (a:∀x∈A,x≠v → graph.Adj x w) (b:∀x∈A,x≠v' → graph.Adj x w') : w=w' := by
  by_contra diff
  let X:=A \ {v,v'}
  have few:X.card≤1 := by
    apply le_trans (Finset.card_le_card (show X⊆hood w ∩ hood w' from ?_)) (commonBound w w' diff)
    intro x hx
    obtain ⟨ax,no⟩ := Finset.mem_sdiff.mp hx
    have xn:x≠v∧x≠v' := by simpa using no
    exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(a x ax xn.1).symm⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(b x ax xn.2).symm⟩⟩
  have sub:A⊆X∪{v,v'} := by
    intro x hx
    by_cases h:x∈({v,v'}:Finset V)
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx,h⟩)
  have le:=(Finset.card_le_card sub).trans (Finset.card_union_le X {v,v'})
  have pair:({v,v'}:Finset V).card≤2 := by
    by_cases h:v=v'
    · simp [h]
    · simp [Finset.card_pair h]
  omega

theorem wideReaders (C:AndCountCircuit 42) (correct:C.Computes graph)
    (dis:∀i,Disjoint (C.leftVars i) (C.rightVars i)) (j:Fin C.size) (s:Bool)
    (wide:4≤(raw C j s).card) (T:Finset V) (sub:T⊆raw C j s)
    (count:∀v∈T,(readers C v).card≤2) (none:∀v∈T,¬hasSingleton C v)
    (nonempty:T.Nonempty) : ∃w:V,T.card≤(readers C w).card := by
  classical
  obtain ⟨v0,v0T⟩ := nonempty
  obtain ⟨_,_,w0,_,_,_,cross0⟩:=pairGuard C correct dis v0 (count _ v0T) (none _ v0T) j s (sub v0T) (by omega)
  have extract (v:T) : ∃(i:Fin C.size) (b:Bool), raw C i b={v.val,w0} ∧ v.val≠w0 := by
    obtain ⟨i,b,w,_,wv,value,cross⟩:=pairGuard C correct dis v.val (count _ v.property)
      (none _ v.property) j s (sub v.property) (by omega)
    have eq:=commonGuard (raw C j s) v.val v0 w w0 (sub v.property) (sub v0T) wide cross cross0
    subst w
    exact ⟨i,b,value,wv.symm⟩
  choose ix side sides different using extract
  have contains (v:T) : w0∈raw C (ix v) (side v) := by rw [sides v];simp
  let f (v:T) : readers C w0 := ⟨ix v,readIndex C (contains v)⟩
  have inj:Function.Injective f := by
    intro x y equal
    have h:ix x=ix y:=congrArg Subtype.val equal
    have hu:side x=side y:=(readSide C dis (contains x)).trans (by
      rw [h]; exact (readSide C dis (contains y)).symm)
    have sr:raw C (ix x) (side x)=raw C (ix y) (side y):=by rw [h,hu]
    have mem:x.val∈raw C (ix y) (side y) := by rw [←sr,sides x];simp
    rw [sides y] at mem
    exact Subtype.ext ((Finset.mem_insert.mp mem).resolve_right (by simpa using different x))
  refine ⟨w0,?_⟩
  simpa using Fintype.card_le_of_injective f inj

theorem twoReaderSingleton (C:AndCountCircuit 42) (wf:C.WellFormed) (correct:C.Computes graph)
    (out:C.outVars=∅) (dis:∀i,Disjoint (C.leftVars i) (C.rightVars i))
    (few:∀v,(readers C v).card≤2) (sz:C.size=20) : ∃v,hasSingleton C v := by
  classical
  have f4:∀v,(readers C v).card≤4:=fun v=>le_trans (few v) (by decide)
  obtain ⟨j,wide⟩ := wideGate C wf correct out dis f4 sz
  obtain ⟨s,w⟩ : ∃s:Bool,4≤(raw C j s).card := by
    cases wide with
    | inl q => exact ⟨true,q⟩
    | inr q => exact ⟨false,q⟩
  by_contra! none
  obtain ⟨u,card⟩:=wideReaders C correct dis j s w (raw C j s) (fun _ h=>h)
    (fun v _=>few v) (fun v _=>none v) (Finset.card_pos.mp (by omega))
  have f:=few u
  omega
end PEqualNP.Outside.L_meta_8528.Raw
