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
def good (f:V→V) (a:V) : Prop := graph.Adj a (f a)
instance (f:V→V) (a:V) : Decidable (good f a) := by unfold good; infer_instance

theorem block (B:Finset V) (f:V→V) (distinct : Set.InjOn f (↑B : Set V))
    (crossing:∀a∈B,∀b∈B,a≠b → graph.Adj a (f b)) :
    B.card + (B.filter (good f)).card≤3 := by
  classical
  let M := B.filter (good f)
  by_cases two : 2≤B.card
  · obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp two
    have neq : f a≠f b := fun e=>ab (distinct ha hb e)
    have hsmall : ∀S:Finset V, (∀x∈S,graph.Adj x (f a) ∧ graph.Adj x (f b)) → S.card≤1 := by
      intro S mem
      apply le_trans (Finset.card_le_card (show S⊆hood (f a) ∩ hood (f b) from ?_)) (commonBound _ _ neq)
      intro x hx
      obtain ⟨ea,eb⟩ := mem x hx
      exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,ea.symm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,eb.symm⟩⟩
    have size : B.card ≤ 3 := by
      have val := hsmall ((B.erase a).erase b) (by
        intro x hx
        obtain ⟨xb,xh⟩ := Finset.mem_erase.mp hx
        obtain ⟨xa,h⟩ := Finset.mem_erase.mp xh
        exact ⟨crossing x h a ha xa,crossing x h b hb xb⟩)
      have one := Finset.card_erase_add_one ha
      have two := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨ab.symm,hb⟩ : b∈B.erase a)
      omega
    have marked : M.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro x hx y hy
      by_contra! xy
      obtain ⟨hx,xmark⟩ := Finset.mem_filter.mp hx
      obtain ⟨hy,ymark⟩ := Finset.mem_filter.mp hy
      have all : B⊆hood (f x) ∩ hood (f y) := by
        intro u hu
        have member (v:V) (hv:v∈B) (mark:good f v) : u∈hood (f v) := by
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_univ _,?_⟩
          by_cases eq:u=v
          · subst u; exact mark.symm
          · exact (crossing u hu v hv eq).symm
        exact Finset.mem_inter.mpr ⟨member x hx xmark,member y hy ymark⟩
      have atMost := (Finset.card_le_card all).trans (commonBound _ _ (fun h=> xy (distinct hx hy h)))
      omega
    by_cases positive : M.Nonempty
    · obtain ⟨v,vm⟩ := positive
      obtain ⟨vh,vmark⟩ := Finset.mem_filter.mp vm
      obtain ⟨y,hy,yv⟩ : ∃y∈B,y≠v := by
        by_contra! no
        have sm : B⊆{v} := fun x h=>Finset.mem_singleton.mpr (no x h)
        have cap := Finset.card_le_card sm
        simp at cap
        omega
      have all : B.erase y⊆hood (f v) ∩ hood (f y) := by
        intro u hu
        obtain ⟨uy,h⟩ := Finset.mem_erase.mp hu
        have vEdge : graph.Adj u (f v) := by
          by_cases eq:u=v
          · subst u; exact vmark
          · exact crossing u h v vh eq
        exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,vEdge.symm⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,(crossing u h y hy uy).symm⟩⟩
      have bound := (Finset.card_le_card all).trans (commonBound _ _ (fun z=>yv (distinct hy vh z.symm)))
      have pay := Finset.card_erase_add_one hy
      change B.card+M.card≤3
      omega
    · have empty := Finset.not_nonempty_iff_eq_empty.mp positive
      change B.card+M.card≤3
      simpa [empty] using size
  · have p := Finset.card_filter_le B (good f)
    omega

theorem nineBlocks (T:Finset V) (blocks:Finset (Finset V)) (f:V→V) (size:T.card=21)
    (marks:4≤(T.filter (good f)).card) (cover:T⊆blocks.biUnion id)
    (bi:∀B∈blocks,Set.InjOn f (↑B : Set V))
    (ok:∀B∈blocks,∀a∈B,∀b∈B,a≠b → graph.Adj a (f b)) : 9≤blocks.card := by
  classical
  have allT := (Finset.card_le_card cover).trans (Finset.card_biUnion_le (s:=blocks) (t:=id))
  have sub : T.filter (good f) ⊆ blocks.biUnion (fun B=> B.filter (good f)) := by
    intro x hx
    obtain ⟨h,m⟩ := Finset.mem_filter.mp hx
    obtain ⟨b,hb,xb⟩ := Finset.mem_biUnion.mp (cover h)
    exact Finset.mem_biUnion.mpr ⟨b,hb,Finset.mem_filter.mpr ⟨xb,m⟩⟩
  have allM := (Finset.card_le_card sub).trans (Finset.card_biUnion_le (s:=blocks) (t:=fun B=>B.filter (good f)))
  have sum := Finset.sum_le_sum (fun B (h:B∈blocks)=>block B f (bi B h) (ok B h))
  rw [Finset.sum_add_distrib] at sum
  have counted (bs:Finset (Finset V)) : (∑_B∈bs,(3:Nat))=3*bs.card := by
    induction bs using Finset.induction_on with
    | empty => simp
    | @insert x xs h ih => rw [Finset.sum_insert h,Finset.card_insert_of_notMem h,ih]; omega
  rw [counted] at sum
  change T.card≤∑ B∈blocks,B.card at allT
  omega
end PEqualNP.Outside.L_meta_8528.Raw
namespace PEqualNP.Outside.L_meta_8528.Raw
open PEqualNP.AndCount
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

theorem physicalBlocks (C:AndCountCircuit 42) (correct:C.Computes graph)
    (dis:∀ i,Disjoint (C.leftVars i) (C.rightVars i)) (few:∀v,(readers C v).card≤4)
    (T:Finset V) (blocks:Finset (Finset V)) (f:V→V) (size:T.card=21)
    (marks:4≤(T.filter (good f)).card) (cover:T⊆blocks.biUnion id)
    (bi:∀B∈blocks,Set.InjOn f (↑B : Set V))
    (neq:∀B∈blocks,∀v∈B,v≠f v)
    (layout:∀B∈blocks,∀v∈B,∀i s,v∈raw C i s → f v∈raw C i s ∨ B⊆raw C i s) :
    9≤blocks.card := by
  apply nineBlocks T blocks f size marks cover bi
  intro B hB a ha b hb ab
  apply twoDistinguish C correct dis b (f b) a (neq B hB b hb) ab.symm (few b)
  intro i s mem
  exact (layout B hB b hb i s mem).imp_right (fun sub=>sub ha)
end PEqualNP.Outside.L_meta_8528.Raw
