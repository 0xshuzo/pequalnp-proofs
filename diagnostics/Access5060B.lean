import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_5060.Overlap
variable {P L I : Type*} [Fintype P] [Fintype L] [Fintype I] [DecidableEq P] [DecidableEq L] [DecidableEq I]
def tags {V : Type*} [Fintype V] (R : V → Finset I) (i : I) := Finset.univ.filter fun p => i∈R p
theorem count (R : P → Finset I) (S : L → Finset I) (E : Finset (P×L)) (X : Finset P) (Y : Finset L)
    (edge : ∀ e∈E, (R e.1 ∩ S e.2).Nonempty)
    (left : ∀ p∈X, (R p).card=3) (right : ∀ l∈Y, (S l).card=3)
    (unionCap : ∀ p∈X,∀ l∈Y, (p,l)∉E → (R p∪S l).card ≤ 5) :
    E.card + (X.card*Y.card-(E ∩ X.product Y).card) ≤
      ∑ i : I,(tags R i).card*(tags S i).card := by
  classical
  let T := X.product Y
  let K (i : I) := (tags R i).product (tags S i)
  have joined (e : P×L) (out : e∉E) (inside : e∈T) : (R e.1 ∩ S e.2).Nonempty := by
    obtain ⟨px,ly⟩ := Finset.mem_product.mp inside
    have cap:=unionCap e.1 px e.2 ly out
    have sum:=Finset.card_union_add_card_inter (R e.1) (S e.2)
    rw [left _ px,right _ ly] at sum
    exact Finset.card_pos.mp (by omega)
  have cover : E∪T ⊆ Finset.univ.biUnion K := by
    intro e he
    have hit : (R e.1∩S e.2).Nonempty := by
      by_cases yes : e∈E
      · exact edge e yes
      · exact joined e yes ((Finset.mem_union.mp he).resolve_left yes)
    obtain ⟨i,ir,il⟩ := (show ∃ i,i∈R e.1 ∧ i∈S e.2 from by
      obtain ⟨i,mem⟩ := hit
      exact ⟨i,Finset.mem_inter.mp mem⟩)
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,ir⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,il⟩⟩⟩
  have large := Finset.card_le_card cover
  have upper := Finset.card_biUnion_le (s:=Finset.univ) (t:=K)
  have card : T.card=X.card*Y.card := Finset.card_product _ _
  have union := Finset.card_union_add_card_inter E T
  have sub : (E∩T).card≤T.card := Finset.card_le_card Finset.inter_subset_right
  have cost : (∑ i : I, (K i).card)=∑ i : I,(tags R i).card*(tags S i).card := by
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.card_product _ _
  change E.card+(X.card*Y.card-(E∩T).card) ≤ _
  rw [←cost]
  omega
end PEqualNP.Outside.L_meta_5060.Overlap

namespace PEqualNP.Outside.L_meta_8528.Donor

open PEqualNP.AndCount AndCountCircuit
open scoped BigOperators

abbrev V := Fin 42

def rel (v w : V) : Prop :=
  v.val < 21 ∧ 21 ≤ w.val ∧ (w.val + 21 - v.val) % 21 ∈ ([0,5,7,17,20] : List ℕ)

def plane : SimpleGraph V := SimpleGraph.fromRel rel

def adjDec (v w : V) : Decidable (plane.Adj v w) := by
  change Decidable (v ≠ w ∧ (rel v w ∨ rel w v))
  unfold rel
  infer_instance

def color (v : V) : Bool := decide (v.val < 21)

def part (b : Bool) : Finset V := Finset.univ.filter fun v => color v = b

def neighbors (v : V) : Finset V :=
  @Finset.filter V (plane.Adj v) (adjDec v) Finset.univ

lemma mem_neighbors {v w : V} : w ∈ neighbors v ↔ plane.Adj v w := by
  simp [neighbors]

lemma mem_part {b : Bool} {v : V} : v ∈ part b ↔ color v = b := by
  simp [part]

lemma part_card (b : Bool) : (part b).card = 21 := by
  cases b <;> decide

def neighborTable (v : V) : Finset V :=
  let f (d : ℕ) : V :=
    if v.val < 21 then Fin.ofNat 42 (21 + (v.val + d) % 21)
    else Fin.ofNat 42 ((v.val + 21 - d) % 21)
  {f 0, f 5, f 7, f 17, f 20}

lemma neighbors_table : ∀ v, neighbors v = neighborTable v := by decide +kernel

lemma table_degree : ∀ v, (neighborTable v).card = 5 := by decide +kernel

lemma degree (v : V) : (neighbors v).card = 5 := by
  rw [neighbors_table, table_degree]

lemma cross {v w : V} (edge : plane.Adj v w) : color v ≠ color w := by
  change v ≠ w ∧ (rel v w ∨ rel w v) at edge
  rcases edge.2 with e | e <;> simp [color, e.1, Nat.not_lt.mpr e.2.1]

lemma table_intersection : ∀ v w : V, v ≠ w →
    (neighborTable v ∩ neighborTable w).card = if color v = color w then 1 else 0 := by
  decide +kernel

lemma intersections (v w : V) (ne : v ≠ w) : (neighbors v ∩ neighbors w).card ≤ 1 := by
  rw [neighbors_table, neighbors_table, table_intersection v w ne]
  split <;> decide

lemma common_same (v w : V) (ne : v ≠ w) (col : color v = color w) :
    (neighbors v ∩ neighbors w).Nonempty := by
  apply Finset.card_pos.mp
  rw [neighbors_table, neighbors_table, table_intersection v w ne, ite_eq_left col]
  decide

lemma unique_common {v w a b : V} (vw : v ≠ w)
    (va : plane.Adj v a) (wa : plane.Adj w a)
    (vb : plane.Adj v b) (wb : plane.Adj w b) : a = b :=
  Finset.card_le_one.mp (intersections v w vw) a
    (Finset.mem_inter.mpr ⟨mem_neighbors.mpr va, mem_neighbors.mpr wa⟩) b
    (Finset.mem_inter.mpr ⟨mem_neighbors.mpr vb, mem_neighbors.mpr wb⟩)

lemma has_neighbor (v : V) : ∃ w, plane.Adj v w := by
  have h : 0 < (neighbors v).card := by rw [degree]; decide
  obtain ⟨w, hw⟩ := Finset.card_pos.mp h
  exact ⟨w, mem_neighbors.mp hw⟩

lemma avoids (v : V) (T : Finset V) (hcard : T.card ≤ 4) (hv : v ∉ T) :
    ∃ w, plane.Adj v w ∧ ∀ t ∈ T, ¬ plane.Adj t w := by
  classical
  by_contra! h
  have sub : neighbors v ⊆ T.biUnion (fun t => neighbors v ∩ neighbors t) := by
    intro w hw
    obtain ⟨t, ht, he⟩ := h w (mem_neighbors.mp hw)
    exact Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_inter.mpr ⟨hw, mem_neighbors.mpr he⟩⟩
  have bound : (neighbors v).card ≤ ∑ t ∈ T, (neighbors v ∩ neighbors t).card :=
    (Finset.card_le_card sub).trans Finset.card_biUnion_le
  have cap : (∑ t ∈ T, (neighbors v ∩ neighbors t).card) ≤ ∑ _t ∈ T, 1 :=
    Finset.sum_le_sum fun t ht => intersections v t (fun eq => hv (eq ▸ ht))
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at cap
  rw [degree] at bound
  omega

def Independent (U : Finset V) : Prop :=
  ∀ v ∈ U, ∀ w ∈ U, ¬ plane.Adj v w

lemma independent_parts {A B : Finset V} {b : Bool}
    (hA : ∀ a ∈ A, color a = b) (hB : ∀ a ∈ B, color a ≠ b)
    (no : ∀ a ∈ A, ∀ w ∈ B, ¬ plane.Adj a w) : Independent (A ∪ B) := by
  intro v hv w hw e
  rcases Finset.mem_union.mp hv with hv | hv <;> rcases Finset.mem_union.mp hw with hw | hw
  · exact cross e ((hA v hv).trans (hA w hw).symm)
  · exact no v hv w hw e
  · exact no w hw v hv e.symm
  · exact cross e ((Bool.eq_not_of_ne (hB v hv)).trans (Bool.eq_not_of_ne (hB w hw)).symm)

abbrev Slot (C : AndCountCircuit 42) := Fin C.size × Bool

def other {C : AndCountCircuit 42} (s : Slot C) : Slot C := (s.1, !s.2)

lemma other_other {C : AndCountCircuit 42} (s : Slot C) : other (other s) = s := by
  rcases s with ⟨i, b⟩
  cases b <;> rfl

lemma other_ne {C : AndCountCircuit 42} (s : Slot C) : other s ≠ s := by
  rcases s with ⟨i, b⟩
  cases b <;> simp [other]

lemma other_inj {C : AndCountCircuit 42} {s t : Slot C} (h : other s = other t) : s = t := by
  simpa only [other_other] using congrArg other h

lemma other_of_gate {C : AndCountCircuit 42} {s t : Slot C}
    (h : s.1 = t.1) (ne : s ≠ t) : other s = t := by
  rcases s with ⟨i, b⟩
  rcases t with ⟨j, d⟩
  change i = j at h
  subst j
  cases b <;> cases d <;> first | rfl | exact (ne rfl).elim

def raw (C : AndCountCircuit 42) (s : Slot C) : Finset V :=
  if s.2 then C.rightVars s.1 else C.leftVars s.1

def positions (C : AndCountCircuit 42) (v : V) : Finset (Slot C) :=
  Finset.univ.filter fun s => v ∈ raw C s

lemma mem_positions {C : AndCountCircuit 42} {v : V} {s : Slot C} :
    s ∈ positions C v ↔ v ∈ raw C s := by simp [positions]

noncomputable def readCount (C : AndCountCircuit 42) (v : V) : ℕ :=
  {i : Fin C.size | v ∈ C.leftVars i ∨ v ∈ C.rightVars i}.ncard

lemma positions_card (C : AndCountCircuit 42) (hd : ∀ i, Disjoint (C.leftVars i) (C.rightVars i))
    (v : V) : (positions C v).card = readCount C v := by
  let gates : Finset (Fin C.size) :=
    Finset.univ.filter fun i => v ∈ C.leftVars i ∨ v ∈ C.rightVars i
  have img : (positions C v).image Prod.fst = gates := by
    ext i
    simp only [gates, Finset.mem_image, mem_positions, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨j,b⟩,hj,rfl⟩
      cases b <;> simp_all [raw]
    · rintro (h | h)
      · exact ⟨(i,false), h, rfl⟩
      · exact ⟨(i,true), h, rfl⟩
  have inj : Set.InjOn Prod.fst (positions C v : Set (Slot C)) := by
    rintro ⟨i,b⟩ hi ⟨j,d⟩ hj eq
    change i = j at eq
    subst j
    have h₁ := mem_positions.mp (Finset.mem_coe.mp hi)
    have h₂ := mem_positions.mp (Finset.mem_coe.mp hj)
    have no {a : V} : a ∈ C.leftVars i → a ∉ C.rightVars i :=
      fun ha => Finset.disjoint_left.mp (hd i) ha
    cases b <;> cases d <;> first | rfl | exact (by simp [raw] at h₁ h₂; tauto)
  rw [← Finset.card_image_of_injOn inj, img]
  have eq : (gates : Set (Fin C.size)) = {i | v ∈ C.leftVars i ∨ v ∈ C.rightVars i} := by
    ext i
    simp [gates]
  rw [readCount, ← eq, Set.ncard_coe_finset]

def Hits (C : AndCountCircuit 42) (U : Finset V) (s : Slot C) : Prop :=
  ∃ v ∈ raw C s, v ∈ U

lemma eval_eq_of_hits (C : AndCountCircuit 42) (out : C.outVars = ∅)
    {U W : Finset V} (h : ∀ s, Hits C U s ↔ Hits C W s) : C.eval U = C.eval W := by
  have fuel (d : ℕ) (i : Fin C.size) : C.gateValFuel U d i = C.gateValFuel W d i := by
    induction d generalizing i with
    | zero => rfl
    | succ d ih =>
      have l := h (i,false)
      have r := h (i,true)
      simp only [Hits, raw, Bool.false_eq_true, ite_false, ite_true] at l r
      simp only [gateValFuel, sideTrue, ih]
      congr 1
      · exact decide_eq_decide.mpr (or_congr l Iff.rfl)
      · exact decide_eq_decide.mpr (or_congr r Iff.rfl)
  simp only [AndCountCircuit.eval, out, Finset.notMem_empty, false_and, exists_false, false_or,
    gateVal, fuel]

lemma separation {C : AndCountCircuit 42} (hc : C.Computes plane) (out : C.outVars = ∅)
    {U : Finset V} (hu : Independent U) {v w : V} (hw : w ∈ U) (edge : plane.Adj v w) :
    ∃ s ∈ positions C v, ¬ Hits C U s := by
  classical
  by_contra! h
  have eq := eval_eq_of_hits C out (U := U) (W := insert v U) fun s => by
    constructor
    · rintro ⟨a, ha, hm⟩
      exact ⟨a, ha, Finset.mem_insert_of_mem hm⟩
    · rintro ⟨a, ha, hm⟩
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact h s (mem_positions.mpr ha)
      · exact ⟨a, ha, hm⟩
  have yes : C.eval (insert v U) = true :=
    (hc _).mpr ⟨v, by simp, w, Finset.mem_insert_of_mem hw, edge⟩
  obtain ⟨a, ha, b, hb, ab⟩ := (hc _).mp (eq.trans yes)
  exact hu a ha b hb ab

lemma witness {C : AndCountCircuit 42} (hc : C.Computes plane) (out : C.outVars = ∅)
    (hd : ∀ i, Disjoint (C.leftVars i) (C.rightVars i)) {v w : V} (edge : plane.Adj v w) :
    ∃ s ∈ positions C v, w ∈ raw C (other s) := by
  have yes := (hc ({v,w} : Finset V)).mpr ⟨v, by simp, w, by simp, edge⟩
  simp only [AndCountCircuit.eval, out, decide_eq_true_eq, Finset.notMem_empty, false_and,
    exists_false, false_or, gateVal] at yes
  have base (d : ℕ) (i : Fin C.size) (h : C.gateValFuel {v,w} d i = true) :
      ∃ s ∈ positions C v, w ∈ raw C (other s) := by
    induction d generalizing i with
    | zero => simp [gateValFuel] at h
    | succ d ih =>
      simp only [gateValFuel, Bool.and_eq_true, sideTrue, decide_eq_true_eq] at h
      rcases h with ⟨⟨a, ha, ma⟩ | ⟨j, _, _, hj⟩, ⟨b, hb, mb⟩ | ⟨k, _, _, hk⟩⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at ma mb
        rcases ma with rfl | rfl <;> rcases mb with rfl | rfl
        · exact (Finset.disjoint_left.mp (hd i) ha hb).elim
        · exact ⟨(i,false), mem_positions.mpr ha, hb⟩
        · exact ⟨(i,true), mem_positions.mpr hb, ha⟩
        · exact (Finset.disjoint_left.mp (hd i) ha hb).elim
      · exact ih k hk
      · exact ih j hj
      · exact ih j hj
  obtain ⟨i, _, hi⟩ := yes
  exact base _ i hi

lemma pure_slot {C : AndCountCircuit 42} (hc : C.Computes plane) (out : C.outVars = ∅)
    (v : V) : ∃ s ∈ positions C v, ∀ w ∈ raw C s, color w = color v := by
  let U := part (!color v)
  have hi : Independent U := fun p hp q hq e => cross e ((mem_part.mp hp).trans (mem_part.mp hq).symm)
  obtain ⟨w, hw⟩ := has_neighbor v
  have hwU : w ∈ U := mem_part.mpr (Bool.eq_not_of_ne (cross hw).symm)
  obtain ⟨s, hs, hn⟩ := separation hc out hi hwU hw
  refine ⟨s, hs, fun a ha => ?_⟩
  by_contra ne
  exact hn ⟨a, ha, mem_part.mpr (Bool.eq_not_of_ne ne)⟩

lemma private_slot {C : AndCountCircuit 42} (hc : C.Computes plane) (out : C.outVars = ∅)
    (v : V) (cap : (positions C v).card ≤ 4) :
    ∃ s ∈ positions C v, ∀ w ∈ raw C s, color w = color v → w = v := by
  classical
  by_contra! h
  let f (s : Slot C) : V := if hs : s ∈ positions C v then Classical.choose (h s hs) else v
  let T := (positions C v).image f
  have spec (s : Slot C) (hs : s ∈ positions C v) :
      f s ∈ raw C s ∧ color (f s) = color v ∧ f s ≠ v := by
    simpa only [f, dite_eq_left hs] using Classical.choose_spec (h s hs)
  have hv : v ∉ T := by
    intro hm
    obtain ⟨s, hs, eq⟩ := Finset.mem_image.mp hm
    exact (spec s hs).2.2 eq
  obtain ⟨w, e, no⟩ := avoids v T (Finset.card_image_le.trans cap) hv
  have cols : ∀ a ∈ T, color a = color v := by
    intro a ha
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ha
    exact (spec s hs).2.1
  have ind : Independent (T ∪ {w}) := independent_parts cols
    (by simpa using (cross e).symm) (by simpa using no)
  obtain ⟨s, hs, hn⟩ := separation hc out ind (by simp) e
  exact hn ⟨f s, (spec s hs).1, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs)⟩


end PEqualNP.Outside.L_meta_8528.Donor

namespace PEqualNP.Outside.L_meta_5060.Cells
open PEqualNP.AndCount PEqualNP.Outside.L_meta_8528.Donor
abbrev J := Fin 21
def vertex (t : Bool) (p : J) : V := if t then Fin.castAdd 21 p else Fin.natAdd 21 p
theorem col_vertex : ∀ t p, color (vertex t p)=t := by decide +kernel
theorem inj_vertex : ∀ t (p q : J),vertex t p=vertex t q → p=q := by decide +kernel
def cell (C : AndCountCircuit 42) (s : Slot C) (t : Bool) : Finset J :=
  Finset.univ.filter fun p => vertex t p∈raw C s
lemma mem_cell (C : AndCountCircuit 42) (s : Slot C) (t : Bool) (p : J) :
    p∈cell C s t ↔ vertex t p∈raw C s := by simp [cell]
end PEqualNP.Outside.L_meta_5060.Cells
namespace PEqualNP.Outside.L_meta_5060.Moments
abbrev J := Fin 21
def flag (i j : J) : Nat := if (j.val+21-i.val)%21 ∈ ([0,5,7,17,20] : List Nat) then 1 else 0
def entry (transpose : Bool) (i j : J) : Nat := if transpose then flag j i else flag i j
theorem degree : ∀ t,∀ p, (∑ l : J,entry t p l)=5 := by decide +kernel
theorem inner : ∀ t,∀ p q : J, (∑ l : J,entry t p l * entry t q l)=if p=q then 5 else 1 := by decide +kernel
def deg (t : Bool) (A : Finset J) (l : J) := ∑ p∈A,entry t p l
def flags (t : Bool) (A B : Finset J) := ∑ l∈B,deg t A l
end PEqualNP.Outside.L_meta_5060.Moments

namespace PEqualNP.Outside.L_meta_5060.Cells
open PEqualNP.AndCount PEqualNP.Outside.L_meta_8528.Donor
open PEqualNP.Outside.L_meta_5060.Moments (entry flags deg)
local instance : DecidableRel plane.Adj := adjDec
theorem matrix_graph : ∀ (t : Bool) (p l : J),entry (!t) p l=1 ↔ plane.Adj (vertex t p) (vertex (!t) l) := by decide +kernel
def listed (t : Bool) (A B : Finset J) := (A.product B).filter fun z => entry (!t) z.1 z.2=1
theorem listed_card (t : Bool) (A B : Finset J) : (listed t A B).card=flags (!t) A B := by
  have bit : ∀ t p l, (if entry t p l=1 then 1 else 0)=entry t p l := by decide +kernel
  unfold listed flags deg
  rw [Finset.card_filter]
  simp only [bit]
  change (∑ e ∈ A ×ˢ B,entry (!t) e.1 e.2)=_
  rw [Finset.sum_product,Finset.sum_comm]
theorem all_card : ∀ t,(listed t Finset.univ Finset.univ).card=105 := by decide +kernel

theorem member_edges (C : AndCountCircuit 42) (comp : C.Computes plane) (out : C.outVars=∅)
    (dis : ∀ i, Disjoint (C.leftVars i) (C.rightVars i)) (t : Bool) (p l : J) (e : entry (!t) p l=1) :
    ∃ i, (p∈cell C (i,false) t ∧ l∈cell C (i,true) (!t)) ∨
      (p∈cell C (i,true) t ∧ l∈cell C (i,false) (!t)) := by
  obtain ⟨⟨i,s⟩,hp,hl⟩ := witness comp out dis ((matrix_graph ..).mp e)
  have read:=mem_positions.mp hp
  refine ⟨i,?_⟩
  cases s with
  | false => exact Or.inl ⟨(mem_cell ..).mpr read,(mem_cell ..).mpr hl⟩
  | true => exact Or.inr ⟨(mem_cell ..).mpr read,(mem_cell ..).mpr hl⟩
theorem gate_cover (C : AndCountCircuit 42) (comp : C.Computes plane) (out : C.outVars=∅)
    (dis : ∀ i, Disjoint (C.leftVars i) (C.rightVars i)) (t : Bool) :
    105≤∑ i : Fin C.size, (flags (!t) (cell C (i,false) t) (cell C (i,true) (!t))+
      flags (!t) (cell C (i,true) t) (cell C (i,false) (!t))) := by
  let L (i : Fin C.size) := listed t (cell C (i,false) t) (cell C (i,true) (!t))
  let R (i : Fin C.size) := listed t (cell C (i,true) t) (cell C (i,false) (!t))
  have sub : listed t Finset.univ Finset.univ ⊆ Finset.univ.biUnion (fun i=>L i ∪ R i) := by
    intro z h
    have e:=(Finset.mem_filter.mp h).2
    obtain ⟨i,hi⟩ := member_edges C comp out dis t z.1 z.2 e
    refine Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_union.mpr ?_⟩
    exact hi.elim (fun h => Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr h,e⟩))
      (fun h => Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr h,e⟩))
  have le:=Finset.card_le_card sub
  rw [all_card] at le
  have c := le.trans ((Finset.card_biUnion_le ..).trans
    (Finset.sum_le_sum (fun i _=>Finset.card_union_le (L i) (R i))))
  simpa only [L,R,listed_card] using c
end PEqualNP.Outside.L_meta_5060.Cells

namespace PEqualNP.Outside.L_meta_5060.Cells
open PEqualNP.AndCount PEqualNP.Outside.L_meta_8528.Donor
def seen (C : AndCountCircuit 42) (t : Bool) (x : J) : Finset (Fin C.size) := Finset.univ.filter fun i =>
  vertex t x∈C.leftVars i ∨ vertex t x∈C.rightVars i
lemma mem_seen (C : AndCountCircuit 42) (t : Bool) (x : J) (i : Fin C.size) :
    i∈seen C t x ↔ x∈cell C (i,false) t ∨ x∈cell C (i,true) t := by simp [seen,cell,raw]
lemma seen_count (C : AndCountCircuit 42) (t : Bool) (p : J) :
    (seen C t p).card=readCount C (vertex t p) := by
  rw [←Set.ncard_coe_finset]; unfold readCount
  congr 1
  ext i
  simp [seen]
lemma distinct_cells (C : AndCountCircuit 42) (dis : ∀ i, Disjoint (C.leftVars i) (C.rightVars i)) (t : Bool)
    (i : Fin C.size) : Disjoint (cell C (i,false) t) (cell C (i,true) t) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact Finset.disjoint_left.mp (dis i) ((mem_cell ..).mp hx) ((mem_cell ..).mp hy)
lemma support_count (C : AndCountCircuit 42) (dis : ∀ i, Disjoint (C.leftVars i) (C.rightVars i)) (t : Bool)
    (i : Fin C.size) : (PEqualNP.Outside.L_meta_5060.Overlap.tags (seen C t) i).card=
        (cell C (i,false) t).card+(cell C (i,true) t).card := by
  rw [←Finset.card_union_of_disjoint (distinct_cells C dis t i)]
  congr 1
  ext x
  simp [PEqualNP.Outside.L_meta_5060.Overlap.tags,mem_seen]
def high (C : AndCountCircuit 42) (t : Bool) := Finset.univ.filter fun p => (seen C t p).card=3
theorem overlap_count (C : AndCountCircuit 42) (comp : C.Computes plane) (out : C.outVars=∅)
    (dis : ∀ i, Disjoint (C.leftVars i) (C.rightVars i)) (t : Bool)
    (cap : ∀ p l : J, ¬plane.Adj (vertex t p) (vertex (!t) l) →
       (seen C t p∪seen C (!t) l).card≤5) :
    105+((high C t).card*(high C (!t)).card-(listed t (high C t) (high C (!t))).card) ≤
      ∑ i,((cell C (i,false) t).card+(cell C (i,true) t).card)*
          ((cell C (i,false) (!t)).card+(cell C (i,true) (!t)).card) := by
  let E := listed t Finset.univ Finset.univ
  let X := high C t
  let Y := high C (!t)
  have both (e : J×J) (h : e∈E) : ((seen C t e.1)∩(seen C (!t) e.2)).Nonempty := by
    obtain ⟨i,found⟩:=member_edges C comp out dis t e.1 e.2 (Finset.mem_filter.mp h).2
    refine ⟨i,Finset.mem_inter.mpr ?_⟩
    rw [mem_seen,mem_seen]
    exact found.elim (fun h => ⟨Or.inl h.1,Or.inr h.2⟩) (fun h=>⟨Or.inr h.1,Or.inl h.2⟩)
  have lim (p : J) (_ : p∈X) (l : J) (_ : l∈Y) (no : (p,l)∉E) :=
    cap p l (fun e => no (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_univ _⟩,(matrix_graph ..).mpr e⟩))
  have h:=PEqualNP.Outside.L_meta_5060.Overlap.count (seen C t) (seen C (!t)) E X Y both
    (fun p hp => (Finset.mem_filter.mp hp).2) (fun l hl => (Finset.mem_filter.mp hl).2) lim
  have sub : E∩X.product Y=listed t X Y := by ext e; simp [E,listed,Finset.mem_product, and_comm,and_left_comm]
  rw [sub,show E.card=105 from all_card t] at h
  simpa only [support_count C dis,X,Y] using h
end PEqualNP.Outside.L_meta_5060.Cells
