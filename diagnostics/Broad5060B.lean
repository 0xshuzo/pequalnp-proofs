import PEqualNP.Defs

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


def Private (C : AndCountCircuit 42) (v : V) (s : Slot C) : Prop :=
  v ∈ raw C s ∧ ∀ w ∈ raw C s, color w = color v → w = v

def Pure (C : AndCountCircuit 42) (s : Slot C) : Prop :=
  ∃ b : Bool, ∀ v ∈ raw C s, color v = b

def Solo (C : AndCountCircuit 42) (v : V) : Prop :=
  ∃ s, raw C s = {v}

def Layout (C : AndCountCircuit 42) (p q : V → Slot C) : Prop :=
  ∀ v, v ∈ raw C (p v) ∧ Pure C (p v) ∧ Private C v (q v) ∧
    (Solo C v → raw C (q v) = {v})

def Shared {C : AndCountCircuit 42} (q : V → Slot C) (v : V) : Prop :=
  ∃ w, w ≠ v ∧ q w = q v

lemma obtain_layout {C : AndCountCircuit 42} (hc : C.Computes plane) (out : C.outVars = ∅)
    (cap : ∀ v, (positions C v).card ≤ 4) : ∃ p q, Layout C p q := by
  classical
  have hp (v : V) : ∃ s, v ∈ raw C s ∧ Pure C s := by
    obtain ⟨s, hs, h⟩ := pure_slot hc out v
    exact ⟨s, mem_positions.mp hs, color v, h⟩
  have hq (v : V) : ∃ s, Private C v s ∧ (Solo C v → raw C s = {v}) := by
    by_cases solo : Solo C v
    · obtain ⟨s, hs⟩ := solo
      exact ⟨s, ⟨by simp [hs], by simp [hs]⟩, fun _ => hs⟩
    · obtain ⟨s, hs, h⟩ := private_slot hc out v (cap v)
      exact ⟨s, ⟨mem_positions.mp hs, h⟩, fun z => (solo z).elim⟩
  choose p hp' using hp
  choose q hq' using hq
  exact ⟨p, q, fun v => ⟨(hp' v).1, (hp' v).2, (hq' v).1, (hq' v).2⟩⟩

section TwoReads

variable {C : AndCountCircuit 42} {p q : V → Slot C}

lemma pure_color (layout : Layout C p q) {v w : V} (hw : w ∈ raw C (p v)) :
    color w = color v := by
  obtain ⟨b, h⟩ := (layout v).2.1
  exact (h w hw).trans (h v (layout v).1).symm

lemma private_inj (layout : Layout C p q) {v w : V} (col : color v = color w)
    (eq : q v = q w) : v = w :=
  ((layout v).2.2.1.2 w (eq.symm ▸ (layout w).2.2.1.1) col.symm).symm

lemma shared_data (layout : Layout C p q) {v w : V} (wv : w ≠ v) (eq : q w = q v) :
    color w ≠ color v ∧ raw C (q v) = {v,w} ∧ ¬ Solo C v := by
  have wm : w ∈ raw C (q v) := eq ▸ (layout w).2.2.1.1
  have col : color w ≠ color v := fun h => wv (private_inj layout h eq)
  refine ⟨col, ?_, fun h => wv (by simpa [(layout v).2.2.2 h] using wm)⟩
  ext z
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hz
    by_cases h : color z = color v
    · exact Or.inl ((layout v).2.2.1.2 z hz h)
    · exact Or.inr ((layout w).2.2.1.2 z (eq.symm ▸ hz)
        ((Bool.eq_not_of_ne h).trans (Bool.eq_not_of_ne col).symm))
  · rintro (e | e)
    · exact e.symm ▸ (layout v).2.2.1.1
    · exact e.symm ▸ wm

lemma positions_two (layout : Layout C p q) {v : V} (cap : (positions C v).card ≤ 2)
     (ns : ¬ Solo C v) : positions C v = {p v, q v} := by
  have ne : p v ≠ q v := by
    intro e
    apply ns
    refine ⟨p v, Finset.eq_singleton_iff_unique_mem.mpr ⟨(layout v).1, ?_⟩⟩
    intro w hw
    exact (layout v).2.2.1.2 w (e ▸ hw) (pure_color layout hw)
  apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact mem_positions.mpr (layout v).1
    · exact mem_positions.mpr (layout v).2.2.1.1
  · simpa [ne] using cap

lemma two_companions {v a b : V} {s t : Slot C}
    (hc : C.Computes plane) (out : C.outVars = ∅)
    (reads : positions C v = {s,t}) (av : a ≠ v) (bv : b ≠ v)
    (aslot : a ∈ raw C s) (bslot : b ∈ raw C t) : plane.Adj a b := by
  classical
  by_contra ab
  obtain ⟨w, vw, h⟩ := avoids v {a,b} (Finset.card_le_two.trans (by decide))
    (by simp [Ne.symm av, Ne.symm bv])
  have ind : Independent ({a,b} ∪ ({w} : Finset V)) := by
    intro x hx y hy e
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with (rfl | rfl) | rfl <;> rcases hy with (rfl | rfl) | rfl
    all_goals first
      | exact plane.loopless.irrefl _ e
      | exact ab e
      | exact ab e.symm
      | exact h _ (by simp) e
      | exact h _ (by simp) e.symm
  obtain ⟨r, hr, hno⟩ := separation hc out ind (by simp) vw
  rw [reads] at hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl
  · exact hno ⟨a, aslot, by simp⟩
  · exact hno ⟨b, bslot, by simp⟩

lemma shared_adj (hc : C.Computes plane) (out : C.outVars = ∅)
    (layout : Layout C p q) (cap : ∀ v, Shared q v → (positions C v).card ≤ 2)
    {v w z : V} (wv : w ≠ v) (eq : q w = q v)
    (hz : z ∈ raw C (p v)) (zv : z ≠ v) : plane.Adj w z := by
  have data := shared_data layout wv eq
  exact (two_companions hc out (positions_two layout (cap v ⟨w,wv,eq⟩) data.2.2) zv wv hz
    (eq ▸ (layout w).2.2.1.1)).symm

lemma covered_two (hc : C.Computes plane) (out : C.outVars = ∅)
    (hd : ∀ i, Disjoint (C.leftVars i) (C.rightVars i))
    (layout : Layout C p q) (cap : ∀ v, Shared q v → (positions C v).card ≤ 2)
    {v w : V} (sh : Shared q v) (edge : plane.Adj v w) :
    w ∈ raw C (other (p v)) ∨ w ∈ raw C (other (q v)) := by
  obtain ⟨u, uv, eq⟩ := sh
  obtain ⟨s, hs, h⟩ := witness hc out hd edge
  rw [positions_two layout (cap v ⟨u,uv,eq⟩) (shared_data layout uv eq).2.2] at hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl
  · exact Or.inl h
  · exact Or.inr h

lemma raw_disjoint_other (hd : ∀ i, Disjoint (C.leftVars i) (C.rightVars i))
    (s : Slot C) : Disjoint (raw C s) (raw C (other s)) := by
  rcases s with ⟨i,b⟩
  cases b
  · exact hd i
  · exact (hd i).symm

lemma mate_pure_card (hc : C.Computes plane) (out : C.outVars = ∅)
    (layout : Layout C p q) (cap : ∀ v, Shared q v → (positions C v).card ≤ 2)
    {v w : V} (wv : w ≠ v) (eq : q w = q v) : (raw C (p v)).card ≤ 6 := by
  have sub : raw C (p v) ⊆ insert v (neighbors w) := by
    intro z hz
    by_cases e : z = v
    · exact Finset.mem_insert.mpr (Or.inl e)
    · exact Finset.mem_insert_of_mem (mem_neighbors.mpr (shared_adj hc out layout cap wv eq hz e))
  have h := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  rw [degree] at h
  exact h

lemma pure_three_card (hc : C.Computes plane) (out : C.outVars = ∅)
    (layout : Layout C p q) (cap : ∀ v, Shared q v → (positions C v).card ≤ 2)
    {a b c u v : V} (ab : a ≠ b) (ca : c ≠ a) (cb : c ≠ b)
    (pb : p b = p a) (pc : p c = p a)
    (ua : u ≠ a) (vb : v ≠ b) (qu : q u = q a) (qv : q v = q b) :
    (raw C (p a)).card ≤ 3 := by
  have col := pure_color layout (pb ▸ (layout b).1)
  have qne : q a ≠ q b := fun e => ab (private_inj layout col.symm e)
  have ne : u ≠ v := fun e => qne (qu.symm.trans ((congrArg q e).trans qv))
  have cm : c ∈ raw C (p a) := pc ▸ (layout c).1
  have uc := shared_adj hc out layout cap ua qu cm ca
  have vc := shared_adj hc out layout cap vb qv (pb.symm ▸ cm) cb
  have sub : raw C (p a) ⊆ ({a,b,c} : Finset V) := by
    intro z hz
    by_cases za : z = a
    · simp [za]
    by_cases zb : z = b
    · simp [zb]
    have uz := shared_adj hc out layout cap ua qu hz za
    have vz := shared_adj hc out layout cap vb qv (pb.symm ▸ hz) zb
    simp [unique_common ne uz vz uc vc]
  exact (Finset.card_le_card sub).trans ((Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right Finset.card_le_two 1))

lemma mate_on_opposite (hd : ∀ i, Disjoint (C.leftVars i) (C.rightVars i))
    (layout : Layout C p q) (cap : ∀ v, Shared q v → (positions C v).card ≤ 2)
    {v w : V} (wv : w ≠ v) (eq : q w = q v)
    (hw : w ∈ raw C (other (p v))) : p w = other (p v) := by
  have h := mem_positions.mpr hw
  rw [positions_two layout (cap w ⟨v,wv.symm,eq.symm⟩) (shared_data layout wv.symm eq.symm).2.2] at h
  rcases Finset.mem_insert.mp h with e | e
  · exact e.symm
  · have bad := (Finset.mem_singleton.mp e).trans eq
    exact ((Finset.disjoint_left.mp (raw_disjoint_other hd (p v))) (layout v).1
      (bad.symm ▸ (layout v).2.2.1.1)).elim

lemma many_common_targets {a b u v : V} (ab : a ≠ b) (R : Finset V)
    (ha : neighbors a ⊆ insert u R) (hb : neighbors b ⊆ insert v R) :
    7 ≤ R.card := by
  let A := neighbors a ∩ R
  let B := neighbors b ∩ R
  have lower (x y : V) (h : neighbors x ⊆ insert y R) :
      4 ≤ (neighbors x ∩ R).card := by
    have sub : neighbors x ⊆ insert y (neighbors x ∩ R) := by
      intro z hz
      rcases Finset.mem_insert.mp (h hz) with e | e
      · exact Finset.mem_insert.mpr (Or.inl e)
      · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hz,e⟩)
    have bound := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
    rw [degree] at bound
    omega
  have hA : 4 ≤ A.card := lower a u ha
  have hB : 4 ≤ B.card := lower b v hb
  have sub : A ∩ B ⊆ neighbors a ∩ neighbors b := by
    intro z hz
    obtain ⟨ha', hb'⟩ := Finset.mem_inter.mp hz
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp ha').1, (Finset.mem_inter.mp hb').1⟩
  have hI := (Finset.card_le_card sub).trans (intersections a b ab)
  have hU : (A ∪ B).card ≤ R.card := Finset.card_le_card (Finset.union_subset
    (Finset.inter_subset_right : A ⊆ R) (Finset.inter_subset_right : B ⊆ R))
  have h := Finset.card_union_add_card_inter A B
  omega

lemma triple_mixed_separate (hc : C.Computes plane) (out : C.outVars = ∅)
    (hd : ∀ i, Disjoint (C.leftVars i) (C.rightVars i))
    (layout : Layout C p q) (cap : ∀ v, Shared q v → (positions C v).card ≤ 2)
    {a b c : V} (ab : a ≠ b) (ca : c ≠ a) (cb : c ≠ b)
    (pb : p b = p a) (pc : p c = p a)
    (sa : Shared q a) (sb : Shared q b) (sc : Shared q c) :
    other (q a) ≠ q b := by
  obtain ⟨u, ua, qu⟩ := sa
  obtain ⟨v, vb, qv⟩ := sb
  obtain ⟨w, wc, qw⟩ := sc
  have col := pure_color layout (pb ▸ (layout b).1)
  have wcol := pure_color layout (pc ▸ (layout c).1)
  have dara := shared_data layout ua qu
  have darb := shared_data layout vb qv
  have darc := shared_data layout wc qw
  intro op
  have op' : other (q b) = q a := by rw [← op, other_other]
  have wa := shared_adj hc out layout cap wc qw (pc.symm ▸ (layout a).1) ca.symm
  have wr : w ∈ raw C (other (p a)) := by
    rcases covered_two hc out hd layout cap ⟨u,ua,qu⟩ wa.symm with h | h
    · exact h
    · rw [op, darb.2.1, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with e | e
      · exact (darc.1 (by rw [e, col, wcol])).elim
      · have same : q c = q b := qw.symm.trans ((congrArg q e).trans qv)
        have eq : c = b := private_inj layout (wcol.trans col.symm) same
        exact (cb eq).elim
  have pureW := mate_on_opposite hd layout cap wc qw (pc ▸ wr)
  have small := mate_pure_card hc out layout cap wc.symm qw.symm
  rw [pureW, pc] at small
  have cover (x y t : V) (sx : Shared q x) (px : p x = p a)
      (opp : raw C (other (q x)) = {y,t}) (same : color y = color x) :
      neighbors x ⊆ insert t (raw C (other (p a))) := by
    intro z hz
    have e := mem_neighbors.mp hz
    rcases covered_two hc out hd layout cap sx e with h | h
    · exact Finset.mem_insert_of_mem (px ▸ h)
    · rw [opp, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl
      · exact ((cross e) same.symm).elim
      · exact Finset.mem_insert_self _ _
  have large := many_common_targets ab (raw C (other (p a)))
    (cover a b v ⟨u,ua,qu⟩ rfl (by rw [op, darb.2.1]) col)
    (cover b a u ⟨v,vb,qv⟩ pb (by rw [op', dara.2.1]) col.symm)
  omega

lemma triple_mates_opposite (hc : C.Computes plane) (out : C.outVars = ∅)
    (hd : ∀ i, Disjoint (C.leftVars i) (C.rightVars i))
    (layout : Layout C p q) (cap : ∀ v, Shared q v → (positions C v).card ≤ 2)
    {a b c u : V} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (pb : p b = p a) (pc : p c = p a) (ua : u ≠ a) (qu : q u = q a)
    (sb : Shared q b) (sc : Shared q c) :
    p u = other (p a) := by
  have sa : Shared q a := ⟨u,ua,qu⟩
  have qb : other (q b) ≠ q a :=
    triple_mixed_separate hc out hd layout cap ab.symm bc.symm ac.symm pb.symm
      (pc.trans pb.symm) sb sa sc
  have qc : other (q c) ≠ q a :=
    triple_mixed_separate hc out hd layout cap ac.symm bc ab.symm pc.symm
      (pb.trans pc.symm) sc sa sb
  have bcol := pure_color layout (pb ▸ (layout b).1)
  have ccol := pure_color layout (pc ▸ (layout c).1)
  have qbc : q b ≠ q c := fun e => bc (private_inj layout (bcol.trans ccol.symm) e)
  have ub := shared_adj hc out layout cap ua qu (pb ▸ (layout b).1) ab.symm
  have uc := shared_adj hc out layout cap ua qu (pc ▸ (layout c).1) ac.symm
  apply mate_on_opposite hd layout cap ua qu
  by_contra h
  have hitB : u ∈ raw C (other (q b)) :=
    (covered_two hc out hd layout cap sb ub.symm).resolve_left (fun e => h (pb ▸ e))
  have hitC : u ∈ raw C (other (q c)) :=
    (covered_two hc out hd layout cap sc uc.symm).resolve_left (fun e => h (pc ▸ e))
  have reads := positions_two layout (cap u ⟨a,ua.symm,qu.symm⟩) (shared_data layout ua.symm qu.symm).2.2
  have one (s : Slot C) (hs : u ∈ raw C s) (ne : s ≠ q a) : s = p u := by
    have hm := mem_positions.mpr hs
    rw [reads, Finset.mem_insert, Finset.mem_singleton, qu] at hm
    exact hm.resolve_right ne
  exact qbc (other_inj ((one _ hitB qb).trans (one _ hitC qc).symm))

lemma two_outside {v : V} {A B : Finset V} (small : A.card ≤ 3)
    (cover : neighbors v ⊆ A ∪ B) :
    ∃ x y, x ∈ B ∧ y ∈ B ∧ plane.Adj v x ∧ plane.Adj v y ∧ x ≠ y := by
  have sub : neighbors v ⊆ A ∪ (neighbors v ∩ B) := by
    intro w hw
    rcases Finset.mem_union.mp (cover hw) with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw,h⟩)
  have bound := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [degree] at bound
  obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp
    (show 1 < (neighbors v ∩ B).card by omega)
  obtain ⟨xa,xb⟩ := Finset.mem_inter.mp hx
  obtain ⟨ya,yb⟩ := Finset.mem_inter.mp hy
  exact ⟨x,y,xb,yb,mem_neighbors.mp xa,mem_neighbors.mp ya,ne⟩

lemma triple_spare (hc : C.Computes plane) (out : C.outVars = ∅)
    (hd : ∀ i, Disjoint (C.leftVars i) (C.rightVars i))
    (layout : Layout C p q) (cap : ∀ v, Shared q v → (positions C v).card ≤ 2)
    {a b c : V} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (pb : p b = p a) (pc : p c = p a) (sa : Shared q a) (sb : Shared q b) (sc : Shared q c) :
    ¬ Pure C (other (q a)) ∧ ∀ z, ¬ Private C z (other (q a)) := by
  obtain ⟨u, ua, qu⟩ := sa
  obtain ⟨v, vb, qv⟩ := sb
  obtain ⟨w, wc, qw⟩ := sc
  have bcol := pure_color layout (pb ▸ (layout b).1)
  have ccol := pure_color layout (pc ▸ (layout c).1)
  have uv : u ≠ v := fun e => ab (private_inj layout bcol.symm
    (qu.symm.trans ((congrArg q e).trans qv)))
  have uw : u ≠ w := fun e => ac (private_inj layout ccol.symm
    (qu.symm.trans ((congrArg q e).trans qw)))
  have vw : v ≠ w := fun e => bc (private_inj layout (bcol.trans ccol.symm)
    (qv.symm.trans ((congrArg q e).trans qw)))
  have pu := triple_mates_opposite hc out hd layout cap ab ac bc pb pc ua qu
    ⟨v,vb,qv⟩ ⟨w,wc,qw⟩
  have pv := triple_mates_opposite hc out hd layout cap ab.symm bc ac pb.symm
    (pc.trans pb.symm) vb qv ⟨u,ua,qu⟩ ⟨w,wc,qw⟩
  have pw := triple_mates_opposite hc out hd layout cap ac.symm bc.symm ab pc.symm
    (pb.trans pc.symm) wc qw ⟨u,ua,qu⟩ ⟨v,vb,qv⟩
  have pvu : p v = p u := by rw [pv,pb,pu]
  have pwu : p w = p u := by rw [pw,pc,pu]
  have smallA := pure_three_card hc out layout cap ab ac.symm bc.symm pb pc ua vb qu qv
  have smallU := pure_three_card hc out layout cap uv uw.symm vw.symm pvu pwu
    ua.symm vb.symm qu.symm qv.symm
  have sA : (raw C (other (p a))).card ≤ 3 := by rwa [← pu]
  have sU : (raw C (other (p u))).card ≤ 3 := by rwa [pu, other_other]
  have cover (x : V) (sx : Shared q x) :
      neighbors x ⊆ raw C (other (p x)) ∪ raw C (other (q x)) := by
    intro z hz
    exact Finset.mem_union.mpr (covered_two hc out hd layout cap sx (mem_neighbors.mp hz))
  obtain ⟨x,y,hx,hy,ax,ay,xy⟩ := two_outside sA (cover a ⟨u,ua,qu⟩)
  obtain ⟨i,j,hi,hj,ui,uj,ij⟩ := two_outside sU (cover u ⟨a,ua.symm,qu.symm⟩)
  rw [qu] at hi hj
  have uaCol := (shared_data layout ua qu).1
  have xx : color x = color u :=
    (Bool.eq_not_of_ne (cross ax).symm).trans (Bool.eq_not_of_ne uaCol).symm
  have yy : color y = color u :=
    (Bool.eq_not_of_ne (cross ay).symm).trans (Bool.eq_not_of_ne uaCol).symm
  have ii : color i = color a :=
    (Bool.eq_not_of_ne (cross ui).symm).trans (Bool.eq_not_of_ne (Ne.symm uaCol)).symm
  have jj : color j = color a :=
    (Bool.eq_not_of_ne (cross uj).symm).trans (Bool.eq_not_of_ne (Ne.symm uaCol)).symm
  refine ⟨fun ⟨d,h⟩ => uaCol (xx.symm.trans ((h x hx).trans ((h i hi).symm.trans ii))), ?_⟩
  intro z h
  by_cases e : color z = color a
  · exact ij ((h.2 i hi (ii.trans e.symm)).trans (h.2 j hj (jj.trans e.symm)).symm)
  · have e' : color z = color u := (Bool.eq_not_of_ne e).trans (Bool.eq_not_of_ne uaCol).symm
    exact xy ((h.2 x hx (xx.trans e'.symm)).trans (h.2 y hy (yy.trans e'.symm)).symm)

lemma two_reads_impossible (hc : C.Computes plane) (out : C.outVars = ∅)
    (hd : ∀ i, Disjoint (C.leftVars i) (C.rightVars i)) (layout : Layout C p q)
    (cap : ∀ v, Shared q v → (positions C v).card ≤ 2) : 21 ≤ C.size := by
  classical
  let A := (Finset.univ : Finset V).image q
  let S := (Finset.univ : Finset V).filter (Shared q)
  let reserved (s : Slot C) := Pure C s ∨ s ∈ A
  let f (v : V) := if reserved (other (q v)) then p v else other (q v)
  let B := S.image f
  have isShared {v : V} : v ∈ S ↔ Shared q v := by simp [S]
  have notPrivate (v : V) (hv : Shared q v) : ∀ z, ¬ Private C z (p v) := by
    obtain ⟨w,ne,eq⟩ := hv
    intro z h
    obtain ⟨b,e⟩ := (layout v).2.1
    have vz : v = z := h.2 v (layout v).1 ((e v (layout v).1).trans (e z h.1).symm)
    subst z
    exact (shared_data layout ne eq).2.2 ⟨p v, Finset.eq_singleton_iff_unique_mem.mpr
      ⟨h.1, fun x hx => h.2 x hx ((e x hx).trans (e v h.1).symm)⟩⟩
  have dis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro s ha hb
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨z,_,eq⟩ := Finset.mem_image.mp ha
    by_cases r : reserved (other (q v))
    · have e : q z = p v := by simpa only [f, ite_eq_left r] using eq
      exact notPrivate v (isShared.mp hv) z (e ▸ (layout z).2.2.1)
    · have e : q z = other (q v) := by simpa only [f, ite_eq_right r] using eq
      exact r (Or.inr (Finset.mem_image.mpr ⟨z, Finset.mem_univ _, e⟩))
  have qFiber (s : Slot C) :
      ((Finset.univ : Finset V).filter fun v => q v = s).card ≤ 2 := by
    have h := Finset.card_le_card_of_injOn color
      (t := (Finset.univ : Finset Bool)) (s := (Finset.univ : Finset V).filter fun v => q v = s)
      (fun _ _ => Finset.mem_univ _) (by
        intro v hv w hw col
        exact private_inj layout col ((Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2.trans
          (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2.symm))
    simpa using h
  have fFiber (s : Slot C) : (S.filter fun v => f v = s).card ≤ 2 := by
    have fm {v : V} (hv : v ∈ S.filter fun v => f v = s) := Finset.mem_filter.mp hv
    by_cases hPure : Pure C s
    · have fromPure {v : V} (hv : v ∈ S.filter fun v => f v = s) :
          reserved (other (q v)) ∧ p v = s := by
        have eq := (fm hv).2
        by_cases r : reserved (other (q v))
        · exact ⟨r, by simpa only [f, ite_eq_left r] using eq⟩
        · have e : other (q v) = s := by simpa only [f, ite_eq_right r] using eq
          exact (r (Or.inl (e.symm ▸ hPure))).elim
      by_contra! h
      obtain ⟨a,ha,b,hb,c,hc',ab,ac,bc⟩ := Finset.two_lt_card.mp h
      have ha' := fromPure ha
      have hSpare := triple_spare hc out hd layout cap ab ac bc
        ((fromPure hb).2.trans ha'.2.symm) ((fromPure hc').2.trans ha'.2.symm)
        (isShared.mp (fm ha).1) (isShared.mp (fm hb).1) (isShared.mp (fm hc').1)
      rcases ha'.1 with h | h
      · exact hSpare.1 h
      · obtain ⟨z,_,eq⟩ := Finset.mem_image.mp h
        exact hSpare.2 z (eq ▸ (layout z).2.2.1)
    · have fromMixed {v : V} (hv : v ∈ S.filter fun v => f v = s) : q v = other s := by
        have eq := (fm hv).2
        by_cases r : reserved (other (q v))
        · have e : p v = s := by simpa only [f, ite_eq_left r] using eq
          exact (hPure (e ▸ (layout v).2.1)).elim
        · have e : other (q v) = s := by simpa only [f, ite_eq_right r] using eq
          rw [← e, other_other]
      refine (Finset.card_le_card ?_).trans (qFiber (other s))
      intro v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fromMixed hv⟩
  have sharedCount : S.card ≤ 2 * B.card := by
    rw [Finset.card_eq_sum_card_fiberwise (fun v hv => Finset.mem_image_of_mem f hv)]
    calc
      (∑ s ∈ B, (S.filter fun v => f v = s).card) ≤ ∑ _s ∈ B, 2 :=
        Finset.sum_le_sum fun s _ => fFiber s
      _ = 2 * B.card := by simp [Nat.mul_comm]
  have countAt (s : Slot C) (hs : s ∈ A) :
      2 * ((Finset.univ : Finset V).filter fun v => q v = s).card =
        2 + (S.filter fun v => q v = s).card := by
    let T := (Finset.univ : Finset V).filter fun v => q v = s
    let R := S.filter fun v => q v = s
    obtain ⟨v,_,eq⟩ := Finset.mem_image.mp hs
    have vm : v ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq⟩
    have capT : T.card ≤ 2 := qFiber s
    change 2 * T.card = 2 + R.card
    by_cases h : 1 < T.card
    · have same : T = R := by
        ext x
        simp only [T,R,Finset.mem_filter,Finset.mem_univ,true_and,isShared]
        constructor
        · intro e
          refine ⟨?_,e⟩
          obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp h
          have ea := (Finset.mem_filter.mp ha).2
          have eb := (Finset.mem_filter.mp hb).2
          by_cases ax : a = x
          · exact ⟨b, ax ▸ ab.symm, eb.trans e.symm⟩
          · exact ⟨a, ax, ea.trans e.symm⟩
        · exact And.right
      rw [← same]
      omega
    · have only := Finset.card_le_one.mp (show T.card ≤ 1 by omega)
      have emp : R = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨hsh,hx'⟩ := Finset.mem_filter.mp hx
        obtain ⟨y,ne,e⟩ := isShared.mp hsh
        exact ne (only y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.trans hx'⟩)
          x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'⟩))
      have pos := Finset.card_pos.mpr ⟨v,vm⟩
      rw [emp,Finset.card_empty]
      omega
  have accounted : 84 = 2 * A.card + S.card := by
    have all := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset V)) (t := A) (f := q)
      (fun v hv => Finset.mem_image_of_mem q hv)
    have sh := Finset.card_eq_sum_card_fiberwise (s := S) (t := A) (f := q)
      (fun v _ => Finset.mem_image_of_mem q (Finset.mem_univ v))
    calc
      84 = 2 * (Finset.univ : Finset V).card := by decide
      _ = 2 * (∑ s ∈ A, ((Finset.univ : Finset V).filter fun v => q v = s).card) :=
        congrArg (fun n : ℕ => 2 * n) all
      _ = ∑ s ∈ A, 2 * ((Finset.univ : Finset V).filter fun v => q v = s).card :=
        Finset.mul_sum _ _ _
      _ = ∑ s ∈ A, (2 + (S.filter fun v => q v = s).card) :=
        Finset.sum_congr rfl countAt
      _ = (∑ _s ∈ A, (2 : ℕ)) + ∑ s ∈ A, (S.filter fun v => q v = s).card :=
        Finset.sum_add_distrib
      _ = 2 * A.card + S.card := by
        rw [← sh]
        simp [Nat.mul_comm]
  have total := Finset.card_le_univ (A ∪ B)
  rw [Finset.card_union_of_disjoint dis] at total
  simp [Fintype.card_prod] at total
  omega

noncomputable def spill (C:AndCountCircuit 42) (p q:V→Slot C) : Nat := by
 classical
 let A := (Finset.univ : Finset V).image q
 let S := (Finset.univ : Finset V).filter (Shared q)
 let f (v:V) := if Pure C (other (q v)) ∨ other (q v) ∈ A then p v else other (q v)
 exact ∑s∈S.image f,((S.filter (fun v=>f v=s)).card-2)

lemma spillBound {C : AndCountCircuit 42} {p q : V → Slot C}
    (layout : Layout C p q) : 84 ≤ 4*C.size + spill C p q := by
  classical
  let A := (Finset.univ : Finset V).image q
  let S := (Finset.univ : Finset V).filter (Shared q)
  let reserved (s : Slot C) := Pure C s ∨ s ∈ A
  let f (v : V) := if reserved (other (q v)) then p v else other (q v)
  let B := S.image f
  have isShared {v : V} : v ∈ S ↔ Shared q v := by simp [S]
  have notPrivate (v : V) (hv : Shared q v) : ∀ z, ¬ Private C z (p v) := by
    obtain ⟨w,ne,eq⟩ := hv
    intro z h
    obtain ⟨b,e⟩ := (layout v).2.1
    have vz : v = z := h.2 v (layout v).1 ((e v (layout v).1).trans (e z h.1).symm)
    subst z
    exact (shared_data layout ne eq).2.2 ⟨p v, Finset.eq_singleton_iff_unique_mem.mpr
      ⟨h.1, fun x hx => h.2 x hx ((e x hx).trans (e v h.1).symm)⟩⟩
  have dis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro s ha hb
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨z,_,eq⟩ := Finset.mem_image.mp ha
    by_cases r : reserved (other (q v))
    · have e : q z = p v := by simpa only [f, ite_eq_left r] using eq
      exact notPrivate v (isShared.mp hv) z (e ▸ (layout z).2.2.1)
    · have e : q z = other (q v) := by simpa only [f, ite_eq_right r] using eq
      exact r (Or.inr (Finset.mem_image.mpr ⟨z, Finset.mem_univ _, e⟩))
  have qFiber (s : Slot C) :
      ((Finset.univ : Finset V).filter fun v => q v = s).card ≤ 2 := by
    have h := Finset.card_le_card_of_injOn color
      (t := (Finset.univ : Finset Bool)) (s := (Finset.univ : Finset V).filter fun v => q v = s)
      (fun _ _ => Finset.mem_univ _) (by
        intro v hv w hw col
        exact private_inj layout col ((Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2.trans
          (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2.symm))
    simpa using h
  have countAt (s : Slot C) (hs : s ∈ A) :
      2 * ((Finset.univ : Finset V).filter fun v => q v = s).card =
        2 + (S.filter fun v => q v = s).card := by
    let T := (Finset.univ : Finset V).filter fun v => q v = s
    let R := S.filter fun v => q v = s
    obtain ⟨v,_,eq⟩ := Finset.mem_image.mp hs
    have vm : v ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq⟩
    have capT : T.card ≤ 2 := qFiber s
    change 2 * T.card = 2 + R.card
    by_cases h : 1 < T.card
    · have same : T = R := by
        ext x
        simp only [T,R,Finset.mem_filter,Finset.mem_univ,true_and,isShared]
        constructor
        · intro e
          refine ⟨?_,e⟩
          obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp h
          have ea := (Finset.mem_filter.mp ha).2
          have eb := (Finset.mem_filter.mp hb).2
          by_cases ax : a = x
          · exact ⟨b, ax ▸ ab.symm, eb.trans e.symm⟩
          · exact ⟨a, ax, ea.trans e.symm⟩
        · exact And.right
      rw [← same]
      omega
    · have only := Finset.card_le_one.mp (show T.card ≤ 1 by omega)
      have emp : R = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨hsh,hx'⟩ := Finset.mem_filter.mp hx
        obtain ⟨y,ne,e⟩ := isShared.mp hsh
        exact ne (only y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.trans hx'⟩)
          x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'⟩))
      have pos := Finset.card_pos.mpr ⟨v,vm⟩
      rw [emp,Finset.card_empty]
      omega
  have accounted : 84 = 2 * A.card + S.card := by
    have all := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset V)) (t := A) (f := q)
      (fun v hv => Finset.mem_image_of_mem q hv)
    have sh := Finset.card_eq_sum_card_fiberwise (s := S) (t := A) (f := q)
      (fun v _ => Finset.mem_image_of_mem q (Finset.mem_univ v))
    calc
      84 = 2 * (Finset.univ : Finset V).card := by decide
      _ = 2 * (∑ s ∈ A, ((Finset.univ : Finset V).filter fun v => q v = s).card) :=
        congrArg (fun n : ℕ => 2 * n) all
      _ = ∑ s ∈ A, 2 * ((Finset.univ : Finset V).filter fun v => q v = s).card :=
        Finset.mul_sum _ _ _
      _ = ∑ s ∈ A, (2 + (S.filter fun v => q v = s).card) :=
        Finset.sum_congr rfl countAt
      _ = (∑ _s ∈ A, (2 : ℕ)) + ∑ s ∈ A, (S.filter fun v => q v = s).card :=
        Finset.sum_add_distrib
      _ = 2 * A.card + S.card := by
        rw [← sh]
        simp [Nat.mul_comm]

  let over (s:Slot C) := (S.filter (fun v=> f v=s)).card-2
  have co:S.card ≤ 2*B.card + ∑s∈B,over s := by
    have hs:=Finset.card_eq_sum_card_fiberwise (s:=S) (t:=B) (f:=f)
      (fun v hv=>Finset.mem_image_of_mem f hv)
    have lim:=Finset.sum_le_sum (s:=B) (fun (s:Slot C) _=>
      (show (S.filter (fun v=> f v=s)).card ≤ 2+over s by dsimp [over]; omega))
    rw [Finset.sum_add_distrib] at lim
    rw [hs]
    simpa [Nat.mul_comm] using lim
  have total := Finset.card_le_univ (A ∪ B)
  rw [Finset.card_union_of_disjoint dis] at total
  simp [Fintype.card_prod] at total
  change 84 ≤ 4*C.size + ∑s∈B,over s
  omega

end TwoReads


theorem sharedExpensive {C : AndCountCircuit 42} (hc : C.Computes plane) (out : C.outVars=∅)
 (hd : ∀i, Disjoint (C.leftVars i) (C.rightVars i)) (sz:C.size≤20)
 (cap:∀v,readCount C v≤4) :
 ∃p q, Layout C p q ∧ ∃v w, v≠w ∧ q v=q w ∧ 3≤readCount C v ∧ raw C (q v)={v,w} ∧ ¬Solo C v := by
 classical
 have cc (v:V) : (positions C v).card≤4 := by rw [positions_card C hd]; exact cap v
 obtain ⟨p,q,layout⟩ := obtain_layout hc out cc
 have hit : ∃v, Shared q v ∧ 3≤(positions C v).card := by
  by_contra! no
  have big:=two_reads_impossible hc out hd layout (fun v sh=>by have := no v sh; omega)
  omega
 obtain ⟨v,⟨w,wv,eq⟩,high⟩ := hit
 have h:=shared_data layout wv eq
 rw [positions_card C hd] at high
 exact ⟨p,q,layout,v,w,wv.symm,eq.symm,high,h.2.1,h.2.2⟩

theorem unavoidableSpill {C : AndCountCircuit 42} (hc:C.Computes plane) (out:C.outVars=∅)
    (hd:∀i,Disjoint (C.leftVars i) (C.rightVars i)) (sz:C.size≤20) (cap:∀v,readCount C v≤4) :
    ∃p q, Layout C p q ∧ 4≤spill C p q := by
  obtain ⟨p,q,h⟩:=obtain_layout hc out (fun v=>by rw [positions_card C hd]; exact cap v)
  have b:=spillBound h
  exact ⟨p,q,h,by omega⟩
theorem markedPencil {C : AndCountCircuit 42} {p q:V→Slot C} (hc:C.Computes plane)
 (out:C.outVars=∅) (lay:Layout C p q) {v w:V} {s:Slot C} (flag:plane.Adj v w)
 (arm:raw C s={v,w}) (low:(positions C v).card≤2) : raw C (p v)⊆neighbors w := by
  classical
  have vw:v≠w:=fun e=>by subst w; exact plane.loopless.irrefl _ flag
  have wm:w∈raw C s:=by rw [arm]; simp
  have vm:v∈raw C s:=by rw [arm]; simp
  have diff:p v≠s := by
    intro eq
    have col:=pure_color lay (eq.symm ▸ wm)
    exact cross flag col.symm
  have reads:positions C v={p v,s} := by
    apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl|h
      · exact mem_positions.mpr (lay v).1
      · exact (Finset.mem_singleton.mp h).symm ▸ mem_positions.mpr vm
    · simpa [diff] using low
  intro x hx
  apply mem_neighbors.mpr
  by_cases eq:x=v
  · simpa [eq] using flag.symm
  · exact (two_companions hc out reads eq vw.symm hx wm).symm

theorem distinctMarkedPure {C : AndCountCircuit 42} {p q:V→Slot C} (hc:C.Computes plane)
 (out:C.outVars=∅) (lay:Layout C p q) {a b u v:V} {s t:Slot C} (ab:a≠b) (uv:u≠v)
 (au:plane.Adj a u) (bv:plane.Adj b v) (first:raw C s={a,u}) (second:raw C t={b,v})
 (lo:(positions C a).card≤2) (lo':(positions C b).card≤2) : p a≠p b := by
  intro eq
  have one:=markedPencil hc out lay au first lo
  have two:=markedPencil hc out lay bv second lo'
  have ua:=mem_neighbors.mp (one (lay a).1)
  have va:=mem_neighbors.mp (two (eq ▸ (lay a).1))
  have ub:=mem_neighbors.mp (one (eq.symm ▸ (lay b).1))
  have vb:=mem_neighbors.mp (two (lay b).1)
  exact ab (unique_common uv ua va ub vb)

theorem markChoice {C : AndCountCircuit 42} (hc:C.Computes plane) (out:C.outVars=∅)
 (hd:∀i,Disjoint (C.leftVars i) (C.rightVars i)) (cap:∀v,readCount C v≤4)
 (M:Finset (Slot C))
 (marks:∀s∈M,∃v w,plane.Adj v w ∧ raw C s={v,w})
 (separate:∀s∈M,∀t∈M,s≠t → Disjoint (raw C s) (raw C t)) :
 ∃p q,Layout C p q ∧ ∀s∈M,∀v∈raw C s,¬Solo C v → q v=s := by
  classical
  have cost (v:V) : (positions C v).card≤4 := by rw [positions_card C hd]; exact cap v
  obtain ⟨p,q0,old⟩:=obtain_layout hc out cost
  have priv (s:Slot C) (inM:s∈M) (v:V) (hit:v∈raw C s) : Private C v s := by
    obtain ⟨a,b,ab,eq⟩:=marks s inM
    have different:=cross ab
    refine ⟨hit,?_⟩
    intro z hz c
    rw [eq] at hit hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hit hz
    rcases hit with ha|hb <;> rcases hz with hza|hzb <;> grind
  have chooseQ (v:V) : ∃s,Private C v s ∧ (Solo C v→raw C s={v}) ∧
      ∀t∈M,v∈raw C t→ ¬Solo C v→s=t := by
    by_cases so:Solo C v
    · exact ⟨q0 v,(old v).2.2.1,(old v).2.2.2,fun _ _ _ ns=>(ns so).elim⟩
    by_cases atM:∃s∈M,v∈raw C s
    · obtain ⟨s,sm,sv⟩:=atM
      refine ⟨s,priv s sm v sv,fun h=>(so h).elim,?_⟩
      intro t tm vt _
      by_contra ne
      exact Finset.disjoint_left.mp (separate s sm t tm ne) sv vt
    · exact ⟨q0 v,(old v).2.2.1,(old v).2.2.2,fun t tm vt _=>(atM ⟨t,tm,vt⟩).elim⟩
  choose q privateQ solos marked using chooseQ
  exact ⟨p,q,fun v=>⟨(old v).1,(old v).2.1,privateQ v,solos v⟩,fun s sm v vm=>marked v s sm vm⟩

end PEqualNP.Outside.L_meta_8528.Donor

namespace PEqualNP.Outside.L_meta_5060.Routing
open PEqualNP.AndCount PEqualNP.AndCount.AndCountCircuit
variable {n : Nat}
def hit (A U : Finset (Fin n)) := ∃ v ∈ A, v ∈ U
def touched (C : AndCountCircuit n) (U : Finset (Fin n)) (i : Fin C.size) :=
  hit (C.leftVars i) U ∨ hit (C.rightVars i) U
def born (C : AndCountCircuit n) (U : Finset (Fin n)) (i : Fin C.size) :=
  hit (C.leftVars i) U ∧ hit (C.rightVars i) U
def link (C : AndCountCircuit n) (j i : Fin C.size) := j ∈ C.leftGates i ∨ j ∈ C.rightGates i
def livePred (C : AndCountCircuit n) (U : Finset (Fin n)) (i : Fin C.size) :=
  (hit (C.leftVars i) U ∨ ∃ j∈C.leftGates i,C.gateVal U j=true) ∨
    hit (C.rightVars i) U ∨ ∃ j∈C.rightGates i,C.gateVal U j=true
noncomputable def live (C : AndCountCircuit n) (U : Finset (Fin n)) : Finset (Fin C.size) := by
  classical
  exact Finset.univ.filter (livePred C U)
lemma live_iff (C : AndCountCircuit n) (U : Finset (Fin n)) (i : Fin C.size) :
    i∈live C U ↔ livePred C U i := by classical simp [live]
lemma birth_pos (C : AndCountCircuit n) (U : Finset (Fin n)) (j : Fin C.size)
    (b : born C U j) : C.gateVal U j=true := by
  have pos : ∀ d : Nat, 0<d → C.gateValFuel U d j=true := by
    intro d h
    cases d with
    | zero => omega
    | succ k =>
      simp only [gateValFuel,sideTrue,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨Or.inl b.1,Or.inl b.2⟩
  exact pos C.size (by have := j.isLt; omega)
lemma touch_live (C : AndCountCircuit n) (U : Finset (Fin n)) (i : Fin C.size)
    (t : touched C U i) : i∈live C U := by
  apply (live_iff ..).mpr
  rcases t with l|r
  · exact Or.inl (Or.inl l)
  · exact Or.inr (Or.inl r)
lemma birth_reader (C : AndCountCircuit n) (U : Finset (Fin n)) (j i : Fin C.size)
    (b : born C U j) (edge : link C j i) : i∈live C U := by
  apply (live_iff ..).mpr
  have on := birth_pos C U j b
  rcases edge with l|r
  · exact Or.inl (Or.inr ⟨j,l,on⟩)
  · exact Or.inr (Or.inr ⟨j,r,on⟩)
lemma saturated (C : AndCountCircuit n) (U : Finset (Fin n)) (R : Finset (Fin C.size))
    (raw : ∀ i∈R, touched C U i) (full : (live C U).card ≤ R.card) : live C U = R := by
  exact (Finset.eq_of_subset_of_card_le (fun i h => touch_live C U i (raw i h)) full).symm

/-- Some bare origin on every positive input either is observable or has an actual strict reader. -/
theorem used_origin (C : AndCountCircuit n) (U : Finset (Fin n)) (out : C.outVars=∅)
    (pos : C.eval U=true) :
    ∃ j, born C U j ∧ (j∈C.outGates ∨ ∃ (i : Fin C.size), (j < i) ∧ link C j i) := by
  classical
  by_contra absent
  have never (j i : Fin C.size) (b : born C U j) (lt : j < i) (edge : link C j i) : False :=
    absent ⟨j,b,Or.inr ⟨i,lt,edge⟩⟩
  have raw : ∀ d i, C.gateValFuel U d i=true → born C U i := by
    intro d
    induction d with
    | zero => intro i h; cases h
    | succ k ih =>
      intro i h
      simp only [gateValFuel,sideTrue,Bool.and_eq_true,decide_eq_true_eq] at h
      constructor
      · rcases h.1 with direct|⟨j,hj,lt,on⟩
        · exact direct
        · exact (never j i (ih j on) lt (Or.inl hj)).elim
      · rcases h.2 with direct|⟨j,hj,lt,on⟩
        · exact direct
        · exact (never j i (ih j on) lt (Or.inr hj)).elim
  simp only [eval,out,Finset.notMem_empty,false_and,exists_false,false_or,decide_eq_true_eq] at pos
  obtain ⟨j,hj,on⟩ := pos
  exact absent ⟨j,raw C.size j on,Or.inl hj⟩

/-- Negative rows that saturate the reader bound constrain every possible immediate consumer.
The common reader index may be the origin itself, in which case strict ordering excludes it. -/
theorem two_rows (C : AndCountCircuit n) (F U V : Finset (Fin n)) (g : Fin C.size)
    (out : C.outVars=∅) (good : C.eval F=true) (bad : C.eval U=false)
    (unique : ∀ j, born C F j → j=g) (u : born C U g) (v : born C V g)
    (only : ∀ i, i∈live C U → i∈live C V → i=g) : False := by
  obtain ⟨j,b,use⟩ := used_origin C F out good
  have id := unique j b
  subst j
  rcases use with observed|⟨i,lt,edge⟩
  · have yes : C.eval U=true := by
      unfold eval
      exact decide_eq_true (Or.inr ⟨g,observed,birth_pos C U g u⟩)
    simp [bad] at yes
  · exact (ne_of_lt lt) (only i (birth_reader C U g i u edge) (birth_reader C V g i v edge)).symm
end PEqualNP.Outside.L_meta_5060.Routing

namespace PEqualNP.Outside.L_meta_5060.Routing
open PEqualNP.AndCount PEqualNP.AndCount.AndCountCircuit
abbrev V := Fin 42
abbrev I := Fin 19
def L : Array Nat := #[16513,33026,66052,132104,264208,528416,1056832,2097151,34359738369,137438953476,549755813904,2199023255616,4194560,16778240,67112960,268451840,1073807360,4295229440,17180917760]
def R : Array Nat := #[34630270976,69260541952,138521083904,277042167808,554084335616,1108168671232,2216337342464,4398044413952,68719476738,274877906952,1099511627808,2097280,8389120,33556480,134225920,536903680,2147614720,8590458880,0]
def ports (m : Nat) : Finset V := Finset.univ.filter fun v => m.testBit v.val
def bitHit (m : Nat) (p l : V) := m.testBit p.val || m.testBit l.val
def touchRef (i : I) (p l : V) := bitHit (L[i.val]?.getD 0) p l || bitHit (R[i.val]?.getD 0) p l
def birthRef (i : I) (p l : V) := bitHit (L[i.val]?.getD 0) p l && bitHit (R[i.val]?.getD 0) p l
def sampleReads (p l : V) : Finset I := Finset.univ.filter fun i => touchRef i p l
def bank (C : AndCountCircuit 42) (e : Fin C.size ≃ I) :=
  ∀ i, let a := ports (L[(e i).val]?.getD 0); let b := ports (R[(e i).val]?.getD 0)
    (C.leftVars i=a ∧ C.rightVars i=b) ∨ (C.leftVars i=b ∧ C.rightVars i=a)
lemma ports_hits (m : Nat) (p l : V) : hit (ports m) {p,l} ↔ bitHit m p l=true := by
  simp only [hit,ports,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton,
    bitHit,Bool.or_eq_true]
  constructor
  · rintro ⟨v,h,rfl|rfl⟩
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h|h)
    · exact ⟨p,h,Or.inl rfl⟩
    · exact ⟨l,h,Or.inr rfl⟩
lemma bank_profile (C : AndCountCircuit 42) (e : Fin C.size ≃ I) (shape : bank C e) (i : Fin C.size)
    (p l : V) : (touched C {p,l} i ↔ touchRef (e i) p l=true) ∧ (born C {p,l} i ↔ birthRef (e i) p l=true) := by
  rcases shape i with h|h <;>
    simp only [touched,born,h.1,h.2,ports_hits,touchRef,birthRef,Bool.or_eq_true,Bool.and_eq_true] <;> tauto
private theorem numerics :
  (sampleReads 0 22).card=5 ∧ (sampleReads 2 24).card=5 ∧
  (∀ i, i∈sampleReads 0 22 → i∈sampleReads 2 24 → i=7) ∧
  birthRef 7 0 22=true ∧ birthRef 7 2 24=true ∧
  ∀ i, birthRef i 0 26=true → i=7 := by decide +kernel

theorem bank_obstruction (C : AndCountCircuit 42) (e : Fin C.size ≃ I) (shape : bank C e)
    (o : C.outVars=∅) (good : C.eval {0,26}=true) (bad : C.eval {0,22}=false)
    (capA : (live C {0,22}).card ≤ 5) (capB : (live C {2,24}).card ≤ 5) : False := by
  classical
  let g := e.symm 7
  have eq (p l : V) (size : (sampleReads p l).card=5) (lim : (live C {p,l}).card ≤ 5) :
      live C {p,l} = (sampleReads p l).image e.symm := by
    apply saturated
    · rintro i hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      apply (bank_profile C e shape _ p l).1.mpr
      simpa only [e.apply_symm_apply] using (Finset.mem_filter.mp hj).2
    · rwa [Finset.card_image_of_injective _ e.symm.injective,size]
  have eg : e g=7 := e.apply_symm_apply _
  apply two_rows C {0,26} {0,22} {2,24} g o good bad
  · intro j hit
    exact e.injective ((numerics.2.2.2.2.2 _ ((bank_profile C e shape _ _ _).2.mp hit)).trans eg.symm)
  · exact (bank_profile C e shape _ _ _).2.mpr (eg ▸ numerics.2.2.2.1)
  · exact (bank_profile C e shape _ _ _).2.mpr (eg ▸ numerics.2.2.2.2.1)
  · intro i a b
    rw [eq 0 22 numerics.1 capA] at a
    rw [eq 2 24 numerics.2.1 capB] at b
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp a
    obtain ⟨k,hk,h⟩ := Finset.mem_image.mp b
    have kj := e.symm.injective h
    subst k
    exact congrArg e.symm (numerics.2.2.1 _ hj hk)

end PEqualNP.Outside.L_meta_5060.Routing

namespace PEqualNP.Outside.L_meta_5060.Routing
open PEqualNP.AndCount PEqualNP.AndCount.AndCountCircuit
variable {A B I : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [DecidableEq I]
private theorem absent {T : Type*} [Fintype T] [DecidableEq T] (s : Finset T)
    (small : s.card < Fintype.card T) : ∃ t, t ∉ s := by
  by_contra! no
  rw [Finset.eq_univ_of_forall no,Finset.card_univ] at small
  omega

/-- Two other readers of a point can only block their own lines.
The proposed consumer and actual neighbors account for the remaining forbidden choices. -/
theorem avoiding_pair (P : A → Finset I) (L : B → Finset I) (N : A → Finset B)
    (g k : I) (other : k≠g) (a b d : Nat)
    (pointLarge : a < Fintype.card A) (lineLarge : 3*b+d < Fintype.card B)
    (ps : ∀ p, (P p).card=3 ∧ g∈P p) (ls : ∀ l, (L l).card=3 ∧ g∈L l)
    (pwidth : (Finset.univ.filter fun p => k∈P p).card ≤ a)
    (lwidth : ∀ t, t≠g → (Finset.univ.filter fun l => t∈L l).card ≤ b)
    (degree : ∀ p, (N p).card ≤ d) :
    ∃ p l, l∉N p ∧ k∉P p ∪ L l ∧ (P p ∪ L l).card=5 := by
  classical
  obtain ⟨p,hp⟩ := absent _ (lt_of_le_of_lt pwidth pointLarge)
  have noK : k∉P p := fun h => hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  have ec : ((P p).erase g).card=2 := by
    have := Finset.card_erase_add_one (ps p).2
    have := (ps p).1
    omega
  obtain ⟨u,v,ne,pair⟩ := Finset.card_eq_two.mp ec
  have ug : u≠g := by
    have h : u∈(P p).erase g := by rw [pair]; simp
    exact (Finset.mem_erase.mp h).1
  have vg : v≠g := by
    have h : v∈(P p).erase g := by rw [pair]; simp
    exact (Finset.mem_erase.mp h).1
  let X (s : I) := Finset.univ.filter (fun l => s∈L l)
  have band (s : I) (neq : s≠g) : (X s).card ≤ b := lwidth s neq
  let barred := (N p ∪ X k) ∪ (X u ∪ X v)
  have small : barred.card < Fintype.card B := by
    have h1 := Finset.card_union_le (N p) (X k)
    have h2 := Finset.card_union_le (X u) (X v)
    have h3 := Finset.card_union_le (N p ∪ X k) (X u ∪ X v)
    have h4 := degree p
    have h5 := band k other
    have h6 := band u ug
    have h7 := band v vg
    dsimp only [barred]; omega
  obtain ⟨l,hl⟩ := absent barred small
  have clear : l∉N p ∧ k∉L l ∧ u∉L l ∧ v∉L l := by
    simpa [barred,X,not_or,and_assoc] using hl
  have inter : P p ∩ L l = {g} := by
    ext x
    simp only [Finset.mem_inter,Finset.mem_singleton]
    constructor
    · rintro ⟨px,lx⟩
      by_contra xg
      have inside := Finset.mem_erase.mpr ⟨xg,px⟩
      rw [pair] at inside
      rcases Finset.mem_insert.mp inside with eq|otherV
      · exact clear.2.2.1 (eq ▸ lx)
      · exact clear.2.2.2 ((Finset.mem_singleton.mp otherV) ▸ lx)
    · rintro rfl
      exact ⟨(ps p).2,(ls l).2⟩
  refine ⟨p,l,clear.1,fun h => (Finset.mem_union.mp h).elim noK clear.2.1,?_⟩
  have counts := Finset.card_union_add_card_inter (P p) (L l)
  rw [inter,Finset.card_singleton,(ps p).1,(ls l).1] at counts
  omega
end PEqualNP.Outside.L_meta_5060.Routing

namespace PEqualNP.Outside.L_meta_5060.Routing
open PEqualNP.AndCount PEqualNP.AndCount.AndCountCircuit
variable {n : Nat}
def reads (C : AndCountCircuit n) (v : Fin n) : Finset (Fin C.size) :=
  Finset.univ.filter fun i => v∈C.leftVars i ∨ v∈C.rightVars i
lemma mem_reads (C : AndCountCircuit n) (v : Fin n) (i : Fin C.size) :
    i∈reads C v ↔ v∈C.leftVars i ∨ v∈C.rightVars i := by simp [reads]
lemma pair_touch (C : AndCountCircuit n) (p l : Fin n) (i : Fin C.size)
    (h : i∈reads C p ∪ reads C l) : touched C {p,l} i := by
  rcases Finset.mem_union.mp h with a|b
  · rcases (mem_reads ..).mp a with a|a
    · exact Or.inl ⟨p,a,by simp⟩
    · exact Or.inr ⟨p,a,by simp⟩
  · rcases (mem_reads ..).mp b with b|b
    · exact Or.inl ⟨l,b,by simp⟩
    · exact Or.inr ⟨l,b,by simp⟩

theorem broad_unused (C : AndCountCircuit n) (pt ln : Fin 21 → Fin n) (g : Fin C.size)
    (N : Fin 21 → Finset (Fin 21)) (degree : ∀ p, (N p).card ≤ 5)
    (ps : ∀ p, (reads C (pt p)).card=3 ∧ g∈reads C (pt p))
    (ls : ∀ l, (reads C (ln l)).card=3 ∧ g∈reads C (ln l))
    (width : ∀ k, k≠g →
      (Finset.univ.filter fun p => k∈reads C (pt p)).card ≤ 5 ∧
      (Finset.univ.filter fun l => k∈reads C (ln l)).card ≤ 5)
    (hot : ∀ p l, born C {pt p,ln l} g)
    (cap : ∀ p l, l∉N p → (live C {pt p,ln l}).card ≤ 5) :
    ∀ k, k≠g → ¬link C g k := by
  intro k ne edge
  obtain ⟨p,l,anti,missing,count⟩ := avoiding_pair (fun p => reads C (pt p))
    (fun l => reads C (ln l)) N g k ne 5 5 5 (by decide) (by decide)
    ps ls (width k ne).1 (fun t neq => (width t neq).2) degree
  have full : live C {pt p,ln l}=reads C (pt p)∪reads C (ln l) :=
    saturated _ _ _ (fun i h => pair_touch _ _ _ i h) (by rw [count]; exact cap p l anti)
  exact missing (full ▸ birth_reader C _ g k (hot p l) edge)

def hide (C : AndCountCircuit n) (g : Fin C.size) : AndCountCircuit n :=
  { C with leftVars := fun i => if i=g then ∅ else C.leftVars i,
           rightVars := fun i => if i=g then ∅ else C.rightVars i }

theorem hide_eval (C : AndCountCircuit n) (g : Fin C.size) (outside : g∉C.outGates)
    (dead : ∀ i, g < i → ¬link C g i) (U : Finset (Fin n)) :
    (hide C g).eval U = C.eval U := by
  let D := hide C g
  have vals : ∀ d i, i≠g → D.gateValFuel U d i=C.gateValFuel U d i := by
    intro d
    induction d with
    | zero => intro i _; rfl
    | succ d ih =>
      intro i ne
      have left : D.leftVars i=C.leftVars i := by simp [D,hide,ne]
      have right : D.rightVars i=C.rightVars i := by simp [D,hide,ne]
      have arm (B : Finset (Fin n)) (F : Finset (Fin C.size))
          (used : ∀ j ∈ F, link C j i) :
          sideTrue U B F i (D.gateValFuel U d)=sideTrue U B F i (C.gateValFuel U d) := by
        unfold sideTrue
        rw [decide_eq_decide]
        apply or_congr_right
        constructor <;> rintro ⟨j,hj,lt,on⟩ <;> refine ⟨j,hj,lt,?_⟩
        · have jg : j≠g := by rintro rfl; exact dead i lt (used j hj)
          rwa [←ih j jg]
        · have jg : j≠g := by rintro rfl; exact dead i lt (used j hj)
          rwa [ih j jg]
      simp only [gateValFuel,left,right]
      change (sideTrue _ _ (C.leftGates i) i _ && sideTrue _ _ (C.rightGates i) i _) = _
      rw [arm _ _ (fun j h => Or.inl h),arm _ _ (fun j h => Or.inr h)]
  change D.eval U=C.eval U
  unfold eval
  rw [decide_eq_decide]
  apply or_congr_right
  constructor <;> rintro ⟨j,hj,on⟩ <;> refine ⟨j,hj,?_⟩
  · have jg : j≠g := fun h => outside (h ▸ hj)
    exact (vals C.size j jg) ▸ (show D.gateValFuel U C.size j=true from on)
  · have jg : j≠g := fun h => outside (h ▸ hj)
    exact (vals C.size j jg).symm ▸ (show C.gateValFuel U C.size j=true from on)

lemma hide_reads (C : AndCountCircuit n) (g : Fin C.size) (v : Fin n) :
    reads (hide C g) v=(reads C v).erase g := by
  ext i
  rw [mem_reads,Finset.mem_erase,mem_reads]
  by_cases eq : i=g
  · subst i; simp [hide]
  · simp [hide,eq]
end PEqualNP.Outside.L_meta_5060.Routing

namespace PEqualNP.Outside.L_meta_5060.Routing
open PEqualNP.AndCount PEqualNP.AndCount.AndCountCircuit
abbrev Point := Fin 21
def pointV (p : Point) : V := Fin.castAdd 21 p
def lineV (l : Point) : V := Fin.natAdd 21 l
def near (p : Point) : Finset Point := Finset.univ.filter fun l =>
  (l.val+21-p.val)%21 ∈ ([0,5,7,17,20] : List Nat)
private theorem near_five : ∀ p : Point, (near p).card ≤ 5 := by decide +kernel
private theorem nonedge22 : ¬∃ x∈({0,22} : Finset V),∃ y∈({0,22} : Finset V),
    PEqualNP.Outside.L_meta_8528.Donor.plane.Adj x y := by
  letI : DecidableRel PEqualNP.Outside.L_meta_8528.Donor.plane.Adj := PEqualNP.Outside.L_meta_8528.Donor.adjDec
  decide +kernel
private theorem read_card (C : AndCountCircuit 42) (v : V) :
    (reads C v).card=PEqualNP.Outside.L_meta_8528.Donor.readCount C v := by
  have eq : (↑(reads C v) : Set (Fin C.size)) = {i | v∈C.leftVars i ∨ v∈C.rightVars i} := by
    ext i
    exact mem_reads C v i
  rw [PEqualNP.Outside.L_meta_8528.Donor.readCount,←eq,Set.ncard_coe_finset]

/-- A universal mixed gate in a three-reader circuit forces some other gate to draw at least
six variables from one shore. This allows arbitrary predecessors, successors and outputs. -/
theorem broad_wide (C : AndCountCircuit 42)
    (comp : C.Computes PEqualNP.Outside.L_meta_8528.Donor.plane) (o : C.outVars=∅)
    (dis : ∀ i, Disjoint (C.leftVars i) (C.rightVars i)) (sz : C.size=19) (g : Fin C.size)
    (fan : ∀ v, (reads C v).card=3 ∧ g∈reads C v)
    (broad : ∀ p l, born C {pointV p,lineV l} g)
    (cap : ∀ p l, l∉near p → (live C {pointV p,lineV l}).card ≤ 5)
    (width : ∀ k, k≠g →
      (Finset.univ.filter fun p => k∈reads C (pointV p)).card ≤ 5 ∧
      (Finset.univ.filter fun l => k∈reads C (lineV l)).card ≤ 5) : False := by
  have dead := broad_unused C pointV lineV g near near_five
    (fun p => fan (pointV p)) (fun l => fan (lineV l)) width broad cap
  have noOut : g∉C.outGates := by
    intro observed
    have active := birth_pos _ _ _ (broad 0 1)
    have yes : C.eval {0,22}=true := by
      unfold eval
      apply decide_eq_true
      exact Or.inr ⟨g,observed,active⟩
    exact nonedge22 ((comp _).mp yes)
  let D := hide C g
  have compD : D.Computes PEqualNP.Outside.L_meta_8528.Donor.plane := by
    intro U
    rw [show D.eval U=C.eval U from hide_eval C g noOut (fun i lt => dead i (ne_of_gt lt)) U]
    exact comp U
  have disD (i : Fin D.size) : Disjoint (D.leftVars i) (D.rightVars i) := by
    by_cases h : i=g
    · simp [D,hide,h]
    · simpa [D,hide,h] using dis i
  have cheap (v : V) : PEqualNP.Outside.L_meta_8528.Donor.readCount D v ≤ 2 := by
    rw [←read_card,show reads D v=(reads C v).erase g from hide_reads C g v]
    have count := Finset.card_erase_add_one (fan v).2
    have all := (fan v).1
    omega
  have dsz : D.size ≤ 20 := by change C.size ≤ 20; omega
  obtain ⟨_,_,_,v,_,_,_,many,_⟩ := PEqualNP.Outside.L_meta_8528.Donor.sharedExpensive
    compD o disD dsz (fun v => (cheap v).trans (by decide))
  exact (by have := cheap v; omega : False)
end PEqualNP.Outside.L_meta_5060.Routing
