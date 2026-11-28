import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_8947

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def run (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

theorem run_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    run (gs ++ [g]) x = run gs x ++ [g.op.eval (g.inputs.map fun i => (run gs x).getD i false)] := by
  simp [run, List.foldl_append]

theorem run_length (gs : List Gate) (x : List Bool) : (run gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [run]
  | append_singleton gs g ih => rw [run_snoc]; simp [ih]; omega

theorem getD_lt (l : List Bool) (b : Bool) (t : ℕ) (h : t < l.length) :
    (l ++ [b]).getD t false = l.getD t false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_at (l : List Bool) (b : Bool) : (l ++ [b]).getD l.length false = b := by
  simp [List.getD_eq_getElem?_getD]

theorem getD_ltz {α : Type} (z : α) (l : List α) (b : α) (t : ℕ) (h : t < l.length) :
    (l ++ [b]).getD t z = l.getD t z := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_at' {α : Type} (z : α) (l : List α) (b : α) : (l ++ [b]).getD l.length z = b := by
  simp [List.getD_eq_getElem?_getD]

theorem run_prefix (gs hs : List Gate) (x : List Bool) (i : ℕ) (hi : i < x.length + gs.length) :
    (run (gs ++ hs) x).getD i false = (run gs x).getD i false := by
  induction hs using List.reverseRecOn with
  | nil => simp
  | append_singleton hs g ih =>
    rw [← List.append_assoc, run_snoc, getD_ltz false _ _ _ (by
      rw [run_length, List.length_append]; omega), ih]

theorem run_input (gs : List Gate) (x : List Bool) (i : ℕ) (hi : i < x.length) :
    (run gs x).getD i false = x.getD i false := by
  have := run_prefix [] gs x i (by simpa using hi)
  simpa [run] using this

theorem run_gate (gs : List Gate) (x : List Bool) : ∀ (j : ℕ) (hj : j < gs.length),
    (run gs x).getD (x.length + j) false = gs[j].op.eval (gs[j].inputs.map fun i =>
      if i < x.length + j then (run gs x).getD i false else false) := by
  induction gs using List.reverseRecOn with
  | nil => intro j hj; simp at hj
  | append_singleton gs g ih =>
    intro j hj
    have hlen : (run gs x).length = x.length + gs.length := run_length gs x
    have same : ∀ (k : ℕ), k ≤ gs.length → ∀ l : List ℕ,
        (l.map fun i => if i < x.length + k then (run (gs ++ [g]) x).getD i false else false) =
        l.map fun i => if i < x.length + k then (run gs x).getD i false else false := by
      intro k hk l
      refine List.map_congr_left fun i _ => ?_
      split_ifs with h
      · exact run_prefix gs [g] x i (by omega)
      · rfl
    rcases Nat.lt_or_ge j gs.length with h | h
    · rw [List.getElem_append_left h, same j (by omega), run_prefix gs [g] x _ (by omega)]
      exact ih j h
    · have hjj : j = gs.length := by simp at hj; omega
      subst hjj
      have hg : (gs ++ [g])[gs.length] = g := by simp
      rw [hg, same _ le_rfl, run_snoc, ← hlen, getD_at']
      congr 1
      refine List.map_congr_left fun i _ => ?_
      split_ifs with h
      · rfl
      · exact List.getD_eq_default _ _ (by omega)




open PEqualNP.MetaComplexity.NestedCover

theorem orS (n : ℕ) (gs : List Gate) :
    (gs.foldl (CleanedNonEdge.orStep n) []).length = gs.length ∧
    ∀ j (hj : j < gs.length) d, d ∈ (gs.foldl (CleanedNonEdge.orStep n) []).getD j [] ↔
      (d = j ∨ (gs[j].op = GateOp.or ∧ ∃ w ∈ gs[j].inputs, n ≤ w ∧ w < n + j ∧
        d ∈ (gs.foldl (CleanedNonEdge.orStep n) []).getD (w - n) [])) := by
  induction gs using List.reverseRecOn with
  | nil => exact ⟨rfl, fun j hj => by simp at hj⟩
  | append_singleton gs g ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    set r := gs.foldl (CleanedNonEdge.orStep n) [] with hr
    have hold : ∀ i, i < gs.length → (CleanedNonEdge.orStep n r g).getD i [] = r.getD i [] := by
      intro i hi
      exact getD_ltz _ _ _ _ (by omega)
    refine ⟨by simp [CleanedNonEdge.orStep, h1], fun j hj d => ?_⟩
    by_cases hlt : j < gs.length
    · rw [hold j hlt, h2 j hlt d, List.getElem_append_left hlt]
      refine or_congr_right (and_congr_right fun _ => exists_congr fun w =>
        and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun hw => ?_)
      rw [hold _ (by omega)]
    · have hje : j = gs.length := by simp at hj; omega
      subst hje
      have e : (gs ++ [g])[gs.length] = g := by simp
      rw [e]
      have e2 : (CleanedNonEdge.orStep n r g).getD gs.length [] = r.length ::
          (@ite _ (g.op = GateOp.or) (Classical.dec _)
            ((g.inputs.filter (fun w => decide (n ≤ w ∧ w < n + r.length))).flatMap
              (fun w => r.getD (w - n) [])) []) := by
        rw [← h1]
        unfold CleanedNonEdge.orStep
        rw [getD_at']
        congr 1
        split_ifs <;> rfl
      rw [e2, List.mem_cons, h1]
      refine or_congr_right ?_
      split_ifs with ho
      · simp only [List.mem_flatMap, List.mem_filter, decide_eq_true_eq, ho, true_and]
        refine exists_congr fun w => ?_
        constructor
        · rintro ⟨⟨q1, q2, q3⟩, q4⟩
          exact ⟨q1, q2, q3, by rw [hold _ (by omega)]; exact q4⟩
        · rintro ⟨q1, q2, q3, q4⟩
          rw [hold _ (by omega)] at q4
          exact ⟨⟨q1, q2, q3⟩, q4⟩
      · simp [ho]

theorem gate2 {n : ℕ} {C : Circuit} (h : TopForm.IsAO2 n C) {j : ℕ} (hj : j < C.gates.length) :
    C.gates[j] = gateAt C j ∧ (gateAt C j).inputs = [TopForm.opnd C j 0, TopForm.opnd C j 1] ∧
    TopForm.opnd C j 0 < n + j ∧ TopForm.opnd C j 1 < n + j ∧
    ((gateAt C j).op = GateOp.and ∨ (gateAt C j).op = GateOp.or) := by
  have e : gateAt C j = C.gates[j] := List.getD_eq_getElem _ _ hj
  have hm : gateAt C j ∈ C.gates := by rw [e]; exact List.getElem_mem hj
  have hl := h.2.2 _ hm
  obtain ⟨s, t, hst⟩ := List.length_eq_two.1 hl
  have hb := h.2.1 j hj
  rw [hst] at hb
  have e0 : TopForm.opnd C j 0 = s := by unfold TopForm.opnd; rw [hst]; rfl
  have e1 : TopForm.opnd C j 1 = t := by unfold TopForm.opnd; rw [hst]; rfl
  refine ⟨e.symm, by rw [hst, e0, e1], by rw [e0]; exact hb s (by simp),
    by rw [e1]; exact hb t (by simp), h.1 _ hm⟩


theorem inI {N : ℕ} (C : Circuit) (i j : Fin N) : j ∈ TopForm.orIn N C i ↔ j = i := by
  simp only [TopForm.orIn, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (h | ⟨k, _, hr, _⟩)
    · exact Fin.ext h
    · have := hr.1; have := i.isLt; omega
  · intro h; left; rw [h]

theorem inO {N : ℕ} {C : Circuit} (h : TopForm.IsAO2 N C) (j : ℕ) (hj : j < C.gates.length) (ho : (gateAt C j).op = GateOp.or) (i : Fin N) :
    i ∈ TopForm.orIn N C (N + j) ↔ ∃ t : Fin 2, i ∈ TopForm.orIn N C (TopForm.opnd C j t) := by
  obtain ⟨e, hin, h0, h1, _⟩ := gate2 h hj
  obtain ⟨l1, l2⟩ := orS N C.gates
  have mem : ∀ k, CleanedNonEdge.OrReaches N C (N + j) k ↔ k = j ∨ ∃ t : Fin 2, CleanedNonEdge.OrReaches N C (TopForm.opnd C j t) k := by
    intro k
    unfold CleanedNonEdge.OrReaches CleanedNonEdge.orSets
    rw [Nat.add_sub_cancel_left, l2 j hj k, e, hin]
    constructor
    · rintro ⟨_, h | ⟨_, w, hw, h2, h3, h4⟩⟩
      · exact Or.inl h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact Or.inr ⟨0, h2, h4⟩
        · exact Or.inr ⟨1, h2, h4⟩
    · rintro (h | ⟨t, h2, h4⟩)
      · exact ⟨by omega, Or.inl h⟩
      · refine ⟨by omega, Or.inr ⟨ho, TopForm.opnd C j t, ?_, h2, ?_, h4⟩⟩
        · fin_cases t <;> simp
        · fin_cases t <;> assumption
  simp only [TopForm.orIn, Finset.mem_filter, Finset.mem_univ, true_and, mem]
  constructor
  · rintro (h | ⟨k, hk, rfl | ⟨t, ht⟩, hko, hi⟩)
    · have := i.isLt; omega
    · rw [hin] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with hi | hi
      · exact ⟨0, Or.inl hi⟩
      · exact ⟨1, Or.inl hi⟩
    · exact ⟨t, Or.inr ⟨k, hk, ht, hko, hi⟩⟩
  · rintro ⟨t, h | ⟨k, hk, hr, hko, hi⟩⟩
    · refine Or.inr ⟨j, hj, Or.inl rfl, ho, ?_⟩
      rw [hin, h]
      fin_cases t <;> simp
    · exact Or.inr ⟨k, hk, Or.inr ⟨t, hr⟩, hko, hi⟩

theorem inA {N : ℕ} {C : Circuit} (h : TopForm.IsAO2 N C) (j : ℕ) (hj : j < C.gates.length) (ho : (gateAt C j).op = GateOp.and) (i : Fin N) :
    i ∉ TopForm.orIn N C (N + j) := by
  obtain ⟨e, _⟩ := gate2 h hj
  obtain ⟨l1, l2⟩ := orS N C.gates
  intro hi
  simp only [TopForm.orIn, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  rcases hi with hi | ⟨k, hk, ⟨_, hr⟩, hko, _⟩
  · have := i.isLt; omega
  · unfold CleanedNonEdge.orSets at hr
    rw [Nat.add_sub_cancel_left, l2 j hj k, e] at hr
    rcases hr with rfl | ⟨h2, _⟩
    · rw [ho] at hko; cases hko
    · rw [ho] at h2; cases h2

theorem opl {N : ℕ} {C : Circuit} (h : TopForm.IsAO2 N C) (j : ℕ) (hj : j < C.gates.length) (t : Fin 2) : TopForm.opnd C j t < N + j := by
  obtain ⟨_, _, h0, h1, _⟩ := gate2 h hj
  fin_cases t <;> assumption

theorem gval {N : ℕ} {C : Circuit} (h : TopForm.IsAO2 N C) (x : List Bool) (hx : x.length = N) (j : ℕ) (hj : j < C.gates.length) :
    PEqualNP.CircuitLowerBounds.wireValue C x (N + j) = (gateAt C j).op.eval [PEqualNP.CircuitLowerBounds.wireValue C x (TopForm.opnd C j 0), PEqualNP.CircuitLowerBounds.wireValue C x (TopForm.opnd C j 1)] := by
  obtain ⟨e, hin, h0, h1, _⟩ := gate2 h hj
  have := run_gate C.gates x j hj
  rw [hx, e, hin] at this
  simp only [List.map_cons, List.map_nil, if_pos h0, if_pos h1] at this
  exact this


open PEqualNP.GenericRejection
lemma incidenceInput_length {N : ℕ} (X Y : Finset (Fin N)) :
    (incidenceInput X Y).length = N + N := by
  simp [incidenceInput]

lemma incidenceInput_getD_pt {N : ℕ} (X Y : Finset (Fin N)) (p : Fin N) :
    (incidenceInput X Y).getD p.val false = decide (p ∈ X) := by
  have hlt1 : p.val < (List.ofFn fun x : Fin N => decide (x ∈ X)).length := by simp
  have hlt2 : p.val < (incidenceInput X Y).length := by
    rw [incidenceInput_length]; exact Nat.lt_trans p.isLt (by omega)
  rw [List.getD_eq_getElem _ _ hlt2]
  simp only [incidenceInput, List.getElem_append_left hlt1, List.getElem_ofFn, Fin.eta]

lemma incidenceInput_getD_ln {N : ℕ} (X Y : Finset (Fin N)) (l : Fin N) :
    (incidenceInput X Y).getD (N + l.val) false = decide (l ∈ Y) := by
  have hlt2 : N + l.val < (incidenceInput X Y).length := by
    rw [incidenceInput_length]; omega
  rw [List.getD_eq_getElem _ _ hlt2]
  simp only [incidenceInput]
  have hge : (List.ofFn fun x : Fin N => decide (x ∈ X)).length ≤ N + l.val := by simp
  rw [List.getElem_append_right hge]
  simp only [List.length_ofFn, Nat.add_sub_cancel_left, List.getElem_ofFn, Fin.eta]


def Safe {N : ℕ} (q : ℕ) (L : Fin N → Finset (Fin N)) (C : Circuit) (w : ℕ) : Prop :=
  ∀ X Y : Finset (Fin N), Y.card ≤ q → IsFalseInput L X Y →
    wireValue C (incidenceInput X Y) w = false

def Yes {N : ℕ} (C : Circuit) (p l : Fin N) (w : ℕ) : Prop :=
  wireValue C (incidenceInput {p} {l}) w = true

lemma rawUnsafe {N q : ℕ} (L : Fin N → Finset (Fin N)) (C : Circuit)
    (hq : 1 ≤ q) {w : ℕ} (hw : w < N+N) : ¬ Safe q L C w := by
  intro safe
  by_cases h : w < N
  · let p : Fin N := ⟨w,h⟩
    have no := safe {p} ∅ (by simp) (by simp [IsFalseInput])
    change (run C.gates (incidenceInput {p} (∅ : Finset (Fin N)))).getD w false = false at no
    rw [run_input _ _ _ (by rw [incidenceInput_length]; omega)] at no
    change (incidenceInput {p} (∅ : Finset (Fin N))).getD p.val false = false at no
    rw [incidenceInput_getD_pt] at no
    simpa using no
  · let l : Fin N := ⟨w-N,by omega⟩
    have no := safe ∅ {l} (by simpa using hq) (by simp [IsFalseInput])
    change (run C.gates (incidenceInput (∅ : Finset (Fin N)) {l})).getD w false = false at no
    rw [run_input _ _ _ (by rw [incidenceInput_length]; omega)] at no
    have he : w=N+l.val := by dsimp [l]; omega
    rw [he,incidenceInput_getD_ln] at no
    simpa using no

lemma firstBirth {N q : ℕ} (L : Fin N → Finset (Fin N)) (C : Circuit)
    (hq : 1 ≤ q) (ao : TopForm.IsAO2 (N+N) C) (ho : C.output < N+N+C.size)
    (safe : Safe q L C C.output) {p l : Fin N} (on : Yes C p l C.output) :
    ∃ j < C.size, (gateAt C j).op = GateOp.and ∧ Safe q L C (N+N+j) ∧ Yes C p l (N+N+j) ∧
      (∀ w < N+N+j, Safe q L C w → ¬Yes C p l w) ∧
      ∀ t : Fin 2, ¬ Safe q L C (TopForm.opnd C j t) := by
  classical
  let B := fun w => Safe q L C w ∧ Yes C p l w
  have ex : ∃ w, B w := ⟨C.output,safe,on⟩
  let w := Nat.find ex
  have hb : B w := Nat.find_spec ex
  have small : w ≤ C.output := Nat.find_min' ex ⟨safe,on⟩
  have before : ∀ i < w, Safe q L C i → ¬ Yes C p l i :=
    fun i hi hs hy => Nat.find_min ex hi ⟨hs,hy⟩
  have hw : N+N ≤ w := by
    by_contra! lt
    exact rawUnsafe L C hq lt hb.1
  let j := w-(N+N)
  have ew : N+N+j=w := by dsimp [j]; omega
  have hj : j < C.gates.length := by change C.output < N+N+C.gates.length at ho; omega
  obtain ⟨_,_,_,_,hop⟩ := gate2 ao hj
  have hv : ∀ X Y : Finset (Fin N), wireValue C (incidenceInput X Y) w =
      (gateAt C j).op.eval [wireValue C (incidenceInput X Y) (TopForm.opnd C j 0),
        wireValue C (incidenceInput X Y) (TopForm.opnd C j 1)] := by
    intro X Y
    simpa only [ew] using gval ao (incidenceInput X Y) (incidenceInput_length _ _) j hj
  have yon := hb.2
  change wireValue C (incidenceInput {p} {l}) w = true at yon
  rw [hv] at yon
  have earlier (t : Fin 2) : TopForm.opnd C j t < w := ew ▸ opl ao j hj t
  rcases hop with hop | hop
  · refine ⟨j,hj,hop,ew.symm ▸ hb.1,ew.symm ▸ hb.2,ew.symm ▸ before,?_⟩
    simp only [hop,GateOp.eval,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] at yon
    intro t st
    apply before _ (earlier t) st
    fin_cases t
    · exact yon.1
    · exact yon.2
  · have psafe (t : Fin 2) : Safe q L C (TopForm.opnd C j t) := by
      intro X Y lo neg
      have h := hb.1 X Y lo neg
      rw [hv,hop] at h
      simp only [GateOp.eval,List.any_cons,List.any_nil,Bool.or_false,Bool.or_eq_false_iff] at h
      fin_cases t
      · exact h.1
      · exact h.2
    rw [hop] at yon
    simp only [GateOp.eval,List.any_cons,List.any_nil,Bool.or_false,Bool.or_eq_true] at yon
    exact False.elim (yon.elim (before _ (earlier 0) (psafe 0)) (before _ (earlier 1) (psafe 1)))

end PEqualNP.Outside.L_meta_8947
