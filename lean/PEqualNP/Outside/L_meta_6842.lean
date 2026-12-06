import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_6842

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def stp (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl stp x := rfl

theorem fold_length (gs : List Gate) : ∀ (w : List Bool), (gs.foldl stp w).length = w.length + gs.length := by
  induction gs with
  | nil => intro w; simp
  | cons g gs ih => intro w; simp only [List.foldl_cons]; rw [ih]; simp [stp]; omega

theorem fold_getD_lt (gs : List Gate) : ∀ (w : List Bool) (i : ℕ), i < w.length →
    (gs.foldl stp w).getD i false = w.getD i false := by
  induction gs with
  | nil => intro w i _; rfl
  | cons g gs ih =>
    intro w i hi
    simp only [List.foldl_cons]
    rw [ih _ _ (by simp [stp]; omega)]
    simp only [stp]; rw [List.getD_append _ _ _ _ hi]

theorem eraseIdx_getD (l : List Bool) (i j : ℕ) :
    (l.eraseIdx i).getD j false = if j < i then l.getD j false else l.getD (j+1) false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eraseIdx]
  split_ifs <;> simp [List.getD_eq_getElem?_getD]

def rho (i w r : ℕ) : ℕ := if r < i then r else if r = i then w else r - 1

def rel (i w : ℕ) (g : Gate) : Gate := ⟨g.op, g.inputs.map (rho i w)⟩

theorem read_rho (V : List Bool) (i w r : ℕ) (hi : i < V.length)
    (hw : r = i → (w < i ∨ V.length ≤ w) ∧ V.getD w false = V.getD i false) :
    (V.eraseIdx i).getD (rho i w r) false = V.getD r false := by
  unfold rho
  by_cases h1 : r < i
  · rw [if_pos h1, eraseIdx_getD, if_pos h1]
  rw [if_neg h1]
  by_cases h2 : r = i
  · rw [if_pos h2]
    obtain ⟨hr, he⟩ := hw h2
    rw [h2, ← he, eraseIdx_getD]
    rcases hr with hr | hr
    · rw [if_pos hr]
    · rw [if_neg (by omega), List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ hr]
  · rw [if_neg h2, eraseIdx_getD, if_neg (by omega)]
    congr 1; omega

theorem del_fold (i w : ℕ) (B : List Gate) : ∀ (V : List Bool), i < V.length →
    ((∃ g ∈ B, i ∈ g.inputs) → (w < i ∨ V.length + B.length ≤ w) ∧ V.getD w false = V.getD i false) →
    (B.map (rel i w)).foldl stp (V.eraseIdx i) = (B.foldl stp V).eraseIdx i := by
  induction B with
  | nil => intro V _ _; rfl
  | cons g B ih =>
    intro V hi hg
    simp only [List.map_cons, List.foldl_cons]
    have hstep : stp (V.eraseIdx i) (rel i w g) = (stp V g).eraseIdx i := by
      simp only [stp, rel]
      rw [List.eraseIdx_append_of_lt_length hi]
      congr 3
      rw [List.map_map]
      apply List.map_congr_left
      intro r hr
      simp only [Function.comp]
      apply read_rho V i w r hi
      intro hri
      obtain ⟨h1, h2⟩ := hg ⟨g, List.mem_cons_self .., hri ▸ hr⟩
      refine ⟨?_, h2⟩
      rcases h1 with h1 | h1
      · exact Or.inl h1
      · right; simp at h1; omega
    rw [hstep]
    apply ih
    · simp [stp]; omega
    · intro hB
      obtain ⟨h1, h2⟩ := hg (by obtain ⟨g', hg', hi'⟩ := hB; exact ⟨g', List.mem_cons_of_mem _ hg', hi'⟩)
      have hlen : (stp V g).length = V.length + 1 := by simp [stp]
      rcases h1 with h1 | h1
      · refine ⟨Or.inl h1, ?_⟩
        simp only [stp]
        rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ hi]; exact h2
      · refine ⟨Or.inr (by simp at h1; omega), ?_⟩
        simp only [stp]
        rw [List.getD_append _ _ _ _ hi, List.getD_eq_default _ _ (by simp at h1 ⊢; omega)]
        rw [List.getD_eq_default _ _ (by simp at h1; omega)] at h2; exact h2

def delC (n k w : ℕ) (C : Circuit) : Circuit :=
  ⟨C.gates.take k ++ (C.gates.drop (k+1)).map (rel (n+k) w), rho (n+k) w C.output⟩

theorem delC_wires (n k w : ℕ) (C : Circuit) (hk : k < C.gates.length) (x : List Bool)
    (hx : x.length = n)
    (hw : (∃ g ∈ C.gates.drop (k+1), n + k ∈ g.inputs) ∨ C.output = n + k →
      (w < n + k ∨ n + C.gates.length ≤ w) ∧ (C.wires x).getD w false = (C.wires x).getD (n+k) false) :
    (delC n k w C).wires x = (C.wires x).eraseIdx (n+k) := by
  have hsplit : C.gates = C.gates.take k ++ C.gates[k] :: C.gates.drop (k+1) := by
    simp
  have hP : ((C.gates.take k).foldl stp x).length = n + k := by
    rw [fold_length]; simp; omega
  rw [wires_eq, wires_eq]
  simp only [delC]
  conv_rhs => rw [hsplit]
  rw [List.foldl_append, List.foldl_append, List.foldl_cons]
  have hE : (stp ((C.gates.take k).foldl stp x) C.gates[k]).eraseIdx (n+k) =
      (C.gates.take k).foldl stp x := by
    simp only [stp]
    rw [← hP, List.eraseIdx_append_of_length_le (le_refl _)]; simp
  conv_lhs => rw [← hE]
  have hlenV : (stp ((C.gates.take k).foldl stp x) C.gates[k]).length = n + k + 1 := by
    simp [stp, hP]
  have hW : ∀ j, j < n + k + 1 → (C.wires x).getD j false =
      (stp ((C.gates.take k).foldl stp x) C.gates[k]).getD j false := by
    intro j hj
    rw [wires_eq]; conv_lhs => rw [hsplit]
    rw [List.foldl_append, List.foldl_cons]
    exact fold_getD_lt _ _ _ (by omega)
  have hWlen : (C.wires x).length = n + C.gates.length := by
    rw [wires_eq, fold_length, hx]
  apply del_fold
  · omega
  · intro hB
    obtain ⟨h1, h2⟩ := hw (Or.inl hB)
    rcases h1 with h1 | h1
    · refine ⟨Or.inl h1, ?_⟩
      rw [← hW _ (by omega), ← hW _ (by omega)]; exact h2
    · refine ⟨Or.inr (by rw [hlenV]; simp; omega), ?_⟩
      rw [List.getD_eq_default _ _ (by omega), ← hW _ (by omega), ← h2,
        List.getD_eq_default _ _ (by omega)]

theorem delC_eval (n k w : ℕ) (C : Circuit) (hk : k < C.gates.length) (x : List Bool)
    (hx : x.length = n)
    (hw : (∃ g ∈ C.gates.drop (k+1), n + k ∈ g.inputs) ∨ C.output = n + k →
      (w < n + k ∨ n + C.gates.length ≤ w) ∧ (C.wires x).getD w false = (C.wires x).getD (n+k) false) :
    (delC n k w C).eval x = C.eval x := by
  have hWlen : (C.wires x).length = n + C.gates.length := by
    rw [wires_eq, fold_length, hx]
  simp only [Circuit.eval]
  rw [delC_wires n k w C hk x hx hw]
  simp only [delC]
  apply read_rho _ _ _ _ (by omega)
  intro ho
  obtain ⟨h1, h2⟩ := hw (Or.inr ho)
  refine ⟨?_, h2⟩
  rcases h1 with h1 | h1
  · exact Or.inl h1
  · right; omega

theorem not_min_of_del (n k w : ℕ) (C : Circuit) (hC : Monotone2 C) (hk : k < C.gates.length)
    (hw : (∃ g ∈ C.gates.drop (k+1), n + k ∈ g.inputs) ∨ C.output = n + k →
      (w < n + k ∨ n + C.gates.length ≤ w) ∧ ∀ x : Fin n → Bool,
        (C.wires (List.ofFn x)).getD w false = (C.wires (List.ofFn x)).getD (n+k) false) :
    ¬ IsMinimalMonoCircuit n C := by
  intro hmin
  have hD : Monotone2 (delC n k w C) := by
    intro g hg
    simp only [delC, List.mem_append, List.mem_map] at hg
    rcases hg with hg | ⟨g0, hg0, rfl⟩
    · exact hC g (List.mem_of_mem_take hg)
    · have := hC g0 (List.mem_of_mem_drop hg0)
      simpa [rel] using this
  have hf : circuitFun n (delC n k w C) = circuitFun n C := by
    funext x
    simp only [circuitFun]
    apply delC_eval n k w C hk _ (by simp)
    intro h
    obtain ⟨h1, h2⟩ := hw h
    exact ⟨h1, h2 x⟩
  have := hmin.2 _ hD hf
  simp [Circuit.size, delC] at this
  omega

theorem gate_formula (C : Circuit) (x : List Bool) (j : ℕ) (hj : j < C.gates.length) :
    (C.wires x).getD (x.length + j) false = (C.gates[j]).op.eval ((C.gates[j]).inputs.map
      fun i => if i < x.length + j then (C.wires x).getD i false else false) := by
  have hsplit : C.gates = C.gates.take j ++ C.gates[j] :: C.gates.drop (j+1) := by simp
  have hP : ((C.gates.take j).foldl stp x).length = x.length + j := by
    rw [fold_length]; simp; omega
  have hW : ∀ i, i < x.length + j + 1 → (C.wires x).getD i false =
      (stp ((C.gates.take j).foldl stp x) C.gates[j]).getD i false := by
    intro i hi
    rw [wires_eq]; conv_lhs => rw [hsplit]
    rw [List.foldl_append, List.foldl_cons]
    exact fold_getD_lt _ _ _ (by simp [stp, hP]; omega)
  rw [hW _ (by omega)]
  simp only [stp]
  rw [List.getD_append_right _ _ _ _ (by omega)]
  rw [hP, Nat.sub_self]
  simp only [List.getD_cons_zero]
  congr 2
  funext i
  split_ifs with h
  · rw [hW _ (by omega)]; simp only [stp]; rw [List.getD_append _ _ _ _ (by omega)]
  · rw [List.getD_eq_default _ _ (by omega)]

theorem eval_mono (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (l : List ℕ)
    (f g : ℕ → Bool) (h : ∀ i, f i = true → g i = true) :
    op.eval (l.map f) = true → op.eval (l.map g) = true := by
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map]
    intro H b ⟨i, hi, hb⟩; subst hb; exact h i (H _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map]
    rintro ⟨b, ⟨i, hi, rfl⟩, hb⟩; exact ⟨g i, ⟨i, hi, rfl⟩, h i hb⟩

theorem mono_fold (gs : List Gate) (hg : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) :
    ∀ V1 V2 : List Bool, V1.length = V2.length →
    (∀ i, V1.getD i false = true → V2.getD i false = true) →
    ∀ i, (gs.foldl stp V1).getD i false = true → (gs.foldl stp V2).getD i false = true := by
  induction gs with
  | nil => intro V1 V2 _ h; exact h
  | cons g gs ih =>
    intro V1 V2 hl h
    simp only [List.foldl_cons]
    have hg0 := hg g List.mem_cons_self
    apply ih (fun g' hg' => hg g' (List.mem_cons_of_mem _ hg')) _ _ (by simp [stp, hl])
    intro i hi
    simp only [stp] at hi ⊢
    by_cases hlt : i < V1.length
    · rw [List.getD_append _ _ _ _ hlt] at hi
      rw [List.getD_append _ _ _ _ (hl ▸ hlt)]; exact h i hi
    · rw [List.getD_append_right _ _ _ _ (by omega)] at hi
      rw [List.getD_append_right _ _ _ _ (by omega), ← hl]
      cases hd : i - V1.length with
      | zero =>
        rw [hd] at hi; simp only [List.getD_cons_zero] at hi ⊢
        exact eval_mono _ hg0 _ _ _ h hi
      | succ t => rw [hd] at hi; simp at hi

open PEqualNP.EdgeOwnership in
theorem gv_formula (n : ℕ) (C : Circuit) (x : Fin n → Bool) (j : ℕ) (hj : j < C.gates.length) :
    gateVal n C j x = (C.gates[j]).op.eval ((C.gates[j]).inputs.map fun i =>
      if i < n + j then (C.wires (List.ofFn x)).getD i false else false) := by
  have := gate_formula C (List.ofFn x) j hj
  simp only [List.length_ofFn] at this
  exact this

theorem wire_in (n : ℕ) (C : Circuit) (x : Fin n → Bool) (i : ℕ) (hi : i < n) :
    (C.wires (List.ofFn x)).getD i false = x ⟨i, hi⟩ := by
  rw [wires_eq, fold_getD_lt _ _ _ (by simpa using hi)]
  simp [List.getD_eq_getElem?_getD, hi]

open PEqualNP.EdgeOwnership in
theorem wire_gate (n : ℕ) (C : Circuit) (x : Fin n → Bool) (i : ℕ) (hi : n ≤ i) :
    (C.wires (List.ofFn x)).getD i false = gateVal n C (i - n) x := by
  unfold gateVal; congr 1; omega

theorem wires_len (n : ℕ) (C : Circuit) (x : Fin n → Bool) :
    (C.wires (List.ofFn x)).length = n + C.gates.length := by
  rw [wires_eq, fold_length]; simp

theorem mono_wires (n : ℕ) (C : Circuit) (hC : Monotone2 C) (x y : Fin n → Bool)
    (hxy : ∀ i, x i = true → y i = true) (i : ℕ) :
    (C.wires (List.ofFn x)).getD i false = true → (C.wires (List.ofFn y)).getD i false = true := by
  rw [wires_eq, wires_eq]
  apply mono_fold
  · intro g hg
    have := (hC g hg).1
    simpa using this
  · simp
  · intro i hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn] at hi ⊢
    by_cases h : i < n
    · simp [h] at hi ⊢; exact hxy _ hi
    · simp [h] at hi

theorem op_cases (C : Circuit) (hC : Monotone2 C) (m : ℕ) (hm : m < C.gates.length) :
    ((C.gates[m]).op = GateOp.and ∨ (C.gates[m]).op = GateOp.or) ∧ (C.gates[m]).inputs.length ≤ 2 := by
  have := hC _ (List.getElem_mem hm)
  simpa using this

open PEqualNP.EdgeOwnership in
theorem part1 (n : ℕ) (C : Circuit) (hmin : IsMinimalMonoCircuit n C)
    (h0 : C.eval (List.ofFn fun _ : Fin n => false) = false) :
    ∀ j < C.size, gateVal n C j (fun _ => false) = false := by
  classical
  by_contra hcon
  have hex : ∃ j, j < C.size ∧ gateVal n C j (fun _ => false) = true := by
    by_contra hne
    apply hcon
    intro j hj
    by_contra hv
    exact hne ⟨j, hj, by simpa using hv⟩
  obtain ⟨hj, hv⟩ := Nat.find_spec hex
  have hlt : ∀ i < Nat.find hex, gateVal n C i (fun _ => false) = false := by
    intro i hi
    have := Nat.find_min hex hi
    have hi' : i < C.size := by omega
    simpa [hi'] using this
  set j := Nat.find hex with hjdef
  have hjl : j < C.gates.length := hj
  rw [gv_formula n C _ j hjl] at hv
  have hrd : ∀ i, (if i < n + j then (C.wires (List.ofFn fun _ : Fin n => false)).getD i false
      else false) = false := by
    intro i
    split_ifs with h
    · by_cases hin : i < n
      · rw [wire_in n C _ i hin]
      · rw [wire_gate n C _ i (by omega)]; exact hlt _ (by omega)
    · rfl
  simp only [hrd] at hv
  have hop := (op_cases C hmin.1 j hjl).1
  have hnil : (C.gates[j]).inputs = [] ∧ (C.gates[j]).op = GateOp.and := by
    rcases hop with h | h
    · refine ⟨?_, h⟩
      rw [h] at hv
      cases hL : (C.gates[j]).inputs with
      | nil => rfl
      | cons a l => rw [hL] at hv; simp [GateOp.eval] at hv
    · rw [h] at hv; simp [GateOp.eval] at hv
  have hconst : ∀ x : Fin n → Bool, (C.wires (List.ofFn x)).getD (n + j) false = true := by
    intro x
    have := gv_formula n C x j hjl
    unfold gateVal at this
    rw [this, hnil.1, hnil.2]; rfl
  have hout : C.output ≠ n + j := by
    intro ho
    have := hconst (fun _ => false)
    unfold Circuit.eval at h0
    rw [ho] at h0
    rw [this] at h0; exact Bool.noConfusion h0
  by_cases hr : ∃ m, ∃ hm : m < C.gates.length, j < m ∧ n + j ∈ (C.gates[m]).inputs
  · obtain ⟨m, hm, hjm, hmem⟩ := hr
    obtain ⟨hopm, hlen⟩ := op_cases C hmin.1 m hm
    have hvm : ∀ x : Fin n → Bool, (C.wires (List.ofFn x)).getD (n + m) false =
        (C.gates[m]).op.eval ((C.gates[m]).inputs.map fun i =>
          if i < n + m then (C.wires (List.ofFn x)).getD i false else false) :=
      fun x => gv_formula n C x m hm
    have hrj : ∀ x : Fin n → Bool, (if n + j < n + m then (C.wires (List.ofFn x)).getD (n + j) false
        else false) = true := by
      intro x; rw [if_pos (by omega)]; exact hconst x
    have hbig : ∀ x : Fin n → Bool, (C.wires (List.ofFn x)).getD (n + C.gates.length) false = false :=
      fun x => List.getD_eq_default _ _ (by rw [wires_len])

    have key : ∀ r, ((C.gates[m]).inputs = [n + j, r] ∨ (C.gates[m]).inputs = [r, n + j]) →
        ¬ IsMinimalMonoCircuit n C := by
      intro r hrL
      have hval : ∀ x : Fin n → Bool, (C.wires (List.ofFn x)).getD (n + m) false =
          (C.gates[m]).op.eval [true, if r < n + m then (C.wires (List.ofFn x)).getD r false else false] := by
        intro x
        rw [hvm x]
        rcases hrL with hL | hL <;> rw [hL] <;> simp only [List.map_cons, List.map_nil, hrj x] <;>
          rcases hopm with h | h <;> rw [h] <;> simp [GateOp.eval, Bool.and_comm, Bool.or_comm]
      rcases hopm with h | h
      · by_cases hrm : r < n + m
        · apply not_min_of_del n m r C hmin.1 hm
          intro _
          refine ⟨Or.inl hrm, fun x => ?_⟩
          rw [hval x, h, if_pos hrm]; simp [GateOp.eval]
        · apply not_min_of_del n m (n + C.gates.length) C hmin.1 hm
          intro _
          refine ⟨Or.inr le_rfl, fun x => ?_⟩
          rw [hval x, h, if_neg hrm, hbig x]; simp [GateOp.eval]
      · apply not_min_of_del n m (n + j) C hmin.1 hm
        intro _
        refine ⟨Or.inl (by omega), fun x => ?_⟩
        rw [hval x, h, hconst x]; simp [GateOp.eval]
    rcases hL : (C.gates[m]).inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
    · rw [hL] at hmem; simp at hmem
    · rw [hL] at hmem; simp at hmem; subst hmem
      refine not_min_of_del n m (n + j) C hmin.1 hm (fun _ => ⟨Or.inl (by omega), fun x => ?_⟩) hmin
      rw [hconst x, hvm x, hL]
      simp only [List.map_cons, List.map_nil, hrj x]
      rcases hopm with h | h <;> rw [h] <;> simp [GateOp.eval]
    · rw [hL] at hmem; simp at hmem
      rcases hmem with rfl | rfl
      · exact key b (Or.inl hL) hmin
      · exact key a (Or.inr hL) hmin
    · rw [hL] at hlen; simp at hlen
  · refine not_min_of_del n j 0 C hmin.1 hjl ?_ hmin
    rintro (⟨g, hg, hgi⟩ | ho)
    · exfalso; apply hr
      obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hg
      refine ⟨j + 1 + t, by simp at ht; omega, by omega, ?_⟩
      simpa using hgi
    · exact absurd ho hout

theorem gateAt_eq (C : Circuit) (j : ℕ) (hj : j < C.gates.length) :
    NestedCover.gateAt C j = C.gates[j] := by
  unfold NestedCover.gateAt; simp [List.getD_eq_getElem?_getD, hj]

theorem and_absorb (n : ℕ) (C : Circuit) (hmin : IsMinimalMonoCircuit n C) (g : ℕ)
    (hg : g < C.gates.length) (hand : (C.gates[g]).op = GateOp.and) (a b : ℕ)
    (hL : (C.gates[g]).inputs = [a, b] ∨ (C.gates[g]).inputs = [b, a]) (ha : a < n + g)
    (hb : b < n + g)
    (himp : ∀ x : Fin n → Bool, (C.wires (List.ofFn x)).getD b false = true →
      (C.wires (List.ofFn x)).getD a false = true) : False := by
  refine not_min_of_del n g b C hmin.1 hg (fun _ => ⟨Or.inl hb, fun x => ?_⟩) hmin
  have := gv_formula n C x g hg
  unfold PEqualNP.EdgeOwnership.gateVal at this
  rw [this, hand]
  have himpx := himp x
  rcases hL with hL | hL <;> rw [hL] <;>
    simp only [List.map_cons, List.map_nil, if_pos ha, if_pos hb, GateOp.eval] <;>
    cases hbv : (C.wires (List.ofFn x)).getD b false <;> simp_all

end PEqualNP.Outside.L_meta_6842

open PEqualNP.Outside.L_meta_6842 in
theorem PEqualNP.Outside.L_meta_6842 :
∀ (x1 : ℕ) (x2 : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.MetaComplexity.IsMinimalMonoCircuit x1 x2 → x2.eval (List.ofFn fun (x4 : Fin x1) => Bool.false) = Bool.false → (∀ x5 < x2.size, (PEqualNP.EdgeOwnership.gateVal x1 x2 x5 fun (x7 : Fin x1) => Bool.false) = Bool.false) ∧ ∀ x5 < x2.size, (PEqualNP.MetaComplexity.NestedCover.gateAt x2 x5).op = PEqualNP.CircuitLowerBounds.GateOp.and → ∀ (x8 : Fin x1), PEqualNP.EdgeOwnership.gateVal x1 x2 x5 (PEqualNP.EdgeOwnership.pairInput x8 x8) = Bool.true → (∀ x10 < x5, (PEqualNP.MetaComplexity.NestedCover.gateAt x2 x10).op = PEqualNP.CircuitLowerBounds.GateOp.and → PEqualNP.EdgeOwnership.gateVal x1 x2 x10 (PEqualNP.EdgeOwnership.pairInput x8 x8) = Bool.false) → ∃ x11 < x5, ∃ x12 < x5, x11 ≠ x12 ∧ (PEqualNP.MetaComplexity.NestedCover.gateAt x2 x5).inputs = [x1 + x11, x1 + x12] ∧ (PEqualNP.MetaComplexity.NestedCover.gateAt x2 x11).op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ (PEqualNP.MetaComplexity.NestedCover.gateAt x2 x12).op = PEqualNP.CircuitLowerBounds.GateOp.or := by
  intro n C hmin h0
  have p1 := part1 n C hmin h0
  refine ⟨p1, ?_⟩
  intro g hg hand u hv hprev
  have hgl : g < C.gates.length := hg
  rw [gateAt_eq C g hgl] at hand ⊢
  rw [gv_formula n C _ g hgl, hand] at hv
  have hread : ∀ i ∈ (C.gates[g]).inputs, i < n + g ∧
      (C.wires (List.ofFn (PEqualNP.EdgeOwnership.pairInput u u))).getD i false = true := by
    intro i hi
    simp only [PEqualNP.CircuitLowerBounds.GateOp.eval, List.all_eq_true, List.mem_map] at hv
    have := hv _ ⟨i, hi, rfl⟩
    split_ifs at this with h
    · exact ⟨h, this⟩
    · exact absurd this (by simp)
  have hvar : ∀ i ∈ (C.gates[g]).inputs, i < n → i = u.val := by
    intro i hi hin
    have := (hread i hi).2
    rw [wire_in n C _ i hin] at this
    simp [PEqualNP.EdgeOwnership.pairInput] at this
    rw [← this]
  have hgate : ∀ i ∈ (C.gates[g]).inputs, n ≤ i → i - n < g ∧
      (PEqualNP.MetaComplexity.NestedCover.gateAt C (i - n)).op =
        PEqualNP.CircuitLowerBounds.GateOp.or := by
    intro i hi hni
    have h1 := hread i hi
    refine ⟨by omega, ?_⟩
    rw [gateAt_eq C (i - n) (by omega)]
    rcases (op_cases C hmin.1 (i - n) (by omega)).1 with h | h
    · exfalso
      have := hprev (i - n) (by omega) (by rw [gateAt_eq C (i - n) (by omega)]; exact h)
      rw [← wire_gate n C _ i hni, h1.2] at this
      exact Bool.noConfusion this
    · exact h
  have hlen := (op_cases C hmin.1 g hgl).2
  rcases hL : (C.gates[g]).inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
  · exfalso
    have := p1 g hg
    rw [gv_formula n C _ g hgl, hand, hL] at this
    exact Bool.noConfusion this
  · exfalso
    have ha := hread a (by rw [hL]; simp)
    refine not_min_of_del n g a C hmin.1 hgl (fun _ => ⟨Or.inl ha.1, fun x => ?_⟩) hmin
    have := gv_formula n C x g hgl
    unfold PEqualNP.EdgeOwnership.gateVal at this
    rw [this, hand, hL]
    simp [PEqualNP.CircuitLowerBounds.GateOp.eval, ha.1]
  · have ha := hread a (by rw [hL]; simp)
    have hb := hread b (by rw [hL]; simp)
    by_cases hab : a = b
    · subst hab
      exact absurd (and_absorb n C hmin g hgl hand a a (Or.inl hL) ha.1 ha.1 (fun _ h => h)) id
    by_cases hna : n ≤ a
    · by_cases hnb : n ≤ b
      · obtain ⟨ga, oa⟩ := hgate a (by rw [hL]; simp) hna
        obtain ⟨gb, ob⟩ := hgate b (by rw [hL]; simp) hnb
        refine ⟨a - n, ga, b - n, gb, by omega, ?_, oa, ob⟩
        rw [Nat.add_sub_cancel' hna, Nat.add_sub_cancel' hnb]
      · exfalso
        have hbu := hvar b (by rw [hL]; simp) (by omega)
        refine and_absorb n C hmin g hgl hand a b (Or.inl hL) ha.1 hb.1 (fun x hx => ?_)
        rw [wire_in n C _ b (by omega)] at hx
        refine mono_wires n C hmin.1 _ x ?_ a ha.2
        intro i hi
        simp [PEqualNP.EdgeOwnership.pairInput] at hi
        rw [hi]
        have : (⟨b, by omega⟩ : Fin n) = u := Fin.ext hbu
        rw [← this]; exact hx
    · exfalso
      have hau := hvar a (by rw [hL]; simp) (by omega)
      have hnb : n ≤ b := by
        by_contra hnb
        have := hvar b (by rw [hL]; simp) (by omega)
        omega
      refine and_absorb n C hmin g hgl hand b a (Or.inr hL) hb.1 ha.1 (fun x hx => ?_)
      rw [wire_in n C _ a (by omega)] at hx
      refine mono_wires n C hmin.1 _ x ?_ b hb.2
      intro i hi
      simp [PEqualNP.EdgeOwnership.pairInput] at hi
      rw [hi]
      have : (⟨a, by omega⟩ : Fin n) = u := Fin.ext hau
      rw [← this]; exact hx
  · rw [hL] at hlen; simp at hlen
