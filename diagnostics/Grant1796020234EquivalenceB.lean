import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_17397.Alias

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
  PEqualNP.EdgeOwnership PEqualNP.TopForm PEqualNP.BlindGate

private def stepWire (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i Bool.false)]

private lemma foldl_step_len (gs : List Gate) (init : List Bool) :
    (gs.foldl stepWire init).length = init.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp
  | append_singleton gs g ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, stepWire]
    simp [ih]
    omega

private lemma foldl_step_getD_lt (gs : List Gate) (init : List Bool) (w : ℕ) (hw : w < init.length) :
    (gs.foldl stepWire init).getD w Bool.false = init.getD w Bool.false := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, stepWire]
    have hlen : w < (gs.foldl stepWire init).length := by rw [foldl_step_len]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlen, ← List.getD_eq_getElem?_getD]
    exact ih

private lemma wires_eq_foldl (C : Circuit) (inp : List Bool) :
    C.wires inp = C.gates.foldl stepWire inp := rfl

private lemma wires_len (C : Circuit) (inp : List Bool) :
    (C.wires inp).length = inp.length + C.gates.length :=
  foldl_step_len C.gates inp

private lemma wires_getD_input (C : Circuit) (inp : List Bool) (w : ℕ) (hw : w < inp.length) :
    (C.wires inp).getD w Bool.false = inp.getD w Bool.false :=
  foldl_step_getD_lt C.gates inp w hw

private lemma wires_getD_gate (C : Circuit) (inp : List Bool) (j : ℕ) (hj : j < C.gates.length) :
    (C.wires inp).getD (inp.length + j) Bool.false =
      (C.gates[j]).op.eval ((C.gates[j]).inputs.map fun i =>
        ((C.gates.take j).foldl stepWire inp).getD i Bool.false) := by
  have hsplit : C.gates = C.gates.take j ++ [C.gates[j]] ++ C.gates.drop (j + 1) := by
    calc C.gates = C.gates.take j ++ C.gates.drop j := (List.take_append_drop j C.gates).symm
      _ = C.gates.take j ++ (C.gates[j] :: C.gates.drop (j + 1)) := by rw [List.drop_eq_getElem_cons hj]
      _ = C.gates.take j ++ [C.gates[j]] ++ C.gates.drop (j + 1) := by simp
  rw [wires_eq_foldl]
  conv_lhs => rw [hsplit]
  rw [List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
  set pref := (C.gates.take j).foldl stepWire inp
  have hplen : pref.length = inp.length + j := by
    simp only [pref, foldl_step_len, List.length_take]
    omega
  have hlt : inp.length + j < (stepWire pref C.gates[j]).length := by
    simp only [stepWire, List.length_append, List.length_singleton, hplen]; omega
  rw [foldl_step_getD_lt _ _ _ hlt]
  simp only [stepWire, List.getD_eq_getElem?_getD]
  rw [← hplen, List.getElem?_append_right (le_refl _)]
  simp

private lemma wires_getD_take_eq (C : Circuit) (inp : List Bool) (j i : ℕ)
    (hj : j ≤ C.gates.length) (hi : i < inp.length + j) :
    ((C.gates.take j).foldl stepWire inp).getD i Bool.false =
      (C.wires inp).getD i Bool.false := by
  have hsplit : C.gates = C.gates.take j ++ C.gates.drop j := (List.take_append_drop j C.gates).symm
  rw [wires_eq_foldl]
  conv_rhs => rw [hsplit]
  rw [List.foldl_append]
  have hplen : ((C.gates.take j).foldl stepWire inp).length = inp.length + j := by
    rw [foldl_step_len, List.length_take]; omega
  exact (foldl_step_getD_lt (C.gates.drop j) ((C.gates.take j).foldl stepWire inp) i (by omega)).symm

private lemma wires_getD_gate_full (C : Circuit) (inp : List Bool) (j : ℕ) (hj : j < C.gates.length)
    (hrb : ∀ i ∈ (C.gates[j]).inputs, i < inp.length + j) :
    (C.wires inp).getD (inp.length + j) Bool.false =
      (C.gates[j]).op.eval ((C.gates[j]).inputs.map fun i => (C.wires inp).getD i Bool.false) := by
  rw [wires_getD_gate C inp j hj]
  congr 1
  apply List.map_congr_left
  intro i hi
  exact wires_getD_take_eq C inp j i (le_of_lt hj) (hrb i hi)

private lemma wires_getD_ge (C : Circuit) (inp : List Bool) (w : ℕ)
    (hw : inp.length + C.gates.length ≤ w) :
    (C.wires inp).getD w Bool.false = Bool.false := by
  rw [List.getD_eq_getElem?_getD]
  have hlen : (C.wires inp).length ≤ w := by rw [wires_len]; exact hw
  rw [List.getElem?_eq_none hlen]
  rfl

private lemma getD_append_last (l : List Bool) (b : Bool) :
    (l ++ [b]).getD l.length Bool.false = b := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _)]
  simp

private lemma isAO2_gate_props {n : ℕ} {C : Circuit} (hAO : IsAO2 n C)
    (j : ℕ) (hj : j < C.gates.length) :
    ((C.gates[j]).op = GateOp.and ∨ (C.gates[j]).op = GateOp.or) ∧
    (∃ a b : ℕ, (C.gates[j]).inputs = [a, b] ∧ a < n + j ∧ b < n + j) := by
  rcases hAO with ⟨hao, hrb, hlen⟩
  have hmem : C.gates[j] ∈ C.gates := List.getElem_mem hj
  have hop := hao C.gates[j] hmem
  have hl := hlen C.gates[j] hmem
  have hgat : gateAt C j = C.gates[j] := by simp [gateAt, List.getD_eq_getElem?_getD, hj]
  have hrbj := hrb j hj
  rw [hgat] at hrbj
  match hins : (C.gates[j]).inputs with
  | [a, b] =>
    exact ⟨hop, a, b, rfl, hrbj a (by simp [hins]), hrbj b (by simp [hins])⟩
  | [] => simp [hins] at hl
  | [_] => simp [hins] at hl
  | _ :: _ :: _ :: _ => simp [hins] at hl

private lemma build_prefix (n : ℕ) (v : Fin n) (C : Circuit) (S : Finset ℕ)
    (hAO : IsAO2 n C)
    (hS : ∀ j ∈ S, j < C.gates.length ∧ ∃ w < n + j,
      ∀ x : Fin n → Bool, x v = Bool.false →
        (C.wires (List.ofFn x)).getD (n + j) Bool.false =
        (C.wires (List.ofFn x)).getD w Bool.false) :
    ∀ k : ℕ, k ≤ C.gates.length →
      ∃ (gs : List Gate) (rep : ℕ → ℕ),
        (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2) ∧
        (∀ (j : ℕ) (hj : j < gs.length), ∀ i ∈ (gs[j]'hj).inputs, i < n + j) ∧
        gs.length + (S.filter (· < k)).card ≤ k ∧
        (∀ w < n + k, rep w < n + gs.length ∧ ∀ x : Fin n → Bool, x v = Bool.false →
          (gs.foldl stepWire (List.ofFn x)).getD (rep w) Bool.false =
          (C.wires (List.ofFn x)).getD w Bool.false) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨[], id, ?_, ?_, ?_, ?_⟩
    · intro g hg; cases hg
    · intro j hj; exact absurd hj (Nat.not_lt_zero _)
    · simp
    · intro w hw
      have hwn : w < n := by omega
      refine ⟨by simpa using hwn, fun x _ => ?_⟩
      rw [List.foldl_nil, id]
      exact (wires_getD_input C (List.ofFn x) w (by rw [List.length_ofFn]; exact hwn)).symm
  | succ k ih =>
    intro hk_le
    have hk_lt : k < C.gates.length := by omega
    obtain ⟨gs, rep, hgs_ao, hgs_rb, hgs_len, hrep⟩ := ih (Nat.le_of_lt hk_lt)
    have hfilt_eq : (S.filter (· < k + 1)).card =
        (S.filter (· < k)).card + (if k ∈ S then 1 else 0) := by
      by_cases hkS : k ∈ S
      · have hsub : S.filter (· < k + 1) = insert k (S.filter (· < k)) := by
          ext u; simp only [Finset.mem_filter, Finset.mem_insert]; constructor
          · rintro ⟨huS, hu⟩
            by_cases huk : u = k
            · left; exact huk
            · right; exact ⟨huS, by omega⟩
          · rintro (rfl | ⟨huS, hu⟩)
            · exact ⟨hkS, by omega⟩
            · exact ⟨huS, by omega⟩
        rw [hsub, Finset.card_insert_of_notMem (by simp), ite_eq_left hkS]
      · have hsub : S.filter (· < k + 1) = S.filter (· < k) := by
          ext u; simp only [Finset.mem_filter]; constructor
          · rintro ⟨huS, hu⟩
            have huk : u ≠ k := fun h => hkS (h ▸ huS)
            exact ⟨huS, by omega⟩
          · rintro ⟨huS, hu⟩; exact ⟨huS, by omega⟩
        rw [hsub, ite_eq_right hkS]; omega
    by_cases hkS : k ∈ S
    · obtain ⟨_, w0, hw0_lt, hw0_eq⟩ := hS k hkS
      let rep' : ℕ → ℕ := fun w => if w = n + k then rep w0 else rep w
      refine ⟨gs, rep', hgs_ao, hgs_rb, ?_, ?_⟩
      · rw [hfilt_eq, ite_eq_left hkS]; omega
      · intro w hw
        by_cases hwk : w = n + k
        · subst hwk
          simp only [rep', ↓reduceIte]
          have h0 := hrep w0 hw0_lt
          exact ⟨h0.1, fun x hxv => by rw [hw0_eq x hxv, h0.2 x hxv]⟩
        · simp only [rep', hwk, ↓reduceIte]
          exact hrep w (by omega)
    · obtain ⟨hop, a, b, hins, ha_lt, hb_lt⟩ := isAO2_gate_props hAO k hk_lt
      have ha_spec := hrep a ha_lt
      have hb_spec := hrep b hb_lt
      let gnew : Gate := ⟨(C.gates[k]).op, [rep a, rep b]⟩
      let gs' := gs ++ [gnew]
      let rep' : ℕ → ℕ := fun w => if w = n + k then n + gs.length else rep w
      refine ⟨gs', rep', ?_, ?_, ?_, ?_⟩
      · intro g hg
        simp only [gs', List.mem_append, List.mem_singleton] at hg
        rcases hg with hg | rfl
        · exact hgs_ao g hg
        · exact ⟨hop, rfl⟩
      · intro j hj i hi
        by_cases hjl : j < gs.length
        · have hget : gs'[j]'hj = gs[j]'hjl := List.getElem_append_left hjl
          rw [hget] at hi
          exact hgs_rb j hjl i hi
        · have hjeq : j = gs.length := by
            simp only [gs', List.length_append, List.length_singleton] at hj; omega
          subst hjeq
          have hget : gs'[gs.length]'hj = gnew := by simp [gs']
          rw [hget] at hi
          simp only [gnew, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl
          · exact ha_spec.1
          · exact hb_spec.1
      · simp only [gs', List.length_append, List.length_singleton]
        rw [hfilt_eq, ite_eq_right hkS]; omega
      · intro w hw
        by_cases hwk : w = n + k
        · subst hwk
          simp only [rep', ↓reduceIte]
          refine ⟨by simp [gs'], fun x hxv => ?_⟩
          have hlen_ofFn : (List.ofFn x).length = n := List.length_ofFn
          have hrbk : ∀ i ∈ (C.gates[k]).inputs, i < (List.ofFn x).length + k := by
            rw [hlen_ofFn, hins]
            intro i hi
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
            rcases hi with rfl | rfl <;> assumption
          have hgate := wires_getD_gate_full C (List.ofFn x) k hk_lt hrbk
          rw [hlen_ofFn, hins] at hgate
          rw [hgate]
          simp only [gs', List.foldl_append, List.foldl_cons, List.foldl_nil, stepWire]
          have hplen : (gs.foldl stepWire (List.ofFn x)).length = n + gs.length := by
            rw [foldl_step_len, List.length_ofFn]
          rw [← hplen, getD_append_last]
          simp only [gnew, List.map_cons, List.map_nil]
          rw [ha_spec.2 x hxv, hb_spec.2 x hxv]
        · simp only [rep', hwk, ↓reduceIte]
          have hw0 := hrep w (by omega)
          refine ⟨by simp only [gs', List.length_append, List.length_singleton]; omega, fun x hxv => ?_⟩
          simp only [gs', List.foldl_append, List.foldl_cons, List.foldl_nil, stepWire]
          have hplen : rep w < (gs.foldl stepWire (List.ofFn x)).length := by
            rw [foldl_step_len, List.length_ofFn]; exact hw0.1
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hplen, ← List.getD_eq_getElem?_getD]
          exact hw0.2 x hxv

theorem main : ∀ (x1 : ℕ) (x2 : Fin x1) (x3 : PEqualNP.CircuitLowerBounds.Circuit),   PEqualNP.TopForm.IsAO2 x1 x3 →     have x5 : Finset (Fin x3.size) := {x5 : Fin x3.size | ∃ (x6 : Fin (x1 + ↑x5)), ∀ (x7 : Fin x1 → Bool), x7 x2 = Bool.false → PEqualNP.BlindGate.wireValue x3 x1 x7 (x1 + ↑x5) = PEqualNP.BlindGate.wireValue x3 x1 x7 ↑x6};     ∃ (x6 : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.TopForm.IsAO2 x1 x6 ∧ x6.size + x5.card ≤ x3.size ∧ ∀ (x7 : Fin x1 → Bool), x7 x2 = Bool.false → x6.eval (List.ofFn x7) = x3.eval (List.ofFn x7) := by
  intro n v C hAO
  dsimp only
  let x5set : Finset (Fin C.size) :=
    Finset.univ.filter fun j : Fin C.size =>
      ∃ w : Fin (n + j.val), ∀ x : Fin n → Bool, x v = Bool.false →
        wireValue C n x (n + j.val) = wireValue C n x w.val
  let S : Finset ℕ := x5set.image Fin.val
  have hS_card : S.card = x5set.card := Finset.card_image_of_injective x5set Fin.val_injective
  have hS : ∀ j ∈ S, j < C.gates.length ∧ ∃ w < n + j,
      ∀ x : Fin n → Bool, x v = Bool.false →
        (C.wires (List.ofFn x)).getD (n + j) Bool.false =
        (C.wires (List.ofFn x)).getD w Bool.false := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨j', hj', rfl⟩
    have hj'f := (Finset.mem_filter.mp hj').2
    rcases hj'f with ⟨w, hw⟩
    exact ⟨j'.isLt, w.val, w.isLt, fun x hxv => hw x hxv⟩
  obtain ⟨gs, rep, hgs_ao, hgs_rb, hgs_len, hrep⟩ := build_prefix n v C S hAO hS C.gates.length (le_refl _)
  have hS_filt : S.filter (· < C.gates.length) = S := by
    ext j
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hj
    exact (hS j hj).1
  rw [hS_filt, hS_card] at hgs_len
  let out' : ℕ := if C.output < n + C.gates.length then rep C.output else n + gs.length
  let D : Circuit := ⟨gs, out'⟩
  refine ⟨D, ?_, hgs_len, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro g hg; exact (hgs_ao g hg).1
    · intro j hj i hi
      have hgat : gateAt D j = gs[j]'hj := by
        change gs.getD j ⟨GateOp.or, []⟩ = gs[j]'hj
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
        rfl
      rw [hgat] at hi
      exact hgs_rb j hj i hi
    · intro g hg; exact (hgs_ao g hg).2
  · intro x hxv
    by_cases hout : C.output < n + C.gates.length
    · change (gs.foldl stepWire (List.ofFn x)).getD out' Bool.false =
        (C.wires (List.ofFn x)).getD C.output Bool.false
      simp only [out', ite_eq_left hout]
      exact (hrep C.output hout).2 x hxv
    · have hge : n + C.gates.length ≤ C.output := Nat.not_lt.mp hout
      change (D.wires (List.ofFn x)).getD out' Bool.false =
        (C.wires (List.ofFn x)).getD C.output Bool.false
      simp only [out', ite_eq_right hout]
      have hL : (D.wires (List.ofFn x)).getD (n + gs.length) Bool.false = Bool.false :=
        wires_getD_ge D (List.ofFn x) (n + gs.length) (by rw [List.length_ofFn])
      have hR : (C.wires (List.ofFn x)).getD C.output Bool.false = Bool.false :=
        wires_getD_ge C (List.ofFn x) C.output (by rw [List.length_ofFn]; exact hge)
      exact hL.trans hR.symm

end PEqualNP.Outside.L_meta_17397.Alias

theorem PEqualNP.Outside.L_meta_17397.Alias : ∀ (x1 : ℕ) (x2 : Fin x1) (x3 : PEqualNP.CircuitLowerBounds.Circuit),   PEqualNP.TopForm.IsAO2 x1 x3 →     have x5 : Finset (Fin x3.size) := {x5 : Fin x3.size | ∃ (x6 : Fin (x1 + ↑x5)), ∀ (x7 : Fin x1 → Bool), x7 x2 = Bool.false → PEqualNP.BlindGate.wireValue x3 x1 x7 (x1 + ↑x5) = PEqualNP.BlindGate.wireValue x3 x1 x7 ↑x6};     ∃ (x6 : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.TopForm.IsAO2 x1 x6 ∧ x6.size + x5.card ≤ x3.size ∧ ∀ (x7 : Fin x1 → Bool), x7 x2 = Bool.false → x6.eval (List.ofFn x7) = x3.eval (List.ofFn x7) := PEqualNP.Outside.L_meta_17397.Alias.main

namespace PEqualNP.Outside.L_meta_17397.Pin
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.TopForm PEqualNP.EdgeOwnership
open PEqualNP.MetaComplexity.NestedCover
private def step (w : List Bool) (g : Gate) := w ++ [g.op.eval (g.inputs.map (fun j => w.getD j false))]
noncomputable def addr {n : ℕ} (v : Fin (n+1)) (big i : ℕ) : ℕ := by
  classical
  exact if i < n+1 then
    if h : ∃ t : Fin n, (v.succAbove t).val = i then h.choose.val else big
    else i-1
private theorem shortRead (a b : List Bool) (j : Nat) (h : j < a.length) :
    (a ++ b).getD j false = a.getD j false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
private theorem longRead (a b : List Bool) (j : Nat) (h : a.length ≤ j) :
    (a ++ b).getD j false = b.getD (j - a.length) false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]
private theorem missingRead (a : List Bool) (j : Nat) (h : a.length ≤ j) :
    a.getD j false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
private theorem small {n m big i : ℕ} {v : Fin (n+1)} (hn : n≤m) (hi : i<m+1) :
    addr v big i < m ∨ addr v big i = big := by
  classical
  unfold addr
  split
  · split
    · exact Or.inl (lt_of_lt_of_le (Fin.isLt _) hn)
    · exact Or.inr rfl
  · left; omega
noncomputable def renameG {n : ℕ} (v : Fin (n+1)) (big : ℕ) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (addr v big)⟩
private lemma init {n : ℕ} (v : Fin (n+1)) (big : ℕ) (hb : n≤big) (x : Fin n → Bool) (i : ℕ) :
    (List.ofFn x).getD (addr v big i) false = (List.ofFn (v.insertNth false x)).getD i false := by
  classical
  by_cases hi : i<n+1
  · conv_rhs => rw [List.getD_eq_getElem?_getD]
    simp only [List.getElem?_ofFn, hi, ↓reduceDIte, Option.getD_some]
    by_cases h : ∃ t : Fin n, (v.succAbove t).val = i
    · have he : v.succAbove h.choose = (⟨i,hi⟩ : Fin (n+1)) := Fin.ext h.choose_spec
      rw [← he, Fin.insertNth_apply_succAbove]
      simp [addr,hi,h,List.getD_eq_getElem?_getD,h.choose.isLt]
    · have he : (⟨i,hi⟩ : Fin (n+1)) = v := by
        by_contra ne
        obtain ⟨t,ht⟩ := Fin.exists_succAbove_eq ne
        exact h ⟨t,congrArg Fin.val ht⟩
      rw [he,Fin.insertNth_apply_same]
      simp only [addr,hi,if_true,h,↓reduceDIte]
      exact missingRead _ _ (by simpa using hb)
  · rw [show addr v big i = i-1 by simp [addr,hi],missingRead, missingRead] <;> simp_all <;> omega
private lemma sim {n big : ℕ} (v : Fin (n+1)) (gs : List Gate) (w z : List Bool)
    (hl : z.length=w.length+1) (hn : n≤w.length) (hb : w.length+gs.length≤big)
    (he : ∀ i, w.getD (addr v big i) false = z.getD i false) :
    ∀ i, ((gs.map (renameG v big)).foldl step w).getD (addr v big i) false =
      (gs.foldl step z).getD i false := by
  induction gs generalizing w z with
  | nil => exact he
  | cons g gs ih =>
    let t := g.op.eval (g.inputs.map (fun j => z.getD j false))
    have hv : step w (renameG v big g) = w ++ [t] := by
      have hh : (g.inputs.map (addr v big)).map (fun i => w.getD i false) =
          g.inputs.map (fun j => z.getD j false) := by
        rw [List.map_map]
        exact List.map_congr_left (fun i _ => he i)
      change w ++ [g.op.eval ((g.inputs.map (addr v big)).map (fun i => w.getD i false))] =
        w ++ [g.op.eval (g.inputs.map (fun j => z.getD j false))]
      rw [hh]
    simp only [List.map_cons,List.foldl_cons,hv]
    change ∀ i, ((gs.map (renameG v big)).foldl step (w ++ [t])).getD (addr v big i) false =
      (gs.foldl step (z ++ [t])).getD i false
    apply ih
    · simp [hl]
    · simp; omega
    · simp at hb ⊢; omega
    · intro i
      by_cases hi : i<z.length
      · rw [shortRead z [t] i hi]
        rcases small (v:=v) (big:=big) hn (show i<w.length+1 by omega) with h|h
        · rw [shortRead w [t] _ h,he]
        · rw [←he i,h,missingRead,missingRead] <;> simp_all <;> omega
      · have hbig : ¬ i<n+1 := by omega
        rw [show addr v big i=i-1 by simp [addr,hbig],
          longRead w [t] _ (by omega),longRead z [t] _ (by omega)]
        congr 1 <;> omega

noncomputable def dropPin {n : ℕ} (v : Fin (n+1)) (C : Circuit) : Circuit :=
  ⟨C.gates.map (renameG v (n+C.size)), addr v (n+C.size) C.output⟩
theorem drop_size {n : ℕ} (v : Fin (n+1)) (C : Circuit) : (dropPin v C).size = C.size := by
  simp [dropPin,Circuit.size]
theorem drop_eval {n : ℕ} (v : Fin (n+1)) (C : Circuit) (x : Fin n → Bool) :
    (dropPin v C).eval (List.ofFn x) = C.eval (List.ofFn (v.insertNth false x)) :=
  sim v C.gates (List.ofFn x) _ (by simp) (by simp) (by simp [Circuit.size])
    (init v _ (by omega) x) C.output
theorem drop_mono {n : ℕ} (v : Fin (n+1)) (C : Circuit) (h : IsAO2 (n+1) C) :
    Monotone2 (dropPin v C) := by
  intro g hg
  change g ∈ C.gates.map _ at hg
  obtain ⟨k,mem,eq⟩ := List.mem_map.mp hg
  subst g
  exact ⟨by simpa [renameG] using h.1 k mem, by simp [renameG, h.2.2 k mem]⟩

abbrev G := edgeGraph 11 [(0,9),(0,10),(1,4),(1,8),(2,5),(2,10),(3,6),(3,7),
  (4,8),(4,10),(5,8),(5,9),(6,7),(6,10),(7,9),(8,9)]
def collapsed (C : Circuit) (v : Fin 11) := (Finset.univ : Finset (Fin C.size)).filter fun j =>
    ∃ w : Fin (11+j.val), ∀ x : Fin 11→Bool, x v=false →
    PEqualNP.BlindGate.wireValue C 11 x (11+j.val) = PEqualNP.BlindGate.wireValue C 11 x w.val
abbrev LowFloor := ∀ (v : Fin 11) (C : Circuit), v.val<4 → Monotone2 C → C.size≤18 →
    ∃ x : Fin 10→Bool, C.eval (List.ofFn x) ≠ graphFun G ∅ (v.insertNth false x)
theorem charge (floor : LowFloor) (C : Circuit) (h : IsLeastAO G C) (v : Fin 11) (hv : v.val<4) :
    19 + (collapsed C v).card ≤ C.size := by
  obtain ⟨D,hD,cost,ev⟩ := PEqualNP.Outside.L_meta_17397.Alias 11 v C h.1
  change D.size + (collapsed C v).card ≤ C.size at cost
  by_contra fail
  have cheap : (dropPin v D).size ≤ 18 := by rw [drop_size]; omega
  obtain ⟨x,bad⟩ := floor v _ hv (drop_mono v D hD) cheap
  apply bad
  rw [drop_eval, ev _ (Fin.insertNth_apply_same ..)]
  exact congrFun h.2.1 _
end PEqualNP.Outside.L_meta_17397.Pin



namespace RawArm18213

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
  PEqualNP.EdgeOwnership PEqualNP.TopForm PEqualNP.ReadTwo

def stepWire (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

lemma wires_eq_foldl (C : Circuit) (x : List Bool) :
    C.wires x = C.gates.foldl stepWire x := rfl

lemma foldl_length (gs : List Gate) (w : List Bool) :
    (gs.foldl stepWire w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp [stepWire]
    omega

lemma foldl_getD_lt (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (gs.foldl stepWire w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hlt : i < (stepWire w g).length := by simp [stepWire]; omega
    rw [ih (stepWire w g) hlt]
    simp [stepWire, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma getD_ge (w : List Bool) (i : ℕ) (hi : w.length ≤ i) : w.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

lemma foldl_getD_gate (gs : List Gate) (w : List Bool) (j : ℕ) (hj : j < gs.length) :
    (gs.foldl stepWire w).getD (w.length + j) false =
      (gs[j]).op.eval ((gs[j]).inputs.map fun i =>
        if i < w.length + j then (gs.foldl stepWire w).getD i false else false) := by
  induction gs generalizing w j with
  | nil => simp at hj
  | cons g gs ih =>
    rw [List.foldl_cons]
    cases j with
    | zero =>
      have h1 : w.length < (stepWire w g).length := by simp [stepWire]
      rw [Nat.add_zero, foldl_getD_lt gs (stepWire w g) w.length h1]
      simp only [List.getElem_cons_zero]
      have h2 : (stepWire w g).getD w.length false =
          g.op.eval (g.inputs.map fun i => w.getD i false) := by
        simp [stepWire, List.getD_eq_getElem?_getD]
      rw [h2]
      congr 1
      apply List.map_congr_left
      intro i _
      by_cases hi : i < w.length
      · rw [ite_eq_left hi, foldl_getD_lt gs (stepWire w g) i (by simp [stepWire]; omega)]
        simp [stepWire, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
      · rw [ite_eq_right hi]; exact getD_ge w i (by omega)
    | succ j =>
      have hj' : j < gs.length := by simpa using hj
      have key := ih (stepWire w g) j hj'
      have hl : (stepWire w g).length = w.length + 1 := by simp [stepWire]
      rw [hl] at key
      have e : w.length + (j + 1) = w.length + 1 + j := by omega
      simp only [List.getElem_cons_succ]
      rw [e]
      exact key

def val (C : Circuit) (x : List Bool) (u : ℕ) : Bool := (C.wires x).getD u false
lemma gateAt_eq {C : Circuit} {j : ℕ} (hj : j < C.gates.length) : gateAt C j = C.gates[j] := by
  simp [gateAt, List.getD_eq_getElem?_getD, hj]

lemma gateAt_mem {C : Circuit} {j : ℕ} (hj : j < C.gates.length) : gateAt C j ∈ C.gates := by
  rw [gateAt_eq hj]; exact List.getElem_mem hj

lemma val_input {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {u : ℕ} (hu : u < n) :
    val C x u = x.getD u false := by
  unfold val; rw [wires_eq_foldl]; exact foldl_getD_lt _ _ _ (by omega)

lemma val_ge {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {u : ℕ}
    (hu : n + C.gates.length ≤ u) : val C x u = false := by
  unfold val; apply getD_ge; rw [wires_eq_foldl, foldl_length]; omega

lemma val_gate {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {j : ℕ}
    (hj : j < C.gates.length) :
    val C x (n + j) = (gateAt C j).op.eval ((gateAt C j).inputs.map fun i =>
      if i < n + j then val C x i else false) := by
  subst hx
  rw [gateAt_eq hj]
  exact foldl_getD_gate C.gates x j hj

lemma wval_input {n : ℕ} (C : Circuit) (x : Fin n → Bool) (i : Fin n) :
    wval C x i.val = x i := by
  change val C (List.ofFn x) i.val = x i
  rw [val_input List.length_ofFn i.isLt]
  simp [List.getD_eq_getElem?_getD]

lemma wval_gate {n : ℕ} {C : Circuit} (h : ReadsBack n C)
    (x : Fin n → Bool) {g : ℕ} (hg : g < C.size) :
    wval C x (n + g) = (gateAt C g).op.eval ((gateAt C g).inputs.map (wval C x)) := by
  change val C (List.ofFn x) (n + g) = _
  rw [val_gate List.length_ofFn hg]
  congr 1
  apply List.map_congr_left
  intro u hu
  exact ite_eq_left (h g hg u hu)

def ZeroOnRestriction {n : ℕ} (C : Circuit) (i : Fin n) (u : ℕ) : Prop :=
  ∀ x : Fin n → Bool, x i = false → wval C x u = false

def Collapses {n : ℕ} (C : Circuit) (i : Fin n) (g : ℕ) : Prop :=
  ∃ u < n + g, ∀ x : Fin n → Bool, x i = false → wval C x (n + g) = wval C x u

lemma input_zero {n : ℕ} (C : Circuit) (i : Fin n) : ZeroOnRestriction C i i.val :=
  fun x hx => (wval_input C x i).trans hx

lemma collapse_from_zero {n : ℕ} {C : Circuit} {i : Fin n} (h : IsAO2 n C)
    {g u : ℕ} (hg : g < C.size) (hu : u ∈ (gateAt C g).inputs)
    (hz : ZeroOnRestriction C i u) :
    Collapses C i g ∧
      ((gateAt C g).op = GateOp.and ∨
        (∃ v ∈ (gateAt C g).inputs, v ≠ u ∧ ZeroOnRestriction C i v) →
        ZeroOnRestriction C i (n + g)) := by
  obtain ⟨a, b, hab⟩ := List.length_eq_two.mp (h.2.2 _ (gateAt_mem hg))
  have hmem : u = a ∨ u = b := by simpa [hab] using hu
  obtain ⟨v, hv, hlist⟩ : ∃ v < n + g,
      (gateAt C g).inputs = [u, v] ∨ (gateAt C g).inputs = [v, u] := by
    rcases hmem with rfl | rfl
    · exact ⟨b, h.2.1 g hg b (by simp [hab]), Or.inl hab⟩
    · exact ⟨a, h.2.1 g hg a (by simp [hab]), Or.inr hab⟩
  have other_zero (hother : ∃ w ∈ (gateAt C g).inputs, w ≠ u ∧ ZeroOnRestriction C i w) :
      ZeroOnRestriction C i v := by
    obtain ⟨w, hw, hne, hwz⟩ := hother
    have hw' : w = v := by
      rcases hlist with hl | hl <;> simpa [hl, hne] using hw
    exact hw' ▸ hwz
  rcases h.1 _ (gateAt_mem hg) with hop | hop
  · have hzero : ZeroOnRestriction C i (n + g) := by
      intro x hx
      rw [wval_gate h.2.1 x hg, hop]
      rcases hlist with hl | hl <;> simp [hl, GateOp.eval, hz x hx]
    exact ⟨⟨i.val, by have := i.isLt; omega,
      fun x hx => (hzero x hx).trans (input_zero C i x hx).symm⟩, fun _ => hzero⟩
  · have heval : ∀ x : Fin n → Bool, x i = false → wval C x (n + g) = wval C x v := by
      intro x hx
      rw [wval_gate h.2.1 x hg, hop]
      rcases hlist with hl | hl <;> simp [hl, GateOp.eval, hz x hx]
    refine ⟨⟨v, hv, heval⟩, ?_⟩
    rintro (hand | hother) x hx
    · cases hop.symm.trans hand
    · exact (heval x hx).trans (other_zero hother x hx)

theorem and_reader_pair {n : ℕ} {C : Circuit} (h : IsAO2 n C) (v : Fin n)
    {i k : ℕ} (hik : i<k) (hk : k<C.size) (hand : (gateAt C i).op=GateOp.and)
    (read : v.val ∈ (gateAt C i).inputs) (next : n+i ∈ (gateAt C k).inputs) :
    Collapses C v i ∧ Collapses C v k := by
  obtain ⟨first, zero⟩ := collapse_from_zero h (lt_trans hik hk) read (input_zero C v)
  exact ⟨first, (collapse_from_zero h hk next (zero (Or.inl hand))).1⟩
end RawArm18213

namespace Extremal17631
open PEqualNP.CircuitLowerBounds PEqualNP.TopForm PEqualNP.MetaComplexity
  PEqualNP.MetaComplexity.NestedCover PEqualNP.EdgeOwnership PEqualNP.ReadTwo
open PEqualNP.Outside.L_meta_17397.Pin
open RawArm18213 (Collapses)
theorem mem_iff {C : Circuit} {v : Fin 11} {j : Fin C.size} :
    j ∈ collapsed C v ↔ Collapses C v j.val := by
  simp only [collapsed, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨w, eq⟩
    exact ⟨w.val, w.isLt, eq⟩
  · rintro ⟨w, hw, eq⟩
    exact ⟨⟨w, hw⟩, eq⟩
theorem lower_pair {C : Circuit} {v : Fin 11} {i k : ℕ}
    (lt : i<k) (hk : k<C.size) (hiC : Collapses C v i) (hkC : Collapses C v k) :
    2 ≤ (collapsed C v).card := by
  let a : Fin C.size := ⟨i,lt_trans lt hk⟩
  let b : Fin C.size := ⟨k,hk⟩
  have ha : a ∈ collapsed C v := mem_iff.mpr hiC
  have hb : b ∈ collapsed C v := mem_iff.mpr hkC
  have ne : a ≠ b := fun h => (Nat.ne_of_lt lt) (congrArg Fin.val h)
  have sub : ({a,b} : Finset (Fin C.size)) ⊆ collapsed C v := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact ha
    · have e := Finset.mem_singleton.mp hj
      rw [e]
      exact hb
  have bound := Finset.card_le_card sub
  simpa [ne] using bound
theorem three_expensive {C : Circuit} (price : LowFloor) (opt : IsLeastAO G C)
    {v : Fin 11} (low : v.val < 4) {i k l : ℕ}
    (hik : i<k) (hkl : k<l) (hl : l<C.size)
    (iC : Collapses C v i) (kC : Collapses C v k) (lC : Collapses C v l) :
    22 ≤ C.size := by
  let a : Fin C.size := ⟨i,by omega⟩
  let b : Fin C.size := ⟨k,by omega⟩
  let c : Fin C.size := ⟨l,hl⟩
  have ha : a ∈ collapsed C v := mem_iff.mpr iC
  have hb : b ∈ collapsed C v := mem_iff.mpr kC
  have hc : c ∈ collapsed C v := mem_iff.mpr lC
  have ab : a ≠ b := fun h => (Nat.ne_of_lt hik) (congrArg Fin.val h)
  have bc : b ≠ c := fun h => (Nat.ne_of_lt hkl) (congrArg Fin.val h)
  have ac : a ≠ c := fun h => (Nat.ne_of_lt (lt_trans hik hkl)) (congrArg Fin.val h)
  have sub : ({a,b,c} : Finset (Fin C.size)) ⊆ collapsed C v := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  have card := Finset.card_le_card sub
  have bound : 3 ≤ (collapsed C v).card := by simpa [ab,ac,bc] using card
  have cost := charge price C opt v low
  omega

theorem exact_iff (price : LowFloor) : (let x1 : SimpleGraph (Fin (11 : ℕ)) := PEqualNP.EdgeOwnership.edgeGraph (11 : ℕ) [((0 : ℕ), (9 : ℕ)), ((0 : ℕ), (10 : ℕ)), ((1 : ℕ), (4 : ℕ)), ((1 : ℕ), (8 : ℕ)), ((2 : ℕ), (5 : ℕ)), ((2 : ℕ), (10 : ℕ)), ((3 : ℕ), (6 : ℕ)), ((3 : ℕ), (7 : ℕ)), ((4 : ℕ), (8 : ℕ)), ((4 : ℕ), (10 : ℕ)), ((5 : ℕ), (8 : ℕ)), ((5 : ℕ), (9 : ℕ)), ((6 : ℕ), (7 : ℕ)), ((6 : ℕ), (10 : ℕ)), ((7 : ℕ), (9 : ℕ)), ((8 : ℕ), (9 : ℕ))]; ∀ (x2 : PEqualNP.CircuitLowerBounds.Circuit),   PEqualNP.TopForm.IsLeastAO x1 x2 →     PEqualNP.TopForm.TopForm x1 x2 →       (2 : ℕ) ≤ (PEqualNP.TopForm.junk x1 x2).card →         x2.size ≤ (21 : ℕ) →           (2 : ℕ) * (PEqualNP.TopForm.centreless x1 x2).card + (PEqualNP.TopForm.junk x1 x2).card + (PEqualNP.TopForm.orN x1 x2 \ PEqualNP.TopForm.lam x1 x2).card < (2 : ℕ) * (PEqualNP.TopForm.Ustar x1 x2).card →             ∀ (x8 : Fin (11 : ℕ)) (x9 x10 : ℕ),               ↑x8 = (2 : ℕ) →                 x9 < x10 →                   x10 < x2.size →                     (PEqualNP.MetaComplexity.NestedCover.gateAt x2 x9).op = PEqualNP.CircuitLowerBounds.GateOp.and →                       (PEqualNP.MetaComplexity.NestedCover.gateAt x2 x10).op = PEqualNP.CircuitLowerBounds.GateOp.or →                         (∀ x16 < x2.size, ↑x8 ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt x2 x16).inputs ↔ x16 = x9) →                           (∀ x17 < x2.size, (11 : ℕ) + x9 ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt x2 x17).inputs ↔ x17 = x10) →                             ∃ (x18 : Fin (11 : ℕ)),                               ↑x18 < (4 : ℕ) ∧                                 have x19 : ℕ → Prop := fun (x19 : ℕ) => ∃ x20 < (11 : ℕ) + x19, ∀ (x21 : Fin (11 : ℕ) → Bool), x21 x18 = Bool.false → PEqualNP.ReadTwo.wval x2 x21 ((11 : ℕ) + x19) = PEqualNP.ReadTwo.wval x2 x21 x20;                                 ∃ (x20 : ℕ) (x21 : ℕ) (x22 : ℕ), x20 < x21 ∧ x21 < x22 ∧ x22 < x2.size ∧ x19 x20 ∧ x19 x21 ∧ x19 x22) ↔ (let x1 : SimpleGraph (Fin (11 : ℕ)) := PEqualNP.EdgeOwnership.edgeGraph (11 : ℕ) [((0 : ℕ), (9 : ℕ)), ((0 : ℕ), (10 : ℕ)), ((1 : ℕ), (4 : ℕ)), ((1 : ℕ), (8 : ℕ)), ((2 : ℕ), (5 : ℕ)), ((2 : ℕ), (10 : ℕ)), ((3 : ℕ), (6 : ℕ)), ((3 : ℕ), (7 : ℕ)), ((4 : ℕ), (8 : ℕ)), ((4 : ℕ), (10 : ℕ)), ((5 : ℕ), (8 : ℕ)), ((5 : ℕ), (9 : ℕ)), ((6 : ℕ), (7 : ℕ)), ((6 : ℕ), (10 : ℕ)), ((7 : ℕ), (9 : ℕ)), ((8 : ℕ), (9 : ℕ))]; ∀ (x2 : PEqualNP.CircuitLowerBounds.Circuit),   PEqualNP.TopForm.IsLeastAO x1 x2 →     PEqualNP.TopForm.TopForm x1 x2 →       (2 : ℕ) ≤ (PEqualNP.TopForm.junk x1 x2).card →         x2.size ≤ (21 : ℕ) →           (2 : ℕ) * (PEqualNP.TopForm.centreless x1 x2).card + (PEqualNP.TopForm.junk x1 x2).card + (PEqualNP.TopForm.orN x1 x2 \ PEqualNP.TopForm.lam x1 x2).card < (2 : ℕ) * (PEqualNP.TopForm.Ustar x1 x2).card →             ∀ (x8 : Fin (11 : ℕ)) (x9 x10 : ℕ),               ↑x8 = (2 : ℕ) →                 x9 < x10 →                   x10 < x2.size →                     (PEqualNP.MetaComplexity.NestedCover.gateAt x2 x9).op = PEqualNP.CircuitLowerBounds.GateOp.and →                       (PEqualNP.MetaComplexity.NestedCover.gateAt x2 x10).op = PEqualNP.CircuitLowerBounds.GateOp.or →                         (∀ x16 < x2.size, ↑x8 ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt x2 x16).inputs ↔ x16 = x9) →                           (∀ x17 < x2.size, (11 : ℕ) + x9 ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt x2 x17).inputs ↔ x17 = x10) →                             False) := by
  dsimp only
  constructor
  · intro h C opt top junk cap deficit v i k hv ik ks opi opk read next
    obtain ⟨w, low, a, b, c, ab, bc, cs, A, B, D⟩ :=
      h C opt top junk cap deficit v i k hv ik ks opi opk read next
    have cost := three_expensive price opt low ab bc cs A B D
    omega
  · intro h C opt top junk cap deficit v i k hv ik ks opi opk read next
    exact False.elim (h C opt top junk cap deficit v i k hv ik ks opi opk read next)
end Extremal17631
