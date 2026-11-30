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

theorem all_wires : ∀ (x1 : ℕ) (x2 : Fin x1) (x3 : PEqualNP.CircuitLowerBounds.Circuit),   PEqualNP.TopForm.IsAO2 x1 x3 →     have x5 : Finset (Fin x3.size) := {x5 : Fin x3.size | ∃ (x6 : Fin (x1 + ↑x5)), ∀ (x7 : Fin x1 → Bool), x7 x2 = Bool.false → PEqualNP.BlindGate.wireValue x3 x1 x7 (x1 + ↑x5) = PEqualNP.BlindGate.wireValue x3 x1 x7 ↑x6};     ∃ (x6 : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.TopForm.IsAO2 x1 x6 ∧ x6.size + x5.card ≤ x3.size ∧ (∀ (x7 : Fin x1 → Bool), x7 x2 = Bool.false → x6.eval (List.ofFn x7) = x3.eval (List.ofFn x7)) ∧ ∀ w < x1 + x3.size, ∃ r < x1 + x6.size, ∀ x : Fin x1 → Bool, x x2 = false → (x6.wires (List.ofFn x)).getD r false = (x3.wires (List.ofFn x)).getD w false := by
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
  refine ⟨D, ?_, hgs_len, ?_, ?_⟩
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

  · intro w hw
    exact ⟨rep w, (hrep w hw).1, (hrep w hw).2⟩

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

namespace PEqualNP.Outside.L_meta_17397.Pin
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.TopForm PEqualNP.ReadTwo
theorem project_wire (C : Circuit) (v : Fin (n+1)) (w : Nat) (x : Fin n → Bool) :
  wval (dropPin v C) x (addr v (n+C.size) w) = wval C (v.insertNth false x) w := by
  exact drop_eval v (⟨C.gates,w⟩ : Circuit) x
end PEqualNP.Outside.L_meta_17397.Pin




namespace PEqualNP.Outside.L_meta_1491

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover

namespace S90


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover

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
      · rw [if_pos hi, foldl_getD_lt gs (stepWire w g) i (by simp [stepWire]; omega)]
        simp [stepWire, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
      · rw [if_neg hi]; exact getD_ge w i (by omega)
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

lemma eval_eq_val (C : Circuit) (x : List Bool) : C.eval x = val C x C.output := rfl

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

def OpMono (R : Bool → Bool → Prop) : Prop :=
  ∀ (op : GateOp), (op = GateOp.and ∨ op = GateOp.or) → ∀ (l : List ℕ) (f g : ℕ → Bool),
    (∀ i ∈ l, R (f i) (g i)) → R (op.eval (l.map f)) (op.eval (l.map g))

lemma opMono_eq : OpMono Eq := by
  intro op _ l f g h
  rw [List.map_congr_left h]

lemma opMono_imp : OpMono (fun a b => a = true → b = true) := by
  intro op hop l f g h
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id_eq]
    intro h1 i hi; exact h i hi (h1 i hi)
  · simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id_eq]
    rintro ⟨i, hi, h1⟩; exact ⟨i, hi, h i hi h1⟩

lemma val_or {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {r : ℕ}
    (hr : r < C.gates.length) (hop : (gateAt C r).op = GateOp.or) :
    val C x (n + r) = true ↔ ∃ i ∈ (gateAt C r).inputs, i < n + r ∧ val C x i = true := by
  rw [val_gate hx hr, hop]
  simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id_eq]
  constructor
  · rintro ⟨i, hi, h⟩
    by_cases hlt : i < n + r
    · rw [if_pos hlt] at h; exact ⟨i, hi, hlt, h⟩
    · rw [if_neg hlt] at h; cases h
  · rintro ⟨i, hi, hlt, h⟩
    exact ⟨i, hi, by rw [if_pos hlt]; exact h⟩

lemma val_and {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {r : ℕ}
    (hr : r < C.gates.length) (hop : (gateAt C r).op = GateOp.and) :
    val C x (n + r) = true ↔ ∀ i ∈ (gateAt C r).inputs, i < n + r ∧ val C x i = true := by
  rw [val_gate hx hr, hop]
  simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id_eq]
  constructor
  · intro h i hi
    have h' := h i hi
    by_cases hlt : i < n + r
    · rw [if_pos hlt] at h'; exact ⟨hlt, h'⟩
    · rw [if_neg hlt] at h'; cases h'
  · intro h i hi
    rw [if_pos (h i hi).1]; exact (h i hi).2

lemma biclique_star {n : ℕ} (G : SimpleGraph (Fin n))
    (h4 : ∀ a b c d : Fin n, a ≠ c → b ≠ d →
      ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a))
    (A B : Finset (Fin n)) (hab : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) :
    A.card ≤ 1 ∨ B.card ≤ 1 := by
  by_contra hcon
  simp only [not_or, not_le] at hcon
  obtain ⟨a, ha, c, hc, hac⟩ := Finset.one_lt_card.mp hcon.1
  obtain ⟨b, hb, d, hd, hbd⟩ := Finset.one_lt_card.mp hcon.2
  exact h4 a b c d hac hbd
    ⟨hab a ha b hb, (hab c hc b hb).symm, hab c hc d hd, (hab a ha d hd).symm⟩

lemma val_ofFn {n : ℕ} (C : Circuit) (x : Fin n → Bool) (u : Fin n) :
    val C (List.ofFn x) u.val = x u := by
  rw [val_input (n := n) (by simp) u.isLt]
  simp [List.getD_eq_getElem?_getD]

lemma gateVal_eq_val (n : ℕ) (C : Circuit) (j : ℕ) (x : Fin n → Bool) :
    PEqualNP.EdgeOwnership.gateVal n C j x = val C (List.ofFn x) (n + j) := rfl

def OrStep (n : ℕ) (C : Circuit) (w w' : ℕ) : Prop :=
  ∃ k, k < C.gates.length ∧ w = n + k ∧ (gateAt C k).op = GateOp.or ∧
    w' ∈ (gateAt C k).inputs ∧ w' < n + k

lemma orStep_up {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {w w' : ℕ}
    (h : Relation.ReflTransGen (OrStep n C) w w') (hv : val C x w' = true) :
    val C x w = true := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact hv
  | head hstep _ ih =>
    obtain ⟨k, hk, rfl, hop, hin, hlt⟩ := hstep
    exact (val_or hx hk hop).mpr ⟨_, hin, hlt, ih⟩

lemma or_trace {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) :
    ∀ w : ℕ, val C x w = true →
      ∃ w', Relation.ReflTransGen (OrStep n C) w w' ∧ val C x w' = true ∧
        (w' < n ∨ ∃ h, h < C.gates.length ∧ w' = n + h ∧ (gateAt C h).op ≠ GateOp.or) := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hv
    by_cases hw : w < n
    · exact ⟨w, Relation.ReflTransGen.refl, hv, Or.inl hw⟩
    · by_cases hlen : n + C.gates.length ≤ w
      · rw [val_ge hx hlen] at hv; cases hv
      · obtain ⟨k, rfl⟩ : ∃ k, w = n + k := ⟨w - n, by omega⟩
        have hk : k < C.gates.length := by omega
        by_cases hop : (gateAt C k).op = GateOp.or
        · obtain ⟨i, hin, hlt, hi⟩ := (val_or hx hk hop).mp hv
          obtain ⟨w', hr, hv', hw'⟩ := ih i hlt hi
          exact ⟨w', Relation.ReflTransGen.head ⟨k, hk, rfl, hop, hin, hlt⟩ hr, hv', hw'⟩
        · exact ⟨n + k, Relation.ReflTransGen.refl, hv, Or.inr ⟨k, hk, rfl, hop⟩⟩

open PEqualNP.EdgeOwnership in
lemma pairInput_left {n : ℕ} (u v : Fin n) : pairInput u v u = true := by
  simp [pairInput]

open PEqualNP.EdgeOwnership in
lemma pairInput_right {n : ℕ} (u v : Fin n) : pairInput u v v = true := by
  simp [pairInput]

open PEqualNP.EdgeOwnership in
lemma pairInput_true {n : ℕ} (u v w : Fin n) : pairInput u v w = true ↔ w = u ∨ w = v := by
  simp [pairInput]

open PEqualNP.EdgeOwnership in
lemma graphFun_pair {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u v : Fin n) :
    graphFun G ∅ (pairInput u v) = true ↔ G.Adj u v := by
  simp only [graphFun, Finset.notMem_empty, false_and, exists_false, decide_false,
    Bool.false_or, decide_eq_true_eq, pairInput_true]
  constructor
  · rintro ⟨a, b, hab, ha, hb⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (G.irrefl hab).elim
    · exact hab
    · exact hab.symm
    · exact (G.irrefl hab).elim
  · intro h
    exact ⟨u, v, h, Or.inl rfl, Or.inr rfl⟩

open PEqualNP.EdgeOwnership in
lemma operand_trace {n : ℕ} {C : Circuit} (u v : Fin n) (p : ℕ)
    (hv : val C (List.ofFn (pairInput u v)) p = true) :
    (∃ t : Fin n, (t = u ∨ t = v) ∧ Relation.ReflTransGen (OrStep n C) p t.val) ∨
    (∃ h, h < C.gates.length ∧ (gateAt C h).op ≠ GateOp.or ∧
      Relation.ReflTransGen (OrStep n C) p (n + h) ∧
      val C (List.ofFn (pairInput u v)) (n + h) = true) := by
  obtain ⟨w', hr, hv', hw'⟩ := or_trace (n := n) (C := C) (x := List.ofFn (pairInput u v))
    (by simp) p hv
  rcases hw' with hlt | ⟨h, hh, rfl, hop⟩
  · left
    refine ⟨⟨w', hlt⟩, ?_, hr⟩
    have h1 := val_ofFn C (pairInput u v) ⟨w', hlt⟩
    rw [show (⟨w', hlt⟩ : Fin n).val = w' from rfl, hv'] at h1
    exact (pairInput_true u v _).mp h1.symm
  · right
    exact ⟨h, hh, hop, hr, hv'⟩

open PEqualNP.EdgeOwnership in
lemma reach_var_val {n : ℕ} {C : Circuit} (x : Fin n → Bool) (p : ℕ) (t : Fin n)
    (hr : Relation.ReflTransGen (OrStep n C) p t.val) (ht : x t = true) :
    val C (List.ofFn x) p = true :=
  orStep_up (n := n) (by simp) hr (by rw [val_ofFn]; exact ht)

open PEqualNP.EdgeOwnership in
lemma side_adj {n : ℕ} (G : SimpleGraph (Fin n)) {C : Circuit} (F : (Fin n → Bool) → Bool)
    (hF : ∀ u v : Fin n, F (pairInput u v) = true → G.Adj u v)
    (a : ℕ) (ha : a < C.gates.length) (hop : (gateAt C a).op = GateOp.and)
    (hbel : ∀ x : Fin n → Bool, val C (List.ofFn x) (n + a) = true → F x = true)
    (p q : ℕ) (hin : (gateAt C a).inputs = [p, q]) (hp : p < n + a) (hq : q < n + a)
    (u v : Fin n) (hu : Relation.ReflTransGen (OrStep n C) p u.val)
    (hv : Relation.ReflTransGen (OrStep n C) q v.val) : G.Adj u v := by
  apply hF
  apply hbel
  rw [val_and (n := n) (by simp) ha hop, hin]
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl
  · exact ⟨hp, reach_var_val _ _ u hu (pairInput_left u v)⟩
  · exact ⟨hq, reach_var_val _ _ v hv (pairInput_right u v)⟩

open PEqualNP.EdgeOwnership in
lemma edge_trace {n : ℕ} (G : SimpleGraph (Fin n)) {C : Circuit} (F : (Fin n → Bool) → Bool)
    (hF : ∀ u v : Fin n, F (pairInput u v) = true → G.Adj u v)
    (hout : ∀ x : Fin n → Bool, val C (List.ofFn x) C.output = F x)
    (u v : Fin n) (huv : F (pairInput u v) = true) :
    ∃ a, a < C.gates.length ∧ (gateAt C a).op ≠ GateOp.or ∧
      Relation.ReflTransGen (OrStep n C) C.output (n + a) ∧
      val C (List.ofFn (pairInput u v)) (n + a) = true := by
  rcases operand_trace (C := C) u v C.output (by rw [hout]; exact huv) with
    ⟨t, _, hr⟩ | h
  · exfalso
    have h1 := reach_var_val (pairInput t t) _ t hr (pairInput_left t t)
    rw [hout] at h1
    exact G.irrefl (hF t t h1)
  · exact h

lemma below_of_reach {n : ℕ} {C : Circuit} (F : (Fin n → Bool) → Bool)
    (hout : ∀ x : Fin n → Bool, val C (List.ofFn x) C.output = F x) (a : ℕ)
    (hr : Relation.ReflTransGen (OrStep n C) C.output (n + a)) (x : Fin n → Bool)
    (hv : val C (List.ofFn x) (n + a) = true) : F x = true := by
  rw [← hout]
  exact orStep_up (n := n) (by simp) hr hv

open PEqualNP.EdgeOwnership

lemma cones_len (n : ℕ) (gs : List Gate) (cs : List (List ℕ)) :
    (gs.foldl (coneStep n) cs).length = cs.length + gs.length := by
  induction gs generalizing cs with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp [coneStep]
    omega

lemma cones_char (n : ℕ) (gs : List Gate) :
    ∀ i j, i ∈ (gs.foldl (coneStep n) []).getD j [] ↔
      j < gs.length ∧ ∃ w ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, n ≤ w ∧ w < n + j ∧
        (i = w - n ∨ i ∈ (gs.foldl (coneStep n) []).getD (w - n) []) := by
  induction gs using List.reverseRecOn with
  | nil => intro i j; simp
  | append_singleton gs g ih =>
    intro i j
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hlen : (gs.foldl (coneStep n) []).length = gs.length := by
      rw [cones_len]; simp
    have key : ∀ k, k < gs.length →
        (coneStep n (gs.foldl (coneStep n) []) g).getD k [] =
          (gs.foldl (coneStep n) []).getD k [] := by
      intro k hk
      simp only [coneStep, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by omega)]
    rcases Nat.lt_trichotomy j gs.length with h | h | h
    · have e1 : (gs ++ [g]).getD j ⟨GateOp.or, []⟩ = gs.getD j ⟨GateOp.or, []⟩ := by
        simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left h]
      rw [key j h, ih i j, e1]
      constructor
      · rintro ⟨_, w, hw, h1, h2, h3⟩
        refine ⟨by simp; omega, w, hw, h1, h2, ?_⟩
        rw [key (w - n) (by omega)]
        exact h3
      · rintro ⟨_, w, hw, h1, h2, h3⟩
        refine ⟨h, w, hw, h1, h2, ?_⟩
        rw [key (w - n) (by omega)] at h3
        exact h3
    · subst h
      have e1 : (gs ++ [g]).getD gs.length ⟨GateOp.or, []⟩ = g := by
        simp [List.getD_eq_getElem?_getD]
      have e2 : (coneStep n (gs.foldl (coneStep n) []) g).getD gs.length [] =
          (g.inputs.filter (fun w => decide (n ≤ w ∧ w < n + gs.length))).flatMap
            (fun w => (w - n) :: (gs.foldl (coneStep n) []).getD (w - n) []) := by
        simp only [coneStep, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by omega)]
        simp [hlen]
      rw [e2, e1]
      simp only [List.mem_flatMap, List.mem_filter, List.mem_cons, decide_eq_true_eq]
      constructor
      · rintro ⟨w, ⟨hw, h1, h2⟩, h3⟩
        refine ⟨by simp, w, hw, h1, h2, ?_⟩
        rw [key (w - n) (by omega)]
        exact h3
      · rintro ⟨_, w, hw, h1, h2, h3⟩
        rw [key (w - n) (by omega)] at h3
        exact ⟨w, ⟨hw, h1, h2⟩, h3⟩
    · have e0 : (coneStep n (gs.foldl (coneStep n) []) g).getD j [] = [] := by
        simp only [coneStep, List.getD_eq_getElem?_getD]
        rw [List.getElem?_eq_none (by simp; omega)]
        rfl
      rw [e0]
      constructor
      · intro h0; simp at h0
      · rintro ⟨h0, _⟩
        simp at h0
        omega

lemma inCone_iff (n : ℕ) (C : Circuit) (i j : ℕ) :
    InCone n C i j ↔ j < C.gates.length ∧ ∃ k, k < j ∧ n + k ∈ (gateAt C j).inputs ∧
      (i = k ∨ InCone n C i k) := by
  have h := cones_char n C.gates i j
  unfold InCone cones gateAt
  rw [h]
  constructor
  · rintro ⟨h0, w, hw, h1, h2, h3⟩
    refine ⟨h0, w - n, by omega, ?_, h3⟩
    have : n + (w - n) = w := by omega
    rw [this]
    exact hw
  · rintro ⟨h0, k, hk, hw, h3⟩
    refine ⟨h0, n + k, hw, by omega, by omega, ?_⟩
    have : n + k - n = k := by omega
    rw [this]
    exact h3

lemma orStep_le {n : ℕ} {C : Circuit} {w w' : ℕ}
    (h : Relation.ReflTransGen (OrStep n C) w w') : w' ≤ w := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact le_rfl
  | head hstep _ ih =>
    obtain ⟨k, _, rfl, _, _, hlt⟩ := hstep
    omega

lemma orStep_cone {n : ℕ} {C : Circuit} {w w' : ℕ}
    (h : Relation.ReflTransGen (OrStep n C) w w') :
    ∀ k h', w = n + k → w' = n + h' → h' = k ∨ InCone n C h' k := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => intro k h' h1 h2; left; omega
  | @head a c hstep hrest ih =>
    intro k h' h1 h2
    obtain ⟨k0, hk0, e, _, hin, hlt⟩ := hstep
    have hk : k0 = k := by omega
    subst hk
    have hle := orStep_le hrest
    obtain ⟨k1, hk1⟩ : ∃ k1, c = n + k1 := ⟨c - n, by omega⟩
    subst hk1
    right
    rw [inCone_iff]
    exact ⟨hk0, k1, by omega, hin, ih k1 h' rfl h2⟩

lemma operand_cone {n : ℕ} {C : Circuit} {a p h : ℕ} (ha : a < C.gates.length)
    (hin : p ∈ (gateAt C a).inputs) (hp : p < n + a)
    (hr : Relation.ReflTransGen (OrStep n C) p (n + h)) : InCone n C h a := by
  have hle := orStep_le hr
  obtain ⟨k1, rfl⟩ : ∃ k1, p = n + k1 := ⟨p - n, by omega⟩
  rw [inCone_iff]
  exact ⟨ha, k1, by omega, hin, orStep_cone hr k1 h rfl rfl⟩

open PEqualNP.CleanedNonEdge

lemma orSets_len (n : ℕ) (gs : List Gate) (cs : List (List ℕ)) :
    (gs.foldl (orStep n) cs).length = cs.length + gs.length := by
  induction gs generalizing cs with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp [orStep]
    omega

lemma orSets_char (n : ℕ) (gs : List Gate) :
    ∀ i j, i ∈ (gs.foldl (orStep n) []).getD j [] ↔
      j < gs.length ∧ (i = j ∨ ((gs.getD j ⟨GateOp.or, []⟩).op = GateOp.or ∧
        ∃ w ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, n ≤ w ∧ w < n + j ∧
          i ∈ (gs.foldl (orStep n) []).getD (w - n) [])) := by
  induction gs using List.reverseRecOn with
  | nil => intro i j; simp
  | append_singleton gs g ih =>
    intro i j
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hlen : (gs.foldl (orStep n) []).length = gs.length := by
      rw [orSets_len]; simp
    have key : ∀ k, k < gs.length →
        (orStep n (gs.foldl (orStep n) []) g).getD k [] =
          (gs.foldl (orStep n) []).getD k [] := by
      intro k hk
      simp only [orStep, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by omega)]
    rcases Nat.lt_trichotomy j gs.length with h | h | h
    · have e1 : (gs ++ [g]).getD j ⟨GateOp.or, []⟩ = gs.getD j ⟨GateOp.or, []⟩ := by
        simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left h]
      rw [key j h, ih i j, e1]
      constructor
      · rintro ⟨_, h3⟩
        refine ⟨by simp; omega, ?_⟩
        rcases h3 with h3 | ⟨hop, w, hw, h1, h2, h3⟩
        · exact Or.inl h3
        · refine Or.inr ⟨hop, w, hw, h1, h2, ?_⟩
          rw [key (w - n) (by omega)]
          exact h3
      · rintro ⟨_, h3⟩
        refine ⟨h, ?_⟩
        rcases h3 with h3 | ⟨hop, w, hw, h1, h2, h3⟩
        · exact Or.inl h3
        · rw [key (w - n) (by omega)] at h3
          exact Or.inr ⟨hop, w, hw, h1, h2, h3⟩
    · subst h
      have e1 : (gs ++ [g]).getD gs.length ⟨GateOp.or, []⟩ = g := by
        simp [List.getD_eq_getElem?_getD]
      rw [e1]
      by_cases hop : g.op = GateOp.or
      · have e2 : (orStep n (gs.foldl (orStep n) []) g).getD gs.length [] =
            gs.length :: (g.inputs.filter (fun w => decide (n ≤ w ∧ w < n + gs.length))).flatMap
              (fun w => (gs.foldl (orStep n) []).getD (w - n) []) := by
          simp only [orStep, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right (by omega)]
          simp [hlen, hop]
        rw [e2]
        simp only [List.mem_cons, List.mem_flatMap, List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro (h3 | ⟨w, ⟨hw, h1, h2⟩, h3⟩)
          · exact ⟨by simp, Or.inl h3⟩
          · refine ⟨by simp, Or.inr ⟨hop, w, hw, h1, h2, ?_⟩⟩
            rw [key (w - n) (by omega)]
            exact h3
        · rintro ⟨_, h3 | ⟨_, w, hw, h1, h2, h3⟩⟩
          · exact Or.inl h3
          · rw [key (w - n) (by omega)] at h3
            exact Or.inr ⟨w, ⟨hw, h1, h2⟩, h3⟩
      · have e2 : (orStep n (gs.foldl (orStep n) []) g).getD gs.length [] = [gs.length] := by
          simp only [orStep, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right (by omega)]
          simp [hlen, hop]
        rw [e2]
        simp only [List.mem_singleton]
        constructor
        · intro h3
          exact ⟨by simp, Or.inl h3⟩
        · rintro ⟨_, h3 | ⟨hop2, _⟩⟩
          · exact h3
          · exact (hop hop2).elim
    · have e0 : (orStep n (gs.foldl (orStep n) []) g).getD j [] = [] := by
        simp only [orStep, List.getD_eq_getElem?_getD]
        rw [List.getElem?_eq_none (by simp; omega)]
        rfl
      rw [e0]
      constructor
      · intro h0; simp at h0
      · rintro ⟨h0, _⟩
        simp at h0
        omega

lemma orReaches_iff (n : ℕ) (C : Circuit) (k g : ℕ) :
    OrReaches n C (n + k) g ↔ k < C.gates.length ∧ (g = k ∨ ((gateAt C k).op = GateOp.or ∧
      ∃ i ∈ (gateAt C k).inputs, i < n + k ∧ OrReaches n C i g)) := by
  have h := orSets_char n C.gates g k
  unfold OrReaches orSets gateAt
  have e : n + k - n = k := by omega
  rw [e, h]
  constructor
  · rintro ⟨_, hk, h3⟩
    refine ⟨hk, ?_⟩
    rcases h3 with h3 | ⟨hop, w, hw, h1, h2, h3⟩
    · exact Or.inl h3
    · exact Or.inr ⟨hop, w, hw, h2, h1, h3⟩
  · rintro ⟨hk, h3⟩
    refine ⟨by omega, hk, ?_⟩
    rcases h3 with h3 | ⟨hop, w, hw, h2, h1, h3⟩
    · exact Or.inl h3
    · exact Or.inr ⟨hop, w, hw, h1, h2, h3⟩

lemma reach_orReaches {n : ℕ} {C : Circuit} {w w2 : ℕ}
    (h : Relation.ReflTransGen (OrStep n C) w w2) :
    ∀ g, w2 = n + g → g < C.gates.length → OrReaches n C w g := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro g h1 hg
    subst h1
    exact (orReaches_iff n C g g).mpr ⟨hg, Or.inl rfl⟩
  | @head a c hstep hrest ih =>
    intro g h1 hg
    obtain ⟨k, hk, rfl, hop, hin, hlt⟩ := hstep
    exact (orReaches_iff n C k g).mpr ⟨hk, Or.inr ⟨hop, c, hin, hlt, ih g h1 hg⟩⟩

lemma orReaches_reach {n : ℕ} {C : Circuit} (g : ℕ) :
    ∀ w, OrReaches n C w g →
      Relation.ReflTransGen (OrStep n C) w (n + g) ∧ g < C.gates.length := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro h
    have hnw : n ≤ w := h.1
    obtain ⟨k, rfl⟩ : ∃ k, w = n + k := ⟨w - n, by omega⟩
    obtain ⟨hk, h3⟩ := (orReaches_iff n C k g).mp h
    rcases h3 with rfl | ⟨hop, i, hi, hlt, hr⟩
    · exact ⟨Relation.ReflTransGen.refl, hk⟩
    · obtain ⟨hr2, hg⟩ := ih i hlt hr
      exact ⟨Relation.ReflTransGen.head ⟨k, hk, rfl, hop, hi, hlt⟩ hr2, hg⟩

lemma mem_orIn_reach {n : ℕ} {C : Circuit} {p : ℕ} (u : Fin n)
    (hu : u ∈ PEqualNP.TopForm.orIn n C p) :
    Relation.ReflTransGen (OrStep n C) p u.val := by
  simp only [PEqualNP.TopForm.orIn, Finset.mem_filter, Finset.mem_univ, true_and] at hu
  rcases hu with h | ⟨k, hk, hr, hop, hin⟩
  · rw [h]
  · exact (orReaches_reach k p hr).1.tail ⟨k, hk, rfl, hop, hin, by omega⟩

lemma reach_mem_orIn {n : ℕ} {C : Circuit} {p : ℕ} (u : Fin n)
    (hr : Relation.ReflTransGen (OrStep n C) p u.val) :
    u ∈ PEqualNP.TopForm.orIn n C p := by
  simp only [PEqualNP.TopForm.orIn, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases Relation.ReflTransGen.cases_tail hr with h | ⟨c, hpc, hstep⟩
  · exact Or.inl h
  · obtain ⟨k, hk, rfl, hop, hin, _⟩ := hstep
    exact Or.inr ⟨k, hk, reach_orReaches hpc k rfl hk, hop, hin⟩

open PEqualNP.TopForm in
lemma top_facts {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Circuit)
    (h4 : NoFourCycle G) (hL : IsLeastAO G C) (a : ℕ) (ha : a ∈ tops G C) :
    Disjoint (side (n := n) C a 0) (side (n := n) C a 1) ∧
    (∀ u ∈ side (n := n) C a 0, ∀ v ∈ side (n := n) C a 1, G.Adj u v) ∧
    ((side (n := n) C a 0).card ≤ 1 ∨ (side (n := n) C a 1).card ≤ 1) := by
  obtain ⟨⟨hAO, hRB, h2⟩, hfun, _⟩ := hL
  simp only [tops, gatesWhere, Finset.mem_filter, Finset.mem_range] at ha
  obtain ⟨halen, hop, hbel⟩ := ha
  obtain ⟨p, q, hin⟩ := List.length_eq_two.mp (h2 _ (gateAt_mem halen))
  have hp : p < n + a := hRB a halen p (by rw [hin]; simp)
  have hq : q < n + a := hRB a halen q (by rw [hin]; simp)
  have e0 : opnd C a 0 = p := by simp [opnd, hin]
  have e1 : opnd C a 1 = q := by simp [opnd, hin]
  have hadj : ∀ u ∈ side (n := n) C a 0, ∀ v ∈ side (n := n) C a 1, G.Adj u v := by
    intro u hu v hv
    simp only [side, e0] at hu
    simp only [side, e1] at hv
    exact side_adj G (graphFun G ∅) (fun u v h => (graphFun_pair G u v).mp h) a halen hop hbel
      p q hin hp hq u v (mem_orIn_reach u hu) (mem_orIn_reach v hv)
  refine ⟨?_, hadj, ?_⟩
  · rw [Finset.disjoint_left]
    intro u hu hv
    exact G.irrefl (hadj u hu u hv)
  · by_contra hcon
    simp only [not_or, not_le] at hcon
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hcon.1
    have hsub : side (n := n) C a 1 ⊆ Finset.univ.filter (fun w => G.Adj x w ∧ G.Adj y w) := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hadj x hx w hw, hadj y hy w hw⟩
    have h5 := Finset.card_le_card hsub
    have h6 := h4 x y hxy
    omega

open PEqualNP.TopForm in
lemma off_star {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Circuit)
    (hL : IsLeastAO G C) (hT : PEqualNP.TopForm.TopForm G C) (u v : Fin n)
    (huv : s(u, v) ∈ Ustar G C) :
    ∃ a ∈ tops G C, ∃ b : Fin 2, ∃ h ∈ junk G C,
      gateVal n C a (pairInput u v) = true ∧
      OrReaches n C (opnd C a b) h ∧
      gateVal n C h (pairInput u v) = true := by
  obtain ⟨⟨hAO, hRB, h2⟩, hfun, _⟩ := hL
  simp only [Ustar, Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at huv
  obtain ⟨hadj, hns⟩ := huv
  have hF : ∀ u v : Fin n, graphFun G ∅ (pairInput u v) = true → G.Adj u v :=
    fun u v h => (graphFun_pair G u v).mp h
  have hout : ∀ x : Fin n → Bool, val C (List.ofFn x) C.output = graphFun G ∅ x :=
    fun x => congrFun hfun x
  obtain ⟨a, halen, hnor, hreach, hval⟩ :=
    edge_trace G (graphFun G ∅) hF hout u v ((graphFun_pair G u v).mpr hadj)
  have hop : (gateAt C a).op = GateOp.and := by
    rcases hAO _ (gateAt_mem halen) with h | h
    · exact h
    · exact (hnor h).elim
  have hbel : BelowF G C a := fun x hx => below_of_reach (graphFun G ∅) hout a hreach x hx
  have hatop : a ∈ tops G C := by
    simp only [tops, gatesWhere, Finset.mem_filter, Finset.mem_range]
    exact ⟨halen, hop, hbel⟩
  obtain ⟨p, q, hin⟩ := List.length_eq_two.mp (h2 _ (gateAt_mem halen))
  have e0 : opnd C a 0 = p := by simp [opnd, hin]
  have e1 : opnd C a 1 = q := by simp [opnd, hin]
  have hpq := (val_and (n := n) (by simp) halen hop).mp hval
  have hp := hpq p (by rw [hin]; simp)
  have hq := hpq q (by rw [hin]; simp)
  have junk_of : ∀ (w : ℕ) (b : Fin 2), opnd C a b = w → w ∈ (gateAt C a).inputs → w < n + a →
      ∀ h, h < C.gates.length → (gateAt C h).op ≠ GateOp.or →
      Relation.ReflTransGen (OrStep n C) w (n + h) →
      val C (List.ofFn (pairInput u v)) (n + h) = true →
      ∃ a ∈ tops G C, ∃ b : Fin 2, ∃ h ∈ junk G C,
        gateVal n C a (pairInput u v) = true ∧
        OrReaches n C (opnd C a b) h ∧
        gateVal n C h (pairInput u v) = true := by
    intro w b hb hwin hwlt h hh hhor hr hv
    have hhand : (gateAt C h).op = GateOp.and := by
      rcases hAO _ (gateAt_mem hh) with h3 | h3
      · exact h3
      · exact (hhor h3).elim
    have hcone : InCone n C h a := operand_cone halen hwin hwlt hr
    have hnb : ¬ BelowF G C h := fun hb2 => hT h hh a halen hhand hb2 hop hcone
    have hdirty : IsDirtyAnd n G C h := by
      unfold IsDirtyAnd IsDirty
      refine ⟨hhand, hh, ?_⟩
      by_contra hne
      apply hnb
      intro x hx
      by_contra hfx
      exact hne ⟨x, hx, Bool.eq_false_iff.mpr hfx⟩
    have hjunk : h ∈ junk G C := by
      unfold junk gatesWhere
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hh, hdirty⟩
    refine ⟨a, hatop, b, h, hjunk, hval, ?_, hv⟩
    rw [hb]
    exact reach_orReaches hr h rfl hh
  rcases operand_trace (C := C) u v p hp.2 with ⟨t1, ht1, hr1⟩ | ⟨h, hh, hhor, hr, hv⟩
  · rcases operand_trace (C := C) u v q hq.2 with ⟨t2, ht2, hr2⟩ | ⟨h, hh, hhor, hr, hv⟩
    · exfalso
      apply hns
      have hadj12 : G.Adj t1 t2 :=
        side_adj G (graphFun G ∅) hF a halen hop hbel p q hin hp.1 hq.1 t1 t2 hr1 hr2
      have hne : t1 ≠ t2 := G.ne_of_adj hadj12
      have hs : s(u, v) = s(t1, t2) := by
        rcases ht1 with h1 | h1 <;> rcases ht2 with h2 | h2
        · exact (hne (h1.trans h2.symm)).elim
        · rw [h1, h2]
        · rw [h1, h2]; exact Sym2.eq_swap
        · exact (hne (h1.trans h2.symm)).elim
      rw [hs]
      simp only [starEdges, Finset.mem_biUnion, Finset.mem_image, Finset.mem_product]
      refine ⟨a, hatop, (t1, t2), ⟨?_, ?_⟩, rfl⟩
      · simp only [side, e0]
        exact reach_mem_orIn t1 hr1
      · simp only [side, e1]
        exact reach_mem_orIn t2 hr2
    · exact junk_of q 1 e1 (by rw [hin]; simp) hq.1 h hh hhor hr hv
  · exact junk_of p 0 e0 (by rw [hin]; simp) hp.1 h hh hhor hr hv

end S90

namespace S98


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
  PEqualNP.EdgeOwnership

def stepWire (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

lemma wires_eq_foldl (C : Circuit) (x : List Bool) :
    C.wires x = C.gates.foldl stepWire x := rfl

lemma foldl_stepWire_length (gs : List Gate) (w : List Bool) :
    (gs.foldl stepWire w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp [stepWire]
    omega

lemma foldl_stepWire_getD_lt (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (gs.foldl stepWire w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hlt : i < (stepWire w g).length := by simp [stepWire]; omega
    rw [ih (stepWire w g) hlt]
    simp [stepWire, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma getD_ge_length (w : List Bool) (i : ℕ) (hi : w.length ≤ i) :
    w.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

lemma wires_length (n : ℕ) (C : Circuit) (x : Fin n → Bool) :
    (C.wires (List.ofFn x)).length = n + C.gates.length := by
  rw [wires_eq_foldl, foldl_stepWire_length, List.length_ofFn]

def shiftDown (wOld u : ℕ) : ℕ :=
  if wOld < u then u - 1 else u

def wiresMatch (w0 : List Bool) (bOld : Bool) (wC wD : List Bool) : Prop :=
  wC.length = wD.length + 1 ∧
  w0.length ≤ wD.length ∧
  wC.getD w0.length false = bOld ∧
  (∀ u, u < w0.length → wD.getD u false = w0.getD u false) ∧
  (∀ u, u < w0.length → wC.getD u false = w0.getD u false) ∧
  (∀ u, w0.length < u → wD.getD (u - 1) false = wC.getD u false)

lemma wiresMatch_init (w0 : List Bool) (bOld : Bool) :
    wiresMatch w0 bOld (w0 ++ [bOld]) w0 := by
  refine ⟨by simp, le_rfl, ?_, fun _ _ => rfl, ?_, ?_⟩
  · simp [List.getD_eq_getElem?_getD]
  · intro u hu
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hu]
  · intro u hu
    have h1 : w0.length ≤ u - 1 := by omega
    have h2 : (w0 ++ [bOld]).length ≤ u := by simp; omega
    rw [getD_ge_length w0 (u - 1) h1, getD_ge_length (w0 ++ [bOld]) u h2]

lemma wiresMatch_step {w0 : List Bool} {bOld : Bool} {wC wD : List Bool} {b : Bool}
    (hm : wiresMatch w0 bOld wC wD) :
    wiresMatch w0 bOld (wC ++ [b]) (wD ++ [b]) := by
  obtain ⟨hlen, hle, hbold, hltD, hltC, hgt⟩ := hm
  refine ⟨by simp; omega, by simp; omega, ?_, ?_, ?_, ?_⟩
  · have hlt : w0.length < wC.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
    simpa [List.getD_eq_getElem?_getD] using hbold
  · intro u hu
    have h1 : u < wD.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h1]
    simpa [List.getD_eq_getElem?_getD] using hltD u hu
  · intro u hu
    have h2 : u < wC.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h2]
    simpa [List.getD_eq_getElem?_getD] using hltC u hu
  · intro u hu
    by_cases h1 : u - 1 < wD.length
    · have h2 : u < wC.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left h1, List.getElem?_append_left h2]
      simpa [List.getD_eq_getElem?_getD] using hgt u hu
    · by_cases heq : u - 1 = wD.length
      · have heqC : u = wC.length := by omega
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, heq, heqC,
            List.getElem?_append_right le_rfl, List.getElem?_append_right le_rfl]
        simp
      · have hg1 : (wD ++ [b]).length ≤ u - 1 := by simp; omega
        have hg2 : (wC ++ [b]).length ≤ u := by simp; omega
        rw [getD_ge_length _ _ hg1, getD_ge_length _ _ hg2]

lemma wiresMatch_getD_shiftDown {w0 : List Bool} {bOld : Bool} {wC wD : List Bool}
    (hm : wiresMatch w0 bOld wC wD) {u : ℕ} (hne : u ≠ w0.length) :
    wD.getD (shiftDown w0.length u) false = wC.getD u false := by
  unfold shiftDown
  by_cases hgt : w0.length < u
  · simp only [hgt, ↓reduceIte]; exact hm.2.2.2.2.2 u hgt
  · simp only [hgt, ↓reduceIte]
    have hlt : u < w0.length := by omega
    rw [hm.2.2.2.1 u hlt, hm.2.2.2.2.1 u hlt]

lemma foldl_wiresMatch (w0 : List Bool) (bOld : Bool) (gsC gsD : List Gate)
    (wC wD : List Bool) (hm : wiresMatch w0 bOld wC wD) (hlen : gsD.length = gsC.length)
    (hstep : ∀ (t : ℕ) (htC : t < gsC.length) (htD : t < gsD.length) (vC vD : List Bool),
      wiresMatch w0 bOld vC vD → vD.length = wD.length + t →
      (gsD[t]'htD).op.eval ((gsD[t]'htD).inputs.map fun i => vD.getD i false) =
      (gsC[t]'htC).op.eval ((gsC[t]'htC).inputs.map fun i => vC.getD i false)) :
    wiresMatch w0 bOld (gsC.foldl stepWire wC) (gsD.foldl stepWire wD) := by
  induction gsC generalizing gsD wC wD with
  | nil =>
    cases gsD with
    | nil => exact hm
    | cons => simp at hlen
  | cons gC restC ih =>
    cases gsD with
    | nil => simp at hlen
    | cons gD restD =>
      simp only [List.foldl_cons]
      have heq0 := hstep 0 (by simp) (by simp) wC wD hm (by simp)
      simp only [List.getElem_cons_zero] at heq0
      have hm1 : wiresMatch w0 bOld (stepWire wC gC) (stepWire wD gD) := by
        unfold stepWire
        rw [heq0]
        exact wiresMatch_step hm
      apply ih restD (stepWire wC gC) (stepWire wD gD) hm1 (by simp at hlen; omega)
      intro t htC htD vC vD hmv hvlen
      have h' := hstep (t + 1) (by simp; omega) (by simp; omega) vC vD hmv
        (by simp [stepWire] at hvlen ⊢; omega)
      simpa only [List.getElem_cons_succ] using h'

lemma split_gates (gs : List Gate) (j : ℕ) (hj : j < gs.length) :
    ∃ (pre post : List Gate) (gj : Gate),
      gs = pre ++ gj :: post ∧ pre.length = j ∧ gs[j]'hj = gj := by
  refine ⟨gs.take j, gs.drop (j + 1), gs[j]'hj, ?_, by simp; omega, rfl⟩
  rw [List.cons_getElem_drop_succ, List.take_append_drop]

def aliasWire (wOld wNew u : ℕ) : ℕ :=
  if u = wOld then wNew else shiftDown wOld u

def aliasGate (wOld wNew : ℕ) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (aliasWire wOld wNew)⟩

def W (n : ℕ) (C : Circuit) (x : Fin n → Bool) (u : ℕ) : Bool :=
  (C.wires (List.ofFn x)).getD u false

def eraseC (n : ℕ) (C : Circuit) (j i : ℕ) : Circuit :=
  ⟨C.gates.take j ++ (C.gates.drop (j + 1)).map (aliasGate (n + j) i),
    aliasWire (n + j) i C.output⟩

def appOr (n : ℕ) (C : Circuit) (a b : ℕ) : Circuit :=
  ⟨C.gates ++ [⟨GateOp.or, [a, b]⟩], n + C.gates.length⟩

def truncC (C : Circuit) (m : ℕ) : Circuit :=
  ⟨C.gates.take m, C.output⟩

lemma gateAt_eq (C : Circuit) (k : ℕ) (hk : k < C.gates.length) : gateAt C k = C.gates[k] := by
  simp [gateAt, List.getD_eq_getElem?_getD, hk]

lemma erase_wires (n : ℕ) (C : Circuit) (j i : ℕ) (hj : j < C.gates.length) (hi : i < n + j)
    (x : Fin n → Bool)
    (h : W n C x i = W n C x (n + j) ∨
      ∀ k, j < k → k < C.gates.length → n + j ∉ (gateAt C k).inputs) :
    ∀ u, (u = n + j → W n C x i = W n C x (n + j)) →
      W n (eraseC n C j i) x (aliasWire (n + j) i u) = W n C x u := by
  obtain ⟨pre, post, gj, hgs, hpre_len, _⟩ := split_gates C.gates j hj
  have hlenC : C.gates.length = pre.length + 1 + post.length := by
    have := congrArg List.length hgs; simp at this; omega
  have htake : C.gates.take j = pre := by rw [hgs, ← hpre_len]; simp
  have hdrop : C.gates.drop (j + 1) = post := by rw [hgs, ← hpre_len]; simp
  intro u hu
  simp only [W, eraseC, wires_eq_foldl, htake, hdrop]
  conv_rhs => rw [hgs, List.foldl_append, List.foldl_cons]
  rw [List.foldl_append]
  let w0 := pre.foldl stepWire (List.ofFn x)
  have hw0_len : w0.length = n + j := by
    simp [w0, foldl_stepWire_length, hpre_len]
  let bOld := gj.op.eval (gj.inputs.map fun k => w0.getD k false)
  have hCi : W n C x i = w0.getD i false := by
    simp only [W]
    rw [wires_eq_foldl, hgs, List.foldl_append]
    exact foldl_stepWire_getD_lt (gj :: post) w0 i (by omega)
  have hCj : W n C x (n + j) = bOld := by
    simp only [W]
    rw [wires_eq_foldl, hgs, List.foldl_append, List.foldl_cons]
    rw [foldl_stepWire_getD_lt post (stepWire w0 gj) (n + j) (by simp [stepWire]; omega)]
    simp [stepWire, List.getD_eq_getElem?_getD, hw0_len, bOld]
  have hm0 : wiresMatch w0 bOld (stepWire w0 gj) w0 := wiresMatch_init w0 bOld
  have halias_get : ∀ (vC vD : List Bool), wiresMatch w0 bOld vC vD →
      ∀ u, (u = n + j → W n C x i = W n C x (n + j)) →
        vD.getD (aliasWire (n + j) i u) false = vC.getD u false := by
    intro vC vD hmv u hu'
    unfold aliasWire
    by_cases hu : u = n + j
    · have hval_eq : w0.getD i false = bOld := by rw [← hCi, ← hCj]; exact hu' hu
      subst hu
      simp only [↓reduceIte]
      rw [hmv.2.2.2.1 i (by omega), hval_eq, ← hw0_len, hmv.2.2.1]
    · simp only [hu, ↓reduceIte]
      rw [← hw0_len]
      exact wiresMatch_getD_shiftDown hmv (by omega)
  have hmEnd : wiresMatch w0 bOld (post.foldl stepWire (stepWire w0 gj))
      ((post.map (aliasGate (n + j) i)).foldl stepWire w0) := by
    refine foldl_wiresMatch w0 bOld post (post.map (aliasGate (n + j) i)) (stepWire w0 gj) w0 hm0
      (by simp) ?_
    intro t htC htD vC vD hmv _
    simp only [List.getElem_map, aliasGate, List.map_map]
    congr 1
    refine List.map_congr_left fun u hu => ?_
    refine halias_get vC vD hmv u ?_
    intro hun
    rcases h with h | h
    · exact h
    · exfalso
      have hget : gateAt C (j + 1 + t) = post[t] := by
        rw [gateAt_eq C (j + 1 + t) (by omega)]
        have h1 : (pre ++ gj :: post)[j + 1 + t]'(by rw [← hgs]; omega) = post[t]'htC := by
          rw [List.getElem_append_right (by omega)]
          have hsub : j + 1 + t - pre.length = t + 1 := by omega
          simp [hsub]
        simpa [hgs] using h1
      exact h (j + 1 + t) (by omega) (by omega) (by rw [hget, ← hun]; exact hu)
  exact halias_get _ _ hmEnd u hu

lemma erase_length (n : ℕ) (C : Circuit) (j i : ℕ) (hj : j < C.gates.length) :
    (eraseC n C j i).gates.length + 1 = C.gates.length := by
  simp [eraseC]; omega

lemma erase_gateAt_lt (n : ℕ) (C : Circuit) (j i k : ℕ) (hj : j < C.gates.length) (hk : k < j) :
    gateAt (eraseC n C j i) k = gateAt C k := by
  simp only [gateAt, eraseC, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simp; omega)]
  simp [hk]

lemma erase_gateAt_ge (n : ℕ) (C : Circuit) (j i k : ℕ) (hj : j < C.gates.length) (hk : j ≤ k)
    (hk2 : k + 1 < C.gates.length) :
    gateAt (eraseC n C j i) k = aliasGate (n + j) i (gateAt C (k + 1)) := by
  simp only [gateAt, eraseC, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp; omega)]
  have h1 : (List.take j C.gates).length = j := by simp; omega
  have h2 : j + 1 + (k - j) = k + 1 := by omega
  rw [h1, List.getElem?_map, List.getElem?_drop, h2, List.getElem?_eq_getElem hk2]
  rfl

lemma prefix_W (n : ℕ) (pre rest1 rest2 : List Gate) (o1 o2 : ℕ) (x : Fin n → Bool) (u : ℕ)
    (hu : u < n + pre.length) :
    W n ⟨pre ++ rest1, o1⟩ x u = W n ⟨pre ++ rest2, o2⟩ x u := by
  simp only [W, wires_eq_foldl, List.foldl_append]
  have h : u < (pre.foldl stepWire (List.ofFn x)).length := by
    rw [foldl_stepWire_length]; simpa using hu
  rw [foldl_stepWire_getD_lt rest1 (pre.foldl stepWire (List.ofFn x)) u h,
    foldl_stepWire_getD_lt rest2 (pre.foldl stepWire (List.ofFn x)) u h]

lemma erase_W_lt (n : ℕ) (C : Circuit) (j i : ℕ) (hj : j < C.gates.length) (x : Fin n → Bool)
    (u : ℕ) (hu : u < n + j) : W n (eraseC n C j i) x u = W n C x u := by
  have h := prefix_W n (C.gates.take j) ((C.gates.drop (j + 1)).map (aliasGate (n + j) i))
    (C.gates.drop j) (aliasWire (n + j) i C.output) C.output x u
    (by rw [List.length_take]; omega)
  have e2 : (⟨C.gates.take j ++ C.gates.drop j, C.output⟩ : Circuit) = C := by
    cases C; simp
  rw [e2] at h
  exact h

lemma appOr_W_lt (n : ℕ) (C : Circuit) (a b : ℕ) (x : Fin n → Bool) (u : ℕ)
    (hu : u < n + C.gates.length) : W n (appOr n C a b) x u = W n C x u := by
  have h := prefix_W n C.gates [⟨GateOp.or, [a, b]⟩] [] (n + C.gates.length) C.output x u hu
  have e2 : (⟨C.gates ++ [], C.output⟩ : Circuit) = C := by
    cases C; simp
  rw [e2] at h
  exact h

lemma W_gate (n : ℕ) (C : Circuit) (x : Fin n → Bool) (k : ℕ) (hk : k < C.gates.length) :
    W n C x (n + k) = (gateAt C k).op.eval ((gateAt C k).inputs.map fun i =>
      if i < n + k then W n C x i else false) := by
  obtain ⟨pre, post, gj, hgs, hpre_len, hgj⟩ := split_gates C.gates k hk
  have hga : gateAt C k = gj := by rw [gateAt_eq C k hk]; exact hgj
  rw [hga]
  let w0 := pre.foldl stepWire (List.ofFn x)
  have hw0_len : w0.length = n + k := by
    simp [w0, foldl_stepWire_length, hpre_len]
  have hCj : W n C x (n + k) = gj.op.eval (gj.inputs.map fun i => w0.getD i false) := by
    simp only [W]
    rw [wires_eq_foldl, hgs, List.foldl_append, List.foldl_cons]
    rw [foldl_stepWire_getD_lt post (stepWire w0 gj) (n + k) (by simp [stepWire]; omega)]
    simp [stepWire, List.getD_eq_getElem?_getD, hw0_len]
  rw [hCj]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  by_cases hi : i < n + k
  · simp only [hi, ↓reduceIte]
    simp only [W]
    rw [wires_eq_foldl, hgs, List.foldl_append]
    exact (foldl_stepWire_getD_lt (gj :: post) w0 i (by omega)).symm
  · simp only [hi, ↓reduceIte]
    exact getD_ge_length w0 i (by omega)

lemma W_input (n : ℕ) (C : Circuit) (x : Fin n → Bool) (u : ℕ) (hu : u < n) :
    W n C x u = x ⟨u, hu⟩ := by
  simp only [W]
  rw [wires_eq_foldl, foldl_stepWire_getD_lt C.gates (List.ofFn x) u (by simpa using hu)]
  simp [List.getD_eq_getElem?_getD, hu]

lemma W_or (n : ℕ) (C : Circuit) (x : Fin n → Bool) (k : ℕ) (hk : k < C.gates.length)
    (hop : (gateAt C k).op = GateOp.or) (a b : ℕ) (hin : (gateAt C k).inputs = [a, b])
    (ha : a < n + k) (hb : b < n + k) :
    W n C x (n + k) = (W n C x a || W n C x b) := by
  rw [W_gate n C x k hk, hop, hin]
  simp [GateOp.eval, ha, hb]

lemma W_and (n : ℕ) (C : Circuit) (x : Fin n → Bool) (k : ℕ) (hk : k < C.gates.length)
    (hop : (gateAt C k).op = GateOp.and) (a b : ℕ) (hin : (gateAt C k).inputs = [a, b])
    (ha : a < n + k) (hb : b < n + k) :
    W n C x (n + k) = (W n C x a && W n C x b) := by
  rw [W_gate n C x k hk, hop, hin]
  simp [GateOp.eval, ha, hb]

lemma appOr_gateAt_lt (n : ℕ) (C : Circuit) (a b k : ℕ) (hk : k < C.gates.length) :
    gateAt (appOr n C a b) k = gateAt C k := by
  simp [gateAt, appOr, List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

lemma appOr_gateAt_last (n : ℕ) (C : Circuit) (a b : ℕ) :
    gateAt (appOr n C a b) C.gates.length = ⟨GateOp.or, [a, b]⟩ := by
  simp [gateAt, appOr, List.getD_eq_getElem?_getD]

lemma appOr_eval (n : ℕ) (C : Circuit) (a b : ℕ) (x : Fin n → Bool)
    (ha : a < n + C.gates.length) (hb : b < n + C.gates.length) :
    (appOr n C a b).eval (List.ofFn x) = (W n C x a || W n C x b) := by
  have h := W_or n (appOr n C a b) x C.gates.length (by simp [appOr]) (by rw [appOr_gateAt_last])
    a b (by rw [appOr_gateAt_last]) ha hb
  rw [appOr_W_lt n C a b x a ha, appOr_W_lt n C a b x b hb] at h
  exact h

def AO (n : ℕ) (C : Circuit) : Prop :=
  ∀ k < C.gates.length, ((gateAt C k).op = GateOp.and ∨ (gateAt C k).op = GateOp.or) ∧
    ∃ a b, (gateAt C k).inputs = [a, b] ∧ a < n + k ∧ b < n + k

def Least (n : ℕ) (C : Circuit) : Prop :=
  AO n C ∧ ∀ D : Circuit, AO n D →
    (∀ x : Fin n → Bool, D.eval (List.ofFn x) = C.eval (List.ofFn x)) →
    C.gates.length ≤ D.gates.length

def Bel (n : ℕ) (C : Circuit) (j : ℕ) : Prop :=
  ∀ x : Fin n → Bool, W n C x (n + j) = true → C.eval (List.ofFn x) = true

lemma alias_lt (w i u N : ℕ) (hu : u < N + 1) (hi : i < w) (hw : w ≤ N) :
    aliasWire w i u < N := by
  unfold aliasWire shiftDown
  split_ifs <;> omega

lemma erase_AO (n : ℕ) (C : Circuit) (j i : ℕ) (hA : AO n C) (hj : j < C.gates.length)
    (hi : i < n + j) : AO n (eraseC n C j i) := by
  intro k hk
  have hlen := erase_length n C j i hj
  by_cases hkj : k < j
  · rw [erase_gateAt_lt n C j i k hj hkj]; exact hA k (by omega)
  · rw [erase_gateAt_ge n C j i k hj (by omega) (by omega)]
    obtain ⟨hop, a, b, hin, ha, hb⟩ := hA (k + 1) (by omega)
    refine ⟨hop, aliasWire (n + j) i a, aliasWire (n + j) i b, by simp [aliasGate, hin], ?_, ?_⟩
    · exact alias_lt (n + j) i a (n + k) (by omega) hi (by omega)
    · exact alias_lt (n + j) i b (n + k) (by omega) hi (by omega)

lemma appOr_AO (n : ℕ) (C : Circuit) (a b : ℕ) (hA : AO n C) (ha : a < n + C.gates.length)
    (hb : b < n + C.gates.length) : AO n (appOr n C a b) := by
  intro k hk
  have hlen : (appOr n C a b).gates.length = C.gates.length + 1 := by simp [appOr]
  by_cases hkl : k < C.gates.length
  · rw [appOr_gateAt_lt n C a b k hkl]; exact hA k hkl
  · have hke : k = C.gates.length := by omega
    subst hke
    rw [appOr_gateAt_last]
    exact ⟨Or.inr rfl, a, b, rfl, ha, hb⟩

lemma trunc_AO (n : ℕ) (C : Circuit) (m : ℕ) (hA : AO n C) (hm : m ≤ C.gates.length) :
    AO n (truncC C m) := by
  intro k hk
  have hk' : k < m := by simp [truncC] at hk; omega
  have h : gateAt (truncC C m) k = gateAt C k := by
    simp [gateAt, truncC, List.getD_eq_getElem?_getD, hk']
  rw [h]; exact hA k (by omega)

lemma trunc_W (n : ℕ) (C : Circuit) (m : ℕ) (x : Fin n → Bool) (u : ℕ) (hm : m ≤ C.gates.length)
    (hu : u < n + m) : W n (truncC C m) x u = W n C x u := by
  have h := prefix_W n (C.gates.take m) [] (C.gates.drop m) C.output C.output x u
    (by rw [List.length_take]; omega)
  have e1 : (⟨C.gates.take m ++ [], C.output⟩ : Circuit) = truncC C m := by simp [truncC]
  have e2 : (⟨C.gates.take m ++ C.gates.drop m, C.output⟩ : Circuit) = C := by
    cases C; simp
  rw [e1, e2] at h
  exact h

lemma least_out (n : ℕ) (C : Circuit) (hL : Least n C)
    (hT : ∃ x : Fin n → Bool, C.eval (List.ofFn x) = true)
    (hV : ∀ u : Fin n, ∃ x : Fin n → Bool, x u = true ∧ C.eval (List.ofFn x) = false) :
    n ≤ C.output ∧ C.output + 1 = n + C.gates.length := by
  have h1 : n ≤ C.output := by
    by_contra h
    push Not at h
    obtain ⟨x, hx, hf⟩ := hV ⟨C.output, h⟩
    have h2 : W n C x C.output = true := (W_input n C x C.output h).trans hx
    have h3 : W n C x C.output = false := hf
    rw [h2] at h3
    exact absurd h3 (by simp)
  have h2 : C.output < n + C.gates.length := by
    by_contra h
    obtain ⟨x, hx⟩ := hT
    have h3 : W n C x C.output = true := hx
    simp only [W] at h3
    rw [getD_ge_length _ _ (by rw [wires_length]; omega)] at h3
    exact absurd h3 (by simp)
  refine ⟨h1, ?_⟩
  by_contra h3
  have hm : C.output - n + 1 < C.gates.length := by omega
  have hfun : ∀ x : Fin n → Bool,
      (truncC C (C.output - n + 1)).eval (List.ofFn x) = C.eval (List.ofFn x) := fun x =>
    trunc_W n C (C.output - n + 1) x C.output (by omega) (by omega)
  have h4 := hL.2 _ (trunc_AO n C (C.output - n + 1) hL.1 (by omega)) hfun
  simp [truncC] at h4
  omega

lemma least_read (n : ℕ) (C : Circuit) (hL : Least n C)
    (hout : C.output + 1 = n + C.gates.length) (j : ℕ) (hj : j + 1 < C.gates.length) :
    ∃ k, j < k ∧ k < C.gates.length ∧ n + j ∈ (gateAt C k).inputs := by
  by_contra hno
  push Not at hno
  obtain ⟨hop, a, b, hin, ha, hb⟩ := hL.1 j (by omega)
  have hfun : ∀ x : Fin n → Bool,
      (eraseC n C j a).eval (List.ofFn x) = C.eval (List.ofFn x) := fun x =>
    erase_wires n C j a (by omega) ha x (Or.inr hno) C.output (by intro h; omega)
  have h1 := hL.2 _ (erase_AO n C j a hL.1 (by omega) ha) hfun
  have h2 := erase_length n C j a (by omega)
  omega

lemma least_nodup (n : ℕ) (C : Circuit) (hL : Least n C) (i j : ℕ) (hij : i < n + j)
    (hj : j < C.gates.length) : ∃ x : Fin n → Bool, W n C x i ≠ W n C x (n + j) := by
  by_contra hsame
  push Not at hsame
  have hfun : ∀ x : Fin n → Bool,
      (eraseC n C j i).eval (List.ofFn x) = C.eval (List.ofFn x) := fun x =>
    erase_wires n C j i hj hij x (Or.inl (hsame x)) C.output (fun _ => hsame x)
  have h1 := hL.2 _ (erase_AO n C j i hL.1 hj hij) hfun
  have h2 := erase_length n C j i hj
  omega
lemma AO_of_IsAO2 (n : ℕ) (C : Circuit) (h : PEqualNP.TopForm.IsAO2 n C) : AO n C := by
  obtain ⟨hao, hrb, hlen⟩ := h
  intro k hk
  have hmem : gateAt C k ∈ C.gates := by
    rw [gateAt_eq C k hk]; exact List.getElem_mem hk
  have hl := hlen _ hmem
  refine ⟨hao _ hmem, ?_⟩
  match hin : (gateAt C k).inputs, hl with
  | [a, b], _ =>
    exact ⟨a, b, rfl, hrb k hk a (by rw [hin]; simp), hrb k hk b (by rw [hin]; simp)⟩

lemma IsAO2_of_AO (n : ℕ) (C : Circuit) (h : AO n C) : PEqualNP.TopForm.IsAO2 n C := by
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hg
    rw [← gateAt_eq C k hk]
    exact (h k hk).1
  · intro k hk i hi
    obtain ⟨_, a, b, hin, ha, hb⟩ := h k hk
    rw [hin] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact ha
    · exact hb
  · intro g hg
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hg
    rw [← gateAt_eq C k hk]
    obtain ⟨_, a, b, hin, _, _⟩ := h k hk
    rw [hin]; rfl


end S98
end PEqualNP.Outside.L_meta_1491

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

abbrev G := edgeGraph 11 [(0, 9), (0, 10), (1, 4), (1, 8), (2, 5), (2, 10), (3, 6), (3, 7), (4, 8), (4, 10), (5, 8), (5, 9), (6, 7), (6, 10), (7, 9), (8, 9)]

theorem output_not_raw (C : Circuit) (h : IsLeastAO G C) (i : Fin 11) :
    C.output ≠ i.val := by
  intro he
  let x := pairInput i i
  have lo : graphFun G ∅ x = false := by
    have allsingle : ∀ a : Fin 11, graphFun G ∅ (pairInput a a) = false := by decide +kernel
    exact allsingle i
  have hi : wval C x C.output = true := by rw [he, wval_input]; simp [x,pairInput]
  have hv : wval C x C.output = graphFun G ∅ x := congrFun h.2.1 x
  rw [lo,hi] at hv
  contradiction

theorem differing_reader {n : ℕ} {C : Circuit} (h : IsAO2 n C)
    (v : Fin n) (x y : Fin n → Bool) (same : ∀ j, j ≠ v → x j = y j)
    (out : C.output ≠ v.val) (diff : wval C x C.output ≠ wval C y C.output) :
    ∃ j < C.size, v.val ∈ (gateAt C j).inputs ∧ wval C x (n+j) ≠ wval C y (n+j) := by
  by_contra bad
  apply diff
  have agree : ∀ w : ℕ, w ≠ v.val → wval C x w = wval C y w := by
    intro w
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      intro hw
      by_cases hr : w < n
      · let t : Fin n := ⟨w,hr⟩
        exact (wval_input C x t).trans ((same t (fun e => hw (congrArg Fin.val e))).trans
          (wval_input C y t).symm)
      by_cases valid : w < n+C.size
      · let g := w-n
        have hg : g<C.size := by dsimp [g]; omega
        have he : w=n+g := by dsimp [g]; omega
        by_cases hv : v.val ∈ (gateAt C g).inputs
        · rw [he]
          by_contra ne
          exact bad ⟨g,hg,hv,ne⟩
        · rw [he,wval_gate h.2.1 x hg,wval_gate h.2.1 y hg]
          congr 1
          apply List.map_congr_left
          intro i hi
          apply ih i (by have := h.2.1 g hg i hi; omega)
          exact fun e => hv (e ▸ hi)
      · have bound : n+C.gates.length ≤ w := Nat.le_of_not_gt valid
        exact (val_ge (C := C) (x := List.ofFn x) List.length_ofFn bound).trans
          (val_ge (C := C) (x := List.ofFn y) List.length_ofFn bound).symm
  exact agree C.output out


open PEqualNP.Outside.L_meta_1491.S98
lemma realLeast {C : Circuit} (h : IsLeastAO G C) : Least 11 C := by
  have hf : ∀ x : Fin 11 → Bool, C.eval (List.ofFn x) = graphFun G ∅ x := fun x => congrFun h.2.1 x
  exact ⟨AO_of_IsAO2 11 C h.1, fun D hd eq =>
    h.2.2 D (IsAO2_of_AO 11 D hd) (funext fun x => (eq x).trans (hf x))⟩

theorem agree_before {n : Nat} {C : Circuit} (h : IsAO2 n C)
    {v : Fin n} {i : Nat} (hi : i<C.size)
    (unique : ∀ j<C.size, v.val ∈ (gateAt C j).inputs → j=i)
    {x y : Fin n→Bool} (xy : ∀ t, t≠v → x t=y t) :
    ∀ w, w<n+i → w≠v.val → wval C x w=wval C y w := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro early other
    by_cases small : w<n
    · let t : Fin n := ⟨w,small⟩
      exact (wval_input C x t).trans ((xy t (fun e => other (congrArg Fin.val e))).trans (wval_input C y t).symm)
    · let j := w-n
      have jj : j < i := by dsimp [j]; omega
      have hj : j<C.size := lt_trans jj hi
      have e : w=n+j := by dsimp [j]; omega
      rw [e,wval_gate h.2.1 x hj,wval_gate h.2.1 y hj]
      congr 1
      apply List.map_congr_left
      intro a ha
      have lt := h.2.1 j hj a ha
      exact ih a (by omega) (by omega) (fun eq => (Nat.ne_of_lt jj) (unique j hj (eq ▸ ha)))

def singleton (p : Fin 11) (a : Fin 11) : Bool := decide (a=p)
def activated (p : Fin 11) (a : Fin 11) : Bool := if a=2 then true else singleton p a
theorem probes_two : ∀ p : Fin 11, (p=5 ∨ p=10) →
    graphFun G ∅ (singleton p)=false ∧ graphFun G ∅ (activated p)=true := by decide +kernel

theorem double_high {C : Circuit} (h : IsLeastAO G C) {i : Nat} (hi : i<C.size)
    (hop : (gateAt C i).op = GateOp.and)
    (read : 2 ∈ (gateAt C i).inputs)
    (unique : ∀ j<C.size, 2 ∈ (gateAt C j).inputs → j=i) :
    ∃ w, w<11+i ∧ w≠2 ∧ w∈(gateAt C i).inputs ∧
      wval C (singleton 5) w = true ∧ wval C (singleton 10) w = true := by
  obtain ⟨a,b,ab⟩ := List.length_eq_two.mp (h.1.2.2 _ (gateAt_mem hi))
  have pin : 2=a ∨ 2=b := by simpa [ab] using read
  obtain ⟨w,ways⟩ : ∃ w, (gateAt C i).inputs=[2,w] ∨ (gateAt C i).inputs=[w,2] := by
    rcases pin with ea | eb
    · exact ⟨b,Or.inl (by simpa only [← ea] using ab)⟩
    · exact ⟨a,Or.inr (by simpa only [← eb] using ab)⟩
  have hw : w∈(gateAt C i).inputs := by rcases ways with l|l <;> simp [l]
  have early := h.1.2.1 i hi w hw
  have other : w≠2 := by
    intro e
    subst w
    obtain ⟨x,diff⟩ := least_nodup 11 C (realLeast h) 2 i (by omega) hi
    apply diff
    change wval C x 2 = wval C x (11+i)
    rw [wval_gate h.1.2.1 x hi,hop]
    rcases ways with l|l <;> simp [l,GateOp.eval]
  have test (p : Fin 11) (hp : p=5 ∨ p=10) : wval C (singleton p) w=true := by
    let x := singleton p
    let y := activated p
    have same : ∀ t, t≠(2:Fin 11) → x t=y t := by intro t ne; simp [x,y,activated,ne]
    have diff : wval C x C.output ≠ wval C y C.output := by
      have e0 : wval C x C.output = graphFun G ∅ x := congrFun h.2.1 x
      have e1 : wval C y C.output = graphFun G ∅ y := congrFun h.2.1 y
      rw [e0,e1,(probes_two p hp).1,(probes_two p hp).2]
      decide
    obtain ⟨j,hj,pin',changed⟩ := differing_reader h.1 (2:Fin 11) x y same (output_not_raw C h _) diff
    have eqj := unique j hj pin'
    subst j
    cases wb : wval C x w with
    | true => first | rfl | exact wb
    | false =>
      have sameW := agree_before h.1 (v:=(2:Fin 11)) hi unique same w early other
      have wb' : wval C y w=false := sameW.symm.trans wb
      exfalso
      apply changed
      rw [wval_gate h.1.2.1 x hi,wval_gate h.1.2.1 y hi,hop]
      rcases ways with l|r
      · simp [l,GateOp.eval,wb,wb']
      · simp [r,GateOp.eval,wb,wb']
  exact ⟨w,early,other,hw,test 5 (Or.inl rfl),test 10 (Or.inr rfl)⟩
end RawArm18213

namespace RawArm18213
open PEqualNP.CircuitLowerBounds PEqualNP.TopForm PEqualNP.MetaComplexity.NestedCover PEqualNP.ReadTwo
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

def compressedSingle (p : Fin 11) (i : Fin 10) := RawArm18213.singleton p ((2:Fin 11).succAbove i)

theorem insert_single (p : Fin 11) (hp : p ≠ 2) :
    (2 : Fin 11).insertNth false (compressedSingle p) = RawArm18213.singleton p := by
  funext a
  refine Fin.succAboveCases (2:Fin 11) ?_ (fun j => ?_) a
  · rw [Fin.insertNth_apply_same]
    simp [RawArm18213.singleton,Ne.symm hp]
  · exact Fin.insertNth_apply_succAbove ..

theorem marked_residual {C : Circuit} (opt : IsLeastAO G C) (cap : C.size≤21)
    {i k : Nat} (ik : i<k) (ks : k<C.size) (opi : (gateAt C i).op=GateOp.and)
    (read : 2 ∈ (gateAt C i).inputs) (next : 11+i ∈ (gateAt C k).inputs)
    (unique : ∀ j<C.size, 2∈(gateAt C j).inputs → j=i) :
    ∃ D : Circuit, Monotone2 D ∧ D.size≤19 ∧
      (∀ x : Fin 10→Bool, D.eval (List.ofFn x) = graphFun G ∅ ((2:Fin 11).insertNth false x)) ∧
      ∃ t, t<10+D.size ∧ wval D (compressedSingle 5) t=true ∧ wval D (compressedSingle 10) t=true := by
  let v : Fin 11 := 2
  obtain ⟨w,early,_,_,on5,on10⟩ := RawArm18213.double_high opt (lt_trans ik ks) opi read unique
  obtain ⟨A,B⟩ := RawArm18213.and_reader_pair opt.1 v ik ks opi read next
  have both := lower_pair ik ks A B
  obtain ⟨Q,qa,qs,qo,rep⟩ := PEqualNP.Outside.L_meta_17397.Alias.all_wires 11 v C opt.1
  change Q.size + (collapsed C v).card ≤ C.size at qs
  obtain ⟨j,hj,eq⟩ := rep w (by omega)
  let D := dropPin v Q
  let t := addr v (10+Q.size) j
  have tr (p : Fin 11) (hp : p ≠ 2) (on : wval C (RawArm18213.singleton p) w=true) :
        wval D (compressedSingle p) t=true := by
    change wval (dropPin v Q) (compressedSingle p) (addr v (10+Q.size) j)=true
    rw [project_wire]
    change wval Q ((2:Fin 11).insertNth false (compressedSingle p)) j=true
    rw [insert_single p hp]
    have pin : RawArm18213.singleton p v=false := by simp [v,RawArm18213.singleton,Ne.symm hp]
    exact (eq _ pin).trans on
  have a := tr 5 (by decide) on5
  have b := tr 10 (by decide) on10
  have valid : t<10+D.size := by
    by_contra! hv
    have hz := RawArm18213.val_ge (C:=D) (x:=List.ofFn (compressedSingle 5)) List.length_ofFn hv
    change wval D (compressedSingle 5) t=false at hz
    rw [a] at hz
    contradiction
  refine ⟨D,drop_mono v Q qa,?_,?_,t,valid,a,b⟩
  · change (dropPin v Q).size≤19
    rw [drop_size]
    omega
  · intro x
    change (dropPin v Q).eval (List.ofFn x) = _
    rw [drop_eval, qo _ (Fin.insertNth_apply_same ..)]
    exact congrFun opt.2.1 _

end Extremal17631
