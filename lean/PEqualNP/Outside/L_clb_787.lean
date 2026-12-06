import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_787_aux

open PEqualNP.CircuitLowerBounds

def edgeIdx (i j : ℕ) : ℕ := j * (j - 1) / 2 + i

lemma two_mul_div_two_mul_pred (k : ℕ) : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd

lemma edgeIdx_lt {n i j : ℕ} (hij : i < j) (hjn : j < n) : edgeIdx i j < n.choose 2 := by
  unfold edgeIdx
  rw [Nat.choose_two_right]
  have h1 := two_mul_div_two_mul_pred j
  have h2 := two_mul_div_two_mul_pred n
  have h3 : j * (j - 1) + 2 * i < j * (j + 1) := by
    cases j with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel]
      nlinarith
  have h4 : j * (j + 1) ≤ n * (n - 1) := by
    have hj1 : j + 1 ≤ n := hjn
    have hj2 : j ≤ n - 1 := by omega
    have := Nat.mul_le_mul hj1 hj2
    linarith [this]
  omega

lemma edgeIdx_inj {i1 j1 i2 j2 : ℕ} (h1 : i1 < j1) (h2 : i2 < j2)
    (heq : edgeIdx i1 j1 = edgeIdx i2 j2) : i1 = i2 ∧ j1 = j2 := by
  unfold edgeIdx at heq
  have hlt : ∀ a b c d, a < b → c < d → b < d → b * (b - 1) / 2 + a < d * (d - 1) / 2 + c := by
    intro a b c d hab hcd hbd
    have hb := two_mul_div_two_mul_pred b
    have hd := two_mul_div_two_mul_pred d
    have hstep1 : b * (b - 1) + 2 * a < b * (b + 1) := by
      cases b with
      | zero => omega
      | succ m => simp only [Nat.add_sub_cancel]; nlinarith
    have hstep2 : b * (b + 1) ≤ d * (d - 1) := by
      have h1' : b + 1 ≤ d := hbd
      have h2' : b ≤ d - 1 := by omega
      have := Nat.mul_le_mul h1' h2'
      linarith [this]
    omega
  by_cases hj : j1 < j2
  · have := hlt i1 j1 i2 j2 h1 h2 hj; omega
  · by_cases hj' : j2 < j1
    · have := hlt i2 j2 i1 j1 h2 h1 hj'; omega
    · have hjeq : j1 = j2 := by omega
      subst hjeq
      exact ⟨by omega, rfl⟩

lemma choose_two_mul_six_sub_two (n : ℕ) (_hn : 3 ≤ n) :
    n.choose 2 * (6 * (n - 2)) = 3 * (n * (n - 1) * (n - 2)) := by
  rw [Nat.choose_two_right]
  have h := two_mul_div_two_mul_pred n
  have h1 : n * (n - 1) / 2 * (6 * (n - 2)) = (2 * (n * (n - 1) / 2)) * (3 * (n - 2)) := by ring
  rw [h1, h]
  ring

lemma ineq_case1 (d : ℕ) (hd : 1 ≤ d) : 3 * d * 2 ^ (d - 1) ≤ 4 * 3 ^ (d - 1) := by
  have aux : ∀ m, 3 * (m + 1) * 2 ^ m ≤ 4 * 3 ^ m := by
    intro m
    induction m with
    | zero => decide
    | succ r ih =>
      by_cases hr : r = 0
      · subst hr; decide
      · have h1 : 6 * (r + 2) ≤ 9 * (r + 1) := by omega
        calc 3 * (r + 1 + 1) * 2 ^ (r + 1)
            = 6 * (r + 2) * 2 ^ r := by ring
          _ ≤ 9 * (r + 1) * 2 ^ r := Nat.mul_le_mul_right _ h1
          _ = 3 * (3 * (r + 1) * 2 ^ r) := by ring
          _ ≤ 3 * (4 * 3 ^ r) := Nat.mul_le_mul_left 3 ih
          _ = 4 * 3 ^ (r + 1) := by ring
  have := aux (d - 1)
  have hd1 : d - 1 + 1 = d := by omega
  rwa [hd1] at this

lemma ineq_case2 (k : ℕ) (hk : 7 ≤ k) :
    6 * k * (k + 3) * 5 ^ (k - 3) ≤ 53 * 9 ^ (k - 3) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hsub : m + 1 - 3 = (m - 3) + 1 := by omega
    rw [hsub, pow_succ, pow_succ]
    have hstep : 5 * (m + 1) * (m + 4) ≤ 9 * m * (m + 3) := by nlinarith
    calc 6 * (m + 1) * (m + 1 + 3) * (5 ^ (m - 3) * 5)
        = (5 * (m + 1) * (m + 4)) * (6 * 5 ^ (m - 3)) := by ring
      _ ≤ (9 * m * (m + 3)) * (6 * 5 ^ (m - 3)) := Nat.mul_le_mul_right _ hstep
      _ = 9 * (6 * m * (m + 3) * 5 ^ (m - 3)) := by ring
      _ ≤ 9 * (53 * 9 ^ (m - 3)) := Nat.mul_le_mul_left 9 ih
      _ = 53 * (9 ^ (m - 3) * 9) := by ring

lemma ineq_case3 (d : ℕ) (hd : 11 ≤ d) :
    6 * d * d * 2 ^ (d - 1) ≤ 53 * 3 ^ (d - 1) := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hsub : m + 1 - 1 = (m - 1) + 1 := by omega
    rw [hsub, pow_succ, pow_succ]
    have hstep : 2 * (m + 1) * (m + 1) ≤ 3 * m * m := by nlinarith
    calc 6 * (m + 1) * (m + 1) * (2 ^ (m - 1) * 2)
        = (2 * (m + 1) * (m + 1)) * (6 * 2 ^ (m - 1)) := by ring
      _ ≤ (3 * m * m) * (6 * 2 ^ (m - 1)) := Nat.mul_le_mul_right _ hstep
      _ = 3 * (6 * m * m * 2 ^ (m - 1)) := by ring
      _ ≤ 3 * (53 * 3 ^ (m - 1)) := Nat.mul_le_mul_left 3 ih
      _ = 53 * (3 ^ (m - 1) * 3) := by ring

lemma key_bound_either (k d : ℕ) (hk : 1 ≤ k) (hd : 1 ≤ d) :
    6 * k * d * 2 ^ (d - 1) ≤ 53 * 3 ^ (d - 1) ∨
    6 * k * d * 5 ^ (k - 3) ≤ 53 * 9 ^ (k - 3) := by
  by_cases hk6 : k ≤ 6
  · left
    have h1 := ineq_case1 d hd
    calc 6 * k * d * 2 ^ (d - 1)
        = 2 * k * (3 * d * 2 ^ (d - 1)) := by ring
      _ ≤ 2 * k * (4 * 3 ^ (d - 1)) := Nat.mul_le_mul_left _ h1
      _ = 8 * k * 3 ^ (d - 1) := by ring
      _ ≤ 53 * 3 ^ (d - 1) := Nat.mul_le_mul_right _ (by omega)
  · by_cases hdk : d ≤ k + 3
    · right
      have h2 := ineq_case2 k (by omega)
      calc 6 * k * d * 5 ^ (k - 3)
          ≤ 6 * k * (k + 3) * 5 ^ (k - 3) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hdk)
        _ ≤ 53 * 9 ^ (k - 3) := h2
    · left
      have hd11 : 11 ≤ d := by omega
      have hkd : k ≤ d := by omega
      have h3 := ineq_case3 d hd11
      calc 6 * k * d * 2 ^ (d - 1)
          ≤ 6 * d * d * 2 ^ (d - 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 hkd))
        _ ≤ 53 * 3 ^ (d - 1) := h3

def runWires (gs : List Gate) (init : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) init

def runDepths (gs : List Gate) (init : List ℕ) : List ℕ :=
  gs.foldl (fun d g => d ++ [(g.inputs.map fun i => d.getD i 0).foldr max 0 + 1]) init

lemma runWires_len (gs : List Gate) (init : List Bool) :
    (runWires gs init).length = init.length + gs.length := by
  induction gs generalizing init with
  | nil => simp [runWires]
  | cons g rest ih =>
    simp only [runWires, List.foldl_cons] at ih ⊢
    rw [ih, List.length_append, List.length_singleton, List.length_cons]
    omega

lemma runWires_prefix (gs : List Gate) (init : List Bool) (w : ℕ) (hw : w < init.length) :
    (runWires gs init).getD w false = init.getD w false := by
  induction gs generalizing init with
  | nil => rfl
  | cons g rest ih =>
    simp only [runWires, List.foldl_cons] at ih ⊢
    rw [ih _ (by simp; omega)]
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hw,
      List.getD_eq_getElem _ _ hw]

lemma runDepths_len (gs : List Gate) (init : List ℕ) :
    (runDepths gs init).length = init.length + gs.length := by
  induction gs generalizing init with
  | nil => simp [runDepths]
  | cons g rest ih =>
    simp only [runDepths, List.foldl_cons] at ih ⊢
    rw [ih, List.length_append, List.length_singleton, List.length_cons]
    omega

lemma runDepths_prefix (gs : List Gate) (init : List ℕ) (w : ℕ) (hw : w < init.length) :
    (runDepths gs init).getD w 0 = init.getD w 0 := by
  induction gs generalizing init with
  | nil => rfl
  | cons g rest ih =>
    simp only [runDepths, List.foldl_cons] at ih ⊢
    rw [ih _ (by simp; omega)]
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hw,
      List.getD_eq_getElem _ _ hw]

lemma wireVal_input (C : Circuit) (x : List Bool) (w : ℕ) (hw : w < x.length) :
    (C.wires x).getD w false = x.getD w false :=
  runWires_prefix C.gates x w hw

lemma wireVal_gate (C : Circuit) (x : List Bool) (j : ℕ) (hj : j < C.gates.length) :
    (C.wires x).getD (x.length + j) false =
      (C.gates[j]).op.eval
        ((C.gates[j]).inputs.map fun w =>
          if w < x.length + j then (C.wires x).getD w false else false) := by
  have hsplit : C.gates = C.gates.take j ++ C.gates[j] :: C.gates.drop (j + 1) := by
    have h1 := (List.take_append_drop j C.gates).symm
    rw [List.drop_eq_getElem_cons hj] at h1
    exact h1
  have hpref_len : (runWires (C.gates.take j) x).length = x.length + j := by
    rw [runWires_len, List.length_take, Nat.min_eq_left (le_of_lt hj)]
  have hstep : C.wires x =
      runWires (C.gates.drop (j + 1))
        (runWires (C.gates.take j) x ++
          [(C.gates[j]).op.eval ((C.gates[j]).inputs.map fun w =>
            (runWires (C.gates.take j) x).getD w false)]) := by
    change runWires C.gates x = _
    conv_lhs => rw [hsplit]
    simp only [runWires, List.foldl_append, List.foldl_cons]
  have hpref_eq : ∀ w < x.length + j,
      (C.wires x).getD w false = (runWires (C.gates.take j) x).getD w false := by
    intro w hw
    rw [hstep, runWires_prefix _ _ w (by rw [List.length_append, hpref_len]; omega)]
    rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hpref_len]; omega),
      List.getElem_append_left (by omega), List.getD_eq_getElem _ _ (by omega)]
  have hval : (C.wires x).getD (x.length + j) false =
      (C.gates[j]).op.eval ((C.gates[j]).inputs.map fun w =>
        (runWires (C.gates.take j) x).getD w false) := by
    rw [hstep, runWires_prefix _ _ (x.length + j) (by rw [List.length_append, List.length_singleton, hpref_len]; omega)]
    rw [List.getD_eq_getElem _ _ (by rw [List.length_append, List.length_singleton, hpref_len]; omega),
      List.getElem_append_right (by omega)]
    simp [hpref_len]
  rw [hval]
  congr 1
  apply List.map_congr_left
  intro w _
  by_cases hw : w < x.length + j
  · simp only [hw, ↓reduceIte, hpref_eq w hw]
  · simp only [hw, ↓reduceIte]
    exact List.getD_eq_default _ _ (by omega)

lemma wireDepth_input (C : Circuit) (m w : ℕ) (hw : w < m) :
    (C.depths m).getD w 0 = 0 := by
  change (runDepths C.gates (List.replicate m 0)).getD w 0 = 0
  rw [runDepths_prefix _ _ w (by simp; omega)]
  rw [List.getD_eq_getElem _ _ (by simp; omega)]
  simp

lemma wireDepth_gate (C : Circuit) (m j : ℕ) (hj : j < C.gates.length) :
    (C.depths m).getD (m + j) 0 =
      ((C.gates[j]).inputs.map fun w =>
        if w < m + j then (C.depths m).getD w 0 else 0).foldr max 0 + 1 := by
  have hsplit : C.gates = C.gates.take j ++ C.gates[j] :: C.gates.drop (j + 1) := by
    have h1 := (List.take_append_drop j C.gates).symm
    rw [List.drop_eq_getElem_cons hj] at h1
    exact h1
  have hpref_len : (runDepths (C.gates.take j) (List.replicate m 0)).length = m + j := by
    rw [runDepths_len, List.length_replicate, List.length_take, Nat.min_eq_left (le_of_lt hj)]
  have hstep : C.depths m =
      runDepths (C.gates.drop (j + 1))
        (runDepths (C.gates.take j) (List.replicate m 0) ++
          [((C.gates[j]).inputs.map fun w =>
            (runDepths (C.gates.take j) (List.replicate m 0)).getD w 0).foldr max 0 + 1]) := by
    change runDepths C.gates (List.replicate m 0) = _
    conv_lhs => rw [hsplit]
    simp only [runDepths, List.foldl_append, List.foldl_cons]
  have hpref_eq : ∀ w < m + j,
      (C.depths m).getD w 0 = (runDepths (C.gates.take j) (List.replicate m 0)).getD w 0 := by
    intro w hw
    rw [hstep, runDepths_prefix _ _ w (by rw [List.length_append, hpref_len]; omega)]
    rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hpref_len]; omega),
      List.getElem_append_left (by omega), List.getD_eq_getElem _ _ (by omega)]
  have hval : (C.depths m).getD (m + j) 0 =
      ((C.gates[j]).inputs.map fun w =>
        (runDepths (C.gates.take j) (List.replicate m 0)).getD w 0).foldr max 0 + 1 := by
    rw [hstep, runDepths_prefix _ _ (m + j) (by rw [List.length_append, List.length_singleton, hpref_len]; omega)]
    rw [List.getD_eq_getElem _ _ (by rw [List.length_append, List.length_singleton, hpref_len]; omega),
      List.getElem_append_right (by omega)]
    simp [hpref_len]
  rw [hval]
  congr 2
  apply List.map_congr_left
  intro w _
  by_cases hw : w < m + j
  · simp only [hw, ↓reduceIte, hpref_eq w hw]
  · simp only [hw, ↓reduceIte]
    exact List.getD_eq_default _ _ (by omega)

lemma foldr_max_ge_mem (l : List ℕ) (a : ℕ) (ha : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 ha with rfl | hm
    · exact le_max_left _ _
    · exact le_trans (ih hm) (le_max_right _ _)

lemma wireDepth_gate_pos (C : Circuit) (m j : ℕ) (hj : j < C.gates.length) :
    1 ≤ (C.depths m).getD (m + j) 0 := by
  rw [wireDepth_gate C m j hj]; omega

lemma wireDepth_lt_of_mem (C : Circuit) (m j w : ℕ) (hj : j < C.gates.length)
    (hmem : w ∈ (C.gates[j]).inputs) (hw : w < m + j) :
    (C.depths m).getD w 0 + 1 ≤ (C.depths m).getD (m + j) 0 := by
  rw [wireDepth_gate C m j hj]
  have hmem' : (C.depths m).getD w 0 ∈
      (C.gates[j]).inputs.map fun u => if u < m + j then (C.depths m).getD u 0 else 0 := by
    refine List.mem_map.2 ⟨w, hmem, ?_⟩
    simp only [hw, ↓reduceIte]
  have := foldr_max_ge_mem _ _ hmem'
  omega

lemma wireVal_and_iff (C : Circuit) (x : List Bool) (j : ℕ) (hj : j < C.gates.length)
    (hop : (C.gates[j]).op = GateOp.and) :
    (C.wires x).getD (x.length + j) false = true ↔
      ∀ w ∈ (C.gates[j]).inputs, w < x.length + j ∧ (C.wires x).getD w false = true := by
  rw [wireVal_gate C x j hj, hop]
  simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]
  constructor
  · intro h w hw
    have h1 := h _ ⟨w, hw, rfl⟩
    by_cases hlt : w < x.length + j
    · simp only [hlt, ↓reduceIte] at h1; exact ⟨hlt, h1⟩
    · simp only [hlt, ↓reduceIte] at h1; cases h1
  · rintro h b ⟨w, hw, rfl⟩
    obtain ⟨hlt, hv⟩ := h w hw
    simp only [hlt, ↓reduceIte, hv]

lemma wireVal_or_iff (C : Circuit) (x : List Bool) (j : ℕ) (hj : j < C.gates.length)
    (hop : (C.gates[j]).op = GateOp.or) :
    (C.wires x).getD (x.length + j) false = true ↔
      ∃ w ∈ (C.gates[j]).inputs, w < x.length + j ∧ (C.wires x).getD w false = true := by
  rw [wireVal_gate C x j hj, hop]
  simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]
  constructor
  · rintro ⟨b, ⟨w, hw, rfl⟩, hb⟩
    by_cases hlt : w < x.length + j
    · simp only [hlt, ↓reduceIte] at hb; exact ⟨w, hw, hlt, hb⟩
    · simp only [hlt, ↓reduceIte] at hb; cases hb
  · rintro ⟨w, hw, hlt, hv⟩
    exact ⟨true, ⟨w, hw, by simp only [hlt, ↓reduceIte, hv]⟩, rfl⟩

def EFin (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1.val < p.2.val

def ordEdge {n : ℕ} (u v : Fin n) : Fin n × Fin n :=
  if u.val < v.val then (u, v) else (v, u)

lemma ordEdge_mem {n : ℕ} {u v : Fin n} (huv : u ≠ v) : ordEdge u v ∈ EFin n := by
  simp only [EFin, Finset.mem_filter, Finset.mem_univ, true_and, ordEdge]
  by_cases h : u.val < v.val
  · simp [h]
  · simp only [h, ↓reduceIte]
    have hne : u.val ≠ v.val := fun heq => huv (Fin.ext heq)
    omega

lemma ordEdge_symm {n : ℕ} (u v : Fin n) : ordEdge u v = ordEdge v u := by
  simp only [ordEdge]
  by_cases h1 : u.val < v.val
  · have h2 : ¬ v.val < u.val := by omega
    simp [h1, h2]
  · by_cases h2 : v.val < u.val
    · simp [h1, h2]
    · have heq : u = v := Fin.ext (by omega)
      subst heq; simp

def mkVec (n : ℕ) (adj : Fin n → Fin n → Bool) : List Bool :=
  List.ofFn fun k : Fin (n.choose 2) =>
    decide (∃ p ∈ EFin n, edgeIdx p.1.val p.2.val = k.val ∧ adj p.1 p.2 = true)

lemma mkVec_length (n : ℕ) (adj : Fin n → Fin n → Bool) :
    (mkVec n adj).length = n.choose 2 := by
  simp [mkVec]

lemma mkVec_getD (n : ℕ) (adj : Fin n → Fin n → Bool) (i j : Fin n) (hij : i.val < j.val) :
    (mkVec n adj).getD (edgeIdx i.val j.val) false = adj i j := by
  have hlt : edgeIdx i.val j.val < n.choose 2 := edgeIdx_lt hij j.isLt
  rw [List.getD_eq_getElem _ _ (by rw [mkVec_length]; exact hlt)]
  simp only [mkVec, List.getElem_ofFn]
  cases h : adj i j
  · simp only [decide_eq_false_iff_not, not_exists, not_and]
    intro p hp heq hadj
    simp only [EFin, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨h1, h2⟩ := edgeIdx_inj hp hij heq
    have hpeq : p = (i, j) := Prod.ext (Fin.ext h1) (Fin.ext h2)
    subst hpeq
    rw [h] at hadj; cases hadj
  · simp only [decide_eq_true_eq]
    exact ⟨(i, j), Finset.mem_filter.2 ⟨Finset.mem_univ _, hij⟩, rfl, h⟩

def Triples (n : ℕ) : Finset (Fin n × Fin n × Fin n) :=
  Finset.univ.filter fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2

def inT {n : ℕ} (t : Fin n × Fin n × Fin n) (u : Fin n) : Bool :=
  decide (u = t.1 ∨ u = t.2.1 ∨ u = t.2.2)

def tLbl {n : ℕ} (t : Fin n × Fin n × Fin n) (u : Fin n) : Fin 3 :=
  if u = t.1 then 0 else if u = t.2.1 then 1 else 2

def gAdj {n : ℕ} (t : Fin n × Fin n × Fin n) (χ : Fin n → Fin 3) (u v : Fin n) : Bool :=
  if u = v then false
  else if inT t u && inT t v then true
  else if inT t u then decide (χ v = tLbl t u)
  else if inT t v then decide (χ u = tLbl t v)
  else xor (decide (χ u = 0)) (decide (χ v = 0))

lemma gAdj_symm {n : ℕ} (t : Fin n × Fin n × Fin n) (χ : Fin n → Fin 3) (u v : Fin n) :
    gAdj t χ u v = gAdj t χ v u := by
  unfold gAdj
  by_cases huv : u = v
  · subst huv; simp
  · have hvu : v ≠ u := Ne.symm huv
    simp only [huv, hvu, ↓reduceIte, Bool.and_comm]
    cases hu : inT t u <;> cases hv : inT t v <;> simp [Bool.xor_comm]

lemma gAdj_inT_both {n : ℕ} (t : Fin n × Fin n × Fin n) (χ : Fin n → Fin 3) {u v : Fin n}
    (huv : u ≠ v) (hu : inT t u = true) (hv : inT t v = true) :
    gAdj t χ u v = true := by
  simp [gAdj, huv, hu, hv]

lemma tLbl_inj {n : ℕ} {t : Fin n × Fin n × Fin n} (ht : t ∈ Triples n) {u v : Fin n}
    (hu : inT t u = true) (hv : inT t v = true) (huv : u ≠ v) :
    tLbl t u ≠ tLbl t v := by
  simp only [Triples, Finset.mem_filter, Finset.mem_univ, true_and] at ht
  simp only [inT, decide_eq_true_eq] at hu hv
  unfold tLbl
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    simp [ht.1, ht.2.1, ht.2.2, Ne.symm ht.1, Ne.symm ht.2.1, Ne.symm ht.2.2] at huv ⊢

lemma gAdj_has_triangle {n : ℕ} {t : Fin n × Fin n × Fin n} (ht : t ∈ Triples n)
    (χ : Fin n → Fin 3) :
    ∃ S : Finset (Fin n), S.card = 3 ∧ ∀ i ∈ S, ∀ j ∈ S, i.val < j.val →
      (mkVec n (gAdj t χ)).getD (edgeIdx i.val j.val) false = true := by
  simp only [Triples, Finset.mem_filter, Finset.mem_univ, true_and] at ht
  refine ⟨{t.1, t.2.1, t.2.2}, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem (by simp [ht.1, ht.2.1]),
      Finset.card_insert_of_notMem (by simp [ht.2.2]), Finset.card_singleton]
  · intro i hi j hj hij
    rw [mkVec_getD n (gAdj t χ) i j hij]
    apply gAdj_inT_both t χ (fun heq => by subst heq; omega)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      simp [inT, hi]
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      simp [inT, hj]

lemma gAdj_unique_triangle {n : ℕ} {t : Fin n × Fin n × Fin n} (ht : t ∈ Triples n)
    (χ : Fin n → Fin 3) (S : Finset (Fin n)) (hcard : S.card = 3)
    (htri : ∀ i ∈ S, ∀ j ∈ S, i.val < j.val → gAdj t χ i j = true) :
    S = {t.1, t.2.1, t.2.2} := by
  have hadj : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → gAdj t χ u v = true := by
    intro u hu v hv huv
    rcases lt_or_gt_of_ne (fun h : u.val = v.val => huv (Fin.ext h)) with hlt | hgt
    · exact htri u hu v hv hlt
    · rw [gAdj_symm]; exact htri v hv u hu hgt
  let Tset : Finset (Fin n) := {t.1, t.2.1, t.2.2}
  have hTcard : Tset.card = 3 := by
    simp only [Triples, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    simp only [Tset]
    rw [Finset.card_insert_of_notMem (by simp [ht.1, ht.2.1]),
      Finset.card_insert_of_notMem (by simp [ht.2.2]), Finset.card_singleton]
  have hmemT : ∀ u, inT t u = true ↔ u ∈ Tset := by
    intro u; simp [inT, Tset]
  have hsub : S ⊆ Tset := by
    intro v hv
    by_contra hvT
    have hv_inT : inT t v = false := by
      cases h : inT t v
      · rfl
      · exact absurd ((hmemT v).1 h) hvT
    have hrest_card : (S.erase v).card = 2 := by rw [Finset.card_erase_of_mem hv, hcard]
    obtain ⟨u, w, huw, heq_er⟩ := Finset.card_eq_two.1 hrest_card
    have huS : u ∈ S := Finset.mem_of_mem_erase (by rw [heq_er]; simp)
    have hwS : w ∈ S := Finset.mem_of_mem_erase (by rw [heq_er]; simp)
    have huv : u ≠ v := (Finset.mem_erase.1 (by rw [heq_er]; simp)).1
    have hwv : w ≠ v := (Finset.mem_erase.1 (by rw [heq_er]; simp)).1
    have h1 := hadj u huS v hv huv
    have h2 := hadj w hwS v hv hwv
    have h3 := hadj u huS w hwS huw
    cases huT : inT t u <;> cases hwT : inT t w
    · simp only [gAdj, huv, hwv, huw, huT, hwT, hv_inT, ↓reduceIte, Bool.and_false,
        Bool.false_eq_true] at h1 h2 h3
      by_cases cu : χ u = 0 <;> by_cases cv : χ v = 0 <;> by_cases cw : χ w = 0 <;>
        simp [cu, cv, cw] at h1 h2 h3
    · simp only [gAdj, huv, hwv, huw, huT, hwT, hv_inT, ↓reduceIte, Bool.and_false,
        Bool.false_and, Bool.false_eq_true, decide_eq_true_eq] at h1 h2 h3
      rw [h2, h3] at h1
      simp at h1
    · simp only [gAdj, huv, hwv, huw, huT, hwT, hv_inT, ↓reduceIte, Bool.and_false,
        Bool.false_eq_true, decide_eq_true_eq] at h1 h2 h3
      rw [h1, h3] at h2
      simp at h2
    · simp only [gAdj, huv, hwv, huT, hwT, hv_inT, ↓reduceIte, Bool.and_false,
        Bool.false_eq_true, decide_eq_true_eq] at h1 h2
      have hne := tLbl_inj ht huT hwT huw
      exact hne (h1.symm.trans h2)
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact le_of_eq hTcard)

def gAdjDel {n : ℕ} (t : Fin n × Fin n × Fin n) (χ : Fin n → Fin 3)
    (e : Fin n × Fin n) (u v : Fin n) : Bool :=
  if ordEdge u v = e then false else gAdj t χ u v

lemma gAdjDel_no_triangle {n : ℕ} {t : Fin n × Fin n × Fin n} (ht : t ∈ Triples n)
    (χ : Fin n → Fin 3) {e : Fin n × Fin n} (he : e ∈ EFin n)
    (heT : inT t e.1 = true ∧ inT t e.2 = true) :
    ¬ ∃ S : Finset (Fin n), S.card = 3 ∧ ∀ i ∈ S, ∀ j ∈ S, i.val < j.val →
      (mkVec n (gAdjDel t χ e)).getD (edgeIdx i.val j.val) false = true := by
  rintro ⟨S, hcard, htri⟩
  have htri' : ∀ i ∈ S, ∀ j ∈ S, i.val < j.val → gAdj t χ i j = true := by
    intro i hi j hj hij
    have h1 := htri i hi j hj hij
    rw [mkVec_getD n (gAdjDel t χ e) i j hij] at h1
    unfold gAdjDel at h1
    split_ifs at h1
    exact h1
  have hSeq := gAdj_unique_triangle ht χ S hcard htri'
  simp only [EFin, Finset.mem_filter, Finset.mem_univ, true_and] at he
  have h1 : e.1 ∈ S := by
    rw [hSeq]; simp only [inT, decide_eq_true_eq] at heT; simp [heT.1]
  have h2 : e.2 ∈ S := by
    rw [hSeq]; simp only [inT, decide_eq_true_eq] at heT; simp [heT.2]
  have hbad := htri e.1 h1 e.2 h2 he
  rw [mkVec_getD n (gAdjDel t χ e) e.1 e.2 he] at hbad
  simp [gAdjDel, ordEdge, he] at hbad

lemma card_triples (n : ℕ) : (Triples n).card = n * (n - 1) * (n - 2) := by
  have h1 : Triples n = (Finset.univ : Finset (Fin n)).biUnion fun a =>
      ((Finset.univ : Finset (Fin n)).erase a).biUnion fun b =>
        (((Finset.univ : Finset (Fin n)).erase a).erase b).image fun c => (a, b, c) := by
    ext ⟨a, b, c⟩
    simp only [Triples, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_biUnion,
      Finset.mem_erase, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨hab, hac, hbc⟩
      exact ⟨a, b, hab.symm, c, ⟨hbc.symm, hac.symm⟩, rfl, rfl, rfl⟩
    · rintro ⟨a', b', hba, c', ⟨hcb, hca⟩, rfl, rfl, rfl⟩
      exact ⟨hba.symm, hca.symm, hcb.symm⟩
  rw [h1, Finset.card_biUnion]
  · calc ∑ a : Fin n, (((Finset.univ : Finset (Fin n)).erase a).biUnion fun b =>
            (((Finset.univ : Finset (Fin n)).erase a).erase b).image fun c => (a, b, c)).card
        = ∑ a : Fin n, ∑ b ∈ (Finset.univ : Finset (Fin n)).erase a,
            ((((Finset.univ : Finset (Fin n)).erase a).erase b).image fun c => (a, b, c)).card := by
          apply Finset.sum_congr rfl; intro a _
          rw [Finset.card_biUnion]
          intro b1 _ b2 _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_image] at hx1 hx2
          rcases hx1 with ⟨_, _, rfl⟩
          rcases hx2 with ⟨_, _, h⟩
          exact hne (congrArg (fun p => p.2.1) h).symm
      _ = ∑ a : Fin n, ∑ b ∈ (Finset.univ : Finset (Fin n)).erase a, (n - 2) := by
          apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro b hb
          rw [Finset.card_image_of_injective _ (fun c1 c2 h => by simpa using h)]
          rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem (Finset.mem_univ a),
            Finset.card_univ, Fintype.card_fin]
          omega
      _ = n * (n - 1) * (n - 2) := by
          simp [Finset.sum_const, Finset.card_erase_of_mem, mul_assoc]
  · intro a1 _ a2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_biUnion, Finset.mem_image] at hx1 hx2
    rcases hx1 with ⟨_, _, _, _, rfl⟩
    rcases hx2 with ⟨_, _, _, _, h⟩
    exact hne (congrArg Prod.fst h).symm

lemma card_triples_containing {n : ℕ} (u v : Fin n) (huv : u ≠ v) :
    ((Triples n).filter fun t => inT t u = true ∧ inT t v = true).card = 6 * (n - 2) := by
  let R : Finset (Fin n) := ((Finset.univ : Finset (Fin n)).erase u).erase v
  have hRcard : R.card = n - 2 := by
    have hv : v ∈ (Finset.univ : Finset (Fin n)).erase u := Finset.mem_erase.2 ⟨huv.symm, Finset.mem_univ v⟩
    rw [Finset.card_erase_of_mem hv, Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ, Fintype.card_fin]
    omega
  let s1 := R.image fun w => (u, v, w)
  let s2 := R.image fun w => (u, w, v)
  let s3 := R.image fun w => (v, u, w)
  let s4 := R.image fun w => (v, w, u)
  let s5 := R.image fun w => (w, u, v)
  let s6 := R.image fun w => (w, v, u)
  have hEq : (Triples n).filter (fun t => inT t u = true ∧ inT t v = true) =
      s1 ∪ (s2 ∪ (s3 ∪ (s4 ∪ (s5 ∪ s6)))) := by
    ext ⟨a, b, c⟩
    simp only [Triples, inT, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
      Finset.mem_union, s1, s2, s3, s4, s5, s6, R, Finset.mem_image, Finset.mem_erase, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hab, hac, hbc⟩, hu, hv⟩
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      · exact absurd rfl huv
      · left; exact ⟨c, ⟨hbc.symm, hac.symm, trivial⟩, rfl, rfl, rfl⟩
      · right; left; exact ⟨b, ⟨hbc, hab.symm, trivial⟩, rfl, rfl, rfl⟩
      · right; right; left; exact ⟨c, ⟨hac.symm, hbc.symm, trivial⟩, rfl, rfl, rfl⟩
      · exact absurd rfl huv
      · right; right; right; right; left; exact ⟨a, ⟨hac, hab, trivial⟩, rfl, rfl, rfl⟩
      · right; right; right; left; exact ⟨b, ⟨hab.symm, hbc, trivial⟩, rfl, rfl, rfl⟩
      · right; right; right; right; right; exact ⟨a, ⟨hab, hac, trivial⟩, rfl, rfl, rfl⟩
      · exact absurd rfl huv
    · rintro (⟨w, ⟨hwv, hwu, _⟩, rfl, rfl, rfl⟩ |
              ⟨w, ⟨hwv, hwu, _⟩, rfl, rfl, rfl⟩ |
              ⟨w, ⟨hwv, hwu, _⟩, rfl, rfl, rfl⟩ |
              ⟨w, ⟨hwv, hwu, _⟩, rfl, rfl, rfl⟩ |
              ⟨w, ⟨hwv, hwu, _⟩, rfl, rfl, rfl⟩ |
              ⟨w, ⟨hwv, hwu, _⟩, rfl, rfl, rfl⟩)
      · exact ⟨⟨huv, hwu.symm, hwv.symm⟩, Or.inl rfl, Or.inr (Or.inl rfl)⟩
      · exact ⟨⟨hwu.symm, huv, hwv⟩, Or.inl rfl, Or.inr (Or.inr rfl)⟩
      · exact ⟨⟨huv.symm, hwv.symm, hwu.symm⟩, Or.inr (Or.inl rfl), Or.inl rfl⟩
      · exact ⟨⟨hwv.symm, huv.symm, hwu⟩, Or.inr (Or.inr rfl), Or.inl rfl⟩
      · exact ⟨⟨hwu, hwv, huv⟩, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
      · exact ⟨⟨hwv, hwu, huv.symm⟩, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩
  have hc1 : s1.card = n - 2 := by rw [Finset.card_image_of_injective _ (fun x y h => by simpa using h), hRcard]
  have hc2 : s2.card = n - 2 := by rw [Finset.card_image_of_injective _ (fun x y h => by simpa using h), hRcard]
  have hc3 : s3.card = n - 2 := by rw [Finset.card_image_of_injective _ (fun x y h => by simpa using h), hRcard]
  have hc4 : s4.card = n - 2 := by rw [Finset.card_image_of_injective _ (fun x y h => by simpa using h), hRcard]
  have hc5 : s5.card = n - 2 := by rw [Finset.card_image_of_injective _ (fun x y h => by simpa using h), hRcard]
  have hc6 : s6.card = n - 2 := by rw [Finset.card_image_of_injective _ (fun x y h => by simpa using h), hRcard]
  have hd_u : ∀ (f g : Fin n → Fin n × Fin n × Fin n),
      (∀ w w', w ≠ v → w ≠ u → w' ≠ v → w' ≠ u → f w ≠ g w') →
      Disjoint (R.image f) (R.image g) := by
    intro f g hfg
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.1 hx1 with ⟨w, hw, rfl⟩
    rcases Finset.mem_image.1 hx2 with ⟨w', hw', h⟩
    simp only [R, Finset.mem_erase, Finset.mem_univ, and_true] at hw hw'
    exact hfg w w' hw.1 hw.2 hw'.1 hw'.2 h.symm
  have hd1 : Disjoint s1 (s2 ∪ (s3 ∪ (s4 ∪ (s5 ∪ s6)))) := by
    refine Finset.disjoint_union_right.2 ⟨hd_u _ _ fun _ _ _ _ hw'v _ h => hw'v (congrArg (fun p => p.2.1) h).symm,
      Finset.disjoint_union_right.2 ⟨hd_u _ _ fun _ _ _ _ _ _ h => huv (congrArg Prod.fst h),
      Finset.disjoint_union_right.2 ⟨hd_u _ _ fun _ _ _ _ _ _ h => huv (congrArg Prod.fst h),
      Finset.disjoint_union_right.2 ⟨hd_u _ _ fun _ _ _ _ _ hw'u h => hw'u (congrArg Prod.fst h).symm,
        hd_u _ _ fun _ _ _ _ _ hw'u h => hw'u (congrArg Prod.fst h).symm⟩⟩⟩⟩
  have hd2 : Disjoint s2 (s3 ∪ (s4 ∪ (s5 ∪ s6))) := by
    refine Finset.disjoint_union_right.2 ⟨hd_u _ _ fun _ _ _ _ _ _ h => huv (congrArg Prod.fst h),
      Finset.disjoint_union_right.2 ⟨hd_u _ _ fun _ _ _ _ _ _ h => huv (congrArg Prod.fst h),
      Finset.disjoint_union_right.2 ⟨hd_u _ _ fun _ _ _ _ _ hw'u h => hw'u (congrArg Prod.fst h).symm,
        hd_u _ _ fun _ _ _ _ _ hw'u h => hw'u (congrArg Prod.fst h).symm⟩⟩⟩
  have hd3 : Disjoint s3 (s4 ∪ (s5 ∪ s6)) := by
    refine Finset.disjoint_union_right.2 ⟨hd_u _ _ fun _ _ _ _ _ hw'u h => hw'u (congrArg (fun p => p.2.1) h).symm,
      Finset.disjoint_union_right.2 ⟨hd_u _ _ fun _ _ _ _ hw'v _ h => hw'v (congrArg Prod.fst h).symm,
        hd_u _ _ fun _ _ _ _ hw'v _ h => hw'v (congrArg Prod.fst h).symm⟩⟩
  have hd4 : Disjoint s4 (s5 ∪ s6) := by
    refine Finset.disjoint_union_right.2 ⟨hd_u _ _ fun _ _ _ _ hw'v _ h => hw'v (congrArg Prod.fst h).symm,
      hd_u _ _ fun _ _ _ _ hw'v _ h => hw'v (congrArg Prod.fst h).symm⟩
  have hd5 : Disjoint s5 s6 :=
    hd_u _ _ fun _ _ _ _ _ _ h => huv (congrArg (fun p => p.2.1) h)
  rw [hEq, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
    Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd4,
    Finset.card_union_of_disjoint hd5, hc1, hc2, hc3, hc4, hc5, hc6]
  omega

lemma card_chi_avoid_step {n : ℕ} (A : Finset (Fin n → Fin 3)) (z : Fin n) (lbl : Fin 3)
    (hinv : ∀ χ ∈ A, ∀ c : Fin 3, Function.update χ z c ∈ A) :
    (A.filter fun χ => χ z ≠ lbl).card * 3 = A.card * 2 := by
  let S1 := (A ×ˢ (Finset.univ : Finset (Fin 3))).filter fun p => p.2 ≠ lbl
  let S2 := (A.filter fun χ => χ z ≠ lbl) ×ˢ (Finset.univ : Finset (Fin 3))
  have h1 : S1.card = A.card * 2 := by
    have hsplit : S1 = A ×ˢ ((Finset.univ : Finset (Fin 3)).filter fun c => c ≠ lbl) := by
      ext ⟨χ, c⟩; simp [S1]
    rw [hsplit, Finset.card_product]
    have h2 : ((Finset.univ : Finset (Fin 3)).filter fun c => c ≠ lbl).card = 2 := by
      fin_cases lbl <;> decide
    rw [h2]
  have h2 : S2.card = (A.filter fun χ => χ z ≠ lbl).card * 3 := by
    simp [S2, Finset.card_product]
  rw [← h1, ← h2]
  apply Finset.card_bij (fun p _ => (Function.update p.1 z p.2, p.1 z))
  · intro ⟨χ, c⟩ hp
    simp only [S2, S1, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hp ⊢
    exact ⟨hinv χ hp.1 c, by simpa using hp.2⟩
  · intro ⟨χ1, c1⟩ _ ⟨χ2, c2⟩ _ heq
    simp only [Prod.mk.injEq] at heq
    have hc : c1 = c2 := by
      have := congrFun heq.1 z
      simpa using this
    subst hc
    apply Prod.ext
    · funext y
      by_cases hy : y = z
      · subst hy; exact heq.2
      · have := congrFun heq.1 y
        simpa [Function.update, hy] using this
    · rfl
  · intro ⟨χ', c'⟩ hp
    simp only [S2, S1, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hp ⊢
    refine ⟨(Function.update χ' z c', χ' z), ⟨hinv χ' hp.1 c', by simpa using hp.2⟩, ?_⟩
    apply Prod.ext
    · funext y
      by_cases hy : y = z
      · subst hy; simp
      · simp [Function.update, hy]
    · simp

lemma card_chi_avoid_set {n : ℕ} (S : Finset (Fin n)) (lbl : Fin 3) :
    ((Finset.univ : Finset (Fin n → Fin 3)).filter fun χ => ∀ z ∈ S, χ z ≠ lbl).card * 3 ^ S.card =
      2 ^ S.card * 3 ^ n := by
  induction S using Finset.induction_on with
  | empty =>
    simp [Fintype.card_fin]
  | insert z S hz ih =>
    rw [Finset.card_insert_of_notMem hz, pow_succ, pow_succ]
    let A := (Finset.univ : Finset (Fin n → Fin 3)).filter fun χ => ∀ y ∈ S, χ y ≠ lbl
    have hfilt : (Finset.univ.filter fun χ : Fin n → Fin 3 => ∀ y ∈ insert z S, χ y ≠ lbl) =
        A.filter fun χ => χ z ≠ lbl := by
      ext χ; simp [A, and_comm]
    rw [hfilt]
    have hstep := card_chi_avoid_step A z lbl (fun χ hχ c => by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hχ ⊢
      intro y hy
      have hyz : y ≠ z := fun heq => hz (heq ▸ hy)
      simpa [Function.update, hyz] using hχ y hy)
    calc (A.filter fun χ => χ z ≠ lbl).card * (3 ^ S.card * 3)
        = ((A.filter fun χ => χ z ≠ lbl).card * 3) * 3 ^ S.card := by ring
      _ = (A.card * 2) * 3 ^ S.card := by rw [hstep]
      _ = 2 * (A.card * 3 ^ S.card) := by ring
      _ = 2 * (2 ^ S.card * 3 ^ n) := by rw [ih]
      _ = 2 ^ S.card * 2 * 3 ^ n := by ring

lemma card_chi_avoid_pair_step {n : ℕ} (A : Finset (Fin n → Fin 3)) (u v : Fin n) (huv : u ≠ v)
    (hinv : ∀ χ ∈ A, ∀ c1 c2 : Fin 3, Function.update (Function.update χ u c1) v c2 ∈ A) :
    (A.filter fun χ => (χ u = 0) ↔ (χ v = 0)).card * 9 = A.card * 5 := by
  let S1 := (A ×ˢ (Finset.univ : Finset (Fin 3 × Fin 3))).filter fun p => (p.2.1 = 0) ↔ (p.2.2 = 0)
  let S2 := (A.filter fun χ => (χ u = 0) ↔ (χ v = 0)) ×ˢ (Finset.univ : Finset (Fin 3 × Fin 3))
  have h1 : S1.card = A.card * 5 := by
    have hsplit : S1 = A ×ˢ ((Finset.univ : Finset (Fin 3 × Fin 3)).filter fun c => (c.1 = 0) ↔ (c.2 = 0)) := by
      ext ⟨χ, c⟩; simp [S1]
    rw [hsplit, Finset.card_product]
    have h5 : ((Finset.univ : Finset (Fin 3 × Fin 3)).filter fun c => (c.1 = 0) ↔ (c.2 = 0)).card = 5 := by
      decide
    rw [h5]
  have h2 : S2.card = (A.filter fun χ => (χ u = 0) ↔ (χ v = 0)).card * 9 := by
    simp [S2, Finset.card_product]
  rw [← h1, ← h2]
  apply Finset.card_bij (fun p _ => (Function.update (Function.update p.1 u p.2.1) v p.2.2, (p.1 u, p.1 v)))
  · intro ⟨χ, ⟨c1, c2⟩⟩ hp
    simp only [S2, S1, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hp ⊢
    refine ⟨hinv χ hp.1 c1 c2, ?_⟩
    simpa [Function.update, huv, huv.symm] using hp.2
  · intro ⟨χ1, ⟨c1, d1⟩⟩ _ ⟨χ2, ⟨c2, d2⟩⟩ _ heq
    simp only [Prod.mk.injEq] at heq
    have hc : c1 = c2 := by
      have := congrFun heq.1 u
      simpa [Function.update, huv] using this
    have hd : d1 = d2 := by
      have := congrFun heq.1 v
      simpa [Function.update] using this
    subst hc; subst hd
    apply Prod.ext
    · funext y
      by_cases hyu : y = u
      · subst hyu; exact heq.2.1
      · by_cases hyv : y = v
        · subst hyv; exact heq.2.2
        · have := congrFun heq.1 y
          simpa [Function.update, hyu, hyv] using this
    · rfl
  · intro ⟨χ', ⟨c1, c2⟩⟩ hp
    simp only [S2, S1, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hp ⊢
    refine ⟨(Function.update (Function.update χ' u c1) v c2, (χ' u, χ' v)),
      ⟨hinv χ' hp.1 c1 c2, by simpa [Function.update, huv, huv.symm] using hp.2⟩, ?_⟩
    apply Prod.ext
    · funext y
      by_cases hyv : y = v
      · subst hyv; simp
      · by_cases hyu : y = u
        · subst hyu; simp [Function.update, huv]
        · simp [Function.update, hyu, hyv]
    · simp [Function.update, huv]

def IsMatching {n : ℕ} (M : Finset (Fin n × Fin n)) : Prop :=
  (∀ e ∈ M, e.1 ≠ e.2) ∧
  (∀ e1 ∈ M, ∀ e2 ∈ M, e1 ≠ e2 → e1.1 ≠ e2.1 ∧ e1.1 ≠ e2.2 ∧ e1.2 ≠ e2.1 ∧ e1.2 ≠ e2.2)

def mVerts {n : ℕ} (M : Finset (Fin n × Fin n)) : Finset (Fin n) :=
  M.biUnion fun e => {e.1, e.2}

lemma card_mVerts {n : ℕ} {M : Finset (Fin n × Fin n)} (hM : IsMatching M) :
    (mVerts M).card = 2 * M.card := by
  induction M using Finset.induction_on with
  | empty => simp [mVerts]
  | insert e M he ih =>
    have hM' : IsMatching M :=
      ⟨fun f hf => hM.1 f (Finset.mem_insert_of_mem hf),
       fun f1 hf1 f2 hf2 hne => hM.2 f1 (Finset.mem_insert_of_mem hf1) f2 (Finset.mem_insert_of_mem hf2) hne⟩
    have hdisj : Disjoint ({e.1, e.2} : Finset (Fin n)) (mVerts M) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
      simp only [mVerts, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hx2
      rcases hx2 with ⟨f, hf, hxf⟩
      have hne : e ≠ f := fun h => he (h ▸ hf)
      have hdj := hM.2 e (Finset.mem_insert_self ..) f (Finset.mem_insert_of_mem hf) hne
      rcases hx1 with rfl | rfl <;> rcases hxf with h | h
      · exact hdj.1 h
      · exact hdj.2.1 h
      · exact hdj.2.2.1 h
      · exact hdj.2.2.2 h
    have he2 : ({e.1, e.2} : Finset (Fin n)).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hM.1 e (Finset.mem_insert_self ..)]), Finset.card_singleton]
    rw [mVerts, Finset.biUnion_insert]
    change ({e.1, e.2} ∪ mVerts M).card = 2 * (insert e M).card
    rw [Finset.card_union_of_disjoint hdisj, he2, ih hM', Finset.card_insert_of_notMem he]
    omega

lemma card_chi_avoid_matching {n : ℕ} {M : Finset (Fin n × Fin n)} (hM : IsMatching M) :
    ((Finset.univ : Finset (Fin n → Fin 3)).filter fun χ => ∀ e ∈ M, (χ e.1 = 0) ↔ (χ e.2 = 0)).card *
        9 ^ M.card = 5 ^ M.card * 3 ^ n := by
  induction M using Finset.induction_on with
  | empty =>
    simp [Fintype.card_fin]
  | insert e M he ih =>
    have hM' : IsMatching M :=
      ⟨fun f hf => hM.1 f (Finset.mem_insert_of_mem hf),
       fun f1 hf1 f2 hf2 hne => hM.2 f1 (Finset.mem_insert_of_mem hf1) f2 (Finset.mem_insert_of_mem hf2) hne⟩
    rw [Finset.card_insert_of_notMem he, pow_succ, pow_succ]
    let A := (Finset.univ : Finset (Fin n → Fin 3)).filter fun χ => ∀ f ∈ M, (χ f.1 = 0) ↔ (χ f.2 = 0)
    have hfilt : (Finset.univ.filter fun χ : Fin n → Fin 3 => ∀ f ∈ insert e M, (χ f.1 = 0) ↔ (χ f.2 = 0)) =
        A.filter fun χ => (χ e.1 = 0) ↔ (χ e.2 = 0) := by
      ext χ; simp [A, and_comm]
    rw [hfilt]
    have hstep := card_chi_avoid_pair_step A e.1 e.2 (hM.1 e (Finset.mem_insert_self ..)) (fun χ hχ c1 c2 => by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hχ ⊢
      intro f hf
      have hne : e ≠ f := fun h => he (h ▸ hf)
      have hdj := hM.2 e (Finset.mem_insert_self ..) f (Finset.mem_insert_of_mem hf) hne
      simpa [Function.update, Ne.symm hdj.1, Ne.symm hdj.2.1, Ne.symm hdj.2.2.1, Ne.symm hdj.2.2.2] using hχ f hf)
    calc (A.filter fun χ => (χ e.1 = 0) ↔ (χ e.2 = 0)).card * (9 ^ M.card * 9)
        = ((A.filter fun χ => (χ e.1 = 0) ↔ (χ e.2 = 0)).card * 9) * 9 ^ M.card := by ring
      _ = (A.card * 5) * 9 ^ M.card := by rw [hstep]
      _ = 5 * (A.card * 9 ^ M.card) := by ring
      _ = 5 * (5 ^ M.card * 3 ^ n) := by rw [ih hM']
      _ = 5 ^ M.card * 5 * 3 ^ n := by ring

lemma exists_maximal_matching {n : ℕ} (P : Finset (Fin n × Fin n)) (hP : ∀ e ∈ P, e.1 ≠ e.2) :
    ∃ M : Finset (Fin n × Fin n), M ⊆ P ∧ IsMatching M ∧
      ∀ e ∈ P, e.1 ∈ mVerts M ∨ e.2 ∈ mVerts M := by
  induction hn : P.card using Nat.strong_induction_on generalizing P with
  | _ m ih =>
    by_cases hempty : P = ∅
    · subst hempty
      exact ⟨∅, Finset.Subset.refl _, ⟨by simp, by simp⟩, by simp⟩
    · obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.2 hempty
      let P' := P.filter fun f => f.1 ≠ e.1 ∧ f.1 ≠ e.2 ∧ f.2 ≠ e.1 ∧ f.2 ≠ e.2
      have hsub : P' ⊆ P := Finset.filter_subset _ _
      have hlt : P'.card < m := by
        rw [← hn]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨hsub, fun heq => ?_⟩
        have : e ∈ P' := heq ▸ he
        simp [P'] at this
      obtain ⟨M', hM'sub, hM'match, hM'max⟩ := ih P'.card hlt P' (fun f hf => hP f (hsub hf)) rfl
      have he_not_mem : e ∉ M' := fun h => by
        have := hM'sub h; simp [P'] at this
      refine ⟨insert e M', Finset.insert_subset he (hM'sub.trans hsub), ?_, ?_⟩
      · refine ⟨fun f hf => ?_, fun f1 hf1 f2 hf2 hne => ?_⟩
        · rcases Finset.mem_insert.1 hf with rfl | hm
          · exact hP _ he
          · exact hM'match.1 f hm
        · rcases Finset.mem_insert.1 hf1 with rfl | hm1 <;>
          rcases Finset.mem_insert.1 hf2 with rfl | hm2
          · exact absurd rfl hne
          · have hf2' := hM'sub hm2
            simp only [P', Finset.mem_filter] at hf2'
            exact ⟨hf2'.2.1.symm, hf2'.2.2.2.1.symm, hf2'.2.2.1.symm, hf2'.2.2.2.2.symm⟩
          · have hf1' := hM'sub hm1
            simp only [P', Finset.mem_filter] at hf1'
            exact ⟨hf1'.2.1, hf1'.2.2.1, hf1'.2.2.2.1, hf1'.2.2.2.2⟩
          · exact hM'match.2 f1 hm1 f2 hm2 hne
      · intro f hf
        by_cases hfP' : f ∈ P'
        · rcases hM'max f hfP' with h1 | h2
          · left; simp only [mVerts, Finset.biUnion_insert, Finset.mem_union]; right; exact h1
          · right; simp only [mVerts, Finset.biUnion_insert, Finset.mem_union]; right; exact h2
        · simp only [P', Finset.mem_filter, hf, true_and, not_and_or, not_not] at hfP'
          rcases hfP' with h1 | h2 | h3 | h4
          · left; simp [mVerts, h1]
          · left; simp [mVerts, h2]
          · right; simp [mVerts, h3]
          · right; simp [mVerts, h4]

lemma matching_disjoint_from_triple {n : ℕ} {M : Finset (Fin n × Fin n)} (hM : IsMatching M)
    (t : Fin n × Fin n × Fin n) :
    M.card - 3 ≤ (M.filter fun f => inT t f.1 = false ∧ inT t f.2 = false).card := by
  let Min := M.filter fun f => inT t f.1 = false ∧ inT t f.2 = false
  let Mhit := M.filter fun f => ¬ (inT t f.1 = false ∧ inT t f.2 = false)
  have hsum : Min.card + Mhit.card = M.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun _ _ h1 h2 => h2 h1)]
    congr 1
    ext f
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  have hhit_le : Mhit.card ≤ 3 := by
    let Tset : Finset (Fin n) := {t.1, t.2.1, t.2.2}
    have hTle : Tset.card ≤ 3 := by
      calc ({t.1, t.2.1, t.2.2} : Finset (Fin n)).card
          ≤ ({t.2.1, t.2.2} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({t.2.2} : Finset (Fin n)).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ = 3 := by simp
    let pick : Fin n × Fin n → Fin n := fun f => if inT t f.1 = true then f.1 else f.2
    have hcard_img : (Mhit.image pick).card ≤ Tset.card := by
      apply Finset.card_le_card
      intro x hx
      simp only [Finset.mem_image] at hx
      rcases hx with ⟨f, hf, rfl⟩
      simp only [Mhit, Finset.mem_filter] at hf
      simp only [pick]
      by_cases h1 : inT t f.1 = true
      · simp only [h1, ↓reduceIte]; simp only [inT, decide_eq_true_eq] at h1; simp [Tset, h1]
      · simp only [h1]
        have h1f : inT t f.1 = false := Bool.eq_false_iff.2 h1
        have h2t : inT t f.2 = true := by
          cases h2 : inT t f.2
          · exact absurd ⟨h1f, h2⟩ hf.2
          · rfl
        simp only [inT, decide_eq_true_eq] at h2t; simp [Tset, h2t]
    have hinj : Set.InjOn pick Mhit := by
      intro f1 hf1 f2 hf2 heq
      by_contra hne
      have hf1' := Finset.mem_filter.1 (Finset.mem_coe.1 hf1)
      have hf2' := Finset.mem_filter.1 (Finset.mem_coe.1 hf2)
      have hdj := hM.2 f1 hf1'.1 f2 hf2'.1 hne
      simp only [pick] at heq
      split_ifs at heq
      · exact hdj.1 heq
      · exact hdj.2.1 heq
      · exact hdj.2.2.1 heq
      · exact hdj.2.2.2 heq
    rw [Finset.card_image_of_injOn hinj] at hcard_img
    omega
  change M.card - 3 ≤ Min.card
  omega

def Omega (n : ℕ) : Finset ((Fin n × Fin n × Fin n) × (Fin n → Fin 3)) :=
  Triples n ×ˢ Finset.univ

lemma card_omega (n : ℕ) : (Omega n).card = n * (n - 1) * (n - 2) * 3 ^ n := by
  simp [Omega, Finset.card_product, card_triples, Fintype.card_fin]

lemma card_omega_pos {n : ℕ} (hn : 3 ≤ n) : 0 < (Omega n).card := by
  rw [card_omega]
  have h1 : 0 < n := by omega
  have h2 : 0 < n - 1 := by omega
  have h3 : 0 < n - 2 := by omega
  have h4 : 0 < 3 ^ n := pow_pos (by decide) n
  positivity

lemma hit_B_bound {n : ℕ} (hn : 3 ≤ n) (P : Finset (Fin n × Fin n)) (hPsub : P ⊆ EFin n) :
    n.choose 2 * ((Omega n).filter fun ω =>
      ∃ e ∈ P, inT ω.1 e.1 = true ∧ inT ω.1 e.2 = true ∧
        ∀ f ∈ P, f ≠ e → gAdj ω.1 ω.2 f.1 f.2 = false).card ≤ 53 * (Omega n).card := by
  have hPne : ∀ e ∈ P, e.1 ≠ e.2 := by
    intro e he
    have hlt := hPsub he
    simp only [EFin, Finset.mem_filter, Finset.mem_univ, true_and] at hlt
    intro h; rw [h] at hlt; omega
  obtain ⟨M, hMsub, hMmatch, hMmax⟩ := exists_maximal_matching P hPne
  set k := M.card
  by_cases hk0 : k = 0
  · have hMempty : M = ∅ := Finset.card_eq_zero.1 hk0
    have hPempty : P = ∅ := by
      ext e
      simp only [Finset.notMem_empty, iff_false]
      intro he
      rcases hMmax e he with h1 | h2
      · simp [hMempty, mVerts] at h1
      · simp [hMempty, mVerts] at h2
    simp [hPempty]
  · have hk1 : 1 ≤ k := by omega
    let U := mVerts M
    have hUcard : U.card = 2 * k := card_mVerts hMmatch
    let hitEvent (e : Fin n × Fin n) : Finset ((Fin n × Fin n × Fin n) × (Fin n → Fin 3)) :=
      (Omega n).filter fun ω => inT ω.1 e.1 = true ∧ inT ω.1 e.2 = true ∧
        ∀ f ∈ P, f ≠ e → gAdj ω.1 ω.2 f.1 f.2 = false
    let Px (x : Fin n) : Finset (Fin n × Fin n) := P.filter fun e => e.1 = x ∨ e.2 = x
    have hcov : ((Omega n).filter fun ω =>
        ∃ e ∈ P, inT ω.1 e.1 = true ∧ inT ω.1 e.2 = true ∧
          ∀ f ∈ P, f ≠ e → gAdj ω.1 ω.2 f.1 f.2 = false) ⊆
        U.biUnion fun x => (Px x).biUnion fun e => hitEvent e := by
      intro ω hω
      simp only [Finset.mem_filter] at hω
      rcases hω.2 with ⟨e, heP, h1, h2, hall⟩
      rcases hMmax e heP with hx1 | hx2
      · simp only [Finset.mem_biUnion]
        exact ⟨e.1, hx1, e, Finset.mem_filter.2 ⟨heP, Or.inl rfl⟩, Finset.mem_filter.2 ⟨hω.1, h1, h2, hall⟩⟩
      · simp only [Finset.mem_biUnion]
        exact ⟨e.2, hx2, e, Finset.mem_filter.2 ⟨heP, Or.inr rfl⟩, Finset.mem_filter.2 ⟨hω.1, h1, h2, hall⟩⟩
    have hsum_le : ((Omega n).filter fun ω =>
        ∃ e ∈ P, inT ω.1 e.1 = true ∧ inT ω.1 e.2 = true ∧
          ∀ f ∈ P, f ≠ e → gAdj ω.1 ω.2 f.1 f.2 = false).card ≤
        ∑ x ∈ U, ∑ e ∈ Px x, (hitEvent e).card := by
      calc _ ≤ (U.biUnion fun x => (Px x).biUnion fun e => hitEvent e).card := Finset.card_le_card hcov
        _ ≤ ∑ x ∈ U, ((Px x).biUnion fun e => hitEvent e).card := Finset.card_biUnion_le
        _ ≤ ∑ x ∈ U, ∑ e ∈ Px x, (hitEvent e).card :=
          Finset.sum_le_sum fun x _ => Finset.card_biUnion_le
    have hper_x : ∀ x ∈ U, 2 * k * (n.choose 2 * ∑ e ∈ Px x, (hitEvent e).card) ≤ 53 * (Omega n).card := by
      intro x hxU
      set d := (Px x).card
      have hd1 : 1 ≤ d := by
        simp only [U, mVerts, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hxU
        rcases hxU with ⟨f, hfM, hxf⟩
        have hfPx : f ∈ Px x := by
          simp only [Px, Finset.mem_filter]
          exact ⟨hMsub hfM, by rcases hxf with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]⟩
        exact Finset.card_pos.2 ⟨f, hfPx⟩
      have hbound_e : ∀ e ∈ Px x,
          (hitEvent e).card * 3 ^ (d - 1) ≤ 6 * (n - 2) * (2 ^ (d - 1) * 3 ^ n) ∧
          (hitEvent e).card * 9 ^ (k - 3) ≤ 6 * (n - 2) * (5 ^ (k - 3) * 3 ^ n) := by
        intro e hePx
        have heP : e ∈ P := (Finset.mem_filter.1 hePx).1
        have hx_in_e : e.1 = x ∨ e.2 = x := (Finset.mem_filter.1 hePx).2
        let Te := (Triples n).filter fun t => inT t e.1 = true ∧ inT t e.2 = true
        have hTe_card : Te.card = 6 * (n - 2) := card_triples_containing e.1 e.2 (hPne e heP)
        let Cset (t : Fin n × Fin n × Fin n) : Finset (Fin n → Fin 3) :=
          Finset.univ.filter fun χ => ∀ f ∈ P, f ≠ e → gAdj t χ f.1 f.2 = false
        have hhit_card : (hitEvent e).card = ∑ t ∈ Te, (Cset t).card := by
          have hbij : hitEvent e = Te.biUnion fun t => (Cset t).image fun χ => (t, χ) := by
            ext ⟨t, χ⟩
            simp [hitEvent, Omega, Te, Cset, and_assoc, and_left_comm]
          rw [hbij, Finset.card_biUnion]
          · apply Finset.sum_congr rfl; intro t _
            rw [Finset.card_image_of_injective _ (fun χ1 χ2 h => by simpa using h)]
          · intro t1 _ t2 _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro p hp1 hp2
            simp only [Finset.mem_image] at hp1 hp2
            rcases hp1 with ⟨_, _, rfl⟩
            rcases hp2 with ⟨_, _, h⟩
            exact hne (congrArg Prod.fst h).symm
        have hstar : ∀ t ∈ Te, (Cset t).card * 3 ^ (d - 1) ≤ 2 ^ (d - 1) * 3 ^ n := by
          intro t ht
          simp only [Te, Finset.mem_filter] at ht
          have hxt : inT t x = true := by rcases hx_in_e with rfl | rfl <;> [exact ht.2.1; exact ht.2.2]
          by_cases hbad : ∃ f ∈ Px x, f ≠ e ∧ inT t f.1 = true ∧ inT t f.2 = true
          · rcases hbad with ⟨f, hfPx, hfne, hf1, hf2⟩
            have hCempty : Cset t = ∅ := by
              ext χ
              simp only [Cset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
              intro hall
              have hfP := (Finset.mem_filter.1 hfPx).1
              have htrue := gAdj_inT_both t χ (hPne f hfP) hf1 hf2
              have hfalse := hall f hfP hfne
              rw [htrue] at hfalse; cases hfalse
            simp [hCempty]
          · push Not at hbad
            let other : Fin n × Fin n → Fin n := fun f => if f.1 = x then f.2 else f.1
            let Sx : Finset (Fin n) := ((Px x).erase e).image other
            have hSx_card : Sx.card = d - 1 := by
              have hinj : Set.InjOn other ((Px x).erase e) := by
                intro f1 hf1 f2 hf2 heq
                have h1P := (Finset.mem_filter.1 (Finset.mem_of_mem_erase hf1)).1
                have h2P := (Finset.mem_filter.1 (Finset.mem_of_mem_erase hf2)).1
                have h1x := (Finset.mem_filter.1 (Finset.mem_of_mem_erase hf1)).2
                have h2x := (Finset.mem_filter.1 (Finset.mem_of_mem_erase hf2)).2
                have h1lt := (Finset.mem_filter.1 (hPsub h1P)).2
                have h2lt := (Finset.mem_filter.1 (hPsub h2P)).2
                simp only [other] at heq
                rcases h1x with h1a | h1b <;> rcases h2x with h2a | h2b
                · simp only [h1a, h2a, ↓reduceIte] at heq
                  exact Prod.ext (h1a.trans h2a.symm) heq
                · have h2ne : f2.1 ≠ x := fun h => by rw [h, h2b] at h2lt; omega
                  simp only [h1a, h2ne, ↓reduceIte] at heq
                  omega
                · have h1ne : f1.1 ≠ x := fun h => by rw [h, h1b] at h1lt; omega
                  simp only [h1ne, h2a, ↓reduceIte] at heq
                  omega
                · have h1ne : f1.1 ≠ x := fun h => by rw [h, h1b] at h1lt; omega
                  have h2ne : f2.1 ≠ x := fun h => by rw [h, h2b] at h2lt; omega
                  simp only [h1ne, h2ne, ↓reduceIte] at heq
                  exact Prod.ext heq (h1b.trans h2b.symm)
              rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem hePx]
            have hCsub : Cset t ⊆ (Finset.univ : Finset (Fin n → Fin 3)).filter fun χ => ∀ z ∈ Sx, χ z ≠ tLbl t x := by
              intro χ hχ
              simp only [Cset, Finset.mem_filter, Finset.mem_univ, true_and] at hχ ⊢
              intro z hz
              simp only [Sx, Finset.mem_image, Finset.mem_erase] at hz
              rcases hz with ⟨f, ⟨hfne, hfPx⟩, rfl⟩
              have hfP := (Finset.mem_filter.1 hfPx).1
              have hfx := (Finset.mem_filter.1 hfPx).2
              have hfalse := hχ f hfP hfne
              rcases hfx with hf1 | hf2
              · have hot : other f = f.2 := by simp [other, hf1]
                rw [hot]
                have hf2not : inT t f.2 = false := by
                  cases h2 : inT t f.2
                  · rfl
                  · exact absurd h2 (hbad f hfPx hfne (hf1 ▸ hxt))
                have hne : x ≠ f.2 := hf1 ▸ hPne f hfP
                simp only [gAdj, hf1, hne, ↓reduceIte, hxt, hf2not, Bool.and_false] at hfalse
                simpa using hfalse
              · have hne : f.1 ≠ x := hf2 ▸ hPne f hfP
                have hot : other f = f.1 := by simp [other, hne]
                rw [hot]
                have hf1not : inT t f.1 = false := by
                  cases h1 : inT t f.1
                  · rfl
                  · exact absurd (hf2 ▸ hxt) (hbad f hfPx hfne h1)
                simp only [gAdj, hf2, hne, ↓reduceIte, hxt, hf1not, Bool.false_and] at hfalse
                simpa using hfalse
            have hcard_le := Finset.card_le_card hCsub
            have havoid := card_chi_avoid_set Sx (tLbl t x)
            rw [hSx_card] at havoid
            calc (Cset t).card * 3 ^ (d - 1)
                ≤ ((Finset.univ : Finset (Fin n → Fin 3)).filter fun χ => ∀ z ∈ Sx, χ z ≠ tLbl t x).card * 3 ^ (d - 1) :=
                  Nat.mul_le_mul_right _ hcard_le
              _ = 2 ^ (d - 1) * 3 ^ n := havoid
        have hmatch : ∀ t ∈ Te, (Cset t).card * 9 ^ (k - 3) ≤ 5 ^ (k - 3) * 3 ^ n := by
          intro t ht
          let Min := M.filter fun f => inT t f.1 = false ∧ inT t f.2 = false
          have hMin_match : IsMatching Min :=
            ⟨fun f hf => hMmatch.1 f (Finset.mem_filter.1 hf).1,
             fun f1 hf1 f2 hf2 hne => hMmatch.2 f1 (Finset.mem_filter.1 hf1).1 f2 (Finset.mem_filter.1 hf2).1 hne⟩
          have hMin_card : k - 3 ≤ Min.card := matching_disjoint_from_triple hMmatch t
          have hCsub : Cset t ⊆ (Finset.univ : Finset (Fin n → Fin 3)).filter fun χ =>
              ∀ f ∈ Min, (χ f.1 = 0) ↔ (χ f.2 = 0) := by
            intro χ hχ
            simp only [Cset, Finset.mem_filter, Finset.mem_univ, true_and] at hχ ⊢
            intro f hf
            have hfM := (Finset.mem_filter.1 hf).1
            have hf1 := (Finset.mem_filter.1 hf).2.1
            have hf2 := (Finset.mem_filter.1 hf).2.2
            have hfne : f ≠ e := by
              intro heq; subst heq
              have hte := (Finset.mem_filter.1 ht).2.1
              rw [hte] at hf1; cases hf1
            have hfalse := hχ f (hMsub hfM) hfne
            have hne := hMmatch.1 f hfM
            simp only [gAdj, hne, ↓reduceIte, hf1, hf2, Bool.and_false] at hfalse
            cases h1 : decide (χ f.1 = 0) <;> cases h2 : decide (χ f.2 = 0) <;> simp [h1, h2] at hfalse
            · simp only [decide_eq_false_iff_not] at h1 h2; exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
            · simp only [decide_eq_true_eq] at h1 h2; exact ⟨fun _ => h2, fun _ => h1⟩
          have hcard_le := Finset.card_le_card hCsub
          have havoid := card_chi_avoid_matching hMin_match
          have hmono : (Cset t).card * 9 ^ (k - 3) * 9 ^ (Min.card - (k - 3)) ≤
              5 ^ (k - 3) * 3 ^ n * 9 ^ (Min.card - (k - 3)) := by
            have hpow9 : 9 ^ (k - 3) * 9 ^ (Min.card - (k - 3)) = 9 ^ Min.card := by
              rw [← pow_add, Nat.add_sub_of_le hMin_card]
            have hpow5 : 5 ^ Min.card = 5 ^ (k - 3) * 5 ^ (Min.card - (k - 3)) := by
              rw [← pow_add, Nat.add_sub_of_le hMin_card]
            have h5le9 : 5 ^ (Min.card - (k - 3)) ≤ 9 ^ (Min.card - (k - 3)) :=
              Nat.pow_le_pow_left (by decide) _
            calc (Cset t).card * 9 ^ (k - 3) * 9 ^ (Min.card - (k - 3))
                = (Cset t).card * 9 ^ Min.card := by rw [mul_assoc, hpow9]
              _ ≤ ((Finset.univ : Finset (Fin n → Fin 3)).filter fun χ =>
                    ∀ f ∈ Min, (χ f.1 = 0) ↔ (χ f.2 = 0)).card * 9 ^ Min.card :=
                  Nat.mul_le_mul_right _ hcard_le
              _ = 5 ^ Min.card * 3 ^ n := havoid
              _ = 5 ^ (k - 3) * 3 ^ n * 5 ^ (Min.card - (k - 3)) := by rw [hpow5]; ring
              _ ≤ 5 ^ (k - 3) * 3 ^ n * 9 ^ (Min.card - (k - 3)) := Nat.mul_le_mul_left _ h5le9
          exact Nat.le_of_mul_le_mul_right hmono (pow_pos (by decide) _)
        constructor
        · rw [hhit_card, Finset.sum_mul]
          calc ∑ t ∈ Te, (Cset t).card * 3 ^ (d - 1)
              ≤ ∑ _t ∈ Te, (2 ^ (d - 1) * 3 ^ n) := Finset.sum_le_sum hstar
            _ = Te.card * (2 ^ (d - 1) * 3 ^ n) := by simp
            _ = 6 * (n - 2) * (2 ^ (d - 1) * 3 ^ n) := by rw [hTe_card]
        · rw [hhit_card, Finset.sum_mul]
          calc ∑ t ∈ Te, (Cset t).card * 9 ^ (k - 3)
              ≤ ∑ _t ∈ Te, (5 ^ (k - 3) * 3 ^ n) := Finset.sum_le_sum hmatch
            _ = Te.card * (5 ^ (k - 3) * 3 ^ n) := by simp
            _ = 6 * (n - 2) * (5 ^ (k - 3) * 3 ^ n) := by rw [hTe_card]
      have hcho := choose_two_mul_six_sub_two n hn
      rcases key_bound_either k d hk1 hd1 with hA | hB
      · have hsum_s : (∑ e ∈ Px x, (hitEvent e).card) * 3 ^ (d - 1) ≤
            d * (6 * (n - 2) * (2 ^ (d - 1) * 3 ^ n)) := by
          rw [Finset.sum_mul]
          calc ∑ e ∈ Px x, (hitEvent e).card * 3 ^ (d - 1)
              ≤ ∑ _e ∈ Px x, (6 * (n - 2) * (2 ^ (d - 1) * 3 ^ n)) :=
                Finset.sum_le_sum fun e he => (hbound_e e he).1
            _ = d * (6 * (n - 2) * (2 ^ (d - 1) * 3 ^ n)) := by simp [d]
        have hmul : 2 * k * (n.choose 2 * ∑ e ∈ Px x, (hitEvent e).card) * 3 ^ (d - 1) ≤
            53 * (Omega n).card * 3 ^ (d - 1) := by
          calc 2 * k * (n.choose 2 * ∑ e ∈ Px x, (hitEvent e).card) * 3 ^ (d - 1)
              = 2 * k * n.choose 2 * ((∑ e ∈ Px x, (hitEvent e).card) * 3 ^ (d - 1)) := by ring
            _ ≤ 2 * k * n.choose 2 * (d * (6 * (n - 2) * (2 ^ (d - 1) * 3 ^ n))) :=
                Nat.mul_le_mul_left _ hsum_s
            _ = 2 * k * d * (n.choose 2 * (6 * (n - 2))) * 2 ^ (d - 1) * 3 ^ n := by ring
            _ = 2 * k * d * (3 * (n * (n - 1) * (n - 2))) * 2 ^ (d - 1) * 3 ^ n := by rw [hcho]
            _ = (6 * k * d * 2 ^ (d - 1)) * (n * (n - 1) * (n - 2) * 3 ^ n) := by ring
            _ ≤ (53 * 3 ^ (d - 1)) * (n * (n - 1) * (n - 2) * 3 ^ n) := Nat.mul_le_mul_right _ hA
            _ = 53 * (Omega n).card * 3 ^ (d - 1) := by rw [card_omega]; ring
        exact Nat.le_of_mul_le_mul_right hmul (pow_pos (by decide) _)
      · have hsum_m : (∑ e ∈ Px x, (hitEvent e).card) * 9 ^ (k - 3) ≤
            d * (6 * (n - 2) * (5 ^ (k - 3) * 3 ^ n)) := by
          rw [Finset.sum_mul]
          calc ∑ e ∈ Px x, (hitEvent e).card * 9 ^ (k - 3)
              ≤ ∑ _e ∈ Px x, (6 * (n - 2) * (5 ^ (k - 3) * 3 ^ n)) :=
                Finset.sum_le_sum fun e he => (hbound_e e he).2
            _ = d * (6 * (n - 2) * (5 ^ (k - 3) * 3 ^ n)) := by simp [d]
        have hmul : 2 * k * (n.choose 2 * ∑ e ∈ Px x, (hitEvent e).card) * 9 ^ (k - 3) ≤
            53 * (Omega n).card * 9 ^ (k - 3) := by
          calc 2 * k * (n.choose 2 * ∑ e ∈ Px x, (hitEvent e).card) * 9 ^ (k - 3)
              = 2 * k * n.choose 2 * ((∑ e ∈ Px x, (hitEvent e).card) * 9 ^ (k - 3)) := by ring
            _ ≤ 2 * k * n.choose 2 * (d * (6 * (n - 2) * (5 ^ (k - 3) * 3 ^ n))) :=
                Nat.mul_le_mul_left _ hsum_m
            _ = 2 * k * d * (n.choose 2 * (6 * (n - 2))) * 5 ^ (k - 3) * 3 ^ n := by ring
            _ = 2 * k * d * (3 * (n * (n - 1) * (n - 2))) * 5 ^ (k - 3) * 3 ^ n := by rw [hcho]
            _ = (6 * k * d * 5 ^ (k - 3)) * (n * (n - 1) * (n - 2) * 3 ^ n) := by ring
            _ ≤ (53 * 9 ^ (k - 3)) * (n * (n - 1) * (n - 2) * 3 ^ n) := Nat.mul_le_mul_right _ hB
            _ = 53 * (Omega n).card * 9 ^ (k - 3) := by rw [card_omega]; ring
        exact Nat.le_of_mul_le_mul_right hmul (pow_pos (by decide) _)
    have htotal : 2 * k * (n.choose 2 * ((Omega n).filter fun ω =>
        ∃ e ∈ P, inT ω.1 e.1 = true ∧ inT ω.1 e.2 = true ∧
          ∀ f ∈ P, f ≠ e → gAdj ω.1 ω.2 f.1 f.2 = false).card) ≤
        2 * k * (53 * (Omega n).card) := by
      calc 2 * k * (n.choose 2 * ((Omega n).filter _).card)
          ≤ 2 * k * (n.choose 2 * ∑ x ∈ U, ∑ e ∈ Px x, (hitEvent e).card) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsum_le)
        _ = ∑ x ∈ U, 2 * k * (n.choose 2 * ∑ e ∈ Px x, (hitEvent e).card) := by
            rw [Finset.mul_sum, Finset.mul_sum]
        _ ≤ ∑ _x ∈ U, (53 * (Omega n).card) := Finset.sum_le_sum hper_x
        _ = U.card * (53 * (Omega n).card) := by simp
        _ = 2 * k * (53 * (Omega n).card) := by rw [hUcard]
    exact Nat.le_of_mul_le_mul_left htotal (by omega)

lemma dir_A_bound {n : ℕ} (hn : 3 ≤ n) (Eset : Finset ((Fin n × Fin n × Fin n) × (Fin n → Fin 3)))
    (hsub : Eset ⊆ Omega n)
    (huniq : ∀ ω1 ∈ Eset, ∀ ω2 ∈ Eset,
      ({ω1.1.1, ω1.1.2.1, ω1.1.2.2} : Finset (Fin n)) = {ω2.1.1, ω2.1.2.1, ω2.1.2.2}) :
    n.choose 2 * Eset.card ≤ 53 * (Omega n).card := by
  by_cases hempty : Eset = ∅
  · simp [hempty]
  · obtain ⟨ω0, hω0⟩ := Finset.nonempty_iff_ne_empty.2 hempty
    let a := ω0.1.1; let b := ω0.1.2.1; let c := ω0.1.2.2
    let perms : Finset (Fin n × Fin n × Fin n) :=
      {(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)}
    have hpcard : perms.card ≤ 6 := by
      calc perms.card
          ≤ ({(a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)} : Finset _).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({(b, a, c), (b, c, a), (c, a, b), (c, b, a)} : Finset _).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) _
        _ ≤ ({(b, c, a), (c, a, b), (c, b, a)} : Finset _).card + 1 + 1 + 1 := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) _) _
        _ ≤ ({(c, a, b), (c, b, a)} : Finset _).card + 1 + 1 + 1 + 1 := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) _) _) _
        _ ≤ ({(c, b, a)} : Finset _).card + 1 + 1 + 1 + 1 + 1 := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) _) _) _) _
        _ = 6 := by simp
    have hEsub : Eset ⊆ perms ×ˢ (Finset.univ : Finset (Fin n → Fin 3)) := by
      intro ω hω
      simp only [Finset.mem_product, Finset.mem_univ, and_true]
      have hT := (Finset.mem_product.1 (hsub hω)).1
      simp only [Triples, Finset.mem_filter, Finset.mem_univ, true_and] at hT
      have heq := huniq ω hω ω0 hω0
      have h1 : ω.1.1 ∈ ({a, b, c} : Finset (Fin n)) := heq ▸ (by simp)
      have h2 : ω.1.2.1 ∈ ({a, b, c} : Finset (Fin n)) := heq ▸ (by simp)
      have h3 : ω.1.2.2 ∈ ({a, b, c} : Finset (Fin n)) := heq ▸ (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3
      rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> rcases h3 with h3 | h3 | h3
      all_goals
        try (exfalso; exact hT.1 (h1.trans h2.symm))
        try (exfalso; exact hT.2.1 (h1.trans h3.symm))
        try (exfalso; exact hT.2.2 (h2.trans h3.symm))
      all_goals
        have hpe : ω.1 = (ω.1.1, ω.1.2.1, ω.1.2.2) := rfl
        rw [hpe, h1, h2, h3]
        simp [perms]
    have hcard : Eset.card ≤ 6 * 3 ^ n := by
      calc Eset.card ≤ (perms ×ˢ (Finset.univ : Finset (Fin n → Fin 3))).card := Finset.card_le_card hEsub
        _ = perms.card * 3 ^ n := by simp [Finset.card_product, Fintype.card_fin]
        _ ≤ 6 * 3 ^ n := Nat.mul_le_mul_right _ hpcard
    have hcho := choose_two_mul_six_sub_two n hn
    have hnm2 : 1 ≤ n - 2 := by omega
    calc n.choose 2 * Eset.card
        ≤ n.choose 2 * (6 * 3 ^ n) := Nat.mul_le_mul_left _ hcard
      _ ≤ n.choose 2 * (6 * (n - 2) * 3 ^ n) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by nlinarith))
      _ = (n.choose 2 * (6 * (n - 2))) * 3 ^ n := by ring
      _ = 3 * (Omega n).card := by rw [hcho, card_omega]; ring
      _ ≤ 53 * (Omega n).card := Nat.mul_le_mul_right _ (by omega)

lemma main (n : ℕ) (C : Circuit) (hn : 3 ≤ n)
    (hops : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or)
    (hdepth : C.depth (2 * n.choose 2) ≤ 3)
    (hout : 2 * n.choose 2 ≤ C.output ∧
      ∃ g : Gate, C.gates[C.output - 2 * n.choose 2]? = some g ∧ g.op = GateOp.or)
    (hdec : ∀ x : List Bool, x.length = n.choose 2 →
      (C.eval (x ++ x.map (fun b => !b)) = true ↔
        ∃ S : Finset (Fin n), S.card = 3 ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
          x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) :
    n.choose 2 ≤ 53 * C.size := by
  set M := n.choose 2
  set m := 2 * M
  obtain ⟨hout_ge, gout, hgout_get, hgout_op⟩ := hout
  set r := C.output - m
  have hr_lt : r < C.gates.length := by
    by_contra hge
    rw [List.getElem?_eq_none (by omega)] at hgout_get
    cases hgout_get
  have hgr_eq : C.gates[r] = gout := by
    rw [List.getElem?_eq_getElem hr_lt] at hgout_get
    exact Option.some.inj hgout_get
  have hout_eq : C.output = m + r := by omega
  have hr_op : (C.gates[r]).op = GateOp.or := hgr_eq ▸ hgout_op
  have hr_depth : (C.depths m).getD (m + r) 0 ≤ 3 := by
    simpa [Circuit.depth, hout_eq] using hdepth
  have hxx_len : ∀ x : List Bool, x.length = M → (x ++ x.map fun b => !b).length = m := by
    intro x hx; simp [m, hx]; omega
  have hlit_val : ∀ (x : List Bool) (hx : x.length = M) (w : ℕ), w < m →
      (C.wires (x ++ x.map fun b => !b)).getD w false =
        if w < M then x.getD w false else !(x.getD (w - M) false) := by
    intro x hx w hw
    rw [wireVal_input C _ w (by rw [hxx_len x hx]; exact hw)]
    by_cases hwM : w < M
    · simp only [hwM, ↓reduceIte]
      rw [List.getD_eq_getElem _ _ (by rw [hxx_len x hx]; omega),
        List.getElem_append_left (by omega), List.getD_eq_getElem _ _ (by omega)]
    · simp only [hwM, ↓reduceIte]
      rw [List.getD_eq_getElem _ _ (by rw [hxx_len x hx]; omega),
        List.getElem_append_right (by omega), List.getElem_map,
        List.getD_eq_getElem _ _ (by omega)]
      simp [hx]
  have hno_lit : ∀ w < m,
      ¬ (∀ x : List Bool, x.length = M →
          (C.wires (x ++ x.map fun b => !b)).getD w false = true →
          C.eval (x ++ x.map fun b => !b) = true) := by
    intro w hw hsound
    by_cases hwM : w < M
    · let x1 : List Bool := List.ofFn fun k : Fin M => decide (k.val = w)
      have hx1 : x1.length = M := by simp [x1]
      have hw1 : (C.wires (x1 ++ x1.map fun b => !b)).getD w false = true := by
        rw [hlit_val x1 hx1 w hw]
        simp only [hwM, ↓reduceIte]
        rw [List.getD_eq_getElem _ _ (by omega)]
        simp [x1]
      have htri := (hdec x1 hx1).1 (hsound x1 hx1 hw1)
      rcases htri with ⟨S, hScard, hS⟩
      obtain ⟨a, b, c, hab, hac, hbc, hSeq⟩ := Finset.card_eq_three.1 hScard
      have hpair : ∀ u v : Fin n, u ∈ S → v ∈ S → u ≠ v →
          edgeIdx (ordEdge u v).1.val (ordEdge u v).2.val = w := by
        intro u v hu hv huv
        have he := ordEdge_mem huv
        simp only [EFin, Finset.mem_filter, Finset.mem_univ, true_and] at he
        have h1 : (ordEdge u v).1 ∈ S := by unfold ordEdge; split_ifs <;> assumption
        have h2 : (ordEdge u v).2 ∈ S := by unfold ordEdge; split_ifs <;> assumption
        have htrue := hS _ h1 _ h2 he
        have hlt := edgeIdx_lt he (ordEdge u v).2.isLt
        change x1.getD (edgeIdx (ordEdge u v).1.val (ordEdge u v).2.val) false = true at htrue
        rw [List.getD_eq_getElem _ _ (by rw [hx1]; exact hlt)] at htrue
        simpa [x1] using htrue
      have he1 := hpair a b (by rw [hSeq]; simp) (by rw [hSeq]; simp) hab
      have he2 := hpair a c (by rw [hSeq]; simp) (by rw [hSeq]; simp) hac
      have h1lt := (Finset.mem_filter.1 (ordEdge_mem hab)).2
      have h2lt := (Finset.mem_filter.1 (ordEdge_mem hac)).2
      obtain ⟨hp1, hp2⟩ := edgeIdx_inj h1lt h2lt (he1.trans he2.symm)
      have hpeq : ordEdge a b = ordEdge a c := Prod.ext (Fin.ext hp1) (Fin.ext hp2)
      simp only [ordEdge] at hpeq
      split_ifs at hpeq <;> simp only [Prod.mk.injEq] at hpeq
      · exact hbc hpeq.2
      · exact hac hpeq.1
      · exact hab hpeq.1.symm
      · exact hbc hpeq.1
    · let x0 : List Bool := List.replicate M false
      have hx0 : x0.length = M := by simp [x0]
      have hw0 : (C.wires (x0 ++ x0.map fun b => !b)).getD w false = true := by
        rw [hlit_val x0 hx0 w hw]
        simp only [hwM, ↓reduceIte]
        rw [List.getD_eq_getElem _ _ (by omega)]
        simp [x0]
      have htri := (hdec x0 hx0).1 (hsound x0 hx0 hw0)
      rcases htri with ⟨S, hScard, hS⟩
      obtain ⟨a, b, _, hab, _, _, hSeq⟩ := Finset.card_eq_three.1 hScard
      rcases lt_or_gt_of_ne (fun h : a.val = b.val => hab (Fin.ext h)) with hlt | hgt
      · have htrue := hS a (by rw [hSeq]; simp) b (by rw [hSeq]; simp) hlt
        have hidx := edgeIdx_lt hlt b.isLt
        rw [List.getD_eq_getElem _ _ (by rw [hx0]; exact hidx)] at htrue
        simp [x0] at htrue
      · have htrue := hS b (by rw [hSeq]; simp) a (by rw [hSeq]; simp) hgt
        have hidx := edgeIdx_lt hgt a.isLt
        rw [List.getD_eq_getElem _ _ (by rw [hx0]; exact hidx)] at htrue
        simp [x0] at htrue
  have hdepth1_or_false : ∀ (k : Fin C.gates.length),
      (C.gates[k]).op = GateOp.or →
      (C.depths m).getD (m + k.val) 0 = 1 →
      (∀ x : List Bool, x.length = M →
        (C.wires (x ++ x.map fun b => !b)).getD (m + k.val) false = true →
        C.eval (x ++ x.map fun b => !b) = true) →
      ∀ x : List Bool, x.length = M →
        (C.wires (x ++ x.map fun b => !b)).getD (m + k.val) false = false := by
    intro k hkop hkdep hksound x hx
    cases hv : (C.wires (x ++ x.map fun b => !b)).getD (m + k.val) false
    · rfl
    · rw [← hxx_len x hx] at hv
      obtain ⟨w, hwmem, hwlt, _⟩ := (wireVal_or_iff C _ k.val k.isLt hkop).1 hv
      rw [hxx_len x hx] at hwlt
      have hwdep := wireDepth_lt_of_mem C m k.val w k.isLt hwmem hwlt
      have hwm : w < m := by
        by_contra hge
        have hpos := wireDepth_gate_pos C m (w - m) (by omega)
        have : m + (w - m) = w := by omega
        rw [this] at hpos; omega
      exfalso
      apply hno_lit w hwm
      intro y hy hwy
      apply hksound y hy
      rw [← hxx_len y hy, wireVal_or_iff C _ k.val k.isLt hkop]
      exact ⟨w, hwmem, by rw [hxx_len y hy]; exact hwlt, hwy⟩
  classical
  let Agates : Finset (Fin C.gates.length) :=
    Finset.univ.filter fun j =>
      (C.gates[j]).op = GateOp.and ∧
      (C.depths m).getD (m + j.val) 0 ≤ 2 ∧
      (∀ x : List Bool, x.length = M →
        (C.wires (x ++ x.map fun b => !b)).getD (m + j.val) false = true →
        C.eval (x ++ x.map fun b => !b) = true)
  let Bgates : Finset (Fin C.gates.length) :=
    Finset.univ.filter fun k =>
      (C.gates[k]).op = GateOp.or ∧
      (C.depths m).getD (m + k.val) 0 = 1
  have hAB_disj : Disjoint Agates Bgates := by
    rw [Finset.disjoint_left]
    intro j hjA hjB
    simp only [Agates, Bgates, Finset.mem_filter] at hjA hjB
    rw [hjA.2.1] at hjB; cases hjB.2.1
  have hAB_card : Agates.card + Bgates.card ≤ C.size := by
    rw [← Finset.card_union_of_disjoint hAB_disj]
    calc (Agates ∪ Bgates).card ≤ (Finset.univ : Finset (Fin C.gates.length)).card := Finset.card_le_univ _
      _ = C.size := by simp [Circuit.size]
  have hexists_A : ∀ x : List Bool, x.length = M →
      C.eval (x ++ x.map fun b => !b) = true →
      ∃ j ∈ Agates, (C.wires (x ++ x.map fun b => !b)).getD (m + j.val) false = true := by
    intro x hx hev
    have hev' : (C.wires (x ++ x.map fun b => !b)).getD ((x ++ x.map fun b => !b).length + r) false = true := by
      rw [hxx_len x hx, ← hout_eq]; exact hev
    obtain ⟨w, hwmem, hwlt, hwval⟩ := (wireVal_or_iff C _ r hr_lt hr_op).1 hev'
    rw [hxx_len x hx] at hwlt
    have hwsound : ∀ y : List Bool, y.length = M →
        (C.wires (y ++ y.map fun b => !b)).getD w false = true →
        C.eval (y ++ y.map fun b => !b) = true := by
      intro y hy hwy
      change (C.wires (y ++ y.map fun b => !b)).getD C.output false = true
      rw [hout_eq, ← hxx_len y hy, wireVal_or_iff C _ r hr_lt hr_op]
      exact ⟨w, hwmem, by rw [hxx_len y hy]; exact hwlt, hwy⟩
    have hwge : m ≤ w := by
      by_contra hlt
      exact hno_lit w (by omega) hwsound
    let j : Fin C.gates.length := ⟨w - m, by omega⟩
    have hwj : m + j.val = w := by simp [j]; omega
    have hjdep : (C.depths m).getD (m + j.val) 0 ≤ 2 := by
      have := wireDepth_lt_of_mem C m r w hr_lt hwmem hwlt
      rw [← hwj] at this; omega
    rcases hops (C.gates[j]) (List.getElem_mem j.isLt) with hjand | hjor
    · refine ⟨j, ?_, by rwa [hwj]⟩
      simp only [Agates, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hjand, hjdep, fun y hy hwy => hwsound y hy (by rwa [← hwj])⟩
    · have hwval' : (C.wires (x ++ x.map fun b => !b)).getD ((x ++ x.map fun b => !b).length + j.val) false = true := by
        rw [hxx_len x hx, hwj]; exact hwval
      obtain ⟨u, humem, hult, huval⟩ := (wireVal_or_iff C _ j.val j.isLt hjor).1 hwval'
      rw [hxx_len x hx] at hult
      have husound : ∀ y : List Bool, y.length = M →
          (C.wires (y ++ y.map fun b => !b)).getD u false = true →
          C.eval (y ++ y.map fun b => !b) = true := by
        intro y hy huy
        apply hwsound y hy
        rw [← hwj, ← hxx_len y hy, wireVal_or_iff C _ j.val j.isLt hjor]
        exact ⟨u, humem, by rw [hxx_len y hy]; exact hult, huy⟩
      have huge : m ≤ u := by
        by_contra hlt
        exact hno_lit u (by omega) husound
      let k : Fin C.gates.length := ⟨u - m, by omega⟩
      have huk : m + k.val = u := by simp [k]; omega
      have hkdep : (C.depths m).getD (m + k.val) 0 = 1 := by
        have h1 := wireDepth_lt_of_mem C m j.val u j.isLt humem hult
        have h2 := wireDepth_gate_pos C m k.val k.isLt
        rw [← huk] at h1; omega
      rcases hops (C.gates[k]) (List.getElem_mem k.isLt) with hkand | hkor
      · refine ⟨k, ?_, by rwa [huk]⟩
        simp only [Agates, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hkand, by omega, fun y hy huy => husound y hy (by rwa [← huk])⟩
      · have hfalse := hdepth1_or_false k hkor hkdep (fun y hy huy => husound y hy (by rwa [← huk])) x hx
        rw [huk, huval] at hfalse; cases hfalse
  let Pdir (j : Fin C.gates.length) : Finset (Fin n × Fin n) :=
    (EFin n).filter fun e =>
      edgeIdx e.1.val e.2.val ∈ (C.gates[j]).inputs ∨
      ∃ k : Fin C.gates.length, k.val < j.val ∧ (m + k.val) ∈ (C.gates[j]).inputs ∧
        (C.gates[k]).op = GateOp.and ∧ edgeIdx e.1.val e.2.val ∈ (C.gates[k]).inputs
  let Por (k : Fin C.gates.length) : Finset (Fin n × Fin n) :=
    (EFin n).filter fun e => edgeIdx e.1.val e.2.val ∈ (C.gates[k]).inputs
  let DirA (j : Fin C.gates.length) : Finset ((Fin n × Fin n × Fin n) × (Fin n → Fin 3)) :=
    (Omega n).filter fun ω =>
      (C.wires (mkVec n (gAdj ω.1 ω.2) ++ (mkVec n (gAdj ω.1 ω.2)).map fun b => !b)).getD (m + j.val) false = true ∧
      ordEdge ω.1.1 ω.1.2.1 ∈ Pdir j ∧ ordEdge ω.1.1 ω.1.2.2 ∈ Pdir j ∧ ordEdge ω.1.2.1 ω.1.2.2 ∈ Pdir j
  let HitB (k : Fin C.gates.length) : Finset ((Fin n × Fin n × Fin n) × (Fin n → Fin 3)) :=
    (Omega n).filter fun ω =>
      ∃ e ∈ Por k, inT ω.1 e.1 = true ∧ inT ω.1 e.2 = true ∧
        ∀ f ∈ Por k, f ≠ e → gAdj ω.1 ω.2 f.1 f.2 = false
  have hDirA_bound : ∀ j ∈ Agates, n.choose 2 * (DirA j).card ≤ 53 * (Omega n).card := by
    intro j hjA
    apply dir_A_bound hn (DirA j) (Finset.filter_subset _ _)
    intro ω1 hω1 ω2 hω2
    simp only [DirA, Finset.mem_filter] at hω1 hω2
    simp only [Agates, Finset.mem_filter] at hjA
    have hPdir_true : ∀ e ∈ Pdir j, gAdj ω1.1 ω1.2 e.1 e.2 = true := by
      intro e he
      simp only [Pdir, Finset.mem_filter] at he
      have hel := (Finset.mem_filter.1 he.1).2
      have hidx_lt : edgeIdx e.1.val e.2.val < M := edgeIdx_lt hel e.2.isLt
      have hx1 := mkVec_length n (gAdj ω1.1 ω1.2)
      have hjv : (C.wires (mkVec n (gAdj ω1.1 ω1.2) ++ (mkVec n (gAdj ω1.1 ω1.2)).map fun b => !b)).getD
          ((mkVec n (gAdj ω1.1 ω1.2) ++ (mkVec n (gAdj ω1.1 ω1.2)).map fun b => !b).length + j.val) false = true := by
        rw [hxx_len _ hx1]; exact hω1.2.1
      have hjall := (wireVal_and_iff C _ j.val j.isLt hjA.2.1).1 hjv
      rcases he.2 with hmem | ⟨k, hkj, hkmem, hkop, hemem⟩
      · have h1 := (hjall _ hmem).2
        rw [hlit_val _ hx1 _ (by omega)] at h1
        simp only [hidx_lt, ↓reduceIte] at h1
        rwa [mkVec_getD _ _ _ _ hel] at h1
      · have hk1 := (hjall _ hkmem).2
        rw [← hxx_len _ hx1] at hk1
        have hkall := (wireVal_and_iff C _ k.val k.isLt hkop).1 hk1
        have h1 := (hkall _ hemem).2
        rw [hlit_val _ hx1 _ (by omega)] at h1
        simp only [hidx_lt, ↓reduceIte] at h1
        rwa [mkVec_getD _ _ _ _ hel] at h1
    have hT2 := (Finset.mem_product.1 hω2.1).1
    simp only [Triples, Finset.mem_filter, Finset.mem_univ, true_and] at hT2
    have hS2card : ({ω2.1.1, ω2.1.2.1, ω2.1.2.2} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hT2.1, hT2.2.1]),
        Finset.card_insert_of_notMem (by simp [hT2.2.2]), Finset.card_singleton]
    have hT1 := (Finset.mem_product.1 hω1.1).1
    have heq := gAdj_unique_triangle hT1 ω1.2 {ω2.1.1, ω2.1.2.1, ω2.1.2.2} hS2card (by
      intro u hu v hv huv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      have hne : u ≠ v := fun h => by rw [h] at huv; omega
      have hord_eq : (u, v) = ordEdge u v := by simp [ordEdge, huv]
      have hmemP : ordEdge u v ∈ Pdir j := by
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
        · exact absurd rfl hne
        · exact hω2.2.2.1
        · exact hω2.2.2.2.1
        · rw [ordEdge_symm]; exact hω2.2.2.1
        · exact absurd rfl hne
        · exact hω2.2.2.2.2
        · rw [ordEdge_symm]; exact hω2.2.2.2.1
        · rw [ordEdge_symm]; exact hω2.2.2.2.2
        · exact absurd rfl hne
      have ht := hPdir_true (ordEdge u v) hmemP
      rwa [← hord_eq] at ht)
    exact heq.symm
  have hcover : Omega n ⊆ (Agates.biUnion DirA) ∪ (Bgates.biUnion HitB) := by
    intro ω hω
    have hT : ω.1 ∈ Triples n := (Finset.mem_product.1 hω).1
    let x := mkVec n (gAdj ω.1 ω.2)
    have hxlen : x.length = M := mkVec_length n (gAdj ω.1 ω.2)
    have hCtrue : C.eval (x ++ x.map fun b => !b) = true :=
      (hdec x hxlen).2 (gAdj_has_triangle hT ω.2)
    obtain ⟨j, hjA, hjval⟩ := hexists_A x hxlen hCtrue
    by_cases hall : ordEdge ω.1.1 ω.1.2.1 ∈ Pdir j ∧ ordEdge ω.1.1 ω.1.2.2 ∈ Pdir j ∧
        ordEdge ω.1.2.1 ω.1.2.2 ∈ Pdir j
    · rw [Finset.mem_union]; left
      rw [Finset.mem_biUnion]
      exact ⟨j, hjA, Finset.mem_filter.2 ⟨hω, hjval, hall⟩⟩
    · rw [Finset.mem_union]; right
      have hTne := (Finset.mem_filter.1 hT).2
      have hex_miss : ∃ e ∈ EFin n, inT ω.1 e.1 = true ∧ inT ω.1 e.2 = true ∧ e ∉ Pdir j := by
        by_cases h1 : ordEdge ω.1.1 ω.1.2.1 ∈ Pdir j
        · by_cases h2 : ordEdge ω.1.1 ω.1.2.2 ∈ Pdir j
          · have h3 : ordEdge ω.1.2.1 ω.1.2.2 ∉ Pdir j := fun h3 => hall ⟨h1, h2, h3⟩
            refine ⟨ordEdge ω.1.2.1 ω.1.2.2, ordEdge_mem hTne.2.2, ?_, ?_, h3⟩ <;>
              (unfold ordEdge; split_ifs <;> simp [inT])
          · refine ⟨ordEdge ω.1.1 ω.1.2.2, ordEdge_mem hTne.2.1, ?_, ?_, h2⟩ <;>
              (unfold ordEdge; split_ifs <;> simp [inT])
        · refine ⟨ordEdge ω.1.1 ω.1.2.1, ordEdge_mem hTne.1, ?_, ?_, h1⟩ <;>
            (unfold ordEdge; split_ifs <;> simp [inT])
      obtain ⟨e, heE, heT1, heT2, he_not_dir⟩ := hex_miss
      let x' := mkVec n (gAdjDel ω.1 ω.2 e)
      have hx'len : x'.length = M := mkVec_length n (gAdjDel ω.1 ω.2 e)
      have hCfalse : C.eval (x' ++ x'.map fun b => !b) = false := by
        cases hc : C.eval (x' ++ x'.map fun b => !b)
        · rfl
        · exact absurd ((hdec x' hx'len).1 hc) (gAdjDel_no_triangle hT ω.2 heE ⟨heT1, heT2⟩)
      simp only [Agates, Finset.mem_filter] at hjA
      have hjfalse : (C.wires (x' ++ x'.map fun b => !b)).getD (m + j.val) false = false := by
        cases hv : (C.wires (x' ++ x'.map fun b => !b)).getD (m + j.val) false
        · rfl
        · have := hjA.2.2.2 x' hx'len hv
          rw [hCfalse] at this; cases this
      have hlit_drop : ∀ w < m,
          (C.wires (x ++ x.map fun b => !b)).getD w false = true →
          (C.wires (x' ++ x'.map fun b => !b)).getD w false = false →
          w = edgeIdx e.1.val e.2.val := by
        intro w hw hwt hwf
        rw [hlit_val x hxlen w hw] at hwt
        rw [hlit_val x' hx'len w hw] at hwf
        by_cases hwM : w < M
        · simp only [hwM, ↓reduceIte] at hwt hwf
          rw [List.getD_eq_getElem _ _ (by rw [hxlen]; exact hwM)] at hwt
          rw [List.getD_eq_getElem _ _ (by rw [hx'len]; exact hwM)] at hwf
          simp only [x, x', mkVec, List.getElem_ofFn, decide_eq_true_eq, decide_eq_false_iff_not] at hwt hwf
          rcases hwt with ⟨p, hpE, hpidx, hpadj⟩
          by_contra hne
          apply hwf
          refine ⟨p, hpE, hpidx, ?_⟩
          have hpne : p ≠ e := fun heq => hne (heq ▸ hpidx.symm)
          have hplt := (Finset.mem_filter.1 hpE).2
          have hordp : ordEdge p.1 p.2 = p := by simp [ordEdge, hplt]
          simp [gAdjDel, hordp, hpne, hpadj]
        · simp only [hwM, ↓reduceIte] at hwt hwf
          have hidx_lt : w - M < M := by omega
          rw [List.getD_eq_getElem _ _ (by rw [hxlen]; exact hidx_lt)] at hwt
          rw [List.getD_eq_getElem _ _ (by rw [hx'len]; exact hidx_lt)] at hwf
          simp only [Bool.not_eq_true', Bool.not_eq_false'] at hwt hwf
          simp only [x, x', mkVec, List.getElem_ofFn, decide_eq_true_eq, decide_eq_false_iff_not] at hwt hwf
          rcases hwf with ⟨p, hpE, hpidx, hpadj⟩
          exfalso
          apply hwt
          refine ⟨p, hpE, hpidx, ?_⟩
          unfold gAdjDel at hpadj
          split_ifs at hpadj
          exact hpadj
      have hjsome : ∃ w ∈ (C.gates[j]).inputs, w < m + j.val ∧
          (C.wires (x ++ x.map fun b => !b)).getD w false = true ∧
          (C.wires (x' ++ x'.map fun b => !b)).getD w false = false := by
        rw [← hxx_len x hxlen] at hjval
        have hall1 := (wireVal_and_iff C _ j.val j.isLt hjA.2.1).1 hjval
        by_contra hno
        push Not at hno
        have htrue' : (C.wires (x' ++ x'.map fun b => !b)).getD ((x' ++ x'.map fun b => !b).length + j.val) false = true := by
          rw [wireVal_and_iff C _ j.val j.isLt hjA.2.1]
          intro w hw
          obtain ⟨hlt1, hv1⟩ := hall1 w hw
          rw [hxx_len x hxlen] at hlt1
          refine ⟨by rw [hxx_len x' hx'len]; exact hlt1, ?_⟩
          cases hv2 : (C.wires (x' ++ x'.map fun b => !b)).getD w false
          · exact absurd hv2 (hno w hw hlt1 hv1)
          · rfl
        rw [hxx_len x' hx'len, hjfalse] at htrue'; cases htrue'
      obtain ⟨w, hwmem, hwlt, hwt, hwf⟩ := hjsome
      have hwge : m ≤ w := by
        by_contra hlt
        have heq := hlit_drop w (by omega) hwt hwf
        apply he_not_dir
        simp only [Pdir, Finset.mem_filter]
        exact ⟨heE, Or.inl (heq ▸ hwmem)⟩
      let k : Fin C.gates.length := ⟨w - m, by omega⟩
      have hwk : m + k.val = w := by simp [k]; omega
      have hkdep : (C.depths m).getD (m + k.val) 0 = 1 := by
        have h1 := wireDepth_lt_of_mem C m j.val w j.isLt hwmem hwlt
        have h2 := wireDepth_gate_pos C m k.val k.isLt
        rw [← hwk] at h1; omega
      rcases hops (C.gates[k]) (List.getElem_mem k.isLt) with hkand | hkor
      · exfalso
        have hwt' : (C.wires (x ++ x.map fun b => !b)).getD ((x ++ x.map fun b => !b).length + k.val) false = true := by
          rw [hxx_len x hxlen, hwk]; exact hwt
        have hallk := (wireVal_and_iff C _ k.val k.isLt hkand).1 hwt'
        have hksome : ∃ u ∈ (C.gates[k]).inputs, u < m + k.val ∧
            (C.wires (x ++ x.map fun b => !b)).getD u false = true ∧
            (C.wires (x' ++ x'.map fun b => !b)).getD u false = false := by
          by_contra hno
          push Not at hno
          have htrue' : (C.wires (x' ++ x'.map fun b => !b)).getD ((x' ++ x'.map fun b => !b).length + k.val) false = true := by
            rw [wireVal_and_iff C _ k.val k.isLt hkand]
            intro u hu
            obtain ⟨hlt1, hv1⟩ := hallk u hu
            rw [hxx_len x hxlen] at hlt1
            refine ⟨by rw [hxx_len x' hx'len]; exact hlt1, ?_⟩
            cases hv2 : (C.wires (x' ++ x'.map fun b => !b)).getD u false
            · exact absurd hv2 (hno u hu hlt1 hv1)
            · rfl
          rw [hxx_len x' hx'len, hwk, hwf] at htrue'; cases htrue'
        obtain ⟨u, humem, hult, hut, huf⟩ := hksome
        have hum : u < m := by
          have h1 := wireDepth_lt_of_mem C m k.val u k.isLt humem hult
          by_contra hge
          have h2 := wireDepth_gate_pos C m (u - m) (by omega)
          have : m + (u - m) = u := by omega
          rw [this] at h2; omega
        have hueq := hlit_drop u hum hut huf
        apply he_not_dir
        simp only [Pdir, Finset.mem_filter]
        exact ⟨heE, Or.inr ⟨k, by omega, hwk ▸ hwmem, hkand, hueq ▸ humem⟩⟩
      · have hkB : k ∈ Bgates := by
          simp only [Bgates, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hkor, hkdep⟩
        rw [Finset.mem_biUnion]
        refine ⟨k, hkB, ?_⟩
        simp only [HitB, Finset.mem_filter]
        refine ⟨hω, e, ?_, heT1, heT2, ?_⟩
        · have hwt' : (C.wires (x ++ x.map fun b => !b)).getD ((x ++ x.map fun b => !b).length + k.val) false = true := by
            rw [hxx_len x hxlen, hwk]; exact hwt
          obtain ⟨u, humem, hult, hut⟩ := (wireVal_or_iff C _ k.val k.isLt hkor).1 hwt'
          rw [hxx_len x hxlen] at hult
          have hum : u < m := by
            have h1 := wireDepth_lt_of_mem C m k.val u k.isLt humem hult
            by_contra hge
            have h2 := wireDepth_gate_pos C m (u - m) (by omega)
            have : m + (u - m) = u := by omega
            rw [this] at h2; omega
          have huf : (C.wires (x' ++ x'.map fun b => !b)).getD u false = false := by
            cases hv : (C.wires (x' ++ x'.map fun b => !b)).getD u false
            · rfl
            · have htrue' : (C.wires (x' ++ x'.map fun b => !b)).getD ((x' ++ x'.map fun b => !b).length + k.val) false = true := by
                rw [wireVal_or_iff C _ k.val k.isLt hkor]
                exact ⟨u, humem, by rw [hxx_len x' hx'len]; exact hult, hv⟩
              rw [hxx_len x' hx'len, hwk, hwf] at htrue'; cases htrue'
          have hueq := hlit_drop u hum hut huf
          simp only [Por, Finset.mem_filter]
          exact ⟨heE, hueq ▸ humem⟩
        · intro f hfPor hfne
          simp only [Por, Finset.mem_filter] at hfPor
          have hflt := (Finset.mem_filter.1 hfPor.1).2
          have hidx_lt : edgeIdx f.1.val f.2.val < M := edgeIdx_lt hflt f.2.isLt
          have hwf' : (C.wires (x' ++ x'.map fun b => !b)).getD (edgeIdx f.1.val f.2.val) false = false := by
            cases hv : (C.wires (x' ++ x'.map fun b => !b)).getD (edgeIdx f.1.val f.2.val) false
            · rfl
            · have htrue' : (C.wires (x' ++ x'.map fun b => !b)).getD ((x' ++ x'.map fun b => !b).length + k.val) false = true := by
                rw [wireVal_or_iff C _ k.val k.isLt hkor]
                exact ⟨edgeIdx f.1.val f.2.val, hfPor.2, by rw [hxx_len x' hx'len]; omega, hv⟩
              rw [hxx_len x' hx'len, hwk, hwf] at htrue'; cases htrue'
          rw [hlit_val x' hx'len _ (by omega)] at hwf'
          simp only [hidx_lt, ↓reduceIte] at hwf'
          rw [mkVec_getD _ _ _ _ hflt] at hwf'
          have hordf : ordEdge f.1 f.2 = f := by simp [ordEdge, hflt]
          simpa [gAdjDel, hordf, hfne] using hwf'
  have hcard_cov : (Omega n).card ≤ (∑ j ∈ Agates, (DirA j).card) + (∑ k ∈ Bgates, (HitB k).card) := by
    calc (Omega n).card
        ≤ ((Agates.biUnion DirA) ∪ (Bgates.biUnion HitB)).card := Finset.card_le_card hcover
      _ ≤ (Agates.biUnion DirA).card + (Bgates.biUnion HitB).card := Finset.card_union_le _ _
      _ ≤ (∑ j ∈ Agates, (DirA j).card) + (∑ k ∈ Bgates, (HitB k).card) :=
          Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
  have hfinal : n.choose 2 * (Omega n).card ≤ (53 * C.size) * (Omega n).card := by
    calc n.choose 2 * (Omega n).card
        ≤ n.choose 2 * ((∑ j ∈ Agates, (DirA j).card) + (∑ k ∈ Bgates, (HitB k).card)) :=
          Nat.mul_le_mul_left _ hcard_cov
      _ = (∑ j ∈ Agates, n.choose 2 * (DirA j).card) + (∑ k ∈ Bgates, n.choose 2 * (HitB k).card) := by
          rw [Nat.mul_add, Finset.mul_sum, Finset.mul_sum]
      _ ≤ (∑ _j ∈ Agates, 53 * (Omega n).card) + (∑ _k ∈ Bgates, 53 * (Omega n).card) :=
          Nat.add_le_add (Finset.sum_le_sum hDirA_bound)
            (Finset.sum_le_sum fun k _ => hit_B_bound hn (Por k) (Finset.filter_subset _ _))
      _ = (Agates.card + Bgates.card) * (53 * (Omega n).card) := by simp [add_mul]
      _ ≤ C.size * (53 * (Omega n).card) := Nat.mul_le_mul_right _ hAB_card
      _ = (53 * C.size) * (Omega n).card := by ring
  exact Nat.le_of_mul_le_mul_right hfinal (card_omega_pos hn)

end PEqualNP.Outside.L_clb_787_aux

theorem PEqualNP.Outside.L_clb_787 : (
  ∀ (n : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), 3 ≤ n →
    (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
    C.depth (2 * n.choose 2) ≤ 3 →
    (2 * n.choose 2 ≤ C.output ∧ ∃ g : PEqualNP.CircuitLowerBounds.Gate, C.gates[C.output - 2 * n.choose 2]? = some g ∧ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
    (∀ x : List Bool, x.length = n.choose 2 →
      (C.eval (x ++ x.map (fun b => !b)) = true ↔
        ∃ S : Finset (Fin n), S.card = 3 ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
          x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) →
    n.choose 2 ≤ 53 * C.size
  ) :=
  PEqualNP.Outside.L_clb_787_aux.main
