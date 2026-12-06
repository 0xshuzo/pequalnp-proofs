import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_859_aux

open PEqualNP.CircuitLowerBounds

private theorem tri_succ (j : ℕ) : (j + 1) * j / 2 = j * (j - 1) / 2 + j := by
  cases j with
  | zero => rfl
  | succ k =>
    have h1 : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
    simp only [Nat.add_sub_cancel]
    rw [h1, Nat.add_mul_div_left _ _ (by omega)]

private theorem tri_mono {a b : ℕ} (h : a ≤ b) : a * (a - 1) / 2 ≤ b * (b - 1) / 2 := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    rw [tri_succ]
    omega

private theorem pair_lt_choose {i j n : ℕ} (hij : i < j) (hjn : j < n) :
    j * (j - 1) / 2 + i < n.choose 2 := by
  rw [Nat.choose_two_right]
  have h1 : j * (j - 1) / 2 + i < (j + 1) * j / 2 := by rw [tri_succ]; omega
  have h2 : (j + 1) * j / 2 ≤ n * (n - 1) / 2 := by
    have := tri_mono (a := j + 1) (b := n) (by omega)
    simpa only [Nat.add_sub_cancel] using this
  omega

private theorem decode_unique {i₁ j₁ i₂ j₂ : ℕ} (h₁ : i₁ < j₁) (h₂ : i₂ < j₂)
    (heq : j₁ * (j₁ - 1) / 2 + i₁ = j₂ * (j₂ - 1) / 2 + i₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hle : ∀ {a b c d : ℕ}, a < b → c < d → b * (b - 1) / 2 + a = d * (d - 1) / 2 + c → ¬ b < d := by
    intro a b c d hab _ he hlt
    have h1 : b * (b - 1) / 2 + a < (b + 1) * b / 2 := by rw [tri_succ]; omega
    have h2 : (b + 1) * b / 2 ≤ d * (d - 1) / 2 := by
      have := tri_mono (a := b + 1) (b := d) (by omega)
      simpa only [Nat.add_sub_cancel] using this
    omega
  have h12 : ¬ j₁ < j₂ := hle h₁ h₂ heq
  have h21 : ¬ j₂ < j₁ := hle h₂ h₁ heq.symm
  have hj : j₁ = j₂ := by omega
  subst hj
  exact ⟨by omega, rfl⟩

private def edgeIdx (u v : ℕ) : ℕ :=
  (max u v) * ((max u v) - 1) / 2 + min u v

private theorem edgeIdx_comm (u v : ℕ) : edgeIdx u v = edgeIdx v u := by
  simp only [edgeIdx, max_comm, min_comm]

private theorem edgeIdx_of_lt {u v : ℕ} (h : u < v) : edgeIdx u v = v * (v - 1) / 2 + u := by
  simp only [edgeIdx, max_eq_right (le_of_lt h), min_eq_left (le_of_lt h)]

private theorem edgeIdx_lt {u v n : ℕ} (hne : u ≠ v) (hu : u < n) (hv : v < n) :
    edgeIdx u v < n.choose 2 := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [edgeIdx_of_lt h]; exact pair_lt_choose h hv
  · rw [edgeIdx_comm, edgeIdx_of_lt h]; exact pair_lt_choose h hu

private theorem edgeIdx_lt_fin {n : ℕ} {u v : Fin n} (hne : u ≠ v) :
    edgeIdx u.val v.val < n.choose 2 :=
  edgeIdx_lt (Fin.val_ne_of_ne hne) u.isLt v.isLt

private theorem edgeIdx_eq_iff {u₁ v₁ u₂ v₂ : ℕ} (h₁ : u₁ ≠ v₁) (h₂ : u₂ ≠ v₂) :
    edgeIdx u₁ v₁ = edgeIdx u₂ v₂ ↔ (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂) := by
  constructor
  · intro heq
    have hlt₁ : min u₁ v₁ < max u₁ v₁ := by omega
    have hlt₂ : min u₂ v₂ < max u₂ v₂ := by omega
    obtain ⟨hmin, hmax⟩ := decode_unique hlt₁ hlt₂ heq
    omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact edgeIdx_comm u₁ v₁

private theorem foldl_append_prefix {α β : Type*} (f : List α → β → α) (gs : List β) :
    ∀ (acc : List α),
      (gs.foldl (fun w g => w ++ [f w g]) acc).length = acc.length + gs.length ∧
      ∀ i, i < acc.length → (gs.foldl (fun w g => w ++ [f w g]) acc)[i]? = acc[i]? := by
  induction gs with
  | nil =>
    intro acc
    exact ⟨by simp, fun _ _ => rfl⟩
  | cons g gs ih =>
    intro acc
    simp only [List.foldl_cons, List.length_cons]
    obtain ⟨hlen, hpref⟩ := ih (acc ++ [f acc g])
    refine ⟨by simp at hlen; omega, ?_⟩
    intro i hi
    have hi' : i < (acc ++ [f acc g]).length := by simp; omega
    rw [hpref i hi', List.getElem?_append_left hi]

private theorem foldl_append_step {α β : Type*} (f : List α → β → α) (gs : List β) :
    ∀ (acc : List α) (j : ℕ) (hj : j < gs.length),
      (gs.foldl (fun w g => w ++ [f w g]) acc)[acc.length + j]? =
      some (f ((gs.take j).foldl (fun w g => w ++ [f w g]) acc) gs[j]) := by
  induction gs with
  | nil => intro _ _ hj; cases hj
  | cons g gs ih =>
    intro acc j hj
    cases j with
    | zero =>
      simp only [List.foldl_cons, List.take_zero, List.foldl_nil, List.getElem_cons_zero, Nat.add_zero]
      have hpref := (foldl_append_prefix f gs (acc ++ [f acc g])).2 acc.length (by simp)
      rw [hpref, List.getElem?_append_right (le_refl _)]
      simp
    | succ k =>
      simp only [List.foldl_cons, List.take_succ_cons, List.getElem_cons_succ, List.length_cons] at hj ⊢
      have hidx : acc.length + (k + 1) = (acc ++ [f acc g]).length + k := by simp; omega
      rw [hidx]
      exact ih (acc ++ [f acc g]) k (by omega)

private def wireStep (w : List Bool) (g : Gate) : Bool :=
  g.op.eval (g.inputs.map fun k => w.getD k false)

private def depthStep (d : List ℕ) (g : Gate) : ℕ :=
  (g.inputs.map fun k => d.getD k 0).foldr max 0 + 1

private theorem wires_getD_input (C : Circuit) (inp : List Bool) (i : ℕ) (hi : i < inp.length) :
    (C.wires inp).getD i false = inp.getD i false := by
  have h := (foldl_append_prefix wireStep C.gates inp).2 i hi
  exact congrArg (fun o => o.getD false) h

private theorem wires_getD_gate (C : Circuit) (inp : List Bool) (j : ℕ) (hj : j < C.gates.length)
    (hback : ∀ k ∈ C.gates[j].inputs, k < inp.length + j) :
    (C.wires inp).getD (inp.length + j) false =
    C.gates[j].op.eval (C.gates[j].inputs.map fun k => (C.wires inp).getD k false) := by
  have hstep := foldl_append_step wireStep C.gates inp j hj
  have hEq : (C.wires inp).getD (inp.length + j) false =
      wireStep ((C.gates.take j).foldl (fun w g => w ++ [wireStep w g]) inp) C.gates[j] := by
    exact congrArg (fun o => o.getD false) hstep
  rw [hEq]
  change C.gates[j].op.eval
    (C.gates[j].inputs.map fun k => ((C.gates.take j).foldl (fun w g => w ++ [wireStep w g]) inp).getD k false) = _
  have hmap :
      (C.gates[j].inputs.map fun k => ((C.gates.take j).foldl (fun w g => w ++ [wireStep w g]) inp).getD k false) =
      (C.gates[j].inputs.map fun k => (C.wires inp).getD k false) := by
    apply List.map_congr_left
    intro k hk
    have hlt : k < inp.length + j := hback k hk
    have hsplit : C.gates = C.gates.take j ++ C.gates.drop j := (List.take_append_drop j C.gates).symm
    have hlen : ((C.gates.take j).foldl (fun w g => w ++ [wireStep w g]) inp).length = inp.length + j := by
      have h1 := (foldl_append_prefix wireStep (C.gates.take j) inp).1
      rw [List.length_take, Nat.min_eq_left (le_of_lt hj)] at h1
      exact h1
    have hpref := (foldl_append_prefix wireStep (C.gates.drop j)
      ((C.gates.take j).foldl (fun w g => w ++ [wireStep w g]) inp)).2 k (by omega)
    have hfold : C.wires inp =
        (C.gates.drop j).foldl (fun w g => w ++ [wireStep w g])
          ((C.gates.take j).foldl (fun w g => w ++ [wireStep w g]) inp) := by
      change C.gates.foldl (fun w g => w ++ [wireStep w g]) inp = _
      conv_lhs => rw [hsplit]
      rw [List.foldl_append]
    rw [hfold]
    exact (congrArg (fun o => o.getD false) hpref).symm
  rw [hmap]

private theorem depths_getD_input (C : Circuit) (m i : ℕ) (hi : i < m) :
    (C.depths m).getD i 0 = 0 := by
  have hlen : (List.replicate m 0).length = m := List.length_replicate
  have h := (foldl_append_prefix depthStep C.gates (List.replicate m 0)).2 i (by omega)
  have hEq : (C.depths m).getD i 0 = (List.replicate m 0).getD i 0 := congrArg (fun o => o.getD 0) h
  rw [hEq]
  simp [List.getD, hi]

private theorem depths_getD_gate (C : Circuit) (m j : ℕ) (hj : j < C.gates.length)
    (hback : ∀ k ∈ C.gates[j].inputs, k < m + j) :
    (C.depths m).getD (m + j) 0 =
    (C.gates[j].inputs.map fun k => (C.depths m).getD k 0).foldr max 0 + 1 := by
  have hlen0 : (List.replicate m 0).length = m := List.length_replicate
  have hstep := foldl_append_step depthStep C.gates (List.replicate m 0) j hj
  rw [hlen0] at hstep
  have hEq : (C.depths m).getD (m + j) 0 =
      depthStep ((C.gates.take j).foldl (fun d g => d ++ [depthStep d g]) (List.replicate m 0)) C.gates[j] :=
    congrArg (fun o => o.getD 0) hstep
  rw [hEq]
  change (C.gates[j].inputs.map fun k => ((C.gates.take j).foldl (fun d g => d ++ [depthStep d g]) (List.replicate m 0)).getD k 0).foldr max 0 + 1 = _
  have hmap :
      (C.gates[j].inputs.map fun k => ((C.gates.take j).foldl (fun d g => d ++ [depthStep d g]) (List.replicate m 0)).getD k 0) =
      (C.gates[j].inputs.map fun k => (C.depths m).getD k 0) := by
    apply List.map_congr_left
    intro k hk
    have hlt : k < m + j := hback k hk
    have hsplit : C.gates = C.gates.take j ++ C.gates.drop j := (List.take_append_drop j C.gates).symm
    have hlen : ((C.gates.take j).foldl (fun d g => d ++ [depthStep d g]) (List.replicate m 0)).length = m + j := by
      have h1 := (foldl_append_prefix depthStep (C.gates.take j) (List.replicate m 0)).1
      rw [hlen0, List.length_take, Nat.min_eq_left (le_of_lt hj)] at h1
      exact h1
    have hpref := (foldl_append_prefix depthStep (C.gates.drop j)
      ((C.gates.take j).foldl (fun d g => d ++ [depthStep d g]) (List.replicate m 0))).2 k (by omega)
    have hfold : C.depths m =
        (C.gates.drop j).foldl (fun d g => d ++ [depthStep d g])
          ((C.gates.take j).foldl (fun d g => d ++ [depthStep d g]) (List.replicate m 0)) := by
      change C.gates.foldl (fun d g => d ++ [depthStep d g]) (List.replicate m 0) = _
      conv_lhs => rw [hsplit]
      rw [List.foldl_append]
    rw [hfold]
    exact (congrArg (fun o => o.getD 0) hpref).symm
  rw [hmap]

private theorem foldr_max_le {l : List ℕ} {b : ℕ} (h : ∀ x ∈ l, x ≤ b) :
    l.foldr max 0 ≤ b := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons]
    exact max_le (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

private theorem eval_or_eq_true (bs : List Bool) :
    GateOp.or.eval bs = true ↔ ∃ b ∈ bs, b = true := by
  simp [GateOp.eval]

private theorem eval_and_eq_true (bs : List Bool) :
    GateOp.and.eval bs = true ↔ ∀ b ∈ bs, b = true := by
  simp [GateOp.eval]

private def posW {n : ℕ} (u v : Fin n) : ℕ := edgeIdx u.val v.val
private def negW (n : ℕ) (u v : Fin n) : ℕ := n.choose 2 + edgeIdx u.val v.val

private def kPairs (n : ℕ) : List (Fin n × Fin n) :=
  ((List.finRange n).product (List.finRange n)).filter
    (fun p => decide (p.1 ≠ p.2 ∧ ¬ (p.1.val = n - 2 ∧ p.2.val = n - 1)))

private def ePairs (n : ℕ) : List (Fin n × Fin n) :=
  ((List.finRange n).product (List.finRange n)).filter
    (fun p => decide (p.1.val < p.2.val))

private theorem nodup_finRange_product (n : ℕ) :
    ((List.finRange n).product (List.finRange n)).Nodup :=
  (List.nodup_finRange n).product (List.nodup_finRange n)

private theorem mem_kPairs {n : ℕ} {a c : Fin n} :
    (a, c) ∈ kPairs n ↔ a ≠ c ∧ ¬ (a.val = n - 2 ∧ c.val = n - 1) := by
  simp [kPairs, List.mem_finRange, decide_eq_true_eq]
  tauto

private theorem mem_ePairs {n : ℕ} {a b : Fin n} :
    (a, b) ∈ ePairs n ↔ a.val < b.val := by
  simp [ePairs, List.mem_product, List.mem_finRange, decide_eq_true_eq]

private theorem kPairs_length (n : ℕ) (hn : 3 ≤ n) : (kPairs n).length = 2 * n.choose 2 - 1 := by
  have hnd : (kPairs n).Nodup := (nodup_finRange_product n).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  have hset : (kPairs n).toFinset =
      (Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)).erase
        (⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩) := by
    ext ⟨a, c⟩
    simp only [List.mem_toFinset, mem_kPairs, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
      true_and, ne_eq, Prod.mk.injEq, Fin.ext_iff]
    tauto
  rw [hset]
  have hmem : ((⟨n - 2, by omega⟩ : Fin n), (⟨n - 1, by omega⟩ : Fin n)) ∈
      Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff]
    omega
  rw [Finset.card_erase_of_mem hmem]
  have hoff : (Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)).card = n * (n - 1) := by
    have hdiag : (Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2)).card = n := by
      trans (Finset.univ : Finset (Fin n)).card
      · refine Finset.card_bij (fun (p : Fin n × Fin n) _ => p.1) ?_ ?_ ?_
        · intro p _; exact Finset.mem_univ p.1
        · intro p₁ hp₁ p₂ hp₂ h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
          exact Prod.ext h (hp₁.symm.trans (h.trans hp₂))
        · intro a _
          exact ⟨(a, a), by simp, rfl⟩
      · exact Finset.card_fin n
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n × Fin n)))
      (p := fun p => p.1 = p.2)
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot
    rw [hdiag] at htot
    have hmul : n * n = n + n * (n - 1) := by
      cases n with
      | zero => omega
      | succ m => simp [Nat.mul_add, Nat.add_mul]; ring
    change (Finset.univ.filter (fun p : Fin n × Fin n => ¬ p.1 = p.2)).card = n * (n - 1)
    omega
  rw [hoff]
  have h2c : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]
    have hev : Even (n * (n - 1)) := Nat.even_mul_pred_self n
    rcases hev with ⟨r, hr⟩
    omega
  omega

private theorem ePairs_length (n : ℕ) : (ePairs n).length = n.choose 2 := by
  have hnd : (ePairs n).Nodup := (nodup_finRange_product n).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  have hset : (ePairs n).toFinset = Finset.univ.filter (fun p : Fin n × Fin n => p.1.val < p.2.val) := by
    ext ⟨a, b⟩; simp [mem_ePairs]
  rw [hset, ← Finset.card_range (n.choose 2)]
  refine Finset.card_bij (fun p _ => p.2.val * (p.2.val - 1) / 2 + p.1.val) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact Finset.mem_range.mpr (pair_lt_choose hp p.2.isLt)
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    obtain ⟨h1, h2⟩ := decode_unique hp₁ hp₂ heq
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  · intro e he
    rw [Finset.mem_range, Nat.choose_two_right] at he
    have hex : ∀ m, e < m * (m - 1) / 2 → ∃ j < m, j * (j - 1) / 2 ≤ e ∧ e < (j + 1) * j / 2 := by
      intro m
      induction m with
      | zero => intro h; simp at h
      | succ m ih =>
        intro hm
        simp only [Nat.add_sub_cancel] at hm
        rw [tri_succ] at hm
        by_cases hlt : e < m * (m - 1) / 2
        · obtain ⟨j, hjm, h1, h2⟩ := ih hlt
          exact ⟨j, by omega, h1, h2⟩
        · refine ⟨m, by omega, by omega, ?_⟩
          rw [tri_succ]; omega
    obtain ⟨j, hjn, h1, h2⟩ := hex n he
    rw [tri_succ] at h2
    refine ⟨(⟨e - j * (j - 1) / 2, by omega⟩, ⟨j, hjn⟩), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · dsimp only; omega

private def kWire (n : ℕ) (a c : Fin n) : ℕ :=
  2 * n.choose 2 + (kPairs n).idxOf (a, c)

private def kGate (n : ℕ) (p : Fin n × Fin n) : Gate :=
  ⟨GateOp.or,
    negW n p.1 p.2 ::
    (List.finRange n).filterMap (fun b' => if b' ≠ p.1 ∧ b' ≠ p.2 then some (posW b' p.2) else none)⟩

private def gGate (n : ℕ) (p : Fin n × Fin n) : Gate :=
  ⟨GateOp.and,
    [posW p.1 p.2, kWire n p.2 p.1] ++
    (ePairs n).filterMap (fun q =>
      if q.1 ≠ p.1 ∧ q.1 ≠ p.2 ∧ q.2 ≠ p.1 ∧ q.2 ≠ p.2 then some (negW n q.1 q.2) else none) ++
    (List.finRange n).filterMap (fun c =>
      if c ≠ p.1 ∧ c ≠ p.2 then some (kWire n p.1 c) else none)⟩

private def triCircuit (n : ℕ) : Circuit :=
  let ks := (kPairs n).map (kGate n)
  let gs := (ePairs n).map (gGate n)
  let out : Gate := ⟨GateOp.or, (List.range (ePairs n).length).map (fun j => 2 * n.choose 2 + (kPairs n).length + j)⟩
  ⟨ks ++ gs ++ [out], 2 * n.choose 2 + (kPairs n).length + (ePairs n).length⟩

private theorem card_filter_getD_eq_count (y : List Bool) :
    (Finset.univ.filter (fun i : Fin y.length => y.getD i.val false = true)).card = y.count true := by
  induction y with
  | nil => simp
  | cons a t ih =>
    have hcard :
        (Finset.univ.filter (fun i : Fin (a :: t).length => (a :: t).getD i.val false = true)).card =
        (if a = true then 1 else 0) +
        (Finset.univ.filter (fun i : Fin t.length => t.getD i.val false = true)).card := by
      simp only [Finset.card_filter, List.length_cons]
      rw [Fin.sum_univ_succ]
      rfl
    rw [hcard, ih]
    cases a <;> simp ; omega

end PEqualNP.Outside.L_clb_859_aux

set_option maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_clb_859 : (
  ∀ (n : ℕ), 3 ≤ n →
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧
      C.depth (2 * n.choose 2) ≤ 3 ∧
      (2 * n.choose 2 ≤ C.output ∧ ∃ g : PEqualNP.CircuitLowerBounds.Gate, C.gates[C.output - 2 * n.choose 2]? = some g ∧ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧
      C.size ≤ 3 * n.choose 2 ∧
      (∀ x : List Bool, x.length = n.choose 2 →
        C.eval (x ++ x.map (fun b => !b)) = true →
        ∃ S : Finset (Fin n), S.card = 3 ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
          x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) ∧
      (∀ x : List Bool, x.length = n.choose 2 → x.count true = 3 →
        (∃ S : Finset (Fin n), S.card = 3 ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
          x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) →
        C.eval (x ++ x.map (fun b => !b)) = true)
  ) := by
  intro n hn
  open PEqualNP.CircuitLowerBounds PEqualNP.Outside.L_clb_859_aux in
  let C := triCircuit n
  let E := n.choose 2
  have hEpos : 1 ≤ E := by
    have : n.choose 2 = n * (n - 1) / 2 := Nat.choose_two_right n
    have : 3 * 2 ≤ n * (n - 1) := Nat.mul_le_mul hn (by omega)
    omega
  have hkLen : (kPairs n).length = 2 * E - 1 := kPairs_length n hn
  have heLen : (ePairs n).length = E := ePairs_length n
  have hCsize : C.gates.length = 3 * E := by
    simp only [C, triCircuit, List.length_append, List.length_map, List.length_singleton, hkLen, heLen]
    omega
  have hkBack : ∀ j (hj : j < (kPairs n).length),
      ∀ w ∈ (kGate n (kPairs n)[j]).inputs, w < 2 * E := by
    intro j hj w hw
    set p := (kPairs n)[j]
    have hp : p.1 ≠ p.2 := (mem_kPairs.mp (List.getElem_mem hj)).1
    simp only [kGate, List.mem_cons, List.mem_filterMap, List.mem_finRange, true_and] at hw
    rcases hw with rfl | ⟨b', hb'⟩
    · simp only [negW, E]; have hlt : edgeIdx p.1.val p.2.val < n.choose 2 := edgeIdx_lt_fin hp; omega
    · split at hb'
      · rename_i hne
        simp only [Option.some.injEq] at hb'
        subst hb'
        simp only [posW, E]
        have hlt : edgeIdx b'.val p.2.val < n.choose 2 := edgeIdx_lt_fin hne.2
        omega
      · cases hb'
  have hgBack : ∀ j (hj : j < (ePairs n).length),
      ∀ w ∈ (gGate n (ePairs n)[j]).inputs, w < 2 * E + (kPairs n).length := by
    intro j hj w hw
    set p := (ePairs n)[j]
    have hp : p.1.val < p.2.val := mem_ePairs.mp (List.getElem_mem hj)
    have hpne : p.1 ≠ p.2 := fun h => by have := congrArg Fin.val h; omega
    simp only [gGate, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_filterMap, List.mem_finRange, true_and] at hw
    rcases hw with ((rfl | rfl) | ⟨q, hq, hqw⟩) | ⟨c, hcw⟩
    · simp only [posW, E]
      have := edgeIdx_lt_fin hpne
      omega
    · have hmem : (p.2, p.1) ∈ kPairs n := by
        rw [mem_kPairs]
        exact ⟨hpne.symm, fun ⟨h1, h2⟩ => by omega⟩
      simp only [kWire, E]
      have := List.idxOf_lt_length_iff.mpr hmem
      omega
    · split at hqw
      · simp only [Option.some.injEq] at hqw
        subst hqw
        have hqlt : q.1.val < q.2.val := mem_ePairs.mp hq
        have hqne : q.1 ≠ q.2 := fun h => by have := congrArg Fin.val h; omega
        simp only [negW, E]
        have := edgeIdx_lt_fin hqne
        omega
      · cases hqw
    · split at hcw
      · rename_i hcne
        simp only [Option.some.injEq] at hcw
        subst hcw
        have hmem : (p.1, c) ∈ kPairs n := by
          rw [mem_kPairs]
          refine ⟨hcne.1.symm, fun ⟨h1, h2⟩ => ?_⟩
          have hb : p.2.val = n - 1 := by omega
          exact hcne.2 (Fin.ext (h2.trans hb.symm))
        simp only [kWire, E]
        have := List.idxOf_lt_length_iff.mpr hmem
        omega
      · cases hcw
  have hCgate_k : ∀ j (hj : j < (kPairs n).length),
      C.gates[j]'(by rw [hCsize]; omega) = kGate n (kPairs n)[j] := by
    intro j hj
    simp only [C, triCircuit]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
      List.getElem_map]
  have hCgate_g : ∀ j (hj : j < (ePairs n).length),
      C.gates[(kPairs n).length + j]'(by rw [hCsize]; omega) = gGate n (ePairs n)[j] := by
    intro j hj
    simp only [C, triCircuit]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp)]
    simp only [List.length_map, Nat.add_sub_cancel_left, List.getElem_map]
  have hCgate_out : C.gates[(kPairs n).length + (ePairs n).length]'(by rw [hCsize]; omega) =
      ⟨GateOp.or, (List.range (ePairs n).length).map (fun j => 2 * E + (kPairs n).length + j)⟩ := by
    simp only [C, triCircuit, E]
    rw [List.getElem_append_right (by simp)]
    simp only [List.length_append, List.length_map, Nat.sub_self, List.getElem_cons_zero]
  refine ⟨C, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [C, triCircuit, List.mem_append, List.mem_map, List.mem_singleton] at hg
    rcases hg with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · have hdep_k : ∀ j (hj : j < (kPairs n).length), (C.depths (2 * E)).getD (2 * E + j) 0 ≤ 1 := by
      intro j hj
      have hjC : j < C.gates.length := by rw [hCsize]; omega
      rw [depths_getD_gate C (2 * E) j hjC (by rw [hCgate_k j hj]; intro w hw; have := hkBack j hj w hw; omega)]
      rw [hCgate_k j hj]
      have h0 : ((kGate n (kPairs n)[j]).inputs.map fun w => (C.depths (2 * E)).getD w 0).foldr max 0 ≤ 0 := by
        apply foldr_max_le
        intro x hx
        rcases List.mem_map.mp hx with ⟨w, hw, rfl⟩
        rw [depths_getD_input C (2 * E) w (hkBack j hj w hw)]
      omega
    have hdep_g : ∀ j (hj : j < (ePairs n).length),
        (C.depths (2 * E)).getD (2 * E + (kPairs n).length + j) 0 ≤ 2 := by
      intro j hj
      have hjC : (kPairs n).length + j < C.gates.length := by rw [hCsize]; omega
      have hidx : 2 * E + (kPairs n).length + j = 2 * E + ((kPairs n).length + j) := by omega
      rw [hidx, depths_getD_gate C (2 * E) ((kPairs n).length + j) hjC
        (by rw [hCgate_g j hj]; intro w hw; have := hgBack j hj w hw; omega)]
      rw [hCgate_g j hj]
      have h1 : ((gGate n (ePairs n)[j]).inputs.map fun w => (C.depths (2 * E)).getD w 0).foldr max 0 ≤ 1 := by
        apply foldr_max_le
        intro x hx
        rcases List.mem_map.mp hx with ⟨w, hw, rfl⟩
        have hwlt := hgBack j hj w hw
        by_cases hlt : w < 2 * E
        · rw [depths_getD_input C (2 * E) w hlt]; omega
        · have hw' : w = 2 * E + (w - 2 * E) := by omega
          rw [hw']
          exact hdep_k (w - 2 * E) (by omega)
      omega
    unfold Circuit.depth
    have hout_idx : C.output = 2 * E + ((kPairs n).length + (ePairs n).length) := by
      simp [C, triCircuit, E]; omega
    rw [hout_idx]
    have hjC : (kPairs n).length + (ePairs n).length < C.gates.length := by rw [hCsize]; omega
    rw [depths_getD_gate C (2 * E) ((kPairs n).length + (ePairs n).length) hjC ?_]
    · rw [hCgate_out]
      dsimp only
      have h2 : (((List.range (ePairs n).length).map (fun j => 2 * E + (kPairs n).length + j)).map
          fun w => (C.depths (2 * E)).getD w 0).foldr max 0 ≤ 2 := by
        apply foldr_max_le
        intro x hx
        rcases List.mem_map.mp hx with ⟨w, hw, rfl⟩
        rcases List.mem_map.mp hw with ⟨j, hj, rfl⟩
        exact hdep_g j (List.mem_range.mp hj)
      omega
    · rw [hCgate_out]
      intro w hw
      rcases List.mem_map.mp hw with ⟨j, hj, rfl⟩
      have hjlt : j < (ePairs n).length := List.mem_range.mp hj
      omega
  · refine ⟨by simp only [C, triCircuit]; omega, ?_⟩
    have hsub : C.output - 2 * E = (kPairs n).length + (ePairs n).length := by
      simp only [C, triCircuit, E]; omega
    rw [hsub]
    have hjC : (kPairs n).length + (ePairs n).length < C.gates.length := by rw [hCsize]; omega
    refine ⟨C.gates[(kPairs n).length + (ePairs n).length]'hjC, List.getElem?_eq_getElem hjC, ?_⟩
    rw [hCgate_out]
  · unfold Circuit.size
    omega
  · intro x hx heval
    set inp := x ++ x.map (fun b => !b)
    have hinpLen : inp.length = 2 * E := by simp [inp, hx, E]; omega
    have hposVal : ∀ u v : Fin n, u ≠ v →
        (C.wires inp).getD (posW u v) false = x.getD (edgeIdx u.val v.val) false := by
      intro u v hne
      have hlt : edgeIdx u.val v.val < E := edgeIdx_lt_fin hne
      rw [wires_getD_input C inp (posW u v) (by simp only [posW, hinpLen]; omega)]
      simp only [posW, inp, List.getD, List.getElem?_append_left (by omega : edgeIdx u.val v.val < x.length)]
    have hnegVal : ∀ u v : Fin n, u ≠ v →
        (C.wires inp).getD (negW n u v) false = !(x.getD (edgeIdx u.val v.val) false) := by
      intro u v hne
      have hlt : edgeIdx u.val v.val < E := edgeIdx_lt_fin hne
      rw [wires_getD_input C inp (negW n u v) (by simp only [negW, hinpLen, E]; omega)]
      simp only [negW, inp, List.getD, List.getElem?_append_right (by omega : x.length ≤ n.choose 2 + edgeIdx u.val v.val),
        hx, Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_eq_getElem (by omega : edgeIdx u.val v.val < x.length),
        Option.map_some, Option.getD_some]
    have hkVal : ∀ (a c : Fin n) (hmem : (a, c) ∈ kPairs n),
        (C.wires inp).getD (kWire n a c) false = true ↔
        x.getD (edgeIdx a.val c.val) false = false ∨
        ∃ b' : Fin n, b' ≠ a ∧ b' ≠ c ∧ x.getD (edgeIdx b'.val c.val) false = true := by
      intro a c hmem
      have hidx_lt : (kPairs n).idxOf (a, c) < (kPairs n).length := List.idxOf_lt_length_iff.mpr hmem
      have hjC : (kPairs n).idxOf (a, c) < C.gates.length := by rw [hCsize]; omega
      have hget : (kPairs n)[(kPairs n).idxOf (a, c)]'hidx_lt = (a, c) := List.getElem_idxOf hidx_lt
      have hkw : kWire n a c = inp.length + (kPairs n).idxOf (a, c) := by simp [kWire, hinpLen, E]
      rw [hkw, wires_getD_gate C inp _ hjC (by rw [hCgate_k _ hidx_lt]; intro w hw; have := hkBack _ hidx_lt w hw; omega)]
      rw [hCgate_k _ hidx_lt, hget]
      simp only [kGate, List.map_cons, eval_or_eq_true, List.mem_cons, List.mem_map, List.mem_filterMap,
        List.mem_finRange, true_and]
      have hne_ac : a ≠ c := (mem_kPairs.mp hmem).1
      constructor
      · rintro ⟨b, rfl | ⟨w, ⟨b', hb'⟩, rfl⟩, hb⟩
        · rw [hnegVal a c hne_ac] at hb
          exact Or.inl (by cases h : x.getD (edgeIdx a.val c.val) false <;> simp_all)
        · split at hb'
          · rename_i hne
            simp only [Option.some.injEq] at hb'
            subst hb'
            rw [hposVal b' c hne.2] at hb
            exact Or.inr ⟨b', hne.1, hne.2, hb⟩
          · cases hb'
      · rintro (hfalse | ⟨b', h1, h2, htrue⟩)
        · refine ⟨_, Or.inl rfl, ?_⟩
          rw [hnegVal a c hne_ac, hfalse]; rfl
        · refine ⟨_, Or.inr ⟨posW b' c, ⟨b', by simp [h1, h2]⟩, rfl⟩, ?_⟩
          rw [hposVal b' c h2]; exact htrue
    unfold Circuit.eval at heval
    have hout_idx : C.output = inp.length + ((kPairs n).length + (ePairs n).length) := by
      simp only [C, triCircuit, hinpLen, E]; omega
    rw [hout_idx, wires_getD_gate C inp ((kPairs n).length + (ePairs n).length) (by rw [hCsize]; omega) ?_] at heval
    · rw [hCgate_out, eval_or_eq_true] at heval
      rcases heval with ⟨_, hmem, rfl⟩
      rcases List.mem_map.mp hmem with ⟨w, hw, hweq⟩
      rcases List.mem_map.mp hw with ⟨j, hj, rfl⟩
      have hjlt : j < (ePairs n).length := List.mem_range.mp hj
      have hg_idx : 2 * E + (kPairs n).length + j = inp.length + ((kPairs n).length + j) := by omega
      rw [hg_idx, wires_getD_gate C inp ((kPairs n).length + j) (by rw [hCsize]; omega)
        (by rw [hCgate_g j hjlt]; intro w' hw'; have := hgBack j hjlt w' hw'; omega)] at hweq
      rw [hCgate_g j hjlt] at hweq
      set p := (ePairs n)[j]
      have hp_lt : p.1.val < p.2.val := mem_ePairs.mp (List.getElem_mem hjlt)
      have hp_ne : p.1 ≠ p.2 := fun h => by have := congrArg Fin.val h; omega
      dsimp only [gGate] at hweq
      rw [eval_and_eq_true] at hweq
      have he_ab : x.getD (edgeIdx p.1.val p.2.val) false = true := by
        have h1 := hweq _ (List.mem_map.mpr ⟨posW p.1 p.2, by simp, rfl⟩)
        rwa [hposVal p.1 p.2 hp_ne] at h1
      have hba_mem : (p.2, p.1) ∈ kPairs n := by
        rw [mem_kPairs]; exact ⟨hp_ne.symm, fun ⟨h1, h2⟩ => by omega⟩
      have hk_ba : (C.wires inp).getD (kWire n p.2 p.1) false = true :=
        hweq _ (List.mem_map.mpr ⟨kWire n p.2 p.1, by simp, rfl⟩)
      have hba_or := (hkVal p.2 p.1 hba_mem).mp hk_ba
      rw [edgeIdx_comm p.2.val p.1.val, he_ab] at hba_or
      rcases hba_or with hfalse | ⟨c, hcb, hca, he_ca⟩
      · cases hfalse
      have hac_mem : (p.1, c) ∈ kPairs n := by
        rw [mem_kPairs]
        refine ⟨hca.symm, fun ⟨h1, h2⟩ => ?_⟩
        have hb : p.2.val = n - 1 := by omega
        exact hcb (Fin.ext (h2.trans hb.symm))
      have hk_ac : (C.wires inp).getD (kWire n p.1 c) false = true := by
        apply hweq _ (List.mem_map.mpr ⟨kWire n p.1 c, ?_, rfl⟩)
        simp only [List.mem_append, List.mem_filterMap, List.mem_finRange, true_and]
        exact Or.inr ⟨c, by simp [hca, hcb]⟩
      have hac_or := (hkVal p.1 c hac_mem).mp hk_ac
      rw [edgeIdx_comm p.1.val c.val, he_ca] at hac_or
      rcases hac_or with hfalse | ⟨b', hb'a, hb'c, he_b'c⟩
      · cases hfalse
      have hb'eq : b' = p.2 := by
        by_contra hb'ne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hb'c) with hlt | hlt
        · have hqmem : (b', c) ∈ ePairs n := mem_ePairs.mpr hlt
          have hneg : (C.wires inp).getD (negW n b' c) false = true := by
            apply hweq _ (List.mem_map.mpr ⟨negW n b' c, ?_, rfl⟩)
            simp only [List.mem_append, List.mem_filterMap]
            exact Or.inl (Or.inr ⟨(b', c), hqmem, by simp [hb'a, hb'ne, hca, hcb]⟩)
          rw [hnegVal b' c hb'c, he_b'c] at hneg
          cases hneg
        · have hqmem : (c, b') ∈ ePairs n := mem_ePairs.mpr hlt
          have hneg : (C.wires inp).getD (negW n c b') false = true := by
            apply hweq _ (List.mem_map.mpr ⟨negW n c b', ?_, rfl⟩)
            simp only [List.mem_append, List.mem_filterMap]
            exact Or.inl (Or.inr ⟨(c, b'), hqmem, by simp [hb'a, hb'ne, hca, hcb]⟩)
          rw [hnegVal c b' hb'c.symm, edgeIdx_comm c.val b'.val, he_b'c] at hneg
          cases hneg
      subst hb'eq
      refine ⟨{p.1, p.2, c}, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hp_ne, hca.symm⟩),
            Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact hcb.symm),
            Finset.card_singleton]
      · intro i hi j hj hij
        rw [← edgeIdx_of_lt hij]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
        rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
        · omega
        · exact he_ab
        · rw [edgeIdx_comm]; exact he_ca
        · rw [edgeIdx_comm]; exact he_ab
        · omega
        · exact he_b'c
        · exact he_ca
        · rw [edgeIdx_comm]; exact he_b'c
        · omega
    · rw [hCgate_out]
      intro w hw
      rcases List.mem_map.mp hw with ⟨j, hj, rfl⟩
      have hjlt : j < (ePairs n).length := List.mem_range.mp hj
      omega
  · intro x hx hcnt ⟨S, hScard, hSclq⟩
    obtain ⟨u₁, u₂, u₃, h12, h13, h23, hS⟩ := Finset.card_eq_three.mp hScard
    have hsorted : ∃ p q r : Fin n, p.val < q.val ∧ q.val < r.val ∧ S = {p, q, r} := by
      have hne12 : u₁.val ≠ u₂.val := Fin.val_ne_of_ne h12
      have hne13 : u₁.val ≠ u₃.val := Fin.val_ne_of_ne h13
      have hne23 : u₂.val ≠ u₃.val := Fin.val_ne_of_ne h23
      rcases lt_or_gt_of_ne hne12 with h1 | h1
      · rcases lt_or_gt_of_ne hne23 with h2 | h2
        · exact ⟨u₁, u₂, u₃, h1, h2, hS⟩
        · rcases lt_or_gt_of_ne hne13 with h3 | h3
          · refine ⟨u₁, u₃, u₂, h3, h2, ?_⟩; rw [hS]; ext z; simp; tauto
          · refine ⟨u₃, u₁, u₂, h3, h1, ?_⟩; rw [hS]; ext z; simp; tauto
      · rcases lt_or_gt_of_ne hne13 with h2 | h2
        · refine ⟨u₂, u₁, u₃, h1, h2, ?_⟩; rw [hS]; ext z; simp; tauto
        · rcases lt_or_gt_of_ne hne23 with h3 | h3
          · refine ⟨u₂, u₃, u₁, h3, h2, ?_⟩; rw [hS]; ext z; simp; tauto
          · refine ⟨u₃, u₂, u₁, h3, h1, ?_⟩; rw [hS]; ext z; simp; tauto
    obtain ⟨p, q, r, hpq, hqr, hS'⟩ := hsorted
    have hpr : p.val < r.val := lt_trans hpq hqr
    have hpq_ne : p ≠ q := fun h => by have := congrArg Fin.val h; omega
    have hpr_ne : p ≠ r := fun h => by have := congrArg Fin.val h; omega
    have hqr_ne : q ≠ r := fun h => by have := congrArg Fin.val h; omega
    have he_pq : x.getD (edgeIdx p.val q.val) false = true := by
      rw [edgeIdx_of_lt hpq]; exact hSclq p (by rw [hS']; simp) q (by rw [hS']; simp) hpq
    have he_pr : x.getD (edgeIdx p.val r.val) false = true := by
      rw [edgeIdx_of_lt hpr]; exact hSclq p (by rw [hS']; simp) r (by rw [hS']; simp) hpr
    have he_qr : x.getD (edgeIdx q.val r.val) false = true := by
      rw [edgeIdx_of_lt hqr]; exact hSclq q (by rw [hS']; simp) r (by rw [hS']; simp) hqr
    have hother_false : ∀ u v : Fin n, u ≠ v →
        edgeIdx u.val v.val ≠ edgeIdx p.val q.val →
        edgeIdx u.val v.val ≠ edgeIdx p.val r.val →
        edgeIdx u.val v.val ≠ edgeIdx q.val r.val →
        x.getD (edgeIdx u.val v.val) false = false := by
      intro u v hne h1 h2 h3
      by_contra htr
      have htrue : x.getD (edgeIdx u.val v.val) false = true := by
        cases h : x.getD (edgeIdx u.val v.val) false <;> simp_all
      let e1 : Fin x.length := ⟨edgeIdx p.val q.val, by rw [hx]; exact edgeIdx_lt_fin hpq_ne⟩
      let e2 : Fin x.length := ⟨edgeIdx p.val r.val, by rw [hx]; exact edgeIdx_lt_fin hpr_ne⟩
      let e3 : Fin x.length := ⟨edgeIdx q.val r.val, by rw [hx]; exact edgeIdx_lt_fin hqr_ne⟩
      let e4 : Fin x.length := ⟨edgeIdx u.val v.val, by rw [hx]; exact edgeIdx_lt_fin hne⟩
      have hne12 : e1 ≠ e2 := fun h => by
        have := (edgeIdx_eq_iff (Fin.val_ne_of_ne hpq_ne) (Fin.val_ne_of_ne hpr_ne)).mp (congrArg Fin.val h); omega
      have hne13 : e1 ≠ e3 := fun h => by
        have := (edgeIdx_eq_iff (Fin.val_ne_of_ne hpq_ne) (Fin.val_ne_of_ne hqr_ne)).mp (congrArg Fin.val h); omega
      have hne23 : e2 ≠ e3 := fun h => by
        have := (edgeIdx_eq_iff (Fin.val_ne_of_ne hpr_ne) (Fin.val_ne_of_ne hqr_ne)).mp (congrArg Fin.val h); omega
      have hne41 : e4 ≠ e1 := fun h => h1 (congrArg Fin.val h)
      have hne42 : e4 ≠ e2 := fun h => h2 (congrArg Fin.val h)
      have hne43 : e4 ≠ e3 := fun h => h3 (congrArg Fin.val h)
      let T : Finset (Fin x.length) := {e4, e1, e2, e3}
      have hTcard : T.card = 4 := by
        simp only [T]
        rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne41, hne42, hne43⟩),
            Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne12, hne13⟩),
            Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact hne23),
            Finset.card_singleton]
      have hTsub : T ⊆ Finset.univ.filter (fun i : Fin x.length => x.getD i.val false = true) := by
        intro i hi
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hi with rfl | rfl | rfl | rfl
        · exact htrue
        · exact he_pq
        · exact he_pr
        · exact he_qr
      have hle := Finset.card_le_card hTsub
      rw [hTcard, card_filter_getD_eq_count x, hcnt] at hle
      omega
    set inp := x ++ x.map (fun b => !b)
    have hinpLen : inp.length = 2 * E := by simp [inp, hx, E]; omega
    have hposVal : ∀ u v : Fin n, u ≠ v →
        (C.wires inp).getD (posW u v) false = x.getD (edgeIdx u.val v.val) false := by
      intro u v hne
      have hlt : edgeIdx u.val v.val < E := edgeIdx_lt_fin hne
      rw [wires_getD_input C inp (posW u v) (by simp only [posW, hinpLen]; omega)]
      simp only [posW, inp, List.getD, List.getElem?_append_left (by omega : edgeIdx u.val v.val < x.length)]
    have hnegVal : ∀ u v : Fin n, u ≠ v →
        (C.wires inp).getD (negW n u v) false = !(x.getD (edgeIdx u.val v.val) false) := by
      intro u v hne
      have hlt : edgeIdx u.val v.val < E := edgeIdx_lt_fin hne
      rw [wires_getD_input C inp (negW n u v) (by simp only [negW, hinpLen, E]; omega)]
      simp only [negW, inp, List.getD, List.getElem?_append_right (by omega : x.length ≤ n.choose 2 + edgeIdx u.val v.val),
        hx, Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_eq_getElem (by omega : edgeIdx u.val v.val < x.length),
        Option.map_some, Option.getD_some]
    have hkVal : ∀ (a c : Fin n) (hmem : (a, c) ∈ kPairs n),
        (C.wires inp).getD (kWire n a c) false = true ↔
        x.getD (edgeIdx a.val c.val) false = false ∨
        ∃ b' : Fin n, b' ≠ a ∧ b' ≠ c ∧ x.getD (edgeIdx b'.val c.val) false = true := by
      intro a c hmem
      have hidx_lt : (kPairs n).idxOf (a, c) < (kPairs n).length := List.idxOf_lt_length_iff.mpr hmem
      have hjC : (kPairs n).idxOf (a, c) < C.gates.length := by rw [hCsize]; omega
      have hget : (kPairs n)[(kPairs n).idxOf (a, c)]'hidx_lt = (a, c) := List.getElem_idxOf hidx_lt
      have hkw : kWire n a c = inp.length + (kPairs n).idxOf (a, c) := by simp [kWire, hinpLen, E]
      rw [hkw, wires_getD_gate C inp _ hjC (by rw [hCgate_k _ hidx_lt]; intro w hw; have := hkBack _ hidx_lt w hw; omega)]
      rw [hCgate_k _ hidx_lt, hget]
      simp only [kGate, List.map_cons, eval_or_eq_true, List.mem_cons, List.mem_map, List.mem_filterMap,
        List.mem_finRange, true_and]
      have hne_ac : a ≠ c := (mem_kPairs.mp hmem).1
      constructor
      · rintro ⟨b, rfl | ⟨w, ⟨b', hb'⟩, rfl⟩, hb⟩
        · rw [hnegVal a c hne_ac] at hb
          exact Or.inl (by cases h : x.getD (edgeIdx a.val c.val) false <;> simp_all)
        · split at hb'
          · rename_i hne
            simp only [Option.some.injEq] at hb'
            subst hb'
            rw [hposVal b' c hne.2] at hb
            exact Or.inr ⟨b', hne.1, hne.2, hb⟩
          · cases hb'
      · rintro (hfalse | ⟨b', h1, h2, htrue⟩)
        · refine ⟨_, Or.inl rfl, ?_⟩
          rw [hnegVal a c hne_ac, hfalse]; rfl
        · refine ⟨_, Or.inr ⟨posW b' c, ⟨b', by simp [h1, h2]⟩, rfl⟩, ?_⟩
          rw [hposVal b' c h2]; exact htrue
    have hpq_mem : (p, q) ∈ ePairs n := mem_ePairs.mpr hpq
    set j := (ePairs n).idxOf (p, q)
    have hjlt : j < (ePairs n).length := List.idxOf_lt_length_iff.mpr hpq_mem
    have hget_pq : (ePairs n)[j]'hjlt = (p, q) := List.getElem_idxOf hjlt
    have hg_true : (C.wires inp).getD (2 * E + (kPairs n).length + j) false = true := by
      have hg_idx : 2 * E + (kPairs n).length + j = inp.length + ((kPairs n).length + j) := by omega
      rw [hg_idx, wires_getD_gate C inp ((kPairs n).length + j) (by rw [hCsize]; omega)
        (by rw [hCgate_g j hjlt]; intro w hw; have := hgBack j hjlt w hw; omega)]
      rw [hCgate_g j hjlt, hget_pq]
      dsimp only [gGate]
      rw [eval_and_eq_true]
      intro b hb
      rcases List.mem_map.mp hb with ⟨w, hw, rfl⟩
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_filterMap, List.mem_finRange, true_and] at hw
      rcases hw with ((rfl | rfl) | ⟨u, hu, huw⟩) | ⟨c, hcw⟩
      · rw [hposVal p q hpq_ne]; exact he_pq
      · have hqp_mem : (q, p) ∈ kPairs n := by
          rw [mem_kPairs]; exact ⟨hpq_ne.symm, fun ⟨h1, h2⟩ => by omega⟩
        rw [hkVal q p hqp_mem]
        exact Or.inr ⟨r, hqr_ne.symm, hpr_ne.symm, by rw [edgeIdx_comm]; exact he_pr⟩
      · split at huw
        · rename_i hdisj
          simp only [Option.some.injEq] at huw
          subst huw
          have hult := mem_ePairs.mp hu
          have hune : u.1 ≠ u.2 := fun h => by have := congrArg Fin.val h; omega
          rw [hnegVal u.1 u.2 hune]
          have hf : x.getD (edgeIdx u.1.val u.2.val) false = false := by
            apply hother_false u.1 u.2 hune
            · intro h; rcases (edgeIdx_eq_iff (Fin.val_ne_of_ne hune) (Fin.val_ne_of_ne hpq_ne)).mp h with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact hdisj.1 (Fin.ext h1)
              · exact hdisj.2.2.1 (Fin.ext h2)
            · intro h; rcases (edgeIdx_eq_iff (Fin.val_ne_of_ne hune) (Fin.val_ne_of_ne hpr_ne)).mp h with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact hdisj.1 (Fin.ext h1)
              · exact hdisj.2.2.1 (Fin.ext h2)
            · intro h; rcases (edgeIdx_eq_iff (Fin.val_ne_of_ne hune) (Fin.val_ne_of_ne hqr_ne)).mp h with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact hdisj.2.1 (Fin.ext h1)
              · exact hdisj.2.2.2 (Fin.ext h2)
          rw [hf]; rfl
        · cases huw
      · split at hcw
        · rename_i hcne
          simp only [Option.some.injEq] at hcw
          subst hcw
          have hpc_mem : (p, c) ∈ kPairs n := by
            rw [mem_kPairs]; refine ⟨hcne.1.symm, fun ⟨h1, h2⟩ => ?_⟩
            have hq : q.val = n - 1 := by omega
            exact hcne.2 (Fin.ext (h2.trans hq.symm))
          rw [hkVal p c hpc_mem]
          by_cases hcr : c = r
          · subst hcr
            exact Or.inr ⟨q, hpq_ne.symm, hqr_ne, he_qr⟩
          · refine Or.inl ?_
            apply hother_false p c hcne.1.symm
            · intro h; rcases (edgeIdx_eq_iff (Fin.val_ne_of_ne hcne.1.symm) (Fin.val_ne_of_ne hpq_ne)).mp h with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact hcne.2 (Fin.ext h2)
              · exact hpq_ne (Fin.ext h1)
            · intro h; rcases (edgeIdx_eq_iff (Fin.val_ne_of_ne hcne.1.symm) (Fin.val_ne_of_ne hpr_ne)).mp h with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact hcr (Fin.ext h2)
              · exact hpr_ne (Fin.ext h1)
            · intro h; rcases (edgeIdx_eq_iff (Fin.val_ne_of_ne hcne.1.symm) (Fin.val_ne_of_ne hqr_ne)).mp h with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hpq_ne (Fin.ext h1)
              · exact hpr_ne (Fin.ext h1)
        · cases hcw
    unfold Circuit.eval
    have hout_idx : C.output = inp.length + ((kPairs n).length + (ePairs n).length) := by
      simp only [C, triCircuit, hinpLen, E]; omega
    rw [hout_idx, wires_getD_gate C inp ((kPairs n).length + (ePairs n).length) (by rw [hCsize]; omega) ?_]
    · rw [hCgate_out, eval_or_eq_true]
      refine ⟨true, ?_, rfl⟩
      rw [← hg_true]
      exact List.mem_map.mpr ⟨2 * E + (kPairs n).length + j,
        List.mem_map.mpr ⟨j, List.mem_range.mpr hjlt, rfl⟩, rfl⟩
    · rw [hCgate_out]
      intro w hw
      rcases List.mem_map.mp hw with ⟨k, hk, rfl⟩
      have hklt : k < (ePairs n).length := List.mem_range.mp hk
      omega
