import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_810

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem two_mul_mul_pred_div_two : ∀ k : ℕ, 2 * (k * (k - 1) / 2) = k * (k - 1) := by
  intro k
  have heven : ∃ q : ℕ, k * (k - 1) = 2 * q := by
    induction k with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      rcases ih with ⟨q, hq⟩
      cases k with
      | zero => exact ⟨0, rfl⟩
      | succ m =>
        refine ⟨q + m + 1, ?_⟩
        have h1 : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by
          rw [Nat.succ_mul, Nat.mul_succ]
          omega
        rw [Nat.add_sub_cancel, h1]
        have hqm : (m + 1) * m = 2 * q := by simpa [Nat.add_sub_cancel] using hq
        rw [hqm]
        omega
  rcases heven with ⟨q, hq⟩
  rw [hq, Nat.mul_div_right _ (by decide)]

theorem edge_idx_lt {N : ℕ} (i j : Fin N) (hij : (i : ℕ) < (j : ℕ)) :
    (j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ) < N * (N - 1) / 2 := by
  have hj1 : 1 ≤ (j : ℕ) := by omega
  have hjN : (j : ℕ) + 1 ≤ N := j.isLt
  have hN1 : (j : ℕ) ≤ N - 1 := by omega
  have hmul : (j : ℕ) * ((j : ℕ) + 1) ≤ N * (N - 1) := by
    calc (j : ℕ) * ((j : ℕ) + 1) ≤ (N - 1) * N := Nat.mul_le_mul hN1 hjN
      _ = N * (N - 1) := Nat.mul_comm _ _
  have h2j := two_mul_mul_pred_div_two (j : ℕ)
  have h2N := two_mul_mul_pred_div_two N
  have hpred : (j : ℕ) * ((j : ℕ) - 1) + 2 * (j : ℕ) = (j : ℕ) * ((j : ℕ) + 1) := by
    cases hj : (j : ℕ) with
    | zero => omega
    | succ m =>
      rw [Nat.add_sub_cancel]
      calc (m + 1) * m + 2 * (m + 1)
          = (m + 1) * m + (m + 1) + (m + 1) := by omega
        _ = (m + 1) * (m + 1) + (m + 1) := by rw [← Nat.mul_succ]
        _ = (m + 1) * (m + 1 + 1) := (Nat.mul_succ _ _).symm
  have h2lt : 2 * ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) + 2 ≤ 2 * (N * (N - 1) / 2) := by
    calc 2 * ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) + 2
        = (j : ℕ) * ((j : ℕ) - 1) + 2 * (i : ℕ) + 2 := by rw [Nat.mul_add, h2j]
      _ ≤ (j : ℕ) * ((j : ℕ) - 1) + 2 * (j : ℕ) := by omega
      _ = (j : ℕ) * ((j : ℕ) + 1) := hpred
      _ ≤ N * (N - 1) := hmul
      _ = 2 * (N * (N - 1) / 2) := h2N.symm
  omega

def stepWire (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem stepWire_getD_last (w : List Bool) (g : Gate) :
    (stepWire w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [stepWire, List.getD_eq_getElem?_getD]

def chainGates (op : GateOp) : ℕ → ℕ → List ℕ → List Gate × ℕ
  | _, acc, [] => ([], acc)
  | base, acc, u :: rest =>
    let g : Gate := ⟨op, [acc, u]⟩
    let (gs, out) := chainGates op (base + 1) base rest
    (g :: gs, out)

theorem chainGates_length (op : GateOp) (base acc : ℕ) (ws : List ℕ) :
    (chainGates op base acc ws).1.length = ws.length := by
  induction ws generalizing base acc with
  | nil => rfl
  | cons u rest ih =>
    simp [chainGates, ih]

theorem chainGates_gates (op : GateOp) (base acc : ℕ) (ws : List ℕ) :
    ∀ g ∈ (chainGates op base acc ws).1, g.op = op ∧ g.inputs.length = 2 := by
  induction ws generalizing base acc with
  | nil => simp [chainGates]
  | cons u rest ih =>
    intro g hg
    simp only [chainGates, List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact ⟨rfl, rfl⟩
    · exact ih (base + 1) base g hg

theorem list_any_congr {α : Type*} (l : List α) {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.any_cons]
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem chainGates_or_eval (base acc : ℕ) (ws : List ℕ) (w : List Bool)
    (hw : w.length = base) (hacc : acc < base) (hws : ∀ u ∈ ws, u < base) :
    ((chainGates GateOp.or base acc ws).1.foldl stepWire w).getD
      (chainGates GateOp.or base acc ws).2 false =
    (w.getD acc false || ws.any (fun u => w.getD u false)) := by
  induction ws generalizing base acc w with
  | nil => simp [chainGates]
  | cons u rest ih =>
    have hu : u < base := hws u (by simp)
    let g : Gate := ⟨GateOp.or, [acc, u]⟩
    let w' := stepWire w g
    have hw' : w'.length = base + 1 := by
      simp [w', stepWire, hw]
    have hrest : ∀ v ∈ rest, v < base + 1 := fun v hv => by
      have := hws v (by simp [hv])
      omega
    have hget_last : w'.getD base false = (w.getD acc false || w.getD u false) := by
      have h1 := stepWire_getD_last w g
      rw [hw] at h1
      simpa [w', g, GateOp.eval] using h1
    have hget_rest : ∀ v ∈ rest, w'.getD v false = w.getD v false := fun v hv => by
      have hv_lt : v < w.length := by rw [hw]; exact hws v (by simp [hv])
      simp [w', stepWire, List.getD_eq_getElem?_getD, List.getElem?_append_left hv_lt]
    simp only [chainGates, List.foldl_cons]
    rw [ih (base + 1) base w' hw' (by omega) hrest, hget_last]
    have hany : rest.any (fun v => w'.getD v false) = rest.any (fun v => w.getD v false) :=
      list_any_congr rest fun v hv => hget_rest v hv
    rw [hany]
    simp [Bool.or_assoc]

def pairWires : ℕ → List ℕ
  | 0 => []
  | j + 1 => pairWires j ++ (List.range j).map (fun i => j * (j - 1) / 2 + i)

theorem pairWires_length (m : ℕ) : (pairWires m).length = m * (m - 1) / 2 := by
  induction m with
  | zero => rfl
  | succ j ih =>
    simp only [pairWires, List.length_append, List.length_map, List.length_range, ih]
    have h2j := two_mul_mul_pred_div_two j
    have h2j1 := two_mul_mul_pred_div_two (j + 1)
    have heq : (j + 1) * ((j + 1) - 1) = j * (j - 1) + 2 * j := by
      cases j with
      | zero => rfl
      | succ n =>
        simp only [Nat.add_sub_cancel]
        ring
    omega

theorem mem_pairWires {m w : ℕ} :
    w ∈ pairWires m ↔ ∃ i j, i < j ∧ j < m ∧ w = j * (j - 1) / 2 + i := by
  induction m with
  | zero => simp [pairWires]
  | succ k ih =>
    simp only [pairWires, List.mem_append, List.mem_map, List.mem_range, ih]
    constructor
    · rintro (⟨i, j, hij, hjk, rfl⟩ | ⟨i, hik, rfl⟩)
      · exact ⟨i, j, hij, by omega, rfl⟩
      · exact ⟨i, k, hik, by omega, rfl⟩
    · rintro ⟨i, j, hij, hjk, rfl⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hjk) with hlt | rfl
      · exact Or.inl ⟨i, j, hij, hlt, rfl⟩
      · exact Or.inr ⟨i, hij, rfl⟩

theorem pairWires_lt {m q w : ℕ} (hmq : m ≤ q) (hw : w ∈ pairWires m) :
    w < q * (q - 1) / 2 := by
  rcases mem_pairWires.1 hw with ⟨i, j, hij, hjm, rfl⟩
  have hij_fin : (⟨i, by omega⟩ : Fin q).val < (⟨j, by omega⟩ : Fin q).val := hij
  exact edge_idx_lt ⟨i, by omega⟩ ⟨j, by omega⟩ hij_fin

end PEqualNP.Outside.L_clb_810

open PEqualNP.Outside.L_clb_810

theorem PEqualNP.Outside.L_clb_810 : (
  ∀ (q k c : ℕ), 2 ≤ k → k ≤ q →
    ∃ D : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 D ∧
      D.size ≤ (q - k + 2) * (q - k + 1) / 2 ∧
      (∀ x : Fin (q * (q - 1) / 2) → Bool,
        (∃ K : Finset (Fin q), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) →
          (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) →
        D.eval (List.ofFn x) = true) ∧
      ∃ S : Finset (Fin q → Fin c), S.card + c ^ (k - 1) ≤ c ^ q ∧
        ∀ χ : Fin q → Fin c, χ ∉ S → ∀ x : Fin (q * (q - 1) / 2) → Bool,
          (∀ i j : Fin q, (i : ℕ) < (j : ℕ) →
            (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = decide (χ i ≠ χ j)) →
          D.eval (List.ofFn x) = false
  ) := by
  intro q k c hk2 hkq
  let m := q - k + 2
  let N := q * (q - 1) / 2
  have hm2 : 2 ≤ m := by omega
  have hmq : m ≤ q := by omega
  have hm_pred : m - 1 = q - k + 1 := by omega
  have hp_len : (pairWires m).length = m * (m - 1) / 2 := pairWires_length m
  have hp_pos : 0 < (pairWires m).length := by
    rw [hp_len]
    have h2 : 2 ≤ m * (m - 1) := by
      have : 1 ≤ m - 1 := by omega
      calc 2 = 2 * 1 := rfl
        _ ≤ m * (m - 1) := Nat.mul_le_mul hm2 this
    omega
  cases hp : pairWires m with
  | nil =>
    rw [hp] at hp_pos
    exact absurd hp_pos (by decide)
  | cons w₀ rest =>
    let ch := chainGates PEqualNP.CircuitLowerBounds.GateOp.or N w₀ rest
    let D : PEqualNP.CircuitLowerBounds.Circuit := ⟨ch.1, ch.2⟩
    refine ⟨D, ?_, ?_, ?_, ?_⟩
    · intro g hg
      have hg' := chainGates_gates PEqualNP.CircuitLowerBounds.GateOp.or N w₀ rest g hg
      exact ⟨Or.inr hg'.1, by omega⟩
    · change ch.1.length ≤ m * (q - k + 1) / 2
      rw [chainGates_length, ← hm_pred]
      have hlen' : rest.length + 1 = m * (m - 1) / 2 := by
        simpa [hp] using hp_len
      omega
    · have heval : ∀ x : Fin N → Bool,
          D.eval (List.ofFn x) = (pairWires m).any (fun w => (List.ofFn x).getD w false) := by
        intro x
        have hw₀ : w₀ < N := pairWires_lt hmq (by rw [hp]; exact List.mem_cons_self)
        have hrest : ∀ u ∈ rest, u < N := fun u hu =>
          pairWires_lt hmq (by rw [hp]; exact List.mem_cons_of_mem w₀ hu)
        have hch := chainGates_or_eval N w₀ rest (List.ofFn x) List.length_ofFn hw₀ hrest
        change ((ch.1.foldl stepWire (List.ofFn x)).getD ch.2 false) = _
        rw [hch, hp, List.any_cons]
      intro x ⟨K, hKcard, hKedge⟩
      rw [heval x, List.any_eq_true]
      let A : Finset (Fin q) := Finset.univ.map
        ⟨fun u : Fin m => ⟨u.val, lt_of_lt_of_le u.isLt hmq⟩,
         fun u v h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      have hAcard : A.card = m := by simp [A]
      have hAK_inter : 1 < (A ∩ K).card := by
        have h1 := Finset.card_union_add_card_inter A K
        have h2 : (A ∪ K).card ≤ q := by
          simpa using Finset.card_le_univ (A ∪ K)
        omega
      rcases Finset.one_lt_card.1 hAK_inter with ⟨a, ha, b, hb, hab⟩
      have h_pair : ∃ i ∈ A ∩ K, ∃ j ∈ A ∩ K, (i : ℕ) < (j : ℕ) := by
        rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hlt
        · exact ⟨a, ha, b, hb, hlt⟩
        · exact ⟨b, hb, a, ha, hlt⟩
      rcases h_pair with ⟨i, hi, j, hj, hij⟩
      have hiA : i ∈ A := (Finset.mem_inter.1 hi).1
      have hiK : i ∈ K := (Finset.mem_inter.1 hi).2
      have hjA : j ∈ A := (Finset.mem_inter.1 hj).1
      have hjK : j ∈ K := (Finset.mem_inter.1 hj).2
      have him : (i : ℕ) < m := by
        rcases Finset.mem_map.1 hiA with ⟨u, _, rfl⟩
        exact u.isLt
      have hjm : (j : ℕ) < m := by
        rcases Finset.mem_map.1 hjA with ⟨u, _, rfl⟩
        exact u.isLt
      refine ⟨(j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ), ?_, ?_⟩
      · exact mem_pairWires.2 ⟨(i : ℕ), (j : ℕ), hij, hjm, rfl⟩
      · exact hKedge i hiK j hjK hij
    · have heval : ∀ x : Fin N → Bool,
          D.eval (List.ofFn x) = (pairWires m).any (fun w => (List.ofFn x).getD w false) := by
        intro x
        have hw₀ : w₀ < N := pairWires_lt hmq (by rw [hp]; exact List.mem_cons_self)
        have hrest : ∀ u ∈ rest, u < N := fun u hu =>
          pairWires_lt hmq (by rw [hp]; exact List.mem_cons_of_mem w₀ hu)
        have hch := chainGates_or_eval N w₀ rest (List.ofFn x) List.length_ofFn hw₀ hrest
        change ((ch.1.foldl stepWire (List.ofFn x)).getD ch.2 false) = _
        rw [hch, hp, List.any_cons]
      let embed : (Fin c × (Fin (k - 2) → Fin c)) ↪ (Fin q → Fin c) :=
        { toFun := fun p v =>
            if hv : (v : ℕ) < m then p.1 else p.2 ⟨(v : ℕ) - m, by omega⟩
          inj' := by
            intro p₁ p₂ h
            have h1 : p₁.1 = p₂.1 := by
              have hv0 := congrFun h ⟨0, by omega⟩
              simpa [show (0 : ℕ) < m by omega] using hv0
            have h2 : p₁.2 = p₂.2 := by
              funext t
              have hvt := congrFun h ⟨m + t.val, by omega⟩
              have hnot : ¬ m + t.val < m := by omega
              have hsub : m + t.val - m = t.val := by omega
              simpa [hnot, hsub] using hvt
            exact Prod.ext h1 h2 }
      let G : Finset (Fin q → Fin c) := Finset.univ.map embed
      let S : Finset (Fin q → Fin c) := Finset.univ \ G
      refine ⟨S, ?_, ?_⟩
      · have hG_card : G.card = c ^ (k - 1) := by
          have hcard : G.card = c * c ^ (k - 2) := by
            simp [G]
          rw [hcard, show k - 1 = (k - 2) + 1 by omega, pow_succ, Nat.mul_comm]
        have h_union : S ∪ G = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ G)
        have h_disj : Disjoint S G := Finset.disjoint_left.2 (fun _ hx => (Finset.mem_sdiff.1 hx).2)
        have h_sum := Finset.card_union_of_disjoint h_disj
        simp only [h_union, Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at h_sum
        omega
      · intro χ hχS x hx
        have hχG : χ ∈ G := by
          have hmem : χ ∈ (Finset.univ : Finset (Fin q → Fin c)) := Finset.mem_univ χ
          by_contra hnot
          exact hχS (Finset.mem_sdiff.2 ⟨hmem, hnot⟩)
        rcases Finset.mem_map.1 hχG with ⟨⟨col0, r⟩, _, rfl⟩
        rw [heval x, List.any_eq_false]
        intro w hw
        rcases mem_pairWires.1 hw with ⟨i, j, hij, hjm, rfl⟩
        have him : i < m := by omega
        have hiq : i < q := by omega
        have hjq : j < q := by omega
        rw [hx ⟨i, hiq⟩ ⟨j, hjq⟩ hij]
        have heqi : embed (col0, r) ⟨i, hiq⟩ = col0 := dite_eq_left him
        have heqj : embed (col0, r) ⟨j, hjq⟩ = col0 := dite_eq_left hjm
        simp [heqi, heqj]
