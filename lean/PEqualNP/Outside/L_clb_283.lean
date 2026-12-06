import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_283

open PEqualNP.CircuitLowerBounds

def isStar (v s : ℕ) : Bool :=
  (List.range v).any (fun j => decide (0 < j ∧ s = j * (j - 1) / 2))

def gt (v m s : ℕ) : Gate :=
  if isStar v s = true then ⟨GateOp.or, [m + s]⟩ else ⟨GateOp.or, [m + s, s]⟩

def acc (v : ℕ) (L : List Bool) (t : ℕ) : Bool :=
  (List.range t).any (fun s => !isStar v s && L.getD s false)

def circ (v m : ℕ) : Circuit :=
  ⟨⟨GateOp.or, []⟩ :: (List.range m).map (gt v m), m + m⟩

theorem wires_eq (v m : ℕ) (L : List Bool) (hL : L.length = m) :
    ∀ t, t ≤ m →
    (⟨GateOp.or, []⟩ :: (List.range t).map (gt v m)).foldl
      (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) L
      = L ++ (List.range (t + 1)).map (acc v L) := by
  intro t
  induction t with
  | zero =>
    intro _
    simp [GateOp.eval, acc]
  | succ t ih =>
    intro ht
    rw [List.range_succ (n := t), List.map_append, ← List.cons_append, List.foldl_append,
      ih (by omega)]
    have h1 : (L ++ List.map (acc v L) (List.range (t + 1))).getD (m + t) false = acc v L t := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
      simp [hL]
    have h2 : (L ++ List.map (acc v L) (List.range (t + 1))).getD t false = L.getD t false := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
        List.getD_eq_getElem?_getD]
    rw [List.range_succ (n := t + 1), List.map_append]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, List.append_assoc]
    congr 2
    have hacc : acc v L (t + 1) = (acc v L t || (!isStar v t && L.getD t false)) := by
      simp [acc, List.range_succ, List.any_append]
    rw [hacc]
    unfold gt
    split_ifs with hs
    · simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons,
        List.any_nil, id, h1, hs]
      simp
    · simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons,
        List.any_nil, id, h1, h2, hs]
      simp

theorem eval_circ (v m : ℕ) (L : List Bool) (hL : L.length = m) :
    (circ v m).eval L = acc v L m := by
  unfold Circuit.eval Circuit.wires circ
  simp only
  rw [wires_eq v m L hL m le_rfl, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega)]
  simp [hL]

theorem tri_mono {a b : ℕ} (h : a ≤ b) : a * (a - 1) / 2 ≤ b * (b - 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

theorem not_tri (i j j' : ℕ) (hi : 0 < i) (hij : i < j) :
    j * (j - 1) / 2 + i ≠ j' * (j' - 1) / 2 := by
  intro h
  rcases Nat.lt_or_ge j j' with hj | hj
  · have h3 : (j + 1) * j / 2 ≤ j' * (j' - 1) / 2 := by
      have := tri_mono (a := j + 1) (b := j') hj
      simpa using this
    have h4 : (j + 1) * j / 2 = j * (j - 1) / 2 + j := by
      have : (j + 1) * j = j * (j - 1) + j * 2 := by
        rcases j with _ | j
        · simp
        · simp; ring
      rw [this, Nat.add_mul_div_right _ _ (by norm_num)]
    omega
  · have := tri_mono hj
    omega

end PEqualNP.Outside.L_clb_283

theorem PEqualNP.Outside.L_clb_283 :
∀ v k : ℕ, 0 < v → 3 ≤ k → ∃ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 D ∧ D.size ≤ v * (v - 1) / 2 + 1 ∧
  (∀ x : Fin (v * (v - 1) / 2) → Bool, (fun (x : Fin (v * (v - 1) / 2) → Bool) => ∃ S : Finset (Fin v), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) x → D.eval (List.ofFn x) = true) ∧
  ∀ x : Fin (v * (v - 1) / 2) → Bool, (∀ e, x e = true → ∃ j : Fin v, 0 < j.val ∧ e.val = j.val * (j.val - 1) / 2) → D.eval (List.ofFn x) = false := by
  open PEqualNP.Outside.L_clb_283 in
  intro v k _ hk
  refine ⟨circ v (v * (v - 1) / 2), ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [circ, List.mem_cons, List.mem_map, List.mem_range] at hg
    rcases hg with rfl | ⟨s, _, rfl⟩
    · simp
    · unfold gt
      split_ifs <;> simp
  · simp [circ, PEqualNP.CircuitLowerBounds.Circuit.size]
  · intro x hx
    obtain ⟨S, hS, hcl⟩ := hx
    rw [eval_circ v _ _ (by simp)]

    have hcard : 2 ≤ (S.filter (fun a : Fin v => (a : ℕ) ≠ 0)).card := by
      have h0 : (S.filter (fun a : Fin v => ¬ ((a : ℕ) ≠ 0))).card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro a ha b hb
        simp only [Finset.mem_filter, not_not] at ha hb
        exact Fin.ext (by omega)
      have := Finset.card_filter_add_card_filter_not (s := S) (fun a : Fin v => (a : ℕ) ≠ 0)
      omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (S.filter (fun a : Fin v => (a : ℕ) ≠ 0)).card)
    simp only [Finset.mem_filter] at ha hb
    have key : ∀ i j : Fin v, i ∈ S → j ∈ S → (i : ℕ) ≠ 0 → (i : ℕ) < (j : ℕ) →
        acc v (List.ofFn x) (v * (v - 1) / 2) = true := by
      intro i j hi hj hi0 hij
      have he := hcl i hi j hj hij
      have hlt : (j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ) < v * (v - 1) / 2 := by
        by_contra hc
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)] at he
        simp at he
      unfold acc
      rw [List.any_eq_true]
      refine ⟨_, List.mem_range.mpr hlt, ?_⟩
      have hns : isStar v ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) = false := by
        unfold isStar
        rw [List.any_eq_false]
        intro j' _ h
        simp only [decide_eq_true_eq] at h
        exact not_tri i j j' (by omega) hij h.2
      simp only [hns, Bool.not_false, Bool.true_and]
      exact he
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
    · exact key a b ha.1 hb.1 ha.2 h
    · exact key b a hb.1 ha.1 hb.2 h
  · intro x hx
    rw [eval_circ v _ _ (by simp)]
    unfold acc
    rw [List.any_eq_false]
    intro s hs
    rw [List.mem_range] at hs
    have hg : (List.ofFn x).getD s false = x ⟨s, hs⟩ := by
      rw [List.getD_eq_getElem?_getD]; simp [hs]
    rw [hg]
    cases hxs : x ⟨s, hs⟩
    · simp
    · obtain ⟨j, hj0, hj⟩ := hx _ hxs
      have : isStar v s = true := by
        unfold isStar
        rw [List.any_eq_true]
        exact ⟨j.val, List.mem_range.mpr j.isLt, by simpa [hj0] using hj⟩
      simp [this]
