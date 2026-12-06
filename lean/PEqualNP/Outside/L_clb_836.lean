import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_836

open PEqualNP.CircuitLowerBounds

theorem getD_map_range (val : ℕ → Bool) (M i : ℕ) :
    ((List.range M).map val).getD i false = if i < M then val i else false := by
  by_cases h : i < M
  · rw [if_pos h, List.getD_eq_getElem _ _ (by simpa using h)]
    simp
  · rw [if_neg h, List.getD_eq_default _ _ (by simpa using h)]

theorem wires_range (G : ℕ → Gate) (x : List Bool) (n : ℕ) (hx : x.length = n) (val : ℕ → Bool)
    (hin : ∀ i, i < n → val i = x.getD i false) :
    ∀ N, (∀ g, g < N → val (n + g) =
        (G g).op.eval ((G g).inputs.map (fun i => if i < n + g then val i else false))) →
      ((List.range N).map G).foldl
        (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x
        = (List.range (n + N)).map val := by
  subst hx
  intro N
  induction N with
  | zero =>
    intro _
    simp only [List.range_zero, List.map_nil, List.foldl_nil, Nat.add_zero]
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      rw [List.getElem_map, List.getElem_range, hin i h1, List.getD_eq_getElem _ _ h1]
  | succ N ih =>
    intro hg
    have ih' := ih (fun g hgN => hg g (Nat.lt_succ_of_lt hgN))
    have hf : (fun i => ((List.range (x.length + N)).map val).getD i false)
        = (fun i => if i < x.length + N then val i else false) :=
      funext (fun i => getD_map_range val _ i)
    rw [List.range_succ, List.map_append, List.foldl_append, ih']
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    rw [hf, ← hg N (Nat.lt_succ_self N), ← Nat.add_assoc, List.range_succ, List.map_append]
    rfl

theorem foldr_max_succ_le (l : List ℕ) (B : ℕ) (h1 : 1 ≤ B) (h : ∀ a ∈ l, a + 1 ≤ B) :
    l.foldr max 0 + 1 ≤ B := by
  induction l with
  | nil => simpa using h1
  | cons a t ih =>
    have h2 := ih (fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))
    have h3 := h a (by simp)
    simp only [List.foldr_cons]
    rcases Nat.le_total a (List.foldr max 0 t) with h4 | h4
    · rw [Nat.max_eq_right h4]; exact h2
    · rw [Nat.max_eq_left h4]; exact h3

theorem dstep_bound (lv : ℕ → ℕ) (g : Gate) (D : List ℕ) (M : ℕ) (hl : D.length = M)
    (hb : ∀ w, D.getD w 0 ≤ lv w) (hpos : 1 ≤ lv M)
    (hg : ∀ i ∈ g.inputs, i < M → lv i + 1 ≤ lv M) :
    (D ++ [(g.inputs.map fun i => D.getD i 0).foldr max 0 + 1]).length = M + 1 ∧
      ∀ w, (D ++ [(g.inputs.map fun i => D.getD i 0).foldr max 0 + 1]).getD w 0 ≤ lv w := by
  subst hl
  have hv : (g.inputs.map fun i => D.getD i 0).foldr max 0 + 1 ≤ lv D.length := by
    apply foldr_max_succ_le _ _ hpos
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    by_cases h : i < D.length
    · have h5 := hb i
      have h6 := hg i hi h
      omega
    · rw [List.getD_eq_default _ _ (by omega)]
      omega
  refine ⟨by simp, ?_⟩
  intro w
  rcases Nat.lt_trichotomy w D.length with h | h | h
  · rw [List.getD_append _ _ _ _ h]
    exact hb w
  · subst h
    rw [List.getD_append_right _ _ _ _ (Nat.le_refl _), Nat.sub_self]
    exact hv
  · rw [List.getD_eq_default _ _ (by simp; omega)]
    exact Nat.zero_le _

theorem depths_range (G : ℕ → Gate) (n : ℕ) (lv : ℕ → ℕ) :
    ∀ N, (∀ g, g < N → 1 ≤ lv (n + g)) →
      (∀ g, g < N → ∀ i ∈ (G g).inputs, i < n + g → lv i + 1 ≤ lv (n + g)) →
      (((List.range N).map G).foldl
        (fun d g => d ++ [(g.inputs.map fun i => d.getD i 0).foldr max 0 + 1])
        (List.replicate n 0)).length = n + N ∧
      ∀ w, (((List.range N).map G).foldl
        (fun d g => d ++ [(g.inputs.map fun i => d.getD i 0).foldr max 0 + 1])
        (List.replicate n 0)).getD w 0 ≤ lv w := by
  intro N
  induction N with
  | zero =>
    intro _ _
    simp only [List.range_zero, List.map_nil, List.foldl_nil, Nat.add_zero]
    refine ⟨by simp, ?_⟩
    intro w
    by_cases h : w < n
    · rw [List.getD_replicate _ h]
      exact Nat.zero_le _
    · rw [List.getD_eq_default _ _ (by simp; omega)]
      exact Nat.zero_le _
  | succ N ih =>
    intro hpos hg
    obtain ⟨hl, hb⟩ := ih (fun g h => hpos g (Nat.lt_succ_of_lt h))
      (fun g h => hg g (Nat.lt_succ_of_lt h))
    rw [List.range_succ, List.map_append, List.foldl_append]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    exact dstep_bound lv (G N) _ (n + N) hl hb (hpos N (Nat.lt_succ_self N))
      (hg N (Nat.lt_succ_self N))

theorem count_map_filter (p : ℕ → Bool) (l : List ℕ) :
    (l.map p).count true = (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons h t ih =>
    rw [List.map_cons, List.count_cons, ih]
    cases hp : p h <;> simp [hp]

theorem four_count (a b : ℕ → Bool) (l : List ℕ) :
    (l.map (fun i => a i || b i)).count true + (l.map (fun i => !a i)).count true
      + (l.map (fun i => !b i)).count true + (l.map (fun i => a i && b i)).count true
      = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons h t ih =>
    simp only [List.map_cons, List.count_cons, List.length_cons]
    generalize (List.map (fun i => a i || b i) t).count true = c1 at ih ⊢
    generalize (List.map (fun i => !a i) t).count true = c2 at ih ⊢
    generalize (List.map (fun i => !b i) t).count true = c3 at ih ⊢
    generalize (List.map (fun i => a i && b i) t).count true = c4 at ih ⊢
    generalize a h = u
    generalize b h = v
    cases u <;> cases v <;> simp <;> omega

theorem cntG (c : ℕ) : ∀ k, ((List.range k).map (fun t => decide (2 * t + 1 ≤ c))).count true
    = min k ((c + 1) / 2) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hs : ([decide (2 * k + 1 ≤ c)]).count true = if 2 * k + 1 ≤ c then 1 else 0 := by
      by_cases h : 2 * k + 1 ≤ c <;> simp [h]
    rw [List.range_succ, List.map_append, List.count_append, ih, List.map_cons, List.map_nil, hs]
    split_ifs <;> omega

theorem cntL (c : ℕ) : ∀ k, ((List.range k).map (fun t => decide (c ≤ 2 * t + 1))).count true
    = k - min k (c / 2) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hs : ([decide (c ≤ 2 * k + 1)]).count true = if c ≤ 2 * k + 1 then 1 else 0 := by
      by_cases h : c ≤ 2 * k + 1 <;> simp [h]
    rw [List.range_succ, List.map_append, List.count_append, ih, List.map_cons, List.map_nil, hs]
    split_ifs <;> omega

theorem maj_pad (f : ℕ → Bool) (l : List ℕ) (a b B T : ℕ) (hB : f B = false) (hT : f T = true) :
    GateOp.maj.eval ((l ++ List.replicate a B ++ List.replicate b T).map f)
      = decide (l.length + a + b ≤ 2 * ((l.map f).count true + b)) := by
  have h1 : (List.replicate a false).count true = 0 := by
    rw [List.count_replicate]; simp
  have h2 : (List.replicate b true).count true = b := by simp
  show decide (_ ≤ 2 * _) = _
  rw [List.map_append, List.map_append, List.map_replicate, List.map_replicate, hB, hT,
    List.length_append, List.length_append, List.length_map, List.length_replicate,
    List.length_replicate, List.count_append, List.count_append, h1, h2, Nat.add_zero]

theorem map_f (f : ℕ → Bool) (q : ℕ → ℕ) (p : ℕ → Bool) (n : ℕ)
    (h : ∀ i, i < n → f (q i) = p i) :
    ((List.range n).map q).map f = (List.range n).map p := by
  rw [List.map_map]
  exact List.map_congr_left (fun i hi => h i (List.mem_range.mp hi))

theorem mem_pad (l : List ℕ) (a b B T i : ℕ)
    (h : i ∈ l ++ List.replicate a B ++ List.replicate b T) : i ∈ l ∨ i = B ∨ i = T := by
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (List.eq_of_mem_replicate h))
  · exact Or.inr (Or.inr (List.eq_of_mem_replicate h))

theorem mem_map_range (q : ℕ → ℕ) (n i : ℕ) (h : i ∈ (List.range n).map q) :
    ∃ a, a < n ∧ i = q a := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
  exact ⟨a, List.mem_range.mp ha, rfl⟩

def gateAt (m g : ℕ) : Gate :=
  if g < 2 * m then ⟨GateOp.not, [g]⟩
  else if g = 2 * m then ⟨GateOp.maj, []⟩
  else if g < 3 * m + 1 then ⟨GateOp.maj, [g - (2 * m + 1), g - (2 * m + 1) + m, 8 * m + 8]⟩
  else if g < 4 * m + 1 then ⟨GateOp.maj, [g - (3 * m + 1), g - (3 * m + 1) + m]⟩
  else if g < 4 * m + 1 + (m + 1) / 2 then
    ⟨GateOp.maj, (List.range m).map (fun i => 4 * m + 1 + i)
      ++ List.replicate (2 * (2 * (g - (4 * m + 1)) + 1) - m) (8 * m + 8)
      ++ List.replicate (m - 2 * (2 * (g - (4 * m + 1)) + 1)) (4 * m)⟩
  else if g < 4 * m + 1 + (m + 1) / 2 + (m + 1) / 2 then
    ⟨GateOp.maj, ((List.range m).map (fun i => 5 * m + 1 + i)
      ++ (List.range m).map (fun i => 2 * m + i)
      ++ (List.range m).map (fun i => 2 * m + (i + m)))
      ++ List.replicate (m - 2 * (2 * (g - (4 * m + 1 + (m + 1) / 2)) + 1)) (8 * m + 8)
      ++ List.replicate (2 * (2 * (g - (4 * m + 1 + (m + 1) / 2)) + 1) - m) (4 * m)⟩
  else
    ⟨GateOp.maj, ((List.range ((m + 1) / 2)).map (fun t => 6 * m + 1 + t)
      ++ (List.range ((m + 1) / 2)).map (fun t => 6 * m + 1 + (m + 1) / 2 + t))
      ++ List.replicate 2 (8 * m + 8) ++ List.replicate 0 (4 * m)⟩

def cnt (x : List Bool) (m : ℕ) : ℕ :=
  ((List.range m).filter (fun i => x.getD i false && x.getD (i + m) false)).length


theorem gateAt_not (m g : ℕ) (h : g < 2 * m) : gateAt m g = ⟨GateOp.not, [g]⟩ := by
  unfold gateAt
  rw [if_pos h]

theorem gateAt_T (m : ℕ) : gateAt m (2 * m) = ⟨GateOp.maj, []⟩ := by
  unfold gateAt
  rw [if_neg (by omega : ¬ (2 * m < 2 * m)), if_pos rfl]

theorem gateAt_z (m i : ℕ) (hi : i < m) :
    gateAt m (2 * m + 1 + i) = ⟨GateOp.maj, [i, i + m, 8 * m + 8]⟩ := by
  unfold gateAt
  rw [if_neg (by omega : ¬ (2 * m + 1 + i < 2 * m)), if_neg (by omega : ¬ (2 * m + 1 + i = 2 * m)),
    if_pos (by omega : 2 * m + 1 + i < 3 * m + 1), Nat.add_sub_cancel_left]

theorem gateAt_o (m i : ℕ) (hi : i < m) :
    gateAt m (3 * m + 1 + i) = ⟨GateOp.maj, [i, i + m]⟩ := by
  unfold gateAt
  rw [if_neg (by omega : ¬ (3 * m + 1 + i < 2 * m)), if_neg (by omega : ¬ (3 * m + 1 + i = 2 * m)),
    if_neg (by omega : ¬ (3 * m + 1 + i < 3 * m + 1)),
    if_pos (by omega : 3 * m + 1 + i < 4 * m + 1), Nat.add_sub_cancel_left]

theorem gateAt_G (m t : ℕ) (ht : t < (m + 1) / 2) :
    gateAt m (4 * m + 1 + t) = ⟨GateOp.maj, (List.range m).map (fun i => 4 * m + 1 + i)
      ++ List.replicate (2 * (2 * t + 1) - m) (8 * m + 8)
      ++ List.replicate (m - 2 * (2 * t + 1)) (4 * m)⟩ := by
  unfold gateAt
  rw [if_neg (by omega : ¬ (4 * m + 1 + t < 2 * m)), if_neg (by omega : ¬ (4 * m + 1 + t = 2 * m)),
    if_neg (by omega : ¬ (4 * m + 1 + t < 3 * m + 1)),
    if_neg (by omega : ¬ (4 * m + 1 + t < 4 * m + 1)),
    if_pos (by omega : 4 * m + 1 + t < 4 * m + 1 + (m + 1) / 2), Nat.add_sub_cancel_left]

theorem gateAt_L (m t : ℕ) (ht : t < (m + 1) / 2) :
    gateAt m (4 * m + 1 + (m + 1) / 2 + t) = ⟨GateOp.maj,
      ((List.range m).map (fun i => 5 * m + 1 + i)
      ++ (List.range m).map (fun i => 2 * m + i)
      ++ (List.range m).map (fun i => 2 * m + (i + m)))
      ++ List.replicate (m - 2 * (2 * t + 1)) (8 * m + 8)
      ++ List.replicate (2 * (2 * t + 1) - m) (4 * m)⟩ := by
  unfold gateAt
  rw [if_neg (by omega : ¬ (4 * m + 1 + (m + 1) / 2 + t < 2 * m)),
    if_neg (by omega : ¬ (4 * m + 1 + (m + 1) / 2 + t = 2 * m)),
    if_neg (by omega : ¬ (4 * m + 1 + (m + 1) / 2 + t < 3 * m + 1)),
    if_neg (by omega : ¬ (4 * m + 1 + (m + 1) / 2 + t < 4 * m + 1)),
    if_neg (by omega : ¬ (4 * m + 1 + (m + 1) / 2 + t < 4 * m + 1 + (m + 1) / 2)),
    if_pos (by omega : 4 * m + 1 + (m + 1) / 2 + t < 4 * m + 1 + (m + 1) / 2 + (m + 1) / 2),
    Nat.add_sub_cancel_left]

theorem gateAt_out (m : ℕ) :
    gateAt m (4 * m + 1 + (m + 1) / 2 + (m + 1) / 2) = ⟨GateOp.maj,
      ((List.range ((m + 1) / 2)).map (fun t => 6 * m + 1 + t)
      ++ (List.range ((m + 1) / 2)).map (fun t => 6 * m + 1 + (m + 1) / 2 + t))
      ++ List.replicate 2 (8 * m + 8) ++ List.replicate 0 (4 * m)⟩ := by
  unfold gateAt
  rw [if_neg (by omega : ¬ (4 * m + 1 + (m + 1) / 2 + (m + 1) / 2 < 2 * m)),
    if_neg (by omega : ¬ (4 * m + 1 + (m + 1) / 2 + (m + 1) / 2 = 2 * m)),
    if_neg (by omega : ¬ (4 * m + 1 + (m + 1) / 2 + (m + 1) / 2 < 3 * m + 1)),
    if_neg (by omega : ¬ (4 * m + 1 + (m + 1) / 2 + (m + 1) / 2 < 4 * m + 1)),
    if_neg (by omega : ¬ (4 * m + 1 + (m + 1) / 2 + (m + 1) / 2 < 4 * m + 1 + (m + 1) / 2)),
    if_neg (by omega :
      ¬ (4 * m + 1 + (m + 1) / 2 + (m + 1) / 2 < 4 * m + 1 + (m + 1) / 2 + (m + 1) / 2))]

theorem gate_cases (m g : ℕ) (hg : g < 4 * m + 2 + (m + 1) / 2 + (m + 1) / 2) :
    g < 2 * m ∨ g = 2 * m ∨ (∃ i, i < m ∧ g = 2 * m + 1 + i) ∨ (∃ i, i < m ∧ g = 3 * m + 1 + i)
      ∨ (∃ t, t < (m + 1) / 2 ∧ g = 4 * m + 1 + t)
      ∨ (∃ t, t < (m + 1) / 2 ∧ g = 4 * m + 1 + (m + 1) / 2 + t)
      ∨ g = 4 * m + 1 + (m + 1) / 2 + (m + 1) / 2 := by
  by_cases h1 : g < 2 * m
  · exact Or.inl h1
  by_cases h2 : g = 2 * m
  · exact Or.inr (Or.inl h2)
  by_cases h3 : g < 3 * m + 1
  · exact Or.inr (Or.inr (Or.inl ⟨g - (2 * m + 1), by omega, by omega⟩))
  by_cases h4 : g < 4 * m + 1
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨g - (3 * m + 1), by omega, by omega⟩)))
  by_cases h5 : g < 4 * m + 1 + (m + 1) / 2
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g - (4 * m + 1), by omega, by omega⟩))))
  by_cases h6 : g < 4 * m + 1 + (m + 1) / 2 + (m + 1) / 2
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨g - (4 * m + 1 + (m + 1) / 2), by omega, by omega⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))

def val (x : List Bool) (m w : ℕ) : Bool :=
  if w < 2 * m then x.getD w false
  else if w < 4 * m then !(x.getD (w - 2 * m) false)
  else if w = 4 * m then true
  else if w < 5 * m + 1 then
    (x.getD (w - (4 * m + 1)) false && x.getD (w - (4 * m + 1) + m) false)
  else if w < 6 * m + 1 then
    (x.getD (w - (5 * m + 1)) false || x.getD (w - (5 * m + 1) + m) false)
  else if w < 6 * m + 1 + (m + 1) / 2 then decide (2 * (w - (6 * m + 1)) + 1 ≤ cnt x m)
  else if w < 6 * m + 1 + (m + 1) / 2 + (m + 1) / 2 then
    decide (cnt x m ≤ 2 * (w - (6 * m + 1 + (m + 1) / 2)) + 1)
  else decide (cnt x m % 2 = 1)

theorem val_in (x : List Bool) (m w : ℕ) (h : w < 2 * m) : val x m w = x.getD w false := by
  unfold val
  rw [if_pos h]

theorem val_neg (x : List Bool) (m i : ℕ) (h : i < 2 * m) :
    val x m (2 * m + i) = !(x.getD i false) := by
  unfold val
  rw [if_neg (by omega : ¬ (2 * m + i < 2 * m)), if_pos (by omega : 2 * m + i < 4 * m),
    Nat.add_sub_cancel_left]

theorem val_T (x : List Bool) (m : ℕ) (hm : 1 ≤ m) : val x m (4 * m) = true := by
  unfold val
  rw [if_neg (by omega : ¬ (4 * m < 2 * m)), if_neg (by omega : ¬ (4 * m < 4 * m)), if_pos rfl]

theorem val_z (x : List Bool) (m i : ℕ) (h : i < m) :
    val x m (4 * m + 1 + i) = (x.getD i false && x.getD (i + m) false) := by
  unfold val
  rw [if_neg (by omega : ¬ (4 * m + 1 + i < 2 * m)), if_neg (by omega : ¬ (4 * m + 1 + i < 4 * m)),
    if_neg (by omega : ¬ (4 * m + 1 + i = 4 * m)), if_pos (by omega : 4 * m + 1 + i < 5 * m + 1),
    Nat.add_sub_cancel_left]

theorem val_o (x : List Bool) (m i : ℕ) (h : i < m) :
    val x m (5 * m + 1 + i) = (x.getD i false || x.getD (i + m) false) := by
  unfold val
  rw [if_neg (by omega : ¬ (5 * m + 1 + i < 2 * m)), if_neg (by omega : ¬ (5 * m + 1 + i < 4 * m)),
    if_neg (by omega : ¬ (5 * m + 1 + i = 4 * m)),
    if_neg (by omega : ¬ (5 * m + 1 + i < 5 * m + 1)),
    if_pos (by omega : 5 * m + 1 + i < 6 * m + 1), Nat.add_sub_cancel_left]

theorem val_G (x : List Bool) (m t : ℕ) (h : t < (m + 1) / 2) :
    val x m (6 * m + 1 + t) = decide (2 * t + 1 ≤ cnt x m) := by
  unfold val
  rw [if_neg (by omega : ¬ (6 * m + 1 + t < 2 * m)), if_neg (by omega : ¬ (6 * m + 1 + t < 4 * m)),
    if_neg (by omega : ¬ (6 * m + 1 + t = 4 * m)),
    if_neg (by omega : ¬ (6 * m + 1 + t < 5 * m + 1)),
    if_neg (by omega : ¬ (6 * m + 1 + t < 6 * m + 1)),
    if_pos (by omega : 6 * m + 1 + t < 6 * m + 1 + (m + 1) / 2), Nat.add_sub_cancel_left]

theorem val_L (x : List Bool) (m t : ℕ) (h : t < (m + 1) / 2) :
    val x m (6 * m + 1 + (m + 1) / 2 + t) = decide (cnt x m ≤ 2 * t + 1) := by
  unfold val
  rw [if_neg (by omega : ¬ (6 * m + 1 + (m + 1) / 2 + t < 2 * m)),
    if_neg (by omega : ¬ (6 * m + 1 + (m + 1) / 2 + t < 4 * m)),
    if_neg (by omega : ¬ (6 * m + 1 + (m + 1) / 2 + t = 4 * m)),
    if_neg (by omega : ¬ (6 * m + 1 + (m + 1) / 2 + t < 5 * m + 1)),
    if_neg (by omega : ¬ (6 * m + 1 + (m + 1) / 2 + t < 6 * m + 1)),
    if_neg (by omega : ¬ (6 * m + 1 + (m + 1) / 2 + t < 6 * m + 1 + (m + 1) / 2)),
    if_pos (by omega : 6 * m + 1 + (m + 1) / 2 + t < 6 * m + 1 + (m + 1) / 2 + (m + 1) / 2),
    Nat.add_sub_cancel_left]

theorem val_out (x : List Bool) (m : ℕ) :
    val x m (6 * m + 1 + (m + 1) / 2 + (m + 1) / 2) = decide (cnt x m % 2 = 1) := by
  unfold val
  rw [if_neg (by omega : ¬ (6 * m + 1 + (m + 1) / 2 + (m + 1) / 2 < 2 * m)),
    if_neg (by omega : ¬ (6 * m + 1 + (m + 1) / 2 + (m + 1) / 2 < 4 * m)),
    if_neg (by omega : ¬ (6 * m + 1 + (m + 1) / 2 + (m + 1) / 2 = 4 * m)),
    if_neg (by omega : ¬ (6 * m + 1 + (m + 1) / 2 + (m + 1) / 2 < 5 * m + 1)),
    if_neg (by omega : ¬ (6 * m + 1 + (m + 1) / 2 + (m + 1) / 2 < 6 * m + 1)),
    if_neg (by omega : ¬ (6 * m + 1 + (m + 1) / 2 + (m + 1) / 2 < 6 * m + 1 + (m + 1) / 2)),
    if_neg (by omega :
      ¬ (6 * m + 1 + (m + 1) / 2 + (m + 1) / 2 < 6 * m + 1 + (m + 1) / 2 + (m + 1) / 2))]

theorem cnt_eq (x : List Bool) (m : ℕ) :
    ((List.range m).map (fun i => x.getD i false && x.getD (i + m) false)).count true
      = cnt x m :=
  count_map_filter _ _

theorem cnt_le (x : List Bool) (m : ℕ) : cnt x m ≤ m := by
  have h := List.length_filter_le (fun i => x.getD i false && x.getD (i + m) false) (List.range m)
  rw [List.length_range] at h
  exact h

def lv (m w : ℕ) : ℕ :=
  if w < 2 * m then 0
  else if w < 6 * m + 1 then 1
  else if w < 6 * m + 1 + (m + 1) / 2 + (m + 1) / 2 then 2
  else 3

theorem lv_step (m i w : ℕ)
    (h : (i < 2 * m ∧ 2 * m ≤ w) ∨ (i < 6 * m + 1 ∧ 6 * m + 1 ≤ w)
      ∨ (i < 6 * m + 1 + (m + 1) / 2 + (m + 1) / 2 ∧ 6 * m + 1 + (m + 1) / 2 + (m + 1) / 2 ≤ w)) :
    lv m i + 1 ≤ lv m w := by
  unfold lv
  split_ifs <;> omega

theorem lv_pos (m w : ℕ) (h : 2 * m ≤ w) : 1 ≤ lv m w := by
  unfold lv
  split_ifs <;> omega

theorem lv_le (m w : ℕ) : lv m w ≤ 3 := by
  unfold lv
  split_ifs <;> omega

def fv (x : List Bool) (m w i : ℕ) : Bool := if i < w then val x m i else false

theorem fv_lt (x : List Bool) (m w i : ℕ) (h : i < w) : fv x m w i = val x m i := by
  unfold fv
  rw [if_pos h]

theorem fv_ge (x : List Bool) (m w i : ℕ) (h : w ≤ i) : fv x m w i = false := by
  unfold fv
  rw [if_neg (by omega : ¬ (i < w))]

theorem maj3 (f : ℕ → Bool) (a b B : ℕ) (hB : f B = false) :
    GateOp.maj.eval ([a, b, B].map f) = (f a && f b) := by
  show decide ([f a, f b, f B].length ≤ 2 * List.count true [f a, f b, f B]) = _
  rw [hB]
  cases f a <;> cases f b <;> rfl

theorem maj2 (f : ℕ → Bool) (a b : ℕ) :
    GateOp.maj.eval ([a, b].map f) = (f a || f b) := by
  show decide ([f a, f b].length ≤ 2 * List.count true [f a, f b]) = _
  cases f a <;> cases f b <;> rfl

theorem step (m : ℕ) (hm : 1 ≤ m) (x : List Bool) :
    ∀ g, g < 4 * m + 2 + (m + 1) / 2 + (m + 1) / 2 → val x m (2 * m + g) =
      (gateAt m g).op.eval ((gateAt m g).inputs.map (fv x m (2 * m + g))) := by
  intro g hg
  rcases gate_cases m g hg with h | h | ⟨i, hi, h⟩ | ⟨i, hi, h⟩ | ⟨t, ht, h⟩ | ⟨t, ht, h⟩ | h
  · rw [gateAt_not m g h, val_neg x m g h]
    show _ = !(fv x m (2 * m + g) g)
    rw [fv_lt x m (2 * m + g) g (by omega), val_in x m g h]
  · subst h
    rw [gateAt_T, show 2 * m + 2 * m = 4 * m by omega, val_T x m hm]
    rfl
  · subst h
    rw [gateAt_z m i hi]
    refine Eq.trans ?_ (maj3 (fv x m (2 * m + (2 * m + 1 + i))) i (i + m) (8 * m + 8)
      (fv_ge x m (2 * m + (2 * m + 1 + i)) (8 * m + 8) (by omega))).symm
    rw [fv_lt x m (2 * m + (2 * m + 1 + i)) i (by omega),
      fv_lt x m (2 * m + (2 * m + 1 + i)) (i + m) (by omega), val_in x m i (by omega),
      val_in x m (i + m) (by omega), show 2 * m + (2 * m + 1 + i) = 4 * m + 1 + i by omega,
      val_z x m i hi]
  · subst h
    rw [gateAt_o m i hi]
    refine Eq.trans ?_ (maj2 (fv x m (2 * m + (3 * m + 1 + i))) i (i + m)).symm
    rw [fv_lt x m (2 * m + (3 * m + 1 + i)) i (by omega),
      fv_lt x m (2 * m + (3 * m + 1 + i)) (i + m) (by omega), val_in x m i (by omega),
      val_in x m (i + m) (by omega), show 2 * m + (3 * m + 1 + i) = 5 * m + 1 + i by omega,
      val_o x m i hi]
  · subst h
    rw [gateAt_G m t ht]
    refine Eq.trans ?_ (maj_pad (fv x m (2 * m + (4 * m + 1 + t))) ((List.range m).map (fun i => 4 * m + 1 + i))
      (2 * (2 * t + 1) - m) (m - 2 * (2 * t + 1)) (8 * m + 8) (4 * m)
      (fv_ge x m (2 * m + (4 * m + 1 + t)) (8 * m + 8) (by omega))
      (by rw [fv_lt x m (2 * m + (4 * m + 1 + t)) (4 * m) (by omega), val_T x m hm])).symm
    rw [map_f (fv x m (2 * m + (4 * m + 1 + t))) (fun i => 4 * m + 1 + i)
        (fun i => x.getD i false && x.getD (i + m) false) m
        (fun i hi => by rw [fv_lt x m (2 * m + (4 * m + 1 + t)) (4 * m + 1 + i) (by omega), val_z x m i hi]),
      cnt_eq, List.length_map, List.length_range,
      show 2 * m + (4 * m + 1 + t) = 6 * m + 1 + t by omega, val_G x m t ht]
    exact decide_eq_decide.mpr (by omega)
  · subst h
    rw [gateAt_L m t ht]
    refine Eq.trans ?_ (maj_pad (fv x m (2 * m + (4 * m + 1 + (m + 1) / 2 + t)))
      ((List.range m).map (fun i => 5 * m + 1 + i)
        ++ (List.range m).map (fun i => 2 * m + i)
        ++ (List.range m).map (fun i => 2 * m + (i + m)))
      (m - 2 * (2 * t + 1)) (2 * (2 * t + 1) - m) (8 * m + 8) (4 * m)
      (fv_ge x m (2 * m + (4 * m + 1 + (m + 1) / 2 + t)) (8 * m + 8) (by omega))
      (by rw [fv_lt x m (2 * m + (4 * m + 1 + (m + 1) / 2 + t)) (4 * m) (by omega), val_T x m hm])).symm
    rw [List.map_append, List.map_append,
      map_f (fv x m (2 * m + (4 * m + 1 + (m + 1) / 2 + t))) (fun i => 5 * m + 1 + i)
        (fun i => x.getD i false || x.getD (i + m) false) m
        (fun i hi => by rw [fv_lt x m (2 * m + (4 * m + 1 + (m + 1) / 2 + t)) (5 * m + 1 + i) (by omega), val_o x m i hi]),
      map_f (fv x m (2 * m + (4 * m + 1 + (m + 1) / 2 + t))) (fun i => 2 * m + i)
        (fun i => !(x.getD i false)) m
        (fun i hi => by rw [fv_lt x m (2 * m + (4 * m + 1 + (m + 1) / 2 + t)) (2 * m + i) (by omega), val_neg x m i (by omega)]),
      map_f (fv x m (2 * m + (4 * m + 1 + (m + 1) / 2 + t))) (fun i => 2 * m + (i + m))
        (fun i => !(x.getD (i + m) false)) m
        (fun i hi => by
          rw [fv_lt x m (2 * m + (4 * m + 1 + (m + 1) / 2 + t)) (2 * m + (i + m)) (by omega), val_neg x m (i + m) (by omega)]),
      List.count_append, List.count_append, List.length_append, List.length_append,
      List.length_map, List.length_map, List.length_map, List.length_range,
      show 2 * m + (4 * m + 1 + (m + 1) / 2 + t) = 6 * m + 1 + (m + 1) / 2 + t by omega, val_L x m t ht]
    have h4 := four_count (fun i => x.getD i false) (fun i => x.getD (i + m) false) (List.range m)
    rw [cnt_eq, List.length_range] at h4
    exact decide_eq_decide.mpr (by omega)
  · subst h
    rw [gateAt_out m]
    refine Eq.trans ?_ (maj_pad (fv x m (2 * m + (4 * m + 1 + (m + 1) / 2 + (m + 1) / 2)))
      ((List.range ((m + 1) / 2)).map (fun t => 6 * m + 1 + t)
        ++ (List.range ((m + 1) / 2)).map (fun t => 6 * m + 1 + (m + 1) / 2 + t))
      2 0 (8 * m + 8) (4 * m)
      (fv_ge x m (2 * m + (4 * m + 1 + (m + 1) / 2 + (m + 1) / 2)) (8 * m + 8) (by omega))
      (by rw [fv_lt x m (2 * m + (4 * m + 1 + (m + 1) / 2 + (m + 1) / 2)) (4 * m) (by omega), val_T x m hm])).symm
    rw [List.map_append,
      map_f (fv x m (2 * m + (4 * m + 1 + (m + 1) / 2 + (m + 1) / 2))) (fun t => 6 * m + 1 + t)
        (fun t => decide (2 * t + 1 ≤ cnt x m)) ((m + 1) / 2)
        (fun t ht => by rw [fv_lt x m (2 * m + (4 * m + 1 + (m + 1) / 2 + (m + 1) / 2)) (6 * m + 1 + t) (by omega), val_G x m t ht]),
      map_f (fv x m (2 * m + (4 * m + 1 + (m + 1) / 2 + (m + 1) / 2))) (fun t => 6 * m + 1 + (m + 1) / 2 + t)
        (fun t => decide (cnt x m ≤ 2 * t + 1)) ((m + 1) / 2)
        (fun t ht => by
          rw [fv_lt x m (2 * m + (4 * m + 1 + (m + 1) / 2 + (m + 1) / 2)) (6 * m + 1 + (m + 1) / 2 + t) (by omega), val_L x m t ht]),
      List.count_append, cntG, cntL, List.length_append, List.length_map, List.length_map,
      List.length_range, show 2 * m + (4 * m + 1 + (m + 1) / 2 + (m + 1) / 2) = 6 * m + 1 + (m + 1) / 2 + (m + 1) / 2 by omega, val_out]
    have hc := cnt_le x m
    exact decide_eq_decide.mpr (by omega)

theorem dep (m : ℕ) : ∀ g, g < 4 * m + 2 + (m + 1) / 2 + (m + 1) / 2 → ∀ i ∈ (gateAt m g).inputs, i < 2 * m + g →
    lv m i + 1 ≤ lv m (2 * m + g) := by
  intro g hg i hi hlt
  rcases gate_cases m g hg with h | h | ⟨a, ha, h⟩ | ⟨a, ha, h⟩ | ⟨t, ht, h⟩ | ⟨t, ht, h⟩ | h
  · rw [gateAt_not m g h] at hi
    simp at hi
    exact lv_step m _ _ (by omega)
  · subst h
    rw [gateAt_T] at hi
    simp at hi
  · subst h
    rw [gateAt_z m a ha] at hi
    simp at hi
    exact lv_step m _ _ (by omega)
  · subst h
    rw [gateAt_o m a ha] at hi
    simp at hi
    exact lv_step m _ _ (by omega)
  · subst h
    rw [gateAt_G m t ht] at hi
    rcases mem_pad _ _ _ _ _ _ hi with h1 | h1 | h1
    · obtain ⟨a, ha, rfl⟩ := mem_map_range _ _ _ h1
      exact lv_step m _ _ (by omega)
    · exact lv_step m _ _ (by omega)
    · exact lv_step m _ _ (by omega)
  · subst h
    rw [gateAt_L m t ht] at hi
    rcases mem_pad _ _ _ _ _ _ hi with h1 | h1 | h1
    · rcases List.mem_append.mp h1 with h2 | h2
      · rcases List.mem_append.mp h2 with h3 | h3
        · obtain ⟨a, ha, rfl⟩ := mem_map_range _ _ _ h3
          exact lv_step m _ _ (by omega)
        · obtain ⟨a, ha, rfl⟩ := mem_map_range _ _ _ h3
          exact lv_step m _ _ (by omega)
      · obtain ⟨a, ha, rfl⟩ := mem_map_range _ _ _ h2
        exact lv_step m _ _ (by omega)
    · exact lv_step m _ _ (by omega)
    · exact lv_step m _ _ (by omega)
  · subst h
    rw [gateAt_out m] at hi
    rcases mem_pad _ _ _ _ _ _ hi with h1 | h1 | h1
    · rcases List.mem_append.mp h1 with h2 | h2
      · obtain ⟨a, ha, rfl⟩ := mem_map_range _ _ _ h2
        exact lv_step m _ _ (by omega)
      · obtain ⟨a, ha, rfl⟩ := mem_map_range _ _ _ h2
        exact lv_step m _ _ (by omega)
    · exact lv_step m _ _ (by omega)
    · exact lv_step m _ _ (by omega)

theorem fanin (m : ℕ) (hm : 1 ≤ m) : ∀ g, g < 4 * m + 2 + (m + 1) / 2 + (m + 1) / 2 →
    ((gateAt m g).op = GateOp.maj ∨ (gateAt m g).op = GateOp.not) ∧
      (gateAt m g).inputs.length ≤ 4 * m := by
  intro g hg
  rcases gate_cases m g hg with h | h | ⟨a, ha, h⟩ | ⟨a, ha, h⟩ | ⟨t, ht, h⟩ | ⟨t, ht, h⟩ | h
  · rw [gateAt_not m g h]
    refine ⟨Or.inr rfl, ?_⟩
    show [g].length ≤ 4 * m
    simp only [List.length_cons, List.length_nil]
    omega
  · subst h
    rw [gateAt_T]
    exact ⟨Or.inl rfl, Nat.zero_le _⟩
  · subst h
    rw [gateAt_z m a ha]
    refine ⟨Or.inl rfl, ?_⟩
    show [a, a + m, 8 * m + 8].length ≤ 4 * m
    simp only [List.length_cons, List.length_nil]
    omega
  · subst h
    rw [gateAt_o m a ha]
    refine ⟨Or.inl rfl, ?_⟩
    show [a, a + m].length ≤ 4 * m
    simp only [List.length_cons, List.length_nil]
    omega
  · subst h
    rw [gateAt_G m t ht]
    refine ⟨Or.inl rfl, ?_⟩
    show (_ ++ _ ++ _ : List ℕ).length ≤ 4 * m
    simp only [List.length_append, List.length_map, List.length_range, List.length_replicate]
    omega
  · subst h
    rw [gateAt_L m t ht]
    refine ⟨Or.inl rfl, ?_⟩
    show (_ ++ _ ++ _ : List ℕ).length ≤ 4 * m
    simp only [List.length_append, List.length_map, List.length_range, List.length_replicate]
    omega
  · subst h
    rw [gateAt_out m]
    refine ⟨Or.inl rfl, ?_⟩
    show (_ ++ _ ++ _ : List ℕ).length ≤ 4 * m
    simp only [List.length_append, List.length_map, List.length_range, List.length_replicate]
    omega

theorem final : ∀ m : ℕ, 1 ≤ m → ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  (∀ g ∈ C.gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.maj ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧
    g.inputs.length ≤ 4 * m) ∧
  C.depth (2 * m) ≤ 3 ∧
  C.size ≤ 5 * m + 3 ∧
  C.Decides ({x : List Bool | ((List.range (x.length / 2)).filter (fun i => x.getD i false && x.getD (i + x.length / 2) false)).length % 2 = 1} : Language Bool) (2 * m) := by
  intro m hm
  refine ⟨⟨(List.range (4 * m + 2 + (m + 1) / 2 + (m + 1) / 2)).map (gateAt m), 6 * m + 1 + (m + 1) / 2 + (m + 1) / 2⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
    exact fanin m hm j (List.mem_range.mp hj)
  · have hd := depths_range (gateAt m) (2 * m) (lv m) (4 * m + 2 + (m + 1) / 2 + (m + 1) / 2)
      (fun g _ => lv_pos m (2 * m + g) (by omega)) (dep m)
    exact Nat.le_trans (hd.2 (6 * m + 1 + (m + 1) / 2 + (m + 1) / 2)) (lv_le m _)
  · show ((List.range (4 * m + 2 + (m + 1) / 2 + (m + 1) / 2)).map (gateAt m)).length ≤ 5 * m + 3
    rw [List.length_map, List.length_range]
    omega
  · intro x hx
    have hw := wires_range (gateAt m) x (2 * m) hx (val x m) (fun i hi => val_in x m i hi)
      (4 * m + 2 + (m + 1) / 2 + (m + 1) / 2) (step m hm x)
    have he : (Circuit.mk ((List.range (4 * m + 2 + (m + 1) / 2 + (m + 1) / 2)).map (gateAt m)) (6 * m + 1 + (m + 1) / 2 + (m + 1) / 2)).eval x
        = ((List.range (2 * m + (4 * m + 2 + (m + 1) / 2 + (m + 1) / 2))).map (val x m)).getD (6 * m + 1 + (m + 1) / 2 + (m + 1) / 2) false :=
      congrArg (fun l => l.getD (6 * m + 1 + (m + 1) / 2 + (m + 1) / 2) false) hw
    have h2 : x.length / 2 = m := by omega
    rw [he, getD_map_range, if_pos (by omega : 6 * m + 1 + (m + 1) / 2 + (m + 1) / 2 < 2 * m + (4 * m + 2 + (m + 1) / 2 + (m + 1) / 2)), val_out, decide_eq_true_iff]
    show cnt x m % 2 = 1 ↔ ((List.range (x.length / 2)).filter
      (fun i => x.getD i false && x.getD (i + x.length / 2) false)).length % 2 = 1
    rw [h2]
    exact Iff.rfl

end PEqualNP.Outside.L_clb_836

open PEqualNP.Outside.L_clb_836 in
theorem PEqualNP.Outside.L_clb_836 : ∀ m : ℕ, 1 ≤ m → ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  (∀ g ∈ C.gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.maj ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧
    g.inputs.length ≤ 4 * m) ∧
  C.depth (2 * m) ≤ 3 ∧
  C.size ≤ 5 * m + 3 ∧
  C.Decides ({x : List Bool | ((List.range (x.length / 2)).filter (fun i => x.getD i false && x.getD (i + x.length / 2) false)).length % 2 = 1} : Language Bool) (2 * m) := by
  exact final
