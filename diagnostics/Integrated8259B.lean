import PEqualNP.Defs

namespace P2631

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def W (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

theorem W_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    W (gs ++ [g]) x = W gs x ++ [g.op.eval (g.inputs.map fun i => (W gs x).getD i false)] := by
  simp [W, List.foldl_append]

theorem W_len (gs : List Gate) (x : List Bool) : (W gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [W]
  | append_singleton gs g ih => rw [W_snoc]; simp [ih]; omega

theorem W_inp (gs : List Gate) (x : List Bool) (i : ℕ) (hi : i < x.length) :
    (W gs x).getD i false = x.getD i false := by
  induction gs using List.reverseRecOn with
  | nil => simp [W]
  | append_singleton gs g ih =>
    rw [W_snoc, List.getD_append _ _ _ _ (by rw [W_len]; omega)]; exact ih

theorem W_oob (gs : List Gate) (x : List Bool) (i : ℕ) (hi : x.length + gs.length ≤ i) :
    (W gs x).getD i false = false := by
  apply List.getD_eq_default; rw [W_len]; exact hi

theorem W_spec (gs : List Gate) (x : List Bool) : ∀ (k : ℕ) (g : Gate), gs[k]? = some g →
    (W gs x).getD (x.length + k) false =
      g.op.eval (g.inputs.map fun i =>
        if i < x.length + k then (W gs x).getD i false else false) := by
  induction gs using List.reverseRecOn with
  | nil => intro k g h; simp at h
  | append_singleton gs a ih =>
    intro k g h
    rw [W_snoc]
    rcases Nat.lt_or_ge k gs.length with hk | hk
    · rw [List.getElem?_append_left hk] at h
      rw [List.getD_append _ _ _ _ (by rw [W_len]; omega), ih k g h]
      congr 1
      apply List.map_congr_left
      intro i _
      by_cases hi : i < x.length + k
      · simp only [hi, if_true]
        rw [List.getD_append _ _ _ _ (by rw [W_len]; omega)]
      · simp only [hi, if_false]
    · rcases Nat.lt_or_ge k (gs.length + 1) with hk1 | hk1
      · have hk2 : k = gs.length := by omega
        subst hk2
        have hag : a = g := by simpa using h
        subst hag
        rw [List.getD_append_right _ _ _ _ (by rw [W_len]), W_len]
        simp only [Nat.sub_self, List.getD_cons_zero]
        congr 1
        apply List.map_congr_left
        intro i _
        by_cases hi : i < x.length + gs.length
        · simp only [hi, if_true]
          rw [List.getD_append _ _ _ _ (by rw [W_len]; omega)]
        · simp only [hi, if_false]
          exact W_oob gs x i (by omega)
      · rw [List.getElem?_eq_none (by simp; omega)] at h
        cases h

def sh (p : ℕ) (i : ℕ) : ℕ := if p < i then i - 1 else i

def up (p : ℕ) (m : ℕ) : ℕ := if m < p then m else m + 1

def del (G : List Gate) (j : ℕ) (T : Gate → Gate) : List Gate :=
  G.take j ++ (G.drop (j + 1)).map T

theorem del_len (G : List Gate) (j : ℕ) (T : Gate → Gate) (hj : j < G.length) :
    (del G j T).length + 1 = G.length := by
  simp [del]; omega

theorem del_lt (G : List Gate) (j : ℕ) (T : Gate → Gate) (k : ℕ) (g : Gate) (hj : j < G.length)
    (hk : k < j) (h : (del G j T)[k]? = some g) : G[k]? = some g := by
  unfold del at h
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_take] at h
  simpa [hk] using h

theorem del_ge (G : List Gate) (j : ℕ) (T : Gate → Gate) (k : ℕ) (g : Gate) (hj : j < G.length)
    (hk : j ≤ k) (h : (del G j T)[k]? = some g) : ∃ g0, G[k + 1]? = some g0 ∧ g = T g0 := by
  unfold del at h
  rw [List.getElem?_append_right (by simp; omega)] at h
  simp only [List.length_take, List.getElem?_map, List.getElem?_drop] at h
  have e : j + 1 + (k - min j G.length) = k + 1 := by
    rw [Nat.min_eq_left (by omega)]; omega
  rw [e] at h
  cases hg : G[k + 1]? with
  | none => rw [hg] at h; simp at h
  | some g0 => rw [hg] at h; exact ⟨g0, rfl, by simpa using h.symm⟩

theorem sim (G : List Gate) (j : ℕ) (T : Gate → Gate) (x : List Bool) (n : ℕ) (hx : x.length = n)
    (hj : j < G.length)
    (hT : ∀ (k : ℕ) (g : Gate), j ≤ k → G[k + 1]? = some g → ∀ ρ ρ' : ℕ → Bool,
      (∀ i, i ≠ n + j → ρ' (sh (n + j) i) = ρ i) →
      ρ (n + j) = (W G x).getD (n + j) false →
      (∀ i, i < n + j → ρ i = (W G x).getD i false) →
      (∀ i, i < n → ρ' i = x.getD i false) →
      (∀ i, n + G.length ≤ i + 1 → ρ' i = false) →
      (T g).op.eval ((T g).inputs.map ρ') = g.op.eval (g.inputs.map ρ)) :
    ∀ m, (W (del G j T) x).getD m false = (W G x).getD (up (n + j) m) false := by
  subst hx
  have hlen := del_len G j T hj
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  rcases Nat.lt_or_ge m x.length with hm | hm
  · rw [W_inp _ _ _ hm, show up (x.length + j) m = m by simp only [up]; split_ifs <;> omega,
      W_inp _ _ _ hm]
  · obtain ⟨k, rfl⟩ : ∃ k, m = x.length + k := ⟨m - x.length, by omega⟩
    rcases Nat.lt_or_ge k (del G j T).length with hk | hk
    · have hg : (del G j T)[k]? = some (del G j T)[k] := List.getElem?_eq_getElem hk
      rw [W_spec _ _ k _ hg]
      rcases Nat.lt_or_ge k j with hkj | hkj
      · have hg0 := del_lt G j T k _ hj hkj hg
        rw [show up (x.length + j) (x.length + k) = x.length + k by
          simp only [up]; split_ifs <;> omega, W_spec _ _ k _ hg0]
        congr 1
        apply List.map_congr_left
        intro i _
        by_cases hi : i < x.length + k
        · simp only [hi, if_true]
          rw [ih i hi, show up (x.length + j) i = i by simp only [up]; split_ifs <;> omega]
        · simp only [hi, if_false]
      · obtain ⟨g0, hg0, hgT⟩ := del_ge G j T k _ hj hkj hg
        rw [show up (x.length + j) (x.length + k) = x.length + (k + 1) by
          simp only [up]; split_ifs <;> omega, W_spec _ _ (k + 1) _ hg0, hgT]
        apply hT k g0 hkj hg0
        · intro i hi
          by_cases h1 : x.length + j < i
          · have e1 : sh (x.length + j) i = i - 1 := by simp only [sh]; split_ifs; rfl
            rw [e1]
            by_cases h2 : i < x.length + (k + 1)
            · have h3 : i - 1 < x.length + k := by omega
              simp only [h2, h3, if_true]
              rw [ih (i - 1) h3]
              congr 1
              simp only [up]; split_ifs <;> omega
            · have h3 : ¬ i - 1 < x.length + k := by omega
              simp only [h2, h3, if_false]
          · have e1 : sh (x.length + j) i = i := by simp only [sh]; split_ifs; rfl
            rw [e1]
            have h2 : i < x.length + (k + 1) := by omega
            have h3 : i < x.length + k := by omega
            simp only [h2, h3, if_true]
            rw [ih i h3]
            congr 1
            simp only [up]; split_ifs <;> omega
        · have h2 : x.length + j < x.length + (k + 1) := by omega
          simp only [h2, if_true]
        · intro i hi
          have h2 : i < x.length + (k + 1) := by omega
          simp only [h2, if_true]
        · intro i hi
          have h3 : i < x.length + k := by omega
          simp only [h3, if_true]
          exact W_inp _ _ _ hi
        · intro i hi
          have h3 : ¬ i < x.length + k := by omega
          simp only [h3, if_false]
    · rw [W_oob _ _ _ (by omega), W_oob _ _ _ (by simp only [up]; split_ifs <;> omega)]

def Ts (p t : ℕ) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map fun i => if i = p then t else sh p i⟩

theorem Ts_eval (p t : ℕ) (g : Gate) (ρ ρ' : ℕ → Bool)
    (h1 : ∀ i, i ≠ p → ρ' (sh p i) = ρ i) (hp : ρ' t = ρ p) :
    (Ts p t g).op.eval ((Ts p t g).inputs.map ρ') = g.op.eval (g.inputs.map ρ) := by
  simp only [Ts, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  by_cases hi : i = p
  · subst hi; simp only [Function.comp, if_true]; exact hp
  · simp only [Function.comp, hi, if_false]; exact h1 i hi

theorem ofFn_getD {n : ℕ} (x : Fin n → Bool) (i : ℕ) (hi : i < n) :
    (List.ofFn x).getD i false = x ⟨i, hi⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp

def Rn (v B : ℕ) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map fun i => if i = v then B else i⟩

theorem subst (G : List Gate) (n v : ℕ) (hv : v < n) (x y : List Bool) (hx : x.length = n)
    (hy : y.length = n)
    (hxy : ∀ i, i < n → i ≠ v → x.getD i false = y.getD i false)
    (hyv : y.getD v false = false) :
    ∀ m, m ≠ v →
      (W (G.map (Rn v (n + G.length))) x).getD m false = (W G y).getD m false := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro hmv
  rcases Nat.lt_or_ge m n with hm | hm
  · rw [W_inp (G.map (Rn v (n + G.length))) x m (by omega), W_inp G y m (by omega)]
    exact hxy m hm hmv
  · obtain ⟨k, rfl⟩ : ∃ k, m = n + k := ⟨m - n, by omega⟩
    rcases Nat.lt_or_ge k G.length with hk | hk
    · have hg : G[k]? = some G[k] := List.getElem?_eq_getElem hk
      have hg1 : (G.map (Rn v (n + G.length)))[k]? = some (Rn v (n + G.length) G[k]) := by
        rw [List.getElem?_map, hg]; rfl
      have e1 := W_spec (G.map (Rn v (n + G.length))) x k _ hg1
      have e2 := W_spec G y k _ hg
      rw [hx] at e1
      rw [hy] at e2
      rw [e1, e2]
      simp only [Rn, List.map_map]
      congr 1
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply]
      by_cases hi : i = v
      · have h1 : ¬ (n + G.length < n + k) := by omega
        have h2 : i < n + k := by omega
        rw [if_pos hi, if_neg h1, if_pos h2, hi, W_inp G y v (by omega)]
        exact hyv.symm
      · rw [if_neg hi]
        by_cases h2 : i < n + k
        · rw [if_pos h2, if_pos h2]; exact ih i h2 hi
        · rw [if_neg h2, if_neg h2]
    · rw [W_oob (G.map (Rn v (n + G.length))) x (n + k) (by rw [List.length_map]; omega),
        W_oob G y (n + k) (by omega)]

def Tt (p : ℕ) : Gate → Gate
  | ⟨GateOp.and, l⟩ => ⟨GateOp.and, (l.filter fun i => decide (i ≠ p)).map (sh p)⟩
  | ⟨GateOp.or, l⟩ => if p ∈ l then ⟨GateOp.and, []⟩ else ⟨GateOp.or, l.map (sh p)⟩
  | ⟨GateOp.not, l⟩ => if l.head? = some p then ⟨GateOp.or, []⟩ else ⟨GateOp.not, l.map (sh p)⟩
  | g => g

theorem all_filter (p : ℕ) (ρ ρ' : ℕ → Bool) (h1 : ∀ i, i ≠ p → ρ' (sh p i) = ρ i)
    (hp : ρ p = true) (l : List ℕ) :
    ((((l.filter fun i => decide (i ≠ p)).map (sh p)).map ρ').all id) = ((l.map ρ).all id) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : a = p
    · have e : ((a :: l).filter fun i => decide (i ≠ p)) = (l.filter fun i => decide (i ≠ p)) := by
        simp [List.filter_cons, ha]
      rw [e, ih]
      simp [ha, hp]
    · have e : ((a :: l).filter fun i => decide (i ≠ p))
          = a :: (l.filter fun i => decide (i ≠ p)) := by
        simp [List.filter_cons, ha]
      rw [e]
      simp only [List.map_cons, List.all_cons]
      rw [ih, h1 a ha]

theorem Tt_eval (p : ℕ) (g : Gate)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) (ρ ρ' : ℕ → Bool)
    (h1 : ∀ i, i ≠ p → ρ' (sh p i) = ρ i) (hp : ρ p = true) :
    (Tt p g).op.eval ((Tt p g).inputs.map ρ') = g.op.eval (g.inputs.map ρ) := by
  obtain ⟨op, inputs⟩ := g
  cases op with
  | and =>
    simp only [Tt, GateOp.eval]
    exact all_filter p ρ ρ' h1 hp inputs
  | or =>
    by_cases hm : p ∈ inputs
    · simp only [Tt, hm, if_true, GateOp.eval]
      simp only [List.map_nil, List.all_nil]
      symm
      rw [List.any_eq_true]
      exact ⟨true, List.mem_map.mpr ⟨p, hm, hp⟩, rfl⟩
    · simp only [Tt, hm, if_false, GateOp.eval, List.map_map]
      congr 1
      apply List.map_congr_left
      intro i hi
      exact h1 i (fun h => hm (h ▸ hi))
  | not =>
    cases inputs with
    | nil => simp [Tt, GateOp.eval]
    | cons a l =>
      by_cases ha : a = p
      · subst ha; simp [Tt, GateOp.eval, hp]
      · simp [Tt, GateOp.eval, ha, h1 a ha]
  | mod m => simp at hop
  | maj => simp at hop

theorem Tt_fan (p : ℕ) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (Tt p g).op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
      (Tt p g).inputs.length ≤ 2 := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hl⟩ := h
  cases op with
  | and =>
    refine ⟨by simp [Tt], ?_⟩
    simp only [Tt, List.length_map]
    exact le_trans (List.length_filter_le _ _) hl
  | or =>
    by_cases hm : p ∈ inputs
    · simp [Tt, hm]
    · refine ⟨by simp [Tt, hm], ?_⟩
      simp only [Tt, hm, if_false, List.length_map]
      exact hl
  | not =>
    by_cases hm : inputs.head? = some p
    · simp [Tt, hm]
    · refine ⟨by simp [Tt, hm], ?_⟩
      simp only [Tt, hm, if_false, List.length_map]
      exact hl
  | mod m => simp at hop
  | maj => simp at hop

theorem Ts_fan (p t : ℕ) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (Ts p t g).op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
      (Ts p t g).inputs.length ≤ 2 := by
  refine ⟨h.1, ?_⟩
  simp only [Ts, List.length_map]
  exact h.2

def FT (G : List Gate) : Prop :=
  ∀ g ∈ G, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

def eff (g : Gate) : List ℕ :=
  g.inputs.take (bif g.op.eval [false] then 1 else 2)

def Red (n : ℕ) (G : List Gate) (j : ℕ) : Prop :=
  (∃ b : Bool, ∀ x : Fin n → Bool, (W G (List.ofFn x)).getD (n + j) false = b) ∨
  (∃ o, o < n + j ∧ ∀ x : Fin n → Bool,
    (W G (List.ofFn x)).getD (n + j) false = (W G (List.ofFn x)).getD o false)

theorem fin2 (n : ℕ) (h : (Fin n → Bool) → Bool) (G : List Gate) (out : ℕ) (hF : FT G)
    (hf : ∀ x : Fin n → Bool, (W G (List.ofFn x)).getD out false = h x)
    (j : ℕ) (hj : j < G.length) (T : Gate → Gate)
    (hTF : ∀ g ∈ G, (T g).op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
      (T g).inputs.length ≤ 2)
    (hT : ∀ (x : Fin n → Bool) (k : ℕ) (g : Gate), j ≤ k → G[k + 1]? = some g →
      ∀ ρ ρ' : ℕ → Bool,
      (∀ i, i ≠ n + j → ρ' (sh (n + j) i) = ρ i) →
      ρ (n + j) = (W G (List.ofFn x)).getD (n + j) false →
      (∀ i, i < n + j → ρ i = (W G (List.ofFn x)).getD i false) →
      (∀ i, i < n → ρ' i = (List.ofFn x).getD i false) →
      (∀ i, n + G.length ≤ i + 1 → ρ' i = false) →
      (T g).op.eval ((T g).inputs.map ρ') = g.op.eval (g.inputs.map ρ))
    (ho : out = n + j → ∃ o, o < n + j ∧
      ∀ x : Fin n → Bool, (W G (List.ofFn x)).getD o false = h x) :
    ∃ (G' : List Gate) (out' : ℕ), FT G' ∧ G'.length + 1 = G.length ∧
      (∀ x : Fin n → Bool, (W G' (List.ofFn x)).getD out' false = h x) ∧
      ∀ (x : Fin n → Bool) (m : ℕ), m < n + j →
        (W G' (List.ofFn x)).getD m false = (W G (List.ofFn x)).getD m false := by
  have key : ∀ (x : Fin n → Bool) (m : ℕ),
      (W (del G j T) (List.ofFn x)).getD m false
        = (W G (List.ofFn x)).getD (up (n + j) m) false := by
    intro x
    exact sim G j T (List.ofFn x) n (by simp) hj (fun k g hk hg => hT x k g hk hg)
  have hlen := del_len G j T hj
  have hFT : FT (del G j T) := by
    intro g hg
    unfold del at hg
    rcases List.mem_append.mp hg with h1 | h1
    · exact hF g (List.mem_of_mem_take h1)
    · obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp h1
      exact hTF g0 (List.mem_of_mem_drop hg0)
  have hlow : ∀ (x : Fin n → Bool) (m : ℕ), m < n + j →
      (W (del G j T) (List.ofFn x)).getD m false = (W G (List.ofFn x)).getD m false := by
    intro x m hm
    rw [key x m, show up (n + j) m = m by simp only [up]; split_ifs <;> omega]
  by_cases hout : out = n + j
  · obtain ⟨o, hon, hox⟩ := ho hout
    exact ⟨del G j T, o, hFT, hlen, fun x => by rw [hlow x o hon]; exact hox x, hlow⟩
  · refine ⟨del G j T, sh (n + j) out, hFT, hlen, ?_, hlow⟩
    intro x
    rw [key x, ← hf x]
    congr 1
    simp only [up, sh]
    split_ifs <;> omega

theorem sdl (n : ℕ) (h : (Fin n → Bool) → Bool) (hnc : ∃ x y : Fin n → Bool, h x ≠ h y)
    (G : List Gate) (out : ℕ) (hF : FT G)
    (hf : ∀ x : Fin n → Bool, (W G (List.ofFn x)).getD out false = h x)
    (j : ℕ) (hj : j < G.length) (hR : Red n G j) :
    ∃ (G' : List Gate) (out' : ℕ), FT G' ∧ G'.length + 1 = G.length ∧
      (∀ x : Fin n → Bool, (W G' (List.ofFn x)).getD out' false = h x) ∧
      ∀ (x : Fin n → Bool) (m : ℕ), m < n + j →
        (W G' (List.ofFn x)).getD m false = (W G (List.ofFn x)).getD m false := by
  rcases hR with ⟨b, hb⟩ | ⟨o, hoj, hoe⟩
  · have ho : out = n + j → ∃ o, o < n + j ∧
        ∀ x : Fin n → Bool, (W G (List.ofFn x)).getD o false = h x := by
      intro hout
      exfalso
      obtain ⟨x, y, hxy⟩ := hnc
      apply hxy
      rw [← hf x, ← hf y, hout, hb x, hb y]
    cases b with
    | false =>
      refine fin2 n h G out hF hf j hj (Ts (n + j) (n + G.length))
        (fun g hg => Ts_fan _ _ g (hF g hg)) ?_ ho
      intro x k g _ _ ρ ρ' h1 h2 h5 h3 h4
      apply Ts_eval _ _ g ρ ρ' h1
      rw [h2, hb x]
      exact h4 _ (by omega)
    | true =>
      refine fin2 n h G out hF hf j hj (Tt (n + j))
        (fun g hg => Tt_fan _ g (hF g hg)) ?_ ho
      intro x k g _ hg ρ ρ' h1 h2 h5 h3 h4
      exact Tt_eval _ g (hF g (List.mem_of_getElem? hg)).1 ρ ρ' h1 (h2.trans (hb x))
  · refine fin2 n h G out hF hf j hj (Ts (n + j) o)
      (fun g hg => Ts_fan _ _ g (hF g hg)) ?_ ?_
    · intro x k g _ _ ρ ρ' h1 h2 h5 h3 h4
      apply Ts_eval _ _ g ρ ρ' h1
      have e : sh (n + j) o = o := by
        simp only [sh]; split_ifs <;> omega
      have a1 := h1 o (by omega)
      rw [e] at a1
      rw [a1, h5 o hoj, h2]
      exact (hoe x).symm
    · intro hout
      exact ⟨o, hoj, fun x => by rw [← hoe x, ← hout]; exact hf x⟩

end P2631
namespace PEqualNP.Outside.L_meta_8259.Restorer
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity P2631

def signal (s : List Bool) (k : Nat) := s.getD k false
def atGate (g : Gate) (s : List Bool) := g.op.eval (g.inputs.map (signal s))
def rel (u : Nat) (s t : List Bool) : Prop :=
  ∀ k, k≠u → signal s k=true → signal t k=true
def posGate (u : Nat) (g : Gate) : Prop := (g.op=.and ∨ g.op=.or) ∧ u∉g.inputs
def preGate (u : Nat) (g : Gate) : Prop := posGate u g ∨ (g.op=.not ∧ g.inputs.head?=some u)

theorem snoc_signal (s : List Bool) (v : Bool) (i : Nat) :
    signal (s++[v]) i = if i=s.length then v else signal s i := by
  unfold signal
  rcases lt_trichotomy i s.length with h|h|h
  · rw [ite_eq_right (by omega)]
    simp [List.getD_eq_getElem?_getD,List.getElem?_append_left h]
  · subst i
    simp [List.getD_eq_getElem?_getD]
  · rw [ite_eq_right (by omega)]
    rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]

theorem snoc_rel (u : Nat) (s t : List Bool) (x y : Bool) (lens : s.length=t.length)
    (h : rel u s t) (v : x=true → y=true) : rel u (s++[x]) (t++[y]) := by
  intro k ku
  rw [snoc_signal,snoc_signal,←lens]
  split <;> first | exact v | exact h k ku

theorem not_value (g : Gate) (w : Nat) (op : g.op=.not) (first : g.inputs.head?=some w)
    (s : List Bool) : atGate g s = !signal s w := by
  obtain ⟨o,ins⟩ := g
  cases ins with
  | nil => simp at first
  | cons i ins =>
    change o=.not at op
    have e : i=w := by simpa using first
    subst i
    subst o
    rfl

theorem gate_mono (u : Nat) (g : Gate) (s t : List Bool) (h : rel u s t)
    (step : preGate u g) (other : signal t u=true → signal s u=true) :
    atGate g s=true → atGate g t=true := by
  rcases step with ⟨o,no⟩|⟨o,first⟩
  · have pin (k : Nat) (hk : k∈g.inputs) : signal s k=true → signal t k=true :=
      h k (fun e => no (e ▸ hk))
    rcases o with o|o
    · simp only [atGate,o,GateOp.eval,List.all_eq_true,List.mem_map,id_eq]
      intro hs v hv
      obtain ⟨k,hk,rfl⟩ := hv
      exact pin k hk (hs _ ⟨k,hk,rfl⟩)
    · simp only [atGate,o,GateOp.eval,List.any_eq_true,List.mem_map,id_eq]
      rintro ⟨v,⟨k,hk,rfl⟩,on⟩
      exact ⟨_,⟨k,hk,rfl⟩,pin k hk on⟩
  · rw [not_value g u o first s,not_value g u o first t]
    cases hs : signal s u <;> cases ht : signal t u <;> simp_all

theorem flow (gs : List Gate) (u : Nat) (s t : List Bool) (good : ∀ g∈gs, preGate u g)
    (len : s.length=t.length) (valid : u<s.length) (h : rel u s t)
    (other : signal t u=true → signal s u=true) : rel u (W gs s) (W gs t) := by
  induction gs generalizing s t with
  | nil => exact h
  | cons g gs ih =>
    change rel u (W gs (s++[atGate g s])) (W gs (t++[atGate g t]))
    apply ih _ _ (fun g hg => good g (by simp [hg]))
      (by simp [len]) (by simp;omega) (snoc_rel u _ _ _ _ len h (gate_mono _ _ _ _ h (good g (by simp)) other))
    simpa only [snoc_signal,if_neg (show u≠s.length by omega),if_neg (show u≠t.length by omega)] using other

def bank {n : Nat} (pre : List Gate) (x : Fin n → Bool) := W pre (List.ofFn x)
def restored {n : Nat} (pre : List Gate) (q : Gate) (x : Fin n → Bool) := atGate q (bank pre x)
def result {n : Nat} (pre post : List Gate) (q : Gate) (out : Nat) (x : Fin n → Bool) (b : Bool) :=
  signal (W post (bank pre x++[b])) out

theorem raw {n : Nat} (pre : List Gate) (x : Fin n → Bool) (u : Fin n) :
    signal (bank pre x) u.val = x u := by
  unfold bank signal
  rw [W_inp _ _ _ (by simpa using u.isLt),ofFn_getD x u.val u.isLt]

theorem observe {n : Nat} (pre post : List Gate) (q : Gate) (out : Nat) (x : Fin n → Bool) :
    circuitFun n ⟨pre++q::post,out⟩ x = result pre post q out x (restored pre q x) := by
  change (W (pre++q::post) (List.ofFn x)).getD out false = _
  simp [W,bank,result,restored,atGate,signal,List.foldl_append] <;> rfl

theorem banks {n : Nat} (x y : Fin n → Bool) (u : Fin n)
    (h : ∀ i, i≠u → x i=true → y i=true) : rel u.val (List.ofFn x) (List.ofFn y) := by
  intro k ku
  by_cases hk : k<n
  · simp only [signal,ofFn_getD _ k hk]
    exact h _ (fun e => ku (congrArg Fin.val e))
  · simp only [signal,List.getD_eq_default _ _ (show (List.ofFn x).length ≤ k by simpa using Nat.le_of_not_gt hk)]
    simp

theorem pivotal {n : Nat} (pre post : List Gate) (q : Gate) (out : Nat) (u : Fin n)
    (ho : out≠u.val) (hp : ∀ g∈pre, preGate u.val g) (ht : ∀ g∈post, posGate u.val g)
    (x y : Fin n → Bool) (xy : ∀ i, i≠u → y i=x i) (xu : x u=false)
    (off : circuitFun n ⟨pre++q::post,out⟩ x=false)
    (on : circuitFun n ⟨pre++q::post,out⟩ y=true) :
    restored pre q x=false ∧ restored pre q y=true := by
  have full : ¬(restored pre q y=true → restored pre q x=true) := by
    intro down
    have start := banks y x u (fun i ne => by rw [xy i ne];exact id)
    have back : signal (List.ofFn x) u.val=true → signal (List.ofFn y) u.val=true := by
      simp only [signal,ofFn_getD _ _ u.isLt,xu]; simp
    have past := flow pre u.val _ _ hp (by simp) (by simpa using u.isLt) start back
    have size : (bank pre y).length=(bank pre x).length := by simp [bank,W_len]
    have compare := snoc_rel u.val (bank pre y) (bank pre x) _ _ size past down
    have stay (a : Fin n → Bool) (r : Bool) :
        signal (bank pre a++[r]) u.val = a u := by
      rw [snoc_signal,if_neg (by simp [bank,W_len];omega),raw]
    have finish := flow post u.val _ _ (fun g hg=>Or.inl (ht g hg)) (by simp [size])
      (by simp [bank,W_len];omega) compare (by rw [stay,stay,xu];simp)
    rw [observe] at on off
    have final := finish out ho on
    exact Bool.noConfusion (off.symm.trans final)
  cases hz : restored pre q x <;> cases ho' : restored pre q y <;> simp_all

theorem antitone_zero {n : Nat} (pre : List Gate) (q : Gate) (u : Fin n) (w : Nat)
    (hp : ∀ g∈pre, preGate u.val g) (op : q.op=.not) (one : q.inputs.head?=some w)
    (x : Fin n → Bool) (hu : x u=false) :
    restored pre q x=true → restored pre q (fun _ : Fin n=>false)=true := by
  let z : Fin n → Bool := fun _=>false
  have init := banks z x u (fun _ _ => by simp [z])
  have back : signal (List.ofFn x) u.val=true → signal (List.ofFn z) u.val=true := by
    simp only [signal,ofFn_getD _ _ u.isLt,hu];simp
  have after := flow pre u.val _ _ hp (by simp) (by simpa using u.isLt) init back
  unfold restored
  simp only [not_value q w op one]
  by_cases eq : w=u.val
  · subst w
    simp only [raw,hu]; decide
  · have one' := after w eq
    change (signal (bank pre z) w=true → signal (bank pre x) w=true) at one'
    change (!signal (bank pre x) w=true → !signal (bank pre z) w=true)
    cases ex : signal (bank pre x) w <;> cases ez : signal (bank pre z) w <;> simp_all

end PEqualNP.Outside.L_meta_8259.Restorer
namespace PEqualNP.Outside.L_meta_8259.Restorer
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity P2631

theorem suffix_mono {n : Nat} (pre post : List Gate) (q : Gate) (out : Nat)
    (u : Fin n) (ho : out≠u.val) (ht : ∀ g∈post, posGate u.val g) (x : Fin n → Bool) :
    result pre post q out x false=true → result pre post q out x true=true := by
  let s := bank pre x
  have lu : u.val<s.length := by simp [s,bank,W_len];omega
  have same : rel u.val s s := fun _ _ z=>z
  have init := snoc_rel u.val s s false true rfl same (by simp)
  have old := flow post u.val _ _ (fun g hg=>Or.inl (ht _ hg)) (by simp)
    (by simp;omega) init (by simp only [snoc_signal,if_neg (Nat.ne_of_lt lu)];exact id)
  exact old out ho

def copied (u : Nat) : Gate := ⟨.or,[u]⟩

theorem alias_down {n : Nat} (pre post : List Gate) (q : Gate) (out : Nat) (u : Fin n)
    (ft : P2631.FT (pre++q::post)) (F : (Fin n → Bool) → Bool)
    (nonconst : ∃ x y, F x≠F y)
    (eval : ∀ x, result pre post q out x (x u)=F x) :
    ∃ C : Circuit, FanInTwo C ∧ circuitFun n C = F ∧ C.size+1=(pre++q::post).length := by
  let gs := pre++copied u.val::post
  have fan : FT gs := by
    intro g hg
    change g ∈ pre++copied u.val::post at hg
    simp only [List.mem_append,List.mem_cons] at hg
    rcases hg with h | rfl | h
    · exact ft _ (by simp [h])
    · simp [copied]
    · exact ft _ (by simp [h])
  have atI : gs[pre.length]?=some (copied u.val) := by simp [gs]
  have lens : pre.length < gs.length := by simp [gs]
  have red : Red n gs pre.length := by
    right
    refine ⟨u.val,by omega,?_⟩
    intro x
    have wire := W_spec gs (List.ofFn x) pre.length (copied u.val) atI
    rw [List.length_ofFn] at wire
    simpa [copied,GateOp.eval,show u.val<n+pre.length by omega] using wire
  have agree (x : Fin n → Bool) : (W gs (List.ofFn x)).getD out false = F x := by
    have c := observe pre post (copied u.val) out x
    change (W gs (List.ofFn x)).getD out false = _ at c
    rw [c]
    have unary : restored pre (copied u.val) x = x u := by
      change (([signal (bank pre x) u.val]).any id) = x u
      simp only [List.any_cons,id_eq,List.any_nil,Bool.or_false,raw]
    rw [unary]
    exact eval x
  obtain ⟨G,o,hft,hlen,hf,_⟩ := sdl n F nonconst gs out fan agree pre.length lens red
  exact ⟨⟨G,o⟩,hft,funext hf,by simpa [gs,Circuit.size] using hlen⟩

end PEqualNP.Outside.L_meta_8259.Restorer
namespace PEqualNP.Outside.L_meta_8259
namespace Sole
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def mark {n : Nat} (S : Finset (Fin n)) (v : Fin n) := decide (v ∈ S)
section Geometry
open SimpleGraph
variable {n : ℕ} {G : SimpleGraph (Fin n)}
def girthFive (G : SimpleGraph (Fin n)) := ∀ u (p : G.Walk u u), p.IsCycle → 5 ≤ p.length

lemma triangle (h : girthFive G) {u v w : Fin n} (uv : G.Adj u v) (vw : G.Adj v w)
    (wu : G.Adj w u) : False := by
  let p := Walk.cons uv (Walk.cons vw (Walk.cons wu Walk.nil))
  have hp : p.IsCycle := by
    unfold p
    rw [Walk.cons_isCycle_iff]
    have a := uv.ne
    have b := vw.ne
    have c := wu.ne
    constructor <;> simp [Walk.cons_isPath_iff,Sym2.eq_iff,a,b,c,Ne.symm a,Ne.symm b,Ne.symm c]
  have bound := h u p hp
  simp [p] at bound

lemma square (h : girthFive G) {u a w b : Fin n} (ua : G.Adj u a) (aw : G.Adj a w)
    (wb : G.Adj w b) (bu : G.Adj b u) (uw : u ≠ w) (ab : a ≠ b) : False := by
  let p := Walk.cons ua (Walk.cons aw (Walk.cons wb (Walk.cons bu Walk.nil)))
  have hp : p.IsCycle := by
    unfold p
    rw [Walk.cons_isCycle_iff]
    have h1 := ua.ne
    have h2 := aw.ne
    have h3 := wb.ne
    have h4 := bu.ne
    constructor <;> simp [Walk.cons_isPath_iff,Sym2.eq_iff,h1,h2,h3,h4,uw,ab,
      Ne.symm h1,Ne.symm h2,Ne.symm h3,Ne.symm h4,Ne.symm uw,Ne.symm ab]
  have bound := h u p hp
  simp [p] at bound

lemma private_neighbor (h : girthFive G) {u w a b : Fin n} (uw : u ≠ w)
    (ua : G.Adj u a) (ub : G.Adj u b) (ab : a ≠ b) :
    ∃ r, G.Adj u r ∧ r ≠ w ∧ ¬ G.Adj w r := by
  by_cases aw : a = w
  · subst w
    exact ⟨b,ub,ab.symm,fun e => triangle h ua e ub.symm⟩
  by_cases bw : b = w
  · subst w
    exact ⟨a,ua,aw,fun e => triangle h ub e ua.symm⟩
  by_cases wa : G.Adj w a
  · exact ⟨b,ub,bw,fun e => square h ua wa.symm e ub.symm uw ab⟩
  · exact ⟨a,ua,aw,wa⟩
end Geometry
open SimpleGraph
variable {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n))

lemma mark_true (S : Finset (Fin n)) :
    graphFun G A (mark S) = true ↔
      (∃ i ∈ A, i ∈ S) ∨ (∃ i j, G.Adj i j ∧ i ∈ S ∧ j ∈ S) := by
  simp [graphFun,mark]

lemma off_pair (a b : Fin n) (ao : a ∉ A) (bo : b ∉ A) (ab : ¬G.Adj a b) :
    graphFun G A (mark {a,b}) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  rcases (mark_true G A _).mp yes with ⟨i,hi,mem⟩|⟨i,j,adj,hi,hj⟩
  · rcases Finset.mem_insert.mp mem with rfl|e
    · exact ao hi
    · exact bo (Finset.mem_singleton.mp e ▸ hi)
  · simp only [Finset.mem_insert,Finset.mem_singleton] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
      first | exact adj.ne rfl | exact ab adj | exact ab adj.symm

lemma off_one (a : Fin n) (ao : a ∉ A) : graphFun G A (mark {a}) = false := by
  simpa using off_pair G A a a ao ao (G.loopless.irrefl a)

lemma on_edge {a b : Fin n} (ab : G.Adj a b) (S : Finset (Fin n)) (aS : a∈S) (bS : b∈S) :
    graphFun G A (mark S) = true :=
  (mark_true G A S).mpr (Or.inr ⟨a,b,ab,aS,bS⟩)

lemma inserts_differ (S : Finset (Fin n)) (u i : Fin n)
    (diff : mark S i ≠ mark (insert u S) i) : i = u := by
  by_contra ne
  exact diff (by simp [mark,ne])

lemma common_one (hg : girthFive G) {u w : Fin n} (uw : u ≠ w) :
    ((G.neighborFinset u) ∩ G.neighborFinset w).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨ua,wa⟩ := Finset.mem_inter.mp ha
  obtain ⟨ub,wb⟩ := Finset.mem_inter.mp hb
  by_contra ab
  exact square hg ((G.mem_neighborFinset _ _).mp ua) ((G.mem_neighborFinset _ _).mp wa).symm
    ((G.mem_neighborFinset _ _).mp wb) ((G.mem_neighborFinset _ _).mp ub).symm uw ab

def independent (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y

/-- Every independent, unmarked pattern on fewer than degree(u) other coordinates
occurs on a negative board at which insertion of u changes the graph function. -/
theorem pivot_extension (hg : girthFive G) (apart : ∀ i j, G.Adj i j → i ∉ A)
    (u : Fin n) (S T : Finset (Fin n)) (absent : u ∉ S) (inside : T ⊆ S)
    (room : S.card < (G.neighborFinset u).card) (off : ∀ w ∈ T, w ∉ A)
    (ind : independent G T) :
    ∃ I : Finset (Fin n), u ∉ I ∧ (∀ w ∈ S, w ∈ I ↔ w ∈ T) ∧
      graphFun G A (mark I) = false ∧ graphFun G A (mark (insert u I)) = true := by
  classical
  let ban (w : Fin n) : Finset (Fin n) :=
    if w ∈ T then (G.neighborFinset u) ∩ G.neighborFinset w else {w}
  have cap (w) (hw : w ∈ S) : (ban w).card ≤ 1 := by
    by_cases h : w ∈ T
    · simpa [ban,h] using common_one G hg (show u ≠ w from fun e => absent (e ▸ hw))
    · simp [ban,h]
  have bill : (S.biUnion ban).card ≤ S.card := calc
    _ ≤ ∑ w ∈ S, (ban w).card := Finset.card_biUnion_le
    _ ≤ ∑ _w ∈ S, 1 := Finset.sum_le_sum cap
    _ = _ := by simp
  have gap : ¬ G.neighborFinset u ⊆ S.biUnion ban := by
    intro sub
    exact (Nat.not_le_of_gt room) ((Finset.card_le_card sub).trans bill)
  obtain ⟨t,tn,free⟩ : ∃ t ∈ G.neighborFinset u, t ∉ S.biUnion ban := by
    by_contra! h
    exact gap h
  have ut := (G.mem_neighborFinset _ _).mp tn
  have avoid (w) (hw : w ∈ S) : t ∉ ban w :=
    fun b => free (Finset.mem_biUnion.mpr ⟨w,hw,b⟩)
  have uncoupled (w) (hw : w ∈ T) : ¬G.Adj w t := by
    intro wt
    exact avoid w (inside hw) (by simp only [ban,if_pos hw,Finset.mem_inter]; exact ⟨tn,(G.mem_neighborFinset _ _).mpr wt⟩)
  have matchT (w) (hw : w ∈ S) : w ∈ insert t T ↔ w ∈ T := by
    constructor
    · intro hm
      rcases Finset.mem_insert.mp hm with rfl|h
      · by_contra h
        exact avoid _ hw (by simp [ban,h])
      · exact h
    · exact Finset.mem_insert_of_mem
  refine ⟨insert t T,?_,matchT,?_,on_edge G A ut _ (by simp) (by simp)⟩
  · intro h
    rcases Finset.mem_insert.mp h with eq|h
    · exact ut.ne eq
    · exact absent (inside h)
  · apply Bool.eq_false_iff.mpr
    intro on
    rcases (mark_true G A _).mp on with ⟨x,xa,hx⟩|⟨x,y,xy,hx,hy⟩
    · rcases Finset.mem_insert.mp hx with rfl|h
      · exact apart _ _ ut.symm xa
      · exact off _ h xa
    · rcases Finset.mem_insert.mp hx with ex|xx <;> rcases Finset.mem_insert.mp hy with ey|yy
      · exact xy.ne (ex.trans ey.symm)
      · exact uncoupled _ yy (ex ▸ xy.symm)
      · exact uncoupled _ xx (ey ▸ xy)
      · exact ind _ xx _ yy xy

end Sole
end PEqualNP.Outside.L_meta_8259
namespace PEqualNP.Outside.L_meta_8259.Sole
open PEqualNP.MetaComplexity.NestedCover

variable {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n))

/-- The gate R rises at every positive boundary of u. If its other-coordinate
trace is S, pivotal extension recovers its actual value at every negative input. -/
theorem restore_on_neg (hg : girthFive G) (apart : ∀ i j, G.Adj i j → i ∉ A)
    (u : Fin n) (S : Finset (Fin n)) (absent : u ∉ S)
    (room : S.card < (G.neighborFinset u).card)
    (R : (Fin n → Bool) → Bool) (H : Bool → Finset (Fin n) → Bool)
    (support : ∀ J : Finset (Fin n), R (mark J) = H (mark J u) (J ∩ S))
    (piv : ∀ I : Finset (Fin n), u∉I →
      graphFun G A (mark I)=false → graphFun G A (mark (insert u I))=true →
      R (mark I)=false ∧ R (mark (insert u I))=true)
    (J : Finset (Fin n)) (neg : graphFun G A (mark J)=false) :
    R (mark J)=mark J u := by
  classical
  let T := J ∩ S
  have inside : T ⊆ S := Finset.inter_subset_right
  have first : T ⊆ J := Finset.inter_subset_left
  have no : ¬graphFun G A (mark J)=true := by rw [neg]; decide
  have off : ∀ t∈T, t∉A := fun t ht ha =>
    no ((mark_true G A J).mpr (Or.inl ⟨t,ha,first ht⟩))
  have ind : independent G T := fun i hi j hj edge =>
    no ((mark_true G A J).mpr (Or.inr ⟨i,j,edge,first hi,first hj⟩))
  obtain ⟨I,ui,trace,lo,hi⟩ := pivot_extension G A hg apart u S T absent inside room off ind
  obtain ⟨before,after⟩ := piv I ui lo hi
  have si : I ∩ S = T := by
    ext x
    constructor
    · intro hx; exact (trace x (Finset.mem_inter.mp hx).2).mp (Finset.mem_inter.mp hx).1
    · intro hx; exact Finset.mem_inter.mpr ⟨(trace x (inside hx)).mpr hx,inside hx⟩
  have ti : insert u I ∩ S = T := by
    rw [← si]
    ext x
    by_cases h : x=u
    · subst x; simp [absent]
    · simp [h]
  rw [support,si] at before
  rw [support,ti] at after
  simp only [mark,decide_eq_false ui,Finset.mem_insert_self,decide_true] at before after
  rw [support]
  cases h : mark J u
  · exact before
  · exact after

theorem restore_alias (F R : (Fin n → Bool) → Bool) (u : Fin n)
    (agree : ∀ x, F x=false → R x=x u)
    (zero : R (fun _=>false)=false)
    (anti : ∀ x, x u=false → R x=true → R (fun _=>false)=true)
    (D : (Fin n → Bool) → Bool → Bool)
    (rep : ∀ x, D x (R x)=F x)
    (mono : ∀ x, D x false=true → D x true=true) :
    ∀ x, D x (x u)=F x := by
  intro x
  cases fx : F x with
  | false => rw [← agree x fx,rep,fx]
  | true =>
    have on := (rep x).trans fx
    cases rx : R x <;> cases ux : x u
    · simpa only [rx] using on
    · exact mono x (by simpa only [rx] using on)
    · have h := anti x ux rx
      rw [zero] at h
      contradiction
    · simpa only [rx] using on

end PEqualNP.Outside.L_meta_8259.Sole
namespace PEqualNP.Outside.L_meta_8259.Restorer
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover P2631 Sole
variable {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n))

theorem small_restore_impossible (hg : girthFive G) (apart : ∀ i j, G.Adj i j → i ∉ A)
    (u : Fin n) (S : Finset (Fin n)) (absent : u ∉ S)
    (pre post : List Gate) (q : Gate) (out w : Nat)
    (ho : out≠u.val) (hp : ∀ g∈pre, preGate u.val g) (ht : ∀ g∈post, posGate u.val g)
    (op : q.op=.not) (one : q.inputs.head?=some w)
    (least : IsMinimalCircuit n ⟨pre++q::post,out⟩)
    (eq : circuitFun n ⟨pre++q::post,out⟩ = graphFun G A)
    (H : Bool → Finset (Fin n) → Bool)
    (support : ∀ J : Finset (Fin n), restored pre q (mark J)=H (mark J u) (J ∩ S)) :
    (G.neighborFinset u).card ≤ S.card := by
  classical
  by_contra! room
  have piv (I : Finset (Fin n)) (ui : u∉I) (lo : graphFun G A (mark I)=false)
      (hi : graphFun G A (mark (insert u I))=true) :
      restored pre q (mark I)=false ∧ restored pre q (mark (insert u I))=true := by
    apply pivotal pre post q out u ho hp ht
    · intro i ne; simp [mark,ne]
    · simp [mark,ui]
    · rwa [eq]
    · rwa [eq]
  have h0 : graphFun G A (mark (∅ : Finset (Fin n)))=false := by
    apply Bool.eq_false_iff.mpr
    simp [mark_true]
  have zero := restore_on_neg G A hg apart u S absent room (restored pre q) H support piv ∅ h0
  have blank : mark (∅ : Finset (Fin n))=(fun _ : Fin n=>false) := by
    funext j;simp [mark]
  have z : restored pre q (fun _ : Fin n=>false)=false := by
    rw [blank] at zero
    exact zero
  have good (x : Fin n → Bool) (negative : graphFun G A x=false) :
      restored pre q x=x u := by
    let J := Finset.univ.filter (fun i => x i=true)
    have jx : mark J=x := by
      funext i
      cases h : x i <;> simp [mark,J,h]
    rw [←jx] at negative ⊢
    exact restore_on_neg G A hg apart u S absent room (restored pre q) H support piv J negative
  have D (x : Fin n → Bool) : result pre post q out x (restored pre q x) = graphFun G A x :=
    (observe pre post q out x).symm.trans (congrFun eq x)
  have same := restore_alias (graphFun G A) (restored pre q) u good z
    (antitone_zero pre q u w hp op one) (result pre post q out) D (suffix_mono pre post q out u ho ht)
  obtain ⟨t,tm⟩ := Finset.card_pos.mp (show 0<(G.neighborFinset u).card by omega)
  have edge := (G.mem_neighborFinset u t).mp tm
  have inc : ∃ x y, graphFun G A x ≠ graphFun G A y :=
    ⟨mark ∅,mark {u,t},by rw [h0,on_edge G A edge _ (by simp) (by simp)];decide⟩
  obtain ⟨C,fan,answer,saved⟩ := alias_down pre post q out u least.1 (graphFun G A) inc same
  have lb := least.2 C fan (answer.trans eq.symm)
  change (pre++q::post).length ≤ C.size at lb
  omega

end PEqualNP.Outside.L_meta_8259.Restorer
namespace PEqualNP.Outside.L_meta_8259.Sole
open PEqualNP.MetaComplexity.NestedCover
variable {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n))
theorem arm_free (apart : ∀ i j, G.Adj i j → i ∉ A)
    (u t : Fin n) (S J : Finset (Fin n)) (absent : u ∉ S) (ut : G.Adj u t)
    (miss : t ∉ S) (isol : ∀ w ∈ S, ¬G.Adj t w) (lo : graphFun G A (mark J) = false) :
    ∃ I : Finset (Fin n), u ∉ I ∧ (∀ w ∈ S, w ∈ I ↔ w ∈ J ∩ S) ∧
      graphFun G A (mark I) = false ∧ graphFun G A (mark (insert u I)) = true := by
  classical
  let B := J ∩ S
  have subsetJ : B ⊆ J := Finset.inter_subset_left
  have subsetS : B ⊆ S := Finset.inter_subset_right
  have deny : ¬ graphFun G A (mark J) = true := by rw [lo]; decide
  refine ⟨insert t B,?_,?_,?_,on_edge G A ut _ (by simp) (by simp)⟩
  · intro h
    rcases Finset.mem_insert.mp h with eq|h
    · exact ut.ne eq
    · exact absent (subsetS h)
  · intro w ws
    have diff : w ≠ t := fun eq => miss (eq ▸ ws)
    simp [B,diff]
  · apply Bool.eq_false_iff.mpr
    intro yes
    rcases (mark_true G A _).mp yes with ⟨w,wa,wb⟩|⟨x,y,xy,hx,hy⟩
    · rcases Finset.mem_insert.mp wb with rfl|wb
      · exact apart _ _ ut.symm wa
      · exact deny ((mark_true G A _).mpr (Or.inl ⟨w,wa,subsetJ wb⟩))
    · rcases Finset.mem_insert.mp hx with ex|xx <;> rcases Finset.mem_insert.mp hy with ey|yy
      · exact xy.ne (ex.trans ey.symm)
      · exact isol _ (subsetS yy) (ex ▸ xy)
      · exact isol _ (subsetS xx) (ey ▸ xy.symm)
      · exact deny ((mark_true G A _).mpr (Or.inr ⟨x,y,xy,subsetJ xx,subsetJ yy⟩))

theorem restore_on_free_arm (apart : ∀ i j, G.Adj i j → i ∉ A)
    (u : Fin n) (S : Finset (Fin n)) (absent : u ∉ S)
    (t : Fin n) (ut : G.Adj u t) (miss : t∉S) (isol : ∀ w∈S,¬G.Adj t w)
    (R : (Fin n → Bool) → Bool) (H : Bool → Finset (Fin n) → Bool)
    (support : ∀ J : Finset (Fin n), R (mark J) = H (mark J u) (J ∩ S))
    (piv : ∀ I : Finset (Fin n), u∉I →
      graphFun G A (mark I)=false → graphFun G A (mark (insert u I))=true →
      R (mark I)=false ∧ R (mark (insert u I))=true)
    (J : Finset (Fin n)) (neg : graphFun G A (mark J)=false) :
    R (mark J)=mark J u := by
  classical
  let T := J ∩ S
  have inside : T ⊆ S := Finset.inter_subset_right
  obtain ⟨I,ui,trace,lo,hi⟩ := arm_free G A apart u t S J absent ut miss isol neg
  obtain ⟨before,after⟩ := piv I ui lo hi
  have si : I ∩ S = T := by
    ext x
    constructor
    · intro hx; exact (trace x (Finset.mem_inter.mp hx).2).mp (Finset.mem_inter.mp hx).1
    · intro hx; exact Finset.mem_inter.mpr ⟨(trace x (inside hx)).mpr hx,inside hx⟩
  have ti : insert u I ∩ S = T := by
    rw [← si]
    ext x
    by_cases h : x=u
    · subst x; simp [absent]
    · simp [h]
  rw [support,si] at before
  rw [support,ti] at after
  simp only [mark,decide_eq_false ui,Finset.mem_insert_self,decide_true] at before after
  rw [support]
  cases h : mark J u
  · exact before
  · exact after

end PEqualNP.Outside.L_meta_8259.Sole
namespace PEqualNP.Outside.L_meta_8259.Restorer
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover P2631 Sole
variable {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n))

theorem touches_every_arm (apart : ∀ i j, G.Adj i j → i ∉ A)
    (u : Fin n) (S : Finset (Fin n)) (absent : u ∉ S)
    (pre post : List Gate) (q : Gate) (out w : Nat)
    (ho : out≠u.val) (hp : ∀ g∈pre, preGate u.val g) (ht : ∀ g∈post, posGate u.val g)
    (op : q.op=.not) (one : q.inputs.head?=some w)
    (least : IsMinimalCircuit n ⟨pre++q::post,out⟩)
    (eq : circuitFun n ⟨pre++q::post,out⟩ = graphFun G A)
    (H : Bool → Finset (Fin n) → Bool)
    (support : ∀ J : Finset (Fin n), restored pre q (mark J)=H (mark J u) (J ∩ S)) :
    ∀ t,G.Adj u t → t∈S ∨ ∃ w∈S,G.Adj t w := by
  classical
  intro t edge
  by_contra! missed
  obtain ⟨miss,isol⟩ := missed
  have piv (I : Finset (Fin n)) (ui : u∉I) (lo : graphFun G A (mark I)=false)
      (hi : graphFun G A (mark (insert u I))=true) :
      restored pre q (mark I)=false ∧ restored pre q (mark (insert u I))=true := by
    apply pivotal pre post q out u ho hp ht
    · intro i ne; simp [mark,ne]
    · simp [mark,ui]
    · rwa [eq]
    · rwa [eq]
  have h0 : graphFun G A (mark (∅ : Finset (Fin n)))=false := by
    apply Bool.eq_false_iff.mpr
    simp [mark_true]
  have zero := restore_on_free_arm G A apart u S absent t edge miss isol (restored pre q) H support piv ∅ h0
  have blank : mark (∅ : Finset (Fin n))=(fun _ : Fin n=>false) := by
    funext j;simp [mark]
  have z : restored pre q (fun _ : Fin n=>false)=false := by
    rw [blank] at zero
    exact zero
  have good (x : Fin n → Bool) (negative : graphFun G A x=false) :
      restored pre q x=x u := by
    let J := Finset.univ.filter (fun i => x i=true)
    have jx : mark J=x := by
      funext i
      cases h : x i <;> simp [mark,J,h]
    rw [←jx] at negative ⊢
    exact restore_on_free_arm G A apart u S absent t edge miss isol (restored pre q) H support piv J negative
  have D (x : Fin n → Bool) : result pre post q out x (restored pre q x) = graphFun G A x :=
    (observe pre post q out x).symm.trans (congrFun eq x)
  have same := restore_alias (graphFun G A) (restored pre q) u good z
    (antitone_zero pre q u w hp op one) (result pre post q out) D (suffix_mono pre post q out u ho ht)
  have inc : ∃ x y, graphFun G A x ≠ graphFun G A y :=
    ⟨mark ∅,mark {u,t},by rw [h0,on_edge G A edge _ (by simp) (by simp)];decide⟩
  obtain ⟨C,fan,answer,saved⟩ := alias_down pre post q out u least.1 (graphFun G A) inc same
  have lb := least.2 C fan (answer.trans eq.symm)
  change (pre++q::post).length ≤ C.size at lb
  omega

end PEqualNP.Outside.L_meta_8259.Restorer
namespace PEqualNP.Outside.L_meta_8259.Restorer
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity P2631

theorem antitone_slice {n : Nat} (pre : List Gate) (q : Gate) (u : Fin n) (w : Nat)
    (hp : ∀ g∈pre,preGate u.val g) (op : q.op=.not) (first : q.inputs.head?=some w)
    (x y : Fin n → Bool) (same : x u=y u) (leq : ∀ i,i≠u → x i=true → y i=true) :
    restored pre q y=true → restored pre q x=true := by
  have back : signal (List.ofFn y) u.val=true → signal (List.ofFn x) u.val=true := by
    simp only [signal,ofFn_getD _ _ u.isLt,same]; exact id
  have after := flow pre u.val _ _ hp (by simp) (by simpa using u.isLt) (banks x y u leq) back
  unfold restored
  simp only [not_value q w op first]
  by_cases eq : w=u.val
  · subst w;rw [raw,raw,same];exact id
  · have one := after w eq
    change (signal (bank pre x) w=true → signal (bank pre y) w=true) at one
    cases ex : signal (bank pre x) w <;> cases ey : signal (bank pre y) w <;> simp_all only [Bool.not_true,Bool.not_false,Bool.false_eq_true,implies_true,imp_self]
end PEqualNP.Outside.L_meta_8259.Restorer
namespace PEqualNP.Outside.L_meta_8259.Sole
open PEqualNP.MetaComplexity.NestedCover
variable {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n))

def pivotalTrace (u : Fin n) (S T : Finset (Fin n)) : Prop :=
  ∃ I : Finset (Fin n), u∉I ∧ I∩S=T ∧ graphFun G A (mark I)=false ∧
    graphFun G A (mark (insert u I))=true

/-- D comprises selected direct neighbors, E selected second neighbors.
Every second-neighbor representative has a private arm. -/
theorem trace_of_mixed (u : Fin n) (S D E T : Finset (Fin n))
    (sx : S = D ∪ E) (direct : ∀ t∈D, G.Adj u t) (off : ∀ w∈S,w∉A)
    (apart : ∀ i j,G.Adj i j → i∉A) (absent : u∉S) (ind : independent G S)
    (privateArm : ∀ w∈E, ∃ t, G.Adj u t ∧ t∉S ∧
        ∀ v∈S, G.Adj t v → v=w)
    (ts : T⊆S) (ne : T≠E) : pivotalTrace G A u S T := by
  classical
  by_cases used : ∃ t∈T,t∈D
  · obtain ⟨t,tT,tD⟩ := used
    refine ⟨T,fun h => absent (ts h),Finset.inter_eq_left.mpr ts,?_,?_⟩
    · apply Bool.eq_false_iff.mpr
      intro yes
      rcases (mark_true G A T).mp yes with ⟨w,wa,tw⟩|⟨x,y,xy,tx,ty⟩
      · exact off w (ts tw) wa
      · exact ind x (ts tx) y (ts ty) xy
    · exact on_edge G A (direct _ tD) _ (by simp) (by simp [tT])
  · have te : T⊆E := by
      intro w hw
      have inside := ts hw
      rw [sx,Finset.mem_union] at inside
      exact inside.resolve_left (fun h => used ⟨w,hw,h⟩)
    have missing : ∃ w∈E,w∉T := by
      by_contra! h
      exact ne (Finset.Subset.antisymm te h)
    obtain ⟨w,we,wt⟩ := missing
    obtain ⟨t,ut,mt,unique⟩ := privateArm w we
    refine ⟨insert t T,?_,?_,?_,on_edge G A ut _ (by simp) (by simp)⟩
    · rintro h
      rcases Finset.mem_insert.mp h with e|h
      · exact ut.ne e
      · exact absent (ts h)
    · ext v
      by_cases vv : v=t
      · subst v
        have tm : t∉T := fun h => mt (ts h)
        simp [tm,mt]
      · simp only [Finset.mem_inter,Finset.mem_insert,vv,false_or]
        exact ⟨And.left,fun hv=>⟨hv,ts hv⟩⟩
    · apply Bool.eq_false_iff.mpr
      intro yes
      rcases (mark_true G A _).mp yes with ⟨v,va,hv⟩|⟨i,j,ij,hi,hj⟩
      · rcases Finset.mem_insert.mp hv with rfl|member
        · exact apart _ _ ut.symm va
        · exact off v (ts member) va
      · rcases Finset.mem_insert.mp hi with rfl|ii <;> rcases Finset.mem_insert.mp hj with rfl|jj
        · exact G.loopless.irrefl _ ij
        · exact wt ((unique _ (ts jj) ij) ▸ jj)
        · exact wt ((unique _ (ts ii) ij.symm) ▸ ii)
        · exact ind i (ts ii) j (ts jj) ij

theorem no_exceptional_trace (u : Fin n) (D E S : Finset (Fin n)) (uoff : u∉A)
    (dS : D⊆S) (eS : E⊆S) (apartDE : Disjoint D E)
    (covers : ∀ t, G.Adj u t → t∈D ∨ ∃ w∈E, G.Adj t w) :
    ¬pivotalTrace G A u S E := by
  rintro ⟨I,ui,trace,lo,hi⟩
  have neg : ¬graphFun G A (mark I)=true := by rw [lo];decide
  have deny (t : Fin n) (ut : G.Adj u t) (ti : t∈I) : False := by
    rcases covers t ut with td|⟨w,we,tw⟩
    · have h : t∈I∩S := Finset.mem_inter.mpr ⟨ti,dS td⟩
      rw [trace] at h
      exact Finset.disjoint_left.mp apartDE td h
    · have h : w∈I∩S := trace ▸ we
      exact neg (on_edge G A tw I ti (Finset.mem_inter.mp h).1)
  rcases (mark_true G A _).mp hi with ⟨w,wa,wi⟩|⟨i,j,ij,ii,jj⟩
  · rcases Finset.mem_insert.mp wi with rfl|wi
    · exact uoff wa
    · exact neg ((mark_true G A _).mpr (Or.inl ⟨w,wa,wi⟩))
  · have ih := Finset.mem_insert.mp ii
    have jh := Finset.mem_insert.mp jj
    rcases ih with ie|im <;> rcases jh with je|jm
    · exact ij.ne (ie.trans je.symm)
    · exact deny _ (ie ▸ ij) jm
    · exact deny _ (je ▸ ij.symm) im
    · exact neg (on_edge G A ij I im jm)

/-- A single exceptional assignment of an antitone slice can only be at a
Boolean lattice endpoint: lower for a spurious true, upper for a spurious false. -/
theorem endpoint_only {V : Type} [DecidableEq V] (S E : Finset V)
    (H : Bool → Finset V → Bool)
    (anti : ∀ b X Y, X⊆Y → H b Y=true → H b X=true)
    (fixed : ∀ T⊆S,T≠E → ∀ b,H b T=b) :
    (E≠∅ → ∀ T⊆S,H false T=false) ∧ (E≠S → ∀ T⊆S,H true T=true) := by
  constructor
  · intro nonempty T _
    have empty := fixed ∅ (Finset.empty_subset _) (Ne.symm nonempty) false
    cases ex : H false T with
    | false => rfl
    | true => have h := anti false ∅ T (Finset.empty_subset _) ex;rw [empty] at h;contradiction
  · intro proper T ts
    exact anti true T S ts (fixed S (fun _ x=>x) (Ne.symm proper) true)

end PEqualNP.Outside.L_meta_8259.Sole
namespace PEqualNP.Outside.L_meta_8259.Sole
open SimpleGraph
variable {n : Nat} {G : SimpleGraph (Fin n)}
def girthSix (G : SimpleGraph (Fin n)) := ∀ u (p : G.Walk u u),p.IsCycle → 6≤p.length
def Rep (u t v : Fin n) : Prop := v=t ∨ (v≠u ∧ G.Adj t v)

lemma pentagon (hg : girthSix G) {u t a b s : Fin n} (ut : G.Adj u t) (ta : G.Adj t a)
    (ab : G.Adj a b) (bs : G.Adj b s) (su : G.Adj s u)
    (ua : u≠a) (ub : u≠b) (tb : t≠b) (ts : t≠s) (ax : a≠s) : False := by
  let p := Walk.cons ut (Walk.cons ta (Walk.cons ab (Walk.cons bs (Walk.cons su Walk.nil))))
  have cycle : p.IsCycle := by
    unfold p
    rw [Walk.cons_isCycle_iff]
    have h1 := ut.ne
    have h2 := ta.ne
    have h3 := ab.ne
    have h4 := bs.ne
    have h5 := su.ne
    constructor <;> simp [Walk.cons_isPath_iff,Sym2.eq_iff,h1,h2,h3,h4,h5,ua,ub,tb,ts,ax,
      Ne.symm h1,Ne.symm h2,Ne.symm h3,Ne.symm h4,Ne.symm h5,Ne.symm ua,Ne.symm ub,
      Ne.symm tb,Ne.symm ts,Ne.symm ax]
  have bound := hg u p cycle
  simp [p] at bound

lemma separated (hg : girthSix G) {u t s a b : Fin n} (ut : G.Adj u t) (us : G.Adj u s)
    (ts : t≠s) (ra : Rep (G:=G) u t a) (rb : Rep (G:=G) u s b) :
    a≠b ∧ ¬G.Adj a b := by
  have five : girthFive G := fun v p h => by have := hg v p h; omega
  have apart : ¬G.Adj t s := fun h=>triangle five ut h us.symm
  rcases ra with rfl|⟨au,ta⟩ <;> rcases rb with rfl|⟨bu,sb⟩
  · exact ⟨ts,apart⟩
  · refine ⟨fun eq=>apart (eq.symm ▸ sb.symm),fun tb=>square five ut tb sb.symm us.symm bu.symm ts⟩
  · refine ⟨fun eq=>apart (eq ▸ ta),fun ax=>square five ut ta ax us.symm au.symm ts⟩
  · have ax : a≠s := fun e=>apart (e ▸ ta)
    have tb : t≠b := fun e=>apart (e.symm ▸ sb.symm)
    exact ⟨fun eq=>square five ut ta (eq.symm ▸ sb.symm) us.symm au.symm ts,
      fun ab=>pentagon hg ut ta ab sb.symm us.symm au.symm bu.symm tb ts ax⟩

theorem actual_rep_geometry (hg : girthSix G) (u : Fin n) (f : Fin n → Fin n)
    (rep : ∀ t,G.Adj u t → Rep (G:=G) u t (f t))
    (S : Finset (Fin n)) (span : ∀ x,x∈S ↔ ∃ t,G.Adj u t ∧ f t=x) :
    independent G S ∧ ∀ w∈S, ¬G.Adj u w →
      ∃ t,G.Adj u t ∧ t∉S ∧ ∀ v∈S,G.Adj t v → v=w := by
  constructor
  · intro a ha b hb ab
    obtain ⟨t,ut,rfl⟩ := (span _).mp ha
    obtain ⟨s,us,rfl⟩ := (span _).mp hb
    by_cases eq : t=s
    · subst s; exact ab.ne rfl
    · exact (separated hg ut us eq (rep _ ut) (rep _ us)).2 ab
  · intro w hw off
    obtain ⟨t,ut,rfl⟩ := (span _).mp hw
    refine ⟨t,ut,?_,?_⟩
    · intro tt
      obtain ⟨s,us,fs⟩ := (span _).mp tt
      by_cases eq : t=s
      · subst s;exact off (fs.symm ▸ ut)
      · exact (separated hg ut us eq (Or.inl rfl) (rep _ us)).1 fs.symm
    · intro v hv tv
      obtain ⟨s,us,rfl⟩ := (span _).mp hv
      by_cases eq : t=s
      · subst s;rfl
      · exact ((separated hg ut us eq (Or.inl rfl) (rep _ us)).2 tv).elim

end PEqualNP.Outside.L_meta_8259.Sole
namespace PEqualNP.Outside.L_meta_8259.Sole
open SimpleGraph
variable {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n))

theorem exact_traces (hg : girthSix G) (apart : ∀ i j,G.Adj i j → i∉A) (u : Fin n) (uoff : u∉A)
    (f : Fin n → Fin n) (rep : ∀ t,G.Adj u t → Rep (G:=G) u t (f t))
    (S : Finset (Fin n)) (span : ∀ x,x∈S ↔ ∃ t,G.Adj u t ∧ f t=x)
    (T : Finset (Fin n)) (ts : T⊆S) :
    pivotalTrace G A u S T ↔ T≠S.filter (fun t=>¬G.Adj u t) := by
  classical
  let D := S.filter (fun t=>G.Adj u t)
  let E := S.filter (fun t=>¬G.Adj u t)
  have covers (t : Fin n) (ut : G.Adj u t) : t∈D ∨ ∃ w∈E,G.Adj t w := by
    have mem : f t∈S := (span _).mpr ⟨t,ut,rfl⟩
    rcases rep _ ut with eq|⟨fu,tf⟩
    · left
      exact Finset.mem_filter.mpr ⟨eq ▸ mem,ut⟩
    · have deny : ¬G.Adj u (f t) := fun adj=>triangle (fun v p h=>by have := hg v p h;omega) ut tf adj.symm
      exact Or.inr ⟨f t,Finset.mem_filter.mpr ⟨mem,deny⟩,tf⟩
  have separate : Disjoint D E := by
    apply Finset.disjoint_left.mpr
    intro w dw ew
    exact (Finset.mem_filter.mp ew).2 (Finset.mem_filter.mp dw).2
  have geom := actual_rep_geometry hg u f rep S span
  have avoid (w : Fin n) (ws : w∈S) : w≠u ∧ w∉A := by
    obtain ⟨t,ut,rfl⟩ := (span _).mp ws
    rcases rep _ ut with eq|⟨off,adj⟩
    · rw [eq];exact ⟨ut.ne.symm,apart _ _ ut.symm⟩
    · exact ⟨off,apart _ _ adj.symm⟩
  change pivotalTrace G A u S T ↔ T≠E
  constructor
  · intro pit eq
    exact no_exceptional_trace G A u D E S uoff (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      separate covers (eq ▸ pit)
  · intro ne
    apply trace_of_mixed G A u S D E T _ (fun t ht=>(Finset.mem_filter.mp ht).2)
      (fun t ht=>(avoid t ht).2) apart (fun h=>(avoid u h).1 rfl) geom.1 _ ts ne
    · ext t
      simp only [D,E,Finset.mem_union,Finset.mem_filter]
      by_cases h : G.Adj u t <;> simp [h]
    · intro w we
      obtain ⟨ws,off⟩ := Finset.mem_filter.mp we
      exact geom.2 w ws off

end PEqualNP.Outside.L_meta_8259.Sole
namespace PEqualNP.Outside.L_meta_8259.Sole
open SimpleGraph
variable {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

theorem span_of_hits (hg : girthSix G) (u : Fin n) (S : Finset (Fin n))
    (small : S.card ≤ (G.neighborFinset u).card)
    (hit : ∀ t,G.Adj u t → ∃ w∈S,Rep (G:=G) u t w) :
    ∃ f : Fin n → Fin n,(∀ t,G.Adj u t → Rep (G:=G) u t (f t)) ∧
      ∀ w,w∈S ↔ ∃ t,G.Adj u t ∧ f t=w := by
  classical
  let f (t : Fin n) : Fin n := if h : G.Adj u t then (hit t h).choose else u
  have prop (t : Fin n) (ht : G.Adj u t) : f t∈S ∧ Rep (G:=G) u t (f t) := by
    simpa [f,ht] using (hit t ht).choose_spec
  refine ⟨f,fun t ht=>(prop t ht).2,?_⟩
  let N := G.neighborFinset u
  have mem (t : Fin n) : t∈N ↔ G.Adj u t := G.mem_neighborFinset u t
  have sub : N.image f ⊆ S := by
    intro w hw
    obtain ⟨t,tm,rfl⟩ := Finset.mem_image.mp hw
    exact (prop t ((mem t).mp tm)).1
  have injection : Set.InjOn f (↑N) := by
    intro t ht s hs same
    by_contra diff
    have ut := (mem t).mp ht
    have us := (mem s).mp hs
    exact (separated hg ut us diff (prop t ut).2 (prop s us).2).1 same
  have eqsize : (N.image f).card=N.card := Finset.card_image_iff.mpr injection
  have eq : N.image f=S := Finset.eq_of_subset_of_card_le sub (by rw [eqsize];exact small)
  intro w
  rw [←eq,Finset.mem_image]
  constructor
  · rintro ⟨t,tm,yes⟩;exact ⟨t,(mem t).mp tm,yes⟩
  · rintro ⟨t,ut,yes⟩;exact ⟨t,(mem t).mpr ut,yes⟩

end PEqualNP.Outside.L_meta_8259.Sole
namespace PEqualNP.Outside.L_meta_8259.Sole
open PEqualNP.MetaComplexity.NestedCover
variable {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n))

theorem fixed_except (u : Fin n) (S : Finset (Fin n)) (absent : u∉S)
    (R : (Fin n → Bool) → Bool) (H : Bool → Finset (Fin n) → Bool)
    (support : ∀ J : Finset (Fin n), R (mark J)=H (mark J u) (J∩S))
    (piv : ∀ I : Finset (Fin n),u∉I → graphFun G A (mark I)=false →
      graphFun G A (mark (insert u I))=true → R (mark I)=false ∧ R (mark (insert u I))=true)
    (T : Finset (Fin n)) (hit : pivotalTrace G A u S T) : ∀ b,H b T=b := by
  obtain ⟨I,ui,trace,lo,hi⟩ := hit
  obtain ⟨off,on⟩ := piv I ui lo hi
  have inserted : insert u I∩S=T := by
    rw [←trace]
    ext x;by_cases eq : x=u
    · subst x;simp [absent]
    · simp [eq]
  rw [support,trace] at off
  rw [support,inserted] at on
  simp only [mark,decide_eq_false ui,Finset.mem_insert_self,decide_true] at off on
  intro b;cases b <;> assumption

theorem antitone_support (u : Fin n) (S : Finset (Fin n)) (absent : u∉S)
    (R : (Fin n → Bool) → Bool) (H : Bool → Finset (Fin n) → Bool)
    (support : ∀ J : Finset (Fin n), R (mark J)=H (mark J u) (J∩S))
    (anti : ∀ x y : Fin n→Bool, x u=y u → (∀ i,i≠u → x i=true → y i=true) → R y=true → R x=true) :
    ∀ b X Y,X⊆S → Y⊆S → X⊆Y → H b Y=true → H b X=true := by
  intro b X Y xs ys xy
  have noX : u∉X := fun h=>absent (xs h)
  have noY : u∉Y := fun h=>absent (ys h)
  cases b with
  | false =>
    have h := anti (mark X) (mark Y) (by simp [mark,noX,noY])
      (by intro i ne;simpa [mark] using (show i∈X → i∈Y from fun h=>xy h))
    rw [support,support,Finset.inter_eq_left.mpr xs,Finset.inter_eq_left.mpr ys] at h
    simpa [mark,noX,noY] using h
  | true =>
    have h := anti (mark (insert u X)) (mark (insert u Y)) (by simp [mark])
      (by intro i ne;simpa [mark,ne] using (show i∈X → i∈Y from fun h=>xy h))
    have same (B : Finset (Fin n)) (bs : B⊆S) : insert u B∩S=B := by
      ext w
      by_cases e : w=u
      · subst w
        have no : u∉B := fun h=>absent (bs h)
        simp [no,absent]
      · simp only [Finset.mem_inter,Finset.mem_insert,e,false_or]
        exact ⟨And.left,fun h=>⟨h,bs h⟩⟩
    rw [support,support,same X xs,same Y ys] at h
    simpa [mark] using h

end PEqualNP.Outside.L_meta_8259.Sole
namespace PEqualNP.Outside.L_meta_8259.Restorer
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover P2631 Sole
variable {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n))

theorem tight_polarity (hg : girthSix G) (apart : ∀ i j,G.Adj i j → i∉A) (u : Fin n) (uoff : u∉A)
    (has : ∃ t,G.Adj u t) (S : Finset (Fin n)) (absent : u∉S)
    (small : S.card ≤ (G.neighborFinset u).card) (pre post : List Gate) (q : Gate) (out w : Nat)
    (ho : out≠u.val) (hp : ∀ g∈pre,preGate u.val g) (ht : ∀ g∈post,posGate u.val g)
    (op : q.op=.not) (first : q.inputs.head?=some w) (least : IsMinimalCircuit n ⟨pre++q::post,out⟩)
    (eq : circuitFun n ⟨pre++q::post,out⟩ = graphFun G A)
    (H : Bool → Finset (Fin n) → Bool)
    (support : ∀ J : Finset (Fin n),restored pre q (mark J)=H (mark J u) (J∩S)) :
    let E := S.filter (fun t=>¬G.Adj u t)
    (E=∅ ∨ E=S) ∧ (∀ T⊆S,T≠E → ∀ b,H b T=b) ∧
      (E≠∅ → ∀ T⊆S,H false T=false) ∧ (E≠S → ∀ T⊆S,H true T=true) := by
  classical
  let E := S.filter (fun t=>¬G.Adj u t)
  have hits := touches_every_arm G A apart u S absent pre post q out w ho hp ht op first least eq H support
  obtain ⟨f,rep,span⟩ := span_of_hits G hg u S small (by
    intro t ut
    rcases hits t ut with ts|⟨v,vs,tv⟩
    · exact ⟨t,ts,Or.inl rfl⟩
    · exact ⟨v,vs,Or.inr ⟨fun vu=>absent (vu ▸ vs),tv⟩⟩)
  have piv (I : Finset (Fin n)) (ui : u∉I) (lo : graphFun G A (mark I)=false)
      (hi : graphFun G A (mark (insert u I))=true) :
      restored pre q (mark I)=false ∧ restored pre q (mark (insert u I))=true := by
    apply pivotal pre post q out u ho hp ht
    · intro i ne; simp [mark,ne]
    · simp [mark,ui]
    · rwa [eq]
    · rwa [eq]
  have certain (T : Finset (Fin n)) (ts : T⊆S) (ne : T≠E) : ∀ b,H b T=b :=
    fixed_except G A u S absent (restored pre q) H support piv T
      ((exact_traces G A hg apart u uoff f rep S span T ts).mpr ne)
  have anti := antitone_support u S absent (restored pre q) H support (antitone_slice pre q u w hp op first)
  have low (most : E≠∅) (T : Finset (Fin n)) (ts : T⊆S) : H false T=false := by
    have empty := certain ∅ (Finset.empty_subset _) most.symm false
    apply Bool.eq_false_iff.mpr
    intro lit
    have no := anti false ∅ T (Finset.empty_subset _) ts (Finset.empty_subset _) lit
    rw [empty] at no;contradiction
  have high (most : E≠S) (T : Finset (Fin n)) (ts : T⊆S) : H true T=true :=
    anti true T S ts (fun _ x=>x) ts (certain S (fun _ x=>x) most.symm true)
  refine ⟨?_,certain,low,high⟩
  by_contra no
  have ne0 : E≠∅ := fun h=>no (Or.inl h)
  have neS : E≠S := fun h=>no (Or.inr h)
  have same (x : Fin n → Bool) : restored pre q x=x u := by
    let J := Finset.univ.filter (fun j=>x j=true)
    have jx : mark J=x := by funext j;cases vx : x j <;> simp [mark,J,vx]
    rw [←jx,support]
    cases mark J u
    · exact low ne0 _ Finset.inter_subset_right
    · exact high neS _ Finset.inter_subset_right
  obtain ⟨t,ut⟩ := has
  have zero : graphFun G A (mark (∅ : Finset (Fin n)))=false := by
    apply Bool.eq_false_iff.mpr;simp [mark_true]
  have nc : ∃ x y,graphFun G A x≠graphFun G A y :=
    ⟨mark ∅,mark {u,t},by rw [zero,on_edge G A ut _ (by simp) (by simp)];decide⟩
  obtain ⟨C,fan,answer,saved⟩ := alias_down pre post q out u least.1 (graphFun G A) nc (by
    intro x;rw [←same x,←observe,eq])
  have lb := least.2 C fan (answer.trans eq.symm)
  change (pre++q::post).length≤C.size at lb
  omega
end PEqualNP.Outside.L_meta_8259.Restorer
namespace PEqualNP.Outside.L_meta_8259.Sole
open PEqualNP.MetaComplexity.NestedCover
variable {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n))

theorem nonconstant_zero_cofactor (u t : Fin n) (ut : G.Adj u t) (branch : 2≤(G.neighborFinset t).card) :
    ∃ x y,graphFun G A (Function.update x u false)≠graphFun G A (Function.update y u false) := by
  classical
  have two : ∃ s∈G.neighborFinset t,s≠u := by
    by_contra! no
    have sub : G.neighborFinset t ⊆ {u} := fun i hi=>Finset.mem_singleton.mpr (no _ hi)
    have bound := Finset.card_le_card sub
    rw [Finset.card_singleton] at bound
    omega
  obtain ⟨s,sm,su⟩ := two
  have ts := (G.mem_neighborFinset t s).mp sm
  let J : Finset (Fin n) := {t,s}
  have away : u∉J := by simp [J,ut.ne,su.symm]
  have no (I : Finset (Fin n)) (ui : u∉I) : Function.update (mark I) u false=mark I := by
    funext j
    by_cases ju : j=u
    · subst j;simp [mark,ui]
    · rw [Function.update_of_ne ju]
  refine ⟨mark ∅,mark J,?_⟩
  rw [no ∅ (by simp),no J away,on_edge G A ts J (by simp [J]) (by simp [J])]
  intro hi
  simpa [mark_true] using hi

end PEqualNP.Outside.L_meta_8259.Sole
