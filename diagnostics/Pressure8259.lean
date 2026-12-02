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

theorem iter (n : ℕ) (h : (Fin n → Bool) → Bool) (hnc : ∃ x y : Fin n → Bool, h x ≠ h y) :
    ∀ (k : ℕ) (S : Finset ℕ), S.card = k → ∀ (G : List Gate) (out : ℕ), FT G →
      (∀ x : Fin n → Bool, (W G (List.ofFn x)).getD out false = h x) →
      (∀ j ∈ S, j < G.length ∧ Red n G j) →
      ∃ (G' : List Gate) (out' : ℕ), FT G' ∧ G'.length + k = G.length ∧
        ∀ x : Fin n → Bool, (W G' (List.ofFn x)).getD out' false = h x := by
  intro k
  induction k with
  | zero =>
    intro S _ G out hF hf _
    exact ⟨G, out, hF, rfl, hf⟩
  | succ k ih =>
    intro S hS G out hF hf hR
    have hne : S.Nonempty := by
      rw [← Finset.card_pos]; omega
    obtain ⟨hj, hRj⟩ := hR (S.max' hne) (S.max'_mem hne)
    obtain ⟨G1, out1, hF1, hl1, hf1, hlow⟩ := sdl n h hnc G out hF hf (S.max' hne) hj hRj
    have hR1 : ∀ i ∈ S.erase (S.max' hne), i < G1.length ∧ Red n G1 i := by
      intro i hi
      have hlt : i < S.max' hne := Finset.lt_max'_of_mem_erase_max' S hne hi
      obtain ⟨_, hRi⟩ := hR i (Finset.mem_of_mem_erase hi)
      refine ⟨by omega, ?_⟩
      rcases hRi with ⟨b, hb⟩ | ⟨o, ho, hoe⟩
      · exact Or.inl ⟨b, fun x => by rw [hlow x _ (by omega)]; exact hb x⟩
      · exact Or.inr ⟨o, ho, fun x => by
          rw [hlow x _ (by omega), hlow x _ (by omega)]; exact hoe x⟩
    obtain ⟨G2, out2, hF2, hl2, hf2⟩ := ih (S.erase (S.max' hne))
      (by rw [Finset.card_erase_of_mem (S.max'_mem hne)]; omega) G1 out1 hF1 hf1 hR1
    exact ⟨G2, out2, hF2, by omega, hf2⟩

theorem gl0 (g : Gate) (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hlen : g.inputs.length ≤ 2) (q : ℕ) (c : Bool) (hq : q ∈ eff g) :
    (∃ b : Bool, ∀ ρ : ℕ → Bool, ρ q = c → g.op.eval (g.inputs.map ρ) = b) ∨
    (∃ w : ℕ, ∀ ρ : ℕ → Bool, ρ q = c → g.op.eval (g.inputs.map ρ) = ρ w) := by
  obtain ⟨op, inputs⟩ := g
  cases op with
  | and =>
    rcases inputs with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [eff, GateOp.eval] at hq
    · simp [eff, GateOp.eval] at hq
      subst hq
      exact Or.inl ⟨c, fun ρ hρ => by simp [GateOp.eval, hρ]⟩
    · simp [eff, GateOp.eval] at hq
      cases c with
      | false =>
        exact Or.inl ⟨false, fun ρ hρ => by
          rcases hq with rfl | rfl <;> simp [GateOp.eval, hρ]⟩
      | true =>
        rcases hq with rfl | rfl
        · exact Or.inr ⟨b, fun ρ hρ => by simp [GateOp.eval, hρ]⟩
        · exact Or.inr ⟨a, fun ρ hρ => by simp [GateOp.eval, hρ]⟩
    · simp at hlen
  | or =>
    rcases inputs with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [eff, GateOp.eval] at hq
    · simp [eff, GateOp.eval] at hq
      subst hq
      exact Or.inl ⟨c, fun ρ hρ => by simp [GateOp.eval, hρ]⟩
    · simp [eff, GateOp.eval] at hq
      cases c with
      | true =>
        exact Or.inl ⟨true, fun ρ hρ => by
          rcases hq with rfl | rfl <;> simp [GateOp.eval, hρ]⟩
      | false =>
        rcases hq with rfl | rfl
        · exact Or.inr ⟨b, fun ρ hρ => by simp [GateOp.eval, hρ]⟩
        · exact Or.inr ⟨a, fun ρ hρ => by simp [GateOp.eval, hρ]⟩
    · simp at hlen
  | not =>
    rcases inputs with _ | ⟨a, l⟩
    · simp [eff, GateOp.eval] at hq
    · simp [eff, GateOp.eval] at hq
      subst hq
      exact Or.inl ⟨!c, fun ρ hρ => by simp [GateOp.eval, hρ]⟩
  | mod m => simp at hop
  | maj => simp at hop

theorem gl (n : ℕ) (G : List Gate) (k : ℕ) (g : Gate) (hg : G[k]? = some g)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hlen : g.inputs.length ≤ 2) (q : ℕ) (c : Bool) (hq : q ∈ eff g)
    (hc : ∀ x : Fin n → Bool,
      (if q < n + k then (W G (List.ofFn x)).getD q false else false) = c) :
    Red n G k := by
  have key : ∀ x : Fin n → Bool, (W G (List.ofFn x)).getD (n + k) false =
      g.op.eval (g.inputs.map fun i =>
        if i < n + k then (W G (List.ofFn x)).getD i false else false) := by
    intro x
    have e := W_spec G (List.ofFn x) k g hg
    rw [List.length_ofFn] at e
    exact e
  rcases gl0 g hop hlen q c hq with ⟨b, hb⟩ | ⟨w, hw⟩
  · exact Or.inl ⟨b, fun x => by
      rw [key x]
      exact hb (fun i => if i < n + k then (W G (List.ofFn x)).getD i false else false) (hc x)⟩
  · by_cases hwk : w < n + k
    · exact Or.inr ⟨w, hwk, fun x => by
        rw [key x,
          hw (fun i => if i < n + k then (W G (List.ofFn x)).getD i false else false) (hc x)]
        exact if_pos hwk⟩
    · exact Or.inl ⟨false, fun x => by
        rw [key x,
          hw (fun i => if i < n + k then (W G (List.ofFn x)).getD i false else false) (hc x)]
        exact if_neg hwk⟩

theorem gv0 (g : Gate) (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hnor : g.op ≠ GateOp.or) (q : ℕ) (hq : q ∈ eff g) :
    (g.op = GateOp.and ∧ ∀ ρ : ℕ → Bool, g.op.eval (g.inputs.map ρ) = true → ρ q = true) ∨
    (g.op = GateOp.not ∧ ∀ ρ : ℕ → Bool, g.op.eval (g.inputs.map ρ) = !ρ q) := by
  obtain ⟨op, inputs⟩ := g
  cases op with
  | and =>
    refine Or.inl ⟨rfl, ?_⟩
    intro ρ he
    have hq' : q ∈ inputs := List.mem_of_mem_take hq
    simp only [GateOp.eval] at he
    exact List.all_eq_true.mp he (ρ q) (List.mem_map.mpr ⟨q, hq', rfl⟩)
  | or => exact absurd rfl hnor
  | not =>
    rcases inputs with _ | ⟨a, l⟩
    · simp [eff, GateOp.eval] at hq
    · simp [eff, GateOp.eval] at hq
      subst hq
      exact Or.inr ⟨rfl, fun ρ => by simp [GateOp.eval]⟩
  | mod m => simp at hop
  | maj => simp at hop

theorem gl2 (g : Gate) (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hlen : g.inputs.length ≤ 2) (v p : ℕ) (hvp : v ≠ p) (hv : v ∈ eff g) (hp : p ∈ eff g) :
    (∀ ρ : ℕ → Bool, g.op.eval (g.inputs.map ρ) = (ρ v && ρ p)) ∨
    (∀ ρ : ℕ → Bool, g.op.eval (g.inputs.map ρ) = (ρ v || ρ p)) := by
  obtain ⟨op, inputs⟩ := g
  cases op with
  | and =>
    rcases inputs with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [eff, GateOp.eval] at hv
    · simp [eff, GateOp.eval] at hv hp
      omega
    · simp [eff, GateOp.eval] at hv hp
      left
      intro ρ
      rcases hv with rfl | rfl <;> rcases hp with rfl | rfl
      · exact absurd rfl hvp
      · simp [GateOp.eval]
      · simp [GateOp.eval, Bool.and_comm]
      · exact absurd rfl hvp
    · simp at hlen
  | or =>
    rcases inputs with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [eff, GateOp.eval] at hv
    · simp [eff, GateOp.eval] at hv hp
      omega
    · simp [eff, GateOp.eval] at hv hp
      right
      intro ρ
      rcases hv with rfl | rfl <;> rcases hp with rfl | rfl
      · exact absurd rfl hvp
      · simp [GateOp.eval]
      · simp [GateOp.eval, Bool.or_comm]
      · exact absurd rfl hvp
    · simp at hlen
  | not =>
    rcases inputs with _ | ⟨a, l⟩
    · simp [eff, GateOp.eval] at hv
    · simp [eff, GateOp.eval] at hv hp
      omega
  | mod m => simp at hop
  | maj => simp at hop

theorem Ts_dead (p t : ℕ) (g : Gate)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hlen : g.inputs.length ≤ 2) (hne : p ∉ eff g) (ρ ρ' : ℕ → Bool)
    (h1 : ∀ i, i ≠ p → ρ' (sh p i) = ρ i) :
    (Ts p t g).op.eval ((Ts p t g).inputs.map ρ') = g.op.eval (g.inputs.map ρ) := by
  obtain ⟨op, inputs⟩ := g
  cases op with
  | and =>
    have e : eff ⟨GateOp.and, inputs⟩ = inputs := List.take_of_length_le hlen
    rw [e] at hne
    simp only [Ts, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i hi
    have hip : i ≠ p := fun h => hne (h ▸ hi)
    simp only [Function.comp, hip, if_false]
    exact h1 i hip
  | or =>
    have e : eff ⟨GateOp.or, inputs⟩ = inputs := List.take_of_length_le hlen
    rw [e] at hne
    simp only [Ts, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i hi
    have hip : i ≠ p := fun h => hne (h ▸ hi)
    simp only [Function.comp, hip, if_false]
    exact h1 i hip
  | not =>
    rcases inputs with _ | ⟨a, l⟩
    · simp [Ts, GateOp.eval]
    · have ha : a ≠ p := by
        intro h
        apply hne
        simp [eff, GateOp.eval, h]
      simp [Ts, GateOp.eval, ha, h1 a ha]
  | mod m => simp at hop
  | maj => simp at hop

theorem pos_set (l : List Gate) (p : Gate → Bool) :
    ∃ S : Finset ℕ, S.card = (l.filter p).length ∧
      ∀ i ∈ S, ∃ g, l[i]? = some g ∧ p g = true := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨∅, by simp, by simp⟩
  | append_singleton l a ih =>
    obtain ⟨S, hS, hSp⟩ := ih
    have hlt : ∀ i ∈ S, i < l.length := by
      intro i hi
      obtain ⟨g, hg, _⟩ := hSp i hi
      by_contra hcon
      rw [List.getElem?_eq_none (by omega)] at hg
      cases hg
    by_cases hpa : p a = true
    · refine ⟨insert l.length S, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem (fun hm => by have := hlt _ hm; omega), hS]
        simp [List.filter_append, hpa]
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact ⟨a, by simp, hpa⟩
        · obtain ⟨g, hg, hpg⟩ := hSp i hi
          exact ⟨g, by rw [List.getElem?_append_left (hlt i hi)]; exact hg, hpg⟩
    · refine ⟨S, ?_, ?_⟩
      · rw [hS]; simp [List.filter_append, hpa]
      · intro i hi
        obtain ⟨g, hg, hpg⟩ := hSp i hi
        exact ⟨g, by rw [List.getElem?_append_left (hlt i hi)]; exact hg, hpg⟩

theorem eff_Rn (v B : ℕ) (g : Gate) :
    eff (Rn v B g) = (eff g).map fun i => if i = v then B else i := by
  simp [eff, Rn, List.map_take]

theorem cone (n : ℕ) (f : (Fin n → Bool) → Bool) (C : Circuit) (v : Fin n)
    (hF : FT C.gates)
    (hf : ∀ x : Fin n → Bool, (W C.gates (List.ofFn x)).getD C.output false = f x)
    (hnc : ∃ x y : Fin n → Bool,
      f (Function.update x v false) ≠ f (Function.update y v false))
    (S : Finset ℕ) (cover : ∀ k∈S, ∃ h, C.gates[k]? = some h ∧
      (h.inputs=[] ∨ v.val∈eff h ∨ ∃ j g, C.gates[j]? = some g ∧ v.val∈eff g ∧ g.op≠.or ∧ n+j∈eff h)) :
    ∃ (G' : List Gate) (out' : ℕ), FT G' ∧ G'.length + S.card ≤ C.gates.length ∧
      ∀ x : Fin n → Bool,
        (W G' (List.ofFn x)).getD out' false = f (Function.update x v false) := by
  obtain ⟨B, hB⟩ : ∃ B, B = n + C.gates.length := ⟨_, rfl⟩
  obtain ⟨G1, hG1⟩ : ∃ G1, G1 = C.gates.map (Rn v.val B) := ⟨_, rfl⟩
  obtain ⟨o1, ho1⟩ : ∃ o1, o1 = if C.output = v.val then B else C.output := ⟨_, rfl⟩
  have hlen1 : G1.length = C.gates.length := by rw [hG1, List.length_map]
  have hS : ∀ x : Fin n → Bool, ∀ m, m ≠ v.val →
      (W G1 (List.ofFn x)).getD m false
        = (W C.gates (List.ofFn (Function.update x v false))).getD m false := by
    intro x
    rw [hG1, hB]
    apply subst C.gates n v.val v.isLt (List.ofFn x) (List.ofFn (Function.update x v false))
      (by simp) (by simp)
    · intro i hi hiv
      rw [ofFn_getD x i hi, ofFn_getD (Function.update x v false) i hi,
        Function.update_apply, if_neg (fun h => hiv (congrArg Fin.val h))]
    · rw [ofFn_getD (Function.update x v false) v.val v.isLt, Function.update_apply, if_pos rfl]
  have hC1 : ∀ x : Fin n → Bool,
      (W G1 (List.ofFn x)).getD o1 false = f (Function.update x v false) := by
    intro x
    rw [← hf (Function.update x v false)]
    by_cases ho : C.output = v.val
    · rw [ho1, if_pos ho, ho, W_oob G1 (List.ofFn x) B (by rw [List.length_ofFn]; omega),
        W_inp C.gates (List.ofFn (Function.update x v false)) v.val
          (by rw [List.length_ofFn]; exact v.isLt),
        ofFn_getD (Function.update x v false) v.val v.isLt, Function.update_apply, if_pos rfl]
    · rw [ho1, if_neg ho]
      exact hS x C.output ho
  have hF1 : FT G1 := by
    intro g hg
    rw [hG1] at hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg
    have h0 := hF g0 hg0
    exact ⟨h0.1, by simp only [Rn, List.length_map]; exact h0.2⟩
  have hncf : ∃ x y : Fin n → Bool, f x ≠ f y := by
    obtain ⟨x, y, hxy⟩ := hnc
    exact ⟨_, _, hxy⟩
  have hget1 : ∀ (k : ℕ) (g : Gate), C.gates[k]? = some g → G1[k]? = some (Rn v.val B g) := by
    intro k g hg
    rw [hG1, List.getElem?_map, hg]; rfl
  have hklt : ∀ (k : ℕ) (g : Gate), C.gates[k]? = some g → k < C.gates.length := by
    intro k g hg
    by_contra hcon
    rw [List.getElem?_eq_none (by omega)] at hg
    cases hg
  have hRn1 : ∀ g ∈ C.gates, (Rn v.val B g).op ∈
      ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ (Rn v.val B g).inputs.length ≤ 2 := by
    intro g hg
    have h0 := hF g hg
    exact ⟨h0.1, by simp only [Rn, List.length_map]; exact h0.2⟩
  have hA : ∀ (k : ℕ) (g : Gate), C.gates[k]? = some g → v.val ∈ eff g → Red n G1 k := by
    intro k g hg hv
    have hm := hRn1 g (List.mem_of_getElem? hg)
    have hk := hklt k g hg
    refine gl n G1 k (Rn v.val B g) (hget1 k g hg) hm.1 hm.2 B false ?_ ?_
    · rw [eff_Rn]
      exact List.mem_map.mpr ⟨v.val, hv, if_pos rfl⟩
    · intro x
      exact if_neg (by omega)
  have hSR : ∀ i∈S, i<G1.length ∧ Red n G1 i := by
    intro k hk
    obtain ⟨h,hh,why⟩ := cover k hk
    refine ⟨by have := hklt k h hh;omega,?_⟩
    rcases why with empty|direct|⟨j,g,hgj,hgv,hgor,hph⟩
    · refine Or.inl ⟨h.op.eval [], fun x => ?_⟩
      have eq := W_spec G1 (List.ofFn x) k _ (hget1 k h hh)
      simpa [Rn, empty] using eq
    · exact hA k h hh direct
    · have hgC := List.mem_of_getElem? hgj
      have hj := hklt j g hgj
      have hkey1 : ∀ x : Fin n → Bool, (W G1 (List.ofFn x)).getD (n + j) false =
          (Rn v.val B g).op.eval ((Rn v.val B g).inputs.map fun i =>
            if i < n + j then (W G1 (List.ofFn x)).getD i false else false) := by
        intro x
        have e := W_spec G1 (List.ofFn x) j _ (hget1 j g hgj)
        rw [List.length_ofFn] at e
        exact e
      have hBeff : B ∈ eff (Rn v.val B g) := by
        rw [eff_Rn]
        exact List.mem_map.mpr ⟨v.val, hgv, if_pos rfl⟩
      have hBj : ¬ B < n + j := by omega
      obtain ⟨c, hc⟩ : ∃ c : Bool, ∀ x : Fin n → Bool,
          (W G1 (List.ofFn x)).getD (n + j) false = c := by
        rcases gv0 (Rn v.val B g) (hRn1 g hgC).1 hgor B hBeff with ⟨_, hand⟩ | ⟨_, hnot⟩
        · refine ⟨false, fun x => ?_⟩
          rw [hkey1 x]
          apply Bool.eq_false_iff.mpr
          intro he
          have h2 := hand _ he
          rw [if_neg hBj] at h2
          cases h2
        · refine ⟨true, fun x => ?_⟩
          rw [hkey1 x, hnot, if_neg hBj]
          rfl
      have hm := hRn1 h (List.mem_of_getElem? hh)
      refine gl n G1 k (Rn v.val B h) (hget1 k h hh) hm.1 hm.2 (n+j)
        (if n+j < n+k then c else false) ?_ ?_
      · rw [eff_Rn]
        exact List.mem_map.mpr ⟨n+j,hph,if_neg (by have := v.isLt;omega)⟩
      · intro x
        rw [hc x]
  obtain ⟨G',out',hF',hl',hf'⟩ := iter n (fun x => f (Function.update x v false)) hnc S.card S rfl G1 o1 hF1 hC1 hSR
  exact ⟨G',out',hF',by omega,hf'⟩

end P2631

namespace P2631
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem congr_eff (g : Gate) (fan : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (arity : g.inputs.length≤2) (s t : ℕ → Bool) (h : ∀ i ∈ eff g, s i=t i) :
    g.op.eval (g.inputs.map s)=g.op.eval (g.inputs.map t) := by
  rcases fan with op|op|op
  · apply congrArg g.op.eval
    apply List.map_congr_left
    intro k hk
    apply h k
    simpa [eff,op,GateOp.eval,List.take_of_length_le arity] using hk
  · apply congrArg g.op.eval
    apply List.map_congr_left
    intro k hk
    apply h k
    simpa [eff,op,GateOp.eval,List.take_of_length_le arity] using hk
  · change g.op=.not at op
    cases gs : g.inputs with
    | nil => simp
    | cons a as =>
      have aa := h a (by simp [eff,op,GateOp.eval,gs])
      simp [op,gs,GateOp.eval,aa]

/-- An internal wire used only by AND gates controlled by the deleted raw
variable can itself be set to zero on the restricted function. -/
def mute (C : Circuit) (j : ℕ) : Circuit := ⟨C.gates.set j ⟨.or, []⟩, C.output⟩

theorem muted {n : ℕ} (C : Circuit) (v : Fin n) (j : ℕ) (fan : FanInTwo C)
    (out : C.output ≠ n+j)
    (mask : ∀ i g, C.gates[i]? = some g → j < i → n+j ∈ eff g →
       g.op=.and ∧ v.val ∈ eff g) (x : Fin n → Bool) (xv : x v=false) :
    circuitFun n (mute C j) x = circuitFun n C x := by
  let D := mute C j
  have len : D.gates.length=C.gates.length := by simp [D,mute]
  have earlier (k : ℕ) (ne : k≠j) : D.gates[k]?=C.gates[k]? := by
    simp [D,mute,List.getElem?_set,ne,Ne.symm ne]
  have stable (w : ℕ) : w ≠ n+j → (W D.gates (List.ofFn x)).getD w false =
       (W C.gates (List.ofFn x)).getD w false := by
    induction w using Nat.strong_induction_on with
    | _ w ih =>
      intro ne
      by_cases raw : w<n
      · rw [W_inp _ _ _ (by simpa using raw),W_inp _ _ _ (by simpa using raw)]
      by_cases last : n+C.gates.length ≤ w
      · rw [W_oob _ _ _ (by simpa [len] using last),W_oob _ _ _ (by simpa using last)]
      let i := w-n
      have wi : n+i=w := by dsimp [i];omega
      have il : i<C.gates.length := by omega
      have ij : i≠j := by omega
      let g := C.gates[i]
      have pos : C.gates[i]?=some g := List.getElem?_eq_getElem il
      have q := W_spec C.gates (List.ofFn x) i g pos
      have t := W_spec D.gates (List.ofFn x) i g ((earlier i ij).trans pos)
      simp only [List.length_ofFn,wi] at q t
      rw [q,t]
      by_cases hit : j < i ∧ n+j∈eff g
      · obtain ⟨op,pin⟩ := mask i g pos hit.1 hit.2
        have gateZero (gs : List Gate) : g.op.eval (g.inputs.map fun k => if k<w then
            (W gs (List.ofFn x)).getD k false else false)=false := by
          rw [op,GateOp.eval]
          apply Bool.eq_false_iff.mpr
          intro h
          have pin' : v.val ∈ g.inputs := List.mem_of_mem_take pin
          have b := List.all_eq_true.mp h _ (List.mem_map.mpr ⟨v.val,pin',rfl⟩)
          have vw : v.val < w := by have := v.isLt; omega
          change (if v.val < w then (W gs (List.ofFn x)).getD v.val false else false)=true at b
          rw [if_pos vw,W_inp gs (List.ofFn x) v.val (by simpa using v.isLt),ofFn_getD x v.val v.isLt,xv] at b
          contradiction
        exact (gateZero D.gates).trans (gateZero C.gates).symm
      · apply congr_eff g (fan g (List.mem_of_getElem? pos)).1 (fan g (List.mem_of_getElem? pos)).2
        intro k hk
        by_cases small : k<w
        · simp only [if_pos small]
          apply ih k small
          rintro rfl
          exact hit ⟨by omega,hk⟩
        · simp [small]
  exact stable C.output out

/-- P pays for gates upstream of the pinned AND readers, in addition to
readers and their downstream constant consumers. -/
theorem backward {n : ℕ} (C : Circuit) (v : Fin n) (j : ℕ) (fan : FanInTwo C)
    (out : C.output≠n+j) (bound : j<C.gates.length)
    (mask : ∀ i g, C.gates[i]?=some g → j < i → n+j∈eff g → g.op=.and ∧ v.val∈eff g)
    (nc : ∃ x y, circuitFun n C (Function.update x v false)≠circuitFun n C (Function.update y v false))
    (S : Finset ℕ) (fresh : j∉S)
    (pay : ∀ i∈S, ∃ h, C.gates[i]?=some h ∧ (v.val∈eff h ∨
      ∃ k g, k≠j ∧ C.gates[k]?=some g ∧ v.val∈eff g ∧ g.op≠.or ∧ n+k∈eff h)) :
    ∃ t, t+(S.card+1)≤C.size ∧ HasCircuitSize n (fun x => circuitFun n C (Function.update x v false)) t := by
  classical
  let D := mute C j
  have pass (x : Fin n → Bool) : circuitFun n D (Function.update x v false) =
      circuitFun n C (Function.update x v false) := muted C v j fan out mask _ (by simp)
  have same (i : ℕ) (ij : i≠j) : D.gates[i]?=C.gates[i]? := by
    simp [D,mute,List.getElem?_set,ij,Ne.symm ij]
  have df : FT D.gates := by
    intro g hg
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hg
    by_cases ij : i=j
    · subst i
      simp [D,mute,List.getElem?_set,bound] at hi
      subst g
      simp
    · rw [same i ij] at hi
      exact fan g (List.mem_of_getElem? hi)
  have key := cone n (circuitFun n D) D v df (fun _ => rfl)
    (by obtain ⟨x,y,h⟩ := nc; exact ⟨x,y,by simpa only [pass] using h⟩) (insert j S) (by
       intro i hi
       rcases Finset.mem_insert.mp hi with rfl|hs
       · exact ⟨⟨.or,[]⟩,by simp [D,mute,List.getElem?_set,bound],Or.inl rfl⟩
       · obtain ⟨h,hpos,raw|⟨k,g,kj,pg,vg,go,gh⟩⟩ := pay i hs
         · exact ⟨h,(same i (fun e => fresh (e ▸ hs))).trans hpos,Or.inr (Or.inl raw)⟩
         · exact ⟨h,(same i (fun e => fresh (e ▸ hs))).trans hpos,Or.inr (Or.inr
             ⟨k,g,(same k kj).trans pg,vg,go,gh⟩)⟩)
  obtain ⟨gs,o,fit,size,ev⟩ := key
  refine ⟨gs.length,?_,⟨⟨gs,o⟩,fit,le_rfl,fun x => (ev x).trans (pass x)⟩⟩
  simpa [D,mute,Circuit.size,Finset.card_insert_of_notMem fresh] using size

end P2631
namespace C4095
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity P2631

/-- A non-output gate of a smallest circuit has a later effective reader. -/
theorem live {n : ℕ} (C : Circuit) (hmin : IsMinimalCircuit n C) (j : ℕ)
    (hj : j<C.gates.length) (out : C.output≠n+j) :
    ∃ k h, j<k ∧ C.gates[k]?=some h ∧ n+j∈eff h := by
  by_contra! no
  let f := circuitFun n C
  have eval (x : Fin n → Bool) : (W C.gates (List.ofFn x)).getD C.output false=f x := rfl
  obtain ⟨gs,o,fan,cut,ev,_⟩ := fin2 n f C.gates C.output hmin.1 eval j hj
    (Ts (n+j) 0) (fun g hg => Ts_fan _ _ g (hmin.1 g hg)) (by
      intro x k h jk hk ρ ρ' same _ _ _ _
      have ok := hmin.1 h (List.mem_of_getElem? hk)
      exact Ts_dead _ _ h ok.1 ok.2 (no (k+1) h (by omega) hk) ρ ρ' same)
    (fun ex => False.elim (out ex))
  let D : Circuit := ⟨gs,o⟩
  have lower := hmin.2 D fan (funext ev)
  change C.gates.length≤gs.length at lower
  omega

end C4095
namespace P2631
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem no_recombine {n : ℕ} (f : (Fin n → Bool) → Bool) (C : Circuit) (v : Fin n)
    (hF : FT C.gates)
    (hf : ∀ x : Fin n → Bool, (W C.gates (List.ofFn x)).getD C.output false = f x)
    (hmin : ∀ t, HasCircuitSize n f t → C.size≤t) (hncf : ∃ x y, f x≠f y)
    (j k : ℕ) (g h : Gate) (hgj : C.gates[j]? = some g) (hk : C.gates[k]? = some h)
    (hgor : g.op≠.or) (hgv : v.val∈eff g) (hph : n+j∈eff h) (hvh : v.val∈eff h) : False := by
  have hgF := hF g (List.mem_of_getElem? hgj)
  have hhF := hF h (List.mem_of_getElem? hk)
  have hkl : k<C.gates.length := by
    by_contra no
    rw [List.getElem?_eq_none (by omega)] at hk
    contradiction
  have hkeyj : ∀ x : Fin n → Bool, (W C.gates (List.ofFn x)).getD (n + j) false =
      g.op.eval (g.inputs.map fun i =>
        if i < n + j then (W C.gates (List.ofFn x)).getD i false else false) := by
    intro x
    have e := W_spec C.gates (List.ofFn x) j g hgj
    rw [List.length_ofFn] at e
    exact e
  have hkR : Red n C.gates k := by
    rcases Nat.lt_or_ge j k with hjk | hjk
    · have hkeyk : ∀ x : Fin n → Bool, (W C.gates (List.ofFn x)).getD (n + k) false =
          h.op.eval (h.inputs.map fun i =>
            if i < n + k then (W C.gates (List.ofFn x)).getD i false else false) := by
        intro x
        have e := W_spec C.gates (List.ofFn x) k h hk
        rw [List.length_ofFn] at e
        exact e
      have hvk : v.val < n + k := by have := v.isLt; omega
      have hvj : v.val < n + j := by have := v.isLt; omega
      have hpk : n + j < n + k := by omega
      have hgval := gv0 g hgF.1 hgor v.val hgv
      rcases gl2 h hhF.1 hhF.2 v.val (n + j) (by have := v.isLt; omega) hvh hph with
        hand | hor
      · have e1 : ∀ x : Fin n → Bool, (W C.gates (List.ofFn x)).getD (n + k) false =
            ((W C.gates (List.ofFn x)).getD v.val false &&
              (W C.gates (List.ofFn x)).getD (n + j) false) := by
          intro x
          rw [hkeyk x, hand, if_pos hvk, if_pos hpk]
        rcases hgval with ⟨_, hg1⟩ | ⟨_, hg2⟩
        · refine Or.inr ⟨n + j, hpk, fun x => ?_⟩
          rw [e1 x]
          cases hw : (W C.gates (List.ofFn x)).getD (n + j) false with
          | false => simp
          | true =>
            have h2 := hg1 _ ((hkeyj x).symm.trans hw)
            rw [if_pos hvj] at h2
            rw [h2]; rfl
        · refine Or.inl ⟨false, fun x => ?_⟩
          rw [e1 x, hkeyj x, hg2, if_pos hvj]
          cases (W C.gates (List.ofFn x)).getD v.val false <;> rfl
      · have e1 : ∀ x : Fin n → Bool, (W C.gates (List.ofFn x)).getD (n + k) false =
            ((W C.gates (List.ofFn x)).getD v.val false ||
              (W C.gates (List.ofFn x)).getD (n + j) false) := by
          intro x
          rw [hkeyk x, hor, if_pos hvk, if_pos hpk]
        rcases hgval with ⟨_, hg1⟩ | ⟨_, hg2⟩
        · refine Or.inr ⟨v.val, hvk, fun x => ?_⟩
          rw [e1 x]
          cases hw : (W C.gates (List.ofFn x)).getD (n + j) false with
          | false => simp
          | true =>
            have h2 := hg1 _ ((hkeyj x).symm.trans hw)
            rw [if_pos hvj] at h2
            rw [h2]; rfl
        · refine Or.inl ⟨true, fun x => ?_⟩
          rw [e1 x, hkeyj x, hg2, if_pos hvj]
          cases (W C.gates (List.ofFn x)).getD v.val false <;> rfl
    · exact gl n C.gates k h hk hhF.1 hhF.2 (n + j) false hph
        (fun x => if_neg (by omega))
  obtain ⟨G', out', hF', hl', hf', _⟩ := sdl n f hncf C.gates C.output hF hf k hkl hkR
  have low := hmin G'.length ⟨⟨G',out'⟩,hF',le_rfl,hf'⟩
  change C.gates.length≤G'.length at low
  omega
end P2631
namespace New7919
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity P2631 C4095
abbrev val {n : ℕ} (C : Circuit) (x : Fin n → Bool) (w : ℕ) := (W C.gates (List.ofFn x)).getD w false
def Fixed {n : ℕ} (C : Circuit) (v : Fin n) (w : ℕ) := ∃ b : Bool, ∀ x : Fin n → Bool, val C (Function.update x v false) w=b
def Paid {n : ℕ} (C : Circuit) (v : Fin n) (k : ℕ) := ∃ g, C.gates[k]?=some g ∧
  (Fixed C v (n+k) ∨ ∃ w∈eff g, Fixed C v w)

theorem semanticPrice {n : ℕ} (C : Circuit) (v : Fin n) (hF : FanInTwo C)
    (hnc : ∃ x y, circuitFun n C (Function.update x v false)≠circuitFun n C (Function.update y v false))
    (S : Finset ℕ) (cover : ∀ k∈S, Paid C v k) :
    ∃ t, t+S.card≤C.size ∧ HasCircuitSize n (fun x => circuitFun n C (Function.update x v false)) t := by
  let f := circuitFun n C
  have hf (x : Fin n → Bool) : (W C.gates (List.ofFn x)).getD C.output false=f x := rfl
  obtain ⟨B, hB⟩ : ∃ B, B = n + C.gates.length := ⟨_, rfl⟩
  obtain ⟨G1, hG1⟩ : ∃ G1, G1 = C.gates.map (Rn v.val B) := ⟨_, rfl⟩
  obtain ⟨o1, ho1⟩ : ∃ o1, o1 = if C.output = v.val then B else C.output := ⟨_, rfl⟩
  have hlen1 : G1.length = C.gates.length := by rw [hG1, List.length_map]
  have hS : ∀ x : Fin n → Bool, ∀ m, m ≠ v.val →
      (W G1 (List.ofFn x)).getD m false
        = (W C.gates (List.ofFn (Function.update x v false))).getD m false := by
    intro x
    rw [hG1, hB]
    apply subst C.gates n v.val v.isLt (List.ofFn x) (List.ofFn (Function.update x v false))
      (by simp) (by simp)
    · intro i hi hiv
      rw [ofFn_getD x i hi, ofFn_getD (Function.update x v false) i hi,
        Function.update_apply, if_neg (fun h => hiv (congrArg Fin.val h))]
    · rw [ofFn_getD (Function.update x v false) v.val v.isLt, Function.update_apply, if_pos rfl]
  have hC1 : ∀ x : Fin n → Bool,
      (W G1 (List.ofFn x)).getD o1 false = f (Function.update x v false) := by
    intro x
    rw [← hf (Function.update x v false)]
    by_cases ho : C.output = v.val
    · rw [ho1, if_pos ho, ho, W_oob G1 (List.ofFn x) B (by rw [List.length_ofFn]; omega),
        W_inp C.gates (List.ofFn (Function.update x v false)) v.val
          (by rw [List.length_ofFn]; exact v.isLt),
        ofFn_getD (Function.update x v false) v.val v.isLt, Function.update_apply, if_pos rfl]
    · rw [ho1, if_neg ho]
      exact hS x C.output ho
  have hF1 : FT G1 := by
    intro g hg
    rw [hG1] at hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg
    have h0 := hF g0 hg0
    exact ⟨h0.1, by simp only [Rn, List.length_map]; exact h0.2⟩
  have hncf : ∃ x y : Fin n → Bool, f x ≠ f y := by
    obtain ⟨x, y, hxy⟩ := hnc
    exact ⟨_, _, hxy⟩
  have hget1 : ∀ (k : ℕ) (g : Gate), C.gates[k]? = some g → G1[k]? = some (Rn v.val B g) := by
    intro k g hg
    rw [hG1, List.getElem?_map, hg]; rfl
  have hklt : ∀ (k : ℕ) (g : Gate), C.gates[k]? = some g → k < C.gates.length := by
    intro k g hg
    by_contra hcon
    rw [List.getElem?_eq_none (by omega)] at hg
    cases hg
  have hRn1 : ∀ g ∈ C.gates, (Rn v.val B g).op ∈
      ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ (Rn v.val B g).inputs.length ≤ 2 := by
    intro g hg
    have h0 := hF g hg
    exact ⟨h0.1, by simp only [Rn, List.length_map]; exact h0.2⟩

  have hSR : ∀ i∈S, i<G1.length ∧ Red n G1 i := by
    intro k hk
    obtain ⟨g,pg,fix|⟨w,hw,b,fix⟩⟩ := cover k hk
    · obtain ⟨b,hb⟩ := fix
      refine ⟨by have := hklt k g pg;omega,Or.inl ⟨b,?_⟩⟩
      intro x
      exact (hS x (n+k) (by have := v.isLt;omega)).trans (hb x)
    · have kk := hklt k g pg
      refine ⟨by omega,?_⟩
      have gm := hRn1 g (List.mem_of_getElem? pg)
      by_cases eq : w=v.val
      · subst w
        apply gl n G1 k (Rn v.val B g) (hget1 k g pg) gm.1 gm.2 B false
        · rw [eff_Rn]
          exact List.mem_map.mpr ⟨v.val,hw,if_pos rfl⟩
        · intro x
          exact if_neg (by omega)
      · apply gl n G1 k (Rn v.val B g) (hget1 k g pg) gm.1 gm.2 w (if w<n+k then b else false)
        · rw [eff_Rn]
          exact List.mem_map.mpr ⟨w,hw,if_neg eq⟩
        · intro x
          rw [hS x w eq,show (W C.gates (List.ofFn (Function.update x v false))).getD w false=b from fix x]
  obtain ⟨gs,o,fan,cost,ev⟩ := iter n (fun x => f (Function.update x v false)) hnc S.card S rfl G1 o1 hF1 hC1 hSR
  exact ⟨gs.length,by change _≤C.gates.length;omega,⟨⟨gs,o⟩,fan,le_rfl,ev⟩⟩

theorem rawFixed {n : ℕ} (C : Circuit) (v : Fin n) :
    ∀ x : Fin n → Bool, val C (Function.update x v false) v.val=false := by
  intro x
  rw [show val C (Function.update x v false) v.val = _ from
        W_inp C.gates (List.ofFn (Function.update x v false)) v.val (by simpa using v.isLt),
      ofFn_getD (Function.update x v false) v.val v.isLt]
  simp

private theorem eqGate {n : ℕ} (C : Circuit) {k : ℕ} {g : Gate} (atG : C.gates[k]?=some g)
    (x : Fin n → Bool) : val C x (n+k) =
      g.op.eval (g.inputs.map fun i => if i<n+k then val C x i else false) := by
  have h := W_spec C.gates (List.ofFn x) k g atG
  simpa only [List.length_ofFn] using h

theorem readerFixed {n : ℕ} (C : Circuit) (v : Fin n) (fan : FanInTwo C) {k g}
    (atG : C.gates[k]?=some g) (direct : v.val∈eff g) (op : g.op≠.or) : Fixed C v (n+k) := by
  have small : v.val<n+k := by have := v.isLt;omega
  rcases gv0 g (fan g (List.mem_of_getElem? atG)).1 op v.val direct with ⟨_,rule⟩|⟨_,rule⟩
  · refine ⟨false,fun x => Bool.eq_false_iff.mpr ?_⟩
    intro pos
    rw [eqGate C atG] at pos
    have := rule _ pos
    change (if v.val<n+k then val C (Function.update x v false) v.val else false)=true at this
    rw [if_pos small,rawFixed C v x] at this
    contradiction
  · exact ⟨true,fun x => by rw [eqGate C atG,rule,if_pos small,rawFixed];rfl⟩

theorem bothFixed {n : ℕ} (C : Circuit) (v : Fin n) (fan : FanInTwo C) {k g}
    (atG : C.gates[k]?=some g) {a b : ℕ} (ab : a≠b) (ha : a∈eff g) (hb : b∈eff g)
    (fa : Fixed C v a) (fb : Fixed C v b) : Fixed C v (n+k) := by
  obtain ⟨xv,fx⟩ := fa
  obtain ⟨yv,fy⟩ := fb
  have ok := fan g (List.mem_of_getElem? atG)
  rcases gl2 g ok.1 ok.2 a b ab ha hb with rule|rule
  · refine ⟨((if a<n+k then xv else false) && (if b<n+k then yv else false)),fun x => ?_⟩
    rw [eqGate C atG,rule,fx,fy]
  · refine ⟨((if a<n+k then xv else false) || (if b<n+k then yv else false)),fun x => ?_⟩
    rw [eqGate C atG,rule,fx,fy]

theorem fixedConsumer {n : ℕ} (C : Circuit) (v : Fin n) (lm : IsMinimalCircuit n C)
    (nc : ∃ x y,circuitFun n C (Function.update x v false)≠circuitFun n C (Function.update y v false))
    {i g} (atG : C.gates[i]?=some g) (f : Fixed C v (n+i)) :
    ∃ k h, i<k ∧ C.gates[k]?=some h ∧ n+i∈eff h := by
  apply live C lm i
  · by_contra! no
    rw [List.getElem?_eq_none no] at atG
    contradiction
  · intro eq
    obtain ⟨b,hb⟩ := f
    obtain ⟨x,y,diff⟩ := nc
    apply diff
    change val C _ C.output=val C _ C.output
    rw [eq,hb,hb]

/-- At one input, any two distinct non-OR readers suffice, even when both are unary
inverters or one is an inverter and the other is an AND. -/
theorem twoNonOr {n : ℕ} (C : Circuit) (v : Fin n) (lm : IsMinimalCircuit n C)
    (nc : ∃ x y,circuitFun n C (Function.update x v false)≠circuitFun n C (Function.update y v false))
    {i j : ℕ} {g h : Gate} (ij : i≠j) (gi : C.gates[i]?=some g) (hj : C.gates[j]?=some h)
    (gv : v.val∈eff g) (hv : v.val∈eff h) (gop : g.op≠.or) (hop : h.op≠.or) :
    ∃ t, t+4≤C.size ∧ HasCircuitSize n (fun x => circuitFun n C (Function.update x v false)) t := by
  classical
  have hmin (t : ℕ) : HasCircuitSize n (circuitFun n C) t → C.size≤t := by
    rintro ⟨D,fan,cost,eq⟩
    exact (lm.2 D fan (funext eq)).trans cost
  have nonconst : ∃ x y,circuitFun n C x≠circuitFun n C y := by obtain ⟨x,y,d⟩ := nc;exact ⟨_,_,d⟩
  have fi := readerFixed C v lm.1 gi gv gop
  have fj := readerFixed C v lm.1 hj hv hop
  have pi : Paid C v i := ⟨g,gi,Or.inl fi⟩
  have pj : Paid C v j := ⟨h,hj,Or.inl fj⟩
  obtain ⟨k,s,ik,ks,ksg⟩ := fixedConsumer C v lm nc gi fi
  obtain ⟨l,t,jl,lt,lth⟩ := fixedConsumer C v lm nc hj fj
  have pk : Paid C v k := ⟨s,ks,Or.inr ⟨n+i,ksg,fi⟩⟩
  have pl : Paid C v l := ⟨t,lt,Or.inr ⟨n+j,lth,fj⟩⟩
  have kj : k≠j := by
    rintro rfl
    have eq := ks.symm.trans hj
    have sv : v.val∈eff s := by rw [Option.some.inj eq];exact hv
    exact no_recombine (circuitFun n C) C v lm.1 (fun _ => rfl) hmin nonconst i k g s gi ks gop gv ksg sv
  have li : l≠i := by
    rintro rfl
    have eq := lt.symm.trans gi
    have tv : v.val∈eff t := by rw [Option.some.inj eq];exact gv
    exact no_recombine (circuitFun n C) C v lm.1 (fun _ => rfl) hmin nonconst j l h t hj lt hop hv lth tv
  have final (a b c d : ℕ) (pa : Paid C v a) (pb : Paid C v b) (pc : Paid C v c) (pd : Paid C v d)
      (ab : a≠b) (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d) (cd : c≠d) :
      ∃ s, s+4≤C.size ∧ HasCircuitSize n (fun x => circuitFun n C (Function.update x v false)) s := by
    have four : ({a,b,c,d} : Finset ℕ).card=4 := by simp [ab,ac,ad,bc,bd,cd]
    obtain ⟨s,sz,hh⟩ := semanticPrice C v lm.1 nc {a,b,c,d} (by
      intro w hw
      simp only [Finset.mem_insert,Finset.mem_singleton] at hw
      rcases hw with rfl|rfl|rfl|rfl <;> assumption)
    exact ⟨s,by simpa [four] using sz,hh⟩
  by_cases kl : k=l
  · subst l
    have eq := ks.symm.trans lt
    cases eq
    have fk := bothFixed C v lm.1 ks (show n+i≠n+j by omega) ksg lth fi fj
    obtain ⟨w,z,kw,wz,wsk⟩ := fixedConsumer C v lm nc ks fk
    have pw : Paid C v w := ⟨z,wz,Or.inr ⟨n+k,wsk,fk⟩⟩
    exact final i j k w pi pj pk pw ij (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact final i j k l pi pj pk pl ij (by omega) li.symm kj.symm (by omega) kl

end New7919
namespace New7919
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity P2631

theorem notWire {n : Nat} (C : Circuit) (fan : FanInTwo C) {j : Nat} {g : Gate}
    (site : C.gates[j]?=some g) (op : g.op=.not) (w : Nat) (pin : w∈eff g)
    (x : Fin n → Bool) : val C x (n+j) = !(if w<n+j then val C x w else false) := by
  have info := fan g (List.mem_of_getElem? site)
  rcases gv0 g info.1 (by rw [op];intro h;cases h) w pin with ⟨bad,_⟩|⟨_,rule⟩
  · rw [op] at bad;contradiction
  · rw [eqGate C site,rule]

theorem fixedRestoreFour {n : Nat} (C : Circuit) (v : Fin n) (lm : IsMinimalCircuit n C)
    (nc : ∃ x y,circuitFun n C (Function.update x v false)≠circuitFun n C (Function.update y v false))
    {i j : Nat} {g h : Gate} (ij : i<j)
    (gi : C.gates[i]?=some g) (hj : C.gates[j]?=some h)
    (gn : g.op=.not) (hn : h.op=.not) (rawPin : v.val∈eff g)
    (w : Nat) (input : w∈eff h)
    (fixed : ∀ x : Fin n → Bool, val C (Function.update x v false) (n+j)=false) :
    ∃ t, t+4≤C.size ∧ HasCircuitSize n (fun x => circuitFun n C (Function.update x v false)) t := by
  classical
  have prior : w<n+j := by
    by_contra hn'
    have h1 := notWire C lm.1 hj hn w input (Function.update (fun _=>false) v false)
    rw [fixed,if_neg hn'] at h1
    contradiction
  have high (x : Fin n → Bool) : val C (Function.update x v false) w=true := by
    have rr := notWire C lm.1 hj hn w input (Function.update x v false)
    rw [fixed,if_pos prior] at rr
    cases ex : val C (Function.update x v false) w with
    | true => rfl
    | false => rw [ex] at rr; contradiction
  have gate : n≤w := by
    by_contra! hw
    let x : Fin n → Bool := fun _=>false
    have v0 := high x
    change (W C.gates (List.ofFn (Function.update x v false))).getD w false=true at v0
    rw [W_inp _ _ _ (by simpa using hw),ofFn_getD _ w hw] at v0
    by_cases e : (⟨w,hw⟩ : Fin n)=v
    · simp [e] at v0
    · simp [Function.update_of_ne e,x] at v0
  let k := w-n
  have wk : n+k=w := Nat.add_sub_of_le gate
  have kj : k<j := by omega
  have ik : i≠k := by
    intro eq
    have wi : w=n+i := by omega
    have small : v.val<n+i := by have := v.isLt;omega
    have red : Red n C.gates j := by
      right
      refine ⟨v.val,by omega,?_⟩
      intro x
      change val C x (n+j)=val C x v.val
      rw [notWire C lm.1 hj hn w input,if_pos prior,wi,
        notWire C lm.1 gi gn v.val rawPin,if_pos small,Bool.not_not]
    have nonconstant : ∃ x y,circuitFun n C x≠circuitFun n C y := by
      obtain ⟨x,y,d⟩ := nc;exact ⟨_,_,d⟩
    obtain ⟨G,o,fan,cut,ev,_⟩ := sdl n (circuitFun n C) nonconstant C.gates C.output
      lm.1 (fun _=>rfl) j (List.getElem?_eq_some_iff.mp hj).1 red
    let dead : Circuit := ⟨G,o⟩
    have lb := lm.2 dead fan (funext ev)
    change C.gates.length≤G.length at lb
    omega
  have jl := (List.getElem?_eq_some_iff.mp hj).1
  have fetch : k<C.gates.length := by omega
  have atK : C.gates[k]?=some C.gates[k] := List.getElem?_eq_getElem fetch
  have pi : Paid C v i := ⟨_,gi,Or.inr ⟨v.val,rawPin,false,rawFixed C v⟩⟩
  have pk : Paid C v k := ⟨_,atK,Or.inl ⟨true,by simpa only [wk] using high⟩⟩
  have pj : Paid C v j := ⟨_,hj,Or.inl ⟨false,fixed⟩⟩
  obtain ⟨t,z,jt,atT,reads⟩ := fixedConsumer C v lm nc hj ⟨false,fixed⟩
  have pt : Paid C v t := ⟨_,atT,Or.inr ⟨n+j,reads,false,fixed⟩⟩
  have it : i≠t := by omega
  have kt : k≠t := by omega
  have four : ({i,k,j,t} : Finset Nat).card=4 := by
    simp [ik,it,kt,Nat.ne_of_lt kj,Nat.ne_of_lt jt,Nat.ne_of_lt ij]
  obtain ⟨s,cost,proof⟩ := semanticPrice C v lm.1 nc {i,k,j,t} (by
    intro a ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> assumption)
  exact ⟨s,by simpa [four] using cost,proof⟩

end New7919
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
namespace PEqualNP.Outside.L_meta_8259.Restorer
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover P2631 Sole
variable {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n))

theorem stored (pre post : List Gate) (q : Gate) (out : Nat) (x : Fin n → Bool) :
    New7919.val ⟨pre++q::post,out⟩ x (n+pre.length)=restored pre q x := by
  have work : W (pre++q::post) (List.ofFn x) = W post (bank pre x++[restored pre q x]) := by
    simp [W,bank,restored,atGate,signal,List.foldl_append] <;> rfl
  change (W (pre++q::post) (List.ofFn x)).getD (n+pre.length) false=_
  rw [work,W_inp _ _ _ (by simp [bank,W_len])]
  change signal (bank pre x++[restored pre q x]) (n+pre.length)=_
  rw [snoc_signal]
  simp [bank,W_len]

theorem four_or_all_neighbors (apart : ∀ i j,G.Adj i j → i∉A) (u : Fin n)
    (pre post : List Gate) (q : Gate) (out w : Nat)
    (ho : out≠u.val) (hp : ∀ g∈pre, preGate u.val g) (ht : ∀ g∈post, posGate u.val g)
    (op : q.op=.not) (first : q.inputs.head?=some w) (effw : w∈eff q)
    (i : Nat) (g : Gate) (idx : i<pre.length)
    (gi : (pre++q::post)[i]?=some g) (gn : g.op=.not) (ur : u.val∈eff g)
    (least : IsMinimalCircuit n ⟨pre++q::post,out⟩)
    (eq : circuitFun n ⟨pre++q::post,out⟩ = graphFun G A)
    (nc : ∃ x y, graphFun G A (Function.update x u false)≠graphFun G A (Function.update y u false)) :
    (∃ t,t+4≤(pre++q::post).length ∧ HasCircuitSize n (fun x => graphFun G A (Function.update x u false)) t) ∨
    (restored pre q (fun _ : Fin n=>false)=true ∧ ∀ t,G.Adj u t →
         restored pre q (mark {t})=false ∧ restored pre q (mark {u,t})=true) := by
  classical
  by_cases blank : restored pre q (fun _ : Fin n=>false)=true
  · right
    refine ⟨blank,?_⟩
    intro t ut
    apply pivotal pre post q out u ho hp ht
    · intro v ne; simp [mark,ne]
    · simp [mark,ut.ne]
    · rw [eq]
      exact off_one G A t (apart _ _ ut.symm)
    · rw [eq]
      exact on_edge G A ut _ (by simp) (by simp)
  · left
    let C : Circuit := ⟨pre++q::post,out⟩
    have ofC : circuitFun n C = graphFun G A := eq
    have fixed (x : Fin n → Bool) : New7919.val C (Function.update x u false) (n+pre.length)=false := by
      rw [show New7919.val C (Function.update x u false) (n+pre.length)=_ from
        stored pre post q out (Function.update x u false)]
      apply Bool.eq_false_iff.mpr
      exact fun he => blank (antitone_zero pre q u w hp op first _ (by simp) he)
    have qsite : C.gates[pre.length]?=some q := by simp [C]
    have ans := New7919.fixedRestoreFour C u least (by rwa [ofC]) idx gi qsite gn op ur w effw fixed
    simpa only [ofC,C,Circuit.size] using ans

end PEqualNP.Outside.L_meta_8259.Restorer
