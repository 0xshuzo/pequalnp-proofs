import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_23959

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def orChain (base cur : ℕ) : List ℕ → ℕ × List Gate
  | [] => (cur, [])
  | w :: ws =>
    let res := orChain (base + 1) base ws
    (res.1, ⟨GateOp.or, [cur, w]⟩ :: res.2)

lemma orChain_len (base cur : ℕ) (ws : List ℕ) :
    (orChain base cur ws).2.length = ws.length := by
  induction ws generalizing base cur with
  | nil => rfl
  | cons w ws ih => simp [orChain, ih]

lemma orChain_monotone (base cur : ℕ) (ws : List ℕ) :
    ∀ g ∈ (orChain base cur ws).2, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  induction ws generalizing base cur with
  | nil => simp [orChain]
  | cons w ws ih =>
    intro g hg
    simp only [orChain, List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact ⟨by simp, by simp⟩
    · exact ih (base + 1) base g hg

lemma orChain_out_lt (base cur : ℕ) (ws : List ℕ) (hcur : cur < base) :
    (orChain base cur ws).1 < base + ws.length := by
  induction ws generalizing base cur with
  | nil => simpa [orChain]
  | cons w ws ih =>
    dsimp only [orChain]
    have h := ih (base + 1) base (by omega)
    simp only [List.length_cons]
    omega

def evalGates (gs : List Gate) (w0 : List Bool) : List Bool :=
  gs.foldl (fun w gt => w ++ [gt.op.eval (gt.inputs.map fun i => w.getD i false)]) w0

lemma evalGates_append (gs1 gs2 : List Gate) (w0 : List Bool) :
    evalGates (gs1 ++ gs2) w0 = evalGates gs2 (evalGates gs1 w0) := by
  simp [evalGates, List.foldl_append]

lemma evalGates_cons (gt : Gate) (gs : List Gate) (w0 : List Bool) :
    evalGates (gt :: gs) w0 =
      evalGates gs (w0 ++ [gt.op.eval (gt.inputs.map fun i => w0.getD i false)]) := rfl

lemma evalGates_nil (w0 : List Bool) : evalGates [] w0 = w0 := rfl

lemma evalGates_prefix (gs : List Gate) (w0 : List Bool) (k : ℕ) (hk : k < w0.length) :
    (evalGates gs w0).getD k false = w0.getD k false := by
  induction gs generalizing w0 with
  | nil => rfl
  | cons gt rest ih =>
    rw [evalGates_cons, ih _ (by simp; omega)]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hk, ← List.getD_eq_getElem?_getD]

lemma evalGates_len (gs : List Gate) (w0 : List Bool) :
    (evalGates gs w0).length = w0.length + gs.length := by
  induction gs generalizing w0 with
  | nil => simp [evalGates]
  | cons gt rest ih =>
    rw [evalGates_cons, ih]
    simp [List.length_append, List.length_cons]
    omega

lemma getD_append_last (l : List Bool) (x : Bool) :
    (l ++ [x]).getD l.length false = x := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _)]
  simp

lemma getD_append_lt (l : List Bool) (x : Bool) (k : ℕ) (hk : k < l.length) :
    (l ++ [x]).getD k false = l.getD k false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hk, ← List.getD_eq_getElem?_getD]

lemma any_congr_mem {α : Type*} (l : List α) (f g : α → Bool) (h : ∀ x ∈ l, f x = g x) :
    l.any f = l.any g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.any_cons, h a (by simp), ih (fun x hx => h x (by simp [hx]))]

lemma orChain_eval (base cur : ℕ) (ws : List ℕ) (w0 : List Bool)
    (hlen : w0.length = base) (hcur : cur < base) (hws : ∀ w ∈ ws, w < base) :
    (evalGates (orChain base cur ws).2 w0).getD (orChain base cur ws).1 false =
    (w0.getD cur false || ws.any (fun w => w0.getD w false)) := by
  induction ws generalizing base cur w0 with
  | nil => simp [orChain, evalGates]
  | cons w ws ih =>
    dsimp only [orChain]
    rw [evalGates_cons, List.any_cons]
    have hstep : w0 ++ [GateOp.or.eval ([cur, w].map fun i => w0.getD i false)] =
        w0 ++ [w0.getD cur false || w0.getD w false] := by
      simp [GateOp.eval]
    rw [hstep]
    set w1 := w0 ++ [w0.getD cur false || w0.getD w false] with hw1_def
    have hlen1 : w1.length = base + 1 := by simp [hw1_def, hlen]
    have hws1 : ∀ x ∈ ws, x < base + 1 := fun x hx => by have := hws x (by simp [hx]); omega
    rw [ih (base + 1) base w1 hlen1 (by omega) hws1]
    have hget_base : w1.getD base false = (w0.getD cur false || w0.getD w false) := by
      rw [hw1_def, ← hlen, getD_append_last]
    have hany : ws.any (fun x => w1.getD x false) = ws.any (fun x => w0.getD x false) := by
      apply any_congr_mem
      intro x hx
      have hxlt : x < w0.length := by rw [hlen]; exact hws x (by simp [hx])
      rw [hw1_def, getD_append_lt _ _ _ hxlt]
    rw [hget_base, hany, Bool.or_assoc]

def build23959 (n : ℕ) : Circuit :=
  let uWs := (List.range (n - 3)).map (fun i => 3 + i)
  let uRes := orChain (2 * n) 2 uWs
  let wU := uRes.1
  let b1 := 2 * n + (n - 3)
  let vWs := (List.range (n - 2)).map (fun i => n + 2 + i)
  let vRes := orChain b1 (n + 1) vWs
  let wV := vRes.1
  let b2 := b1 + (n - 2)
  let tail : List Gate := [
    ⟨GateOp.or, [n, n + 1]⟩,
    ⟨GateOp.and, [0, wV]⟩,
    ⟨GateOp.and, [1, b2]⟩,
    ⟨GateOp.and, [wU, n]⟩,
    ⟨GateOp.or, [b2 + 1, b2 + 2]⟩,
    ⟨GateOp.or, [b2 + 4, b2 + 3]⟩
  ]
  ⟨uRes.2 ++ vRes.2 ++ tail, b2 + 5⟩

lemma getD_oneEach_left {n : ℕ} (u v : Fin n) (k : ℕ) (hk : k < n) :
    (oneEach u v).getD k false = decide (k = u.val) := by
  unfold oneEach
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hk])]
  simp [hk, Fin.ext_iff]

lemma getD_oneEach_right {n : ℕ} (u v : Fin n) (k : ℕ) (hk : k < n) :
    (oneEach u v).getD (n + k) false = decide (k = v.val) := by
  unfold oneEach
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
  simp [hk, Fin.ext_iff]

theorem L_meta_23959_body :
    ∀ n : ℕ, 3 ≤ n → PEqualNP.Represents.RepSizeAtMost (fun (u : Fin n) (v : Fin n) => decide ((u.val = 0 ∧ v.val ≠ 0) ∨ (u.val = 1 ∧ v.val ≤ 1) ∨ (2 ≤ u.val ∧ v.val = 0))) (2 * n + 1) := by
  intro n hn
  refine ⟨build23959 n, ?_, ?_, ?_⟩
  · intro g hg
    simp only [build23959, List.mem_append] at hg
    rcases hg with (hg | hg) | hg
    · exact orChain_monotone _ _ _ g hg
    · exact orChain_monotone _ _ _ g hg
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩
  · simp only [Circuit.size, build23959, List.length_append, orChain_len, List.length_map,
      List.length_range, List.length_cons, List.length_nil]
    omega
  · intro u v
    unfold Circuit.eval Circuit.wires build23959
    set uWs := (List.range (n - 3)).map (fun i => 3 + i)
    set uRes := orChain (2 * n) 2 uWs
    set b1 := 2 * n + (n - 3)
    set vWs := (List.range (n - 2)).map (fun i => n + 2 + i)
    set vRes := orChain b1 (n + 1) vWs
    set b2 := b1 + (n - 2)
    set w0 := oneEach u v
    have hw0_len : w0.length = 2 * n := by simp [w0, oneEach]; omega
    set w1 := evalGates uRes.2 w0
    set w2 := evalGates vRes.2 w1
    have hw1_len : w1.length = b1 := by
      dsimp only [w1]
      rw [evalGates_len, hw0_len, orChain_len]
      simp [uWs, b1]
    have hw2_len : w2.length = b2 := by
      dsimp only [w2]
      rw [evalGates_len, hw1_len, orChain_len]
      simp [vWs, b2]
    have hwU_lt : uRes.1 < b1 := by
      have h := orChain_out_lt (2 * n) 2 uWs (by omega)
      simpa [uRes, uWs, b1] using h
    have hwV_lt : vRes.1 < b2 := by
      have h := orChain_out_lt b1 (n + 1) vWs (by omega)
      simpa [vRes, vWs, b2] using h
    have hw1_get : ∀ k < 2 * n, w1.getD k false = w0.getD k false :=
      fun k hk => evalGates_prefix uRes.2 w0 k (by omega)
    have hw2_get : ∀ k < b1, w2.getD k false = w1.getD k false :=
      fun k hk => evalGates_prefix vRes.2 w1 k (by omega)
    have hwU_val : w2.getD uRes.1 false = decide (2 ≤ u.val) := by
      rw [hw2_get uRes.1 hwU_lt]
      have h := orChain_eval (2 * n) 2 uWs w0 hw0_len (by omega) (by
        intro w hw; simp [uWs] at hw; rcases hw with ⟨i, hi, rfl⟩; omega)
      change w1.getD uRes.1 false = _
      rw [h, getD_oneEach_left u v 2 (by omega)]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_map, List.mem_range, uWs]
      constructor
      · rintro (h | ⟨w, ⟨i, hi, rfl⟩, hw⟩)
        · omega
        · rw [getD_oneEach_left u v (3 + i) (by omega)] at hw
          have := of_decide_eq_true hw; omega
      · intro hu2
        by_cases h2u : 2 = u.val
        · exact Or.inl h2u
        · right
          refine ⟨u.val, ⟨u.val - 3, by omega, by omega⟩, ?_⟩
          rw [getD_oneEach_left u v u.val u.isLt]
          exact decide_eq_true rfl
    have hwV_val : w2.getD vRes.1 false = decide (v.val ≠ 0) := by
      have h := orChain_eval b1 (n + 1) vWs w1 hw1_len (by omega) (by
        intro w hw; simp [vWs] at hw; rcases hw with ⟨i, hi, rfl⟩; omega)
      change w2.getD vRes.1 false = _
      rw [h, hw1_get (n + 1) (by omega), getD_oneEach_right u v 1 (by omega)]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_map, List.mem_range, vWs]
      constructor
      · rintro (h | ⟨w, ⟨i, hi, rfl⟩, hw⟩)
        · omega
        · rw [hw1_get (n + 2 + i) (by omega)] at hw
          have hidx : n + 2 + i = n + (2 + i) := by omega
          rw [hidx, getD_oneEach_right u v (2 + i) (by omega)] at hw
          have := of_decide_eq_true hw; omega
      · intro hv0
        by_cases h1v : 1 = v.val
        · exact Or.inl h1v
        · right
          refine ⟨n + v.val, ⟨v.val - 2, by omega, by omega⟩, ?_⟩
          rw [hw1_get (n + v.val) (by omega), getD_oneEach_right u v v.val v.isLt]
          exact decide_eq_true rfl
    have h0 : w2.getD 0 false = decide (0 = u.val) := by
      rw [hw2_get 0 (by omega), hw1_get 0 (by omega), getD_oneEach_left u v 0 (by omega)]
    have h1 : w2.getD 1 false = decide (1 = u.val) := by
      rw [hw2_get 1 (by omega), hw1_get 1 (by omega), getD_oneEach_left u v 1 (by omega)]
    have hn0 : w2.getD n false = decide (0 = v.val) := by
      rw [hw2_get n (by omega), hw1_get n (by omega)]
      simpa using getD_oneEach_right u v 0 (by omega)
    have hn1 : w2.getD (n + 1) false = decide (1 = v.val) := by
      rw [hw2_get (n + 1) (by omega), hw1_get (n + 1) (by omega), getD_oneEach_right u v 1 (by omega)]
    change (evalGates (uRes.2 ++ vRes.2 ++ _) w0).getD (b2 + 5) false = _
    rw [evalGates_append, evalGates_append]
    change (evalGates [⟨GateOp.or, [n, n + 1]⟩, ⟨GateOp.and, [0, vRes.1]⟩, ⟨GateOp.and, [1, b2]⟩,
      ⟨GateOp.and, [uRes.1, n]⟩, ⟨GateOp.or, [b2 + 1, b2 + 2]⟩, ⟨GateOp.or, [b2 + 4, b2 + 3]⟩] w2).getD (b2 + 5) false = _
    rw [evalGates_cons, evalGates_cons, evalGates_cons, evalGates_cons, evalGates_cons, evalGates_cons, evalGates_nil]
    set g0 := GateOp.or.eval ([n, n + 1].map fun i => w2.getD i false)
    set w3 := w2 ++ [g0]
    have hg0 : g0 = (decide (0 = v.val) || decide (1 = v.val)) := by
      simp only [g0, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false, id_eq, hn0, hn1]
    have hw3_len : w3.length = b2 + 1 := by simp [w3, hw2_len]
    have hw3_lt : ∀ k < b2, w3.getD k false = w2.getD k false := fun k hk => getD_append_lt _ _ _ (by omega)
    have hw3_at : w3.getD b2 false = g0 := by rw [← hw2_len]; exact getD_append_last w2 g0
    set g1 := GateOp.and.eval ([0, vRes.1].map fun i => w3.getD i false)
    set w4 := w3 ++ [g1]
    have hg1 : g1 = (decide (0 = u.val) && decide (v.val ≠ 0)) := by
      simp only [g1, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, id_eq,
        hw3_lt 0 (by omega), hw3_lt vRes.1 hwV_lt, h0, hwV_val]
    have hw4_len : w4.length = b2 + 2 := by simp [w4, hw3_len]
    have hw4_lt : ∀ k < b2 + 1, w4.getD k false = w3.getD k false := fun k hk => getD_append_lt _ _ _ (by omega)
    have hw4_at : w4.getD (b2 + 1) false = g1 := by rw [← hw3_len]; exact getD_append_last w3 g1
    set g2 := GateOp.and.eval ([1, b2].map fun i => w4.getD i false)
    set w5 := w4 ++ [g2]
    have hg2 : g2 = (decide (1 = u.val) && g0) := by
      simp only [g2, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, id_eq,
        hw4_lt 1 (by omega), hw3_lt 1 (by omega), hw4_lt b2 (by omega), hw3_at, h1]
    have hw5_len : w5.length = b2 + 3 := by simp [w5, hw4_len]
    have hw5_lt : ∀ k < b2 + 2, w5.getD k false = w4.getD k false := fun k hk => getD_append_lt _ _ _ (by omega)
    have hw5_at : w5.getD (b2 + 2) false = g2 := by rw [← hw4_len]; exact getD_append_last w4 g2
    set g3 := GateOp.and.eval ([uRes.1, n].map fun i => w5.getD i false)
    set w6 := w5 ++ [g3]
    have hg3 : g3 = (decide (2 ≤ u.val) && decide (0 = v.val)) := by
      simp only [g3, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, id_eq,
        hw5_lt uRes.1 (by omega), hw4_lt uRes.1 (by omega), hw3_lt uRes.1 (by omega),
        hw5_lt n (by omega), hw4_lt n (by omega), hw3_lt n (by omega), hwU_val, hn0]
    have hw6_len : w6.length = b2 + 4 := by simp [w6, hw5_len]
    have hw6_lt : ∀ k < b2 + 3, w6.getD k false = w5.getD k false := fun k hk => getD_append_lt _ _ _ (by omega)
    have hw6_at : w6.getD (b2 + 3) false = g3 := by rw [← hw5_len]; exact getD_append_last w5 g3
    set g4 := GateOp.or.eval ([b2 + 1, b2 + 2].map fun i => w6.getD i false)
    set w7 := w6 ++ [g4]
    have hg4 : g4 = (g1 || g2) := by
      simp only [g4, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false, id_eq,
        hw6_lt (b2 + 1) (by omega), hw5_lt (b2 + 1) (by omega), hw4_at,
        hw6_lt (b2 + 2) (by omega), hw5_at]
    have hw7_len : w7.length = b2 + 5 := by simp [w7, hw6_len]
    have hw7_lt : ∀ k < b2 + 4, w7.getD k false = w6.getD k false := fun k hk => getD_append_lt _ _ _ (by omega)
    have hw7_at : w7.getD (b2 + 4) false = g4 := by rw [← hw6_len]; exact getD_append_last w6 g4
    set g5 := GateOp.or.eval ([b2 + 4, b2 + 3].map fun i => w7.getD i false)
    have hg5 : g5 = (g4 || g3) := by
      simp only [g5, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false, id_eq,
        hw7_at, hw7_lt (b2 + 3) (by omega), hw6_at]
    have hout : (w7 ++ [g5]).getD (b2 + 5) false = g5 := by
      rw [← hw7_len]; exact getD_append_last w7 g5
    rw [hout, hg5, hg4, hg3, hg2, hg1, hg0]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    omega

end PEqualNP.Outside.L_meta_23959

theorem PEqualNP.Outside.L_meta_23959 :
    ∀ n : ℕ, 3 ≤ n → PEqualNP.Represents.RepSizeAtMost (fun (u : Fin n) (v : Fin n) => decide ((u.val = 0 ∧ v.val ≠ 0) ∨ (u.val = 1 ∧ v.val ≤ 1) ∨ (2 ≤ u.val ∧ v.val = 0))) (2 * n + 1) :=
  PEqualNP.Outside.L_meta_23959.L_meta_23959_body