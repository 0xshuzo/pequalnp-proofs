import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140331_aux

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def evalStep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def runGates (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl evalStep w

lemma wires_eq_runGates (C : Circuit) (x : List Bool) :
    C.wires x = runGates C.gates x := rfl

lemma runGates_nil (w : List Bool) : runGates [] w = w := rfl

lemma runGates_cons (g : Gate) (gs : List Gate) (w : List Bool) :
    runGates (g :: gs) w = runGates gs (evalStep w g) := rfl

lemma runGates_append (gs₁ gs₂ : List Gate) (w : List Bool) :
    runGates (gs₁ ++ gs₂) w = runGates gs₂ (runGates gs₁ w) :=
  List.foldl_append

lemma runGates_length (gs : List Gate) (w : List Bool) :
    (runGates gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [runGates]
  | cons g gs ih =>
    rw [runGates_cons, ih]
    simp [evalStep]
    omega

lemma getD_append_left {α : Type*} (l₁ l₂ : List α) (i : ℕ) (d : α) (hi : i < l₁.length) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp [List.getD, List.getElem?_append_left hi]

lemma getD_append_self {α : Type*} (l : List α) (a d : α) :
    (l ++ [a]).getD l.length d = a := by
  simp [List.getD]

lemma runGates_getD_lt (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (runGates gs w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [runGates_cons]
    have hlen : i < (evalStep w g).length := by simp [evalStep]; omega
    rw [ih (evalStep w g) hlen]
    exact getD_append_left w _ i false hi

def MonoGate (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

lemma monoGate_and_nil : MonoGate ⟨GateOp.and, []⟩ := by
  simp [MonoGate]

lemma monoGate_or_nil : MonoGate ⟨GateOp.or, []⟩ := by
  simp [MonoGate]

lemma monoGate_or_one (a : ℕ) : MonoGate ⟨GateOp.or, [a]⟩ := by
  simp [MonoGate]

lemma monoGate_and_two (a b : ℕ) : MonoGate ⟨GateOp.and, [a, b]⟩ := by
  simp [MonoGate]

lemma monoGate_or_two (a b : ℕ) : MonoGate ⟨GateOp.or, [a, b]⟩ := by
  simp [MonoGate]

def dpLayerAux (base v : ℕ) (prev : ℕ → ℕ) : ℕ → List Gate
  | 0 => []
  | m + 1 =>
    dpLayerAux base v prev m ++
      [⟨GateOp.and, [prev m, v]⟩, ⟨GateOp.or, [prev (m + 1), base + 2 * m]⟩]

lemma dpLayerAux_length (base v : ℕ) (prev : ℕ → ℕ) (m : ℕ) :
    (dpLayerAux base v prev m).length = 2 * m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [dpLayerAux, ih]; omega

lemma dpLayerAux_mono (base v : ℕ) (prev : ℕ → ℕ) (m : ℕ) :
    ∀ g ∈ dpLayerAux base v prev m, MonoGate g := by
  induction m with
  | zero => intro g hg; cases hg
  | succ m ih =>
    intro g hg
    simp only [dpLayerAux, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with h1 | rfl | rfl
    · exact ih g h1
    · exact monoGate_and_two _ _
    · exact monoGate_or_two _ _

lemma dpLayerAux_val (base v : ℕ) (prev : ℕ → ℕ) (m : ℕ) (w : List Bool)
    (hw : w.length = base) (hv : v < base)
    (hprev : ∀ k ≤ m, prev k < base) :
    ∀ j < m,
      (runGates (dpLayerAux base v prev m) w).getD (base + 2 * j + 1) false =
        (w.getD (prev (j + 1)) false || (w.getD (prev j) false && w.getD v false)) := by
  induction m with
  | zero => intro j hj; omega
  | succ m ih =>
    intro j hj
    have hprev' : ∀ k ≤ m, prev k < base := fun k hk => hprev k (by omega)
    rw [dpLayerAux, runGates_append]
    set w1 := runGates (dpLayerAux base v prev m) w
    have hw1_len : w1.length = base + 2 * m := by
      rw [runGates_length, dpLayerAux_length, hw]
    by_cases hjm : j < m
    · have hlt : base + 2 * j + 1 < w1.length := by omega
      rw [runGates_getD_lt _ w1 _ hlt]
      exact ih hprev' j hjm
    · have hjeq : j = m := by omega
      rw [hjeq, runGates_cons, runGates_cons, runGates_nil]
      set gA : Gate := ⟨GateOp.and, [prev m, v]⟩
      set gO : Gate := ⟨GateOp.or, [prev (m + 1), base + 2 * m]⟩
      set w2 := evalStep w1 gA
      have hw2_len : w2.length = base + 2 * m + 1 := by
        simp [w2, evalStep, hw1_len]
      have hvalO : (evalStep w2 gO).getD (base + 2 * m + 1) false =
          gO.op.eval (gO.inputs.map fun i => w2.getD i false) := by
        rw [← hw2_len]
        exact getD_append_self w2 _ false
      rw [hvalO]
      have hpm : prev m < base := hprev m (by omega)
      have hpm1 : prev (m + 1) < base := hprev (m + 1) (by omega)
      have hw1_pm : w1.getD (prev m) false = w.getD (prev m) false :=
        runGates_getD_lt _ w _ (by omega)
      have hw1_v : w1.getD v false = w.getD v false :=
        runGates_getD_lt _ w _ (by omega)
      have hw1_pm1 : w1.getD (prev (m + 1)) false = w.getD (prev (m + 1)) false :=
        runGates_getD_lt _ w _ (by omega)
      have hw2_pm1 : w2.getD (prev (m + 1)) false = w.getD (prev (m + 1)) false := by
        dsimp only [w2, evalStep]
        rw [getD_append_left w1 _ _ false (by omega), hw1_pm1]
      have hw2_a : w2.getD (base + 2 * m) false = (w.getD (prev m) false && w.getD v false) := by
        have : w2.getD w1.length false = gA.op.eval (gA.inputs.map fun i => w1.getD i false) :=
          getD_append_self w1 _ false
        rw [hw1_len] at this
        rw [this]
        simp only [gA, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
          Bool.and_true, id_eq, hw1_pm, hw1_v]
      simp only [gO, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
        Bool.or_false, id_eq, hw2_pm1, hw2_a]

def dpChain (s : ℕ) : ℕ → (ℕ → ℕ) → List ℕ → List Gate × (ℕ → ℕ)
  | _, prev, [] => ([], prev)
  | base, prev, v :: vs =>
    let gs1 := dpLayerAux base v prev s
    let nxt := fun k => if k = 0 then prev 0 else if k ≤ s then base + 2 * (k - 1) + 1 else prev k
    let p2 := dpChain s (base + 2 * s) nxt vs
    (gs1 ++ p2.1, p2.2)

lemma dpChain_length (s base : ℕ) (prev : ℕ → ℕ) (L : List ℕ) :
    (dpChain s base prev L).1.length = 2 * s * L.length := by
  induction L generalizing base prev with
  | nil => simp [dpChain]
  | cons v vs ih =>
    simp only [dpChain, List.length_append, dpLayerAux_length, ih, List.length_cons]
    ring

lemma dpChain_mono (s base : ℕ) (prev : ℕ → ℕ) (L : List ℕ) :
    ∀ g ∈ (dpChain s base prev L).1, MonoGate g := by
  induction L generalizing base prev with
  | nil => intro g hg; cases hg
  | cons v vs ih =>
    intro g hg
    simp only [dpChain, List.mem_append] at hg
    rcases hg with h1 | h2
    · exact dpLayerAux_mono base v prev s g h1
    · exact ih _ _ g h2

lemma decide_step_count (c k : ℕ) (b : Bool) (hk : 1 ≤ k) :
    (decide (k ≤ c) || (decide (k - 1 ≤ c) && b)) =
      decide (k ≤ c + if b then 1 else 0) := by
  cases b
  · simp
  · by_cases h1 : k ≤ c
    · simp [h1, show k ≤ c + 1 by omega]
    · by_cases h2 : k - 1 ≤ c
      · simp [h1, h2, show k ≤ c + 1 by omega]
      · simp [h1, h2, show ¬ (k ≤ c + 1) by omega]

lemma dpChain_spec (s base : ℕ) (prev : ℕ → ℕ) (L : List ℕ) (w : List Bool) (c0 : ℕ)
    (hw : w.length = base)
    (hL : ∀ v ∈ L, v < base)
    (hprev_lt : ∀ k ≤ s, prev k < base)
    (hprev_val : ∀ k ≤ s, w.getD (prev k) false = decide (k ≤ c0)) :
    (∀ k ≤ s, (dpChain s base prev L).2 k < base + 2 * s * L.length) ∧
    (∀ k ≤ s, (runGates (dpChain s base prev L).1 w).getD ((dpChain s base prev L).2 k) false =
      decide (k ≤ c0 + L.countP (fun v => w.getD v false))) := by
  induction L generalizing base prev w c0 with
  | nil =>
    simp only [dpChain, List.length_nil, mul_zero, add_zero, runGates_nil, List.countP_nil]
    exact ⟨hprev_lt, hprev_val⟩
  | cons v vs ih =>
    simp only [dpChain]
    set gs1 := dpLayerAux base v prev s
    set nxt := fun k => if k = 0 then prev 0 else if k ≤ s then base + 2 * (k - 1) + 1 else prev k
    set w1 := runGates gs1 w
    have hw1_len : w1.length = base + 2 * s := by
      rw [runGates_length, dpLayerAux_length, hw]
    have hv_lt : v < base := hL v (List.mem_cons_self ..)
    have hvs_lt : ∀ u ∈ vs, u < base + 2 * s := fun u hu => by
      have := hL u (List.mem_cons_of_mem v hu); omega
    have hnxt_lt : ∀ k ≤ s, nxt k < base + 2 * s := by
      intro k hk
      by_cases hk0 : k = 0
      · simp only [nxt, hk0, ite_true]
        have := hprev_lt 0 (Nat.zero_le s); omega
      · simp only [nxt, hk0, ite_false, hk, ite_true]; omega
    have hnxt_val : ∀ k ≤ s, w1.getD (nxt k) false =
        decide (k ≤ c0 + if w.getD v false then 1 else 0) := by
      intro k hk
      by_cases hk0 : k = 0
      · subst hk0
        simp only [nxt, ite_true]
        rw [runGates_getD_lt gs1 w (prev 0) (by have := hprev_lt 0 (Nat.zero_le s); omega)]
        rw [hprev_val 0 (Nat.zero_le s)]
        simp
      · simp only [nxt, hk0, ite_false, hk, ite_true]
        have hkm : k - 1 < s := by omega
        have hval := dpLayerAux_val base v prev s w hw hv_lt hprev_lt (k - 1) hkm
        have hkm1 : k - 1 + 1 = k := by omega
        rw [hkm1] at hval
        rw [hval, hprev_val k hk, hprev_val (k - 1) (by omega)]
        exact decide_step_count c0 k (w.getD v false) (by omega)
    have hrec := ih (base + 2 * s) nxt w1 (c0 + if w.getD v false then 1 else 0)
      hw1_len hvs_lt hnxt_lt hnxt_val
    have hcount_eq : vs.countP (fun u => w1.getD u false) = vs.countP (fun u => w.getD u false) := by
      apply List.countP_congr
      intro u hu
      have hu_lt : u < base := hL u (List.mem_cons_of_mem v hu)
      rw [runGates_getD_lt gs1 w u (by omega)]
    rw [hcount_eq] at hrec
    constructor
    · intro k hk
      have := hrec.1 k hk
      simp only [List.length_cons]
      have hcalc : base + 2 * s + 2 * s * vs.length = base + 2 * s * (vs.length + 1) := by ring
      omega
    · intro k hk
      rw [runGates_append]
      have := hrec.2 k hk
      rw [this]
      rw [List.countP_cons]
      congr 1
      cases hbv : w.getD v false
      · simp
      · simp; omega

def others (N i : ℕ) : List ℕ := (List.range N).filter (fun j => decide (j ≠ i))

lemma others_lt (N i : ℕ) : ∀ v ∈ others N i, v < N := by
  intro v hv
  simp only [others, List.mem_filter, List.mem_range] at hv
  exact hv.1

lemma others_length (N i : ℕ) (hi : i < N) : (others N i).length = N - 1 := by
  have hnd : (List.range N).Nodup := List.nodup_range
  have hmem : i ∈ List.range N := List.mem_range.mpr hi
  have hcard : (others N i).length + ((List.range N).filter (fun j => !decide (j ≠ i))).length =
      (List.range N).length := by
    have hfl : ∀ (l : List ℕ) (p : ℕ → Bool),
        (l.filter p).length + (l.filter fun a => !p a).length = l.length := by
      intro l p
      induction l with
      | nil => rfl
      | cons a t ih => cases hpa : p a <;> simp [hpa] <;> omega
    exact hfl (List.range N) (fun j => decide (j ≠ i))
  have hnot : (List.range N).filter (fun j => !decide (j ≠ i)) = [i] := by
    have h1 : (List.range N).filter (fun j => !decide (j ≠ i)) =
        (List.range N).filter (fun j => decide (j = i)) := by
      congr 1
      funext j
      simp
    rw [h1]
    have hsub : ∀ x ∈ (List.range N).filter (fun j => decide (j = i)), x = i := by
      intro x hx
      simp only [List.mem_filter, decide_eq_true_eq] at hx
      exact hx.2
    have hmem2 : i ∈ (List.range N).filter (fun j => decide (j = i)) := by
      simp [hmem]
    have hnd2 : ((List.range N).filter (fun j => decide (j = i))).Nodup :=
      hnd.filter _
    cases hfl : (List.range N).filter (fun j => decide (j = i)) with
    | nil => rw [hfl] at hmem2; cases hmem2
    | cons a l =>
      rw [hfl] at hsub hnd2
      have ha : a = i := hsub a (List.mem_cons_self ..)
      subst ha
      cases l with
      | nil => rfl
      | cons b t =>
        have hb : b = a := hsub b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        subst hb
        rw [List.nodup_cons] at hnd2
        exact absurd (List.mem_cons_self ..) hnd2.1
  rw [hnot, List.length_singleton, List.length_range] at hcard
  omega

lemma countP_range_eq_card {N : ℕ} (x : Fin N → Bool) :
    ((List.range N).countP fun j => (List.ofFn x).getD j false) =
      (Finset.univ.filter fun i : Fin N => x i = true).card := by
  have h1 : (Finset.univ.filter fun i : Fin N => x i = true).card =
      (List.finRange N).countP (fun i => x i) := by
    rw [← Finset.length_toList]
    have hnd : (List.finRange N).Nodup := List.nodup_finRange N
    rw [List.countP_eq_length_filter]
    have heq : (Finset.univ.filter fun i : Fin N => x i = true).toList.Perm
        ((List.finRange N).filter fun i => x i) := by
      apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (hnd.filter _)).mpr
      intro a
      simp [List.mem_finRange]
    exact heq.length_eq
  rw [h1]
  have hmap : List.range N = (List.finRange N).map Fin.val := by
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      simp
  rw [hmap, List.countP_map]
  apply List.countP_congr
  intro a _
  simp [Function.comp, List.getD, a.isLt]

lemma countP_others_add {N : ℕ} (x : Fin N → Bool) (i : ℕ) (hi : i < N) :
    ((others N i).countP fun j => (List.ofFn x).getD j false) +
      (if x ⟨i, hi⟩ = true then 1 else 0) =
      (Finset.univ.filter fun j : Fin N => x j = true).card := by
  rw [← countP_range_eq_card x]
  have hsplit : ∀ (l : List ℕ) (p q : ℕ → Bool),
      l.countP p = (l.filter q).countP p + (l.filter fun a => !q a).countP p := by
    intro l p q
    induction l with
    | nil => rfl
    | cons a t ih =>
      cases hqa : q a <;> cases hpa : p a <;> simp [hqa, hpa, ih] <;> omega
  rw [hsplit (List.range N) (fun j => (List.ofFn x).getD j false) (fun j => decide (j ≠ i))]
  have hnot : (List.range N).filter (fun j => !decide (j ≠ i)) = [i] := by
    have hnd : (List.range N).Nodup := List.nodup_range
    have hmem : i ∈ List.range N := List.mem_range.mpr hi
    have h1 : (List.range N).filter (fun j => !decide (j ≠ i)) =
        (List.range N).filter (fun j => decide (j = i)) := by
      congr 1; funext j; simp
    rw [h1]
    have hsub : ∀ a ∈ (List.range N).filter (fun j => decide (j = i)), a = i := by
      intro a ha; simp only [List.mem_filter, decide_eq_true_eq] at ha; exact ha.2
    have hmem2 : i ∈ (List.range N).filter (fun j => decide (j = i)) := by simp [hmem]
    have hnd2 : ((List.range N).filter (fun j => decide (j = i))).Nodup := hnd.filter _
    cases hfl : (List.range N).filter (fun j => decide (j = i)) with
    | nil => rw [hfl] at hmem2; cases hmem2
    | cons a l =>
      rw [hfl] at hsub hnd2
      have ha : a = i := hsub a (List.mem_cons_self ..)
      subst ha
      cases l with
      | nil => rfl
      | cons b t =>
        have hb : b = a := hsub b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        subst hb
        rw [List.nodup_cons] at hnd2
        exact absurd (List.mem_cons_self ..) hnd2.1
  rw [hnot]
  simp only [others, List.countP_singleton]
  have hget : (List.ofFn x).getD i false = x ⟨i, hi⟩ := by
    simp [List.getD, hi]
  rw [hget]

def negPrefixAux (N s cFalse cTrue : ℕ) : ℕ → ℕ → (ℕ → ℕ) → List Gate × (ℕ → ℕ)
  | 0, _, nmap => ([], nmap)
  | m + 1, base, nmap =>
    let p1 := negPrefixAux N s cFalse cTrue m base nmap
    let base1 := base + p1.1.length
    let initPrev := fun k => if k = 0 then cTrue else cFalse
    let ch := dpChain s base1 initPrev (others N m)
    let nmap' := fun i => if i = m then ch.2 s else p1.2 i
    (p1.1 ++ ch.1, nmap')

lemma negPrefixAux_length (N s cFalse cTrue m base : ℕ) (nmap : ℕ → ℕ) (hm : m ≤ N) :
    (negPrefixAux N s cFalse cTrue m base nmap).1.length = 2 * s * (N - 1) * m := by
  induction m with
  | zero => simp [negPrefixAux]
  | succ m ih =>
    simp only [negPrefixAux, List.length_append, ih (by omega), dpChain_length, others_length N m (by omega)]
    ring

lemma negPrefixAux_mono (N s cFalse cTrue m base : ℕ) (nmap : ℕ → ℕ) :
    ∀ g ∈ (negPrefixAux N s cFalse cTrue m base nmap).1, MonoGate g := by
  induction m with
  | zero => intro g hg; cases hg
  | succ m ih =>
    intro g hg
    simp only [negPrefixAux, List.mem_append] at hg
    rcases hg with h1 | h2
    · exact ih g h1
    · exact dpChain_mono _ _ _ _ g h2

lemma negPrefixAux_spec (N s cFalse cTrue m base : ℕ) (nmap : ℕ → ℕ)
    (hm : m ≤ N) (x : Fin N → Bool)
    (hs : (Finset.univ.filter fun j : Fin N => x j = true).card = s)
    (w0 : List Bool) (hw0_len : w0.length = base)
    (hN_le : N ≤ base)
    (hw0_in : ∀ i (hi : i < N), w0.getD i false = x ⟨i, hi⟩)
    (hcF_lt : cFalse < base) (hcF_val : w0.getD cFalse false = false)
    (hcT_lt : cTrue < base) (hcT_val : w0.getD cTrue false = true) :
    (∀ i < m, (negPrefixAux N s cFalse cTrue m base nmap).2 i < base + 2 * s * (N - 1) * m) ∧
    (∀ i (hi : i < m),
      (runGates (negPrefixAux N s cFalse cTrue m base nmap).1 w0).getD
        ((negPrefixAux N s cFalse cTrue m base nmap).2 i) false =
        !(x ⟨i, by omega⟩)) := by
  induction m with
  | zero =>
    constructor
    · intro i hi; omega
    · intro i hi; omega
  | succ m ih =>
    have hrec := ih (by omega)
    simp only [negPrefixAux]
    set p1 := negPrefixAux N s cFalse cTrue m base nmap
    set w1 := runGates p1.1 w0
    have hp1_len : p1.1.length = 2 * s * (N - 1) * m := negPrefixAux_length N s cFalse cTrue m base nmap (by omega)
    have hw1_len : w1.length = base + p1.1.length := by rw [runGates_length, hw0_len]
    set initPrev := fun k => if k = 0 then cTrue else cFalse
    set ch := dpChain s (base + p1.1.length) initPrev (others N m)
    have hL_lt : ∀ v ∈ others N m, v < base + p1.1.length := fun v hv => by
      have := others_lt N m v hv; omega
    have hinit_lt : ∀ k ≤ s, initPrev k < base + p1.1.length := fun k _ => by
      by_cases hk0 : k = 0 <;> simp [initPrev, hk0] <;> omega
    have hinit_val : ∀ k ≤ s, w1.getD (initPrev k) false = decide (k ≤ 0) := by
      intro k _
      by_cases hk0 : k = 0
      · simp only [initPrev, hk0, ite_true, Nat.le_zero, decide_true]
        rw [runGates_getD_lt p1.1 w0 cTrue (by omega), hcT_val]
      · simp only [initPrev, hk0, ite_false]
        rw [runGates_getD_lt p1.1 w0 cFalse (by omega), hcF_val]
        simp [hk0]
    have hch := dpChain_spec s (base + p1.1.length) initPrev (others N m) w1 0
      hw1_len hL_lt hinit_lt hinit_val
    have hch_len : ch.1.length = 2 * s * (N - 1) := by
      rw [dpChain_length, others_length N m (by omega)]
    constructor
    · intro i hi
      by_cases him : i = m
      · subst him
        simp only [ite_true]
        have := hch.1 s (le_refl s)
        dsimp only [ch]
        rw [others_length N i (by omega)] at this
        have hcalc : base + p1.1.length + 2 * s * (N - 1) =
            base + 2 * s * (N - 1) * (i + 1) := by
          rw [hp1_len]; ring
        omega
      · simp only [him, ite_false]
        have := hrec.1 i (by omega)
        have hle : 2 * s * (N - 1) * m ≤ 2 * s * (N - 1) * (m + 1) := by
          apply Nat.mul_le_mul_left; omega
        omega
    · intro i hi
      rw [runGates_append]
      by_cases him : i = m
      · subst him
        simp only [ite_true]
        have hv := hch.2 s (le_refl s)
        rw [Nat.zero_add] at hv
        rw [hv]
        have hcp : (others N i).countP (fun v => w1.getD v false) =
            (others N i).countP (fun v => (List.ofFn x).getD v false) := by
          apply List.countP_congr
          intro v hv_mem
          have hvN : v < N := others_lt N i v hv_mem
          rw [runGates_getD_lt p1.1 w0 v (by omega), hw0_in v hvN]
          simp [List.getD, hvN]
        rw [hcp]
        have hadd := countP_others_add x i (by omega)
        rw [hs] at hadd
        cases hx : x ⟨i, by omega⟩
        · simp only [hx, Bool.false_eq_true, ite_false, add_zero] at hadd
          rw [hadd]
          simp
        · simp only [hx, ite_true] at hadd
          have hlt : (others N i).countP (fun j => (List.ofFn x).getD j false) < s := by omega
          rw [decide_eq_false (Nat.not_le.mpr hlt)]
          rfl
      · simp only [him, ite_false]
        have hi_lt : p1.2 i < w1.length := by
          rw [hw1_len, hp1_len]
          exact hrec.1 i (by omega)
        rw [runGates_getD_lt ch.1 w1 (p1.2 i) hi_lt]
        exact hrec.2 i (by omega)

def dualPair (cFalse cTrue cur : ℕ) (pMap nMap : ℕ → ℕ) (g : Gate) : List Gate :=
  let pw := fun i => if i < cur then pMap i else cFalse
  let nw := fun i => if i < cur then nMap i else cTrue
  match g.op with
  | GateOp.and => [⟨GateOp.and, g.inputs.map pw⟩, ⟨GateOp.or, g.inputs.map nw⟩]
  | GateOp.or => [⟨GateOp.or, g.inputs.map pw⟩, ⟨GateOp.and, g.inputs.map nw⟩]
  | GateOp.not =>
    match g.inputs with
    | [] => [⟨GateOp.and, []⟩, ⟨GateOp.or, []⟩]
    | i :: _ => [⟨GateOp.or, [nw i]⟩, ⟨GateOp.or, [pw i]⟩]
  | _ => [⟨GateOp.or, []⟩, ⟨GateOp.and, []⟩]

lemma dualPair_length (cFalse cTrue cur : ℕ) (pMap nMap : ℕ → ℕ) (g : Gate) :
    (dualPair cFalse cTrue cur pMap nMap g).length = 2 := by
  unfold dualPair
  cases g.op <;> simp
  cases g.inputs <;> simp

lemma dualPair_mono (cFalse cTrue cur : ℕ) (pMap nMap : ℕ → ℕ) (g : Gate)
    (hfin : g.inputs.length ≤ 2) :
    ∀ h ∈ dualPair cFalse cTrue cur pMap nMap g, MonoGate h := by
  unfold dualPair
  cases g.op with
  | and =>
    intro h hh
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl <;> simp [MonoGate, hfin]
  | or =>
    intro h hh
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl <;> simp [MonoGate, hfin]
  | not =>
    cases g.inputs with
    | nil =>
      intro h hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl <;> simp [MonoGate]
    | cons i t =>
      intro h hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl <;> simp [MonoGate]
  | mod m =>
    intro h hh
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl <;> simp [MonoGate]
  | maj =>
    intro h hh
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl <;> simp [MonoGate]

lemma any_not_eq_not_all (l : List Bool) : (l.map (!·)).any id = !(l.all id) := by
  induction l with
  | nil => rfl
  | cons a t ih => cases a <;> simp [ih]

lemma all_not_eq_not_any (l : List Bool) : (l.map (!·)).all id = !(l.any id) := by
  induction l with
  | nil => rfl
  | cons a t ih => cases a <;> simp [ih]

lemma dualPair_eval (cFalse cTrue cur base : ℕ) (pMap nMap : ℕ → ℕ)
    (wC wM : List Bool) (g : Gate)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hwC : wC.length = cur) (hwM : wM.length = base)
    (hcF_lt : cFalse < base) (hcF_val : wM.getD cFalse false = false)
    (hcT_lt : cTrue < base) (hcT_val : wM.getD cTrue false = true)
    (hp_lt : ∀ i < cur, pMap i < base)
    (hn_lt : ∀ i < cur, nMap i < base)
    (hp_val : ∀ i < cur, wM.getD (pMap i) false = wC.getD i false)
    (hn_val : ∀ i < cur, wM.getD (nMap i) false = !(wC.getD i false)) :
    (runGates (dualPair cFalse cTrue cur pMap nMap g) wM).getD base false =
      g.op.eval (g.inputs.map fun i => wC.getD i false) ∧
    (runGates (dualPair cFalse cTrue cur pMap nMap g) wM).getD (base + 1) false =
      !(g.op.eval (g.inputs.map fun i => wC.getD i false)) := by
  have hpw_lt : ∀ i, (if i < cur then pMap i else cFalse) < base := fun i => by
    by_cases h : i < cur <;> simp [h]
    · exact hp_lt i h
    · exact hcF_lt
  have hnw_lt : ∀ i, (if i < cur then nMap i else cTrue) < base := fun i => by
    by_cases h : i < cur <;> simp [h]
    · exact hn_lt i h
    · exact hcT_lt
  have hpw_val : ∀ i, wM.getD (if i < cur then pMap i else cFalse) false = wC.getD i false := by
    intro i
    by_cases h : i < cur
    · simp only [h, ite_true]; exact hp_val i h
    · simp only [h, ite_false, hcF_val]
      have hge : wC.length ≤ i := by omega
      simp [List.getD, List.getElem?_eq_none hge]
  have hnw_val : ∀ i, wM.getD (if i < cur then nMap i else cTrue) false = !(wC.getD i false) := by
    intro i
    by_cases h : i < cur
    · simp only [h, ite_true]; exact hn_val i h
    · simp only [h, ite_false, hcT_val]
      have hge : wC.length ≤ i := by omega
      simp [List.getD, List.getElem?_eq_none hge]
  have htwo : ∀ (g1 g2 : Gate),
      (∀ i ∈ g2.inputs, i < base) →
      (runGates [g1, g2] wM).getD base false = g1.op.eval (g1.inputs.map fun i => wM.getD i false) ∧
      (runGates [g1, g2] wM).getD (base + 1) false = g2.op.eval (g2.inputs.map fun i => wM.getD i false) := by
    intro g1 g2 hg2
    rw [runGates_cons, runGates_cons, runGates_nil]
    set w1 := evalStep wM g1
    have hw1_len : w1.length = base + 1 := by simp [w1, evalStep, hwM]
    constructor
    · dsimp only [evalStep]
      rw [getD_append_left w1 _ base false (by omega)]
      have := getD_append_self wM (g1.op.eval (g1.inputs.map fun i => wM.getD i false)) false
      rw [hwM] at this
      exact this
    · dsimp only [evalStep]
      have h1 := getD_append_self w1 (g2.op.eval (g2.inputs.map fun i => w1.getD i false)) false
      rw [hw1_len] at h1
      rw [h1]
      congr 1
      apply List.map_congr_left
      intro i hi
      exact getD_append_left wM _ i false (by have := hg2 i hi; omega)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h_and | h_or | h_not
  · rw [dualPair, h_and]
    have h2 := htwo ⟨GateOp.and, g.inputs.map fun i => if i < cur then pMap i else cFalse⟩
      ⟨GateOp.or, g.inputs.map fun i => if i < cur then nMap i else cTrue⟩
      (by intro idx hidx; simp only [List.mem_map] at hidx; rcases hidx with ⟨i, _, rfl⟩; exact hnw_lt i)
    rw [h2.1, h2.2]
    simp only [GateOp.eval, List.map_map, Function.comp_def, hpw_val, hnw_val, true_and]
    simpa [List.map_map, Function.comp_def] using any_not_eq_not_all (g.inputs.map fun i => wC.getD i false)
  · rw [dualPair, h_or]
    have h2 := htwo ⟨GateOp.or, g.inputs.map fun i => if i < cur then pMap i else cFalse⟩
      ⟨GateOp.and, g.inputs.map fun i => if i < cur then nMap i else cTrue⟩
      (by intro idx hidx; simp only [List.mem_map] at hidx; rcases hidx with ⟨i, _, rfl⟩; exact hnw_lt i)
    rw [h2.1, h2.2]
    simp only [GateOp.eval, List.map_map, Function.comp_def, hpw_val, hnw_val, true_and]
    simpa [List.map_map, Function.comp_def] using all_not_eq_not_any (g.inputs.map fun i => wC.getD i false)
  · rw [dualPair, h_not]
    cases hgi : g.inputs with
    | nil =>
      have h2 := htwo ⟨GateOp.and, []⟩ ⟨GateOp.or, []⟩ (by intro idx hidx; cases hidx)
      rw [h2.1, h2.2]
      simp [GateOp.eval]
    | cons i t =>
      have h2 := htwo ⟨GateOp.or, [if i < cur then nMap i else cTrue]⟩
        ⟨GateOp.or, [if i < cur then pMap i else cFalse]⟩
        (by intro idx hidx; simp only [List.mem_singleton] at hidx; subst hidx; exact hpw_lt i)
      rw [h2.1, h2.2]
      simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
        Bool.or_false, List.headD_cons, hnw_val, hpw_val, Bool.not_not]
      exact ⟨rfl, rfl⟩

def dualRailAux (cFalse cTrue : ℕ) (pMap nMap : ℕ → ℕ) (cur base : ℕ) : List Gate → List Gate
  | [] => []
  | g :: gs =>
    let pair := dualPair cFalse cTrue cur pMap nMap g
    let pMap' := fun i => if i = cur then base else pMap i
    let nMap' := fun i => if i = cur then base + 1 else nMap i
    pair ++ dualRailAux cFalse cTrue pMap' nMap' (cur + 1) (base + 2) gs

lemma dualRailAux_length (cFalse cTrue : ℕ) (pMap nMap : ℕ → ℕ) (cur base : ℕ) (gs : List Gate) :
    (dualRailAux cFalse cTrue pMap nMap cur base gs).length = 2 * gs.length := by
  induction gs generalizing pMap nMap cur base with
  | nil => rfl
  | cons g gs ih =>
    simp only [dualRailAux, List.length_append, dualPair_length, ih, List.length_cons]
    omega

lemma dualRailAux_mono (cFalse cTrue : ℕ) (pMap nMap : ℕ → ℕ) (cur base : ℕ) (gs : List Gate)
    (hfin : ∀ g ∈ gs, g.inputs.length ≤ 2) :
    ∀ h ∈ dualRailAux cFalse cTrue pMap nMap cur base gs, MonoGate h := by
  induction gs generalizing pMap nMap cur base with
  | nil => intro h hh; cases hh
  | cons g gs ih =>
    intro h hh
    simp only [dualRailAux, List.mem_append] at hh
    rcases hh with h1 | h2
    · exact dualPair_mono cFalse cTrue cur pMap nMap g (hfin g (List.mem_cons_self ..)) h h1
    · exact ih _ _ _ _ (fun g' hg' => hfin g' (List.mem_cons_of_mem _ hg')) h h2

lemma dualRailAux_spec (cFalse cTrue : ℕ) (pMap nMap : ℕ → ℕ) (cur base : ℕ)
    (gs : List Gate) (wC wM : List Bool)
    (hfit : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hwC : wC.length = cur) (hwM : wM.length = base)
    (hcF_lt : cFalse < base) (hcF_val : wM.getD cFalse false = false)
    (hcT_lt : cTrue < base) (hcT_val : wM.getD cTrue false = true)
    (hp_lt : ∀ i < cur, pMap i < base)
    (hn_lt : ∀ i < cur, nMap i < base)
    (hp_val : ∀ i < cur, wM.getD (pMap i) false = wC.getD i false)
    (hn_val : ∀ i < cur, wM.getD (nMap i) false = !(wC.getD i false)) :
    ∀ i < cur + gs.length,
      (runGates (dualRailAux cFalse cTrue pMap nMap cur base gs) wM).getD
        (if i < cur then pMap i else base + 2 * (i - cur)) false =
        (runGates gs wC).getD i false := by
  induction gs generalizing pMap nMap cur base wC wM with
  | nil =>
    intro i hi
    simp only [List.length_nil, add_zero] at hi
    simp only [dualRailAux, runGates_nil, hi, ite_true]
    exact hp_val i hi
  | cons g gs ih =>
    intro i hi
    rw [dualRailAux, runGates_append, runGates_cons]
    set pair := dualPair cFalse cTrue cur pMap nMap g
    set wM1 := runGates pair wM
    set wC1 := evalStep wC g
    have hwC1_len : wC1.length = cur + 1 := by simp [wC1, evalStep, hwC]
    have hwM1_len : wM1.length = base + 2 := by
      rw [runGates_length, dualPair_length, hwM]
    have hev := dualPair_eval cFalse cTrue cur base pMap nMap wC wM g
      (hfit g (List.mem_cons_self ..)) hwC hwM hcF_lt hcF_val hcT_lt hcT_val hp_lt hn_lt hp_val hn_val
    set pMap' := fun k => if k = cur then base else pMap k
    set nMap' := fun k => if k = cur then base + 1 else nMap k
    have hcF1 : wM1.getD cFalse false = false := by
      rw [runGates_getD_lt pair wM cFalse (by omega), hcF_val]
    have hcT1 : wM1.getD cTrue false = true := by
      rw [runGates_getD_lt pair wM cTrue (by omega), hcT_val]
    have hp_lt' : ∀ k < cur + 1, pMap' k < base + 2 := by
      intro k hk
      by_cases hkc : k = cur
      · simp [pMap', hkc]
      · simp only [pMap', hkc, ite_false]; have := hp_lt k (by omega); omega
    have hn_lt' : ∀ k < cur + 1, nMap' k < base + 2 := by
      intro k hk
      by_cases hkc : k = cur
      · simp [nMap', hkc]
      · simp only [nMap', hkc, ite_false]; have := hn_lt k (by omega); omega
    have hp_val' : ∀ k < cur + 1, wM1.getD (pMap' k) false = wC1.getD k false := by
      intro k hk
      by_cases hkc : k = cur
      · subst hkc
        simp only [pMap', ite_true]
        rw [hev.1]
        have := getD_append_self wC (g.op.eval (g.inputs.map fun j => wC.getD j false)) false
        rw [hwC] at this
        exact this.symm
      · simp only [pMap', hkc, ite_false]
        rw [runGates_getD_lt pair wM (pMap k) (by have := hp_lt k (by omega); omega)]
        rw [hp_val k (by omega)]
        exact (getD_append_left wC _ k false (by omega)).symm
    have hn_val' : ∀ k < cur + 1, wM1.getD (nMap' k) false = !(wC1.getD k false) := by
      intro k hk
      by_cases hkc : k = cur
      · subst hkc
        simp only [nMap', ite_true]
        rw [hev.2]
        have := getD_append_self wC (g.op.eval (g.inputs.map fun j => wC.getD j false)) false
        rw [hwC] at this
        dsimp only [wC1, evalStep]
        rw [this]
      · simp only [nMap', hkc, ite_false]
        rw [runGates_getD_lt pair wM (nMap k) (by have := hn_lt k (by omega); omega)]
        rw [hn_val k (by omega)]
        dsimp only [wC1, evalStep]
        rw [getD_append_left wC _ k false (by omega)]
    have hrec := ih pMap' nMap' (cur + 1) (base + 2) wC1 wM1
      (fun g' hg' => hfit g' (List.mem_cons_of_mem _ hg'))
      hwC1_len hwM1_len (by omega) hcF1 (by omega) hcT1 hp_lt' hn_lt' hp_val' hn_val'
      i (by simp only [List.length_cons] at hi; omega)
    have hidx : (if i < cur + 1 then pMap' i else base + 2 + 2 * (i - (cur + 1))) =
        (if i < cur then pMap i else base + 2 * (i - cur)) := by
      by_cases hic : i < cur
      · have hic1 : i < cur + 1 := by omega
        have hne : i ≠ cur := by omega
        simp [hic, hic1, pMap', hne]
      · by_cases hieq : i = cur
        · subst hieq; simp [pMap']
        · have hnot : ¬ (i < cur + 1) := by omega
          simp only [hic, hnot, ite_false]
          omega
    rw [hidx] at hrec
    exact hrec

theorem main_theorem (N s : ℕ) (g : (Fin N → Bool) → Bool) (C : Circuit)
    (hfit : FanInTwo C)
    (heval : ∀ x : Fin N → Bool, (Finset.univ.filter (fun i => x i = true)).card = s →
      C.eval (List.ofFn x) = g x) :
    ∃ M : Circuit,
      Monotone2 M ∧
      M.size ≤ 2 * C.size + 2 * N * N * (s + 2) ∧
      ∀ x : Fin N → Bool, (Finset.univ.filter (fun i => x i = true)).card = s →
        M.eval (List.ofFn x) = g x := by
  by_cases hsN : N < s
  · refine ⟨⟨[], 0⟩, ?_, ?_, ?_⟩
    · intro g' hg'; cases hg'
    · simp [Circuit.size]
    · intro x hx
      have hle : (Finset.univ.filter (fun i : Fin N => x i = true)).card ≤ N := by
        calc (Finset.univ.filter (fun i : Fin N => x i = true)).card
            ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_filter_le _ _
          _ = N := by simp
      omega
  · by_cases hN0 : N = 0
    · subst hN0
      have hs0 : s = 0 := by omega
      subst hs0
      let x0 : Fin 0 → Bool := Fin.elim0
      by_cases hval : C.eval [] = true
      · have hpos : 1 ≤ C.gates.length := by
          by_contra h0
          have hnil : C.gates = [] := List.eq_nil_of_length_eq_zero (by omega)
          simp [Circuit.eval, Circuit.wires, hnil] at hval
        refine ⟨⟨[⟨GateOp.and, []⟩], 0⟩, ?_, ?_, ?_⟩
        · intro g' hg'
          simp only [List.mem_singleton] at hg'
          subst hg'
          exact monoGate_and_nil
        · simp [Circuit.size]; omega
        · intro x hx
          have hxl : List.ofFn x = [] := by simp
          rw [← heval x hx, hxl, hval]
          simp [Circuit.eval, Circuit.wires, GateOp.eval]
      · have hvalF : C.eval [] = false := Bool.eq_false_iff.mpr hval
        refine ⟨⟨[], 0⟩, ?_, ?_, ?_⟩
        · intro g' hg'; cases hg'
        · simp [Circuit.size]
        · intro x hx
          have hxl : List.ofFn x = [] := by simp
          rw [← heval x hx, hxl, hvalF]
          simp [Circuit.eval, Circuit.wires]
    · have hNpos : 1 ≤ N := by omega
      let cFalse : ℕ := N
      let cTrue : ℕ := N + 1
      let constGates : List Gate := [⟨GateOp.or, []⟩, ⟨GateOp.and, []⟩]
      let negRes := negPrefixAux N s cFalse cTrue N (N + 2) (fun _ => cFalse)
      let baseDR : ℕ := N + 2 + 2 * s * (N - 1) * N
      let drGates := dualRailAux cFalse cTrue id negRes.2 N baseDR C.gates
      let allGates : List Gate := constGates ++ negRes.1 ++ drGates
      let outWire : ℕ :=
        if C.output < N + C.gates.length then
          (if C.output < N then C.output else baseDR + 2 * (C.output - N))
        else cFalse
      refine ⟨⟨allGates, outWire⟩, ?_, ?_, ?_⟩
      · intro h hh
        simp only [allGates, List.mem_append] at hh
        rcases hh with (h1 | h2) | h3
        · simp only [constGates, List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with rfl | rfl
          · exact monoGate_or_nil
          · exact monoGate_and_nil
        · exact negPrefixAux_mono N s cFalse cTrue N (N + 2) _ h h2
        · exact dualRailAux_mono cFalse cTrue id negRes.2 N baseDR C.gates
            (fun g' hg' => (hfit g' hg').2) h h3
      · simp only [Circuit.size, allGates, List.length_append, constGates, List.length_cons,
          List.length_nil, negRes, negPrefixAux_length N s cFalse cTrue N (N + 2) _ (le_refl N),
          drGates, dualRailAux_length]
        have h1 : 2 * s * (N - 1) * N ≤ 2 * N * N * s := by
          have hsub : N - 1 ≤ N := Nat.sub_le N 1
          calc 2 * s * (N - 1) * N = 2 * (N - 1) * N * s := by ring
            _ ≤ 2 * N * N * s := by
              apply Nat.mul_le_mul_right
              apply Nat.mul_le_mul_right
              exact Nat.mul_le_mul_left 2 hsub
        have h2 : 2 ≤ 4 * N * N := by
          have hsq : 1 ≤ N * N := Nat.mul_pos hNpos hNpos
          have h4 : 4 * N * N = 4 * (N * N) := by ring
          omega
        have h3 : 2 * N * N * (s + 2) = 2 * N * N * s + 4 * N * N := by ring
        omega
      · intro x hx
        rw [← heval x hx]
        simp only [Circuit.eval, wires_eq_runGates, allGates]
        set xL := List.ofFn x
        have hxL_len : xL.length = N := List.length_ofFn
        set w0 := runGates constGates xL
        have hw0_len : w0.length = N + 2 := by
          rw [runGates_length, hxL_len]; rfl
        have hw0_in : ∀ i (hi : i < N), w0.getD i false = x ⟨i, hi⟩ := by
          intro i hi
          rw [runGates_getD_lt constGates xL i (by omega)]
          simp [xL, List.getD, hi]
        have hcF_val : w0.getD cFalse false = false := by
          simp only [w0, constGates, runGates_cons, runGates_nil, evalStep, cFalse, List.map_nil]
          rw [getD_append_left (xL ++ [GateOp.or.eval []]) _ N false (by simp [hxL_len])]
          have := getD_append_self xL (GateOp.or.eval []) false
          rw [hxL_len] at this
          rw [this]; rfl
        have hcT_val : w0.getD cTrue false = true := by
          simp only [w0, constGates, runGates_cons, runGates_nil, evalStep, cTrue, List.map_nil]
          have := getD_append_self (xL ++ [GateOp.or.eval []]) (GateOp.and.eval []) false
          simp only [List.length_append, hxL_len, List.length_singleton] at this
          rw [this]; rfl
        set w1 := runGates negRes.1 w0
        have hneg_len : negRes.1.length = 2 * s * (N - 1) * N :=
          negPrefixAux_length N s cFalse cTrue N (N + 2) _ (le_refl N)
        have hw1_len : w1.length = baseDR := by
          rw [runGates_length, hw0_len, hneg_len]
        have hneg := negPrefixAux_spec N s cFalse cTrue N (N + 2) (fun _ => cFalse)
          (le_refl N) x hx w0 hw0_len (by omega) hw0_in (by omega) hcF_val (by omega) hcT_val
        have hw1_cF : w1.getD cFalse false = false := by
          rw [runGates_getD_lt negRes.1 w0 cFalse (by omega), hcF_val]
        have hw1_cT : w1.getD cTrue false = true := by
          rw [runGates_getD_lt negRes.1 w0 cTrue (by omega), hcT_val]
        have hw1_p : ∀ i < N, w1.getD i false = xL.getD i false := by
          intro i hi
          rw [runGates_getD_lt negRes.1 w0 i (by omega), hw0_in i hi]
          simp [xL, List.getD, hi]
        have hw1_n : ∀ i < N, w1.getD (negRes.2 i) false = !(xL.getD i false) := by
          intro i hi
          rw [hneg.2 i hi]
          simp [xL, List.getD, hi]
        rw [runGates_append, runGates_append]
        by_cases hout : C.output < N + C.gates.length
        · have hspec := dualRailAux_spec cFalse cTrue id negRes.2 N baseDR C.gates xL w1
            (fun g' hg' => (hfit g' hg').1) hxL_len hw1_len (by omega) hw1_cF (by omega) hw1_cT
            (fun i hi => by simp only [id_eq]; omega)
            (fun i hi => hneg.1 i hi)
            hw1_p hw1_n C.output hout
          simp only [outWire, hout, ite_true]
          exact hspec
        · simp only [outWire, hout, ite_false]
          rw [runGates_getD_lt drGates w1 cFalse (by omega), hw1_cF]
          have hge : (runGates C.gates xL).length ≤ C.output := by
            rw [runGates_length, hxL_len]; omega
          simp [List.getD, List.getElem?_eq_none hge]

end PEqualNP.Outside.L_meta_140331_aux

theorem PEqualNP.Outside.L_meta_140331 : (∀ (N s : ℕ) (g : (Fin N → Bool) → Bool) (C : PEqualNP.CircuitLowerBounds.Circuit),
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ x : Fin N → Bool, (Finset.univ.filter (fun i => x i = true)).card = s →
    C.eval (List.ofFn x) = g x) →
  ∃ M : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 M ∧
    M.size ≤ 2 * C.size + 2 * N * N * (s + 2) ∧
    ∀ x : Fin N → Bool, (Finset.univ.filter (fun i => x i = true)).card = s →
      M.eval (List.ofFn x) = g x) :=
  PEqualNP.Outside.L_meta_140331_aux.main_theorem
