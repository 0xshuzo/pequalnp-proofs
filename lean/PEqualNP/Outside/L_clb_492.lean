import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_492

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem step_len (w : List Bool) (g : Gate) : (step w g).length = w.length + 1 := by
  simp [step]

theorem step_keep (w : List Bool) (g : Gate) (i : ℕ) (hi : i < w.length) :
    (step w g).getD i false = w.getD i false := by
  simp [step, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem step_last (w : List Bool) (g : Gate) :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [step, List.getD_eq_getElem?_getD]

theorem step_or (w : List Bool) (s l : ℕ) :
    (step w ⟨GateOp.or, [s, l]⟩).getD w.length false = (w.getD s false || w.getD l false) := by
  rw [step_last]; simp [GateOp.eval]

theorem step_and (w : List Bool) (s l : ℕ) :
    (step w ⟨GateOp.and, [s, l]⟩).getD w.length false = (w.getD s false && w.getD l false) := by
  rw [step_last]; simp [GateOp.eval]

theorem fold_length (H : List Gate) : ∀ w : List Bool, (H.foldl step w).length = w.length + H.length := by
  induction H with
  | nil => intro w; simp
  | cons g H ih => intro w; rw [List.foldl_cons, ih, step_len, List.length_cons]; omega

theorem keep (H : List Gate) : ∀ (w : List Bool) (i : ℕ), i < w.length →
    (H.foldl step w).getD i false = w.getD i false := by
  induction H with
  | nil => intro w i _; rfl
  | cons g H ih =>
    intro w i hi
    rw [List.foldl_cons, ih _ i (by rw [step_len]; omega), step_keep _ _ _ hi]

def orChain : ℕ → ℕ → List ℕ → List Gate
  | _, _, [] => []
  | s, b, l :: L => ⟨GateOp.or, [s, l]⟩ :: orChain b (b + 1) L

def chainOut : ℕ → ℕ → List ℕ → ℕ
  | s, _, [] => s
  | _, b, _ :: L => chainOut b (b + 1) L

theorem orChain_length (L : List ℕ) : ∀ s b, (orChain s b L).length = L.length := by
  induction L with
  | nil => intro s b; rfl
  | cons l L ih => intro s b; simp [orChain, ih]

theorem orChain_ops (L : List ℕ) : ∀ s b, ∀ g ∈ orChain s b L, g.op = GateOp.or ∧ g.inputs.length = 2 := by
  induction L with
  | nil => intro s b g hg; simp [orChain] at hg
  | cons l L ih =>
    intro s b g hg
    rw [orChain] at hg
    rcases List.mem_cons.1 hg with rfl | hg
    · exact ⟨rfl, rfl⟩
    · exact ih b (b + 1) g hg

theorem orChain_spec (L : List ℕ) : ∀ (s b : ℕ) (w : List Bool), w.length = b → s < b → (∀ l ∈ L, l < b) →
    chainOut s b L < b + L.length ∧
    (((orChain s b L).foldl step w).getD (chainOut s b L) false = true ↔
      (w.getD s false = true ∨ ∃ l ∈ L, w.getD l false = true)) := by
  induction L with
  | nil =>
    intro s b w hw hs _
    simp only [orChain, chainOut, List.foldl_nil, List.length_nil]
    exact ⟨by omega, by simp⟩
  | cons l L ih =>
    intro s b w hw hs hL
    have hl : l < b := hL l List.mem_cons_self
    have hlen : (step w ⟨GateOp.or, [s, l]⟩).length = b + 1 := by rw [step_len, hw]
    have hL' : ∀ l' ∈ L, l' < b + 1 := fun l' h => by
      have := hL l' (List.mem_cons_of_mem _ h); omega
    obtain ⟨h1, h2⟩ := ih b (b + 1) (step w ⟨GateOp.or, [s, l]⟩) hlen (by omega) hL'
    have hnew : (step w ⟨GateOp.or, [s, l]⟩).getD b false = (w.getD s false || w.getD l false) := by
      rw [← hw]; exact step_or w s l
    have hkeep : ∀ i, i < b → (step w ⟨GateOp.or, [s, l]⟩).getD i false = w.getD i false :=
      fun i hi => step_keep _ _ _ (by omega)
    refine ⟨by simp only [chainOut, List.length_cons]; omega, ?_⟩
    simp only [orChain, chainOut, List.foldl_cons]
    rw [h2, hnew]
    constructor
    · rintro (h | ⟨l', hm, h⟩)
      · rcases Bool.or_eq_true_iff.1 h with h | h
        · exact Or.inl h
        · exact Or.inr ⟨l, List.mem_cons_self, h⟩
      · rw [hkeep l' (hL l' (List.mem_cons_of_mem _ hm))] at h
        exact Or.inr ⟨l', List.mem_cons_of_mem _ hm, h⟩
    · rintro (h | ⟨l', hm, h⟩)
      · exact Or.inl (by rw [h]; rfl)
      · rcases List.mem_cons.1 hm with rfl | hm
        · exact Or.inl (by rw [h]; simp)
        · refine Or.inr ⟨l', hm, ?_⟩
          rw [hkeep l' (hL l' (List.mem_cons_of_mem _ hm))]
          exact h

def block (F acc b : ℕ) (L : List ℕ) : List Gate :=
  orChain F b L ++ [⟨GateOp.and, [acc, chainOut F b L]⟩]

def blocks (F : ℕ) : ℕ → ℕ → List (List ℕ) → List Gate
  | _, _, [] => []
  | acc, b, L :: Ls => block F acc b L ++ blocks F (b + L.length) (b + L.length + 1) Ls

def blocksOut (F : ℕ) : ℕ → ℕ → List (List ℕ) → ℕ
  | acc, _, [] => acc
  | _, b, L :: Ls => blocksOut F (b + L.length) (b + L.length + 1) Ls

theorem blocks_ops (F : ℕ) (Ls : List (List ℕ)) : ∀ acc b, ∀ g ∈ blocks F acc b Ls,
    (g.op = GateOp.or ∨ g.op = GateOp.and) ∧ g.inputs.length ≤ 2 := by
  induction Ls with
  | nil => intro acc b g hg; simp [blocks] at hg
  | cons L Ls ih =>
    intro acc b g hg
    simp only [blocks, block, List.mem_append, List.mem_singleton] at hg
    rcases hg with (hg | rfl) | hg
    · have := orChain_ops L F b g hg
      exact ⟨Or.inl this.1, by omega⟩
    · exact ⟨Or.inr rfl, by simp⟩
    · exact ih _ _ g hg

theorem blocks_length (F r : ℕ) (Ls : List (List ℕ)) (hr : ∀ L ∈ Ls, L.length ≤ r) :
    ∀ acc b, (blocks F acc b Ls).length ≤ Ls.length * (r + 1) := by
  induction Ls with
  | nil => intro acc b; simp [blocks]
  | cons L Ls ih =>
    intro acc b
    have h1 := hr L List.mem_cons_self
    have h2 := ih (fun L' h => hr L' (List.mem_cons_of_mem _ h)) (b + L.length) (b + L.length + 1)
    have h3 : (blocks F acc b (L :: Ls)).length =
        L.length + 1 + (blocks F (b + L.length) (b + L.length + 1) Ls).length := by
      simp only [blocks, block, List.length_append, orChain_length, List.length_singleton]
    have h4 : (L :: Ls).length * (r + 1) = Ls.length * (r + 1) + (r + 1) := by
      rw [List.length_cons, Nat.succ_mul]
    rw [h3, h4]
    omega

theorem blocks_spec (F : ℕ) (Ls : List (List ℕ)) : ∀ (acc b : ℕ) (w : List Bool), w.length = b → F < b → acc < b →
    (∀ L ∈ Ls, ∀ l ∈ L, l < b) →
    (((blocks F acc b Ls).foldl step w).getD (blocksOut F acc b Ls) false = true ↔
      (w.getD acc false = true ∧ ∀ L ∈ Ls, (w.getD F false = true ∨ ∃ l ∈ L, w.getD l false = true))) := by
  induction Ls with
  | nil => intro acc b w hw hF hacc _; simp [blocks, blocksOut]
  | cons L Ls ih =>
    intro acc b w hw hF hacc hLs
    have hL : ∀ l ∈ L, l < b := hLs L List.mem_cons_self
    obtain ⟨hc1, hc2⟩ := orChain_spec L F b w hw hF hL
    have hcl := orChain_length L F b
    have hclen : ((orChain F b L).foldl step w).length = b + L.length := by rw [fold_length, hw, hcl]
    have hkc : ∀ i, i < b → ((orChain F b L).foldl step w).getD i false = w.getD i false :=
      fun i hi => keep _ _ _ (by omega)
    have hfold : (blocks F acc b (L :: Ls)).foldl step w =
        (blocks F (b + L.length) (b + L.length + 1) Ls).foldl step
          (step ((orChain F b L).foldl step w) ⟨GateOp.and, [acc, chainOut F b L]⟩) := by
      simp only [blocks, block, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (orChain F b L).foldl step w = wc at hc2 hclen hkc hfold
    have hw1len : (step wc ⟨GateOp.and, [acc, chainOut F b L]⟩).length = b + L.length + 1 := by
      rw [step_len, hclen]
    have hk : ∀ i, i < b → (step wc ⟨GateOp.and, [acc, chainOut F b L]⟩).getD i false = w.getD i false :=
      fun i hi => by rw [step_keep _ _ _ (by omega), hkc i hi]
    have hnew : (step wc ⟨GateOp.and, [acc, chainOut F b L]⟩).getD (b + L.length) false = true ↔
        (w.getD acc false = true ∧ (w.getD F false = true ∨ ∃ l ∈ L, w.getD l false = true)) := by
      rw [← hclen, step_and, Bool.and_eq_true, hc2, hkc acc hacc]
    have hLs' : ∀ L' ∈ Ls, ∀ l ∈ L', l < b + L.length + 1 := by
      intro L' hm l hl
      have := hLs L' (List.mem_cons_of_mem _ hm) l hl
      omega
    have h2 := ih (b + L.length) (b + L.length + 1) (step wc ⟨GateOp.and, [acc, chainOut F b L]⟩)
      hw1len (by omega) (by omega) hLs'
    rw [hnew, hk F hF] at h2
    rw [hfold]
    simp only [blocksOut]
    rw [h2]
    constructor
    · rintro ⟨⟨ha, hLL⟩, hrest⟩
      refine ⟨ha, ?_⟩
      intro L' hm
      rcases List.mem_cons.1 hm with he | hm
      · rw [he]; exact hLL
      · rcases hrest L' hm with h | ⟨l, hl, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨l, hl, by
            rw [← hk l (hLs L' (List.mem_cons_of_mem _ hm) l hl)]; exact h⟩
    · rintro ⟨ha, hall⟩
      refine ⟨⟨ha, hall L List.mem_cons_self⟩, ?_⟩
      intro L' hm
      rcases hall L' (List.mem_cons_of_mem _ hm) with h | ⟨l, hl, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨l, hl, by
          rw [hk l (hLs L' (List.mem_cons_of_mem _ hm) l hl)]; exact h⟩

theorem base_len (X : List Bool) :
    (step (step X ⟨GateOp.or, []⟩) ⟨GateOp.and, []⟩).length = X.length + 2 := by
  rw [step_len, step_len]

theorem base_F (X : List Bool) :
    (step (step X ⟨GateOp.or, []⟩) ⟨GateOp.and, []⟩).getD X.length false = false := by
  rw [step_keep _ _ _ (by rw [step_len]; omega), step_last]
  simp [GateOp.eval]

theorem base_T (X : List Bool) :
    (step (step X ⟨GateOp.or, []⟩) ⟨GateOp.and, []⟩).getD (X.length + 1) false = true := by
  have h := step_last (step X ⟨GateOp.or, []⟩) ⟨GateOp.and, []⟩
  rw [step_len] at h
  rw [h]
  simp [GateOp.eval]

theorem base_in (X : List Bool) (i : ℕ) (hi : i < X.length) :
    (step (step X ⟨GateOp.or, []⟩) ⟨GateOp.and, []⟩).getD i false = X.getD i false := by
  rw [step_keep _ _ _ (by rw [step_len]; omega), step_keep _ _ _ hi]

theorem ofFn_getD {r : ℕ} (x : Fin r → Bool) (j : Fin r) : (List.ofFn x).getD j.val false = x j := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn, j.isLt]

def Lof {r d : ℕ} (a : Fin r → Fin d → ZMod 2) (b : Fin r → ZMod 2) (y : Fin d → ZMod 2) : List ℕ :=
  (List.finRange r).map fun j => if ∑ i : Fin d, a j i * y i = b j then r else j.val

theorem main_pos (r d : ℕ) (hr : 0 < r) (a : Fin r → Fin d → ZMod 2) (b : Fin r → ZMod 2)
    (ys : List (Fin d → ZMod 2)) (hys : ∀ y, y ∈ ys) (hlen : ys.length = 2 ^ d) :
    ∃ M : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 M ∧ M.size ≤ 2 * r * 2 ^ (d + 1) + 1 ∧
      ∀ x : Fin r → Bool,
        M.eval (List.ofFn x) =
          decide (¬ ∃ y : Fin d → ZMod 2, ∀ j : Fin r, x j = true → ∑ i : Fin d, a j i * y i = b j) := by
  have hlt : ∀ L ∈ ys.map (Lof a b), ∀ l ∈ L, l < r + 2 := by
    intro L hL l hl
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hL
    simp only [Lof, List.mem_map] at hl
    obtain ⟨j, -, rfl⟩ := hl
    have := j.isLt
    split <;> omega
  refine ⟨⟨[⟨GateOp.or, []⟩, ⟨GateOp.and, []⟩] ++ blocks r (r + 1) (r + 2) (ys.map (Lof a b)),
    blocksOut r (r + 1) (r + 2) (ys.map (Lof a b))⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with (rfl | rfl) | hg
    · exact ⟨by simp, by simp⟩
    · exact ⟨by simp, by simp⟩
    · obtain ⟨h1, h2⟩ := blocks_ops _ _ _ _ g hg
      exact ⟨by rcases h1 with h | h <;> simp [h], h2⟩
  · have h1 := blocks_length r r (ys.map (Lof a b)) (by
      intro L hL
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hL
      simp [Lof]) (r + 1) (r + 2)
    rw [List.length_map, hlen] at h1
    have h2 : 2 * r * 2 ^ (d + 1) = 4 * (2 ^ d * r) := by ring
    have h3 : 2 ^ d * (r + 1) = 2 ^ d * r + 2 ^ d := by ring
    have h4 : 0 < 2 ^ d := Nat.two_pow_pos d
    have h5 : 2 ^ d ≤ 2 ^ d * r := Nat.le_mul_of_pos_right _ hr
    simp only [Circuit.size, List.length_append, List.length_cons, List.length_nil]
    omega
  · intro x
    apply Bool.eq_iff_iff.2
    rw [decide_eq_true_iff]
    have hXlen : (List.ofFn x).length = r := List.length_ofFn
    have hlen2 := base_len (List.ofFn x)
    have hF := base_F (List.ofFn x)
    have hT := base_T (List.ofFn x)
    have hin := base_in (List.ofFn x)
    rw [hXlen] at hlen2 hF hT hin
    have heval : Circuit.eval ⟨[⟨GateOp.or, []⟩, ⟨GateOp.and, []⟩] ++
          blocks r (r + 1) (r + 2) (ys.map (Lof a b)),
          blocksOut r (r + 1) (r + 2) (ys.map (Lof a b))⟩ (List.ofFn x) =
        ((blocks r (r + 1) (r + 2) (ys.map (Lof a b))).foldl step
          (step (step (List.ofFn x) ⟨GateOp.or, []⟩) ⟨GateOp.and, []⟩)).getD
          (blocksOut r (r + 1) (r + 2) (ys.map (Lof a b))) false := rfl
    rw [heval]
    generalize step (step (List.ofFn x) ⟨GateOp.or, []⟩) ⟨GateOp.and, []⟩ = w2 at hlen2 hF hT hin ⊢
    rw [blocks_spec r _ (r + 1) (r + 2) w2 hlen2 (by omega) (by omega) hlt, hT, hF]
    constructor
    · rintro ⟨-, hall⟩ ⟨y, hy⟩
      rcases hall (Lof a b y) (List.mem_map.2 ⟨y, hys y, rfl⟩) with h | ⟨l, hl, h⟩
      · exact Bool.false_ne_true h
      · simp only [Lof, List.mem_map] at hl
        obtain ⟨j, -, rfl⟩ := hl
        by_cases he : ∑ i : Fin d, a j i * y i = b j
        · rw [if_pos he, hF] at h
          exact Bool.false_ne_true h
        · rw [if_neg he, hin j.val j.isLt, ofFn_getD] at h
          exact he (hy j h)
    · intro hno
      refine ⟨rfl, ?_⟩
      intro L hL
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hL
      right
      by_contra hcon
      apply hno
      refine ⟨y, fun j hj => ?_⟩
      by_contra he
      apply hcon
      refine ⟨j.val, ?_, ?_⟩
      · simp only [Lof, List.mem_map]
        exact ⟨j, List.mem_finRange j, by rw [if_neg he]⟩
      · rw [hin j.val j.isLt, ofFn_getD]
        exact hj

end PEqualNP.Outside.L_clb_492

open PEqualNP.Outside.L_clb_492 in
theorem PEqualNP.Outside.L_clb_492 : ∀ (r d : ℕ) (a : Fin r → Fin d → ZMod 2) (b : Fin r → ZMod 2),
  ∃ M : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 M ∧ M.size ≤ 2 * r * 2 ^ (d + 1) + 1 ∧
    ∀ x : Fin r → Bool,
      M.eval (List.ofFn x) =
        decide (¬ ∃ y : Fin d → ZMod 2, ∀ j : Fin r, x j = true → ∑ i : Fin d, a j i * y i = b j) := by
  intro r d a b
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · refine ⟨⟨[], 0⟩, ?_, ?_, ?_⟩
    · intro g hg
      exact absurd hg List.not_mem_nil
    · simp [PEqualNP.CircuitLowerBounds.Circuit.size]
    · intro x
      have h : ∃ y : Fin d → ZMod 2, ∀ j : Fin 0, x j = true → ∑ i : Fin d, a j i * y i = b j :=
        ⟨0, fun j => j.elim0⟩
      rw [decide_eq_false (not_not_intro h)]
      simp [PEqualNP.CircuitLowerBounds.Circuit.eval, PEqualNP.CircuitLowerBounds.Circuit.wires]
  · exact main_pos r d hr a b (Finset.univ : Finset (Fin d → ZMod 2)).toList
      (fun y => Finset.mem_toList.2 (Finset.mem_univ y))
      (by simp [Finset.length_toList, ZMod.card])
