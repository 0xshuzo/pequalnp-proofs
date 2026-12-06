import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_794_aux
open PEqualNP.CircuitLowerBounds

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def InQ {n : ℕ} (a : Fin n → Bool) (S : Finset (Fin n)) (x : Fin n → Bool) : Prop :=
  ∀ i, i ∉ S → x i = a i

def Wv (n : ℕ) (gs : List Gate) (x : Fin n → Bool) : List Bool := gs.foldl step (List.ofFn x)

lemma ofFn_getD (n : ℕ) (x : Fin n → Bool) (i : ℕ) :
    (List.ofFn x).getD i false = if h : i < n then x ⟨i, h⟩ else false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split_ifs <;> simp_all

lemma Wv_snoc (n : ℕ) (gs : List Gate) (g : Gate) (x : Fin n → Bool) :
    Wv n (gs ++ [g]) x = step (Wv n gs x) g := by
  simp [Wv, List.foldl_append]

lemma Wv_length (n : ℕ) (gs : List Gate) (x : Fin n → Bool) :
    (Wv n gs x).length = n + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [Wv]
  | append_singleton gs g ih => rw [Wv_snoc]; simp [step, ih]; omega

lemma getD_step (w : List Bool) (g : Gate) (i : ℕ) :
    (step w g).getD i false =
      if i < w.length then w.getD i false
      else if i = w.length then g.op.eval (g.inputs.map fun i => w.getD i false) else false := by
  unfold step
  split_ifs with h1 h2
  · exact List.getD_append _ _ _ _ h1
  · subst h2; simp
  · simp [List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none]; simp; simp; omega

def Mono {n : ℕ} (a : Fin n → Bool) (S : Finset (Fin n)) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x y, InQ a S x → InQ a S y → (∀ k, x k = true → y k = true) → f x = true → f y = true

def Cst {n : ℕ} (a : Fin n → Bool) (S : Finset (Fin n)) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x y, InQ a S x → InQ a S y → f x = f y

def Good (n : ℕ) (gs : List Gate) (a : Fin n → Bool) (S : Finset (Fin n)) : Prop :=
  (∀ i, Mono a S (fun x => (Wv n gs x).getD i false)) ∧
  (∀ j (hj : j < gs.length), gs[j].op = GateOp.not → Cst a S (fun x => (Wv n gs x).getD (n + j) false))

lemma Good_sub (n : ℕ) (gs : List Gate) (a a' : Fin n → Bool) (S S' : Finset (Fin n))
    (hsub : ∀ x, InQ a' S' x → InQ a S x) (h : Good n gs a S) : Good n gs a' S' := by
  refine ⟨fun i x y hx hy hxy => h.1 i x y (hsub x hx) (hsub y hy) hxy, ?_⟩
  intro j hj hn x y hx hy
  exact h.2 j hj hn x y (hsub x hx) (hsub y hy)

lemma Good_snoc (n : ℕ) (gs : List Gate) (g : Gate) (a : Fin n → Bool) (S : Finset (Fin n))
    (h : Good n gs a S)
    (hv : Mono a S (fun x => g.op.eval (g.inputs.map fun i => (Wv n gs x).getD i false)))
    (hc : g.op = GateOp.not → Cst a S (fun x => g.op.eval (g.inputs.map fun i => (Wv n gs x).getD i false))) :
    Good n (gs ++ [g]) a S := by
  constructor
  · intro i x y hx hy hxy
    simp only [Wv_snoc, getD_step, Wv_length]
    split_ifs
    · exact h.1 i x y hx hy hxy
    · exact hv x y hx hy hxy
    · simp
  · intro j hj hn x y hx hy
    simp only [Wv_snoc, getD_step, Wv_length]
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hjl : j < gs.length
    · have : (gs ++ [g])[j] = gs[j] := List.getElem_append_left hjl
      rw [this] at hn
      have := h.2 j hjl hn x y hx hy
      simp only [show n + j < n + gs.length by omega, ite_true]
      exact this
    · have hje : j = gs.length := by omega
      subst hje
      have : (gs ++ [g])[gs.length] = g := by simp
      rw [this] at hn
      simp
      exact hc hn x y hx hy

lemma Mono_eval (n : ℕ) (gs : List Gate) (g : Gate) (a : Fin n → Bool) (S : Finset (Fin n))
    (h : Good n gs a S) (hop : g.op = GateOp.and ∨ g.op = GateOp.or) :
    Mono a S (fun x => g.op.eval (g.inputs.map fun i => (Wv n gs x).getD i false)) := by
  intro x y hx hy hxy
  rcases hop with hop | hop <;> rw [hop] <;> simp only [GateOp.eval, List.all_eq_true, List.any_eq_true,
    List.mem_map, id] 
  · intro H b hb
    obtain ⟨i, hi, rfl⟩ := hb
    exact h.1 i x y hx hy hxy (H _ ⟨i, hi, rfl⟩)
  · rintro ⟨b, ⟨i, hi, rfl⟩, hb⟩
    exact ⟨_, ⟨i, hi, rfl⟩, h.1 i x y hx hy hxy hb⟩

lemma halve (n : ℕ) (a : Fin n → Bool) (S : Finset (Fin n)) (f : (Fin n → Bool) → Bool)
    (hf : Mono a S f) : ∃ a' S', (∀ x, InQ a' S' x → InQ a S x) ∧ S.card / 2 ≤ S'.card ∧ Cst a' S' f := by
  obtain ⟨B, hBS, hB⟩ := Finset.exists_subset_card_eq (s := S) (n := S.card / 2) (Nat.div_le_self _ _)
  set A := S \ B with hA
  have hAc : S.card / 2 ≤ A.card := by
    rw [hA, Finset.card_sdiff_of_subset hBS]; omega
  let z : Fin n → Bool := fun i => if i ∈ A then true else if i ∈ B then false else a i
  have hz : InQ a S z := by
    intro i hi
    have h1 : i ∉ A := fun h => hi (Finset.sdiff_subset h)
    have h2 : i ∉ B := fun h => hi (hBS h)
    simp [z, h1, h2]
  by_cases hfz : f z = true
  · refine ⟨fun i => if i ∈ A then true else a i, B, ?_, by omega, ?_⟩
    · intro x hx i hi
      have h1 : i ∉ A := fun h => hi (Finset.sdiff_subset h)
      have h2 : i ∉ B := fun h => hi (hBS h)
      rw [hx i h2]; simp [h1]
    · have key : ∀ x, InQ (fun i => if i ∈ A then true else a i) B x → f x = true := by
        intro x hx
        have hxQ : InQ a S x := by
          intro i hi
          have h1 : i ∉ A := fun h => hi (Finset.sdiff_subset h)
          have h2 : i ∉ B := fun h => hi (hBS h)
          rw [hx i h2]; simp [h1]
        refine hf z x hz hxQ ?_ hfz
        intro k hk
        by_cases hkA : k ∈ A
        · have hkB : k ∉ B := by rw [hA, Finset.mem_sdiff] at hkA; exact hkA.2
          rw [hx k hkB]; simp [hkA]
        · by_cases hkB : k ∈ B
          · simp [z, hkA, hkB] at hk
          · rw [hx k hkB]; simp [z, hkA, hkB] at hk ⊢; exact hk
      intro x y hx hy; rw [key x hx, key y hy]
  · refine ⟨fun i => if i ∈ B then false else a i, A, ?_, hAc, ?_⟩
    · intro x hx i hi
      have h1 : i ∉ A := fun h => hi (Finset.sdiff_subset h)
      have h2 : i ∉ B := fun h => hi (hBS h)
      rw [hx i h1]; simp [h2]
    · have key : ∀ x, InQ (fun i => if i ∈ B then false else a i) A x → f x = false := by
        intro x hx
        have hxQ : InQ a S x := by
          intro i hi
          have h1 : i ∉ A := fun h => hi (Finset.sdiff_subset h)
          have h2 : i ∉ B := fun h => hi (hBS h)
          rw [hx i h1]; simp [h2]
        by_contra hc
        apply hfz
        refine hf x z hxQ hz ?_ (by simpa using hc)
        intro k hk
        by_cases hkA : k ∈ A
        · simp [z, hkA]
        · by_cases hkB : k ∈ B
          · rw [hx k hkA] at hk; simp [hkB] at hk
          · rw [hx k hkA] at hk; simp [z, hkA, hkB] at hk ⊢; exact hk
      intro x y hx hy; rw [key x hx, key y hy]

lemma main1 (n : ℕ) (gs : List Gate)
    (hops : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) :
    ∃ a S, n / 2 ^ (gs.filter (fun g => g.op.eval [true] = false)).length ≤ S.card ∧ Good n gs a S := by
  induction gs using List.reverseRecOn with
  | nil =>
    refine ⟨fun _ => false, Finset.univ, by simp, ?_, ?_⟩
    · intro i x y _ _ hxy
      simp only [Wv, List.foldl_nil, ofFn_getD]
      split_ifs <;> simp_all
    · intro j hj; simp at hj
  | append_singleton gs g ih =>
    obtain ⟨a, S, hcard, hgood⟩ := ih (fun g' hg' => hops g' (List.mem_append_left _ hg'))
    have hg := hops g (List.mem_append_right _ (List.mem_singleton_self _))
    rcases hg with hg | hg | hg
    · refine ⟨a, S, ?_, Good_snoc n gs g a S hgood (Mono_eval n gs g a S hgood (Or.inl hg))
        (fun h => by rw [hg] at h; cases h)⟩
      rw [List.filter_append, List.length_append]
      have h0 : ([g].filter (fun g => g.op.eval [true] = false)).length = 0 := by simp [hg, GateOp.eval]
      rw [h0, Nat.add_zero]; exact hcard
    · refine ⟨a, S, ?_, Good_snoc n gs g a S hgood (Mono_eval n gs g a S hgood (Or.inr hg))
        (fun h => by rw [hg] at h; cases h)⟩
      rw [List.filter_append, List.length_append]
      have h0 : ([g].filter (fun g => g.op.eval [true] = false)).length = 0 := by simp [hg, GateOp.eval]
      rw [h0, Nat.add_zero]; exact hcard
    · let f : (Fin n → Bool) → Bool := fun x => (g.inputs.map fun i => (Wv n gs x).getD i false).headD false
      have hf : Mono a S f := by
        intro x y hx hy hxy
        simp only [f]
        cases hin : g.inputs with
        | nil => simp
        | cons i rest => simp; exact hgood.1 i x y hx hy hxy
      obtain ⟨a', S', hsub, hc2, hcst⟩ := halve n a S f hf
      refine ⟨a', S', ?_, Good_snoc n gs g a' S' (Good_sub n gs a a' S S' hsub hgood) ?_ ?_⟩
      · rw [List.filter_append, List.length_append]
        have h1 : ([g].filter (fun g => g.op.eval [true] = false)).length = 1 := by simp [hg, GateOp.eval]
        rw [h1, pow_succ, ← Nat.div_div_eq_div_mul]
        exact le_trans (Nat.div_le_div_right hcard) hc2
      · intro x y hx hy _ hv
        rw [hg] at hv ⊢; simp only [GateOp.eval] at hv ⊢
        have := hcst x y hx hy; simp only [f] at this; rw [← this]; exact hv
      · intro _ x y hx hy
        rw [hg]; simp only [GateOp.eval]
        have := hcst x y hx hy; simp only [f] at this; rw [this]

theorem part1 : ∀ (n T : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit),
  PEqualNP.MetaComplexity.FanInTwo C →
  (C.gates.filter (fun g => g.op.eval [true] = false)).length ≤ T →
  ∃ (a : Fin n → Bool) (S : Finset (Fin n)), n / 2 ^ T ≤ S.card ∧
    ∀ x y : Fin n → Bool, (∀ i : Fin n, i ∉ S → x i = a i) → (∀ i : Fin n, i ∉ S → y i = a i) →
      ∀ j : Fin C.gates.length, (C.gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not →
        (C.wires (List.ofFn x)).getD (n + (j : ℕ)) false =
          (C.wires (List.ofFn y)).getD (n + (j : ℕ)) false := by
  intro n T C hF hT
  have hops : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not := by
    intro g hg
    have := (hF g hg).1
    simpa using this
  obtain ⟨a, S, hcard, hgood⟩ := main1 n C.gates hops
  refine ⟨a, S, le_trans (Nat.div_le_div_left (Nat.pow_le_pow_right (by norm_num) hT) (by positivity)) hcard, ?_⟩
  intro x y hx hy j hj
  have := hgood.2 j j.2 (by simpa using hj) x y hx hy
  exact this

end PEqualNP.Outside.L_clb_794_aux

namespace PEqualNP.Outside.L_clb_794_aux
open PEqualNP.CircuitLowerBounds

inductive Fm where
  | var (i : ℕ)
  | and (a b : Fm)
  | or (a b : Fm)
  | tt
  | ff

def Fm.eval (w : ℕ → Bool) : Fm → Bool
  | .var i => w i
  | .and a b => a.eval w && b.eval w
  | .or a b => a.eval w || b.eval w
  | .tt => true
  | .ff => false

def Fm.size : Fm → ℕ
  | .var _ => 1
  | .and a b => a.size + b.size + 1
  | .or a b => a.size + b.size + 1
  | .tt => 1
  | .ff => 1

def Fm.Bnd (L : ℕ) : Fm → Prop
  | .var i => i < L
  | .and a b => a.Bnd L ∧ b.Bnd L
  | .or a b => a.Bnd L ∧ b.Bnd L
  | .tt => True
  | .ff => True

lemma Fm.size_pos (f : Fm) : 1 ≤ f.size := by cases f <;> simp [Fm.size]

lemma Fm.Bnd_mono {L L' : ℕ} (h : L ≤ L') : ∀ f : Fm, f.Bnd L → f.Bnd L'
  | .var i, hf => by simp [Fm.Bnd] at *; omega
  | .and a b, hf => ⟨Fm.Bnd_mono h a hf.1, Fm.Bnd_mono h b hf.2⟩
  | .or a b, hf => ⟨Fm.Bnd_mono h a hf.1, Fm.Bnd_mono h b hf.2⟩
  | .tt, _ => trivial
  | .ff, _ => trivial

lemma Fm.eval_congr {L : ℕ} (w w' : ℕ → Bool) (hw : ∀ i < L, w i = w' i) :
    ∀ f : Fm, f.Bnd L → f.eval w = f.eval w'
  | .var i, hf => hw i hf
  | .and a b, hf => by simp [Fm.eval, Fm.eval_congr w w' hw a hf.1, Fm.eval_congr w w' hw b hf.2]
  | .or a b, hf => by simp [Fm.eval, Fm.eval_congr w w' hw a hf.1, Fm.eval_congr w w' hw b hf.2]
  | .tt, _ => rfl
  | .ff, _ => rfl

def compile : Fm → ℕ → List Gate
  | .var i, _ => [⟨GateOp.or, [i]⟩]
  | .tt, _ => [⟨GateOp.and, []⟩]
  | .ff, _ => [⟨GateOp.or, []⟩]
  | .and a b, L => compile a L ++ compile b (L + a.size) ++
      [⟨GateOp.and, [L + a.size - 1, L + a.size + b.size - 1]⟩]
  | .or a b, L => compile a L ++ compile b (L + a.size) ++
      [⟨GateOp.or, [L + a.size - 1, L + a.size + b.size - 1]⟩]

lemma compile_length : ∀ (f : Fm) (L : ℕ), (compile f L).length = f.size
  | .var _, _ => rfl
  | .tt, _ => rfl
  | .ff, _ => rfl
  | .and a b, L => by simp [compile, Fm.size, compile_length a, compile_length b]; omega
  | .or a b, L => by simp [compile, Fm.size, compile_length a, compile_length b]; omega

lemma compile_ops : ∀ (f : Fm) (L : ℕ), ∀ g ∈ compile f L,
    (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2
  | .var _, _ => by simp [compile]
  | .tt, _ => by simp [compile]
  | .ff, _ => by simp [compile]
  | .and a b, L => by
      intro g hg
      simp only [compile, List.mem_append, List.mem_singleton] at hg
      rcases hg with (hg | hg) | hg
      · exact compile_ops a L g hg
      · exact compile_ops b _ g hg
      · subst hg; simp
  | .or a b, L => by
      intro g hg
      simp only [compile, List.mem_append, List.mem_singleton] at hg
      rcases hg with (hg | hg) | hg
      · exact compile_ops a L g hg
      · exact compile_ops b _ g hg
      · subst hg; simp

lemma getD_snoc_last (l : List Bool) (v : Bool) : (l ++ [v]).getD l.length false = v := by simp

lemma foldl_step_append (w : List Bool) (A B : List Gate) :
    (A ++ B).foldl step w = B.foldl step (A.foldl step w) := List.foldl_append

lemma compile_correct : ∀ (f : Fm) (L : ℕ) (w : List Bool), w.length = L → f.Bnd L →
    ∃ vs, (compile f L).foldl step w = w ++ vs ∧ vs.length = f.size ∧
      (w ++ vs).getD (L + f.size - 1) false = f.eval (fun i => w.getD i false)
  | .var i, L, w, hw, hf => by
      refine ⟨[w.getD i false], ?_, rfl, ?_⟩
      · simp [compile, step, GateOp.eval]
      · simp [Fm.size, Fm.eval, ← hw]
  | .tt, L, w, hw, hf => by
      refine ⟨[true], ?_, rfl, ?_⟩
      · simp [compile, step, GateOp.eval]
      · simp [Fm.size, Fm.eval, ← hw]
  | .ff, L, w, hw, hf => by
      refine ⟨[false], ?_, rfl, ?_⟩
      · simp [compile, step, GateOp.eval]
      · simp [Fm.size, Fm.eval, ← hw]
  | .and a b, L, w, hw, hf => by
      obtain ⟨va, ha1, ha2, ha3⟩ := compile_correct a L w hw hf.1
      have hwl : (w ++ va).length = L + a.size := by simp [hw, ha2]
      obtain ⟨vb, hb1, hb2, hb3⟩ := compile_correct b (L + a.size) (w ++ va) hwl
        (Fm.Bnd_mono (by omega) b hf.2)
      have hpa := a.size_pos
      have hpb := b.size_pos
      have eA : (w ++ va ++ vb).getD (L + a.size - 1) false = a.eval (fun i => w.getD i false) := by
        rw [List.getD_append _ _ _ _ (by rw [hwl]; omega)]; exact ha3
      have eB : (w ++ va ++ vb).getD (L + a.size + b.size - 1) false = b.eval (fun i => w.getD i false) := by
        rw [hb3]
        apply Fm.eval_congr _ _ _ b hf.2
        intro i hi
        exact List.getD_append _ _ _ _ (by rw [hw]; exact hi)
      refine ⟨va ++ vb ++ [a.eval (fun i => w.getD i false) && b.eval (fun i => w.getD i false)], ?_, ?_, ?_⟩
      · simp only [compile, foldl_step_append, ha1, hb1]
        simp only [List.foldl_cons, List.foldl_nil, step, GateOp.eval, List.map_cons, List.map_nil, eA, eB]
        simp
      · simp [ha2, hb2, Fm.size]; omega
      · have hl : (w ++ va ++ vb).length = L + (a.size + b.size + 1) - 1 := by
          simp [hw, ha2, hb2]
        rw [← List.append_assoc, ← List.append_assoc, Fm.size, ← hl, getD_snoc_last]; rfl
  | .or a b, L, w, hw, hf => by
      obtain ⟨va, ha1, ha2, ha3⟩ := compile_correct a L w hw hf.1
      have hwl : (w ++ va).length = L + a.size := by simp [hw, ha2]
      obtain ⟨vb, hb1, hb2, hb3⟩ := compile_correct b (L + a.size) (w ++ va) hwl
        (Fm.Bnd_mono (by omega) b hf.2)
      have hpa := a.size_pos
      have hpb := b.size_pos
      have eA : (w ++ va ++ vb).getD (L + a.size - 1) false = a.eval (fun i => w.getD i false) := by
        rw [List.getD_append _ _ _ _ (by rw [hwl]; omega)]; exact ha3
      have eB : (w ++ va ++ vb).getD (L + a.size + b.size - 1) false = b.eval (fun i => w.getD i false) := by
        rw [hb3]
        apply Fm.eval_congr _ _ _ b hf.2
        intro i hi
        exact List.getD_append _ _ _ _ (by rw [hw]; exact hi)
      refine ⟨va ++ vb ++ [a.eval (fun i => w.getD i false) || b.eval (fun i => w.getD i false)], ?_, ?_, ?_⟩
      · simp only [compile, foldl_step_append, ha1, hb1]
        simp only [List.foldl_cons, List.foldl_nil, step, GateOp.eval, List.map_cons, List.map_nil, eA, eB]
        simp
      · simp [ha2, hb2, Fm.size]; omega
      · have hl : (w ++ va ++ vb).length = L + (a.size + b.size + 1) - 1 := by
          simp [hw, ha2, hb2]
        rw [← List.append_assoc, ← List.append_assoc, Fm.size, ← hl, getD_snoc_last]; rfl

def thr : ℕ → ℕ → Fm
  | 0, _ => .tt
  | _ + 1, 0 => .ff
  | k + 1, j + 1 => .or (.and (.var j) (thr k j)) (thr (k + 1) j)

def wt (w : ℕ → Bool) (j : ℕ) : ℕ := ((Finset.range j).filter (fun i => w i = true)).card

lemma wt_succ (w : ℕ → Bool) (j : ℕ) : wt w (j + 1) = wt w j + (if w j = true then 1 else 0) := by
  unfold wt
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]; simp
  · rfl

lemma thr_eval (w : ℕ → Bool) : ∀ k j, (thr k j).eval w = decide (k ≤ wt w j)
  | 0, j => by simp [thr, Fm.eval]
  | k + 1, 0 => by simp [thr, Fm.eval, wt]
  | k + 1, j + 1 => by
      simp only [thr, Fm.eval, thr_eval w k j, thr_eval w (k + 1) j, wt_succ]
      cases w j <;> simp; omega

lemma thr_Bnd (L : ℕ) : ∀ k j, j ≤ L → (thr k j).Bnd L
  | 0, j, _ => by simp [thr, Fm.Bnd]
  | k + 1, 0, _ => by simp [thr, Fm.Bnd]
  | k + 1, j + 1, h => ⟨⟨by simp [Fm.Bnd]; omega, thr_Bnd L k j (by omega)⟩, thr_Bnd L (k+1) j (by omega)⟩

end PEqualNP.Outside.L_clb_794_aux

namespace PEqualNP.Outside.L_clb_794_aux
open PEqualNP.CircuitLowerBounds

def dt (base : ℕ → Fm) : List (ℕ × ℕ) → ℕ → Fm
  | [], P => base P
  | pr :: rest, P => .or (.and (.var pr.1) (dt base rest (2 * P + 1))) (.and (.var pr.2) (dt base rest (2 * P)))

def pv : ℕ → List Bool → ℕ
  | P, [] => P
  | P, b :: bs => pv (2 * P + b.toNat) bs

lemma pv_snoc : ∀ (P : ℕ) (l : List Bool) (b : Bool), pv P (l ++ [b]) = 2 * pv P l + b.toNat
  | P, [], b => rfl
  | P, c :: l, b => by simp only [List.cons_append, pv]; exact pv_snoc _ l b

lemma dt_eval (base : ℕ → Fm) (w : ℕ → Bool) : ∀ (prs : List (ℕ × ℕ)) (bs : List Bool) (P : ℕ),
    List.Forall₂ (fun pr b => w pr.1 = b ∧ w pr.2 = !b) prs bs →
    (dt base prs P).eval w = (base (pv P bs)).eval w
  | [], [], P, _ => rfl
  | pr :: prs, b :: bs, P, h => by
      rw [List.forall₂_cons] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      cases b <;> simp [dt, Fm.eval, pv, h1, h2, dt_eval base w prs bs _ h3]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h

lemma dt_Bnd (base : ℕ → Fm) (L : ℕ) (hb : ∀ P, (base P).Bnd L) :
    ∀ (prs : List (ℕ × ℕ)) (P : ℕ), (∀ pr ∈ prs, pr.1 < L ∧ pr.2 < L) → (dt base prs P).Bnd L
  | [], P, _ => hb P
  | pr :: prs, P, h => by
      have h0 := h pr (by simp)
      have h1 : ∀ q ∈ prs, q.1 < L ∧ q.2 < L := fun q hq => h q (by simp [hq])
      exact ⟨⟨h0.1, dt_Bnd base L hb prs _ h1⟩, ⟨h0.2, dt_Bnd base L hb prs _ h1⟩⟩

lemma f2_mem {α β : Type} {R : α → β → Prop} {p : α → Prop} (hR : ∀ a b, R a b → p a) :
    ∀ (l1 : List α) (l2 : List β), List.Forall₂ R l1 l2 → ∀ a ∈ l1, p a
  | [], _, _, a, ha => by simp at ha
  | x :: l1, [], h, a, ha => by simp at h
  | x :: l1, y :: l2, h, a, ha => by
      rw [List.forall₂_cons] at h
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hR _ _ h.1
      · exact f2_mem hR l1 l2 h.2 a ha

def Mw (n T : ℕ) : ℕ := n / 2 ^ T + 1

def base (n T t : ℕ) (P : ℕ) : Fm := thr ((2 * P + 1) * 2 ^ (T - 1 - t) * Mw n T) n

def build (n T : ℕ) : ℕ → List Gate × List (ℕ × ℕ)
  | 0 => ([], [])
  | t + 1 =>
    let G := (build n T t).1
    let prs := (build n T t).2
    let L := n + G.length
    let F := dt (base n T t) prs 0
    (G ++ compile F L ++ [⟨GateOp.not, [L + F.size - 1]⟩], prs ++ [(L + F.size - 1, L + F.size)])

lemma build_ops (n T : ℕ) : ∀ t, ∀ g ∈ (build n T t).1,
    g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2
  | 0 => by simp [build]
  | t + 1 => by
      intro g hg
      simp only [build, List.mem_append, List.mem_singleton] at hg
      rcases hg with (hg | hg) | hg
      · exact build_ops n T t g hg
      · have := compile_ops _ _ g hg
        refine ⟨?_, this.2⟩
        rcases this.1 with h | h <;> simp [h]
      · subst hg; simp

lemma build_count (n T : ℕ) : ∀ t, ((build n T t).1.filter (fun g => g.op.eval [true] = false)).length = t
  | 0 => by simp [build]
  | t + 1 => by
      simp only [build, List.filter_append, List.length_append, build_count n T t]
      have h1 : (List.filter (fun g => decide (g.op.eval [true] = false))
          (compile (dt (base n T t) (build n T t).2 0) (n + (build n T t).1.length))).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro g hg
        rcases (compile_ops _ _ g hg).1 with h | h <;> simp [h, GateOp.eval]
      rw [h1]; simp [GateOp.eval]

lemma build_struct (n T : ℕ) : ∀ t, ∀ pr ∈ (build n T t).2,
    pr.1 < n + (build n T t).1.length ∧ pr.2 < n + (build n T t).1.length ∧ n ≤ pr.2 ∧
    ∃ g, (build n T t).1[pr.2 - n]? = some g ∧ g.op = GateOp.not
  | 0 => by simp [build]
  | t + 1 => by
      intro pr hpr
      have hsz := (dt (base n T t) (build n T t).2 0).size_pos
      simp only [build, List.mem_append, List.mem_singleton] at hpr
      rcases hpr with hpr | rfl
      · obtain ⟨h1, h2, h3, g, hg, hop⟩ := build_struct n T t pr hpr
        refine ⟨?_, ?_, h3, g, ?_, hop⟩
        · simp only [build, List.length_append]; omega
        · simp only [build, List.length_append]; omega
        · simp only [build]
          rw [List.append_assoc, List.getElem?_append_left (by omega)]; exact hg
      · simp only [build, List.length_append, compile_length, List.length_singleton]
        refine ⟨by omega, by omega, by omega,
          ⟨GateOp.not, [n + (build n T t).1.length + (dt (base n T t) (build n T t).2 0).size - 1]⟩, ?_, rfl⟩
        rw [List.getElem?_append_right (by simp [compile_length]; omega)]
        simp only [List.length_append, compile_length]
        rw [show n + (build n T t).1.length + (dt (base n T t) (build n T t).2 0).size - n -
          ((build n T t).1.length + (dt (base n T t) (build n T t).2 0).size) = 0 by omega]
        rfl

lemma Wv_prefix (n : ℕ) (x : Fin n → Bool) (i : ℕ) (hi : i < n) :
    ∀ gs : List Gate, (Wv n gs x).getD i false = (List.ofFn x).getD i false := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih =>
    rw [Wv_snoc, getD_step, Wv_length, if_pos (show i < n + gs.length by omega), ih]

def bl (n T W : ℕ) : ℕ → List Bool
  | 0 => []
  | t + 1 => bl n T W t ++ [decide ((2 * pv 0 (bl n T W t) + 1) * 2 ^ (T - 1 - t) * Mw n T ≤ W)]

def Rel (L : ℕ) (w : List Bool) (pr : ℕ × ℕ) (b : Bool) : Prop :=
  pr.1 < L ∧ pr.2 < L ∧ w.getD pr.1 false = b ∧ w.getD pr.2 false = !b

def wtx (n : ℕ) (x : Fin n → Bool) : ℕ := wt (fun i => (List.ofFn x).getD i false) n

lemma build_sem (n T : ℕ) (x : Fin n → Bool) : ∀ t,
    List.Forall₂ (Rel (n + (build n T t).1.length) (Wv n (build n T t).1 x)) (build n T t).2
      (bl n T (wtx n x) t)
  | 0 => by simp [build, bl]
  | t + 1 => by
      have ih := build_sem n T x t
      set G := (build n T t).1 with hG
      set prs := (build n T t).2 with hprs
      set F := dt (base n T t) prs 0 with hF
      set w := Wv n G x with hw
      have hwl : w.length = n + G.length := Wv_length n G x
      have hbnd : ∀ pr ∈ prs, pr.1 < n + G.length ∧ pr.2 < n + G.length :=
        f2_mem (fun a b h => ⟨h.1, h.2.1⟩) _ _ ih
      have hFB : F.Bnd (n + G.length) :=
        dt_Bnd _ _ (fun P => thr_Bnd _ _ _ (by omega)) prs 0 hbnd
      obtain ⟨vs, hv1, hv2, hv3⟩ := compile_correct F (n + G.length) w hwl hFB
      have hsz := F.size_pos
      have hFe : F.eval (fun i => w.getD i false) =
          decide ((2 * pv 0 (bl n T (wtx n x) t) + 1) * 2 ^ (T - 1 - t) * Mw n T ≤ wtx n x) := by
        rw [hF, dt_eval _ _ prs (bl n T (wtx n x) t) 0
          (ih.imp (fun pr b h => ⟨h.2.2.1, h.2.2.2⟩)), base, thr_eval]
        congr 2
        unfold wtx wt
        congr 1
        apply Finset.filter_congr
        intro i hi
        simp only [hw, Wv_prefix n x i (Finset.mem_range.mp hi)]
      have hW : Wv n (build n T (t + 1)).1 x =
          w ++ vs ++ [!(F.eval (fun i => w.getD i false))] := by
        simp only [build]
        rw [← hG, ← hprs, ← hF, Wv, foldl_step_append, foldl_step_append, ← Wv, ← hw, hv1]
        simp only [List.foldl_cons, List.foldl_nil, step, GateOp.eval, List.map_cons, List.map_nil,
          List.headD_cons, hv3]
      have hlen : n + (build n T (t + 1)).1.length = n + G.length + F.size + 1 := by
        simp only [build, List.length_append, compile_length, List.length_singleton]
        rw [← hG, ← hprs, ← hF]; omega
      rw [hlen, hW]
      simp only [build, bl]
      rw [← hG, ← hprs, ← hF]
      apply List.rel_append
      · refine ih.imp ?_
        intro pr b h
        obtain ⟨h1, h2, h3, h4⟩ := h
        refine ⟨by omega, by omega, ?_, ?_⟩
        · rw [List.append_assoc, List.getD_append _ _ _ _ (by omega)]; exact h3
        · rw [List.append_assoc, List.getD_append _ _ _ _ (by omega)]; exact h4
      · refine List.Forall₂.cons ⟨by omega, by omega, ?_, ?_⟩ List.Forall₂.nil
        · simp only
          rw [List.getD_append _ _ _ _ (by simp [hwl, hv2]; omega), hv3, hFe]
        · simp only
          have : n + G.length + F.size = (w ++ vs).length := by simp [hwl, hv2]
          rw [this, getD_snoc_last, hFe]

end PEqualNP.Outside.L_clb_794_aux

namespace PEqualNP.Outside.L_clb_794_aux
open PEqualNP.CircuitLowerBounds

lemma Mw_pos (n T : ℕ) : 0 < Mw n T := Nat.succ_pos _

lemma pv_bl (n T W : ℕ) (hW : W ≤ n) : ∀ t, t ≤ T → pv 0 (bl n T W t) = W / Mw n T / 2 ^ (T - t)
  | 0, _ => by
      simp only [bl, pv, Nat.sub_zero]
      symm; apply Nat.div_eq_of_lt
      have h1 : n < 2 ^ T * Mw n T := Nat.lt_mul_div_succ n (by positivity)
      have h2 : n / Mw n T < 2 ^ T := (Nat.div_lt_iff_lt_mul (Mw_pos n T)).mpr h1
      exact lt_of_le_of_lt (Nat.div_le_div_right hW) h2
  | t + 1, ht => by
      have ih := pv_bl n T W hW t (by omega)
      simp only [bl, pv_snoc, ih]
      set c := W / Mw n T with hc
      set r := 2 ^ (T - 1 - t) with hr
      have hT : T - t = (T - 1 - t) + 1 := by omega
      have hT2 : T - (t + 1) = T - 1 - t := by omega
      rw [hT2, ← hr, hT, pow_succ, ← hr, ← Nat.div_div_eq_div_mul]
      have hrpos : 0 < r := by positivity
      have key : ((2 * (c / r / 2) + 1) * r * Mw n T ≤ W) ↔ (2 * (c / r / 2) + 1 ≤ c / r) := by
        rw [Nat.le_div_iff_mul_le hrpos, hc, Nat.le_div_iff_mul_le (Mw_pos n T)]
      by_cases hk : 2 * (c / r / 2) + 1 ≤ c / r
      · rw [decide_eq_true (key.mpr hk)]; simp; generalize c / r = d at hk ⊢; omega
      · rw [decide_eq_false (fun h => hk (key.mp h))]; simp; generalize c / r = d at hk ⊢; omega

lemma f2_eq {L1 L2 : ℕ} {w1 w2 : List Bool} : ∀ (prs : List (ℕ × ℕ)) (l1 l2 : List Bool),
    List.Forall₂ (Rel L1 w1) prs l1 → List.Forall₂ (Rel L2 w2) prs l2 →
    (∀ pr ∈ prs, w1.getD pr.2 false = w2.getD pr.2 false) → l1 = l2
  | [], [], [], _, _, _ => rfl
  | pr :: prs, b1 :: l1, b2 :: l2, h1, h2, h => by
      rw [List.forall₂_cons] at h1 h2
      have e : b1 = b2 := by
        have := h pr (by simp)
        rw [h1.1.2.2.2, h2.1.2.2.2] at this
        simpa using this
      rw [e, f2_eq prs l1 l2 h1.2 h2.2 (fun q hq => h q (by simp [hq]))]
  | [], _ :: _, _, h1, _, _ => by simp at h1
  | [], _, _ :: _, _, h2, _ => by simp at h2
  | _ :: _, [], _, h1, _, _ => by simp at h1
  | _ :: _, _, [], _, h2, _ => by simp at h2

lemma wtx_le (n : ℕ) (x : Fin n → Bool) : wtx n x ≤ n := by
  unfold wtx wt
  exact le_trans (Finset.card_filter_le _ _) (by simp)

lemma wtx_gap (n : ℕ) (a : Fin n → Bool) (S : Finset (Fin n)) :
    wtx n (fun i => if i ∈ S then false else a i) + S.card ≤
      wtx n (fun i => if i ∈ S then true else a i) := by
  unfold wtx wt
  set A0 := (Finset.range n).filter (fun i => (List.ofFn (fun i => if i ∈ S then false else a i)).getD i false = true)
  set A1 := (Finset.range n).filter (fun i => (List.ofFn (fun i => if i ∈ S then true else a i)).getD i false = true)
  have hdisj : Disjoint A0 (S.map Fin.valEmbedding) := by
    rw [Finset.disjoint_left]
    intro i hi hi2
    simp only [A0, Finset.mem_filter, Finset.mem_range, ofFn_getD] at hi
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hi2
    obtain ⟨_, hh⟩ := hi
    simp only [Fin.valEmbedding_apply, Fin.is_lt, dite_true, Fin.eta, hk, if_true] at hh
    exact Bool.false_ne_true hh
  have hsub : A0 ∪ S.map Fin.valEmbedding ⊆ A1 := by
    intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · simp only [A0, A1, Finset.mem_filter, Finset.mem_range, ofFn_getD] at hi ⊢
      obtain ⟨hlt, hh⟩ := hi
      refine ⟨hlt, ?_⟩
      simp only [hlt, dite_true] at hh ⊢
      split_ifs at hh ⊢ <;> simp_all
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hi
      simp only [A1, Finset.mem_filter, Finset.mem_range, ofFn_getD, Fin.valEmbedding_apply, Fin.is_lt,
        dite_true, Fin.eta, hk, if_true, and_self]
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map] at this
  exact this

theorem part2 : ∀ n T : ℕ, ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  (C.gates.filter (fun g => g.op.eval [true] = false)).length ≤ T ∧
  ∀ (a : Fin n → Bool) (S : Finset (Fin n)),
    (∀ x y : Fin n → Bool, (∀ i : Fin n, i ∉ S → x i = a i) → (∀ i : Fin n, i ∉ S → y i = a i) →
      ∀ j : Fin C.gates.length, (C.gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not →
        (C.wires (List.ofFn x)).getD (n + (j : ℕ)) false =
          (C.wires (List.ofFn y)).getD (n + (j : ℕ)) false) →
    S.card ≤ n / 2 ^ T := by
  intro n T
  refine ⟨⟨(build n T T).1, 0⟩, fun g hg => build_ops n T T g hg, by rw [build_count], ?_⟩
  intro a S H
  set x0 : Fin n → Bool := fun i => if i ∈ S then false else a i
  set y0 : Fin n → Bool := fun i => if i ∈ S then true else a i
  have hx0 : ∀ i, i ∉ S → x0 i = a i := fun i hi => by simp [x0, hi]
  have hy0 : ∀ i, i ∉ S → y0 i = a i := fun i hi => by simp [y0, hi]
  have hnot : ∀ pr ∈ (build n T T).2,
      (Wv n (build n T T).1 x0).getD pr.2 false = (Wv n (build n T T).1 y0).getD pr.2 false := by
    intro pr hpr
    obtain ⟨_, h2, h3, g, hg, hop⟩ := build_struct n T T pr hpr
    obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hg
    have := H x0 y0 hx0 hy0 ⟨pr.2 - n, hlt⟩ (by simp [hget, hop])
    have e : n + (pr.2 - n) = pr.2 := by omega
    simp only [e] at this
    exact this
  have heq := f2_eq _ _ _ (build_sem n T x0 T) (build_sem n T y0 T) hnot
  have hp := congrArg (pv 0) heq
  rw [pv_bl n T _ (wtx_le n x0) T le_rfl, pv_bl n T _ (wtx_le n y0) T le_rfl, Nat.sub_self,
    pow_zero, Nat.div_one, Nat.div_one] at hp
  by_contra hlt
  have hM : Mw n T ≤ S.card := by unfold Mw; omega
  have hg : wtx n x0 + S.card ≤ wtx n y0 := wtx_gap n a S
  have h1 : (wtx n x0 + Mw n T) / Mw n T ≤ wtx n y0 / Mw n T :=
    Nat.div_le_div_right (by omega)
  rw [Nat.add_div_right _ (Mw_pos n T)] at h1
  omega

end PEqualNP.Outside.L_clb_794_aux

theorem PEqualNP.Outside.L_clb_794 : (∀ (n T : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit),
  PEqualNP.MetaComplexity.FanInTwo C →
  (C.gates.filter (fun g => g.op.eval [true] = false)).length ≤ T →
  ∃ (a : Fin n → Bool) (S : Finset (Fin n)), n / 2 ^ T ≤ S.card ∧
    ∀ x y : Fin n → Bool, (∀ i : Fin n, i ∉ S → x i = a i) → (∀ i : Fin n, i ∉ S → y i = a i) →
      ∀ j : Fin C.gates.length, (C.gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not →
        (C.wires (List.ofFn x)).getD (n + (j : ℕ)) false =
          (C.wires (List.ofFn y)).getD (n + (j : ℕ)) false) ∧
(∀ n T : ℕ, ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  (C.gates.filter (fun g => g.op.eval [true] = false)).length ≤ T ∧
  ∀ (a : Fin n → Bool) (S : Finset (Fin n)),
    (∀ x y : Fin n → Bool, (∀ i : Fin n, i ∉ S → x i = a i) → (∀ i : Fin n, i ∉ S → y i = a i) →
      ∀ j : Fin C.gates.length, (C.gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not →
        (C.wires (List.ofFn x)).getD (n + (j : ℕ)) false =
          (C.wires (List.ofFn y)).getD (n + (j : ℕ)) false) →
    S.card ≤ n / 2 ^ T) :=
  ⟨PEqualNP.Outside.L_clb_794_aux.part1, PEqualNP.Outside.L_clb_794_aux.part2⟩
