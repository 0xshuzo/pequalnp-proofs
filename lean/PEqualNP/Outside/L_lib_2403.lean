import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2403

open PEqualNP.CircuitLowerBounds

def Enc (N b : ℕ) (T : Finset (Fin N)) (a : Fin N → Fin N → Prop) : Prop :=
  ∃ hc : Fin N → Finset (Fin b),
    (∀ i ∈ T, ∀ j j', a i j → ¬ a i j' → ¬ hc j ⊆ hc j') ∧
    (∀ i j, a i j → (hc j).Nonempty)

def dg : Gate := ⟨GateOp.or, []⟩

def W (gs : List Gate) (inp : List Bool) : ℕ → List Bool
  | 0 => inp
  | k + 1 => W gs inp k ++
      [(gs.getD k dg).op.eval ((gs.getD k dg).inputs.map fun i => (W gs inp k).getD i false)]

theorem W_length (gs : List Gate) (inp : List Bool) : ∀ k, (W gs inp k).length = inp.length + k
  | 0 => rfl
  | k + 1 => by
    show (W gs inp k ++ [_]).length = _
    rw [List.length_append, W_length gs inp k]
    rfl

theorem take_succ' (gs : List Gate) :
    ∀ k, k < gs.length → gs.take (k + 1) = gs.take k ++ [gs.getD k dg] := by
  induction gs with
  | nil =>
    intro k hk
    simp at hk
  | cons g gs ih =>
    intro k hk
    cases k with
    | zero => simp
    | succ k =>
      have h := ih k (by simpa using hk)
      simp [h]

theorem W_eq (gs : List Gate) (inp : List Bool) : ∀ k, k ≤ gs.length →
    W gs inp k = (gs.take k).foldl
      (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) inp
  | 0, _ => by simp [W]
  | k + 1, hk => by
    rw [take_succ' gs k hk, List.foldl_append, ← W_eq gs inp k (Nat.le_of_succ_le hk)]
    rfl

theorem eval_eq (C : Circuit) (inp : List Bool) :
    C.eval inp = (W C.gates inp C.gates.length).getD C.output false := by
  rw [W_eq C.gates inp _ le_rfl, List.take_length]
  rfl

theorem W_get_lt (gs : List Gate) (inp : List Bool) (k w : ℕ) (hw : w < inp.length + k) :
    (W gs inp (k + 1)).getD w false = (W gs inp k).getD w false := by
  show (W gs inp k ++ [_]).getD w false = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [W_length]; exact hw),
    ← List.getD_eq_getElem?_getD]

theorem W_get_eq (gs : List Gate) (inp : List Bool) (k : ℕ) :
    (W gs inp (k + 1)).getD (inp.length + k) false =
      (gs.getD k dg).op.eval ((gs.getD k dg).inputs.map fun i => (W gs inp k).getD i false) := by
  show (W gs inp k ++ [_]).getD (inp.length + k) false = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [W_length]), W_length]
  simp

theorem W_get_ge (gs : List Gate) (inp : List Bool) (k w : ℕ) (hw : inp.length + k ≤ w) :
    (W gs inp k).getD w false = false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [W_length]; exact hw)]
  rfl

theorem getD_mem (gs : List Gate) (k : ℕ) (hk : k < gs.length) : gs.getD k dg ∈ gs := by
  rw [List.getD_eq_getElem _ _ hk]
  exact List.getElem_mem hk

theorem W_mono (gs : List Gate) (hAO : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (inp inp' : List Bool) (hl : inp.length = inp'.length)
    (hm : ∀ w, inp.getD w false = true → inp'.getD w false = true) :
    ∀ k, k ≤ gs.length →
      ∀ w, (W gs inp k).getD w false = true → (W gs inp' k).getD w false = true := by
  intro k
  induction k with
  | zero =>
    intro _ w hw
    exact hm w hw
  | succ k ih =>
    intro hk w hw
    have ihk := ih (Nat.le_of_succ_le hk)
    rcases Nat.lt_trichotomy w (inp.length + k) with hlt | heq | hgt
    · rw [W_get_lt gs inp k w hlt] at hw
      rw [W_get_lt gs inp' k w (by omega)]
      exact ihk w hw
    · subst heq
      rw [W_get_eq] at hw
      have e2 := W_get_eq gs inp' k
      rw [← hl] at e2
      rw [e2]
      rcases hAO _ (getD_mem gs k hk) with hop | hop
      · rw [hop] at hw ⊢
        simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id] at hw ⊢
        intro c hc
        exact ihk c (hw c hc)
      · rw [hop] at hw ⊢
        simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id] at hw ⊢
        obtain ⟨c, hc, hv⟩ := hw
        exact ⟨c, hc, ihk c hv⟩
    · rw [W_get_ge gs inp (k + 1) w (by omega)] at hw
      exact absurd hw (by simp)

theorem ofFn_get_lt {n : ℕ} (a : Fin n → Bool) (Q : List Bool) (w : ℕ) (hw : w < n) :
    (List.ofFn a ++ Q).getD w false = a ⟨w, hw⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hw)]
  simp [hw]

theorem ofFn_get_ge {n : ℕ} (a : Fin n → Bool) (Q : List Bool) (w : ℕ) (hw : n ≤ w) :
    (List.ofFn a ++ Q).getD w false = Q.getD (w - n) false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simpa using hw),
    List.getD_eq_getElem?_getD]
  simp

theorem inp_mono {n : ℕ} (a a' : Fin n → Bool) (Q : List Bool)
    (h : ∀ u, a u = true → a' u = true) :
    ∀ w, (List.ofFn a ++ Q).getD w false = true → (List.ofFn a' ++ Q).getD w false = true := by
  intro w hw
  by_cases hlt : w < n
  · rw [ofFn_get_lt a' Q w hlt]
    rw [ofFn_get_lt a Q w hlt] at hw
    exact h _ hw
  · rw [ofFn_get_ge a' Q w (by omega)]
    rw [ofFn_get_ge a Q w (by omega)] at hw
    exact hw

theorem wires_eq (C : Circuit) (inp : List Bool) :
    C.wires inp = W C.gates inp C.gates.length := by
  rw [W_eq C.gates inp _ le_rfl, List.take_length]
  rfl

theorem mono2_AO (C : Circuit) (h : PEqualNP.MetaComplexity.Monotone2 C) :
    ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  have h1 := (h g hg).1
  simpa using h1

theorem wires_mono (C : Circuit) (hC : PEqualNP.MetaComplexity.Monotone2 C) (inp inp' : List Bool)
    (hl : inp.length = inp'.length)
    (hm : ∀ w, inp.getD w false = true → inp'.getD w false = true) (w : ℕ) :
    (C.wires inp).getD w false = true → (C.wires inp').getD w false = true := by
  rw [wires_eq, wires_eq]
  exact W_mono C.gates (mono2_AO C hC) inp inp' hl hm _ le_rfl w

theorem eval_mono (C : Circuit) (hC : PEqualNP.MetaComplexity.Monotone2 C) (inp inp' : List Bool)
    (hl : inp.length = inp'.length)
    (hm : ∀ w, inp.getD w false = true → inp'.getD w false = true) :
    C.eval inp = true → C.eval inp' = true := by
  rw [eval_eq, eval_eq]
  exact W_mono C.gates (mono2_AO C hC) inp inp' hl hm _ le_rfl _

theorem ofFn_getD {b : ℕ} (a : Fin b → Bool) (w : ℕ) :
    (List.ofFn a).getD w false = if h : w < b then a ⟨w, h⟩ else false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  by_cases h : w < b <;> simp [h]

theorem suf_mono (P : List Bool) {b : ℕ} (a a' : Fin b → Bool)
    (h : ∀ u, a u = true → a' u = true) :
    ∀ w, (P ++ List.ofFn a).getD w false = true → (P ++ List.ofFn a').getD w false = true := by
  intro w hw
  rw [List.getD_eq_getElem?_getD] at hw ⊢
  by_cases hlt : w < P.length
  · rw [List.getElem?_append_left hlt] at hw ⊢
    exact hw
  · rw [List.getElem?_append_right (by omega)] at hw ⊢
    rw [← List.getD_eq_getElem?_getD, ofFn_getD] at hw ⊢
    by_cases h2 : w - P.length < b
    · rw [dif_pos h2] at hw ⊢
      exact h _ hw
    · rw [dif_neg h2] at hw
      exact absurd hw (by simp)

def s_step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def s_wl (gs : List Gate) (x : List Bool) : List Bool := gs.foldl s_step x

theorem s_fold_len : ∀ (ext : List Gate) (ws : List Bool),
    (ext.foldl s_step ws).length = ws.length + ext.length := by
  intro ext
  induction ext with
  | nil =>
    intro ws
    simp
  | cons g ext ih =>
    intro ws
    rw [List.foldl_cons, ih]
    simp [s_step]
    omega

theorem s_fold_get : ∀ (ext : List Gate) (ws : List Bool) (w : ℕ), w < ws.length →
    (ext.foldl s_step ws).getD w false = ws.getD w false := by
  intro ext
  induction ext with
  | nil =>
    intro ws w _
    rfl
  | cons g ext ih =>
    intro ws w hw
    rw [List.foldl_cons, ih (s_step ws g) w (by simp [s_step]; omega)]
    unfold s_step
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hw, ← List.getD_eq_getElem?_getD]

theorem s_wl_len (gs : List Gate) (x : List Bool) : (s_wl gs x).length = x.length + gs.length :=
  s_fold_len gs x

theorem s_wl_app (gs ext : List Gate) (x : List Bool) :
    s_wl (gs ++ ext) x = ext.foldl s_step (s_wl gs x) := by
  unfold s_wl
  rw [List.foldl_append]

theorem s_wl_stable (gs ext : List Gate) (x : List Bool) (w : ℕ) (hw : w < x.length + gs.length) :
    (s_wl (gs ++ ext) x).getD w false = (s_wl gs x).getD w false := by
  rw [s_wl_app]
  exact s_fold_get ext _ w (by rw [s_wl_len]; exact hw)

theorem s_wl_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    (s_wl (gs ++ [g]) x).getD (x.length + gs.length) false =
      g.op.eval (g.inputs.map fun i => (s_wl gs x).getD i false) := by
  rw [s_wl_app]
  show (s_step (s_wl gs x) g).getD _ false = _
  unfold s_step
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [s_wl_len]), s_wl_len]
  simp

def s_ok (N : ℕ) (gs : List Gate) : Prop :=
  (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
  (∀ j, j < gs.length → ∀ i ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, i < N + j)

theorem s_ok_nil (N : ℕ) : s_ok N [] :=
  ⟨fun g hg => absurd hg (by simp), fun j hj => absurd hj (by simp)⟩

theorem s_ok_snoc (N : ℕ) (gs : List Gate) (g : Gate) (h : s_ok N gs)
    (hop : g.op = GateOp.and ∨ g.op = GateOp.or) (hlen : g.inputs.length ≤ 2)
    (hin : ∀ i ∈ g.inputs, i < N + gs.length) : s_ok N (gs ++ [g]) := by
  refine ⟨?_, ?_⟩
  · intro g' hg'
    rcases List.mem_append.mp hg' with h1 | h1
    · exact h.1 g' h1
    · rw [List.mem_singleton.mp h1]
      exact ⟨hop, hlen⟩
  · intro j hj i hi
    rw [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < gs.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
        ← List.getD_eq_getElem?_getD] at hi
      exact h.2 j hlt i hi
    · have hj' : j = gs.length := by omega
      subst hj'
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _)] at hi
      simp at hi
      exact hin i hi

theorem s_ok_mono (N : ℕ) (gs : List Gate) (o : ℕ) (h : s_ok N gs) :
    PEqualNP.MetaComplexity.Monotone2 ⟨gs, o⟩ := by
  intro g hg
  obtain ⟨hop, hl⟩ := h.1 g hg
  refine ⟨?_, hl⟩
  rcases hop with h1 | h1
  · rw [h1]
    exact Set.mem_insert _ _
  · rw [h1]
    exact Set.mem_insert_of_mem _ (Set.mem_singleton _)

theorem s_ok_rb (N : ℕ) (gs : List Gate) (o : ℕ) (h : s_ok N gs) :
    PEqualNP.MetaComplexity.NestedCover.ReadsBack N ⟨gs, o⟩ := by
  intro j hj i hi
  exact h.2 j hj i hi

def s_Rz (N : ℕ) (f : List Bool → Bool) : Prop :=
  ∀ gs, s_ok N gs → ∃ ext, s_ok N (gs ++ ext) ∧ ∃ w, w < N + (gs ++ ext).length ∧
    ∀ x : List Bool, x.length = N → (s_wl (gs ++ ext) x).getD w false = f x

theorem s_rz_in (N i : ℕ) (hi : i < N) : s_Rz N (fun x => x.getD i false) := by
  intro gs hgs
  refine ⟨[], by rw [List.append_nil]; exact hgs, i, by omega, ?_⟩
  intro x hx
  rw [List.append_nil]
  exact s_fold_get gs x i (by omega)

theorem s_rz_false (N : ℕ) : s_Rz N (fun _ => false) := by
  intro gs hgs
  refine ⟨[⟨GateOp.or, []⟩], s_ok_snoc N gs _ hgs (Or.inr rfl) (by simp) (by simp),
    N + gs.length, by simp, ?_⟩
  intro x hx
  have h1 := s_wl_snoc gs ⟨GateOp.or, []⟩ x
  rw [hx] at h1
  rw [h1]
  rfl

theorem s_rz_true (N : ℕ) : s_Rz N (fun _ => true) := by
  intro gs hgs
  refine ⟨[⟨GateOp.and, []⟩], s_ok_snoc N gs _ hgs (Or.inl rfl) (by simp) (by simp),
    N + gs.length, by simp, ?_⟩
  intro x hx
  have h1 := s_wl_snoc gs ⟨GateOp.and, []⟩ x
  rw [hx] at h1
  rw [h1]
  rfl

theorem s_rz_bin (N : ℕ) (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or)
    (f g : List Bool → Bool) (hf : s_Rz N f) (hg : s_Rz N g) :
    s_Rz N (fun x => op.eval [f x, g x]) := by
  intro gs hgs
  obtain ⟨e1, ok1, w1, hw1, v1⟩ := hf gs hgs
  obtain ⟨e2, ok2, w2, hw2, v2⟩ := hg (gs ++ e1) ok1
  have hl : (gs ++ e1 ++ e2).length = (gs ++ e1).length + e2.length := List.length_append
  have hassoc : gs ++ (e1 ++ e2 ++ [⟨op, [w1, w2]⟩]) = (gs ++ e1 ++ e2) ++ [⟨op, [w1, w2]⟩] := by
    simp [List.append_assoc]
  refine ⟨e1 ++ e2 ++ [⟨op, [w1, w2]⟩], ?_, N + (gs ++ e1 ++ e2).length, ?_, ?_⟩
  · rw [hassoc]
    refine s_ok_snoc N _ _ ok2 hop (by simp) ?_
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · omega
    · exact hw2
  · rw [hassoc]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · intro x hx
    rw [hassoc]
    have hv := s_wl_snoc (gs ++ e1 ++ e2) ⟨op, [w1, w2]⟩ x
    rw [hx] at hv
    rw [hv]
    have a1 : (s_wl (gs ++ e1 ++ e2) x).getD w1 false = f x := by
      rw [s_wl_stable (gs ++ e1) e2 x w1 (by rw [hx]; exact hw1)]
      exact v1 x hx
    have a2 : (s_wl (gs ++ e1 ++ e2) x).getD w2 false = g x := v2 x hx
    show op.eval [(s_wl (gs ++ e1 ++ e2) x).getD w1 false, (s_wl (gs ++ e1 ++ e2) x).getD w2 false] = _
    rw [a1, a2]

theorem s_rz_and (N : ℕ) (f g : List Bool → Bool) (hf : s_Rz N f) (hg : s_Rz N g) :
    s_Rz N (fun x => f x && g x) := by
  have h1 := s_rz_bin N GateOp.and (Or.inl rfl) f g hf hg
  have e : (fun x => GateOp.and.eval [f x, g x]) = fun x => f x && g x := by
    funext x
    simp [GateOp.eval]
  rw [e] at h1
  exact h1

theorem s_rz_or (N : ℕ) (f g : List Bool → Bool) (hf : s_Rz N f) (hg : s_Rz N g) :
    s_Rz N (fun x => f x || g x) := by
  have h1 := s_rz_bin N GateOp.or (Or.inr rfl) f g hf hg
  have e : (fun x => GateOp.or.eval [f x, g x]) = fun x => f x || g x := by
    funext x
    simp [GateOp.eval]
  rw [e] at h1
  exact h1

theorem s_rz_gate (N : ℕ) (c : Bool) (f : List Bool → Bool) (hf : s_Rz N f) :
    s_Rz N (fun x => c && f x) := by
  cases c
  · exact s_rz_false N
  · exact hf

theorem s_rz_any {κ : Type} (N : ℕ) : ∀ (l : List κ) (f : κ → List Bool → Bool),
    (∀ a ∈ l, s_Rz N (f a)) → s_Rz N (fun x => l.any (fun a => f a x))
  | [], _, _ => s_rz_false N
  | a :: l, f, hf => by
    have h1 := hf a (List.mem_cons.mpr (Or.inl rfl))
    have h2 := s_rz_any N l f (fun a' ha' => hf a' (List.mem_cons_of_mem _ ha'))
    exact s_rz_or N _ _ h1 h2

theorem s_rz_all {κ : Type} (N : ℕ) : ∀ (l : List κ) (f : κ → List Bool → Bool),
    (∀ a ∈ l, s_Rz N (f a)) → s_Rz N (fun x => l.all (fun a => f a x))
  | [], _, _ => s_rz_true N
  | a :: l, f, hf => by
    have h1 := hf a (List.mem_cons.mpr (Or.inl rfl))
    have h2 := s_rz_all N l f (fun a' ha' => hf a' (List.mem_cons_of_mem _ ha'))
    exact s_rz_and N _ _ h1 h2

theorem s_multi (N b : ℕ) (fs : Fin b → List Bool → Bool) (hfs : ∀ h, s_Rz N (fs h)) :
    ∀ k, k ≤ b → ∀ gs, s_ok N gs → ∃ ext, s_ok N (gs ++ ext) ∧ ∃ tap : ℕ → ℕ,
      ∀ h : Fin b, h.val < k → tap h.val < N + (gs ++ ext).length ∧
        ∀ x : List Bool, x.length = N → (s_wl (gs ++ ext) x).getD (tap h.val) false = fs h x := by
  intro k
  induction k with
  | zero =>
    intro _ gs hgs
    exact ⟨[], by rw [List.append_nil]; exact hgs, fun _ => 0,
      fun h hh => absurd hh (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro hk gs hgs
    obtain ⟨e1, ok1, tap1, ht1⟩ := ih (Nat.le_of_succ_le hk) gs hgs
    obtain ⟨e2, ok2, w, hw, hv⟩ := hfs ⟨k, hk⟩ (gs ++ e1) ok1
    have hassoc : gs ++ (e1 ++ e2) = gs ++ e1 ++ e2 := (List.append_assoc gs e1 e2).symm
    refine ⟨e1 ++ e2, by rw [hassoc]; exact ok2, fun t => if t = k then w else tap1 t, ?_⟩
    intro h hh
    rw [hassoc]
    by_cases hk' : h.val = k
    · have hheq : h = ⟨k, hk⟩ := Fin.ext hk'
      subst hheq
      dsimp only
      rw [if_pos rfl]
      exact ⟨hw, hv⟩
    · have hlt : h.val < k := by omega
      obtain ⟨b1, b2⟩ := ht1 h hlt
      dsimp only
      rw [if_neg hk']
      refine ⟨by rw [List.length_append]; omega, ?_⟩
      intro x hx
      rw [s_wl_stable (gs ++ e1) e2 x _ (by rw [hx]; exact b1)]
      exact b2 x hx

theorem s_get_o {n : ℕ} (f : Fin n → Bool) (k : Fin n) : (List.ofFn f).getD k.val false = f k := by
  rw [List.getD_eq_getElem?_getD]
  simp

theorem s_get_l {n : ℕ} (f : Fin n → Bool) (l : List Bool) (k : Fin n) :
    (List.ofFn f ++ l).getD k.val false = f k := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp)]
  simp

theorem s_get_r {n : ℕ} (f : Fin n → Bool) (l : List Bool) (w : ℕ) :
    (List.ofFn f ++ l).getD (n + w) false = l.getD w false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp),
    List.getD_eq_getElem?_getD]
  simp

theorem s_get_rr {n : ℕ} (f g : Fin n → Bool) (k : Fin n) :
    (List.ofFn f ++ List.ofFn g).getD (n + k.val) false = g k := by
  rw [s_get_r, s_get_o]

theorem s_get3 {n b : ℕ} (f g : Fin n → Bool) (z : Fin b → Bool) (k : Fin n) :
    ((List.ofFn f ++ List.ofFn g) ++ List.ofFn z).getD k.val false = f k := by
  rw [List.append_assoc, s_get_l]

theorem s_get4 {n b : ℕ} (f g : Fin n → Bool) (z : Fin b → Bool) (k : Fin b) :
    ((List.ofFn f ++ List.ofFn g) ++ List.ofFn z).getD (n + n + k.val) false = z k := by
  rw [List.append_assoc, Nat.add_assoc, s_get_r, s_get_r, s_get_o]

theorem s_H (n b : ℕ) (P : Fin b → Fin n → Bool) (Q : Fin n → Fin n → Bool) :
    ∃ (H : Circuit) (tap : Fin b → ℕ), PEqualNP.MetaComplexity.Monotone2 H ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (n + n) H ∧ (∀ h, tap h < n + n + H.size) ∧
      ∀ (ρ γ : Fin n → Bool) (h : Fin b),
        ((H.wires (List.ofFn ρ ++ List.ofFn γ)).getD (tap h) false = true ↔
          ((∃ j', P h j' = true ∧ γ j' = true) ∨
            ∃ i' j', Q i' j' = true ∧ ρ i' = true ∧ γ j' = true)) := by
  have hrz : ∀ h : Fin b, s_Rz (n + n) (fun x =>
      (List.finRange n).any (fun j' => P h j' && x.getD (n + j'.val) false) ||
      (List.finRange n).any (fun i' => (List.finRange n).any (fun j' =>
        Q i' j' && (x.getD i'.val false && x.getD (n + j'.val) false)))) := by
    intro h
    apply s_rz_or
    · apply s_rz_any
      intro j' _
      exact s_rz_gate _ _ _ (s_rz_in _ _ (by have h1 := j'.isLt; omega))
    · apply s_rz_any
      intro i' _
      apply s_rz_any
      intro j' _
      exact s_rz_gate _ _ _ (s_rz_and _ _ _ (s_rz_in _ _ (by have h1 := i'.isLt; omega))
        (s_rz_in _ _ (by have h1 := j'.isLt; omega)))
  obtain ⟨ext, ok, tap, ht⟩ := s_multi (n + n) b _ hrz b le_rfl [] (s_ok_nil _)
  simp only [List.nil_append] at ok ht
  refine ⟨⟨ext, 0⟩, fun h => tap h.val, s_ok_mono _ _ _ ok, s_ok_rb _ _ _ ok,
    fun h => (ht h h.isLt).1, ?_⟩
  intro ρ γ h
  have hv := (ht h h.isLt).2 (List.ofFn ρ ++ List.ofFn γ) (by simp)
  show (s_wl ext (List.ofFn ρ ++ List.ofFn γ)).getD (tap h.val) false = true ↔ _
  rw [hv]
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, List.mem_finRange, true_and,
    s_get_l, s_get_rr, iff_self]

theorem s_M (n b : ℕ) (T : Fin n → List (List (Fin b))) :
    ∃ M : Circuit, PEqualNP.MetaComplexity.Monotone2 M ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (n + n + b) M ∧
      M.output < n + n + b + M.size ∧
      ∀ (ι zeros : Fin n → Bool) (ζ : Fin b → Bool),
        (M.eval ((List.ofFn ι ++ List.ofFn zeros) ++ List.ofFn ζ) = true ↔
          ∃ i', ι i' = true ∧ ∃ t ∈ T i', ∀ h ∈ t, ζ h = true) := by
  have hrz : s_Rz (n + n + b) (fun x => (List.finRange n).any (fun i' =>
      x.getD i'.val false &&
        (T i').any (fun t => t.all (fun h => x.getD (n + n + h.val) false)))) := by
    apply s_rz_any
    intro i' _
    apply s_rz_and
    · exact s_rz_in _ _ (by have h1 := i'.isLt; omega)
    · apply s_rz_any
      intro t _
      apply s_rz_all
      intro h _
      exact s_rz_in _ _ (by have h1 := h.isLt; omega)
  obtain ⟨ext, ok, w, hw, hv⟩ := hrz [] (s_ok_nil _)
  simp only [List.nil_append] at ok hw hv
  refine ⟨⟨ext, w⟩, s_ok_mono _ _ _ ok, s_ok_rb _ _ _ ok, hw, ?_⟩
  intro ι zeros ζ
  have h1 := hv ((List.ofFn ι ++ List.ofFn zeros) ++ List.ofFn ζ)
    (by rw [List.length_append, List.length_append, List.length_ofFn, List.length_ofFn,
      List.length_ofFn])
  show (s_wl ext ((List.ofFn ι ++ List.ofFn zeros) ++ List.ofFn ζ)).getD w false = true ↔ _
  rw [h1]
  simp only [List.any_eq_true, List.all_eq_true, Bool.and_eq_true, List.mem_finRange, true_and,
    s_get3, s_get4, iff_self]

theorem s_filter_mem {α : Type} [Fintype α] (p : α → Prop) (inst : DecidablePred p) (a : α)
    (h : a ∈ @Finset.filter α p inst Finset.univ) : p a :=
  (Finset.mem_filter.mp h).2

theorem s_mem_filter {α : Type} [Fintype α] (p : α → Prop) (inst : DecidablePred p) (a : α) :
    a ∈ @Finset.filter α p inst Finset.univ ↔ p a := by
  simp

theorem s_dec (p : Prop) (inst : Decidable p) : @decide p inst = true ↔ p := by
  simp

theorem s_bool_decide (bb : Bool) (p : Prop) (inst : Decidable p) (h : bb = true ↔ p) :
    bb = @decide p inst := by
  by_cases hp : p
  · rw [h.mpr hp]
    exact (decide_eq_true hp).symm
  · have h1 : bb = false := by
      cases hb : bb
      · rfl
      · exact absurd (h.mp hb) hp
    rw [h1]
    exact (decide_eq_false hp).symm

theorem b_dec_false (p : Prop) (inst : Decidable p) (h : ¬ p) : @decide p inst = false := by
  simp [h]

theorem b_mem_compl {α : Type} [Fintype α] (inst : DecidableEq α) (T : Finset α) (a : α) :
    a ∈ Finset.univ \ T ↔ a ∉ T := by
  simp

theorem b_sd1 {α : Type} [Fintype α] (p : α → Prop) (inst : DecidablePred p)
    (inst2 : DecidableEq α) (z : Finset α)
    (hz : z ⊆ @Finset.filter α p inst Finset.univ)
    (hzc : (@Finset.filter α p inst Finset.univ \ z).card ≤ 0) : ∀ h, h ∈ z ↔ p h := by
  intro h
  constructor
  · intro hh
    exact (Finset.mem_filter.mp (hz hh)).2
  · intro hp
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hzc
    exact hzc (Finset.mem_filter.mpr ⟨Finset.mem_univ h, hp⟩)

theorem b_apply {α : Type} [Fintype α] (p : α → Prop) (inst : DecidablePred p)
    (inst2 : DecidableEq α) (z : Finset α) (R : Prop)
    (hc : z ⊆ @Finset.filter α p inst Finset.univ →
      (@Finset.filter α p inst Finset.univ \ z).card ≤ 0 → R)
    (hz : ∀ h, h ∈ z ↔ p h) : R := by
  apply hc
  · intro h hh
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ h, (hz h).mp hh⟩
  · rw [Nat.le_zero, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
    intro h hh
    exact (hz h).mpr (Finset.mem_filter.mp hh).2

theorem b_transfer (M : Circuit) (l1 l1' l2 l2' l3 l3' : List Bool) (c : Bool)
    (h1 : l1' = l1) (h2 : l2' = l2) (h3 : l3' = l3)
    (key : M.eval ((l1 ++ l2) ++ l3) = c) : M.eval ((l1' ++ l2') ++ l3') = c := by
  rw [h1, h2, h3]
  exact key

theorem b_wires_congr (H : Circuit) (l1 l1' l2 l2' : List Bool) (h1 : l1' = l1) (h2 : l2' = l2)
    (w : ℕ) (c : Bool) :
    ((H.wires (l1 ++ l2)).getD w false = c ↔ (H.wires (l1' ++ l2')).getD w false = c) := by
  rw [h1, h2]

def b_hi {N b : ℕ} (H : Circuit) (tap : Fin b → ℕ) (ρ : Fin N → Bool) (j : Fin N) :
    Finset (Fin b) :=
  Finset.univ.filter (fun h : Fin b =>
    (H.wires (List.ofFn ρ ++ List.ofFn (fun j' : Fin N => decide (j = j')))).getD (tap h) false
      = false)

theorem b_mem_hi {N b : ℕ} (H : Circuit) (tap : Fin b → ℕ) (ρ : Fin N → Bool) (j : Fin N)
    (h : Fin b) :
    h ∈ b_hi H tap ρ j ↔
      (H.wires (List.ofFn ρ ++ List.ofFn (fun j' : Fin N => decide (j = j')))).getD (tap h) false
        = false := by
  simp [b_hi]

theorem b_hi_sub {N b : ℕ} (H : Circuit) (hH : PEqualNP.MetaComplexity.Monotone2 H)
    (tap : Fin b → ℕ) (ρ ρ' : Fin N → Bool) (j : Fin N) (hle : ∀ u, ρ u = true → ρ' u = true) :
    b_hi H tap ρ' j ⊆ b_hi H tap ρ j := by
  intro h hh
  rw [b_mem_hi] at hh ⊢
  by_contra hne
  have ht : (H.wires (List.ofFn ρ ++ List.ofFn (fun j' : Fin N => decide (j = j')))).getD
      (tap h) false = true := by
    simpa using hne
  have h2 := wires_mono H hH _ _ (by simp) (inp_mono ρ ρ' _ hle) (tap h) ht
  rw [hh] at h2
  exact absurd h2 (by simp)

def b_Mz {N b : ℕ} (M : Circuit) (i : Fin N) (z : Finset (Fin b)) : Bool :=
  M.eval ((List.ofFn (fun i' : Fin N => decide (i = i')) ++ List.ofFn (fun _ : Fin N => false)) ++
    List.ofFn (fun h : Fin b => decide (h ∈ z)))

theorem b_Mz_mono {N b : ℕ} (M : Circuit) (hM : PEqualNP.MetaComplexity.Monotone2 M) (i : Fin N)
    (z z' : Finset (Fin b)) (hzz : z ⊆ z') (h1 : b_Mz M i z = true) : b_Mz M i z' = true := by
  have hm := suf_mono
    (List.ofFn (fun i' : Fin N => decide (i = i')) ++ List.ofFn (fun _ : Fin N => false))
    (fun h : Fin b => decide (h ∈ z)) (fun h : Fin b => decide (h ∈ z'))
    (fun u hu => by
      simp only [decide_eq_true_eq] at hu ⊢
      exact hzz hu)
  exact eval_mono M hM _ _ (by simp) hm h1

theorem b_fwd (N b : ℕ) (T : Finset (Fin N)) (a : Fin N → Fin N → Prop) (j0 : Fin N)
    (h0 : ∀ i, ¬ a i j0) (H M : Circuit) (tap : Fin b → ℕ)
    (hH : PEqualNP.MetaComplexity.Monotone2 H) (hM : PEqualNP.MetaComplexity.Monotone2 M)
    (hmain : ∀ (i j : Fin N) (ρ γ ι zeros : Fin N → Bool) (ζ : Fin b → Bool)
      (z : Finset (Fin b)),
      (∀ i', ρ i' = true ↔ (i = i' ∧ i' ∉ T)) →
      (∀ j', γ j' = true ↔ j = j') → (∀ i', ι i' = true ↔ i = i') →
      (∀ j', zeros j' = false) →
      (∀ h, ζ h = true ↔ h ∈ z) →
      (∀ h, h ∈ z ↔ (H.wires (List.ofFn ρ ++ List.ofFn γ)).getD (tap h) false = false) →
      (M.eval ((List.ofFn ι ++ List.ofFn zeros) ++ List.ofFn ζ) = true ↔ a i j)) :
    Enc N b T a := by
  classical
  have key : ∀ (i j : Fin N) (ρ : Fin N → Bool), (∀ i', ρ i' = true ↔ (i = i' ∧ i' ∉ T)) →
      (b_Mz M i (b_hi H tap ρ j) = true ↔ a i j) := by
    intro i j ρ hρ
    exact hmain i j ρ (fun j' => decide (j = j')) (fun i' => decide (i = i')) (fun _ => false)
      (fun h => decide (h ∈ b_hi H tap ρ j)) (b_hi H tap ρ j) hρ (fun j' => by simp)
      (fun i' => by simp) (fun _ => rfl) (fun h => by simp) (fun h => b_mem_hi H tap ρ j h)
  have hρT : ∀ i i' : Fin N, decide (i = i' ∧ i' ∉ T) = true ↔ (i = i' ∧ i' ∉ T) := by
    intro i i'
    simp
  have hρeq : ∀ i ∈ T, (fun i' : Fin N => decide (i = i' ∧ i' ∉ T)) = fun _ => false := by
    intro i hi
    funext i'
    rw [decide_eq_false_iff_not]
    rintro ⟨h1, h2⟩
    rw [← h1] at h2
    exact h2 hi
  refine ⟨fun j => b_hi H tap (fun _ => false) j, ?_, ?_⟩
  · intro i hiT j j' haj hnaj' hsub
    have hsub' : b_hi H tap (fun _ : Fin N => false) j ⊆ b_hi H tap (fun _ : Fin N => false) j' :=
      hsub
    have k1 := (key i j (fun i' => decide (i = i' ∧ i' ∉ T)) (hρT i)).mpr haj
    rw [hρeq i hiT] at k1
    have k2 := b_Mz_mono M hM i _ _ hsub' k1
    have k3 := (key i j' (fun i' => decide (i = i' ∧ i' ∉ T)) (hρT i)).mp
      (by rw [hρeq i hiT]; exact k2)
    exact hnaj' k3
  · intro i j haj
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hne' : b_hi H tap (fun _ : Fin N => false) j = ∅ := hne
    have k1 := (key i j (fun i' => decide (i = i' ∧ i' ∉ T)) (hρT i)).mpr haj
    have hs := b_hi_sub H hH tap (fun _ : Fin N => false) (fun i' => decide (i = i' ∧ i' ∉ T)) j
      (fun u hu => absurd hu (by simp))
    rw [hne'] at hs
    have k2 := b_Mz_mono M hM i _
      (b_hi H tap (fun i' => decide (i = i' ∧ i' ∉ T)) j0)
      (fun h hh => absurd (hs hh) (Finset.notMem_empty _)) k1
    exact h0 i ((key i j0 (fun i' => decide (i = i' ∧ i' ∉ T)) (hρT i)).mp k2)

theorem b_bwd (N b : ℕ) (T : Finset (Fin N)) (a : Fin N → Fin N → Prop) (hE : Enc N b T a) :
    ∃ (H M : Circuit) (tap : Fin b → ℕ),
      PEqualNP.MetaComplexity.Monotone2 H ∧ PEqualNP.MetaComplexity.Monotone2 M ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (N + N) H ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (N + N + b) M ∧
      (∀ h, tap h < N + N + H.size) ∧ M.output < N + N + b + M.size ∧
      ∀ (i j : Fin N) (ρ γ ι zeros : Fin N → Bool) (ζ : Fin b → Bool) (z : Finset (Fin b)),
        (∀ i', ρ i' = true ↔ (i = i' ∧ i' ∉ T)) →
        (∀ j', γ j' = true ↔ j = j') → (∀ i', ι i' = true ↔ i = i') →
        (∀ j', zeros j' = false) →
        (∀ h, ζ h = true ↔ h ∈ z) →
        (∀ h, h ∈ z ↔ (H.wires (List.ofFn ρ ++ List.ofFn γ)).getD (tap h) false = false) →
        (M.eval ((List.ofFn ι ++ List.ofFn zeros) ++ List.ofFn ζ) = true ↔ a i j) := by
  classical
  obtain ⟨hc, hE1, hE2⟩ := hE
  have hTl : ∃ Tl : Fin N → List (List (Fin b)),
      (∀ i' ∈ T, ∀ t, t ∈ Tl i' ↔ ∃ j'', a i' j'' ∧ t = (hc j'').toList) ∧
      (∀ i', i' ∉ T → ∀ t, t ∈ Tl i' ↔ ∃ h : Fin b, t = [h]) := by
    refine ⟨fun i' => if i' ∈ T then
      ((List.finRange N).filter (fun j => decide (a i' j))).map (fun j => (hc j).toList)
      else (List.finRange b).map (fun h => [h]), ?_, ?_⟩
    · intro i' hi' t
      simp only [if_pos hi', List.mem_map, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq]
      constructor
      · rintro ⟨j'', hj, rfl⟩
        exact ⟨j'', hj, rfl⟩
      · rintro ⟨j'', hj, rfl⟩
        exact ⟨j'', hj, rfl⟩
    · intro i' hi' t
      simp only [if_neg hi', List.mem_map, List.mem_finRange, true_and]
      constructor
      · rintro ⟨h, rfl⟩
        exact ⟨h, rfl⟩
      · rintro ⟨h, rfl⟩
        exact ⟨h, rfl⟩
  obtain ⟨Tl, hTl1, hTl2⟩ := hTl
  obtain ⟨H, tap, hH1, hH2, hH3, hHv⟩ :=
    s_H N b (fun h j' => decide (h ∉ hc j')) (fun i' j' => decide (¬ a i' j'))
  obtain ⟨M, hM1, hM2, hM3, hMv⟩ := s_M N b Tl
  refine ⟨H, M, tap, hH1, hM1, hH2, hM2, hH3, hM3, ?_⟩
  intro i j ρ γ ι zeros ζ z hρ hγ hι hzeros hζ hz
  have htap : ∀ h, ((H.wires (List.ofFn ρ ++ List.ofFn γ)).getD (tap h) false = true ↔
      (h ∉ hc j ∨ (i ∉ T ∧ ¬ a i j))) := by
    intro h
    rw [hHv ρ γ h]
    constructor
    · rintro (⟨j', hP, hg⟩ | ⟨i', j', hQ, hr, hg⟩)
      · have e1 := (hγ j').mp hg
        rw [← e1] at hP
        left
        simpa using hP
      · have e1 := (hγ j').mp hg
        have e2 := (hρ i').mp hr
        rw [← e1, ← e2.1] at hQ
        right
        refine ⟨?_, by simpa using hQ⟩
        rw [e2.1]
        exact e2.2
    · rintro (h1 | ⟨h1, h2⟩)
      · left
        exact ⟨j, by simpa using h1, (hγ j).mpr rfl⟩
      · right
        exact ⟨i, j, by simpa using h2, (hρ i).mpr ⟨rfl, h1⟩, (hγ j).mpr rfl⟩
  have hzc : ∀ h, h ∈ z ↔ (h ∈ hc j ∧ (i ∈ T ∨ a i j)) := by
    intro h
    rw [hz h, ← Bool.not_eq_true, htap h]
    tauto
  rw [hMv ι zeros ζ]
  constructor
  · rintro ⟨i', hi', t, ht, hall⟩
    have e1 := (hι i').mp hi'
    rw [← e1] at ht
    by_cases hT : i ∈ T
    · obtain ⟨j'', haj'', rfl⟩ := (hTl1 i hT t).mp ht
      by_contra hna
      apply hE1 i hT j'' j haj'' hna
      intro h hh
      have h3 := (hζ h).mp (hall h (Finset.mem_toList.mpr hh))
      exact ((hzc h).mp h3).1
    · obtain ⟨h, rfl⟩ := (hTl2 i hT t).mp ht
      have h3 := (hζ h).mp (hall h (List.mem_singleton.mpr rfl))
      rcases ((hzc h).mp h3).2 with h4 | h4
      · exact absurd h4 hT
      · exact h4
  · intro ha
    refine ⟨i, (hι i).mpr rfl, ?_⟩
    by_cases hT : i ∈ T
    · refine ⟨(hc j).toList, (hTl1 i hT _).mpr ⟨j, ha, rfl⟩, ?_⟩
      intro h hh
      exact (hζ h).mpr ((hzc h).mpr ⟨Finset.mem_toList.mp hh, Or.inl hT⟩)
    · obtain ⟨h, hh⟩ := hE2 i j ha
      refine ⟨[h], (hTl2 i hT _).mpr ⟨h, rfl⟩, ?_⟩
      intro h' hh'
      rw [List.mem_singleton.mp hh']
      exact (hζ h).mpr ((hzc h).mpr ⟨hh, Or.inr ha⟩)

theorem bridge : (
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ (d : ℕ), 1 ≤ d →
    let n := 2^d
    let m := n
    ∀ (v : Fin n ≃ (Fin d → ZMod 2)),
    let A := fun i j : Fin n => decide ((∑ t : Fin d, v i t * v j t) = 1)
    ∀ (T : Finset (Fin n)) (r : ℕ), (∀ i ∈ T, v i ≠ 0) →
      (Finset.univ.image (fun j : Fin n => T.filter (fun i => A i j = true))).card = 2^r →
    let lit := fun (p : ℕ) (i : Fin p) (S : Finset (Fin p)) =>
      List.ofFn fun j : Fin p => decide (i = j ∧ j ∈ S)
    let fits := fun (b : ℕ) =>
      ∃ (H M : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin b → ℕ),
        PEqualNP.MetaComplexity.Monotone2 H ∧ PEqualNP.MetaComplexity.Monotone2 M ∧
        PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m) H ∧
        PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m+b) M ∧
        (∀ h, tap h < n+m+H.size) ∧ M.output < n+m+b+M.size ∧
        ∀ i j, let w := H.wires (lit n i (Finset.univ \ T) ++ lit m j Finset.univ)
               let high := Finset.univ.filter (fun h : Fin b => w.getD (tap h) false = false)
               ∀ z : Finset (Fin b), z ⊆ high → (high \ z).card ≤ 0 →
                 M.eval ((lit n i Finset.univ ++ lit m j (∅ : Finset (Fin m))) ++
                   List.ofFn (fun h : Fin b => decide (h ∈ z))) = A i j
    (∀ b, fits b ↔ Enc n b T (fun i j : Fin n => (∑ t : Fin d, v i t * v j t) = 1))
  ) := by
  intro d hd n m v A T r hT hpat lit fits b
  constructor
  · rintro ⟨H, M, tap, hH, hM, hRH, hRM, htap, hout, hcorr⟩
    refine b_fwd n b T _ (v.symm 0) ?_ H M tap hH hM ?_
    · intro i
      show ¬ ((∑ t : Fin d, v i t * v (v.symm 0) t) = 1)
      rw [v.apply_symm_apply]
      simp
    · intro i j ρ γ ι zeros ζ z hρ hγ hι hzeros hζ hz
      have key : M.eval ((List.ofFn ι ++ List.ofFn zeros) ++ List.ofFn ζ) = A i j := by
        refine b_transfer M _ _ _ _ _ _ _ ?_ ?_ ?_ (b_apply _ _ _ z _ (hcorr i j z) ?_)
        · show List.ofFn ι = List.ofFn _
          congr 1
          funext i'
          exact s_bool_decide _ _ _
            ((hι i').trans ⟨fun h => ⟨h, Finset.mem_univ _⟩, fun h => h.1⟩)
        · show List.ofFn zeros = List.ofFn _
          congr 1
          funext j'
          rw [hzeros j']
          exact (b_dec_false _ _ (fun h => absurd h.2 (Finset.notMem_empty _))).symm
        · congr 1
          funext h
          exact s_bool_decide _ _ _ (hζ h)
        · intro h
          refine (hz h).trans (b_wires_congr H _ _ _ _ ?_ ?_ (tap h) false)
          · show List.ofFn _ = List.ofFn ρ
            congr 1
            funext i'
            exact (s_bool_decide _ _ _
              ((hρ i').trans (and_congr_right fun _ => (b_mem_compl _ T i').symm))).symm
          · show List.ofFn _ = List.ofFn γ
            congr 1
            funext j'
            exact (s_bool_decide _ _ _
              ((hγ j').trans ⟨fun h => ⟨h, Finset.mem_univ _⟩, fun h => h.1⟩)).symm
      rw [key]
      exact s_dec _ _
  · intro hE
    obtain ⟨H, M, tap, hH1, hM1, hH2, hM2, hH3, hM3, hmain⟩ := b_bwd n b T _ hE
    refine ⟨H, M, tap, hH1, hM1, hH2, hM2, hH3, hM3, ?_⟩
    intro i j w high z hz hzc
    refine s_bool_decide _ _ _ ?_
    have hz' := b_sd1 _ _ _ z hz hzc
    refine hmain i j _ _ _ _ _ z ?_ ?_ ?_ ?_ ?_ hz'
    · intro i'
      refine (s_dec _ _).trans ?_
      exact and_congr_right (fun _ => b_mem_compl _ T i')
    · intro j'
      refine (s_dec _ _).trans ?_
      exact ⟨fun h => h.1, fun h => ⟨h, Finset.mem_univ _⟩⟩
    · intro i'
      refine (s_dec _ _).trans ?_
      exact ⟨fun h => h.1, fun h => ⟨h, Finset.mem_univ _⟩⟩
    · intro j'
      exact b_dec_false _ _ (fun h => absurd h.2 (Finset.notMem_empty _))
    · intro h
      exact s_dec _ _

theorem c_z2a : ∀ x y : ZMod 2, (x + y = 1 ↔ ¬(x = 1 ↔ y = 1)) := by decide

theorem c_z2b : ∀ x y : ZMod 2, x ≠ y → ¬(x = 1 ↔ y = 1) := by decide

theorem c_z2c : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide

theorem c_dotr (d : ℕ) (k : Fin d) (y : Fin d → ZMod 2) :
    ∑ t : Fin d, y t * (Pi.single k 1 : Fin d → ZMod 2) t = y k := by
  simp [Pi.single_apply]

theorem c_dotl (d : ℕ) (k : Fin d) (y : Fin d → ZMod 2) :
    ∑ t : Fin d, (Pi.single k 1 : Fin d → ZMod 2) t * y t = y k := by
  simp [Pi.single_apply]

theorem c_pat {N : ℕ} (T : Finset (Fin N)) (p : Fin N → Fin N → Prop)
    (instp : ∀ j, DecidablePred (fun i => p i j)) (inst : DecidableEq (Finset (Fin N))) (k : ℕ)
    (h : (@Finset.image _ _ inst (fun j => @Finset.filter _ (fun i => p i j) (instp j) T)
      Finset.univ).card = k) :
    ∃ (Pt : Fin N → Finset (Fin N)) (L : Finset (Finset (Fin N))),
      (∀ j i, i ∈ Pt j ↔ (i ∈ T ∧ p i j)) ∧ (∀ X, X ∈ L ↔ ∃ j, Pt j = X) ∧ L.card = k := by
  refine ⟨fun j => @Finset.filter _ (fun i => p i j) (instp j) T,
    @Finset.image _ _ inst (fun j => @Finset.filter _ (fun i => p i j) (instp j) T) Finset.univ,
    fun j i => ?_, fun X => ?_, h⟩
  · simp only [Finset.mem_filter]
  · simp only [Finset.mem_image, Finset.mem_univ, true_and]

theorem c_mono {N b : ℕ} (T : Finset (Fin N)) (a : Fin N → Fin N → Prop)
    (Pt : Fin N → Finset (Fin N)) (hPt : ∀ j i, i ∈ Pt j ↔ (i ∈ T ∧ a i j))
    (hc : Fin N → Finset (Fin b))
    (h1 : ∀ i ∈ T, ∀ j j', a i j → ¬ a i j' → ¬ hc j ⊆ hc j')
    (j j' : Fin N) (hsub : hc j ⊆ hc j') : Pt j ⊆ Pt j' := by
  intro i hi
  have hi' := (hPt j i).mp hi
  by_contra hn
  have hna : ¬ a i j' := fun h => hn ((hPt j' i).mpr ⟨hi'.1, h⟩)
  exact h1 i hi'.1 j j' hi'.2 hna hsub

theorem c_phi {N b : ℕ} (T : Finset (Fin N)) (a : Fin N → Fin N → Prop)
    (Pt : Fin N → Finset (Fin N)) (hPt : ∀ j i, i ∈ Pt j ↔ (i ∈ T ∧ a i j))
    (hc : Fin N → Finset (Fin b))
    (h1 : ∀ i ∈ T, ∀ j j', a i j → ¬ a i j' → ¬ hc j ⊆ hc j') :
    ∃ f : Finset (Fin b) → Finset (Fin N), ∀ j, f (hc j) = Pt j := by
  classical
  refine ⟨fun X => if h : ∃ j, hc j = X then Pt (Classical.choose h) else ∅, fun j => ?_⟩
  have hex : ∃ j', hc j' = hc j := ⟨j, rfl⟩
  show (if h : ∃ j', hc j' = hc j then Pt (Classical.choose h) else ∅) = Pt j
  rw [dif_pos hex]
  have hs := Classical.choose_spec hex
  exact Finset.Subset.antisymm (c_mono T a Pt hPt hc h1 _ _ (Finset.subset_of_eq hs))
    (c_mono T a Pt hPt hc h1 _ _ (Finset.subset_of_eq hs.symm))

theorem c_rle {N : ℕ} (T : Finset (Fin N)) (a : Fin N → Fin N → Prop)
    (Pt : Fin N → Finset (Fin N)) (L : Finset (Finset (Fin N))) (r : ℕ)
    (hPt : ∀ j i, i ∈ Pt j ↔ (i ∈ T ∧ a i j)) (hL : ∀ X, X ∈ L ↔ ∃ j, Pt j = X)
    (hLc : L.card = 2 ^ r) : r ≤ T.card := by
  have hsub : L ⊆ T.powerset := by
    intro X hX
    obtain ⟨j, rfl⟩ := (hL X).mp hX
    rw [Finset.mem_powerset]
    intro i hi
    exact ((hPt j i).mp hi).1
  have h2 := Finset.card_le_card hsub
  rw [hLc, Finset.card_powerset] at h2
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h2

theorem c_lower {N b : ℕ} (T : Finset (Fin N)) (a : Fin N → Fin N → Prop)
    (Pt : Fin N → Finset (Fin N)) (L : Finset (Finset (Fin N))) (r : ℕ)
    (hPt : ∀ j i, i ∈ Pt j ↔ (i ∈ T ∧ a i j)) (hL : ∀ X, X ∈ L ↔ ∃ j, Pt j = X)
    (hLc : L.card = 2 ^ r) (hE : Enc N b T a) : r ≤ b := by
  classical
  obtain ⟨hc, h1, _⟩ := hE
  obtain ⟨f, hf⟩ := c_phi T a Pt hPt hc h1
  have hsub : L ⊆ Finset.univ.image f := by
    intro X hX
    obtain ⟨j, rfl⟩ := (hL X).mp hX
    exact Finset.mem_image.mpr ⟨hc j, Finset.mem_univ _, hf j⟩
  have h2 : L.card ≤ 2 ^ b := by
    refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
  rw [hLc] at h2
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h2

theorem c_sd {N : ℕ} (T : Finset (Fin N)) (a : Fin N → Fin N → Prop)
    (Pt : Fin N → Finset (Fin N)) (L : Finset (Finset (Fin N)))
    (hPt : ∀ j i, i ∈ Pt j ↔ (i ∈ T ∧ a i j)) (hL : ∀ X, X ∈ L ↔ ∃ j, Pt j = X)
    (hxor : ∀ j j', ∃ j'', ∀ i, (a i j'' ↔ ¬(a i j ↔ a i j')))
    (X Y : Finset (Fin N)) (hX : X ∈ L) (hY : Y ∈ L) (hYX : Y ⊆ X) : X \ Y ∈ L := by
  classical
  obtain ⟨j, rfl⟩ := (hL X).mp hX
  obtain ⟨j', rfl⟩ := (hL Y).mp hY
  obtain ⟨j'', hj''⟩ := hxor j j'
  refine (hL _).mpr ⟨j'', ?_⟩
  ext i
  have hs : i ∈ T → a i j' → a i j := fun hi ha =>
    ((hPt j i).mp (hYX ((hPt j' i).mpr ⟨hi, ha⟩))).2
  rw [Finset.mem_sdiff, hPt, hPt, hPt, hj'' i]
  tauto

theorem c_un {N : ℕ} (T : Finset (Fin N)) (a : Fin N → Fin N → Prop)
    (Pt : Fin N → Finset (Fin N)) (L : Finset (Finset (Fin N)))
    (hPt : ∀ j i, i ∈ Pt j ↔ (i ∈ T ∧ a i j)) (hL : ∀ X, X ∈ L ↔ ∃ j, Pt j = X)
    (hxor : ∀ j j', ∃ j'', ∀ i, (a i j'' ↔ ¬(a i j ↔ a i j')))
    (X Y : Finset (Fin N)) (hX : X ∈ L) (hY : Y ∈ L) (hXY : Disjoint X Y) : X ∪ Y ∈ L := by
  classical
  obtain ⟨j, rfl⟩ := (hL X).mp hX
  obtain ⟨j', rfl⟩ := (hL Y).mp hY
  obtain ⟨j'', hj''⟩ := hxor j j'
  refine (hL _).mpr ⟨j'', ?_⟩
  ext i
  have hs : i ∈ T → a i j → a i j' → False := fun hi ha ha' =>
    Finset.disjoint_left.mp hXY ((hPt j i).mpr ⟨hi, ha⟩) ((hPt j' i).mpr ⟨hi, ha'⟩)
  rw [Finset.mem_union, hPt, hPt, hPt, hj'' i]
  tauto

theorem c_emb {N : ℕ} (T : Finset (Fin N)) (b : ℕ) (hle : T.card ≤ b) :
    ∃ g : {i // i ∈ T} → Fin b, Function.Injective g ∧ ∀ x, (g x).val < T.card :=
  ⟨fun x => Fin.castLE hle (T.equivFin x),
    (Fin.castLE_injective hle).comp T.equivFin.injective, fun x => (T.equivFin x).isLt⟩

def c_X (r m : ℕ) : Finset (Fin r) := Finset.univ.filter (fun t : Fin r => t.val < m)

theorem c_X_mem (r m : ℕ) (t : Fin r) : t ∈ c_X r m ↔ t.val < m := by
  simp [c_X]

theorem c_exact {d r : ℕ} (T : Finset (Fin (2 ^ d))) (a : Fin (2 ^ d) → Fin (2 ^ d) → Prop)
    (Pt : Fin (2 ^ d) → Finset (Fin (2 ^ d))) (L : Finset (Finset (Fin (2 ^ d))))
    (hPt : ∀ j i, i ∈ Pt j ↔ (i ∈ T ∧ a i j)) (hL : ∀ X, X ∈ L ↔ ∃ j, Pt j = X)
    (hLc : L.card = 2 ^ r) (j0 : Fin (2 ^ d)) (h0 : ∀ i, ¬ a i j0)
    (hxor : ∀ j j', ∃ j'', ∀ i, (a i j'' ↔ ¬(a i j ↔ a i j')))
    (hrow : ∀ i i', i ≠ i' → ∃ j, ¬(a i j ↔ a i' j))
    (hcol : ∀ j j', j ≠ j' → ∃ i, ¬(a i j ↔ a i j'))
    (hnz : ∀ i ∈ T, ∃ j, a i j)
    (hE : Enc (2 ^ d) r T a) : r = d ∧ T.card = r := by
  classical
  obtain ⟨hc, h1, h2⟩ := hE
  obtain ⟨f, hf⟩ := c_phi T a Pt hPt hc h1
  have hsub : L ⊆ Finset.univ.image f := by
    intro X hX
    obtain ⟨j, rfl⟩ := (hL X).mp hX
    exact Finset.mem_image.mpr ⟨hc j, Finset.mem_univ _, hf j⟩
  have hcu : (Finset.univ : Finset (Finset (Fin r))).card = 2 ^ r := by
    rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
  have himg : (Finset.univ.image f).card ≤ 2 ^ r := by
    rw [← hcu]
    exact Finset.card_image_le
  have hLeq : L = Finset.univ.image f :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hLc]; exact himg)
  have hinjOn : Set.InjOn f (Finset.univ : Finset (Finset (Fin r))) := by
    apply Finset.card_image_iff.mp
    rw [← hLeq, hLc, hcu]
  have hinj : ∀ X Y, f X = f Y → X = Y := fun X Y h =>
    hinjOn (Finset.mem_coe.mpr (Finset.mem_univ X)) (Finset.mem_coe.mpr (Finset.mem_univ Y)) h
  have hfL : ∀ X, f X ∈ L := by
    intro X
    rw [hLeq]
    exact Finset.mem_image_of_mem f (Finset.mem_univ X)
  have hsurj : ∀ X : Finset (Fin r), ∃ j, hc j = X ∧ f X = Pt j := by
    intro X
    obtain ⟨j, hj⟩ := (hL _).mp (hfL X)
    have h3 : hc j = X := hinj _ _ ((hf j).trans hj)
    exact ⟨j, h3, hj.symm⟩
  have fmono : ∀ X Y : Finset (Fin r), X ⊆ Y → f X ⊆ f Y := by
    intro X Y hXY
    obtain ⟨j, hj, hfj⟩ := hsurj X
    obtain ⟨j', hj', hfj'⟩ := hsurj Y
    rw [hfj, hfj']
    apply c_mono T a Pt hPt hc h1
    rw [hj, hj']
    exact hXY
  have hfT : ∀ X, f X ⊆ T := by
    intro X x hx
    obtain ⟨j, _, hfj⟩ := hsurj X
    rw [hfj] at hx
    exact ((hPt j x).mp hx).1
  have hP0 : Pt j0 = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    exact h0 x ((hPt j0 x).mp hx).2
  have hf0 : f ∅ = ∅ := by
    apply Finset.subset_empty.mp
    have h3 := fmono ∅ (hc j0) (Finset.empty_subset _)
    rw [hf j0, hP0] at h3
    exact h3
  have h0L : (∅ : Finset (Fin (2 ^ d))) ∈ L := (hL ∅).mpr ⟨j0, hP0⟩
  obtain ⟨E, hEdef⟩ : ∃ E : Fin r → Finset (Fin (2 ^ d)),
      ∀ k, E k = f (c_X r (k.val + 1)) \ f (c_X r k.val) := ⟨_, fun _ => rfl⟩
  have hEmem : ∀ k x, x ∈ E k ↔ (x ∈ f (c_X r (k.val + 1)) ∧ x ∉ f (c_X r k.val)) := by
    intro k x
    rw [hEdef, Finset.mem_sdiff]
  have hXsub : ∀ m m', m ≤ m' → c_X r m ⊆ c_X r m' := by
    intro m m' hmm t ht
    rw [c_X_mem] at ht ⊢
    omega
  have hEL : ∀ k, E k ∈ L := by
    intro k
    rw [hEdef]
    exact c_sd T a Pt L hPt hL hxor _ _ (hfL _) (hfL _) (fmono _ _ (hXsub _ _ (Nat.le_succ _)))
  have hEne : ∀ k, (E k).Nonempty := by
    intro k
    rw [Finset.nonempty_iff_ne_empty]
    intro hem
    rw [hEdef, Finset.sdiff_eq_empty_iff_subset] at hem
    have heq : f (c_X r (k.val + 1)) = f (c_X r k.val) :=
      Finset.Subset.antisymm hem (fmono _ _ (hXsub _ _ (Nat.le_succ _)))
    have h3 := hinj _ _ heq
    have h4 : k ∈ c_X r (k.val + 1) := (c_X_mem r _ k).mpr (Nat.lt_succ_self _)
    rw [h3, c_X_mem] at h4
    omega
  have hElt : ∀ k k' : Fin r, k.val < k'.val → ∀ x, x ∈ E k → x ∈ E k' → False := by
    intro k k' hkk x hx hx'
    have h3 := ((hEmem k x).mp hx).1
    have h4 := ((hEmem k' x).mp hx').2
    exact h4 (fmono _ _ (hXsub _ _ (Nat.succ_le_of_lt hkk)) h3)
  have hEdj : ∀ k k' : Fin r, k ≠ k' → ∀ x, x ∈ E k → x ∈ E k' → False := by
    intro k k' hne x hx hx'
    rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
    · exact hElt k k' h x hx hx'
    · exact hElt k' k h x hx' hx
  have hPL : ∀ K : Finset (Fin r), K.biUnion E ∈ L := by
    intro K
    refine Finset.induction_on K ?_ ?_
    · rw [Finset.biUnion_empty]
      exact h0L
    · intro k K hk ih
      rw [Finset.biUnion_insert]
      refine c_un T a Pt L hPt hL hxor _ _ (hEL k) ih ?_
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨k', hk', hxk'⟩ := Finset.mem_biUnion.mp hx'
      exact hEdj k k' (fun h => hk (by rw [h]; exact hk')) x hx hxk'
  have hPmem : ∀ (K : Finset (Fin r)) (k : Fin r) (x : Fin (2 ^ d)), x ∈ E k →
      (x ∈ K.biUnion E ↔ k ∈ K) := by
    intro K k x hx
    constructor
    · intro h
      obtain ⟨k', hk', hxk'⟩ := Finset.mem_biUnion.mp h
      by_contra hk
      exact hEdj k k' (fun h' => hk (by rw [h']; exact hk')) x hx hxk'
    · intro hk
      exact Finset.mem_biUnion.mpr ⟨k, hk, hx⟩
  have hPinj : Function.Injective (fun K : Finset (Fin r) => K.biUnion E) := by
    intro K K' hKK
    have hKK' : K.biUnion E = K'.biUnion E := hKK
    ext k
    obtain ⟨x, hx⟩ := hEne k
    rw [← hPmem K k x hx, ← hPmem K' k x hx, hKK']
  have hPeq : Finset.univ.image (fun K : Finset (Fin r) => K.biUnion E) = L := by
    apply Finset.eq_of_subset_of_card_le
    · intro Y hY
      obtain ⟨K, _, rfl⟩ := Finset.mem_image.mp hY
      exact hPL K
    · rw [Finset.card_image_of_injective _ hPinj, hcu, hLc]
  have hPsurj : ∀ j, ∃ K : Finset (Fin r), K.biUnion E = Pt j := by
    intro j
    have h3 : Pt j ∈ L := (hL _).mpr ⟨j, rfl⟩
    rw [← hPeq] at h3
    obtain ⟨K, _, hK⟩ := Finset.mem_image.mp h3
    exact ⟨K, hK⟩
  have hE1 : ∀ k, (E k).card ≤ 1 := by
    intro k
    rw [Finset.card_le_one]
    intro x hx y hy
    by_contra hne
    obtain ⟨j, hj⟩ := hrow x y hne
    obtain ⟨K, hK⟩ := hPsurj j
    have hxT : x ∈ T := hfT _ ((hEmem k x).mp hx).1
    have hyT : y ∈ T := hfT _ ((hEmem k y).mp hy).1
    apply hj
    have e1 : a x j ↔ x ∈ Pt j := ⟨fun h => (hPt j x).mpr ⟨hxT, h⟩, fun h => ((hPt j x).mp h).2⟩
    have e2 : a y j ↔ y ∈ Pt j := ⟨fun h => (hPt j y).mpr ⟨hyT, h⟩, fun h => ((hPt j y).mp h).2⟩
    rw [e1, e2, ← hK, hPmem K k x hx, hPmem K k y hy]
  have htel : ∀ m, m ≤ r → f (c_X r m) ⊆ (c_X r m).biUnion E := by
    intro m
    induction m with
    | zero =>
      intro _
      have h3 : c_X r 0 = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro t ht
        rw [c_X_mem] at ht
        omega
      rw [h3, hf0]
      exact Finset.empty_subset _
    | succ m ih =>
      intro hm x hx
      by_cases hx' : x ∈ f (c_X r m)
      · exact Finset.biUnion_subset_biUnion_of_subset_left E (hXsub m (m + 1) (Nat.le_succ m))
          (ih (Nat.le_of_succ_le hm) hx')
      · have hk : (⟨m, hm⟩ : Fin r) ∈ c_X r (m + 1) := (c_X_mem r _ _).mpr (Nat.lt_succ_self m)
        exact Finset.mem_biUnion.mpr ⟨⟨m, hm⟩, hk, (hEmem ⟨m, hm⟩ x).mpr ⟨hx, hx'⟩⟩
  have hTsub : T ⊆ Finset.univ.biUnion E := by
    intro x hx
    obtain ⟨j, hj⟩ := hnz x hx
    have h3 : x ∈ f (hc j) := by
      rw [hf j]
      exact (hPt j x).mpr ⟨hx, hj⟩
    have h4 := fmono (hc j) (c_X r r) (fun t _ => (c_X_mem r r t).mpr t.isLt) h3
    exact Finset.biUnion_subset_biUnion_of_subset_left E (Finset.subset_univ _)
      (htel r le_rfl h4)
  have hTle : T.card ≤ r := by
    refine (Finset.card_le_card hTsub).trans (Finset.card_biUnion_le.trans ?_)
    refine (Finset.sum_le_sum (fun k _ => hE1 k)).trans ?_
    simp
  have hTge : r ≤ T.card := c_rle T a Pt L r hPt hL hLc
  have hrd : r = d := by
    by_contra hne
    have hni : ¬ Function.Injective Pt := by
      intro hi
      have h3 : L = Finset.univ.image Pt := by
        ext X
        rw [hL, Finset.mem_image]
        simp only [Finset.mem_univ, true_and]
      have h4 := hLc
      rw [h3, Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin] at h4
      exact hne (Nat.pow_right_injective (le_refl 2) h4.symm)
    obtain ⟨j, j', hPP, hjj⟩ := Function.not_injective_iff.mp hni
    obtain ⟨j'', hj''⟩ := hxor j j'
    obtain ⟨i, hi⟩ := hcol j j' hjj
    have ha : a i j'' := (hj'' i).mpr hi
    have hP'' : Pt j'' = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      have hx' := (hPt j'' x).mp hx
      apply (hj'' x).mp hx'.2
      constructor
      · intro h
        have h3 : x ∈ Pt j' := by
          rw [← hPP]
          exact (hPt j x).mpr ⟨hx'.1, h⟩
        exact ((hPt j' x).mp h3).2
      · intro h
        have h3 : x ∈ Pt j := by
          rw [hPP]
          exact (hPt j' x).mpr ⟨hx'.1, h⟩
        exact ((hPt j x).mp h3).2
    have h3 : hc j'' = ∅ := hinj _ _ ((hf j'').trans (hP''.trans hf0.symm))
    have h4 := h2 i j'' ha
    rw [h3] at h4
    exact Finset.not_nonempty_empty h4
  exact ⟨hrd, le_antisymm hTle hTge⟩

theorem c_upper_full {d r : ℕ} (T : Finset (Fin (2 ^ d))) (a : Fin (2 ^ d) → Fin (2 ^ d) → Prop)
    (Pt : Fin (2 ^ d) → Finset (Fin (2 ^ d))) (L : Finset (Finset (Fin (2 ^ d))))
    (hPt : ∀ j i, i ∈ Pt j ↔ (i ∈ T ∧ a i j)) (hL : ∀ X, X ∈ L ↔ ∃ j, Pt j = X)
    (hLc : L.card = 2 ^ r) (j0 : Fin (2 ^ d)) (h0 : ∀ i, ¬ a i j0) (hrd : r = d)
    (b : ℕ) (hb : T.card ≤ b) : Enc (2 ^ d) b T a := by
  classical
  have hinj : Function.Injective Pt := by
    have h3 : L = Finset.univ.image Pt := by
      ext X
      rw [hL, Finset.mem_image]
      simp only [Finset.mem_univ, true_and]
    have h4 : (Finset.univ.image Pt).card = (Finset.univ : Finset (Fin (2 ^ d))).card := by
      rw [← h3, hLc, hrd, Finset.card_univ, Fintype.card_fin]
    have h5 := Finset.card_image_iff.mp h4
    intro x y hxy
    exact h5 (Finset.mem_coe.mpr (Finset.mem_univ x)) (Finset.mem_coe.mpr (Finset.mem_univ y)) hxy
  obtain ⟨g, hg, _⟩ := c_emb T b hb
  refine ⟨fun j => (Finset.univ.filter (fun x : {i // i ∈ T} => a x.val j)).image g, ?_, ?_⟩
  · intro i hi j j' ha hna hsub
    have h3 : g ⟨i, hi⟩ ∈ (Finset.univ.filter (fun x : {i // i ∈ T} => a x.val j)).image g :=
      Finset.mem_image_of_mem g (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
    obtain ⟨x, hx, hgx⟩ := Finset.mem_image.mp (hsub h3)
    have hxi : x = ⟨i, hi⟩ := hg hgx
    rw [hxi] at hx
    exact hna (Finset.mem_filter.mp hx).2
  · intro i j ha
    have hex : ∃ x, x ∈ T ∧ a x j := by
      by_contra hno
      have hPe : Pt j = Pt j0 := by
        ext x
        rw [hPt, hPt]
        constructor
        · intro h
          exact absurd ⟨x, h⟩ hno
        · intro h
          exact absurd h.2 (h0 x)
      have hjj := hinj hPe
      rw [hjj] at ha
      exact h0 i ha
    obtain ⟨x, hx, hax⟩ := hex
    exact ⟨g ⟨x, hx⟩, Finset.mem_image_of_mem g (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hax⟩)⟩

theorem c_upper_plus {N : ℕ} (T : Finset (Fin N)) (a : Fin N → Fin N → Prop)
    (Pt : Fin N → Finset (Fin N)) (L : Finset (Finset (Fin N))) (r : ℕ)
    (hPt : ∀ j i, i ∈ Pt j ↔ (i ∈ T ∧ a i j)) (hL : ∀ X, X ∈ L ↔ ∃ j, Pt j = X)
    (hLc : L.card = 2 ^ r) (j0 : Fin N) (h0 : ∀ i, ¬ a i j0)
    (hxor : ∀ j j', ∃ j'', ∀ i, (a i j'' ↔ ¬(a i j ↔ a i j')))
    (hT : T.card ≤ r + 1) (b : ℕ) (hb : r + 1 ≤ b) : Enc N b T a := by
  classical
  have hTge := c_rle T a Pt L r hPt hL hLc
  by_cases hcase : T.card ≤ r
  · obtain ⟨g, hg, hglt⟩ := c_emb T b (by omega)
    have hstar : T.card < b := by omega
    refine ⟨fun j => insert (⟨T.card, hstar⟩ : Fin b)
      ((Finset.univ.filter (fun x : {i // i ∈ T} => a x.val j)).image g), ?_, ?_⟩
    · intro i hi j j' ha hna hsub
      have h3 : g ⟨i, hi⟩ ∈ insert (⟨T.card, hstar⟩ : Fin b)
          ((Finset.univ.filter (fun x : {i // i ∈ T} => a x.val j)).image g) :=
        Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem g (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩))
      rcases Finset.mem_insert.mp (hsub h3) with h4 | h4
      · have h5 := hglt ⟨i, hi⟩
        rw [h4] at h5
        exact lt_irrefl _ h5
      · obtain ⟨x, hx, hgx⟩ := Finset.mem_image.mp h4
        have hxi : x = ⟨i, hi⟩ := hg hgx
        rw [hxi] at hx
        exact hna (Finset.mem_filter.mp hx).2
    · intro i j _
      exact ⟨_, Finset.mem_insert_self _ _⟩
  · have hTc : T.card = r + 1 := by omega
    have hP0 : Pt j0 = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      exact h0 x ((hPt j0 x).mp hx).2
    have hi0 : ∃ i0 ∈ T, ∀ j, Pt j ≠ {i0} := by
      by_contra hno
      have hall : ∀ i0 ∈ T, ({i0} : Finset (Fin N)) ∈ L := by
        intro i0 hi0
        by_contra hni
        exact hno ⟨i0, hi0, fun j hj => hni ((hL _).mpr ⟨j, hj⟩)⟩
      have hpow : ∀ S : Finset (Fin N), S ⊆ T → S ∈ L := by
        intro S
        refine Finset.induction_on S ?_ ?_
        · intro _
          exact (hL ∅).mpr ⟨j0, hP0⟩
        · intro x S hx ih hsub
          rw [Finset.insert_eq]
          refine c_un T a Pt L hPt hL hxor _ _ (hall x (hsub (Finset.mem_insert_self x S)))
            (ih (fun y hy => hsub (Finset.mem_insert_of_mem hy))) ?_
          rw [Finset.disjoint_singleton_left]
          exact hx
      have h3 : T.powerset ⊆ L := fun S hS => hpow S (Finset.mem_powerset.mp hS)
      have h4 := Finset.card_le_card h3
      rw [Finset.card_powerset, hLc, hTc] at h4
      have h5 : 2 ^ r < 2 ^ (r + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self r)
      omega
    obtain ⟨i0, hi0T, hi0⟩ := hi0
    obtain ⟨g, hg, _⟩ := c_emb T b (by omega)
    obtain ⟨hc, hc1, hc2⟩ : ∃ hc : Fin N → Finset (Fin b),
        (∀ j, (∃ x, x ∈ T ∧ a x j) →
          hc j = (Finset.univ.filter (fun x : {i // i ∈ T} => a x.val j)).image g) ∧
        (∀ j, ¬(∃ x, x ∈ T ∧ a x j) → hc j = {g ⟨i0, hi0T⟩}) :=
      ⟨fun j => if (∃ x, x ∈ T ∧ a x j) then
          (Finset.univ.filter (fun x : {i // i ∈ T} => a x.val j)).image g else {g ⟨i0, hi0T⟩},
        fun j h => if_pos h, fun j h => if_neg h⟩
    refine ⟨hc, ?_, ?_⟩
    · intro i hi j j' ha hna hsub
      rw [hc1 j ⟨i, hi, ha⟩] at hsub
      have h3 : g ⟨i, hi⟩ ∈ (Finset.univ.filter (fun x : {i // i ∈ T} => a x.val j)).image g :=
        Finset.mem_image_of_mem g (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
      by_cases hexj' : ∃ x, x ∈ T ∧ a x j'
      · rw [hc1 j' hexj'] at hsub
        obtain ⟨x, hx, hgx⟩ := Finset.mem_image.mp (hsub h3)
        have hxi : x = ⟨i, hi⟩ := hg hgx
        rw [hxi] at hx
        exact hna (Finset.mem_filter.mp hx).2
      · rw [hc2 j' hexj'] at hsub
        have hall : ∀ x (hx : x ∈ T), a x j → x = i0 := by
          intro x hx hax
          have h4 : g ⟨x, hx⟩ ∈
              (Finset.univ.filter (fun x : {i // i ∈ T} => a x.val j)).image g :=
            Finset.mem_image_of_mem g (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hax⟩)
          have h5 := Finset.mem_singleton.mp (hsub h4)
          exact congrArg Subtype.val (hg h5)
        apply hi0 j
        ext x
        rw [hPt, Finset.mem_singleton]
        constructor
        · intro h
          exact hall x h.1 h.2
        · intro h
          have hii : i = i0 := hall i hi ha
          rw [h, ← hii]
          exact ⟨hi, ha⟩
    · intro i j _
      by_cases hexj : ∃ x, x ∈ T ∧ a x j
      · obtain ⟨x, hx, hax⟩ := hexj
        rw [hc1 j ⟨x, hx, hax⟩]
        exact ⟨g ⟨x, hx⟩,
          Finset.mem_image_of_mem g (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hax⟩)⟩
      · rw [hc2 j hexj]
        exact ⟨_, Finset.mem_singleton_self _⟩

theorem c_core (d r : ℕ) (v : Fin (2 ^ d) ≃ (Fin d → ZMod 2)) (T : Finset (Fin (2 ^ d)))
    (hT : ∀ i ∈ T, v i ≠ 0) (Pt : Fin (2 ^ d) → Finset (Fin (2 ^ d)))
    (L : Finset (Finset (Fin (2 ^ d))))
    (hPt : ∀ j i, i ∈ Pt j ↔ (i ∈ T ∧ (∑ t : Fin d, v i t * v j t) = 1))
    (hL : ∀ X, X ∈ L ↔ ∃ j, Pt j = X) (hLc : L.card = 2 ^ r) :
    (Enc (2 ^ d) r T (fun i j => (∑ t : Fin d, v i t * v j t) = 1) → r = d ∧ T.card = r) ∧
    (∀ b, Enc (2 ^ d) b T (fun i j => (∑ t : Fin d, v i t * v j t) = 1) → r ≤ b) ∧
    (r = d → T.card = r → ∀ b, r ≤ b →
      Enc (2 ^ d) b T (fun i j => (∑ t : Fin d, v i t * v j t) = 1)) ∧
    (T.card ≤ r + 1 → ∀ b, r + 1 ≤ b →
      Enc (2 ^ d) b T (fun i j => (∑ t : Fin d, v i t * v j t) = 1)) := by
  have h0 : ∀ i : Fin (2 ^ d), ¬ (∑ t : Fin d, v i t * v (v.symm 0) t) = 1 := by
    intro i
    rw [Equiv.apply_symm_apply]
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    decide
  have hxor : ∀ j j' : Fin (2 ^ d), ∃ j'' : Fin (2 ^ d), ∀ i : Fin (2 ^ d),
      ((∑ t : Fin d, v i t * v j'' t) = 1 ↔
        ¬((∑ t : Fin d, v i t * v j t) = 1 ↔ (∑ t : Fin d, v i t * v j' t) = 1)) := by
    intro j j'
    refine ⟨v.symm (v j + v j'), fun i => ?_⟩
    rw [Equiv.apply_symm_apply]
    have h3 : (∑ t : Fin d, v i t * (v j + v j') t) =
        (∑ t : Fin d, v i t * v j t) + (∑ t : Fin d, v i t * v j' t) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [Pi.add_apply, mul_add]
    rw [h3]
    exact c_z2a _ _
  have hrow : ∀ i i' : Fin (2 ^ d), i ≠ i' → ∃ j : Fin (2 ^ d),
      ¬((∑ t : Fin d, v i t * v j t) = 1 ↔ (∑ t : Fin d, v i' t * v j t) = 1) := by
    intro i i' hne
    have hv : v i ≠ v i' := fun h => hne (v.injective h)
    obtain ⟨t, ht⟩ : ∃ t, v i t ≠ v i' t := by
      by_contra hno
      apply hv
      funext t
      by_contra h
      exact hno ⟨t, h⟩
    refine ⟨v.symm (Pi.single t 1), ?_⟩
    rw [Equiv.apply_symm_apply, c_dotr, c_dotr]
    exact c_z2b _ _ ht
  have hcol : ∀ j j' : Fin (2 ^ d), j ≠ j' → ∃ i : Fin (2 ^ d),
      ¬((∑ t : Fin d, v i t * v j t) = 1 ↔ (∑ t : Fin d, v i t * v j' t) = 1) := by
    intro j j' hne
    have hv : v j ≠ v j' := fun h => hne (v.injective h)
    obtain ⟨t, ht⟩ : ∃ t, v j t ≠ v j' t := by
      by_contra hno
      apply hv
      funext t
      by_contra h
      exact hno ⟨t, h⟩
    refine ⟨v.symm (Pi.single t 1), ?_⟩
    rw [Equiv.apply_symm_apply, c_dotl, c_dotl]
    exact c_z2b _ _ ht
  have hnz : ∀ i ∈ T, ∃ j : Fin (2 ^ d), (∑ t : Fin d, v i t * v j t) = 1 := by
    intro i hi
    obtain ⟨t, ht⟩ : ∃ t, v i t ≠ 0 := by
      by_contra hno
      apply hT i hi
      funext t
      by_contra h
      exact hno ⟨t, h⟩
    refine ⟨v.symm (Pi.single t 1), ?_⟩
    rw [Equiv.apply_symm_apply, c_dotr]
    exact c_z2c _ ht
  refine ⟨fun hE => c_exact T _ Pt L hPt hL hLc (v.symm 0) h0 hxor hrow hcol hnz hE,
    fun b hE => c_lower T _ Pt L r hPt hL hLc hE,
    fun hrd hTr b hb => c_upper_full T _ Pt L hPt hL hLc (v.symm 0) h0 hrd b (by omega),
    fun hT' b hb => c_upper_plus T _ Pt L r hPt hL hLc (v.symm 0) h0 hxor hT' b hb⟩

theorem comb : (
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ (d : ℕ), 1 ≤ d →
    let n := 2^d
    let m := n
    ∀ (v : Fin n ≃ (Fin d → ZMod 2)),
    let A := fun i j : Fin n => decide ((∑ t : Fin d, v i t * v j t) = 1)
    ∀ (T : Finset (Fin n)) (r : ℕ), (∀ i ∈ T, v i ≠ 0) →
      (Finset.univ.image (fun j : Fin n => T.filter (fun i => A i j = true))).card = 2^r →
    let lit := fun (p : ℕ) (i : Fin p) (S : Finset (Fin p)) =>
      List.ofFn fun j : Fin p => decide (i = j ∧ j ∈ S)
    let fits := fun (b : ℕ) =>
      ∃ (H M : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin b → ℕ),
        PEqualNP.MetaComplexity.Monotone2 H ∧ PEqualNP.MetaComplexity.Monotone2 M ∧
        PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m) H ∧
        PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m+b) M ∧
        (∀ h, tap h < n+m+H.size) ∧ M.output < n+m+b+M.size ∧
        ∀ i j, let w := H.wires (lit n i (Finset.univ \ T) ++ lit m j Finset.univ)
               let high := Finset.univ.filter (fun h : Fin b => w.getD (tap h) false = false)
               ∀ z : Finset (Fin b), z ⊆ high → (high \ z).card ≤ 0 →
                 M.eval ((lit n i Finset.univ ++ lit m j (∅ : Finset (Fin m))) ++
                   List.ofFn (fun h : Fin b => decide (h ∈ z))) = A i j
    ((Enc n r T (fun i j : Fin n => (∑ t : Fin d, v i t * v j t) = 1) ↔ r = d ∧ T.card = r) ∧
      (T.card ≤ r+1 → ∀ b, Enc n b T (fun i j : Fin n => (∑ t : Fin d, v i t * v j t) = 1) ↔ (if r = d ∧ T.card = r then r else r+1) ≤ b))
  ) := by
  intro d hd n m v A T r hT hpat lit _
  obtain ⟨Pt, L, hPt, hL, hLc⟩ := c_pat T (fun i j => A i j = true) _ _ (2 ^ r) hpat
  have hPt' : ∀ j i, i ∈ Pt j ↔ (i ∈ T ∧ (∑ t : Fin d, v i t * v j t) = 1) := by
    intro j i
    rw [hPt]
    simp only [A, decide_eq_true_eq]
  obtain ⟨k1, k2, k3, k4⟩ := c_core d r v T hT Pt L hPt' hL hLc
  refine ⟨⟨k1, fun h => k3 h.1 h.2 r le_rfl⟩, fun hT' b => ?_⟩
  by_cases hcnd : r = d ∧ T.card = r
  · rw [if_pos hcnd]
    exact ⟨k2 b, fun h => k3 hcnd.1 hcnd.2 b h⟩
  · rw [if_neg hcnd]
    refine ⟨fun h => ?_, fun h => k4 hT' b h⟩
    have h1 := k2 b h
    rcases Nat.lt_or_ge r b with h2 | h2
    · exact h2
    · have hbr : b = r := le_antisymm h2 h1
      rw [hbr] at h
      exact absurd (k1 h) hcnd

end PEqualNP.Outside.L_lib_2403

theorem PEqualNP.Outside.L_lib_2403 : (
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ (d : ℕ), 1 ≤ d →
    let n := 2^d
    let m := n
    ∀ (v : Fin n ≃ (Fin d → ZMod 2)),
    let A := fun i j : Fin n => decide ((∑ t : Fin d, v i t * v j t) = 1)
    ∀ (T : Finset (Fin n)) (r : ℕ), (∀ i ∈ T, v i ≠ 0) →
      (Finset.univ.image (fun j : Fin n => T.filter (fun i => A i j = true))).card = 2^r →
    let lit := fun (p : ℕ) (i : Fin p) (S : Finset (Fin p)) =>
      List.ofFn fun j : Fin p => decide (i = j ∧ j ∈ S)
    let fits := fun (b : ℕ) =>
      ∃ (H M : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin b → ℕ),
        PEqualNP.MetaComplexity.Monotone2 H ∧ PEqualNP.MetaComplexity.Monotone2 M ∧
        PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m) H ∧
        PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m+b) M ∧
        (∀ h, tap h < n+m+H.size) ∧ M.output < n+m+b+M.size ∧
        ∀ i j, let w := H.wires (lit n i (Finset.univ \ T) ++ lit m j Finset.univ)
               let high := Finset.univ.filter (fun h : Fin b => w.getD (tap h) false = false)
               ∀ z : Finset (Fin b), z ⊆ high → (high \ z).card ≤ 0 →
                 M.eval ((lit n i Finset.univ ++ lit m j (∅ : Finset (Fin m))) ++
                   List.ofFn (fun h : Fin b => decide (h ∈ z))) = A i j
    (fits r ↔ r = d ∧ T.card = r) ∧
    (T.card ≤ r+1 → ∀ b, fits b ↔ (if r = d ∧ T.card = r then r else r+1) ≤ b)
  ) := by
  intro d hd n m v A T r hT hpat lit fits
  have hb := PEqualNP.Outside.L_lib_2403.bridge d hd v T r hT hpat
  have hc := PEqualNP.Outside.L_lib_2403.comb d hd v T r hT hpat
  exact ⟨(hb r).trans hc.1, fun hT' b => (hb b).trans (hc.2 hT' b)⟩
