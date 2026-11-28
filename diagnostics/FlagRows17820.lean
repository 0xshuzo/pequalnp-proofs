import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_17820.Nested

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.EdgeOwnership

def wf (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wf_cons (g : Gate) (gs : List Gate) (w : List Bool) :
    wf (g :: gs) w = wf gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl

theorem wf_append (pre post : List Gate) (w : List Bool) :
    wf (pre ++ post) w = wf post (wf pre w) := by
  simp [wf, List.foldl_append]

theorem wf_len (gs : List Gate) : ∀ w : List Bool, (wf gs w).length = w.length + gs.length := by
  induction gs with
  | nil => intro w; simp [wf]
  | cons g gs ih =>
    intro w
    have := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    simp only [wf, List.foldl_cons] at this ⊢
    rw [this]; simp; omega

lemma split_gates (gs : List Gate) (j : ℕ) (hj : j < gs.length) :
    ∃ (pre post : List Gate) (gj : Gate),
      gs = pre ++ gj :: post ∧ pre.length = j ∧ gs[j]'hj = gj := by
  refine ⟨gs.take j, gs.drop (j + 1), gs[j]'hj, ?_, by simp; omega, rfl⟩
  rw [List.cons_getElem_drop_succ, List.take_append_drop]

lemma gateAt_eq (C : Circuit) (k : ℕ) (hk : k < C.gates.length) : gateAt C k = C.gates[k] := by
  simp [gateAt, List.getD_eq_getElem?_getD, hk]

theorem legal_of (C : Circuit) (hmono : Monotone2 C) :
    ∀ g ∈ C.gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  obtain ⟨h1, h2⟩ := hmono g hg
  refine ⟨?_, h2⟩
  rcases h1 with h | h
  · exact Or.inl h
  · exact Or.inr h

def sk (N i : ℕ) : ℕ := if i < N then i else i - 1

def rn (N a i : ℕ) : ℕ := if i < N then i else if i = N then a else i - 1

theorem sk_lt (N M i : ℕ) (hN0 : 0 < N) (hM : N ≤ M) (hi : i < M + 1) : sk N i < M := by
  unfold sk
  split_ifs <;> omega

theorem getD_mid (A E : List Bool) (b : Bool) (N : ℕ) (hN : A.length = N) :
    (A ++ b :: E).getD N false = b := by
  subst hN
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl A.length),
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

theorem getD_sk (A E : List Bool) (b : Bool) (N : ℕ) (hN : A.length = N) (i : ℕ) (hi : i ≠ N) :
    (A ++ E).getD (sk N i) false = (A ++ b :: E).getD i false := by
  subst hN
  unfold sk
  by_cases h : i < A.length
  · rw [if_pos h]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  · rw [if_neg h]
    have h1 : A.length ≤ i - 1 := by omega
    have h2 : A.length ≤ i := by omega
    have h3 : i - A.length = (i - 1 - A.length) + 1 := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h1,
      List.getElem?_append_right h2]
    rw [h3, List.getElem?_cons_succ]

theorem getD_rn (A E : List Bool) (b : Bool) (N : ℕ) (hN : A.length = N) (a : ℕ) (ha : a < N)
    (hb : A.getD a false = b) (i : ℕ) :
    (A ++ E).getD (rn N a i) false = (A ++ b :: E).getD i false := by
  by_cases h : i = N
  · have e : rn N a N = a := by
      unfold rn
      rw [if_neg (lt_irrefl _), if_pos rfl]
    have ha' : a < A.length := by omega
    rw [h, getD_mid A E b N hN, e, ← hb]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left ha']
  · have e : rn N a i = sk N i := by
      unfold rn sk
      by_cases h' : i < N
      · rw [if_pos h', if_pos h']
      · rw [if_neg h', if_neg h, if_neg h']
    rw [e]
    exact getD_sk A E b N hN i h

theorem surg (T : Gate → Gate) (A : List Bool) (b : Bool) :
    ∀ (post : List Gate) (E : List Bool),
      (∀ h ∈ post, ∀ E' : List Bool,
        h.op.eval (h.inputs.map fun i => (A ++ b :: E').getD i false)
          = (T h).op.eval ((T h).inputs.map fun i => (A ++ E').getD i false)) →
      ∃ E2 : List Bool, wf post (A ++ b :: E) = A ++ b :: E2 ∧
        wf (post.map T) (A ++ E) = A ++ E2 := by
  intro post
  induction post with
  | nil => intro E _; exact ⟨E, rfl, rfl⟩
  | cons h post ih =>
    intro E hT
    have e := hT h (List.mem_cons.mpr (Or.inl rfl)) E
    obtain ⟨E2, h1, h2⟩ :=
      ih (E ++ [h.op.eval (h.inputs.map fun i => (A ++ b :: E).getD i false)])
        (fun h' hh' E' => hT h' (List.mem_cons.mpr (Or.inr hh')) E')
    refine ⟨E2, ?_, ?_⟩
    · rw [wf_cons, List.append_assoc, List.cons_append]
      exact h1
    · rw [List.map_cons, wf_cons, ← e, List.append_assoc]
      exact h2

theorem ev (pre post : List Gate) (g : Gate) (T : Gate → Gate) (x : List Bool) (b : Bool)
    (hb : g.op.eval (g.inputs.map fun i => (wf pre x).getD i false) = b)
    (hT : ∀ h ∈ post, ∀ E' : List Bool,
        h.op.eval (h.inputs.map fun i => (wf pre x ++ b :: E').getD i false)
          = (T h).op.eval ((T h).inputs.map fun i => (wf pre x ++ E').getD i false)) :
    ∃ E2 : List Bool, wf (pre ++ g :: post) x = wf pre x ++ b :: E2 ∧
      wf (pre ++ post.map T) x = wf pre x ++ E2 := by
  obtain ⟨E2, h1, h2⟩ := surg T (wf pre x) b post [] hT
  rw [List.append_nil] at h2
  refine ⟨E2, ?_, ?_⟩
  · rw [wf_append, wf_cons, hb]
    exact h1
  · rw [wf_append]
    exact h2

def Tc (N a : ℕ) (h : Gate) : Gate := ⟨h.op, h.inputs.map (rn N a)⟩

def Tt (N : ℕ) (h : Gate) : Gate :=
  match h.op with
  | GateOp.and => ⟨GateOp.and, (h.inputs.filter (fun i => decide (i ≠ N))).map (sk N)⟩
  | _ => if N ∈ h.inputs then ⟨GateOp.and, []⟩ else ⟨h.op, h.inputs.map (sk N)⟩

def Tf (N : ℕ) (h : Gate) : Gate :=
  match h.op with
  | GateOp.or => ⟨GateOp.or, (h.inputs.filter (fun i => decide (i ≠ N))).map (sk N)⟩
  | _ => if N ∈ h.inputs then ⟨GateOp.or, []⟩ else ⟨h.op, h.inputs.map (sk N)⟩

theorem Tt_and (N : ℕ) (ins : List ℕ) : Tt N ⟨GateOp.and, ins⟩
    = ⟨GateOp.and, (ins.filter (fun i => decide (i ≠ N))).map (sk N)⟩ := rfl

theorem Tt_or (N : ℕ) (ins : List ℕ) : Tt N ⟨GateOp.or, ins⟩
    = if N ∈ ins then ⟨GateOp.and, []⟩ else ⟨GateOp.or, ins.map (sk N)⟩ := rfl

theorem Tf_or (N : ℕ) (ins : List ℕ) : Tf N ⟨GateOp.or, ins⟩
    = ⟨GateOp.or, (ins.filter (fun i => decide (i ≠ N))).map (sk N)⟩ := rfl

theorem Tf_and (N : ℕ) (ins : List ℕ) : Tf N ⟨GateOp.and, ins⟩
    = if N ∈ ins then ⟨GateOp.or, []⟩ else ⟨GateOp.and, ins.map (sk N)⟩ := rfl

theorem map_sk (A E : List Bool) (b : Bool) (N : ℕ) (hN : A.length = N) (ins : List ℕ)
    (hni : N ∉ ins) :
    (ins.map (sk N)).map (fun i => (A ++ E).getD i false)
      = ins.map (fun i => (A ++ b :: E).getD i false) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro i hi
  exact getD_sk A E b N hN i (fun e => hni (by rw [← e]; exact hi))

theorem all_drop (f : ℕ → Bool) (N : ℕ) (hf : f N = true) : ∀ ins : List ℕ,
    (ins.map f).all id = ((ins.filter (fun i => decide (i ≠ N))).map f).all id := by
  intro ins
  induction ins with
  | nil => rfl
  | cons i rest ih =>
    by_cases h : i = N
    · have e : (i :: rest).filter (fun i => decide (i ≠ N))
          = rest.filter (fun i => decide (i ≠ N)) :=
        List.filter_cons_of_neg (by simp [h])
      rw [e, ← ih, List.map_cons, List.all_cons, h]
      simp [hf]
    · have e : (i :: rest).filter (fun i => decide (i ≠ N))
          = i :: rest.filter (fun i => decide (i ≠ N)) :=
        List.filter_cons_of_pos (by simpa using h)
      rw [e]
      simp only [List.map_cons, List.all_cons, ih]

theorem any_drop (f : ℕ → Bool) (N : ℕ) (hf : f N = false) : ∀ ins : List ℕ,
    (ins.map f).any id = ((ins.filter (fun i => decide (i ≠ N))).map f).any id := by
  intro ins
  induction ins with
  | nil => rfl
  | cons i rest ih =>
    by_cases h : i = N
    · have e : (i :: rest).filter (fun i => decide (i ≠ N))
          = rest.filter (fun i => decide (i ≠ N)) :=
        List.filter_cons_of_neg (by simp [h])
      rw [e, ← ih, List.map_cons, List.any_cons, h]
      simp [hf]
    · have e : (i :: rest).filter (fun i => decide (i ≠ N))
          = i :: rest.filter (fun i => decide (i ≠ N)) :=
        List.filter_cons_of_pos (by simpa using h)
      rw [e]
      simp only [List.map_cons, List.any_cons, ih]

theorem sound_c (A E : List Bool) (b : Bool) (N : ℕ) (hN : A.length = N) (a : ℕ) (ha : a < N)
    (hb : A.getD a false = b) (h : Gate) :
    h.op.eval (h.inputs.map fun i => (A ++ b :: E).getD i false)
      = (Tc N a h).op.eval ((Tc N a h).inputs.map fun i => (A ++ E).getD i false) := by
  have e : (h.inputs.map (rn N a)).map (fun i => (A ++ E).getD i false)
      = h.inputs.map fun i => (A ++ b :: E).getD i false := by
    rw [List.map_map]
    apply List.map_congr_left
    intro i _
    exact getD_rn A E b N hN a ha hb i
  show h.op.eval _ = h.op.eval ((h.inputs.map (rn N a)).map fun i => (A ++ E).getD i false)
  rw [e]

theorem sound_t (A E : List Bool) (N : ℕ) (hN : A.length = N) (h : Gate)
    (hop : h.op = GateOp.and ∨ h.op = GateOp.or) :
    h.op.eval (h.inputs.map fun i => (A ++ true :: E).getD i false)
      = (Tt N h).op.eval ((Tt N h).inputs.map fun i => (A ++ E).getD i false) := by
  obtain ⟨op, ins⟩ := h
  have hf : (A ++ true :: E).getD N false = true := getD_mid A E true N hN
  rcases hop with hop | hop
  · have hop' : op = GateOp.and := hop
    subst hop'
    rw [Tt_and]
    show (ins.map fun i => (A ++ true :: E).getD i false).all id
      = (((ins.filter (fun i => decide (i ≠ N))).map (sk N)).map
          fun i => (A ++ E).getD i false).all id
    rw [map_sk A E true N hN (ins.filter (fun i => decide (i ≠ N))) (by simp)]
    exact all_drop _ N hf ins
  · have hop' : op = GateOp.or := hop
    subst hop'
    rw [Tt_or]
    by_cases hm : N ∈ ins
    · rw [if_pos hm]
      show (ins.map fun i => (A ++ true :: E).getD i false).any id = true
      exact List.any_eq_true.mpr ⟨_, List.mem_map.mpr ⟨N, hm, rfl⟩, hf⟩
    · rw [if_neg hm]
      show (ins.map fun i => (A ++ true :: E).getD i false).any id
        = ((ins.map (sk N)).map fun i => (A ++ E).getD i false).any id
      rw [map_sk A E true N hN ins hm]

theorem sound_f (A E : List Bool) (N : ℕ) (hN : A.length = N) (h : Gate)
    (hop : h.op = GateOp.and ∨ h.op = GateOp.or) :
    h.op.eval (h.inputs.map fun i => (A ++ false :: E).getD i false)
      = (Tf N h).op.eval ((Tf N h).inputs.map fun i => (A ++ E).getD i false) := by
  obtain ⟨op, ins⟩ := h
  have hf : (A ++ false :: E).getD N false = false := getD_mid A E false N hN
  rcases hop with hop | hop
  · have hop' : op = GateOp.and := hop
    subst hop'
    rw [Tf_and]
    by_cases hm : N ∈ ins
    · rw [if_pos hm]
      show (ins.map fun i => (A ++ false :: E).getD i false).all id = false
      cases hall : (ins.map fun i => (A ++ false :: E).getD i false).all id with
      | false => rfl
      | true =>
        have t := List.all_eq_true.mp hall _ (List.mem_map.mpr ⟨N, hm, rfl⟩)
        have t2 : (A ++ false :: E).getD N false = true := t
        rw [hf] at t2
        exact Bool.noConfusion t2
    · rw [if_neg hm]
      show (ins.map fun i => (A ++ false :: E).getD i false).all id
        = ((ins.map (sk N)).map fun i => (A ++ E).getD i false).all id
      rw [map_sk A E false N hN ins hm]
  · have hop' : op = GateOp.or := hop
    subst hop'
    rw [Tf_or]
    show (ins.map fun i => (A ++ false :: E).getD i false).any id
      = (((ins.filter (fun i => decide (i ≠ N))).map (sk N)).map
          fun i => (A ++ E).getD i false).any id
    rw [map_sk A E false N hN (ins.filter (fun i => decide (i ≠ N))) (by simp)]
    exact any_drop _ N hf ins

theorem Tc_legal (N a : ℕ) (h : Gate)
    (hl : (h.op = GateOp.and ∨ h.op = GateOp.or) ∧ h.inputs.length ≤ 2) :
    ((Tc N a h).op = GateOp.and ∨ (Tc N a h).op = GateOp.or) ∧ (Tc N a h).inputs.length ≤ 2 := by
  refine ⟨hl.1, ?_⟩
  show (h.inputs.map (rn N a)).length ≤ 2
  rw [List.length_map]
  exact hl.2

theorem Tc_rb (N a : ℕ) (ha : a < N) (h : Gate) (M : ℕ) (hM : N ≤ M)
    (hi : ∀ i ∈ h.inputs, i < M + 1) : ∀ i ∈ (Tc N a h).inputs, i < M := by
  intro i hi'
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi'
  have := hi j hj
  unfold rn
  split_ifs <;> omega

theorem Tt_legal (N : ℕ) (h : Gate)
    (hl : (h.op = GateOp.and ∨ h.op = GateOp.or) ∧ h.inputs.length ≤ 2) :
    ((Tt N h).op = GateOp.and ∨ (Tt N h).op = GateOp.or) ∧ (Tt N h).inputs.length ≤ 2 := by
  obtain ⟨op, ins⟩ := h
  obtain ⟨hop, hlen⟩ := hl
  have hlen' : ins.length ≤ 2 := hlen
  rcases hop with hop | hop
  · have hop' : op = GateOp.and := hop
    subst hop'
    rw [Tt_and]
    refine ⟨Or.inl rfl, ?_⟩
    show ((ins.filter (fun i => decide (i ≠ N))).map (sk N)).length ≤ 2
    rw [List.length_map]
    exact le_trans (List.length_filter_le _ _) hlen'
  · have hop' : op = GateOp.or := hop
    subst hop'
    rw [Tt_or]
    by_cases hm : N ∈ ins
    · rw [if_pos hm]
      exact ⟨Or.inl rfl, Nat.zero_le 2⟩
    · rw [if_neg hm]
      refine ⟨Or.inr rfl, ?_⟩
      show (ins.map (sk N)).length ≤ 2
      rw [List.length_map]
      exact hlen'

theorem Tf_legal (N : ℕ) (h : Gate)
    (hl : (h.op = GateOp.and ∨ h.op = GateOp.or) ∧ h.inputs.length ≤ 2) :
    ((Tf N h).op = GateOp.and ∨ (Tf N h).op = GateOp.or) ∧ (Tf N h).inputs.length ≤ 2 := by
  obtain ⟨op, ins⟩ := h
  obtain ⟨hop, hlen⟩ := hl
  have hlen' : ins.length ≤ 2 := hlen
  rcases hop with hop | hop
  · have hop' : op = GateOp.and := hop
    subst hop'
    rw [Tf_and]
    by_cases hm : N ∈ ins
    · rw [if_pos hm]
      exact ⟨Or.inr rfl, Nat.zero_le 2⟩
    · rw [if_neg hm]
      refine ⟨Or.inl rfl, ?_⟩
      show (ins.map (sk N)).length ≤ 2
      rw [List.length_map]
      exact hlen'
  · have hop' : op = GateOp.or := hop
    subst hop'
    rw [Tf_or]
    refine ⟨Or.inr rfl, ?_⟩
    show ((ins.filter (fun i => decide (i ≠ N))).map (sk N)).length ≤ 2
    rw [List.length_map]
    exact le_trans (List.length_filter_le _ _) hlen'

theorem Tt_rb (N : ℕ) (hN0 : 0 < N) (h : Gate) (hop : h.op = GateOp.and ∨ h.op = GateOp.or)
    (M : ℕ) (hM : N ≤ M) (hi : ∀ i ∈ h.inputs, i < M + 1) : ∀ i ∈ (Tt N h).inputs, i < M := by
  obtain ⟨op, ins⟩ := h
  have hi2 : ∀ i ∈ ins, i < M + 1 := hi
  rcases hop with hop | hop
  · have hop' : op = GateOp.and := hop
    subst hop'
    rw [Tt_and]
    intro i hi'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi'
    exact sk_lt N M j hN0 hM (hi2 j (List.mem_filter.mp hj).1)
  · have hop' : op = GateOp.or := hop
    subst hop'
    rw [Tt_or]
    by_cases hm : N ∈ ins
    · rw [if_pos hm]
      intro i hi'
      exact absurd hi' List.not_mem_nil
    · rw [if_neg hm]
      intro i hi'
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi'
      exact sk_lt N M j hN0 hM (hi2 j hj)

theorem Tf_rb (N : ℕ) (hN0 : 0 < N) (h : Gate) (hop : h.op = GateOp.and ∨ h.op = GateOp.or)
    (M : ℕ) (hM : N ≤ M) (hi : ∀ i ∈ h.inputs, i < M + 1) : ∀ i ∈ (Tf N h).inputs, i < M := by
  obtain ⟨op, ins⟩ := h
  have hi2 : ∀ i ∈ ins, i < M + 1 := hi
  rcases hop with hop | hop
  · have hop' : op = GateOp.and := hop
    subst hop'
    rw [Tf_and]
    by_cases hm : N ∈ ins
    · rw [if_pos hm]
      intro i hi'
      exact absurd hi' List.not_mem_nil
    · rw [if_neg hm]
      intro i hi'
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi'
      exact sk_lt N M j hN0 hM (hi2 j hj)
  · have hop' : op = GateOp.or := hop
    subst hop'
    rw [Tf_or]
    intro i hi'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi'
    exact sk_lt N M j hN0 hM (hi2 j (List.mem_filter.mp hj).1)

theorem assemble (C : Circuit) (pre post : List Gate) (g : Gate)
    (hC : C.gates = pre ++ g :: post) (T : Gate → Gate) (o' : ℕ)
    (hmono : Monotone2 C) (hrb : ReadsBack 27 C)
    (hTm : ∀ h : Gate, ((h.op = GateOp.and ∨ h.op = GateOp.or) ∧ h.inputs.length ≤ 2) →
      ((T h).op = GateOp.and ∨ (T h).op = GateOp.or) ∧ (T h).inputs.length ≤ 2)
    (hTr : ∀ h : Gate, ((h.op = GateOp.and ∨ h.op = GateOp.or) ∧ h.inputs.length ≤ 2) →
      ∀ M : ℕ, 27 + pre.length ≤ M → (∀ i ∈ h.inputs, i < M + 1) → ∀ i ∈ (T h).inputs, i < M)
    (hev : ∀ x : List Bool, x.length = 27 →
      Circuit.eval ⟨pre ++ post.map T, o'⟩ x = C.eval x) :
    ∃ C' : Circuit, Monotone2 C' ∧ ReadsBack 27 C' ∧
      (∀ x : List Bool, x.length = 27 → C'.eval x = C.eval x) ∧ C'.size < C.size := by
  have legal := legal_of C hmono
  refine ⟨⟨pre ++ post.map T, o'⟩, ?_, ?_, hev, ?_⟩
  · intro g' hg'
    have hg2 : g' ∈ pre ∨ g' ∈ post.map T := List.mem_append.mp hg'
    rcases hg2 with hp | hp
    · exact hmono g' (by rw [hC]; exact List.mem_append.mpr (Or.inl hp))
    · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hp
      have hl := hTm h (legal h (by
        rw [hC]; exact List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inr hh)))))
      refine ⟨?_, hl.2⟩
      rcases hl.1 with e | e
      · exact Or.inl e
      · exact Or.inr e
  · intro j hj i hi
    have hj' : j < pre.length + post.length := by simpa using hj
    by_cases hjp : j < pre.length
    · have e : gateAt ⟨pre ++ post.map T, o'⟩ j = gateAt C j := by
        simp only [gateAt, hC, List.getD_eq_getElem?_getD, List.getElem?_append_left hjp]
      rw [e] at hi
      exact hrb j (by rw [hC]; simp only [List.length_append, List.length_cons]; omega) i hi
    · have hjk : j - pre.length < post.length := by omega
      have e1 : gateAt ⟨pre ++ post.map T, o'⟩ j = T (post[j - pre.length]) := by
        simp [gateAt, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (Nat.le_of_not_lt hjp), hjk]
      have e2 : gateAt C (j + 1) = post[j - pre.length] := by
        have h3 : j + 1 - pre.length = (j - pre.length) + 1 := by omega
        simp [gateAt, hC, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (show pre.length ≤ j + 1 by omega), h3, hjk]
      rw [e1] at hi
      have hmem : post[j - pre.length] ∈ C.gates := by
        rw [hC]
        exact List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.getElem_mem hjk))))
      have hold : ∀ i ∈ (post[j - pre.length]).inputs, i < (27 + j) + 1 := by
        intro i hi2
        have := hrb (j + 1) (by rw [hC]; simp only [List.length_append, List.length_cons]; omega)
          i (by rw [e2]; exact hi2)
        omega
      exact hTr _ (legal _ hmem) (27 + j) (by omega) hold i hi
  · show (pre ++ post.map T).length < C.gates.length
    rw [hC]
    simp

theorem copy_case (C : Circuit) (hmono : Monotone2 C) (hrb : ReadsBack 27 C)
    (pre post : List Gate) (g : Gate) (hC : C.gates = pre ++ g :: post) (a : ℕ)
    (ha : a < 27 + pre.length)
    (hb : ∀ A : List Bool, g.op.eval (g.inputs.map fun i => A.getD i false) = A.getD a false) :
    ∃ C' : Circuit, Monotone2 C' ∧ ReadsBack 27 C' ∧
      (∀ x : List Bool, x.length = 27 → C'.eval x = C.eval x) ∧ C'.size < C.size := by
  apply assemble C pre post g hC (Tc (27 + pre.length) a) (rn (27 + pre.length) a C.output)
    hmono hrb
  · intro h hl
    exact Tc_legal _ _ h hl
  · intro h _ M hM hi
    exact Tc_rb _ _ ha h M hM hi
  · intro x hx
    have hlen : (wf pre x).length = 27 + pre.length := by rw [wf_len, hx]
    obtain ⟨E2, h1, h2⟩ := ev pre post g (Tc (27 + pre.length) a) x _ (hb (wf pre x))
      (fun h _ E' => sound_c (wf pre x) E' _ (27 + pre.length) hlen a ha rfl h)
    show (wf (pre ++ post.map (Tc (27 + pre.length) a)) x).getD
        (rn (27 + pre.length) a C.output) false = (wf C.gates x).getD C.output false
    rw [h2, hC, h1]
    exact getD_rn (wf pre x) E2 _ (27 + pre.length) hlen a ha rfl C.output

theorem const_case (C : Circuit) (hmono : Monotone2 C) (hrb : ReadsBack 27 C)
    (pre post : List Gate) (g : Gate) (hC : C.gates = pre ++ g :: post) (T : Gate → Gate)
    (b : Bool)
    (hb : ∀ A : List Bool, g.op.eval (g.inputs.map fun i => A.getD i false) = b)
    (hTm : ∀ h : Gate, ((h.op = GateOp.and ∨ h.op = GateOp.or) ∧ h.inputs.length ≤ 2) →
      ((T h).op = GateOp.and ∨ (T h).op = GateOp.or) ∧ (T h).inputs.length ≤ 2)
    (hTr : ∀ h : Gate, ((h.op = GateOp.and ∨ h.op = GateOp.or) ∧ h.inputs.length ≤ 2) →
      ∀ M : ℕ, 27 + pre.length ≤ M → (∀ i ∈ h.inputs, i < M + 1) → ∀ i ∈ (T h).inputs, i < M)
    (hs : ∀ h : Gate, (h.op = GateOp.and ∨ h.op = GateOp.or) → ∀ (A E : List Bool),
      A.length = 27 + pre.length →
      h.op.eval (h.inputs.map fun i => (A ++ b :: E).getD i false)
        = (T h).op.eval ((T h).inputs.map fun i => (A ++ E).getD i false))
    (hne : ∃ x y : List Bool, x.length = 27 ∧ y.length = 27 ∧ C.eval x = true ∧
      C.eval y = false) :
    ∃ C' : Circuit, Monotone2 C' ∧ ReadsBack 27 C' ∧
      (∀ x : List Bool, x.length = 27 → C'.eval x = C.eval x) ∧ C'.size < C.size := by
  have legal := legal_of C hmono
  have key : ∀ x : List Bool, x.length = 27 → ∃ E2 : List Bool,
      wf C.gates x = wf pre x ++ b :: E2 ∧ wf (pre ++ post.map T) x = wf pre x ++ E2 := by
    intro x hx
    have hlen : (wf pre x).length = 27 + pre.length := by rw [wf_len, hx]
    have hpost : ∀ h ∈ post, h.op = GateOp.and ∨ h.op = GateOp.or := by
      intro h hh
      exact (legal h (by
        rw [hC]; exact List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inr hh))))).1
    rw [hC]
    exact ev pre post g T x b (hb (wf pre x))
      (fun h hh E' => hs h (hpost h hh) (wf pre x) E' hlen)
  have hout : C.output ≠ 27 + pre.length := by
    intro ho
    obtain ⟨x, y, hx, hy, ex, ey⟩ := hne
    obtain ⟨E2, h1, _⟩ := key x hx
    obtain ⟨E3, h3, _⟩ := key y hy
    have vx : C.eval x = b := by
      show (wf C.gates x).getD C.output false = b
      rw [h1, ho]
      exact getD_mid _ _ _ _ (by rw [wf_len, hx])
    have vy : C.eval y = b := by
      show (wf C.gates y).getD C.output false = b
      rw [h3, ho]
      exact getD_mid _ _ _ _ (by rw [wf_len, hy])
    rw [vx] at ex
    rw [vy, ex] at ey
    exact Bool.noConfusion ey
  apply assemble C pre post g hC T (sk (27 + pre.length) C.output) hmono hrb hTm hTr
  intro x hx
  obtain ⟨E2, h1, h2⟩ := key x hx
  show (wf (pre ++ post.map T) x).getD (sk (27 + pre.length) C.output) false
    = (wf C.gates x).getD C.output false
  rw [h2, h1]
  exact getD_sk _ _ _ _ (by rw [wf_len, hx]) _ hout

theorem copy_val (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (v : Bool) :
    op.eval [v] = v ∧ op.eval [v, v] = v := by
  rcases hop with rfl | rfl <;> cases v <;> exact ⟨rfl, rfl⟩

theorem short_case (C : Circuit) (hmono : Monotone2 C) (hrb : ReadsBack 27 C)
    (hne : ∃ x y : List Bool, x.length = 27 ∧ y.length = 27 ∧ C.eval x = true ∧
      C.eval y = false)
    (hdeg : ∃ g ∈ C.gates, g.inputs.length < 2 ∨ g.inputs.getD 0 0 = g.inputs.getD 1 0) :
    ∃ C' : Circuit, Monotone2 C' ∧ ReadsBack 27 C' ∧
      (∀ x : List Bool, x.length = 27 → C'.eval x = C.eval x) ∧ C'.size < C.size := by
    obtain ⟨g, hg, hd⟩ := hdeg
    obtain ⟨k, hk, hgk⟩ := List.getElem_of_mem hg
    obtain ⟨pre, post, gj, hC, hpl, hgj⟩ := split_gates C.gates k hk
    have hgg : gj = g := by rw [← hgj, hgk]
    rw [hgg] at hC
    have hl := legal_of C hmono g hg
    have hin : ∀ i ∈ g.inputs, i < 27 + pre.length := by
      intro i hi
      have := hrb k hk i (by rw [gateAt_eq C k hk, hgk]; exact hi)
      omega
    obtain ⟨op, ins⟩ := g
    have hop : op = GateOp.and ∨ op = GateOp.or := hl.1
    have hlen : ins.length ≤ 2 := hl.2
    have hd' : ins.length < 2 ∨ ins.getD 0 0 = ins.getD 1 0 := hd
    have hin' : ∀ i ∈ ins, i < 27 + pre.length := hin
    rcases ins with _ | ⟨a, _ | ⟨c, _ | ⟨d, r⟩⟩⟩
    · rcases hop with hop | hop
      · subst hop
        exact const_case C hmono hrb pre post _ hC (Tt (27 + pre.length)) true (fun _ => rfl)
          (fun h hl => Tt_legal _ h hl)
          (fun h hl M hM hi => Tt_rb _ (by omega) h hl.1 M hM hi)
          (fun h hop A E hA => sound_t A E _ hA h hop) hne
      · subst hop
        exact const_case C hmono hrb pre post _ hC (Tf (27 + pre.length)) false (fun _ => rfl)
          (fun h hl => Tf_legal _ h hl)
          (fun h hl M hM hi => Tf_rb _ (by omega) h hl.1 M hM hi)
          (fun h hop A E hA => sound_f A E _ hA h hop) hne
    · exact copy_case C hmono hrb pre post _ hC a (hin' a (by simp))
        (fun A => (copy_val op hop _).1)
    · have hac : a = c := by simpa using hd'
      subst hac
      exact copy_case C hmono hrb pre post _ hC a (hin' a (by simp))
        (fun A => (copy_val op hop _).2)
    · have h3 : (a :: c :: d :: r).length ≤ 2 := hlen
      simp only [List.length_cons] at h3
      omega

def stepW (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

lemma foldl_len (gs : List Gate) (w : List Bool) :
    (gs.foldl stepW w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp [stepW]
    omega

lemma foldl_getD_lt (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (gs.foldl stepW w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hlt : i < (stepW w g).length := by simp [stepW]; omega
    rw [ih (stepW w g) hlt]
    simp [stepW, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma foldl_char (gs : List Gate) (w : List Bool) :
    ∀ j, j < gs.length → (gs.foldl stepW w).getD (w.length + j) false =
      (gs.getD j ⟨GateOp.or, []⟩).op.eval ((gs.getD j ⟨GateOp.or, []⟩).inputs.map fun i =>
        if i < w.length + j then (gs.foldl stepW w).getD i false else false) := by
  induction gs using List.reverseRecOn with
  | nil => intro j hj; simp at hj
  | append_singleton gs g ih =>
    intro j hj
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hlen := foldl_len gs w
    simp only [List.length_append, List.length_singleton] at hj
    have key : ∀ i, i < w.length + gs.length →
        (stepW (gs.foldl stepW w) g).getD i false = (gs.foldl stepW w).getD i false := by
      intro i hi
      simp only [stepW, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by omega)]
    rcases Nat.lt_or_ge j gs.length with h | h
    · have e1 : (gs ++ [g]).getD j ⟨GateOp.or, []⟩ = gs.getD j ⟨GateOp.or, []⟩ := by
        simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left h]
      rw [e1, key _ (by omega), ih j h]
      congr 1
      apply List.map_congr_left
      intro i _
      split_ifs with hi
      · rw [key i (by omega)]
      · rfl
    · have hj' : j = gs.length := by omega
      subst hj'
      have e1 : (gs ++ [g]).getD gs.length ⟨GateOp.or, []⟩ = g := by
        simp [List.getD_eq_getElem?_getD]
      rw [e1]
      have e2 : (stepW (gs.foldl stepW w) g).getD (w.length + gs.length) false =
          g.op.eval (g.inputs.map fun i => (gs.foldl stepW w).getD i false) := by
        simp only [stepW, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by omega)]
        simp [hlen]
      rw [e2]
      congr 1
      apply List.map_congr_left
      intro i _
      split_ifs with hi
      · rw [key i hi]
      · simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_eq_none (by omega)]
        rfl

def wv (n : ℕ) (C : Circuit) (x : Fin n → Bool) (w : ℕ) : Bool :=
  (C.wires (List.ofFn x)).getD w false

lemma wires_eq (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl stepW x := rfl

lemma wv_input (n : ℕ) (C : Circuit) (x : Fin n → Bool) (w : ℕ) (hw : w < n) :
    wv n C x w = x ⟨w, hw⟩ := by
  unfold wv
  rw [wires_eq, foldl_getD_lt _ _ _ (by simpa using hw)]
  simp [List.getD_eq_getElem?_getD, hw]

def AOB (n : ℕ) (C : Circuit) : Prop :=
  ∀ j, j < C.gates.length →
    ((gateAt C j).op = GateOp.and ∨ (gateAt C j).op = GateOp.or) ∧
      ∀ i ∈ (gateAt C j).inputs, i < n + j

lemma wv_rec (n : ℕ) (C : Circuit) (x : Fin n → Bool) (hC : AOB n C) (j : ℕ)
    (hj : j < C.gates.length) :
    wv n C x (n + j) = (gateAt C j).op.eval ((gateAt C j).inputs.map (wv n C x)) := by
  have h := foldl_char C.gates (List.ofFn x) j hj
  simp only [List.length_ofFn] at h
  unfold wv gateAt
  rw [wires_eq, h]
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [if_pos ((hC j hj).2 i hi)]

lemma cones_len (n : ℕ) (gs : List Gate) (cs : List (List ℕ)) :
    (gs.foldl (coneStep n) cs).length = cs.length + gs.length := by
  induction gs generalizing cs with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp [coneStep]
    omega

lemma cones_char (n : ℕ) (gs : List Gate) :
    ∀ i j, i ∈ (gs.foldl (coneStep n) []).getD j [] ↔
      j < gs.length ∧ ∃ w ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, n ≤ w ∧ w < n + j ∧
        (i = w - n ∨ i ∈ (gs.foldl (coneStep n) []).getD (w - n) []) := by
  induction gs using List.reverseRecOn with
  | nil => intro i j; simp
  | append_singleton gs g ih =>
    intro i j
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hlen : (gs.foldl (coneStep n) []).length = gs.length := by
      rw [cones_len]; simp
    have key : ∀ k, k < gs.length →
        (coneStep n (gs.foldl (coneStep n) []) g).getD k [] =
          (gs.foldl (coneStep n) []).getD k [] := by
      intro k hk
      simp only [coneStep, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by omega)]
    rcases Nat.lt_trichotomy j gs.length with h | h | h
    · have e1 : (gs ++ [g]).getD j ⟨GateOp.or, []⟩ = gs.getD j ⟨GateOp.or, []⟩ := by
        simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left h]
      rw [key j h, ih i j, e1]
      constructor
      · rintro ⟨_, w, hw, h1, h2, h3⟩
        refine ⟨by simp; omega, w, hw, h1, h2, ?_⟩
        rw [key (w - n) (by omega)]
        exact h3
      · rintro ⟨_, w, hw, h1, h2, h3⟩
        refine ⟨h, w, hw, h1, h2, ?_⟩
        rw [key (w - n) (by omega)] at h3
        exact h3
    · subst h
      have e1 : (gs ++ [g]).getD gs.length ⟨GateOp.or, []⟩ = g := by
        simp [List.getD_eq_getElem?_getD]
      have e2 : (coneStep n (gs.foldl (coneStep n) []) g).getD gs.length [] =
          (g.inputs.filter (fun w => decide (n ≤ w ∧ w < n + gs.length))).flatMap
            (fun w => (w - n) :: (gs.foldl (coneStep n) []).getD (w - n) []) := by
        simp only [coneStep, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by omega)]
        simp [hlen]
      rw [e2, e1]
      simp only [List.mem_flatMap, List.mem_filter, List.mem_cons, decide_eq_true_eq]
      constructor
      · rintro ⟨w, ⟨hw, h1, h2⟩, h3⟩
        refine ⟨by simp, w, hw, h1, h2, ?_⟩
        rw [key (w - n) (by omega)]
        exact h3
      · rintro ⟨_, w, hw, h1, h2, h3⟩
        rw [key (w - n) (by omega)] at h3
        exact ⟨w, ⟨hw, h1, h2⟩, h3⟩
    · have e0 : (coneStep n (gs.foldl (coneStep n) []) g).getD j [] = [] := by
        simp only [coneStep, List.getD_eq_getElem?_getD]
        rw [List.getElem?_eq_none (by simp; omega)]
        rfl
      rw [e0]
      constructor
      · intro h0; simp at h0
      · rintro ⟨h0, _⟩
        simp at h0
        omega

lemma inCone_iff (n : ℕ) (C : Circuit) (i j : ℕ) :
    InCone n C i j ↔ j < C.gates.length ∧ ∃ k, k < j ∧ n + k ∈ (gateAt C j).inputs ∧
      (i = k ∨ InCone n C i k) := by
  have h := cones_char n C.gates i j
  unfold InCone cones gateAt
  rw [h]
  constructor
  · rintro ⟨h0, w, hw, h1, h2, h3⟩
    refine ⟨h0, w - n, by omega, ?_, h3⟩
    have : n + (w - n) = w := by omega
    rw [this]
    exact hw
  · rintro ⟨h0, k, hk, hw, h3⟩
    refine ⟨h0, n + k, hw, by omega, by omega, ?_⟩
    have : n + k - n = k := by omega
    rw [this]
    exact h3

lemma inCone_lt (n : ℕ) (C : Circuit) (i : ℕ) :
    ∀ j, InCone n C i j → i < j ∧ j < C.gates.length := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro h
    rw [inCone_iff] at h
    obtain ⟨h0, k, hk, _, h3 | h3⟩ := h
    · exact ⟨by omega, h0⟩
    · have := (ih k hk h3).1
      exact ⟨by omega, h0⟩

lemma inCone_reader (n : ℕ) (C : Circuit) (i : ℕ) :
    ∀ j, InCone n C i j → ∃ r, r < C.gates.length ∧ i < r ∧ n + i ∈ (gateAt C r).inputs ∧
      (r = j ∨ InCone n C r j) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro h
    have h' := h
    rw [inCone_iff] at h'
    obtain ⟨h0, k, hk, hin, h3 | h3⟩ := h'
    · subst h3
      exact ⟨j, h0, hk, hin, Or.inl rfl⟩
    · obtain ⟨r, hr, hir, hrin, h4⟩ := ih k hk h3
      refine ⟨r, hr, hir, hrin, Or.inr ?_⟩
      rw [inCone_iff]
      refine ⟨h0, k, hk, hin, ?_⟩
      rcases h4 with h4 | h4
      · exact Or.inl h4
      · exact Or.inr h4

def tau (n r b w : ℕ) : ℕ := if w < n + r then w else if w = n + r then b else w - 1

def rho (r k : ℕ) : ℕ := if k < r then k else k + 1

def IsRedirect (n : ℕ) (C C' : Circuit) (r b : ℕ) : Prop :=
  ∀ k, k < C.gates.length - 1 →
    gateAt C' k = ⟨(gateAt C (rho r k)).op, (gateAt C (rho r k)).inputs.map (tau n r b)⟩

lemma transfer (n : ℕ) (C C' : Circuit) (r b : ℕ) (x : Fin n → Bool) (R : Bool → Bool → Prop)
    (hRrefl : ∀ a, R a a) (hRtrans : ∀ a b c, R a b → R b c → R a c)
    (hRand : ∀ (l : List ℕ) (f f' : ℕ → Bool), (∀ w ∈ l, R (f w) (f' w)) →
      R (GateOp.and.eval (l.map f)) (GateOp.and.eval (l.map f')))
    (hRor : ∀ (l : List ℕ) (f f' : ℕ → Bool), (∀ w ∈ l, R (f w) (f' w)) →
      R (GateOp.or.eval (l.map f)) (GateOp.or.eval (l.map f')))
    (hC : AOB n C) (hC' : AOB n C') (hr : r < C.gates.length) (hb : b < n + r)
    (hlen : C.gates.length - 1 ≤ C'.gates.length)
    (hred : IsRedirect n C C' r b) :
    ∀ w, w < n + C.gates.length → (n + r ≤ w → R (wv n C x (n + r)) (wv n C x b)) →
      R (wv n C x w) (wv n C' x (tau n r b w)) := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw hR0
    by_cases h1 : w < n
    · have ht : tau n r b w = w := by unfold tau; rw [if_pos (by omega)]
      rw [ht, wv_input n C x w h1, wv_input n C' x w h1]
      exact hRrefl _
    · obtain ⟨k, rfl⟩ : ∃ k, w = n + k := ⟨w - n, by omega⟩
      by_cases hk : k = r
      · subst hk
        have ht : tau n k b (n + k) = b := by unfold tau; simp
        have htb : tau n k b b = b := by unfold tau; rw [if_pos hb]
        have h2 := ih b (by omega) (by omega) (fun h => absurd h (by omega))
        rw [htb] at h2
        rw [ht]
        exact hRtrans _ _ _ (hR0 le_rfl) h2
      · have hkm : k < C.gates.length := by omega
        obtain ⟨k', hk'1, hk'2, hk'3⟩ : ∃ k', tau n r b (n + k) = n + k' ∧ rho r k' = k ∧
            k' < C.gates.length - 1 := by
          by_cases hkr : k < r
          · refine ⟨k, ?_, ?_, by omega⟩
            · unfold tau; rw [if_pos (by omega)]
            · unfold rho; rw [if_pos hkr]
          · refine ⟨k - 1, ?_, ?_, by omega⟩
            · unfold tau; rw [if_neg (by omega), if_neg (by omega)]; omega
            · unfold rho; rw [if_neg (by omega)]; omega
        have hg := hred k' hk'3
        rw [hk'2] at hg
        rw [hk'1, wv_rec n C x hC k hkm, wv_rec n C' x hC' k' (by omega), hg]
        simp only [List.map_map]
        have hin : ∀ w ∈ (gateAt C k).inputs,
            R (wv n C x w) ((wv n C' x ∘ tau n r b) w) := by
          intro w hw'
          have hlt := (hC k hkm).2 w hw'
          exact ih w hlt (by omega) (fun h => hR0 (by omega))
        rcases (hC k hkm).1 with hop | hop
        · rw [hop]; exact hRand _ _ _ hin
        · rw [hop]; exact hRor _ _ _ hin

lemma transfer_eq (n : ℕ) (C C' : Circuit) (r b : ℕ) (x : Fin n → Bool)
    (hC : AOB n C) (hC' : AOB n C') (hr : r < C.gates.length) (hb : b < n + r)
    (hlen : C.gates.length - 1 ≤ C'.gates.length)
    (hred : IsRedirect n C C' r b) :
    ∀ w, w < n + C.gates.length → (n + r ≤ w → wv n C x (n + r) = wv n C x b) →
      wv n C x w = wv n C' x (tau n r b w) := by
  refine transfer n C C' r b x (fun a b => a = b) (fun _ => rfl) (fun _ _ _ h1 h2 => h1.trans h2)
    ?_ ?_ hC hC' hr hb hlen hred
  · intro l f f' h
    rw [List.map_congr_left h]
  · intro l f f' h
    rw [List.map_congr_left h]

lemma transfer_le (n : ℕ) (C C' : Circuit) (r b : ℕ) (x : Fin n → Bool)
    (hC : AOB n C) (hC' : AOB n C') (hr : r < C.gates.length) (hb : b < n + r)
    (hlen : C.gates.length - 1 ≤ C'.gates.length)
    (hred : IsRedirect n C C' r b) :
    ∀ w, w < n + C.gates.length →
      (n + r ≤ w → (wv n C x (n + r) = true → wv n C x b = true)) →
      (wv n C x w = true → wv n C' x (tau n r b w) = true) := by
  refine transfer n C C' r b x (fun a b => a = true → b = true) (fun _ h => h)
    (fun _ _ _ h1 h2 h => h2 (h1 h)) ?_ ?_ hC hC' hr hb hlen hred
  · intro l f f' h hall
    simp only [GateOp.eval] at hall ⊢
    rw [List.all_eq_true] at hall ⊢
    intro v hv
    rw [List.mem_map] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    exact h w hw (hall (f w) (List.mem_map.mpr ⟨w, hw, rfl⟩))
  · intro l f f' h hany
    simp only [GateOp.eval] at hany ⊢
    rw [List.any_eq_true] at hany ⊢
    obtain ⟨v, hv, hv2⟩ := hany
    rw [List.mem_map] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    exact ⟨f' w, List.mem_map.mpr ⟨w, hw, rfl⟩, h w hw hv2⟩


def gfun (n : ℕ) (C : Circuit) (r b : ℕ) (top : Gate) (k : ℕ) : Gate :=
  if k < C.gates.length - 1 then
    ⟨(gateAt C (rho r k)).op, (gateAt C (rho r k)).inputs.map (tau n r b)⟩ else top

def V1 (n : ℕ) (C : Circuit) (r b : ℕ) : Circuit :=
  ⟨(List.range (C.gates.length - 1)).map (gfun n C r b ⟨GateOp.or, []⟩), tau n r b C.output⟩

def V2 (n : ℕ) (C : Circuit) (r b i : ℕ) : Circuit :=
  ⟨(List.range C.gates.length).map (gfun n C r b ⟨GateOp.or, [tau n r b C.output, n + i]⟩),
    n + C.gates.length - 1⟩

lemma gateAt_range (m : ℕ) (g : ℕ → Gate) (out k : ℕ) (hk : k < m) :
    gateAt ⟨(List.range m).map g, out⟩ k = g k := by
  simp [gateAt, List.getD_eq_getElem?_getD, hk]

lemma V1_len (n : ℕ) (C : Circuit) (r b : ℕ) :
    (V1 n C r b).gates.length = C.gates.length - 1 := by simp [V1]

lemma V2_len (n : ℕ) (C : Circuit) (r b i : ℕ) :
    (V2 n C r b i).gates.length = C.gates.length := by simp [V2]

lemma V1_gate (n : ℕ) (C : Circuit) (r b k : ℕ) (hk : k < C.gates.length - 1) :
    gateAt (V1 n C r b) k =
      ⟨(gateAt C (rho r k)).op, (gateAt C (rho r k)).inputs.map (tau n r b)⟩ := by
  unfold V1
  rw [gateAt_range _ _ _ _ hk]
  unfold gfun
  rw [if_pos hk]

lemma V2_gate (n : ℕ) (C : Circuit) (r b i k : ℕ) (hk : k < C.gates.length - 1) :
    gateAt (V2 n C r b i) k =
      ⟨(gateAt C (rho r k)).op, (gateAt C (rho r k)).inputs.map (tau n r b)⟩ := by
  unfold V2
  rw [gateAt_range _ _ _ _ (by omega)]
  unfold gfun
  rw [if_pos hk]

lemma V2_top (n : ℕ) (C : Circuit) (r b i : ℕ) (hm : 0 < C.gates.length) :
    gateAt (V2 n C r b i) (C.gates.length - 1) =
      ⟨GateOp.or, [tau n r b C.output, n + i]⟩ := by
  unfold V2
  rw [gateAt_range _ _ _ _ (by omega)]
  unfold gfun
  rw [if_neg (by omega)]

def AO2 (n : ℕ) (C : Circuit) : Prop :=
  ∀ j, j < C.gates.length →
    ((gateAt C j).op = GateOp.and ∨ (gateAt C j).op = GateOp.or) ∧
      (∃ a b, (gateAt C j).inputs = [a, b]) ∧ ∀ i ∈ (gateAt C j).inputs, i < n + j

lemma aob {n : ℕ} {C : Circuit} (h : AO2 n C) : AOB n C :=
  fun j hj => ⟨(h j hj).1, (h j hj).2.2⟩

lemma rho_lt (r k m : ℕ) (hr : r < m) (hk : k < m - 1) : rho r k < m := by
  unfold rho; split_ifs <;> omega

lemma tau_lt (n r b w k : ℕ) (hb : b < n + r) (hw : w < n + rho r k) :
    tau n r b w < n + k := by
  unfold tau; unfold rho at hw; split_ifs at hw ⊢ <;> omega

lemma tau_low (n r b w : ℕ) (hw : w < n + r) : tau n r b w = w := by
  unfold tau; rw [if_pos hw]

lemma tau_rho (n r b k : ℕ) : tau n r b (n + rho r k) = n + k := by
  unfold tau rho; split_ifs <;> omega

lemma eval_or_pair (f : ℕ → Bool) (a b : ℕ) :
    GateOp.or.eval ([a, b].map f) = (f a || f b) := by simp [GateOp.eval]

lemma eval_and_pair (f : ℕ → Bool) (a b : ℕ) :
    GateOp.and.eval ([a, b].map f) = (f a && f b) := by simp [GateOp.eval]

lemma V1_AO2 (n : ℕ) (C : Circuit) (r b : ℕ) (hC : AO2 n C) (hr : r < C.gates.length)
    (hb : b < n + r) : AO2 n (V1 n C r b) := by
  intro k hk
  rw [V1_len] at hk
  rw [V1_gate n C r b k hk]
  obtain ⟨h1, ⟨a, c, h2⟩, h3⟩ := hC (rho r k) (rho_lt r k _ hr hk)
  refine ⟨h1, ⟨tau n r b a, tau n r b c, by simp [h2]⟩, ?_⟩
  intro w hw
  simp only [List.mem_map] at hw
  obtain ⟨w0, hw0, rfl⟩ := hw
  exact tau_lt n r b w0 k hb (h3 w0 hw0)

lemma V2_AO2 (n : ℕ) (C : Circuit) (r b i : ℕ) (hC : AO2 n C) (hr : r < C.gates.length)
    (hb : b < n + r) (hi : i < r) (hout : C.output < n + C.gates.length) :
    AO2 n (V2 n C r b i) := by
  intro k hk
  rw [V2_len] at hk
  by_cases hk1 : k < C.gates.length - 1
  · rw [V2_gate n C r b i k hk1]
    obtain ⟨h1, ⟨a, c, h2⟩, h3⟩ := hC (rho r k) (rho_lt r k _ hr hk1)
    refine ⟨h1, ⟨tau n r b a, tau n r b c, by simp [h2]⟩, ?_⟩
    intro w hw
    simp only [List.mem_map] at hw
    obtain ⟨w0, hw0, rfl⟩ := hw
    exact tau_lt n r b w0 k hb (h3 w0 hw0)
  · have hk2 : k = C.gates.length - 1 := by omega
    subst hk2
    rw [V2_top n C r b i (by omega)]
    refine ⟨Or.inr rfl, ⟨_, _, rfl⟩, ?_⟩
    intro w hw
    have hw' : w = tau n r b C.output ∨ w = n + i := by simpa using hw
    rcases hw' with rfl | rfl
    · unfold tau; split_ifs <;> omega
    · omega

lemma V1_red (n : ℕ) (C : Circuit) (r b : ℕ) : IsRedirect n C (V1 n C r b) r b :=
  fun k hk => V1_gate n C r b k hk

lemma V2_red (n : ℕ) (C : Circuit) (r b i : ℕ) : IsRedirect n C (V2 n C r b i) r b :=
  fun k hk => V2_gate n C r b i k hk

lemma V1_fun (n : ℕ) (C : Circuit) (r b : ℕ) (x : Fin n → Bool) (hC : AO2 n C)
    (hr : r < C.gates.length) (hb : b < n + r) (hout : C.output < n + C.gates.length)
    (h1 : wv n C x b = true → wv n C x C.output = true)
    (h2 : wv n C x b = false → wv n C x (n + r) = false) :
    wv n (V1 n C r b) x (V1 n C r b).output = wv n C x C.output := by
  have hC' := V1_AO2 n C r b hC hr hb
  have hlen : C.gates.length - 1 ≤ (V1 n C r b).gates.length := by rw [V1_len]
  show wv n (V1 n C r b) x (tau n r b C.output) = wv n C x C.output
  cases hbv : wv n C x b with
  | true =>
    rw [h1 hbv]
    exact transfer_le n C _ r b x (aob hC) (aob hC') hr hb hlen (V1_red n C r b) C.output hout
      (fun _ _ => hbv) (h1 hbv)
  | false =>
    exact (transfer_eq n C _ r b x (aob hC) (aob hC') hr hb hlen (V1_red n C r b) C.output hout
      (fun _ => by rw [h2 hbv, hbv])).symm

lemma V2_low (n : ℕ) (C : Circuit) (r b i : ℕ) (x : Fin n → Bool) (hC : AO2 n C)
    (hr : r < C.gates.length) (hb : b < n + r) (hi : i < r)
    (hout : C.output < n + C.gates.length) :
    ∀ w, w < n + r → wv n (V2 n C r b i) x w = wv n C x w := by
  intro w hw
  have h := transfer_eq n C _ r b x (aob hC) (aob (V2_AO2 n C r b i hC hr hb hi hout)) hr hb
    (by rw [V2_len]; omega) (V2_red n C r b i) w (by omega) (fun h => absurd h (by omega))
  rw [tau_low n r b w hw] at h
  exact h.symm

lemma V2_same (n : ℕ) (C : Circuit) (r b i : ℕ) (x : Fin n → Bool) (hC : AO2 n C)
    (hr : r < C.gates.length) (hb : b < n + r) (hi : i < r)
    (hout : C.output < n + C.gates.length) (h0 : wv n C x (n + r) = wv n C x b) :
    ∀ w, w < n + C.gates.length → wv n (V2 n C r b i) x (tau n r b w) = wv n C x w := by
  intro w hw
  exact (transfer_eq n C _ r b x (aob hC) (aob (V2_AO2 n C r b i hC hr hb hi hout)) hr hb
    (by rw [V2_len]; omega) (V2_red n C r b i) w hw (fun _ => h0)).symm

lemma V2_out (n : ℕ) (C : Circuit) (r b i : ℕ) (x : Fin n → Bool) (hC : AO2 n C)
    (hr : r < C.gates.length) (hb : b < n + r) (hi : i < r)
    (hout : C.output < n + C.gates.length)
    (hbel : wv n C x (n + i) = true → wv n C x C.output = true)
    (h0 : wv n C x (n + i) = false → wv n C x (n + r) = wv n C x b) :
    wv n (V2 n C r b i) x (V2 n C r b i).output = wv n C x C.output := by
  have hC' := V2_AO2 n C r b i hC hr hb hi hout
  have hm : 0 < C.gates.length := by omega
  have e : (V2 n C r b i).output = n + (C.gates.length - 1) := by
    show n + C.gates.length - 1 = _
    omega
  rw [e, wv_rec n _ x (aob hC') (C.gates.length - 1) (by rw [V2_len]; omega),
    V2_top n C r b i hm]
  have hi' := V2_low n C r b i x hC hr hb hi hout (n + i) (by omega)
  dsimp only
  rw [eval_or_pair, hi']
  cases hv : wv n C x (n + i) with
  | true => rw [hbel hv]; simp
  | false =>
    rw [V2_same n C r b i x hC hr hb hi hout (h0 hv) C.output hout]; simp

lemma V1_fun_top (n : ℕ) (D : Circuit) (r c i y : ℕ) (x : Fin n → Bool) (hD : AO2 n D)
    (hr : r < D.gates.length - 1) (hc : c < n + r) (hi : i < r)
    (hout : D.output = n + (D.gates.length - 1))
    (htop : gateAt D (D.gates.length - 1) = ⟨GateOp.or, [y, n + i]⟩)
    (h0 : wv n D x (n + i) = false → wv n D x (n + r) = wv n D x c) :
    wv n (V1 n D r c) x (V1 n D r c).output = wv n D x D.output := by
  have hr' : r < D.gates.length := by omega
  have hE := V1_AO2 n D r c hD hr' hc
  have hlen : D.gates.length - 1 ≤ (V1 n D r c).gates.length := by rw [V1_len]
  have hred := V1_red n D r c
  show wv n (V1 n D r c) x (tau n r c D.output) = wv n D x D.output
  cases hv : wv n D x (n + i) with
  | false =>
    exact (transfer_eq n D _ r c x (aob hD) (aob hE) hr' hc hlen hred D.output (by omega)
      (fun _ => h0 hv)).symm
  | true =>
    have e1 : wv n D x D.output = true := by
      rw [hout, wv_rec n D x (aob hD) _ (by omega), htop]
      dsimp only
      rw [eval_or_pair, hv]; simp
    have e2 : tau n r c D.output = n + (D.gates.length - 2) := by
      rw [hout]; unfold tau; rw [if_neg (by omega), if_neg (by omega)]; omega
    have e3 : gateAt (V1 n D r c) (D.gates.length - 2) =
        ⟨GateOp.or, [tau n r c y, n + i]⟩ := by
      rw [V1_gate n D r c _ (by omega)]
      have hrho : rho r (D.gates.length - 2) = D.gates.length - 1 := by
        unfold rho; rw [if_neg (by omega)]; omega
      rw [hrho, htop]
      simp [tau_low n r c (n + i) (by omega)]
    have e4 : wv n (V1 n D r c) x (n + i) = true := by
      have h := transfer_eq n D _ r c x (aob hD) (aob hE) hr' hc hlen hred (n + i) (by omega)
        (fun h => absurd h (by omega))
      rw [tau_low n r c (n + i) (by omega)] at h
      rw [← h, hv]
    rw [e1, e2, wv_rec n _ x (aob hE) _ (by rw [V1_len]; omega), e3]
    dsimp only
    rw [eval_or_pair, e4]; simp

lemma inCone_trans (n : ℕ) (C : Circuit) (a k : ℕ) (hak : InCone n C a k) :
    ∀ j, InCone n C k j → InCone n C a j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro h
    rw [inCone_iff] at h
    obtain ⟨h0, k2, hk2, hin, h3 | h3⟩ := h
    · subst h3
      rw [inCone_iff]
      exact ⟨h0, k, hk2, hin, Or.inr hak⟩
    · rw [inCone_iff]
      exact ⟨h0, k2, hk2, hin, Or.inr (ih k2 hk2 h3)⟩

lemma V2_cone (n : ℕ) (C : Circuit) (r c i : ℕ) (hC : AO2 n C) (hr : r < C.gates.length)
    (hc : c < n + r) (hcin : c ∈ (gateAt C r).inputs) (a' : ℕ) :
    ∀ b', b' < C.gates.length - 1 → InCone n (V2 n C r c i) a' b' →
      InCone n C (rho r a') (rho r b') := by
  intro b'
  induction b' using Nat.strong_induction_on with
  | _ b' ih =>
    intro hb' h
    rw [inCone_iff] at h
    obtain ⟨_, k', hk', hin, h3⟩ := h
    rw [V2_gate n C r c i b' hb'] at hin
    simp only [List.mem_map] at hin
    obtain ⟨w, hw, hwk⟩ := hin
    have hbm : rho r b' < C.gates.length := rho_lt r b' _ hr hb'
    have hwlt := (hC (rho r b') hbm).2.2 w hw
    have hrb : rho r b' ≤ b' + 1 := by unfold rho; split_ifs <;> omega
    have hrb2 : b' < r → rho r b' = b' := by intro h; unfold rho; rw [if_pos h]
    have hstep : InCone n C (rho r k') (rho r b') := by
      unfold tau at hwk
      by_cases h1 : w < n + r
      · rw [if_pos h1] at hwk
        have e : rho r k' = k' := by unfold rho; rw [if_pos (by omega)]
        rw [e, inCone_iff]
        refine ⟨hbm, k', by omega, ?_, Or.inl rfl⟩
        rw [← hwk]; exact hw
      · rw [if_neg h1] at hwk
        by_cases h2 : w = n + r
        · rw [if_pos h2] at hwk
          have e : rho r k' = k' := by unfold rho; rw [if_pos (by omega)]
          rw [e]
          have s1 : InCone n C k' r := by
            rw [inCone_iff]
            refine ⟨hr, k', by omega, ?_, Or.inl rfl⟩
            rw [← hwk]; exact hcin
          have s2 : InCone n C r (rho r b') := by
            rw [inCone_iff]
            refine ⟨hbm, r, by omega, ?_, Or.inl rfl⟩
            rw [← h2]; exact hw
          exact inCone_trans n C k' r s1 _ s2
        · rw [if_neg h2] at hwk
          have e : rho r k' = k' + 1 := by unfold rho; rw [if_neg (by omega)]
          rw [e, inCone_iff]
          refine ⟨hbm, k' + 1, by omega, ?_, Or.inl rfl⟩
          have e2 : n + (k' + 1) = w := by omega
          rw [e2]; exact hw
    rcases h3 with h3 | h3
    · rw [h3]; exact hstep
    · exact inCone_trans n C _ _ (ih k' hk' (by omega) h3) _ hstep

lemma V2_no_reader (n : ℕ) (C : Circuit) (r c i : ℕ) (hr : r < C.gates.length)
    (hi : i < r) (hci : c ≠ n + i)
    (huniq : ∀ k, k < C.gates.length → n + i ∈ (gateAt C k).inputs → k = r) :
    ∀ k', k' < C.gates.length - 1 → n + i ∉ (gateAt (V2 n C r c i) k').inputs := by
  intro k' hk' hin
  rw [V2_gate n C r c i k' hk'] at hin
  simp only [List.mem_map] at hin
  obtain ⟨w, hw, hwk⟩ := hin
  have hbm : rho r k' < C.gates.length := rho_lt r k' _ hr hk'
  have hne : rho r k' ≠ r := by unfold rho; split_ifs <;> omega
  unfold tau at hwk
  by_cases h1 : w < n + r
  · rw [if_pos h1] at hwk
    rw [hwk] at hw
    exact hne (huniq _ hbm hw)
  · rw [if_neg h1] at hwk
    by_cases h2 : w = n + r
    · rw [if_pos h2] at hwk
      exact hci hwk
    · rw [if_neg h2] at hwk
      omega

lemma V2_no_cone (n : ℕ) (C : Circuit) (r c i : ℕ) (hr : r < C.gates.length)
    (hi : i < r) (hci : c ≠ n + i)
    (huniq : ∀ k, k < C.gates.length → n + i ∈ (gateAt C k).inputs → k = r) :
    ∀ j', j' < C.gates.length - 1 → ¬ InCone n (V2 n C r c i) i j' := by
  intro j' hj' h
  obtain ⟨r', _, _, hrin, h4⟩ := inCone_reader n _ i j' h
  have hr'j : r' ≤ j' := by
    rcases h4 with h4 | h4
    · omega
    · have := (inCone_lt n _ r' j' h4).1
      omega
  exact V2_no_reader n C r c i hr hi hci huniq r' (by omega) hrin


lemma rho_inj (r : ℕ) : Function.Injective (rho r) := by
  intro a b h
  unfold rho at h
  split_ifs at h <;> omega

lemma rho_ne (r k : ℕ) : rho r k ≠ r := by
  unfold rho; split_ifs <;> omega

lemma rho_surj (r k m : ℕ) (hr : r < m) (hk : k < m) (hne : k ≠ r) : ∃ k', k' < m - 1 ∧ rho r k' = k := by
  by_cases h : k < r
  · exact ⟨k, by omega, by unfold rho; rw [if_pos h]⟩
  · exact ⟨k - 1, by omega, by unfold rho; rw [if_neg (by omega)]; omega⟩

lemma wires_len (n : ℕ) (C : Circuit) (x : Fin n → Bool) :
    (C.wires (List.ofFn x)).length = n + C.gates.length := by
  rw [wires_eq, foldl_len, List.length_ofFn]

lemma out_lt (n : ℕ) (C : Circuit) (x : Fin n → Bool) (h : wv n C x C.output = true) :
    C.output < n + C.gates.length := by
  by_contra hge
  unfold wv at h
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [wires_len]; omega)] at h
  simp at h

lemma card_pairs_rho (m r : ℕ) (hr : r < m) (P Q : ℕ → ℕ → Prop)
    [DecidablePred (fun p : ℕ × ℕ => P p.1 p.2)] [DecidablePred (fun p : ℕ × ℕ => Q p.1 p.2)]
    (hQP : ∀ a' b', a' < m → b' < m → Q a' b' →
      a' < m - 1 ∧ b' < m - 1 ∧ P (rho r a') (rho r b'))
    (i j : ℕ) (hi : i < m) (hj : j < m) (hP : P i j)
    (hne : ∀ a' b', Q a' b' → ¬ (rho r a' = i ∧ rho r b' = j)) :
    ((Finset.range m ×ˢ Finset.range m).filter (fun p : ℕ × ℕ => Q p.1 p.2)).card <
      ((Finset.range m ×ˢ Finset.range m).filter (fun p : ℕ × ℕ => P p.1 p.2)).card := by
  have hinj : Function.Injective (fun p : ℕ × ℕ => (rho r p.1, rho r p.2)) := by
    intro p q h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (rho_inj r h.1) (rho_inj r h.2)
  rw [← Finset.card_image_of_injective _ hinj]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨(i, j), ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨⟨hi, hj⟩, hP⟩
    · intro hmem
      rw [Finset.mem_image] at hmem
      obtain ⟨⟨a', b'⟩, hab, heq⟩ := hmem
      rw [Finset.mem_filter] at hab
      simp only [Prod.mk.injEq] at heq
      exact hne a' b' hab.2 heq
  · intro p hp
    rw [Finset.mem_image] at hp
    obtain ⟨⟨a', b'⟩, hab, rfl⟩ := hp
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hab
    obtain ⟨h1, h2, h3⟩ := hQP a' b' hab.1.1 hab.1.2 hab.2
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨⟨rho_lt r a' m hr h1, rho_lt r b' m hr h2⟩, h3⟩

lemma pairs_lt (n : ℕ) (C C' : Circuit) (r i j : ℕ) (hr : r < C.gates.length) (hir : i < r)
    (hlen : C'.gates.length = C.gates.length)
    (hops : ∀ k', k' < C.gates.length - 1 → (gateAt C' k').op = (gateAt C (rho r k')).op)
    (htop : (gateAt C' (C.gates.length - 1)).op = GateOp.or)
    (hcone : ∀ a' b', b' < C.gates.length - 1 → InCone n C' a' b' →
        InCone n C (rho r a') (rho r b'))
    (hno : ∀ j', j' < C.gates.length - 1 → ¬ InCone n C' i j')
    (hi : (gateAt C i).op = GateOp.and) (hj : (gateAt C j).op = GateOp.and)
    (hij : InCone n C i j)
    [DecidablePred (fun p : ℕ × ℕ => (gateAt C p.1).op = GateOp.and ∧
      (gateAt C p.2).op = GateOp.and ∧ InCone n C p.1 p.2)]
    [DecidablePred (fun p : ℕ × ℕ => (gateAt C' p.1).op = GateOp.and ∧
      (gateAt C' p.2).op = GateOp.and ∧ InCone n C' p.1 p.2)] :
    ((Finset.range C'.gates.length ×ˢ Finset.range C'.gates.length).filter
      (fun p : ℕ × ℕ => (gateAt C' p.1).op = GateOp.and ∧
        (gateAt C' p.2).op = GateOp.and ∧ InCone n C' p.1 p.2)).card <
    ((Finset.range C.gates.length ×ˢ Finset.range C.gates.length).filter
      (fun p : ℕ × ℕ => (gateAt C p.1).op = GateOp.and ∧
        (gateAt C p.2).op = GateOp.and ∧ InCone n C p.1 p.2)).card := by
  rw [hlen]
  have hjm := (inCone_lt n C i j hij)
  refine card_pairs_rho C.gates.length r hr
    (fun a b => (gateAt C a).op = GateOp.and ∧ (gateAt C b).op = GateOp.and ∧ InCone n C a b)
    (fun a b => (gateAt C' a).op = GateOp.and ∧ (gateAt C' b).op = GateOp.and ∧
      InCone n C' a b) ?_ i j (by omega) hjm.2 ⟨hi, hj, hij⟩ ?_
  · rintro a' b' _ hb' ⟨ha, hb, hab⟩
    have hb'' : b' < C.gates.length - 1 := by
      rcases Nat.lt_or_ge b' (C.gates.length - 1) with h | h
      · exact h
      · have e : b' = C.gates.length - 1 := by omega
        rw [e, htop] at hb
        exact absurd hb (by simp)
    have ha' := (inCone_lt n C' a' b' hab).1
    have ha'' : a' < C.gates.length - 1 := by omega
    refine ⟨ha'', hb'', ?_, ?_, hcone a' b' hb'' hab⟩
    · rw [← hops a' ha'']; exact ha
    · rw [← hops b' hb'']; exact hb
  · rintro a' b' ⟨_, hb, hab⟩ ⟨h1, _⟩
    have hb'' : b' < C.gates.length - 1 := by
      rcases Nat.lt_or_ge b' (C.gates.length - 1) with h | h
      · exact h
      · have hb3 := (inCone_lt n C' a' b' hab).2
        have e : b' = C.gates.length - 1 := by omega
        rw [e, htop] at hb
        exact absurd hb (by simp)
    have e : rho r i = i := by unfold rho; rw [if_pos hir]
    have e2 : a' = i := rho_inj r (h1.trans e.symm)
    rw [e2] at hab
    exact hno b' hb'' hab

lemma pairs_lt2 (n : ℕ) (C C' : Circuit) (r i j : ℕ) (hr : r < C.gates.length) (hir : i < r)
    (hlen : C'.gates.length = C.gates.length)
    (hops : ∀ k', k' < C.gates.length - 1 → (gateAt C' k').op = (gateAt C (rho r k')).op)
    (htop : (gateAt C' (C.gates.length - 1)).op = GateOp.or)
    (hcone : ∀ a' b', b' < C.gates.length - 1 → InCone n C' a' b' →
        InCone n C (rho r a') (rho r b'))
    (hno : ∀ j', j' < C.gates.length - 1 → ¬ InCone n C' i j')
    (hi : (gateAt C i).op = GateOp.and) (hj : (gateAt C j).op = GateOp.and)
    (hij : InCone n C i j)
    (T T' : Finset (ℕ × ℕ))
    (hT : ∀ p : ℕ × ℕ, p ∈ T ↔ (p.1 < C.gates.length ∧ p.2 < C.gates.length) ∧
      (gateAt C p.1).op = GateOp.and ∧ (gateAt C p.2).op = GateOp.and ∧ InCone n C p.1 p.2)
    (hT' : ∀ p : ℕ × ℕ, p ∈ T' ↔ (p.1 < C'.gates.length ∧ p.2 < C'.gates.length) ∧
      (gateAt C' p.1).op = GateOp.and ∧ (gateAt C' p.2).op = GateOp.and ∧
        InCone n C' p.1 p.2) :
    T'.card < T.card := by
  classical
  have e : T = (Finset.range C.gates.length ×ˢ Finset.range C.gates.length).filter
      (fun p : ℕ × ℕ => (gateAt C p.1).op = GateOp.and ∧
        (gateAt C p.2).op = GateOp.and ∧ InCone n C p.1 p.2) := by
    ext p
    rw [hT, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  have e' : T' = (Finset.range C'.gates.length ×ˢ Finset.range C'.gates.length).filter
      (fun p : ℕ × ℕ => (gateAt C' p.1).op = GateOp.and ∧
        (gateAt C' p.2).op = GateOp.and ∧ InCone n C' p.1 p.2) := by
    ext p
    rw [hT', Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  rw [e, e']
  exact pairs_lt n C C' r i j hr hir hlen hops htop hcone hno hi hj hij

lemma reader_or (n : ℕ) (C : Circuit) (hC : AO2 n C) (hout : C.output < n + C.gates.length)
    (i r : ℕ) (hr : r < C.gates.length)
    (hmin : ∀ D : Circuit, AO2 n D →
      (∀ x, (wv n C x (n + i) = true → wv n C x C.output = true) →
        wv n D x D.output = wv n C x C.output) → C.gates.length ≤ D.gates.length)
    (hin : n + i ∈ (gateAt C r).inputs) :
    (gateAt C r).op = GateOp.or ∧ ∃ c, c ≠ n + i ∧ c < n + r ∧
      ((gateAt C r).inputs = [n + i, c] ∨ (gateAt C r).inputs = [c, n + i]) := by
  obtain ⟨hop, ⟨a, c0, hab⟩, hlt⟩ := hC r hr
  have hir : n + i < n + r := hlt _ hin
  have hin' : n + i = a ∨ n + i = c0 := by rw [hab] at hin; simpa using hin
  by_contra hcon
  have key : ∀ x, wv n C x (n + i) = false → wv n C x (n + r) = false := by
    intro x hx
    rw [wv_rec n C x (aob hC) r hr, hab]
    rcases hop with hop | hop
    · rw [hop, eval_and_pair]
      rcases hin' with h | h
      · rw [← h, hx]; rfl
      · rw [← h, hx]; simp
    · rw [hop, eval_or_pair]
      have ha : a = n + i := by
        by_contra hne
        apply hcon
        refine ⟨hop, a, hne, hlt a (by rw [hab]; simp), ?_⟩
        rcases hin' with h | h
        · exact absurd h.symm hne
        · right; rw [hab, h]
      have hc : c0 = n + i := by
        by_contra hne
        apply hcon
        refine ⟨hop, c0, hne, hlt c0 (by rw [hab]; simp), ?_⟩
        left; rw [hab, ha]
      rw [ha, hc, hx]; rfl
  have hfun : ∀ x, (wv n C x (n + i) = true → wv n C x C.output = true) →
      wv n (V1 n C r (n + i)) x (V1 n C r (n + i)).output = wv n C x C.output :=
    fun x hb => V1_fun n C r (n + i) x hC hr hir hout hb (key x)
  have hle := hmin _ (V1_AO2 n C r (n + i) hC hr hir) hfun
  rw [V1_len] at hle
  omega

lemma reader_unique (n : ℕ) (C : Circuit) (hC : AO2 n C)
    (hout : C.output < n + C.gates.length) (i r1 r2 : ℕ) (h12 : r1 < r2)
    (hr2 : r2 < C.gates.length)
    (hmin : ∀ D : Circuit, AO2 n D →
      (∀ x, (wv n C x (n + i) = true → wv n C x C.output = true) →
        wv n D x D.output = wv n C x C.output) → C.gates.length ≤ D.gates.length)
    (hin1 : n + i ∈ (gateAt C r1).inputs) (hin2 : n + i ∈ (gateAt C r2).inputs) : False := by
  have hr1 : r1 < C.gates.length := by omega
  obtain ⟨hop1, c1, hc1, hc1lt, hi1⟩ := reader_or n C hC hout i r1 hr1 hmin hin1
  obtain ⟨hop2, c2, hc2, hc2lt, hi2⟩ := reader_or n C hC hout i r2 hr2 hmin hin2
  have hir1 : i < r1 := by have := (hC r1 hr1).2.2 _ hin1; omega
  have hir2 : i < r2 := by omega
  have k2 : ∀ x, wv n C x (n + i) = false → wv n C x (n + r2) = wv n C x c2 := by
    intro x hx
    rw [wv_rec n C x (aob hC) r2 hr2, hop2]
    rcases hi2 with h | h
    · rw [h, eval_or_pair, hx]; rfl
    · rw [h, eval_or_pair, hx]; simp
  have k1 : ∀ x, wv n C x (n + i) = false → wv n C x (n + r1) = wv n C x c1 := by
    intro x hx
    rw [wv_rec n C x (aob hC) r1 hr1, hop1]
    rcases hi1 with h | h
    · rw [h, eval_or_pair, hx]; rfl
    · rw [h, eval_or_pair, hx]; simp
  have hD : AO2 n (V2 n C r2 c2 i) := V2_AO2 n C r2 c2 i hC hr2 hc2lt hir2 hout
  have hDlen := V2_len n C r2 c2 i
  have hDfun : ∀ x, (wv n C x (n + i) = true → wv n C x C.output = true) →
      wv n (V2 n C r2 c2 i) x (V2 n C r2 c2 i).output = wv n C x C.output :=
    fun x hb => V2_out n C r2 c2 i x hC hr2 hc2lt hir2 hout hb (k2 x)
  have hDout : (V2 n C r2 c2 i).output = n + ((V2 n C r2 c2 i).gates.length - 1) := by
    rw [hDlen]
    show n + C.gates.length - 1 = n + (C.gates.length - 1)
    omega
  have hDtop : gateAt (V2 n C r2 c2 i) ((V2 n C r2 c2 i).gates.length - 1) =
      ⟨GateOp.or, [tau n r2 c2 C.output, n + i]⟩ := by
    rw [hDlen]
    exact V2_top n C r2 c2 i (by omega)
  have h0 : ∀ x, wv n (V2 n C r2 c2 i) x (n + i) = false →
      wv n (V2 n C r2 c2 i) x (n + r1) = wv n (V2 n C r2 c2 i) x c1 := by
    intro x hx
    rw [V2_low n C r2 c2 i x hC hr2 hc2lt hir2 hout (n + i) (by omega)] at hx
    rw [V2_low n C r2 c2 i x hC hr2 hc2lt hir2 hout (n + r1) (by omega),
      V2_low n C r2 c2 i x hC hr2 hc2lt hir2 hout c1 (by omega)]
    exact k1 x hx
  have hEfun : ∀ x, (wv n C x (n + i) = true → wv n C x C.output = true) →
      wv n (V1 n (V2 n C r2 c2 i) r1 c1) x (V1 n (V2 n C r2 c2 i) r1 c1).output =
      wv n C x C.output := fun x hb =>
    (V1_fun_top n (V2 n C r2 c2 i) r1 c1 i (tau n r2 c2 C.output) x hD (by rw [hDlen]; omega)
      hc1lt hir1 hDout hDtop (h0 x)).trans (hDfun x hb)
  have hle := hmin _ (V1_AO2 n (V2 n C r2 c2 i) r1 c1 hD (by rw [hDlen]; omega) hc1lt) hEfun
  rw [V1_len, hDlen] at hle
  omega

lemma step3_core (n : ℕ) (C : Circuit) (hC : AO2 n C) (hout : C.output < n + C.gates.length)
    (i j : ℕ)
    (hmin : ∀ D : Circuit, AO2 n D →
      (∀ x, (wv n C x (n + i) = true → wv n C x C.output = true) →
        wv n D x D.output = wv n C x C.output) → C.gates.length ≤ D.gates.length)
    (hcone : InCone n C i j) :
    ∃ r c, r < C.gates.length ∧ i < r ∧ c < n + r ∧ c ≠ n + i ∧ c ∈ (gateAt C r).inputs ∧
      (gateAt C r).op = GateOp.or ∧
      (∀ k, k < C.gates.length → n + i ∈ (gateAt C k).inputs → k = r) ∧
      (∀ x, wv n C x (n + i) = false → wv n C x (n + r) = wv n C x c) := by
  obtain ⟨r, hr, hir, hrin, _⟩ := inCone_reader n C i j hcone
  obtain ⟨hop, c, hc, hclt, hi⟩ := reader_or n C hC hout i r hr hmin hrin
  refine ⟨r, c, hr, hir, hclt, hc, ?_, hop, ?_, ?_⟩
  · rcases hi with h | h <;> rw [h] <;> simp
  · intro k hk hkin
    rcases Nat.lt_trichotomy k r with h | h | h
    · exact (reader_unique n C hC hout i k r h hr hmin hkin hrin).elim
    · exact h
    · exact (reader_unique n C hC hout i r k h hk hmin hrin hkin).elim
  · intro x hx
    rw [wv_rec n C x (aob hC) r hr, hop]
    rcases hi with h | h
    · rw [h, eval_or_pair, hx]; rfl
    · rw [h, eval_or_pair, hx]; simp

lemma lift_abs (n : ℕ) (C : Circuit) (hC : AO2 n C) (hout : C.output < n + C.gates.length)
    (i j : ℕ)
    (hmin : ∀ D : Circuit, AO2 n D →
      (∀ x, (wv n C x (n + i) = true → wv n C x C.output = true) →
        wv n D x D.output = wv n C x C.output) → C.gates.length ≤ D.gates.length)
    (hi : (gateAt C i).op = GateOp.and) (hj : (gateAt C j).op = GateOp.and)
    (hcone : InCone n C i j) :
    ∃ D : Circuit, AO2 n D ∧ D.gates.length = C.gates.length ∧
      (∀ x, (wv n C x (n + i) = true → wv n C x C.output = true) →
        wv n D x D.output = wv n C x C.output) ∧
      PEqualNP.TopForm.andPairs n D < PEqualNP.TopForm.andPairs n C := by
  obtain ⟨r, c, hr, hir, hclt, hci, hcin, hop, huniq, h0⟩ :=
    step3_core n C hC hout i j hmin hcone
  refine ⟨V2 n C r c i, V2_AO2 n C r c i hC hr hclt hir hout, V2_len n C r c i,
    fun x hb => V2_out n C r c i x hC hr hclt hir hout hb (h0 x), ?_⟩
  unfold PEqualNP.TopForm.andPairs
  refine pairs_lt2 n C (V2 n C r c i) r i j hr hir (V2_len n C r c i) ?_ ?_ ?_ ?_ hi hj hcone
    _ _ ?_ ?_
  · intro k' hk'
    rw [V2_gate n C r c i k' hk']
  · rw [V2_top n C r c i (by omega)]
  · intro a' b' hb' h
    exact V2_cone n C r c i hC hr hclt hcin a' b' hb' h
  · exact V2_no_cone n C r c i hr hir hci huniq
  · intro p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  · intro p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]

lemma ofFn_of_len (L : List Bool) : ∀ (m : ℕ), L.length = m →
    ∃ x : Fin m → Bool, List.ofFn x = L := by
  intro m hm
  subst hm
  exact ⟨L.get, List.ofFn_get L⟩

lemma AO2_mono {n : ℕ} {C : Circuit} (h : AO2 n C) : Monotone2 C := by
  intro g hg
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hg
  have e := gateAt_eq C k hk
  obtain ⟨h1, ⟨a, b, h2⟩, _⟩ := h k hk
  rw [e] at h1 h2
  refine ⟨?_, by rw [h2]; simp⟩
  rcases h1 with h1 | h1
  · exact Or.inl h1
  · exact Or.inr h1

lemma to_AO2 (C : Circuit) (hmono : Monotone2 C) (hrb : ReadsBack 27 C)
    (h2 : ∀ g ∈ C.gates, ¬ g.inputs.length < 2) : AO2 27 C := by
  intro k hk
  have e := gateAt_eq C k hk
  have hmem : C.gates[k] ∈ C.gates := List.getElem_mem hk
  have hl := legal_of C hmono _ hmem
  have h3 := h2 _ hmem
  refine ⟨by rw [e]; exact hl.1, ?_, hrb k hk⟩
  rw [e]
  have h4 : (C.gates[k]).inputs.length = 2 := by
    have := hl.2
    omega
  exact List.length_eq_two.mp h4

theorem improve (A R : List Bool → Prop) (hA : ∀ L, A L → L.length = 27)
    (hR : ∀ L, R L → L.length = 27) (hAne : ∃ L, A L) (hRne : ∃ L, R L)
    (C : Circuit) (hmono : Monotone2 C) (hrb : ReadsBack 27 C)
    (hacc : ∀ L, A L → C.eval L = true) (hrej : ∀ L, R L → C.eval L = false)
    (i j : ℕ) (hi : (gateAt C i).op = GateOp.and) (hj : (gateAt C j).op = GateOp.and)
    (hij : InCone 27 C i j)
    (hB : ∀ L, R L → (C.wires L).getD (27 + i) false = false) :
    ∃ D : Circuit, Monotone2 D ∧ ReadsBack 27 D ∧ ((∀ L, A L → D.eval L = true) ∧
      ∀ L, R L → D.eval L = false) ∧
      (D.size < C.size ∨ D.size = C.size ∧
        PEqualNP.TopForm.andPairs 27 D < PEqualNP.TopForm.andPairs 27 C) := by
  by_cases hsm : ∃ D : Circuit, Monotone2 D ∧ ReadsBack 27 D ∧
      ((∀ L, A L → D.eval L = true) ∧ ∀ L, R L → D.eval L = false) ∧ D.size < C.size
  · obtain ⟨D, h1, h2, h3, h4⟩ := hsm
    exact ⟨D, h1, h2, h3, Or.inl h4⟩
  · have hne : ∃ x y : List Bool, x.length = 27 ∧ y.length = 27 ∧ C.eval x = true ∧
        C.eval y = false := by
      obtain ⟨La, ha⟩ := hAne
      obtain ⟨Lr, hr⟩ := hRne
      exact ⟨La, Lr, hA _ ha, hR _ hr, hacc _ ha, hrej _ hr⟩
    have hC : AO2 27 C := by
      apply to_AO2 C hmono hrb
      intro g hg hlt
      obtain ⟨C', m1, m2, heq, hsz⟩ := short_case C hmono hrb hne ⟨g, hg, Or.inl hlt⟩
      apply hsm
      refine ⟨C', m1, m2, ⟨?_, ?_⟩, hsz⟩
      · intro L hL
        rw [heq L (hA L hL)]
        exact hacc L hL
      · intro L hL
        rw [heq L (hR L hL)]
        exact hrej L hL
    have hbelA : ∀ x : Fin 27 → Bool, A (List.ofFn x) →
        (wv 27 C x (27 + i) = true → wv 27 C x C.output = true) := by
      intro x hL _
      exact hacc _ hL
    have hbelR : ∀ x : Fin 27 → Bool, R (List.ofFn x) →
        (wv 27 C x (27 + i) = true → wv 27 C x C.output = true) := by
      intro x hL hv
      have h1 : wv 27 C x (27 + i) = false := hB _ hL
      rw [h1] at hv
      exact absurd hv (by simp)
    have tg : ∀ D : Circuit, AO2 27 D →
        (∀ x, (wv 27 C x (27 + i) = true → wv 27 C x C.output = true) →
          wv 27 D x D.output = wv 27 C x C.output) →
        ((∀ L, A L → D.eval L = true) ∧ ∀ L, R L → D.eval L = false) := by
      intro D _ hf
      constructor
      · intro L hL
        obtain ⟨x, hx⟩ := ofFn_of_len L 27 (hA L hL)
        subst hx
        have h1 := hf x (hbelA x hL)
        have h2 : wv 27 C x C.output = true := hacc _ hL
        show wv 27 D x D.output = true
        rw [h1]
        exact h2
      · intro L hL
        obtain ⟨x, hx⟩ := ofFn_of_len L 27 (hR L hL)
        subst hx
        have h1 := hf x (hbelR x hL)
        have h2 : wv 27 C x C.output = false := hrej _ hL
        show wv 27 D x D.output = false
        rw [h1]
        exact h2
    have hmin : ∀ D : Circuit, AO2 27 D →
        (∀ x, (wv 27 C x (27 + i) = true → wv 27 C x C.output = true) →
          wv 27 D x D.output = wv 27 C x C.output) → C.gates.length ≤ D.gates.length := by
      intro D hD hf
      by_contra hlt
      apply hsm
      refine ⟨D, AO2_mono hD, (fun k hk => (hD k hk).2.2), tg D hD hf, ?_⟩
      show D.gates.length < C.gates.length
      omega
    have hout : C.output < 27 + C.gates.length := by
      obtain ⟨La, ha⟩ := hAne
      obtain ⟨x, hx⟩ := ofFn_of_len La 27 (hA La ha)
      subst hx
      exact out_lt 27 C x (hacc _ ha)
    obtain ⟨D, hD, hlen, hf, hp⟩ := lift_abs 27 C hC hout i j hmin hi hj hij
    exact ⟨D, AO2_mono hD, (fun k hk => (hD k hk).2.2), tg D hD hf, Or.inr ⟨hlen, hp⟩⟩


def fits (A R : List Bool→Prop) (C : Circuit) : Prop :=
  Monotone2 C ∧ ReadsBack 27 C ∧ (∀x,A x → C.eval x=true) ∧ ∀x,R x → C.eval x=false

theorem necessary (A R : List Bool → Prop) (al : ∀x,A x → x.length=27)
    (rl : ∀x,R x → x.length=27) (atleast : ∃x,A x) (rsome : ∃x,R x) (C : Circuit) (hc : fits A R C) :
    ∃ E : Circuit, fits A R E ∧ E.size≤C.size ∧
      (∀D : Circuit,fits A R D → E.size≤D.size) ∧
      ∀ i j : ℕ, (gateAt E i).op=.and → (gateAt E j).op=.and → InCone 27 E i j →
        ∃x, R x ∧ (E.wires x).getD (27+i) false=true := by
  classical
  let F (k : Nat) := ∃ D : Circuit,fits A R D ∧ D.size=k
  have someF : ∃k,F k := ⟨C.size,C,hc,rfl⟩
  let m := Nat.find someF
  obtain ⟨D,hd,sz⟩ := (show F m from Nat.find_spec someF)
  let P (k : Nat) := ∃ D : Circuit,fits A R D ∧ D.size=m ∧ PEqualNP.TopForm.andPairs 27 D=k
  have someP : ∃k,P k := ⟨_,D,hd,sz,rfl⟩
  obtain ⟨E,he,es,eq⟩ := (show P (Nat.find someP) from Nat.find_spec someP)
  have lo (K : Circuit) (hk : fits A R K) : E.size≤K.size := by
    rw [es]; exact Nat.find_min' someF ⟨K,hk,rfl⟩
  refine ⟨E,he,lo C hc,lo,?_⟩
  intro i j hi hj hcone
  by_contra! neg
  have absent (x : List Bool) (hx : R x) : (E.wires x).getD (27+i) false=false := by
    cases v : (E.wires x).getD (27+i) false with
    | false => rfl
    | true => exact False.elim (by have := neg x hx; simp_all)
  obtain ⟨K,hm,hb,⟨a,r⟩,ord⟩ := improve A R al rl atleast rsome E he.1 he.2.1 he.2.2.1 he.2.2.2 i j hi hj hcone absent
  have hk : fits A R K := ⟨hm,hb,a,r⟩
  rcases ord with h|⟨hl,hp⟩
  · exact (Nat.not_lt_of_ge (lo K hk)) h
  · have card := Nat.find_min' someP (show P (PEqualNP.TopForm.andPairs 27 K) from ⟨K,hk,hl.trans es,rfl⟩)
    omega
end PEqualNP.Outside.L_meta_17820.Nested
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the local NormalizedExtraction proof documented by WH3EL5 in pull request 5091.
-- The flat-circuit count and clean-gate contraction adapt willakone's proofs in pull requests 4283 and 4314.

-- Flat-circuit counting from L-meta-2059.
namespace PEqualNP.Outside.L_meta_17820.Flat

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover


def wf (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem eval_eq (gs : List Gate) (o : ℕ) (x : List Bool) :
    Circuit.eval ⟨gs, o⟩ x = (wf gs x).getD o false := rfl

theorem wf_snoc (gs : List Gate) (g : Gate) (w : List Bool) :
    wf (gs ++ [g]) w = wf gs w ++ [g.op.eval (g.inputs.map fun i => (wf gs w).getD i false)] := by
  simp [wf, List.foldl_append]

theorem wf_len (gs : List Gate) : ∀ w : List Bool, (wf gs w).length = w.length + gs.length := by
  induction gs with
  | nil => intro w; simp [wf]
  | cons g gs ih =>
    intro w
    have := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    simp only [wf, List.foldl_cons] at this ⊢
    rw [this]; simp; omega

theorem wf_keep (gs : List Gate) : ∀ (w : List Bool) (i : ℕ), i < w.length →
    (wf gs w).getD i false = w.getD i false := by
  induction gs with
  | nil => intro w i _; rfl
  | cons g gs ih =>
    intro w i hi
    have := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) i (by simp; omega)
    simp only [wf, List.foldl_cons] at this ⊢
    rw [this]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem wf_prefix (pre post : List Gate) (w : List Bool) (i : ℕ)
    (hi : i < w.length + pre.length) :
    (wf (pre ++ post) w).getD i false = (wf pre w).getD i false := by
  have : wf (pre ++ post) w = wf post (wf pre w) := by simp [wf, List.foldl_append]
  rw [this]
  exact wf_keep post _ i (by rw [wf_len]; exact hi)

theorem getD_snoc_lt (L : List Bool) (a : Bool) (w : ℕ) (h : w < L.length) :
    (L ++ [a]).getD w false = L.getD w false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_snoc_eq (L : List Bool) (a : Bool) : (L ++ [a]).getD L.length false = a := by
  simp [List.getD_eq_getElem?_getD]

theorem getD_snoc_gt (L : List Bool) (a : Bool) (w : ℕ) (h : L.length < w) :
    (L ++ [a]).getD w false = false := by
  rw [List.getD_eq_default]; simp; omega


theorem wire_take (gates : List Gate) (X : List Bool) (k i : ℕ) (hi : i < X.length + k)
    (hk : k ≤ gates.length) :
    (wf gates X).getD i false = (wf (gates.take k) X).getD i false := by
  conv_lhs => rw [← List.take_append_drop k gates]
  exact wf_prefix _ _ _ _ (by rw [List.length_take, Nat.min_eq_left hk]; exact hi)

theorem gate_val (gates : List Gate) (X : List Bool) (k : ℕ) (hk : k < gates.length) :
    (wf gates X).getD (X.length + k) false
      = gates[k].op.eval (gates[k].inputs.map fun i => (wf (gates.take k) X).getD i false) := by
  rw [wire_take gates X (k + 1) _ (by omega) hk, List.take_succ_eq_append_getElem hk, wf_snoc]
  have := getD_snoc_eq (wf (gates.take k) X)
    (gates[k].op.eval (gates[k].inputs.map fun i => (wf (gates.take k) X).getD i false))
  rw [wf_len, List.length_take, Nat.min_eq_left (Nat.le_of_lt hk)] at this
  exact this

def val (gates : List Gate) {n : ℕ} (w : ℕ) (x : Fin n → Bool) : Bool :=
  (wf gates (List.ofFn x)).getD w false

theorem iv_eq (gates : List Gate) {n : ℕ} (x : Fin n → Bool) (k : ℕ) (hk : k ≤ gates.length)
    (i : ℕ) : (wf (gates.take k) (List.ofFn x)).getD i false = true ↔
      i < n + k ∧ val gates i x = true := by
  by_cases hi : i < n + k
  · rw [val, wire_take gates (List.ofFn x) k i (by simpa using hi) hk]
    simp [hi]
  · rw [List.getD_eq_default _ _ (by rw [wf_len, List.length_take, Nat.min_eq_left hk]; simp; omega)]
    simp [hi]

theorem val_and (gates : List Gate) {n : ℕ} (x : Fin n → Bool) (k : ℕ) (hk : k < gates.length)
    (hop : gates[k].op = GateOp.and) :
    val gates (n + k) x = true ↔ ∀ i ∈ gates[k].inputs, i < n + k ∧ val gates i x = true := by
  have := gate_val gates (List.ofFn x) k hk
  rw [List.length_ofFn] at this
  rw [val, this, hop]
  simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp, id]
  constructor
  · intro h i hi; exact (iv_eq gates x k (Nat.le_of_lt hk) i).1 (h i hi)
  · intro h i hi; exact (iv_eq gates x k (Nat.le_of_lt hk) i).2 (h i hi)

theorem val_or (gates : List Gate) {n : ℕ} (x : Fin n → Bool) (k : ℕ) (hk : k < gates.length)
    (hop : gates[k].op = GateOp.or) :
    val gates (n + k) x = true ↔ ∃ i ∈ gates[k].inputs, i < n + k ∧ val gates i x = true := by
  have := gate_val gates (List.ofFn x) k hk
  rw [List.length_ofFn] at this
  rw [val, this, hop]
  simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp, id]
  constructor
  · rintro ⟨i, hi, h⟩; exact ⟨i, hi, (iv_eq gates x k (Nat.le_of_lt hk) i).1 h⟩
  · rintro ⟨i, hi, h⟩; exact ⟨i, hi, (iv_eq gates x k (Nat.le_of_lt hk) i).2 h⟩

theorem val_input (gates : List Gate) {n : ℕ} (x : Fin n → Bool) (w : ℕ) (hw : w < n) :
    val gates w x = x ⟨w, hw⟩ := by
  rw [val, wf_keep gates _ w (by simpa using hw)]
  simp [List.getD_eq_getElem?_getD, hw]

theorem val_big (gates : List Gate) {n : ℕ} (x : Fin n → Bool) (w : ℕ)
    (hw : n + gates.length ≤ w) : val gates w x = false := by
  rw [val, List.getD_eq_default _ _ (by rw [wf_len]; simpa using hw)]

def Cl {n : ℕ} (gates : List Gate) (M : Finset (Fin n)) (c : Fin n → Bool) (τ : Fin n → Fin n → Bool)
    (i : Fin gates.length) (X : Finset (Fin n)) : Prop :=
  (gates.get i).op = GateOp.or → val gates (n + (i : ℕ)) c = false →
    ∀ a b : ℕ, (gates.get i).inputs = [a, b] → ∀ y ∈ M, ∀ y' ∈ M,
      (val gates a (τ y) = true ∨ val gates b (τ y) = true) →
      (val gates a (τ y') = true ∨ val gates b (τ y') = true) → (y ∈ X ↔ y' ∈ X)

def Con {n : ℕ} (gates : List Gate) (M : Finset (Fin n)) (c : Fin n → Bool) (τ : Fin n → Fin n → Bool)
    (k : ℕ) (X : Finset (Fin n)) : Prop :=
  ∀ i : Fin gates.length, (i : ℕ) < k → Cl gates M c τ i X

def Mrg {n : ℕ} (gates : List Gate) (M : Finset (Fin n)) (c : Fin n → Bool) (τ : Fin n → Fin n → Bool)
    (g : Fin gates.length) : Prop :=
  (gates.get g).op = GateOp.or ∧ val gates (n + (g : ℕ)) c = false ∧
    ∃ w1 w2 : ℕ, (gates.get g).inputs = [w1, w2] ∧ ∃ r ∈ M, ∃ r' ∈ M,
      val gates w1 (τ r) = true ∧ val gates w2 (τ r') = true ∧
      ∃ X : Finset (Fin n), r ∈ X ∧ r' ∉ X ∧ Con gates M c τ (g : ℕ) X

theorem single {n : ℕ} (gates : List Gate) (M : Finset (Fin n)) (c : Fin n → Bool)
    (τ : Fin n → Fin n → Bool)
    (hτ : ∀ p ∈ M, ∀ v, τ p v = true → v = p)
    (legal : ∀ g ∈ gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2)
    (hin : ∀ i : Fin gates.length, ∀ a ∈ (gates.get i).inputs, a < n + (i : ℕ))
    (k : ℕ) (hk : k ≤ gates.length) (X : Finset (Fin n)) (hX : Con gates M c τ k X) :
    ∀ w, w < n + k → val gates w c = false → ∀ y ∈ M, ∀ y' ∈ M,
      val gates w (τ y) = true → val gates w (τ y') = true → (y ∈ X ↔ y' ∈ X) := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw hwc y hy y' hy' h1 h2
    by_cases hwn : w < n
    · rw [val_input gates _ w hwn] at h1 h2
      have e1 := hτ y hy _ h1
      have e2 := hτ y' hy' _ h2
      rw [← e1, ← e2]
    · have hi : w - n < gates.length := by omega
      have he : n + (w - n) = w := by omega
      rw [← he] at hwc h1 h2
      have hinp : ∀ a ∈ gates[w - n].inputs, a < n + (w - n) :=
        hin ⟨w - n, hi⟩
      have hlen := (legal gates[w - n] (List.getElem_mem hi)).2
      rcases (legal gates[w - n] (List.getElem_mem hi)).1 with ha | ho
      · have hex : ∃ j ∈ gates[w - n].inputs, val gates j c = false := by
          by_contra hne
          have hall : val gates (n + (w - n)) c = true := by
            apply (val_and gates c (w - n) hi ha).2
            intro j hj
            refine ⟨hinp j hj, ?_⟩
            cases hv : val gates j c with
            | true => rfl
            | false => exact absurd ⟨j, hj, hv⟩ hne
          rw [hall] at hwc
          exact Bool.noConfusion hwc
        obtain ⟨j, hj, hjc⟩ := hex
        have hjlt := hinp j hj
        exact ih j (by omega) (by omega) hjc y hy y' hy'
          ((val_and gates (τ y) (w - n) hi ha).1 h1 j hj).2
          ((val_and gates (τ y') (w - n) hi ha).1 h2 j hj).2
      · have hall : ∀ j ∈ gates[w - n].inputs, val gates j c = false := by
          intro j hj
          cases hv : val gates j c with
          | false => rfl
          | true =>
            have ht : val gates (n + (w - n)) c = true :=
              (val_or gates c (w - n) hi ho).2 ⟨j, hj, hinp j hj, hv⟩
            rw [ht] at hwc
            exact Bool.noConfusion hwc
        obtain ⟨j1, hj1, _, hv1⟩ := (val_or gates (τ y) (w - n) hi ho).1 h1
        obtain ⟨j2, hj2, _, hv2⟩ := (val_or gates (τ y') (w - n) hi ho).1 h2
        rcases hinpe : gates[w - n].inputs with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
        · rw [hinpe] at hj1
          simp at hj1
        · rw [hinpe] at hj1 hj2
          have e1 : j1 = a := by simpa using hj1
          have e2 : j2 = a := by simpa using hj2
          rw [e1] at hv1
          rw [e2] at hv2
          have hjlt := hinp a (by rw [hinpe]; simp)
          exact ih a (by omega) (by omega) (hall a (by rw [hinpe]; simp)) y hy y' hy' hv1 hv2
        · rw [hinpe] at hj1 hj2
          have d1 : val gates a (τ y) = true ∨ val gates b (τ y) = true := by
            rcases List.mem_pair.1 hj1 with e | e
            · subst e; exact Or.inl hv1
            · subst e; exact Or.inr hv1
          have d2 : val gates a (τ y') = true ∨ val gates b (τ y') = true := by
            rcases List.mem_pair.1 hj2 with e | e
            · subst e; exact Or.inl hv2
            · subst e; exact Or.inr hv2
          exact hX ⟨w - n, hi⟩ (by simp; omega) ho hwc a b hinpe y hy y' hy' d1 d2
        · rw [hinpe] at hlen
          simp at hlen

theorem con_succ {n : ℕ} (gates : List Gate) (M : Finset (Fin n)) (c : Fin n → Bool)
    (τ : Fin n → Fin n → Bool) (k : ℕ) (hk : k < gates.length) (X : Finset (Fin n)) :
    Con gates M c τ (k + 1) X ↔ Con gates M c τ k X ∧ Cl gates M c τ ⟨k, hk⟩ X := by
  constructor
  · intro h
    exact ⟨fun i hi => h i (by omega), h ⟨k, hk⟩ (by simp)⟩
  · rintro ⟨h1, h2⟩ i hi
    by_cases e : (i : ℕ) = k
    · have e' : i = ⟨k, hk⟩ := Fin.ext e
      rw [e']
      exact h2
    · exact h1 i (by omega)

theorem con_compl {n : ℕ} (gates : List Gate) (M : Finset (Fin n)) (c : Fin n → Bool)
    (τ : Fin n → Fin n → Bool) (k : ℕ) (X : Finset (Fin n)) (h : Con gates M c τ k X) :
    Con gates M c τ k Xᶜ := by
  intro i hi ho hc' a b hab y hy y' hy' h1 h2
  rw [Finset.mem_compl, Finset.mem_compl, not_iff_not]
  exact h i hi ho hc' a b hab y hy y' hy' h1 h2

theorem con_symm {n : ℕ} (gates : List Gate) (M : Finset (Fin n)) (c : Fin n → Bool)
    (τ : Fin n → Fin n → Bool) (k : ℕ) (X Y : Finset (Fin n)) (hX : Con gates M c τ k X)
    (hY : Con gates M c τ k Y) : Con gates M c τ k (symmDiff X Y) := by
  intro i hi ho hc' a b hab y hy y' hy' h1 h2
  have e1 := hX i hi ho hc' a b hab y hy y' hy' h1 h2
  have e2 := hY i hi ho hc' a b hab y hy y' hy' h1 h2
  rw [Finset.mem_symmDiff, Finset.mem_symmDiff, e1, e2]

theorem con_inter {n : ℕ} (gates : List Gate) (M : Finset (Fin n)) (c : Fin n → Bool)
    (τ : Fin n → Fin n → Bool) (k : ℕ) (X : Finset (Fin n)) (hX : Con gates M c τ k X) :
    Con gates M c τ k (X ∩ M) := by
  intro i hi ho hc' a b hab y hy y' hy' h1 h2
  have e1 := hX i hi ho hc' a b hab y hy y' hy' h1 h2
  rw [Finset.mem_inter, Finset.mem_inter, e1]
  exact ⟨fun h => ⟨h.1, hy'⟩, fun h => ⟨h.1, hy⟩⟩

theorem cl_of {n : ℕ} (gates : List Gate) (M : Finset (Fin n)) (c : Fin n → Bool)
    (τ : Fin n → Fin n → Bool) (g : Fin gates.length) (X : Finset (Fin n)) (a b : ℕ)
    (hab : (gates.get g).inputs = [a, b])
    (sA : ∀ y ∈ M, ∀ y' ∈ M, val gates a (τ y) = true → val gates a (τ y') = true →
      (y ∈ X ↔ y' ∈ X))
    (sB : ∀ y ∈ M, ∀ y' ∈ M, val gates b (τ y) = true → val gates b (τ y') = true →
      (y ∈ X ↔ y' ∈ X))
    (Q : ∀ y ∈ M, ∀ y' ∈ M, val gates a (τ y) = true → val gates b (τ y') = true →
      (y ∈ X ↔ y' ∈ X)) : Cl gates M c τ g X := by
  intro _ _ a' b' hab' y hy y' hy' h1 h2
  rw [hab] at hab'
  obtain ⟨e1, e2⟩ : a = a' ∧ b = b' := by simpa using hab'
  subst e1
  subst e2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact sA y hy y' hy' h1 h2
  · exact Q y hy y' hy' h1 h2
  · exact (Q y' hy' y hy h2 h1).symm
  · exact sB y hy y' hy' h1 h2

theorem symm_flip {n : ℕ} (X Y : Finset (Fin n)) (r r' : Fin n) (hr : r ∈ Y) (hr' : r' ∉ Y) :
    (r ∈ symmDiff X Y ↔ r' ∈ symmDiff X Y) ↔ ¬ (r ∈ X ↔ r' ∈ X) := by
  by_cases h1 : r ∈ X <;> by_cases h2 : r' ∈ X <;> simp [Finset.mem_symmDiff, h1, h2, hr, hr']

open Classical in
noncomputable def P {n : ℕ} (gates : List Gate) (M : Finset (Fin n)) (c : Fin n → Bool)
    (τ : Fin n → Fin n → Bool) (k : ℕ) : Finset (Finset (Fin n)) :=
  M.powerset.filter (fun X => Con gates M c τ k X)

open Classical in
theorem symm_mem {n : ℕ} (gates : List Gate) (M : Finset (Fin n)) (c : Fin n → Bool)
    (τ : Fin n → Fin n → Bool) (k : ℕ) (X Y : Finset (Fin n)) (hX : X ∈ P gates M c τ k)
    (hY : Y ⊆ M) (hYc : Con gates M c τ k Y) : symmDiff X Y ∈ P gates M c τ k := by
  rw [P, Finset.mem_filter, Finset.mem_powerset] at hX ⊢
  refine ⟨?_, con_symm gates M c τ k X Y hX.2 hYc⟩
  intro v hv
  rw [Finset.mem_symmDiff] at hv
  rcases hv with hv | hv
  · exact hX.1 hv.1
  · exact hY hv.1

open Classical in
theorem step {n : ℕ} (gates : List Gate) (M : Finset (Fin n)) (c : Fin n → Bool)
    (τ : Fin n → Fin n → Bool)
    (hτ : ∀ p ∈ M, ∀ v, τ p v = true → v = p)
    (legal : ∀ g ∈ gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2)
    (hin : ∀ i : Fin gates.length, ∀ a ∈ (gates.get i).inputs, a < n + (i : ℕ))
    (g : Fin gates.length) :
    (P gates M c τ ((g : ℕ) + 1)).card * (if Mrg gates M c τ g then 2 else 1)
      = (P gates M c τ (g : ℕ)).card := by
  by_cases hal : (gates.get g).op = GateOp.or ∧ val gates (n + (g : ℕ)) c = false ∧
      ∃ a b : ℕ, (gates.get g).inputs = [a, b]
  swap
  · have hnm : ¬ Mrg gates M c τ g := by
      rintro ⟨h1, h2, w1, w2, h3, _⟩
      exact hal ⟨h1, h2, w1, w2, h3⟩
    have hP : P gates M c τ ((g : ℕ) + 1) = P gates M c τ (g : ℕ) := by
      unfold P
      apply Finset.filter_congr
      intro X _
      rw [con_succ gates M c τ g g.2 X]
      constructor
      · exact fun h => h.1
      · intro h
        refine ⟨h, ?_⟩
        intro ho hc' a b hab
        exact absurd ⟨ho, hc', a, b, hab⟩ hal
    rw [hP, if_neg hnm, Nat.mul_one]
  · obtain ⟨ho, hgc, a, b, hab⟩ := hal
    have hma : a ∈ (gates.get g).inputs := by rw [hab]; simp
    have hmb : b ∈ (gates.get g).inputs := by rw [hab]; simp
    have ha : a < n + (g : ℕ) := hin g a hma
    have hb : b < n + (g : ℕ) := hin g b hmb
    have hac : val gates a c = false := by
      cases hv : val gates a c with
      | false => rfl
      | true =>
        have ht : val gates (n + (g : ℕ)) c = true :=
          (val_or gates c g g.2 ho).2 ⟨a, hma, ha, hv⟩
        rw [ht] at hgc
        exact Bool.noConfusion hgc
    have hbc : val gates b c = false := by
      cases hv : val gates b c with
      | false => rfl
      | true =>
        have ht : val gates (n + (g : ℕ)) c = true :=
          (val_or gates c g g.2 ho).2 ⟨b, hmb, hb, hv⟩
        rw [ht] at hgc
        exact Bool.noConfusion hgc
    have sA : ∀ X, Con gates M c τ g X → ∀ y ∈ M, ∀ y' ∈ M, val gates a (τ y) = true →
        val gates a (τ y') = true → (y ∈ X ↔ y' ∈ X) := fun X hX =>
      single gates M c τ hτ legal hin g (le_of_lt g.2) X hX a ha hac
    have sB : ∀ X, Con gates M c τ g X → ∀ y ∈ M, ∀ y' ∈ M, val gates b (τ y) = true →
        val gates b (τ y') = true → (y ∈ X ↔ y' ∈ X) := fun X hX =>
      single gates M c τ hτ legal hin g (le_of_lt g.2) X hX b hb hbc
    by_cases hm : ∃ r ∈ M, ∃ r' ∈ M, val gates a (τ r) = true ∧ val gates b (τ r') = true ∧
        ∃ X : Finset (Fin n), r ∈ X ∧ r' ∉ X ∧ Con gates M c τ (g : ℕ) X
    · have hmrg : Mrg gates M c τ g := ⟨ho, hgc, a, b, hab, hm⟩
      obtain ⟨r, hr, r', hr', hra, hrb, X0, hrX, hr'X, hX0⟩ := hm
      rw [if_pos hmrg]
      have hP : P gates M c τ ((g : ℕ) + 1)
          = (P gates M c τ (g : ℕ)).filter (fun X => r ∈ X ↔ r' ∈ X) := by
        unfold P
        rw [Finset.filter_filter]
        apply Finset.filter_congr
        intro X _
        rw [con_succ gates M c τ g g.2 X]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨h1, h2 ho hgc a b hab r hr r' hr' (Or.inl hra) (Or.inr hrb)⟩
        · rintro ⟨h1, h2⟩
          refine ⟨h1, cl_of gates M c τ g X a b hab (sA X h1) (sB X h1) ?_⟩
          intro y hy y' hy' hya hyb
          exact ((sA X h1 y hy r hr hya hra).trans h2).trans (sB X h1 r' hr' y' hy' hrb hyb)
      rw [hP]
      have hsplit := Finset.card_filter_add_card_filter_not (s := P gates M c τ (g : ℕ))
        (fun X => r ∈ X ↔ r' ∈ X)
      have hY0 : X0 ∩ M ⊆ M := Finset.inter_subset_right
      have hY0c := con_inter gates M c τ g X0 hX0
      have hrY : r ∈ X0 ∩ M := Finset.mem_inter.2 ⟨hrX, hr⟩
      have hr'Y : r' ∉ X0 ∩ M := fun h => hr'X (Finset.mem_inter.1 h).1
      have hbij : ((P gates M c τ (g : ℕ)).filter (fun X => ¬ (r ∈ X ↔ r' ∈ X))).card
          = ((P gates M c τ (g : ℕ)).filter (fun X => r ∈ X ↔ r' ∈ X)).card := by
        refine Finset.card_bij' (fun X _ => symmDiff X (X0 ∩ M)) (fun X _ => symmDiff X (X0 ∩ M))
          ?_ ?_ ?_ ?_
        · intro X hX
          rw [Finset.mem_filter] at hX ⊢
          refine ⟨symm_mem gates M c τ g X _ hX.1 hY0 hY0c, ?_⟩
          exact (symm_flip X (X0 ∩ M) r r' hrY hr'Y).2 hX.2
        · intro X hX
          rw [Finset.mem_filter] at hX ⊢
          refine ⟨symm_mem gates M c τ g X _ hX.1 hY0 hY0c, ?_⟩
          intro hcon
          exact (symm_flip X (X0 ∩ M) r r' hrY hr'Y).1 hcon hX.2
        · intro X _
          exact symmDiff_symmDiff_cancel_right _ _
        · intro X _
          exact symmDiff_symmDiff_cancel_right _ _
      omega
    · have hnm : ¬ Mrg gates M c τ g := by
        rintro ⟨_, _, w1, w2, h3, r, hr, r', hr', h4, h5, h6⟩
        rw [hab] at h3
        obtain ⟨e1, e2⟩ : a = w1 ∧ b = w2 := by simpa using h3
        subst e1
        subst e2
        exact hm ⟨r, hr, r', hr', h4, h5, h6⟩
      rw [if_neg hnm, Nat.mul_one]
      congr 1
      unfold P
      apply Finset.filter_congr
      intro X _
      rw [con_succ gates M c τ g g.2 X]
      constructor
      · exact fun h => h.1
      · intro h
        refine ⟨h, cl_of gates M c τ g X a b hab (sA X h) (sB X h) ?_⟩
        intro y hy y' hy' hya hyb
        constructor
        · intro hyX
          by_contra hn
          exact hm ⟨y, hy, y', hy', hya, hyb, X, hyX, hn, h⟩
        · intro hyX
          by_contra hn
          exact hm ⟨y, hy, y', hy', hya, hyb, Xᶜ, Finset.mem_compl.2 hn,
            fun h' => Finset.mem_compl.1 h' hyX, con_compl gates M c τ g X h⟩

open Classical in
theorem count {n : ℕ} (gates : List Gate) (M : Finset (Fin n)) (c : Fin n → Bool)
    (τ : Fin n → Fin n → Bool)
    (hτ : ∀ p ∈ M, ∀ v, τ p v = true → v = p)
    (legal : ∀ g ∈ gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2)
    (hin : ∀ i : Fin gates.length, ∀ a ∈ (gates.get i).inputs, a < n + (i : ℕ))
    (k : ℕ) (hk : k ≤ gates.length) :
    (P gates M c τ k).card *
      2 ^ (∑ g : Fin gates.length, if (g : ℕ) < k ∧ Mrg gates M c τ g then 1 else 0)
      = 2 ^ M.card := by
  induction k with
  | zero =>
    have h0 : P gates M c τ 0 = M.powerset := by
      unfold P
      apply Finset.filter_true_of_mem
      intro X _ i hi
      exact absurd hi (Nat.not_lt_zero _)
    rw [h0, Finset.card_powerset]
    simp
  | succ k ih =>
    have hk' : k < gates.length := hk
    have hs : (P gates M c τ (k + 1)).card * (if Mrg gates M c τ ⟨k, hk'⟩ then 2 else 1)
        = (P gates M c τ k).card := step gates M c τ hτ legal hin ⟨k, hk'⟩
    have hsum : (∑ g : Fin gates.length, if (g : ℕ) < k + 1 ∧ Mrg gates M c τ g then 1 else 0)
        = (∑ g : Fin gates.length, if (g : ℕ) < k ∧ Mrg gates M c τ g then 1 else 0)
          + (if Mrg gates M c τ ⟨k, hk'⟩ then 1 else 0) := by
      have hpt : ∀ g : Fin gates.length,
          (if (g : ℕ) < k + 1 ∧ Mrg gates M c τ g then 1 else 0)
          = (if (g : ℕ) < k ∧ Mrg gates M c τ g then 1 else 0)
            + (if g = ⟨k, hk'⟩ then (if Mrg gates M c τ ⟨k, hk'⟩ then 1 else 0) else 0) := by
        intro g
        by_cases e : g = ⟨k, hk'⟩
        · subst e
          simp
        · have hne : (g : ℕ) ≠ k := fun h => e (Fin.ext h)
          have h2 : ((g : ℕ) < k + 1) ↔ ((g : ℕ) < k) := by omega
          simp [e, h2]
      rw [Finset.sum_congr rfl (fun g _ => hpt g), Finset.sum_add_distrib]
      simp
    rw [hsum, pow_add, ← ih (le_of_lt hk'), ← hs]
    split_ifs <;> ring


open Classical in
theorem mcount {n : ℕ} (gates : List Gate) (M : Finset (Fin n)) (c : Fin n → Bool)
    (τ : Fin n → Fin n → Bool)
    (hτ : ∀ p ∈ M, ∀ v, τ p v = true → v = p)
    (legal : ∀ g ∈ gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2)
    (hin : ∀ i : Fin gates.length, ∀ a ∈ (gates.get i).inputs, a < n + (i : ℕ))
    (hM : 1 ≤ M.card) (o : ℕ) (hoc : val gates o c = false)
    (hot : ∀ p ∈ M, val gates o (τ p) = true) :
    (∑ g : Fin gates.length, if Mrg gates M c τ g then 1 else 0) = M.card - 1 := by
  have hne : M.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨p0, hp0⟩ := hne
  have holt : o < n + gates.length := by
    by_contra h
    have hb := val_big gates (τ p0) o (by omega)
    rw [hot p0 hp0] at hb
    exact Bool.noConfusion hb
  have hfin : P gates M c τ gates.length = {∅, M} := by
    ext X
    rw [P, Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hsub, hX⟩
      have hs := single gates M c τ hτ legal hin gates.length le_rfl X hX o holt hoc
      by_cases hex : ∃ y ∈ M, y ∈ X
      · obtain ⟨y, hy, hyX⟩ := hex
        right
        apply Finset.Subset.antisymm hsub
        intro z hz
        exact (hs y hy z hz (hot y hy) (hot z hz)).1 hyX
      · left
        apply Finset.eq_empty_of_forall_notMem
        intro z hz
        exact hex ⟨z, hsub hz, hz⟩
    · rintro (e | e)
      · subst e
        refine ⟨Finset.empty_subset _, ?_⟩
        intro i _ _ _ a b _ y _ y' _ _ _
        simp
      · subst e
        refine ⟨Finset.Subset.refl _, ?_⟩
        intro i _ _ _ a b _ y hy y' hy' _ _
        exact ⟨fun _ => hy', fun _ => hy⟩
  have hcnt := count gates M c τ hτ legal hin gates.length le_rfl
  have hpair : ({∅, M} : Finset (Finset (Fin n))).card = 2 := by
    apply Finset.card_pair
    intro h
    rw [← h] at hp0
    simp at hp0
  rw [hfin, hpair] at hcnt
  have hsum : (∑ g : Fin gates.length, if (g : ℕ) < gates.length ∧ Mrg gates M c τ g then 1 else 0)
      = ∑ g : Fin gates.length, if Mrg gates M c τ g then 1 else 0 :=
    Finset.sum_congr rfl (fun g _ => by simp [g.2])
  rw [hsum] at hcnt
  have hm1 : 2 ^ M.card = 2 * 2 ^ (M.card - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have h8 : 2 ^ (∑ g : Fin gates.length, if Mrg gates M c τ g then 1 else 0) = 2 ^ (M.card - 1) :=
    Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) (hcnt.trans hm1)
  exact Nat.pow_right_injective (le_refl 2) h8

theorem val_mono (gates : List Gate) {n : ℕ}
    (legal : ∀ g ∈ gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2)
    (x x' : Fin n → Bool) (hx : ∀ v, x v = true → x' v = true) :
    ∀ w, val gates w x = true → val gates w x' = true := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro h
    by_cases hwn : w < n
    · rw [val_input gates _ w hwn] at h ⊢
      exact hx _ h
    · by_cases hbig : n + gates.length ≤ w
      · rw [val_big gates x w hbig] at h
        exact Bool.noConfusion h
      · have hi : w - n < gates.length := by omega
        have he : n + (w - n) = w := by omega
        rw [← he] at h ⊢
        rcases (legal gates[w - n] (List.getElem_mem hi)).1 with ha | ho
        · apply (val_and gates x' (w - n) hi ha).2
          intro j hj
          obtain ⟨hjlt, hjv⟩ := (val_and gates x (w - n) hi ha).1 h j hj
          exact ⟨hjlt, ih j (by omega) hjv⟩
        · obtain ⟨j, hj, hjlt, hv⟩ := (val_or gates x (w - n) hi ho).1 h
          exact (val_or gates x' (w - n) hi ho).2 ⟨j, hj, hjlt, ih j (by omega) hv⟩

theorem disj {n : ℕ} (gates : List Gate)
    (legal : ∀ g ∈ gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2)
    (hin : ∀ i : Fin gates.length, ∀ a ∈ (gates.get i).inputs, a < n + (i : ℕ))
    (L1 L2 A1 A2 : Finset (Fin n)) (hA : A1 ⊆ L1) (hcard : (L1 ∩ L2).card ≤ 1)
    (g : Fin gates.length)
    (h1 : Mrg gates A1 (fun v => decide (v ∉ L1)) (fun y v => decide (v = y)) g)
    (h2 : Mrg gates A2 (fun v => decide (v ∉ L2)) (fun y v => decide (v = y)) g) : False := by
  obtain ⟨ho, _, w1, w2, hab, r, hr, r', hr', hv1, hv2, X, hrX, hr'X, _⟩ := h1
  obtain ⟨_, hc2, _⟩ := h2
  have hne : r ≠ r' := fun e => hr'X (e ▸ hrX)
  have hm1 : w1 ∈ (gates.get g).inputs := by rw [hab]; simp
  have hm2 : w2 ∈ (gates.get g).inputs := by rw [hab]; simp
  have ht1 : val gates (n + (g : ℕ)) (fun v : Fin n => decide (v = r)) = true :=
    (val_or gates _ g g.2 ho).2 ⟨w1, hm1, hin g w1 hm1, hv1⟩
  have ht2 : val gates (n + (g : ℕ)) (fun v : Fin n => decide (v = r')) = true :=
    (val_or gates _ g g.2 ho).2 ⟨w2, hm2, hin g w2 hm2, hv2⟩
  have key : ∀ s : Fin n, val gates (n + (g : ℕ)) (fun v : Fin n => decide (v = s)) = true →
      s ∈ L2 := by
    intro s hs
    by_contra hns
    have hmo := val_mono gates legal (fun v : Fin n => decide (v = s))
      (fun v : Fin n => decide (v ∉ L2)) (by
        intro v hv
        have e : v = s := of_decide_eq_true hv
        rw [e]
        exact decide_eq_true hns) _ hs
    rw [hc2] at hmo
    exact Bool.noConfusion hmo
  have hr2 := key r ht1
  have hr2' := key r' ht2
  have hsub : ({r, r'} : Finset (Fin n)) ⊆ L1 ∩ L2 := by
    intro v hv
    rw [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with e | e
    · rw [e]; exact Finset.mem_inter.2 ⟨hA hr, hr2⟩
    · rw [e]; exact Finset.mem_inter.2 ⟨hA hr', hr2'⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_pair hne] at hc
  omega

def MJ {n m : ℕ} (gates : List Gate) (L A : Fin m → Finset (Fin n)) (j : Fin m)
    (g : Fin gates.length) : Prop :=
  Mrg gates (A j) (fun v => decide (v ∉ L j)) (fun y v => decide (v = y)) g

lemma split_gates (gs : List Gate) (j : ℕ) (hj : j < gs.length) :
    ∃ (pre post : List Gate) (gj : Gate),
      gs = pre ++ gj :: post ∧ pre.length = j ∧ gs[j]'hj = gj := by
  refine ⟨gs.take j, gs.drop (j + 1), gs[j]'hj, ?_, by simp; omega, rfl⟩
  rw [List.cons_getElem_drop_succ, List.take_append_drop]

lemma gateAt_eq (C : Circuit) (k : ℕ) (hk : k < C.gates.length) : gateAt C k = C.gates[k] := by
  simp [gateAt, List.getD_eq_getElem?_getD, hk]


open PEqualNP.EdgeOwnership in
lemma coneFold_length (n : ℕ) (gs : List Gate) (cs : List (List ℕ)) :
    (gs.foldl (coneStep n) cs).length = cs.length + gs.length := by
  induction gs generalizing cs with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp [coneStep]
    omega

open PEqualNP.EdgeOwnership in
lemma coneStep_getD_last (n : ℕ) (cs : List (List ℕ)) (g : Gate) :
    (coneStep n cs g).getD cs.length [] =
      (g.inputs.filter (fun w => decide (n ≤ w ∧ w < n + cs.length))).flatMap
        (fun w => (w - n) :: cs.getD (w - n) []) := by
  simp [coneStep, List.getD_eq_getElem?_getD]

open PEqualNP.EdgeOwnership in
lemma coneStep_getD_lt (n : ℕ) (cs : List (List ℕ)) (g : Gate) (m : ℕ) (hm : m < cs.length) :
    (coneStep n cs g).getD m [] = cs.getD m [] := by
  simp [coneStep, List.getD_eq_getElem?_getD, List.getElem?_append_left hm]

open PEqualNP.EdgeOwnership in
lemma coneFold_getD_lt (n : ℕ) (gs : List Gate) (cs : List (List ℕ)) (k : ℕ)
    (hk : k < cs.length) :
    (gs.foldl (coneStep n) cs).getD k [] = cs.getD k [] := by
  induction gs generalizing cs with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [ih (coneStep n cs g) (by simp [coneStep]; omega)]
    exact coneStep_getD_lt n cs g k hk

open PEqualNP.EdgeOwnership in
lemma inCone_iff (n : ℕ) (C : Circuit) (i k : ℕ) (hk : k < C.gates.length) :
    InCone n C i k ↔ ∃ w ∈ (gateAt C k).inputs, n ≤ w ∧ w < n + k ∧
      (i = w - n ∨ InCone n C i (w - n)) := by
  obtain ⟨pre, post, gk, hgs, hpre_len, hgk⟩ := split_gates C.gates k hk
  have hga : gateAt C k = gk := by rw [gateAt_eq C k hk]; exact hgk
  rw [hga]
  have hc : cones n C = post.foldl (coneStep n) (coneStep n (pre.foldl (coneStep n) []) gk) := by
    simp only [cones]
    rw [hgs, List.foldl_append, List.foldl_cons]
  have hl0 : (pre.foldl (coneStep n) []).length = k := by
    rw [coneFold_length]; simp [hpre_len]
  have hl1 : (coneStep n (pre.foldl (coneStep n) []) gk).length = k + 1 := by
    simp [coneStep, hl0]
  have h1 : (cones n C).getD k [] =
      (gk.inputs.filter (fun w => decide (n ≤ w ∧ w < n + k))).flatMap
        (fun w => (w - n) :: (pre.foldl (coneStep n) []).getD (w - n) []) := by
    rw [hc, coneFold_getD_lt n post _ k (by omega)]
    have h := coneStep_getD_last n (pre.foldl (coneStep n) []) gk
    rw [hl0] at h
    exact h
  have h2 : ∀ m, m < k → (cones n C).getD m [] = (pre.foldl (coneStep n) []).getD m [] := by
    intro m hm
    rw [hc, coneFold_getD_lt n post _ m (by omega)]
    exact coneStep_getD_lt n _ gk m (by omega)
  unfold InCone
  rw [h1]
  simp only [List.mem_flatMap, List.mem_filter, decide_eq_true_eq, List.mem_cons]
  constructor
  · rintro ⟨w, ⟨hw, hn, hlt⟩, h⟩
    refine ⟨w, hw, hn, hlt, ?_⟩
    rcases h with h | h
    · exact Or.inl h
    · right
      rw [h2 (w - n) (by omega)]
      exact h
  · rintro ⟨w, hw, hn, hlt, h⟩
    refine ⟨w, ⟨hw, hn, hlt⟩, ?_⟩
    rcases h with h | h
    · exact Or.inl h
    · right
      rw [← h2 (w - n) (by omega)]
      exact h


def adjb (s t : Fin 26) : Bool :=
  decide (s.val < 13 ∧ 13 ≤ t.val ∧ (s.val + 26 - t.val) % 13 ∈ [0, 1, 3, 9]) ||
  decide (t.val < 13 ∧ 13 ≤ s.val ∧ (t.val + 26 - s.val) % 13 ∈ [0, 1, 3, 9])


end PEqualNP.Outside.L_meta_17820.Flat
namespace PEqualNP.Outside.L_meta_17820.Unique
open PEqualNP.Outside.L_meta_17820.Flat
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.EdgeOwnership
-- One changed wire can only increase the output if it increases on that input.
theorem compareWire {n : ℕ} (a b : List Gate) (len : a.length = b.length)
    (j : ℕ) (away : ∀ k (h : k < a.length), k ≠ j → a[k] = b[k]'(by omega))
    (legal : ∀ g ∈ a, g.op = .and ∨ g.op = .or)
    (x : Fin n → Bool) (changed : val a (n+j) x = true → val b (n+j) x = true) :
    ∀ i, val a i x = true → val b i x = true := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro h
    by_cases small : i<n
    · simpa only [val_input a _ i small,val_input b _ i small] using h
    by_cases big : n+a.length ≤ i
    · rw [val_big a x i big] at h
      contradiction
    let k := i-n
    have hk : k < a.length := by dsimp [k]; omega
    have hk' : k < b.length := by omega
    have eq : i=n+k := by dsimp [k]; omega
    by_cases same : k=j
    · rw [eq,same] at h ⊢
      exact changed h
    have gates := away k hk same
    rw [eq] at h ⊢
    rcases legal a[k] (List.getElem_mem hk) with ho | ho
    · apply (val_and b x k hk' (gates ▸ ho)).mpr
      intro w hw
      obtain ⟨hw',hv⟩ := (val_and a x k hk ho).mp h w (gates.symm ▸ hw)
      exact ⟨hw',ih w (by omega) hv⟩
    · obtain ⟨w,hw,hw',hv⟩ := (val_or a x k hk ho).mp h
      exact (val_or b x k hk' (gates ▸ ho)).mpr ⟨w,gates ▸ hw,hw',ih w (by omega) hv⟩

private def off (C : Circuit) (j : ℕ) : Circuit :=
  ⟨C.gates.set j ⟨.or,[]⟩, C.output⟩

private lemma legalOff (C : Circuit) (j : ℕ) (hm : Monotone2 C) (hr : ReadsBack 27 C) :
    Monotone2 (off C j) ∧ ReadsBack 27 (off C j) := by
  constructor
  · intro g hg
    obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hg
    change k < (C.gates.set j _).length at hk
    change ((C.gates.set j _)[k].op ∈ _ ∧ (C.gates.set j _)[k].inputs.length ≤ _)
    rw [List.getElem_set]
    split
    · simp
    · exact hm _ (List.getElem_mem (by simpa using hk))
  · intro k hk w hw
    have hk' : k < C.gates.length := by simpa [off] using hk
    rw [gateAt_eq _ _ hk] at hw
    change k < (C.gates.set j ⟨.or,[]⟩).length at hk
    change w ∈ ((C.gates.set j _)[k]).inputs at hw
    rw [List.getElem_set] at hw
    split at hw
    · simp at hw
    · exact hr k hk' w (by rwa [gateAt_eq _ _ hk'])

lemma rawPairVal (C : Circuit) (j : ℕ) (hj : j < C.gates.length) (a b : Fin 27)
    (kind : C.gates[j].op = .and) (pins : C.gates[j].inputs = [↑a,↑b]) (x : Fin 27 → Bool) :
    val C.gates (27+j) x = true ↔ x a = true ∧ x b = true := by
  rw [val_and C.gates x j hj kind, pins]
  have av : val C.gates a x = x a := val_input _ _ _ a.isLt
  have bv : val C.gates b x = x b := val_input _ _ _ b.isLt
  constructor
  · intro h
    exact ⟨av ▸ (h a (by simp)).2, bv ▸ (h b (by simp)).2⟩
  · rintro ⟨ha,hb⟩ w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨by have := a.isLt; omega, av.trans ha⟩
    · exact ⟨by have := b.isLt; omega, bv.trans hb⟩

abbrev Panel := Set (Fin 27 → Bool)
def fits (P R : Panel) (C : Circuit) := (∀ x∈P,C.eval (List.ofFn x)=true) ∧ ∀ x∈R,C.eval (List.ofFn x)=false
abbrev NestedPair (C : Circuit) (i j : ℕ) : Prop :=
  (gateAt C i).op = .and ∧ (gateAt C j).op = .and ∧ InCone 27 C i j

private def setPair (C : Circuit) (i : ℕ) (a b : Fin 27) : Circuit :=
  ⟨C.gates.set i ⟨.and,[a.val,b.val]⟩, C.output⟩

private lemma setPairLegal (C : Circuit) (i : ℕ) (a b : Fin 27) (hm : Monotone2 C)
    (hr : ReadsBack 27 C) : Monotone2 (setPair C i a b) ∧ ReadsBack 27 (setPair C i a b) := by
  constructor
  · intro g hg
    obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hg
    change k < (C.gates.set i _).length at hk
    change ((C.gates.set i _)[k].op ∈ _ ∧ (C.gates.set i _)[k].inputs.length ≤ _)
    rw [List.getElem_set]
    split
    · simp
    · exact hm _ (List.getElem_mem (by simpa using hk))
  · intro k hk w hw
    have hk' : k < C.gates.length := by simpa [setPair] using hk
    rw [gateAt_eq _ _ hk] at hw
    change k < (C.gates.set i ⟨.and,[a.val,b.val]⟩).length at hk
    change w ∈ ((C.gates.set i _)[k]).inputs at hw
    rw [List.getElem_set] at hw
    split at hw
    · have ha := a.isLt
      have hb := b.isLt
      simp at hw
      omega
    · exact hr k hk' w (by rwa [gateAt_eq _ _ hk'])

private theorem rewireCones (C Z : Circuit) (i : ℕ) (zl : Z.gates.length = C.gates.length)
    (away : ∀ k, k < Z.gates.length → k ≠ i → gateAt Z k = gateAt C k)
    (raw : ∀ w ∈ (gateAt Z i).inputs, w < 27) :
    (∀ u v, InCone 27 Z u v → InCone 27 C u v) ∧
    (∀ v, InCone 27 C i v → InCone 27 Z i v) := by
  constructor
  · intro u v
    induction v using Nat.strong_induction_on with
    | ind v ih =>
      intro h
      rw [PEqualNP.Outside.L_meta_17820.Nested.inCone_iff] at h ⊢
      obtain ⟨hv,k,kv,mem,h⟩ := h
      have ne : v ≠ i := by rintro rfl; have := raw _ mem; omega
      rw [away v hv ne] at mem
      exact ⟨by omega,k,kv,mem,h.imp_right (ih k kv)⟩
  · intro v
    induction v using Nat.strong_induction_on with
    | ind v ih =>
      intro h
      have iv := (PEqualNP.Outside.L_meta_17820.Nested.inCone_lt 27 C i v h).1
      rw [PEqualNP.Outside.L_meta_17820.Nested.inCone_iff] at h ⊢
      obtain ⟨hv,k,kv,mem,h⟩ := h
      rw [← away v (by omega) (by omega)] at mem
      exact ⟨by omega,k,kv,mem,h.imp_right (ih k kv)⟩

private theorem pairsSubset (C Z : Circuit) (zl : Z.gates.length = C.gates.length)
    (ops : ∀ k, k < Z.gates.length → (gateAt Z k).op = (gateAt C k).op)
    (cones : ∀ u v, InCone 27 Z u v → InCone 27 C u v) :
    PEqualNP.TopForm.andPairs 27 Z ≤ PEqualNP.TopForm.andPairs 27 C := by
  unfold PEqualNP.TopForm.andPairs
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hp ⊢
  obtain ⟨⟨h1,h2⟩,o1,o2,co⟩ := hp
  exact ⟨⟨by omega,by omega⟩,(ops _ h1) ▸ o1,(ops _ h2) ▸ o2,cones _ _ co⟩

private def listRows (P : Set (Fin 27 → Bool)) (L : List Bool) := ∃ x ∈ P, L = List.ofFn x

private lemma shrink (P R : Panel) (a : ∃x,x∈P) (r : ∃x,x∈R) (C : Circuit)
    (m : Monotone2 C) (b : ReadsBack 27 C) (fit : fits P R C)
    (i j : ℕ) (nest : NestedPair C i j)
    (clean : ∀x∈R,val C.gates (27+i) x=false) :
    ∃ D : Circuit,Monotone2 D ∧ ReadsBack 27 D ∧ fits P R D ∧
      (D.size<C.size ∨ D.size=C.size ∧ PEqualNP.TopForm.andPairs 27 D<PEqualNP.TopForm.andPairs 27 C) := by
  obtain ⟨x,hx⟩:=a
  obtain ⟨y,hy⟩:=r
  obtain ⟨D,dm,db,df,ord⟩ := PEqualNP.Outside.L_meta_17820.Nested.improve (listRows P) (listRows R)
    (by rintro _ ⟨_,_,rfl⟩;simp) (by rintro _ ⟨_,_,rfl⟩;simp)
    ⟨_,x,hx,rfl⟩ ⟨_,y,hy,rfl⟩ C m b (by rintro _ ⟨x,hx,rfl⟩;exact fit.1 x hx)
    (by rintro _ ⟨x,hx,rfl⟩;exact fit.2 x hx) i j nest.1 nest.2.1 nest.2.2
    (by rintro _ ⟨x,hx,rfl⟩; exact clean x hx)
  exact ⟨D,dm,db,⟨fun x hx=>df.1 _ ⟨x,hx,rfl⟩,fun x hx=>df.2 _ ⟨x,hx,rfl⟩⟩,ord⟩
def needsGate (C : Circuit) (i : ℕ) (x : Fin 27 → Bool) : Prop :=
  (off C i).eval (List.ofFn x) = false

private lemma preservedWhenOff (C Z : Circuit) (hm : Monotone2 C) (hr : ReadsBack 27 C)
    (i : ℕ) (hi : i < C.gates.length) (zl : C.gates.length = Z.gates.length)
    (away : ∀ k (hk : k < C.gates.length), k ≠ i → C.gates[k] = Z.gates[k]'(by omega))
    (out : C.output = Z.output) (x : Fin 27 → Bool) (hx : ¬ needsGate C i x) :
    Z.eval (List.ofFn x) = true := by
  let F := off C i
  obtain ⟨fm,fr⟩ := legalOff C i hm hr
  have lf : F.gates.length = C.gates.length := by simp [F,off]
  have fi : i < F.gates.length := by omega
  have fs : F.gates[i] = ⟨.or,[]⟩ := by simp [F,off]
  have foff : val F.gates (27+i) x ≠ true := by
    intro h
    obtain ⟨w,hw,_⟩ := (val_or F.gates x i fi (by simp [fs])).mp h
    simp [fs] at hw
  have forward (k) (hk : k < F.gates.length) (ne : k ≠ i) :
      F.gates[k] = Z.gates[k]'(by omega) := by
    change (C.gates.set i _)[k] = _
    exact (List.getElem_set_ne ne.symm _).trans (away k (by omega) ne)
  have evalF : F.eval (List.ofFn x) = true := by
    cases e : F.eval (List.ofFn x)
    · exact False.elim (hx e)
    · rfl
  change val Z.gates Z.output x = true
  rw [← out]
  exact compareWire F.gates Z.gates (lf.trans zl) i forward (fun g hg => (PEqualNP.Outside.L_meta_17820.Nested.legal_of F fm g hg).1)
    x (fun h => (foff h).elim) C.output evalF

theorem cleanNeededByPair (C : Circuit) (hm : Monotone2 C) (hr : ReadsBack 27 C)
    (P R : Panel) (aP : ∃ x,x∈P) (aR : ∃x,x∈R) (hf : fits P R C)
    (i j : ℕ) (nested : NestedPair C i j) (a b : Fin 27)
    (pos : ∀ x ∈ P, needsGate C i x → val C.gates (27+i) x = true → x a = true ∧ x b = true)
    (clean : ∀ x∈R, ¬(x a=true ∧ x b=true)) :
    ∃ D : Circuit, Monotone2 D ∧ ReadsBack 27 D ∧ fits P R D ∧
      (D.size < C.size ∨ D.size = C.size ∧ PEqualNP.TopForm.andPairs 27 D < PEqualNP.TopForm.andPairs 27 C) := by
  let Z := setPair C i a b
  obtain ⟨hmZ,hrZ⟩ := setPairLegal C i a b hm hr
  have zl : Z.gates.length = C.gates.length := by simp [Z,setPair]
  have range := PEqualNP.Outside.L_meta_17820.Nested.inCone_lt 27 C i j nested.2.2
  have hi : i < Z.gates.length := by omega
  have self : Z.gates[i] = ⟨.and,[a.val,b.val]⟩ := by simp [Z,setPair]
  have selfAt : gateAt Z i = ⟨.and,[a.val,b.val]⟩ := (gateAt_eq _ _ hi).trans self
  have away : ∀ k (hk : k < Z.gates.length), k ≠ i → Z.gates[k] = C.gates[k]'(by omega) := by
    intro k hk ne
    change (C.gates.set i _)[k] = _
    exact List.getElem_set_ne ne.symm _
  have awayAt (k) (hk : k < Z.gates.length) (ne : k ≠ i) : gateAt Z k = gateAt C k := by
    rw [gateAt_eq _ _ hk,gateAt_eq _ _ (show k < C.gates.length by omega)]
    exact away k hk ne
  have ops (k) (hk : k < Z.gates.length) : (gateAt Z k).op = (gateAt C k).op := by
    by_cases eq : k = i
    · subst k; rw [selfAt,nested.1]
    · rw [awayAt k hk eq]
  obtain ⟨subset,above⟩ := rewireCones C Z i zl awayAt (by
    intro w hw
    rw [selfAt] at hw
    have ha := a.isLt
    have hb := b.isLt
    simp at hw
    omega)
  have valZ := rawPairVal Z i hi a b (by simp [self]) (by simp [self])
  have cleanZ (x) (hx : x∈R) : val Z.gates (27+i) x = false :=
    Bool.eq_false_iff.mpr (fun h => clean _ hx ((valZ _).mp h))
  have fitZ : fits P R Z := by
    constructor
    · intro x hx
      by_cases need : needsGate C i x
      · exact compareWire C.gates Z.gates zl.symm i (fun k hk ne => (away k (by omega) ne).symm)
          (fun g hg => (PEqualNP.Outside.L_meta_17820.Nested.legal_of C hm g hg).1) x (fun h => (valZ x).mpr (pos x hx need h)) C.output (hf.1 _ hx)
      · exact preservedWhenOff C Z hm hr i (by omega) zl.symm
          (fun k hk ne => (away k (by omega) ne).symm) rfl x need
    · intro x hx
      apply Bool.eq_false_iff.mpr
      intro bad
      have h := compareWire Z.gates C.gates zl i away (fun g hg => (PEqualNP.Outside.L_meta_17820.Nested.legal_of Z hmZ g hg).1)
        x (fun h => by rw [cleanZ _ hx] at h; contradiction) C.output bad
      change C.eval (List.ofFn x) = true at h
      rw [hf.2 x hx] at h
      contradiction
  have pairZ : NestedPair Z i j :=
    ⟨(ops i hi).trans nested.1,(ops j (by omega)).trans nested.2.1,above j nested.2.2⟩
  obtain ⟨D,hD,rD,fD,dec⟩ := shrink P R aP aR Z hmZ hrZ fitZ i j pairZ cleanZ
  have sizeZ : Z.size = C.size := zl
  have bound := pairsSubset C Z zl ops subset
  exact ⟨D,hD,rD,fD,by rcases dec with h | ⟨h,k⟩ <;> omega⟩

def reduced (P R : Panel) (C : Circuit) := ∃K : Circuit,Monotone2 K ∧ ReadsBack 27 K ∧ fits P R K ∧
  (K.size<C.size ∨ K.size=C.size ∧ PEqualNP.TopForm.andPairs 27 K<PEqualNP.TopForm.andPairs 27 C)
theorem twoFlags (P R : Panel) (ha : ∃x,x∈P) (hr : ∃x,x∈R)
    (separate : ∀x∈P,∃ a b : Fin 27,x a=true ∧ x b=true ∧ ∀ y∈R,¬(y a=true ∧ y b=true))
    (C : Circuit) (m : Monotone2 C) (rb : ReadsBack 27 C) (fit : fits P R C)
    (irreducible : ¬reduced P R C) (i j : Nat) (nest : NestedPair C i j) :
    ∃ x∈P, ∃y∈P, x≠y ∧ needsGate C i x ∧ needsGate C i y := by
  classical
  by_contra h
  have pick : ∃x∈P, ∀y∈P, needsGate C i y → y=x := by
    by_cases any : ∃x∈P,needsGate C i x
    · obtain ⟨x,hx,nx⟩:=any
      refine ⟨x,hx,?_⟩
      intro y hy ny
      by_contra ne
      exact h ⟨y,hy,x,hx,ne,ny,nx⟩
    · obtain ⟨x,hx⟩:=ha
      exact ⟨x,hx,fun y hy ny=>(any ⟨y,hy,ny⟩).elim⟩
  obtain ⟨x,hx,uniq⟩:=pick
  obtain ⟨a,b,xa,xb,safe⟩:=separate x hx
  apply irreducible
  exact cleanNeededByPair C m rb P R ha hr fit i j nest a b
    (fun y hy need _ => uniq y hy need ▸ ⟨xa,xb⟩) safe
end PEqualNP.Outside.L_meta_17820.Unique
namespace PEqualNP.Outside.L_meta_17820.Donor5809

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
  PEqualNP.EdgeOwnership PEqualNP.CleanedNonEdge PEqualNP.TopForm

private def pgD : Finset (Fin 13) := {0, 1, 3, 9}

private def pgPairInput (p l : Fin 13) : List Bool :=
  (List.ofFn fun x : Fin 13 => Decidable.decide (x = p)) ++
    List.ofFn fun x : Fin 13 => Decidable.decide (x = l)

private def pgQuadInput (Q : Finset (Fin 13)) : List Bool :=
  (List.ofFn fun x : Fin 13 => Decidable.decide (x ∈ Q)) ++
    List.ofFn fun x : Fin 13 => Decidable.decide (∀ q ∈ Q, q - x ∉ pgD)

private abbrev isQuad (Q : Finset (Fin 13)) : Prop :=
  Q.card = 4 ∧ ∀ l : Fin 13, {q ∈ Q | q - l ∈ pgD}.card ≤ 2

private abbrev missesLine (Q : Finset (Fin 13)) (l : Fin 13) : Prop :=
  ∀ q ∈ Q, q - l ∉ pgD

private def shiftQuad (t : Fin 13) (Q : Finset (Fin 13)) : Finset (Fin 13) :=
  Q.image (· + t)

private def baseQuad : Fin 6 → Finset (Fin 13)
  | 0 => {0, 1, 4, 6}
  | 1 => {0, 1, 2, 5}
  | 2 => {0, 1, 2, 6}
  | 3 => {0, 1, 4, 8}
  | 4 => {0, 2, 3, 4}
  | 5 => {0, 3, 5, 6}

private lemma pg_edges_card :
    (Finset.univ.filter fun e : Fin 13 × Fin 13 => e.1 - e.2 ∈ pgD).card = 52 := by
  decide

private def difference : Fin 4 → Fin 13 := ![0, 1, 3, 9]

private lemma difference_index : ∀ x : Fin 13, x ∈ pgD → ∃ a, difference a = x := by
  decide

private lemma difference_unique :
    ∀ a b c d : Fin 4, difference a ≠ difference b →
      difference a - difference b = difference c - difference d → a = c := by
  decide

private lemma pg_no_c4 :
    ∀ p1 p2 l1 l2 : Fin 13, p1 ≠ p2 → l1 ≠ l2 →
      ¬ (p1 - l1 ∈ pgD ∧ p1 - l2 ∈ pgD ∧ p2 - l1 ∈ pgD ∧ p2 - l2 ∈ pgD) := by
  intro p1 p2 l1 l2 hp hl ⟨h11, h12, h21, h22⟩
  obtain ⟨a, ha⟩ := difference_index _ h11
  obtain ⟨b, hb⟩ := difference_index _ h12
  obtain ⟨c, hc⟩ := difference_index _ h21
  obtain ⟨d, hd⟩ := difference_index _ h22
  have hab : difference a ≠ difference b := by
    rw [ha, hb]
    exact fun h => hl (sub_right_inj.mp h)
  have hdiff : difference a - difference b = difference c - difference d := by
    rw [ha, hb, hc, hd]
    abel
  have heq := congrArg difference (difference_unique a b c d hab hdiff)
  rw [ha, hc] at heq
  exact hp (sub_left_inj.mp heq)

private lemma pg_zero_mem_D : (0 : Fin 13) ∈ pgD := by
  decide

private lemma pg_one_mem_D : (1 : Fin 13) ∈ pgD := by
  decide

private lemma baseQuad_isQuad : ∀ b : Fin 6, isQuad (baseQuad b) := by
  decide

private lemma baseQuad_mem_zero : ∀ b : Fin 6, (0 : Fin 13) ∈ baseQuad b := by
  decide

private lemma baseQuad_zero_misses_two : missesLine (baseQuad 0) 2 := by
  decide

private lemma baseQuad_pt_diff :
    ∀ d : Fin 13, d ≠ 0 → ∃ b : Fin 6, ∃ a ∈ baseQuad b, a + d ∈ baseQuad b := by
  decide

-- For each nonzero offset, a quadrangle and a line such that both lines miss the quadrangle.
private def lineWitness : Fin 13 → Fin 6 × Fin 13 :=
  ![(0, 0), (1, 7), (0, 7), (3, 6), (1, 3), (0, 2), (0, 9),
    (0, 2), (0, 7), (1, 7), (3, 9), (0, 9), (1, 8)]

private lemma lineWitness_spec : ∀ d : Fin 13, d ≠ 0 →
    missesLine (baseQuad (lineWitness d).1) (lineWitness d).2 ∧
    missesLine (baseQuad (lineWitness d).1) ((lineWitness d).2 + d) := by
  decide

private lemma baseQuad_line_diff :
    ∀ d : Fin 13, d ≠ 0 → ∃ b : Fin 6, ∃ l : Fin 13,
      missesLine (baseQuad b) l ∧ missesLine (baseQuad b) (l + d) :=
  fun d hd => ⟨(lineWitness d).1, (lineWitness d).2, lineWitness_spec d hd⟩

private def nonincWitness : Fin 13 → Fin 6 :=
  ![0, 5, 0, 1, 0, 4, 3, 0, 1, 0, 0, 4, 0]

private lemma nonincWitness_spec : ∀ d : Fin 13, (0 - d) ∉ pgD →
    missesLine (baseQuad (nonincWitness d)) d := by
  decide

private lemma baseQuad_noninc :
    ∀ d : Fin 13, (0 - d) ∉ pgD → ∃ b : Fin 6, missesLine (baseQuad b) d :=
  fun d hd => ⟨nonincWitness d, nonincWitness_spec d hd⟩

private lemma isQuad_shift (t : Fin 13) {Q : Finset (Fin 13)} (hQ : isQuad Q) :
    isQuad (shiftQuad t Q) := by
  refine ⟨?_, ?_⟩
  · unfold shiftQuad
    rw [Finset.card_image_of_injective Q (fun a b h => add_right_cancel h)]
    exact hQ.1
  · intro l
    have hbij : {q ∈ shiftQuad t Q | q - l ∈ pgD} =
        ({q ∈ Q | q - (l - t) ∈ pgD}).image (· + t) := by
      ext x
      simp only [shiftQuad, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, hmem⟩
        refine ⟨a, ⟨ha, ?_⟩, rfl⟩
        have heq : a - (l - t) = a + t - l := by abel
        rwa [heq]
      · rintro ⟨a, ⟨ha, hmem⟩, rfl⟩
        refine ⟨⟨a, ha, rfl⟩, ?_⟩
        have heq : a + t - l = a - (l - t) := by abel
        rwa [heq]
    rw [hbij, Finset.card_image_of_injective _ (fun a b h => add_right_cancel h)]
    exact hQ.2 (l - t)

private lemma missesLine_shift (t : Fin 13) {Q : Finset (Fin 13)} {l : Fin 13}
    (hm : missesLine Q l) : missesLine (shiftQuad t Q) (l + t) := by
  intro q hq
  simp only [shiftQuad, Finset.mem_image] at hq
  rcases hq with ⟨a, ha, rfl⟩
  have heq : a + t - (l + t) = a - l := by abel
  rw [heq]
  exact hm a ha

private lemma quad_has_pt (p : Fin 13) : ∃ Q : Finset (Fin 13), isQuad Q ∧ p ∈ Q := by
  refine ⟨shiftQuad p (baseQuad 0), isQuad_shift p (baseQuad_isQuad 0), ?_⟩
  simp only [shiftQuad, Finset.mem_image]
  exact ⟨0, baseQuad_mem_zero 0, zero_add p⟩

private lemma quad_misses_line (l : Fin 13) :
    ∃ Q : Finset (Fin 13), isQuad Q ∧ missesLine Q l := by
  refine ⟨shiftQuad (l - 2) (baseQuad 0), isQuad_shift (l - 2) (baseQuad_isQuad 0), ?_⟩
  have h := missesLine_shift (l - 2) baseQuad_zero_misses_two
  have heq : (2 : Fin 13) + (l - 2) = l := by abel
  rwa [heq] at h

private lemma quad_has_two_pts {p1 p2 : Fin 13} (hne : p1 ≠ p2) :
    ∃ Q : Finset (Fin 13), isQuad Q ∧ p1 ∈ Q ∧ p2 ∈ Q := by
  have hd : p2 - p1 ≠ 0 := sub_ne_zero.mpr hne.symm
  rcases baseQuad_pt_diff (p2 - p1) hd with ⟨b, a, ha, had⟩
  refine ⟨shiftQuad (p1 - a) (baseQuad b), isQuad_shift (p1 - a) (baseQuad_isQuad b), ?_, ?_⟩
  · simp only [shiftQuad, Finset.mem_image]
    exact ⟨a, ha, by abel⟩
  · simp only [shiftQuad, Finset.mem_image]
    exact ⟨a + (p2 - p1), had, by abel⟩

private lemma quad_misses_two_lines {l1 l2 : Fin 13} (hne : l1 ≠ l2) :
    ∃ Q : Finset (Fin 13), isQuad Q ∧ missesLine Q l1 ∧ missesLine Q l2 := by
  have hd : l2 - l1 ≠ 0 := sub_ne_zero.mpr hne.symm
  rcases baseQuad_line_diff (l2 - l1) hd with ⟨b, l, hm1, hm2⟩
  refine ⟨shiftQuad (l1 - l) (baseQuad b), isQuad_shift (l1 - l) (baseQuad_isQuad b), ?_, ?_⟩
  · have h := missesLine_shift (l1 - l) hm1
    have heq : l + (l1 - l) = l1 := by abel
    rwa [heq] at h
  · have h := missesLine_shift (l1 - l) hm2
    have heq : l + (l2 - l1) + (l1 - l) = l2 := by abel
    rwa [heq] at h

private lemma quad_noninc {p l : Fin 13} (hni : p - l ∉ pgD) :
    ∃ Q : Finset (Fin 13), isQuad Q ∧ p ∈ Q ∧ missesLine Q l := by
  have hni' : (0 : Fin 13) - (l - p) ∉ pgD := by
    have heq : (0 : Fin 13) - (l - p) = p - l := by abel
    rwa [heq]
  rcases baseQuad_noninc (l - p) hni' with ⟨b, hm⟩
  refine ⟨shiftQuad p (baseQuad b), isQuad_shift p (baseQuad_isQuad b), ?_, ?_⟩
  · simp only [shiftQuad, Finset.mem_image]
    exact ⟨0, baseQuad_mem_zero b, zero_add p⟩
  · have h := missesLine_shift p hm
    have heq : l - p + p = l := by abel
    rwa [heq] at h

private lemma pgPairInput_length (p l : Fin 13) : (pgPairInput p l).length = 26 := by
  unfold pgPairInput
  rw [List.length_append, List.length_ofFn, List.length_ofFn]

private lemma pgQuadInput_length (Q : Finset (Fin 13)) : (pgQuadInput Q).length = 26 := by
  unfold pgQuadInput
  rw [List.length_append, List.length_ofFn, List.length_ofFn]

private lemma pgPairInput_getD_pt (p l x : Fin 13) :
    (pgPairInput p l).getD x.val false = Decidable.decide (x = p) := by
  unfold pgPairInput
  have hx : x.val < (List.ofFn fun y : Fin 13 => Decidable.decide (y = p)).length := by
    rw [List.length_ofFn]; exact x.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hx, List.getElem?_eq_getElem hx,
    Option.getD_some, List.getElem_ofFn]

private lemma pgPairInput_getD_ln (p l x : Fin 13) :
    (pgPairInput p l).getD (13 + x.val) false = Decidable.decide (x = l) := by
  unfold pgPairInput
  have h1 : (List.ofFn fun y : Fin 13 => Decidable.decide (y = p)).length = 13 :=
    List.length_ofFn
  have hge : (List.ofFn fun y : Fin 13 => Decidable.decide (y = p)).length ≤ 13 + x.val := by
    omega
  have hx : x.val < (List.ofFn fun y : Fin 13 => Decidable.decide (y = l)).length := by
    rw [List.length_ofFn]; exact x.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, h1, Nat.add_sub_cancel_left,
    List.getElem?_eq_getElem hx, Option.getD_some, List.getElem_ofFn]

private lemma pgQuadInput_getD_pt (Q : Finset (Fin 13)) (x : Fin 13) :
    (pgQuadInput Q).getD x.val false = Decidable.decide (x ∈ Q) := by
  unfold pgQuadInput
  have hx : x.val < (List.ofFn fun y : Fin 13 => Decidable.decide (y ∈ Q)).length := by
    rw [List.length_ofFn]; exact x.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hx, List.getElem?_eq_getElem hx,
    Option.getD_some, List.getElem_ofFn]

private lemma pgQuadInput_getD_ln (Q : Finset (Fin 13)) (x : Fin 13) :
    (pgQuadInput Q).getD (13 + x.val) false = Decidable.decide (∀ q ∈ Q, q - x ∉ pgD) := by
  unfold pgQuadInput
  have h1 : (List.ofFn fun y : Fin 13 => Decidable.decide (y ∈ Q)).length = 13 :=
    List.length_ofFn
  have hge : (List.ofFn fun y : Fin 13 => Decidable.decide (y ∈ Q)).length ≤ 13 + x.val := by
    omega
  have hx : x.val < (List.ofFn fun y : Fin 13 => Decidable.decide (∀ q ∈ Q, q - y ∉ pgD)).length := by
    rw [List.length_ofFn]; exact x.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, h1, Nat.add_sub_cancel_left,
    List.getElem?_eq_getElem hx, Option.getD_some, List.getElem_ofFn]

private lemma quad_on_bit (i : Fin 26) :
    ∃ Q : Finset (Fin 13), isQuad Q ∧ (pgQuadInput Q).getD i.val false = true := by
  by_cases hi : i.val < 13
  · rcases quad_has_pt ⟨i.val, hi⟩ with ⟨Q, hQ, hp⟩
    refine ⟨Q, hQ, ?_⟩
    have hget := pgQuadInput_getD_pt Q ⟨i.val, hi⟩
    simpa [hp] using hget
  · have hl : i.val - 13 < 13 := by omega
    rcases quad_misses_line ⟨i.val - 13, hl⟩ with ⟨Q, hQ, hm⟩
    refine ⟨Q, hQ, ?_⟩
    have hget := pgQuadInput_getD_ln Q ⟨i.val - 13, hl⟩
    have heq : 13 + (i.val - 13) = i.val := by omega
    rw [heq] at hget
    rw [hget]
    exact decide_eq_true hm

private def toPt (p : Fin 13) : Fin 26 := Fin.castAdd 13 p

private def toLn (l : Fin 13) : Fin 26 := Fin.natAdd 13 l

private def adj26 (u v : Fin 26) : Prop :=
  ∃ p l : Fin 13, p - l ∈ pgD ∧ ((u = toPt p ∧ v = toLn l) ∨ (u = toLn l ∧ v = toPt p))

private lemma toPt_val (p : Fin 13) : (toPt p).val = p.val := rfl

private lemma toLn_val (l : Fin 13) : (toLn l).val = 13 + l.val := by
  simp [toLn]
  omega

private lemma toPt_ne_toLn (p l : Fin 13) : toPt p ≠ toLn l := by
  intro h
  have hv := congrArg Fin.val h
  rw [toPt_val, toLn_val] at hv
  omega

private lemma toPt_inj {p1 p2 : Fin 13} (h : toPt p1 = toPt p2) : p1 = p2 := by
  apply Fin.ext
  have hv := congrArg Fin.val h
  simpa [toPt_val] using hv

private lemma toLn_inj {l1 l2 : Fin 13} (h : toLn l1 = toLn l2) : l1 = l2 := by
  apply Fin.ext
  have hv := congrArg Fin.val h
  rw [toLn_val, toLn_val] at hv
  omega

private lemma adj26_no_c4 {c1 c2 u1 u2 : Fin 26} (hc : c1 ≠ c2) (hu : u1 ≠ u2)
    (h11 : adj26 c1 u1) (h12 : adj26 c1 u2) (h21 : adj26 c2 u1) (h22 : adj26 c2 u2) : False := by
  rcases h11 with ⟨p11, l11, hd11, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · rcases h12 with ⟨p12, l12, hd12, ⟨hp1, rfl⟩ | ⟨hbad, _⟩⟩
    · have hp : p11 = p12 := toPt_inj hp1
      subst hp
      rcases h21 with ⟨p21, l21, hd21, ⟨rfl, hl1⟩ | ⟨_, hbad⟩⟩
      · have hl : l11 = l21 := toLn_inj hl1
        subst hl
        rcases h22 with ⟨p22, l22, hd22, ⟨hp2, hl2⟩ | ⟨hbad, _⟩⟩
        · have hp' : p21 = p22 := toPt_inj hp2
          have hl' : l12 = l22 := toLn_inj hl2
          subst hp'; subst hl'
          exact pg_no_c4 p11 p21 l11 l12 (fun h => hc (congrArg toPt h))
            (fun h => hu (congrArg toLn h)) ⟨hd11, hd12, hd21, hd22⟩
        · exact toPt_ne_toLn p21 l22 hbad
      · exact toPt_ne_toLn p21 l11 hbad.symm
    · exact toPt_ne_toLn p11 l12 hbad
  · rcases h12 with ⟨p12, l12, hd12, ⟨hbad, _⟩ | ⟨hl1, rfl⟩⟩
    · exact toPt_ne_toLn p12 l11 hbad.symm
    · have hl : l11 = l12 := toLn_inj hl1
      subst hl
      rcases h21 with ⟨p21, l21, hd21, ⟨_, hbad⟩ | ⟨rfl, hp1⟩⟩
      · exact toPt_ne_toLn p11 l21 hbad
      · have hp : p11 = p21 := toPt_inj hp1
        subst hp
        rcases h22 with ⟨p22, l22, hd22, ⟨hbad, _⟩ | ⟨hl2, hp2⟩⟩
        · exact toPt_ne_toLn p22 l21 hbad.symm
        · have hl' : l21 = l22 := toLn_inj hl2
          have hp' : p12 = p22 := toPt_inj hp2
          subst hl'; subst hp'
          exact pg_no_c4 p11 p12 l11 l21 (fun h => hu (congrArg toPt h))
            (fun h => hc (congrArg toLn h)) ⟨hd11, hd21, hd12, hd22⟩

private def mkEdge (c u : Fin 26) : Fin 13 × Fin 13 :=
  if h : c.val < 13 then
    (⟨c.val, h⟩, ⟨u.val % 13, Nat.mod_lt _ (by decide)⟩)
  else
    (⟨u.val % 13, Nat.mod_lt _ (by decide)⟩, ⟨c.val % 13, Nat.mod_lt _ (by decide)⟩)

private lemma mkEdge_pt_ln (p l : Fin 13) : mkEdge (toPt p) (toLn l) = (p, l) := by
  unfold mkEdge
  have hp : (toPt p).val < 13 := p.isLt
  simp only [hp, ↓reduceDIte]
  apply Prod.ext
  · exact Fin.ext rfl
  · apply Fin.ext
    change (13 + l.val) % 13 = l.val
    rw [Nat.add_mod_left]
    exact Nat.mod_eq_of_lt l.isLt

private lemma mkEdge_ln_pt (l p : Fin 13) : mkEdge (toLn l) (toPt p) = (p, l) := by
  unfold mkEdge
  have hl : ¬ (toLn l).val < 13 := by rw [toLn_val]; omega
  simp only [hl, ↓reduceDIte]
  apply Prod.ext
  · apply Fin.ext
    change p.val % 13 = p.val
    exact Nat.mod_eq_of_lt p.isLt
  · apply Fin.ext
    change (13 + l.val) % 13 = l.val
    rw [Nat.add_mod_left]
    exact Nat.mod_eq_of_lt l.isLt

private lemma foldl_append_length {α β : Type*} (f : List β → α → β) (l : List α) (acc : List β) :
    (l.foldl (fun w g => w ++ [f w g]) acc).length = acc.length + l.length := by
  induction l generalizing acc with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, List.length_append, List.length_singleton]
    omega

private lemma foldl_append_getD_lt {α β : Type*} (f : List β → α → β) (l : List α) (acc : List β)
    (d : β) (k : ℕ) (hk : k < acc.length) :
    (l.foldl (fun w g => w ++ [f w g]) acc).getD k d = acc.getD k d := by
  induction l generalizing acc with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    have hk' : k < (acc ++ [f acc a]).length := by
      rw [List.length_append, List.length_singleton]
      omega
    rw [ih (acc ++ [f acc a]) hk']
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left hk]

private lemma foldl_append_getD_gate {α β : Type*} (f : List β → α → β) (l : List α) (acc : List β)
    (d : β) (j : ℕ) (hj : j < l.length) (defaultA : α) :
    (l.foldl (fun w g => w ++ [f w g]) acc).getD (acc.length + j) d =
      f ((l.take j).foldl (fun w g => w ++ [f w g]) acc) (l.getD j defaultA) := by
  have hsplit : l = l.take j ++ l[j] :: l.drop (j + 1) := by
    have h1 := (List.take_append_drop j l).symm
    have h2 : l.drop j = l[j] :: l.drop (j + 1) := List.drop_eq_getElem_cons hj
    rw [← h2]
    exact h1
  have hget : l.getD j defaultA = l[j] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    rfl
  rw [hget]
  conv_lhs => rw [hsplit]
  rw [List.foldl_append, List.foldl_cons]
  set pre := (l.take j).foldl (fun w g => w ++ [f w g]) acc
  have hprelen : pre.length = acc.length + j := by
    rw [foldl_append_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)]
  have hlt : acc.length + j < (pre ++ [f pre l[j]]).length := by
    rw [List.length_append, List.length_singleton, hprelen]
    omega
  rw [foldl_append_getD_lt f (l.drop (j + 1)) (pre ++ [f pre l[j]]) d (acc.length + j) hlt]
  rw [List.getD_eq_getElem?_getD, ← hprelen]
  simp

private lemma foldl_append_take_getD {α β : Type*} (f : List β → α → β) (l : List α) (acc : List β)
    (d : β) (j i : ℕ) (hj : j ≤ l.length) (hi : i < acc.length + j) :
    ((l.take j).foldl (fun w g => w ++ [f w g]) acc).getD i d =
      (l.foldl (fun w g => w ++ [f w g]) acc).getD i d := by
  have hsplit : l = l.take j ++ l.drop j := (List.take_append_drop j l).symm
  conv_rhs => rw [hsplit, List.foldl_append]
  have hprelen : ((l.take j).foldl (fun w g => w ++ [f w g]) acc).length = acc.length + j := by
    rw [foldl_append_length, List.length_take, Nat.min_eq_left hj]
  rw [foldl_append_getD_lt f (l.drop j) _ d i (hprelen ▸ hi)]

private lemma gateAt_mem {C : Circuit} {j : ℕ} (hj : j < C.gates.length) :
    gateAt C j ∈ C.gates := by
  unfold gateAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  exact List.getElem_mem hj

private lemma lt_gates_of_and {C : Circuit} {j : ℕ} (hop : (gateAt C j).op = GateOp.and) :
    j < C.gates.length := by
  by_contra hge
  push Not at hge
  have hdef : gateAt C j = ⟨GateOp.or, []⟩ := by
    unfold gateAt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
    rfl
  rw [hdef] at hop
  cases hop

private lemma gateOp_and_or {C : Circuit} (hMono : Monotone2 C) {j : ℕ} (hj : j < C.gates.length) :
    (gateAt C j).op = GateOp.and ∨ (gateAt C j).op = GateOp.or := by
  have h := (hMono (gateAt C j) (gateAt_mem hj)).1
  simpa using h

private lemma gate_inputs_len_le {C : Circuit} (hMono : Monotone2 C) {j : ℕ}
    (hj : j < C.gates.length) :
    (gateAt C j).inputs.length ≤ 2 :=
  (hMono (gateAt C j) (gateAt_mem hj)).2

private lemma wires_length (C : Circuit) (inp : List Bool) :
    (C.wires inp).length = inp.length + C.gates.length := by
  unfold Circuit.wires
  exact foldl_append_length _ C.gates inp

private lemma wires_getD_ge (C : Circuit) (inp : List Bool) {w : ℕ}
    (hw : inp.length + C.gates.length ≤ w) :
    (C.wires inp).getD w false = false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]
  · rfl
  · rw [wires_length]; exact hw

private lemma wires_getD_input (C : Circuit) (inp : List Bool) {w : ℕ} (hw : w < inp.length) :
    (C.wires inp).getD w false = inp.getD w false := by
  unfold Circuit.wires
  exact foldl_append_getD_lt _ C.gates inp false w hw

private lemma wires_getD_gate {n : ℕ} {C : Circuit} (hRB : ReadsBack n C)
    (inp : List Bool) (hlen : inp.length = n) {j : ℕ} (hj : j < C.gates.length) :
    (C.wires inp).getD (n + j) false =
      (gateAt C j).op.eval ((gateAt C j).inputs.map fun w => (C.wires inp).getD w false) := by
  unfold Circuit.wires
  have hgate := foldl_append_getD_gate
    (fun w g => g.op.eval (g.inputs.map fun i => w.getD i false))
    C.gates inp false j hj ⟨GateOp.or, []⟩
  rw [hlen] at hgate
  rw [hgate]
  change (gateAt C j).op.eval
      ((gateAt C j).inputs.map fun i =>
        ((C.gates.take j).foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
          inp).getD i false) =
    (gateAt C j).op.eval
      ((gateAt C j).inputs.map fun i =>
        (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
          inp).getD i false)
  congr 1
  apply List.map_congr_left
  intro i hi
  have hilt : i < inp.length + j := by
    rw [hlen]
    exact hRB j hj i hi
  exact foldl_append_take_getD _ C.gates inp false j i (Nat.le_of_lt hj) hilt

private lemma orSets_length (n : ℕ) (C : Circuit) :
    (orSets n C).length = C.gates.length := by
  unfold orSets orStep
  rw [foldl_append_length]
  simp

private lemma orSets_getD_ge (n : ℕ) (C : Circuit) {j : ℕ} (hj : C.gates.length ≤ j) :
    (orSets n C).getD j [] = [] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]
  · rfl
  · rw [orSets_length]; exact hj

private lemma orSets_getD_lt_or (n : ℕ) (C : Circuit) {j : ℕ} (hj : j < C.gates.length)
    (hop : (gateAt C j).op = GateOp.or) :
    (orSets n C).getD j [] =
      j :: ((gateAt C j).inputs.filter (fun w => decide (n ≤ w ∧ w < n + j))).flatMap
        (fun w => (orSets n C).getD (w - n) []) := by
  let _ : DecidableEq GateOp := gateOpDecEq
  unfold orSets orStep
  have h := foldl_append_getD_gate
    (fun cs (g : Gate) => cs.length :: (if g.op = GateOp.or then
      (g.inputs.filter (fun w => decide (n ≤ w ∧ w < n + cs.length))).flatMap
        (fun w => cs.getD (w - n) [])
      else []))
    C.gates [] [] j hj ⟨GateOp.or, []⟩
  simp only [List.length_nil, Nat.zero_add] at h
  rw [h]
  set pre := (C.gates.take j).foldl
    (fun cs (g : Gate) => cs ++ [cs.length :: (if g.op = GateOp.or then
      (g.inputs.filter (fun w => decide (n ≤ w ∧ w < n + cs.length))).flatMap
        (fun w => cs.getD (w - n) [])
      else [])]) []
  have hprelen : pre.length = j := by
    rw [foldl_append_length, List.length_nil, Nat.zero_add, List.length_take,
      Nat.min_eq_left (Nat.le_of_lt hj)]
  change pre.length :: (if (gateAt C j).op = GateOp.or then
      ((gateAt C j).inputs.filter (fun w => decide (n ≤ w ∧ w < n + pre.length))).flatMap
        (fun w => pre.getD (w - n) [])
      else []) = _
  rw [hprelen, ite_eq_left_of_eq_true _ _ (eq_true hop)]
  congr 1
  apply List.flatMap_congr
  intro w hw
  rw [List.mem_filter, decide_eq_true_eq] at hw
  have hlt : w - n < ([] : List (List ℕ)).length + j := by simp; omega
  exact foldl_append_take_getD _ C.gates [] [] j (w - n) (Nat.le_of_lt hj) hlt

private lemma orSets_getD_lt_not_or (n : ℕ) (C : Circuit) {j : ℕ} (hj : j < C.gates.length)
    (hop : (gateAt C j).op ≠ GateOp.or) :
    (orSets n C).getD j [] = [j] := by
  let _ : DecidableEq GateOp := gateOpDecEq
  unfold orSets orStep
  have h := foldl_append_getD_gate
    (fun cs (g : Gate) => cs.length :: (if g.op = GateOp.or then
      (g.inputs.filter (fun w => decide (n ≤ w ∧ w < n + cs.length))).flatMap
        (fun w => cs.getD (w - n) [])
      else []))
    C.gates [] [] j hj ⟨GateOp.or, []⟩
  simp only [List.length_nil, Nat.zero_add] at h
  rw [h]
  set pre := (C.gates.take j).foldl
    (fun cs (g : Gate) => cs ++ [cs.length :: (if g.op = GateOp.or then
      (g.inputs.filter (fun w => decide (n ≤ w ∧ w < n + cs.length))).flatMap
        (fun w => cs.getD (w - n) [])
      else [])]) []
  have hprelen : pre.length = j := by
    rw [foldl_append_length, List.length_nil, Nat.zero_add, List.length_take,
      Nat.min_eq_left (Nat.le_of_lt hj)]
  change pre.length :: (if (gateAt C j).op = GateOp.or then
      ((gateAt C j).inputs.filter (fun w => decide (n ≤ w ∧ w < n + pre.length))).flatMap
        (fun w => pre.getD (w - n) [])
      else []) = [j]
  rw [hprelen, ite_eq_right_of_eq_false _ _ (eq_false hop)]

private lemma orReaches_iff {n : ℕ} {C : Circuit} (hRB : ReadsBack n C) (w g : ℕ) :
    OrReaches n C w g ↔
      ∃ j < C.gates.length, w = n + j ∧
        (g = j ∨ ((gateAt C j).op = GateOp.or ∧ ∃ u ∈ (gateAt C j).inputs, OrReaches n C u g)) := by
  constructor
  · rintro ⟨hnw, hmem⟩
    have hlt : w - n < C.gates.length := by
      by_contra hge
      push Not at hge
      rw [orSets_getD_ge n C hge] at hmem
      simp at hmem
    refine ⟨w - n, hlt, by omega, ?_⟩
    by_cases hop : (gateAt C (w - n)).op = GateOp.or
    · rw [orSets_getD_lt_or n C hlt hop, List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · exact Or.inl rfl
      · right
        rw [List.mem_flatMap] at hmem
        rcases hmem with ⟨u, hu, hgu⟩
        rw [List.mem_filter, decide_eq_true_eq] at hu
        exact ⟨hop, u, hu.1, hu.2.1, hgu⟩
    · rw [orSets_getD_lt_not_or n C hlt hop, List.mem_singleton] at hmem
      exact Or.inl hmem
  · rintro ⟨j, hj, rfl, hcase⟩
    refine ⟨Nat.le_add_right n j, ?_⟩
    rw [Nat.add_sub_cancel_left]
    rcases hcase with rfl | ⟨hop, u, hu, hnu, hgu⟩
    · by_cases hop : (gateAt C g).op = GateOp.or
      · rw [orSets_getD_lt_or n C hj hop]; exact List.mem_cons_self
      · rw [orSets_getD_lt_not_or n C hj hop]; exact List.mem_singleton_self g
    · rw [orSets_getD_lt_or n C hj hop, List.mem_cons]
      right
      rw [List.mem_flatMap]
      refine ⟨u, ?_, hgu⟩
      rw [List.mem_filter, decide_eq_true_eq]
      exact ⟨hu, hnu, hRB j hj u hu⟩

private lemma orReaches_self {n : ℕ} {C : Circuit} (hRB : ReadsBack n C)
    {j : ℕ} (hj : j < C.gates.length) :
    OrReaches n C (n + j) j :=
  (orReaches_iff hRB (n + j) j).mpr ⟨j, hj, rfl, Or.inl rfl⟩

private lemma orReaches_le {n : ℕ} {C : Circuit} (hRB : ReadsBack n C) :
    ∀ w g : ℕ, OrReaches n C w g → n + g ≤ w ∧ g < C.gates.length := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro g hwg
    rw [orReaches_iff hRB] at hwg
    rcases hwg with ⟨j, hj, rfl, rfl | ⟨_, u, hu, hug⟩⟩
    · exact ⟨le_rfl, hj⟩
    · have hlt : u < n + j := hRB j hj u hu
      have hrec := ih _ hlt g hug
      exact ⟨by omega, hrec.2⟩

private lemma orReaches_trans {n : ℕ} {C : Circuit} (hRB : ReadsBack n C) :
    ∀ w g h : ℕ, OrReaches n C w g → OrReaches n C (n + g) h → OrReaches n C w h := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro g h hwg hgh
    rw [orReaches_iff hRB] at hwg
    rcases hwg with ⟨j, hj, rfl, rfl | ⟨hop, u, hu, hug⟩⟩
    · exact hgh
    · have hrec := ih _ (hRB j hj u hu) g h hug hgh
      exact (orReaches_iff hRB (n + j) h).mpr ⟨j, hj, rfl, Or.inr ⟨hop, u, hu, hrec⟩⟩

private lemma orReaches_parent {n : ℕ} {C : Circuit} (hRB : ReadsBack n C) :
    ∀ w g : ℕ, OrReaches n C w g →
      w = n + g ∨
        ∃ h < C.gates.length, (gateAt C h).op = GateOp.or ∧ OrReaches n C w h ∧
          n + g ∈ (gateAt C h).inputs := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro g hwg
    rw [orReaches_iff hRB] at hwg
    rcases hwg with ⟨j, hj, rfl, rfl | ⟨hop, u, hu, hug⟩⟩
    · exact Or.inl rfl
    · right
      rcases ih _ (hRB j hj u hu) g hug with rfl | ⟨h, hh, hhop, hreach, hmem⟩
      · exact ⟨j, hj, hop, orReaches_self hRB hj, hu⟩
      · exact ⟨h, hh, hhop,
          (orReaches_iff hRB (n + j) h).mpr ⟨j, hj, rfl, Or.inr ⟨hop, u, hu, hreach⟩⟩, hmem⟩

private lemma wires_true_of_orReaches {n : ℕ} {C : Circuit} (hRB : ReadsBack n C)
    (inp : List Bool) (hlen : inp.length = n) :
    ∀ w g : ℕ, OrReaches n C w g →
      (C.wires inp).getD (n + g) false = true → (C.wires inp).getD w false = true := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro g hwg hg
    rw [orReaches_iff hRB] at hwg
    rcases hwg with ⟨j, hj, rfl, rfl | ⟨hop, u, hu, hug⟩⟩
    · exact hg
    · have hut : (C.wires inp).getD u false = true := ih u (hRB j hj u hu) g hug hg
      rw [wires_getD_gate hRB inp hlen hj, hop]
      simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq, exists_exists_and_eq_and]
      exact ⟨u, hu, hut⟩

private lemma cones_length (n : ℕ) (C : Circuit) :
    (cones n C).length = C.gates.length := by
  unfold cones coneStep
  rw [foldl_append_length]
  simp

private lemma cones_getD_ge (n : ℕ) (C : Circuit) {j : ℕ} (hj : C.gates.length ≤ j) :
    (cones n C).getD j [] = [] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]
  · rfl
  · rw [cones_length]; exact hj

private lemma cones_getD_lt (n : ℕ) (C : Circuit) {j : ℕ} (hj : j < C.gates.length) :
    (cones n C).getD j [] =
      ((gateAt C j).inputs.filter (fun w => decide (n ≤ w ∧ w < n + j))).flatMap
        (fun w => (w - n) :: (cones n C).getD (w - n) []) := by
  unfold cones coneStep
  have h := foldl_append_getD_gate
    (fun cs (g : Gate) =>
      (g.inputs.filter (fun w => decide (n ≤ w ∧ w < n + cs.length))).flatMap
        (fun w => (w - n) :: cs.getD (w - n) []))
    C.gates [] [] j hj ⟨GateOp.or, []⟩
  simp only [List.length_nil, Nat.zero_add] at h
  rw [h]
  set pre := (C.gates.take j).foldl
    (fun cs (g : Gate) => cs ++
      [(g.inputs.filter (fun w => decide (n ≤ w ∧ w < n + cs.length))).flatMap
        (fun w => (w - n) :: cs.getD (w - n) [])]) []
  have hprelen : pre.length = j := by
    rw [foldl_append_length, List.length_nil, Nat.zero_add, List.length_take,
      Nat.min_eq_left (Nat.le_of_lt hj)]
  change (((gateAt C j).inputs.filter (fun w => decide (n ≤ w ∧ w < n + pre.length))).flatMap
      (fun w => (w - n) :: pre.getD (w - n) [])) = _
  rw [hprelen]
  apply List.flatMap_congr
  intro w hw
  rw [List.mem_filter, decide_eq_true_eq] at hw
  congr 1
  have hlt : w - n < ([] : List (List ℕ)).length + j := by simp; omega
  exact foldl_append_take_getD _ C.gates [] [] j (w - n) (Nat.le_of_lt hj) hlt

private lemma inCone_iff {n : ℕ} {C : Circuit} (hRB : ReadsBack n C) (i j : ℕ) :
    InCone n C i j ↔
      j < C.gates.length ∧
        ∃ w ∈ (gateAt C j).inputs, n ≤ w ∧ (i = w - n ∨ InCone n C i (w - n)) := by
  unfold InCone
  constructor
  · intro hmem
    have hj : j < C.gates.length := by
      by_contra hge
      push Not at hge
      rw [cones_getD_ge n C hge] at hmem
      simp at hmem
    refine ⟨hj, ?_⟩
    rw [cones_getD_lt n C hj, List.mem_flatMap] at hmem
    rcases hmem with ⟨w, hw, hiw⟩
    rw [List.mem_filter, decide_eq_true_eq] at hw
    rw [List.mem_cons] at hiw
    exact ⟨w, hw.1, hw.2.1, hiw⟩
  · rintro ⟨hj, w, hw, hnw, hiw⟩
    rw [cones_getD_lt n C hj, List.mem_flatMap]
    refine ⟨w, ?_, ?_⟩
    · rw [List.mem_filter, decide_eq_true_eq]
      exact ⟨hw, hnw, hRB j hj w hw⟩
    · rw [List.mem_cons]
      exact hiw

private lemma inCone_lt {n : ℕ} {C : Circuit} (hRB : ReadsBack n C) :
    ∀ j i : ℕ, InCone n C i j → i < j ∧ j < C.gates.length := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro i hij
    rw [inCone_iff hRB] at hij
    rcases hij with ⟨hj, w, hw, hnw, rfl | hrec⟩
    · have hwlt := hRB j hj w hw
      exact ⟨by omega, hj⟩
    · have hwlt := hRB j hj w hw
      have hsub := ih (w - n) (by omega) i hrec
      exact ⟨by omega, hj⟩

private lemma inCone_trans {n : ℕ} {C : Circuit} (hRB : ReadsBack n C) :
    ∀ c a b : ℕ, InCone n C a b → InCone n C b c → InCone n C a c := by
  intro c
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    intro a b hab hbc
    rw [inCone_iff hRB] at hbc
    rcases hbc with ⟨hc, w, hw, hnw, rfl | hrec⟩
    · exact (inCone_iff hRB a c).mpr ⟨hc, w, hw, hnw, Or.inr hab⟩
    · have hwlt := hRB c hc w hw
      have hsub := ih (w - n) (by omega) a b hab hrec
      exact (inCone_iff hRB a c).mpr ⟨hc, w, hw, hnw, Or.inr hsub⟩

private lemma inCone_of_orReaches_ne {n : ℕ} {C : Circuit} (hRB : ReadsBack n C) :
    ∀ j i : ℕ, OrReaches n C (n + j) i → i ≠ j → InCone n C i j := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro i hji hne
    rw [orReaches_iff hRB] at hji
    rcases hji with ⟨j', hj', heq, rfl | ⟨_, u, hu, hui⟩⟩
    · exact absurd (by omega) hne
    · rcases (by omega : j = j') with rfl
      have hnu : n ≤ u := hui.1
      have hult : u < n + j := hRB j hj' u hu
      by_cases hiu : i = u - n
      · exact (inCone_iff hRB i j).mpr ⟨hj', u, hu, hnu, Or.inl hiu⟩
      · have hui' : OrReaches n C (n + (u - n)) i := by
          have : n + (u - n) = u := by omega
          rwa [this]
        have hsub := ih (u - n) (by omega) i hui' hiu
        exact (inCone_iff hRB i j).mpr ⟨hj', u, hu, hnu, Or.inr hsub⟩

private lemma inCone_of_input_orReaches {n : ℕ} {C : Circuit} (hRB : ReadsBack n C)
    {j w i : ℕ} (hj : j < C.gates.length) (hw : w ∈ (gateAt C j).inputs)
    (hwi : OrReaches n C w i) :
    InCone n C i j := by
  have hnw : n ≤ w := hwi.1
  by_cases hiw : i = w - n
  · exact (inCone_iff hRB i j).mpr ⟨hj, w, hw, hnw, Or.inl hiw⟩
  · have hwi' : OrReaches n C (n + (w - n)) i := by
      have : n + (w - n) = w := by omega
      rwa [this]
    exact (inCone_iff hRB i j).mpr ⟨hj, w, hw, hnw, Or.inr (inCone_of_orReaches_ne hRB (w - n) i hwi' hiw)⟩

private lemma orIn_input {n : ℕ} {C : Circuit} (i : Fin n) :
    orIn n C i.val = {i} := by
  ext u
  unfold orIn
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro (hu | ⟨k, _, ⟨hni, _⟩, _, _⟩)
    · exact Fin.ext hu
    · omega
  · rintro rfl
    exact Or.inl rfl

private lemma orIn_ge {n : ℕ} {C : Circuit} (hRB : ReadsBack n C) {w : ℕ}
    (hw : n + C.gates.length ≤ w) :
    orIn n C w = ∅ := by
  ext u
  unfold orIn
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  rintro (hu | ⟨k, _, hwk, _, _⟩)
  · omega
  · rw [orReaches_iff hRB] at hwk
    rcases hwk with ⟨j, hj, rfl, _⟩
    omega

private lemma orIn_and {n : ℕ} {C : Circuit} (hRB : ReadsBack n C) {j : ℕ}
    (hj : j < C.gates.length) (hop : (gateAt C j).op = GateOp.and) :
    orIn n C (n + j) = ∅ := by
  ext u
  unfold orIn
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  rintro (hu | ⟨k, _, hjk, hkop, _⟩)
  · omega
  · rw [orReaches_iff hRB] at hjk
    rcases hjk with ⟨j', _, heq, hcase⟩
    have hjj' : j' = j := by omega
    subst hjj'
    rcases hcase with rfl | ⟨hor, _⟩
    · rw [hop] at hkop; cases hkop
    · rw [hop] at hor; cases hor

private lemma mem_orIn_or {n : ℕ} {C : Circuit} (hRB : ReadsBack n C) {j : ℕ}
    (hj : j < C.gates.length) (hop : (gateAt C j).op = GateOp.or) (u : Fin n) :
    u ∈ orIn n C (n + j) ↔ ∃ w ∈ (gateAt C j).inputs, u ∈ orIn n C w := by
  unfold orIn
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (hu | ⟨k, hk, hjk, hkop, huk⟩)
    · omega
    · rw [orReaches_iff hRB] at hjk
      rcases hjk with ⟨j', _, heq, hcase⟩
      have hjj' : j' = j := by omega
      subst hjj'
      rcases hcase with rfl | ⟨_, w, hw, hwk⟩
      · exact ⟨u.val, huk, Or.inl rfl⟩
      · exact ⟨w, hw, Or.inr ⟨k, hk, hwk, hkop, huk⟩⟩
  · rintro ⟨w, hw, hEq | ⟨k, hk, hwk, hkop, huk⟩⟩
    · right
      refine ⟨j, hj, orReaches_self hRB hj, hop, ?_⟩
      rwa [hEq]
    · right
      refine ⟨k, hk, ?_, hkop, huk⟩
      exact (orReaches_iff hRB (n + j) k).mpr ⟨j, hj, rfl, Or.inr ⟨hop, w, hw, hwk⟩⟩

private lemma orIn_subset_of_orReaches {n : ℕ} {C : Circuit} (hRB : ReadsBack n C)
    {w g : ℕ} (hwg : OrReaches n C w g) :
    orIn n C (n + g) ⊆ orIn n C w := by
  intro u hu
  unfold orIn at hu ⊢
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  rcases hu with hEq | ⟨k, hk, hgk, hkop, huk⟩
  · omega
  · exact Or.inr ⟨k, hk, orReaches_trans hRB w g k hwg hgk, hkop, huk⟩

private lemma wires_true_of_mem_orIn {n : ℕ} {C : Circuit} (hRB : ReadsBack n C)
    (inp : List Bool) (hlen : inp.length = n) {w : ℕ} {i : Fin n}
    (hi : i ∈ orIn n C w) (hit : inp.getD i.val false = true) :
    (C.wires inp).getD w false = true := by
  unfold orIn at hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  rcases hi with rfl | ⟨k, hk, hwk, hkop, hik⟩
  · rw [wires_getD_input C inp (hlen.symm ▸ i.isLt)]
    exact hit
  · apply wires_true_of_orReaches hRB inp hlen w k hwk
    rw [wires_getD_gate hRB inp hlen hk, hkop]
    simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq, exists_exists_and_eq_and]
    refine ⟨i.val, hik, ?_⟩
    rw [wires_getD_input C inp (hlen.symm ▸ i.isLt)]
    exact hit

private lemma wires_true_decomp {n : ℕ} {C : Circuit}
    (hMono : Monotone2 C) (hRB : ReadsBack n C)
    (inp : List Bool) (hlen : inp.length = n) :
    ∀ w : ℕ, (C.wires inp).getD w false = true →
      (∃ i ∈ orIn n C w, inp.getD i.val false = true) ∨
      (∃ g : ℕ, (gateAt C g).op = GateOp.and ∧ OrReaches n C w g ∧
        (C.wires inp).getD (n + g) false = true) := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hwt
    by_cases hlt : w < n
    · left
      refine ⟨⟨w, hlt⟩, ?_, ?_⟩
      · rw [orIn_input ⟨w, hlt⟩]; exact Finset.mem_singleton_self _
      · rwa [wires_getD_input C inp (hlen.symm ▸ hlt)] at hwt
    · by_cases hge : n + C.gates.length ≤ w
      · exfalso
        have hf : (C.wires inp).getD w false = false :=
          wires_getD_ge C inp (by omega)
        rw [hf] at hwt
        cases hwt
      · set j := w - n
        have hwj : w = n + j := by omega
        have hj : j < C.gates.length := by omega
        rw [hwj] at hwt ⊢
        rcases gateOp_and_or hMono hj with hand | hor
        · exact Or.inr ⟨j, hand, orReaches_self hRB hj, hwt⟩
        · rw [wires_getD_gate hRB inp hlen hj, hor] at hwt
          simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq, exists_exists_and_eq_and] at hwt
          rcases hwt with ⟨u, hu, hut⟩
          have hult : u < w := by
            have := hRB j hj u hu
            omega
          rcases ih u hult hut with ⟨i, hi, hit⟩ | ⟨g, hgop, hug, hgt⟩
          · exact Or.inl ⟨i, (mem_orIn_or hRB hj hor i).mpr ⟨u, hu, hi⟩, hit⟩
          · exact Or.inr ⟨g, hgop, (orReaches_iff hRB (n + j) g).mpr
              ⟨j, hj, rfl, Or.inr ⟨hor, u, hu, hug⟩⟩, hgt⟩

private lemma wires_iff_orIn_inCone {n : ℕ} {C : Circuit}
    (hMono : Monotone2 C) (hRB : ReadsBack n C)
    (hNoAnd : ¬ ∃ i j : ℕ, (gateAt C i).op = GateOp.and ∧ (gateAt C j).op = GateOp.and ∧
      InCone n C i j)
    {g : ℕ} (hgop : (gateAt C g).op = GateOp.and)
    (inp : List Bool) (hlen : inp.length = n) :
    ∀ w : ℕ, (w < n ∨ (n ≤ w ∧ InCone n C (w - n) g)) →
      ((C.wires inp).getD w false = true ↔ ∃ i ∈ orIn n C w, inp.getD i.val false = true) := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw
    rcases hw with hlt | ⟨hnw, hcone⟩
    · rw [wires_getD_input C inp (hlen.symm ▸ hlt)]
      have heq : orIn n C w = {⟨w, hlt⟩} := orIn_input ⟨w, hlt⟩
      rw [heq]
      simp
    · set k := w - n
      have hwk : w = n + k := by omega
      have hkt := inCone_lt hRB g k hcone
      have hk : k < C.gates.length := by omega
      have hkop : (gateAt C k).op = GateOp.or := by
        rcases gateOp_and_or hMono hk with hand | hor
        · exfalso
          exact hNoAnd ⟨k, g, hand, hgop, hcone⟩
        · exact hor
      rw [hwk, wires_getD_gate hRB inp hlen hk, hkop]
      simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq, exists_exists_and_eq_and]
      constructor
      · rintro ⟨u, hu, hut⟩
        have hult : u < w := by
          have := hRB k hk u hu
          omega
        have hucond : u < n ∨ (n ≤ u ∧ InCone n C (u - n) g) := by
          by_cases h1 : u < n
          · exact Or.inl h1
          · right
            refine ⟨by omega, ?_⟩
            have hku : InCone n C (u - n) k :=
              (inCone_iff hRB (u - n) k).mpr ⟨hk, u, hu, by omega, Or.inl rfl⟩
            exact inCone_trans hRB g (u - n) k hku hcone
        rcases (ih u hult hucond).mp hut with ⟨i, hi, hit⟩
        exact ⟨i, (mem_orIn_or hRB hk hkop i).mpr ⟨u, hu, hi⟩, hit⟩
      · rintro ⟨i, hi, hit⟩
        rcases (mem_orIn_or hRB hk hkop i).mp hi with ⟨u, hu, hui⟩
        have hult : u < w := by
          have := hRB k hk u hu
          omega
        have hucond : u < n ∨ (n ≤ u ∧ InCone n C (u - n) g) := by
          by_cases h1 : u < n
          · exact Or.inl h1
          · right
            refine ⟨by omega, ?_⟩
            have hku : InCone n C (u - n) k :=
              (inCone_iff hRB (u - n) k).mpr ⟨hk, u, hu, by omega, Or.inl rfl⟩
            exact inCone_trans hRB g (u - n) k hku hcone
        exact ⟨u, hu, (ih u hult hucond).mpr ⟨i, hui, hit⟩⟩

private lemma and_gate_eval_iff {n : ℕ} {C : Circuit}
    (hMono : Monotone2 C) (hRB : ReadsBack n C)
    (hNoAnd : ¬ ∃ i j : ℕ, (gateAt C i).op = GateOp.and ∧ (gateAt C j).op = GateOp.and ∧
      InCone n C i j)
    {g : ℕ} (hgop : (gateAt C g).op = GateOp.and)
    (inp : List Bool) (hlen : inp.length = n) :
    (C.wires inp).getD (n + g) false = true ↔
      ∀ w ∈ (gateAt C g).inputs, ∃ i ∈ orIn n C w, inp.getD i.val false = true := by
  have hg : g < C.gates.length := lt_gates_of_and hgop
  rw [wires_getD_gate hRB inp hlen hg, hgop]
  simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  constructor
  · intro h w hw
    have hwcond : w < n ∨ (n ≤ w ∧ InCone n C (w - n) g) := by
      by_cases h1 : w < n
      · exact Or.inl h1
      · exact Or.inr ⟨by omega, (inCone_iff hRB (w - n) g).mpr ⟨hg, w, hw, by omega, Or.inl rfl⟩⟩
    exact (wires_iff_orIn_inCone hMono hRB hNoAnd hgop inp hlen w hwcond).mp (h w hw)
  · intro h w hw
    have hwcond : w < n ∨ (n ≤ w ∧ InCone n C (w - n) g) := by
      by_cases h1 : w < n
      · exact Or.inl h1
      · exact Or.inr ⟨by omega, (inCone_iff hRB (w - n) g).mpr ⟨hg, w, hw, by omega, Or.inl rfl⟩⟩
    exact (wires_iff_orIn_inCone hMono hRB hNoAnd hgop inp hlen w hwcond).mpr (h w hw)

private lemma append_bit_length (inp : List Bool) (bit : Bool) (h : inp.length = 26) :
    (inp ++ [bit]).length = 27 := by simp [h]

private lemma getD_append_bit_lt (inp : List Bool) (bit : Bool) {i : ℕ} (hi : i < inp.length) :
    (inp ++ [bit]).getD i false = inp.getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma getD_append_bit_last (inp : List Bool) (bit : Bool) (h : inp.length = 26) :
    (inp ++ [bit]).getD 26 false = bit := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), h]
  rfl

private lemma quad_on_active_bit (inp : List Bool) (bit : Bool) (hlen : inp.length = 26)
    (i : Fin 27) (hit : (inp ++ [bit]).getD i.val false = true) :
    ∃ Q, isQuad Q ∧ (pgQuadInput Q ++ [bit]).getD i.val false = true := by
  by_cases hi : i.val < 26
  · rcases quad_on_bit ⟨i.val, hi⟩ with ⟨Q, hQ, hget⟩
    exact ⟨Q, hQ, (getD_append_bit_lt _ _ (by rw [pgQuadInput_length]; exact hi)).trans hget⟩
  · have hv : i.val = 26 := by omega
    rw [hv, getD_append_bit_last _ _ hlen] at hit
    refine ⟨baseQuad 0, baseQuad_isQuad 0, ?_⟩
    rw [hv, getD_append_bit_last _ _ (pgQuadInput_length _)]
    exact hit

-- Project each OR cone onto the point and line inputs.
private def liveOrIn (C : Circuit) (w : ℕ) : Finset (Fin 26) :=
  Finset.univ.filter fun i : Fin 26 => i.castSucc ∈ orIn 27 C w

private lemma mem_liveOrIn {C : Circuit} {w : ℕ} {i : Fin 26} :
    i ∈ liveOrIn C w ↔ i.castSucc ∈ orIn 27 C w := by
  simp [liveOrIn]

private lemma mem_liveOrIn_or {C : Circuit} (hRB : ReadsBack 27 C) {j : ℕ}
    (hj : j < C.gates.length) (hop : (gateAt C j).op = GateOp.or) (u : Fin 26) :
    u ∈ liveOrIn C (27 + j) ↔ ∃ w ∈ (gateAt C j).inputs, u ∈ liveOrIn C w := by
  simpa only [mem_liveOrIn] using mem_orIn_or hRB hj hop u.castSucc

private lemma liveOrIn_subset {C : Circuit} (hRB : ReadsBack 27 C)
    {w g : ℕ} (hwg : OrReaches 27 C w g) : liveOrIn C (27 + g) ⊆ liveOrIn C w :=
  fun _ hu => mem_liveOrIn.mpr (orIn_subset_of_orReaches hRB hwg (mem_liveOrIn.mp hu))

private lemma liveOrIn_ge {C : Circuit} (hRB : ReadsBack 27 C) {w : ℕ}
    (hw : 27 + C.gates.length ≤ w) : liveOrIn C w = ∅ := by
  simp [liveOrIn, orIn_ge hRB hw]

private lemma liveOrIn_and {C : Circuit} (hRB : ReadsBack 27 C) {j : ℕ}
    (hj : j < C.gates.length) (hop : (gateAt C j).op = GateOp.and) :
    liveOrIn C (27 + j) = ∅ := by
  simp [liveOrIn, orIn_and hRB hj hop]

private lemma liveOrIn_card_le_one {C : Circuit} {w : ℕ} (hw : w < 27) :
    (liveOrIn C w).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  have h : orIn 27 C w = {⟨w, hw⟩} := orIn_input ⟨w, hw⟩
  rw [mem_liveOrIn, h, Finset.mem_singleton] at ha hb
  exact Fin.ext (congrArg (fun z : Fin 27 => z.val) (ha.trans hb.symm))

private lemma live_hit_extend {C : Circuit} {w : ℕ} {inp : List Bool} {bit : Bool}
    (hlen : inp.length = 26)
    (h : ∃ i ∈ liveOrIn C w, inp.getD i.val false = true) :
    ∃ i ∈ orIn 27 C w, (inp ++ [bit]).getD i.val false = true := by
  rcases h with ⟨i, hi, hit⟩
  exact ⟨i.castSucc, mem_liveOrIn.mp hi,
    (getD_append_bit_lt inp bit (by rw [hlen]; exact i.isLt)).trans hit⟩

private lemma live_hit_of_active {C : Circuit} {w : ℕ} {inp : List Bool} {bit : Bool}
    (hlen : inp.length = 26)
    (h : ∃ i ∈ orIn 27 C w, (inp ++ [bit]).getD i.val false = true)
    (hlive : ∀ i ∈ orIn 27 C w, (inp ++ [bit]).getD i.val false = true → i.val < 26) :
    ∃ i ∈ liveOrIn C w, inp.getD i.val false = true := by
  rcases h with ⟨i, hi, hit⟩
  have hi26 := hlive i hi hit
  let j : Fin 26 := ⟨i.val, hi26⟩
  have hj : j.castSucc = i := Fin.ext rfl
  refine ⟨j, mem_liveOrIn.mpr (hj ▸ hi), ?_⟩
  rw [getD_append_bit_lt inp bit (by omega : i.val < inp.length)] at hit
  exact hit

open Classical in
private noncomputable def bigOrReach (C : Circuit) (W : Finset ℕ) : Finset ℕ :=
  (Finset.range C.gates.length).filter fun g =>
    (gateAt C g).op = GateOp.or ∧ 2 ≤ (liveOrIn C (27 + g)).card ∧ ∃ w ∈ W, OrReaches 27 C w g

private lemma leaf_count_bound {C : Circuit} (hMono : Monotone2 C) (hRB : ReadsBack 27 C) :
    ∀ k : ℕ, ∀ W : Finset ℕ, (bigOrReach C W).card = k →
      (W.biUnion (liveOrIn C)).card ≤ W.card + k := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro W hk
    by_cases hne : (bigOrReach C W).Nonempty
    · set M := bigOrReach C W
      set m := M.max' hne
      have hmM : m ∈ M := Finset.max'_mem M hne
      have hm_props : m < C.gates.length ∧ (gateAt C m).op = GateOp.or ∧
          2 ≤ (liveOrIn C (27 + m)).card ∧ ∃ w ∈ W, OrReaches 27 C w m := by
        simpa [M, bigOrReach, Finset.mem_filter, Finset.mem_range] using hmM
      have hmax_unique : ∀ w ∈ W, OrReaches 27 C w m → w = 27 + m := by
        intro w hw hwm
        have hle := orReaches_le hRB w m hwm
        rw [orReaches_iff hRB] at hwm
        rcases hwm with ⟨j, hj, rfl, hcase⟩
        by_contra hne_w
        have hmj : m ≠ j := fun h => hne_w (by omega)
        rcases hcase with hEq | ⟨hjop, u, hu, hug⟩
        · exact hmj hEq
        · have hjM : j ∈ M := by
            simp only [M, bigOrReach, Finset.mem_filter, Finset.mem_range]
            refine ⟨hj, hjop, ?_, 27 + j, hw, orReaches_self hRB hj⟩
            have hsub : liveOrIn C (27 + m) ⊆ liveOrIn C (27 + j) :=
              liveOrIn_subset hRB
                ((orReaches_iff hRB (27 + j) m).mpr ⟨j, hj, rfl, Or.inr ⟨hjop, u, hu, hug⟩⟩)
            exact le_trans hm_props.2.2.1 (Finset.card_le_card hsub)
          have hjle : j ≤ m := Finset.le_max' M j hjM
          omega
      have hnmW : 27 + m ∈ W := by
        rcases hm_props.2.2.2 with ⟨w, hw, hwm⟩
        rwa [hmax_unique w hw hwm] at hw
      set W' : Finset ℕ := (gateAt C m).inputs.toFinset ∪ (W.erase (27 + m))
      have hbi : W.biUnion (liveOrIn C) ⊆ W'.biUnion (liveOrIn C) := by
        intro u hu
        rw [Finset.mem_biUnion] at hu ⊢
        rcases hu with ⟨w, hw, huw⟩
        by_cases hwm : w = 27 + m
        · subst hwm
          rcases (mem_liveOrIn_or hRB hm_props.1 hm_props.2.1 u).mp huw with ⟨v, hv, huv⟩
          exact ⟨v, Finset.mem_union_left _ (List.mem_toFinset.mpr hv), huv⟩
        · exact ⟨w, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hwm, hw⟩), huw⟩
      have hW'card : W'.card ≤ W.card + 1 := by
        have h1 : W'.card ≤ (gateAt C m).inputs.toFinset.card + (W.erase (27 + m)).card :=
          Finset.card_union_le _ _
        have h2 : (gateAt C m).inputs.toFinset.card ≤ (gateAt C m).inputs.length :=
          List.toFinset_card_le _
        have h3 : (gateAt C m).inputs.length ≤ 2 := gate_inputs_len_le hMono hm_props.1
        have h4 : (W.erase (27 + m)).card + 1 = W.card := Finset.card_erase_add_one hnmW
        omega
      have hM'sub : bigOrReach C W' ⊆ M.erase m := by
        intro g hg
        simp only [bigOrReach, Finset.mem_filter, Finset.mem_range] at hg
        rcases hg with ⟨hglt, hgop, hgcard, w', hw', hw'g⟩
        rw [Finset.mem_erase]
        have hgM : g ∈ M := by
          simp only [M, bigOrReach, Finset.mem_filter, Finset.mem_range]
          refine ⟨hglt, hgop, hgcard, ?_⟩
          rw [Finset.mem_union] at hw'
          rcases hw' with hmem | herase
          · rw [List.mem_toFinset] at hmem
            exact ⟨27 + m, hnmW,
              (orReaches_iff hRB (27 + m) g).mpr ⟨m, hm_props.1, rfl, Or.inr ⟨hm_props.2.1, w', hmem, hw'g⟩⟩⟩
          · exact ⟨w', (Finset.mem_erase.mp herase).2, hw'g⟩
        refine ⟨?_, hgM⟩
        intro hgm
        subst hgm
        rw [Finset.mem_union] at hw'
        rcases hw' with hmem | herase
        · rw [List.mem_toFinset] at hmem
          have hle := (orReaches_le hRB _ _ hw'g).1
          have hlt := hRB m hm_props.1 w' hmem
          omega
        · rcases Finset.mem_erase.mp herase with ⟨hne', hw'W⟩
          exact hne' (hmax_unique w' hw'W hw'g)
      have hM'card_le : (bigOrReach C W').card ≤ (M.erase m).card :=
        Finset.card_le_card hM'sub
      have hMerase : (M.erase m).card + 1 = k := by
        rw [Finset.card_erase_add_one hmM, hk]
      have hM'lt : (bigOrReach C W').card < k := by omega
      have hrec := ih _ hM'lt W' rfl
      have hbi_card : (W.biUnion (liveOrIn C)).card ≤ (W'.biUnion (liveOrIn C)).card :=
        Finset.card_le_card hbi
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hle1 : ∀ w ∈ W, (liveOrIn C w).card ≤ 1 := by
        intro w hw
        by_contra hgt
        push Not at hgt
        have hge2 : 2 ≤ (liveOrIn C w).card := hgt
        by_cases hlt : w < 27
        · have hle := liveOrIn_card_le_one (C := C) (w := w) hlt
          omega
        · by_cases hge : 27 + C.gates.length ≤ w
          · rw [liveOrIn_ge hRB hge, Finset.card_empty] at hge2
            omega
          · set j := w - 27
            have hwEq : w = 27 + j := by omega
            have hj : j < C.gates.length := by omega
            rw [hwEq] at hge2 hw
            rcases gateOp_and_or hMono hj with hop | hop
            · rw [liveOrIn_and hRB hj hop, Finset.card_empty] at hge2
              omega
            · have hjM : j ∈ bigOrReach C W := by
                simp only [bigOrReach, Finset.mem_filter, Finset.mem_range]
                exact ⟨hj, hop, hge2, 27 + j, hw, orReaches_self hRB hj⟩
              rw [hne] at hjM
              simp at hjM
      have hbi : (W.biUnion (liveOrIn C)).card ≤ ∑ w ∈ W, (liveOrIn C w).card :=
        Finset.card_biUnion_le
      have hsum : ∑ w ∈ W, (liveOrIn C w).card ≤ ∑ _w ∈ W, 1 :=
        Finset.sum_le_sum hle1
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum
      omega

private lemma clean_and_structure {C : Circuit} {bit : Bool}
    (hMono : Monotone2 C) (hRB : ReadsBack 27 C)
    (hNoAnd : ¬ ∃ i j : ℕ, (gateAt C i).op = GateOp.and ∧ (gateAt C j).op = GateOp.and ∧
      InCone 27 C i j)
    {g : ℕ} (hgop : (gateAt C g).op = GateOp.and)
    (hquad : ∀ Q : Finset (Fin 13), isQuad Q → (C.wires (pgQuadInput Q ++ [bit])).getD (27 + g) false = false)
    (hpos : ∃ p l : Fin 13, p - l ∈ pgD ∧ (C.wires (pgPairInput p l ++ [bit])).getD (27 + g) false = true) :
    ∃ (c : Fin 26) (w : ℕ), w ∈ (gateAt C g).inputs ∧
      (∀ u ∈ liveOrIn C w, adj26 c u) ∧
      (∀ p l : Fin 13, (C.wires (pgPairInput p l ++ [bit])).getD (27 + g) false = true →
        (c = toPt p ∧ toLn l ∈ liveOrIn C w) ∨ (c = toLn l ∧ toPt p ∈ liveOrIn C w)) := by
  have hg : g < C.gates.length := lt_gates_of_and hgop
  have hlen : (gateAt C g).inputs.length ≤ 2 := gate_inputs_len_le hMono hg

  have eval_quad_false : ∀ Q : Finset (Fin 13), isQuad Q →
      ¬ ∀ w ∈ (gateAt C g).inputs, ∃ i ∈ orIn 27 C w,
        (pgQuadInput Q ++ [bit]).getD i.val false = true := by
    intro Q hQ hall
    have ht := (and_gate_eval_iff hMono hRB hNoAnd hgop _ (append_bit_length _ _ (pgQuadInput_length Q))).mpr hall
    have hf := hquad Q hQ
    rw [ht] at hf
    cases hf
  rcases h : (gateAt C g).inputs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
  · exfalso
    apply eval_quad_false (baseQuad 0) (baseQuad_isQuad 0)
    intro w hw
    rw [h] at hw
    cases hw
  · exfalso
    rcases hpos with ⟨p0, l0, _, hpt⟩
    have ha := (and_gate_eval_iff hMono hRB hNoAnd hgop _ (append_bit_length _ _ (pgPairInput_length p0 l0))).mp hpt
    rw [h] at ha
    rcases ha a (List.mem_singleton_self a) with ⟨i, hi, hit⟩
    rcases quad_on_active_bit _ _ (pgPairInput_length p0 l0) i hit with ⟨Q, hQ, hQi⟩
    apply eval_quad_false Q hQ
    intro w hw
    rw [h, List.mem_singleton] at hw
    subst hw
    exact ⟨i, hi, hQi⟩
  · have hquad_full : ∀ Q, isQuad Q →
        ¬ ((∃ i ∈ orIn 27 C a, (pgQuadInput Q ++ [bit]).getD i.val false = true) ∧
           (∃ j ∈ orIn 27 C b, (pgQuadInput Q ++ [bit]).getD j.val false = true)) := by
      intro Q hQ ⟨hi, hj⟩
      apply eval_quad_false Q hQ
      intro w hw
      rw [h] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact hi
      · exact hj
    have hquad_ab : ∀ Q, isQuad Q →
        ¬ ((∃ i ∈ liveOrIn C a, (pgQuadInput Q).getD i.val false = true) ∧
           (∃ j ∈ liveOrIn C b, (pgQuadInput Q).getD j.val false = true)) := by
      intro Q hQ ⟨hi, hj⟩
      exact hquad_full Q hQ
        ⟨live_hit_extend (pgQuadInput_length Q) hi, live_hit_extend (pgQuadInput_length Q) hj⟩
    have hpair_ab : ∀ p l : Fin 13, (C.wires (pgPairInput p l ++ [bit])).getD (27 + g) false = true ↔
        (∃ i ∈ liveOrIn C a, (pgPairInput p l).getD i.val false = true) ∧
        (∃ j ∈ liveOrIn C b, (pgPairInput p l).getD j.val false = true) := by
      intro p l
      rw [and_gate_eval_iff hMono hRB hNoAnd hgop _ (append_bit_length _ _ (pgPairInput_length p l)), h]
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      constructor
      · rintro ⟨ha, hb⟩
        -- A true fixed input would also activate this operand on the other operand's rejecting test.
        have no_last : ∀ i : Fin 27, (pgPairInput p l ++ [bit]).getD i.val false = true →
            ¬ i.val < 26 → ∀ Q, (pgQuadInput Q ++ [bit]).getD i.val false = true := by
          intro i hit hi Q
          have hv : i.val = 26 := by omega
          rw [hv, getD_append_bit_last _ _ (pgPairInput_length p l)] at hit
          rw [hv, getD_append_bit_last _ _ (pgQuadInput_length Q)]
          exact hit
        refine ⟨live_hit_of_active (pgPairInput_length p l) ha ?_,
          live_hit_of_active (pgPairInput_length p l) hb ?_⟩
        · intro i hi hit
          by_contra hlast
          rcases hb with ⟨j, hj, hjt⟩
          rcases quad_on_active_bit _ _ (pgPairInput_length p l) j hjt with ⟨Q, hQ, hQj⟩
          exact hquad_full Q hQ ⟨⟨i, hi, no_last i hit hlast Q⟩, ⟨j, hj, hQj⟩⟩
        · intro j hj hjt
          by_contra hlast
          rcases ha with ⟨i, hi, hit⟩
          rcases quad_on_active_bit _ _ (pgPairInput_length p l) i hit with ⟨Q, hQ, hQi⟩
          exact hquad_full Q hQ ⟨⟨i, hi, hQi⟩, ⟨j, hj, no_last j hjt hlast Q⟩⟩
      · rintro ⟨ha, hb⟩
        exact ⟨live_hit_extend (pgPairInput_length p l) ha, live_hit_extend (pgPairInput_length p l) hb⟩
    have hne : (liveOrIn C a).Nonempty ∧ (liveOrIn C b).Nonempty := by
      rcases hpos with ⟨p0, l0, _, hpt⟩
      rcases (hpair_ab p0 l0).mp hpt with ⟨⟨i, hi, _⟩, ⟨j, hj, _⟩⟩
      exact ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    have hno_two_pts : ∀ p1 p2 : Fin 13, toPt p1 ∈ liveOrIn C a → toPt p2 ∈ liveOrIn C b → False := by
      intro p1 p2 hp1 hp2
      by_cases heq : p1 = p2
      · subst heq
        rcases quad_has_pt p1 with ⟨Q, hQ, hmem⟩
        apply hquad_ab Q hQ
        have hv : (pgQuadInput Q).getD (toPt p1).val false = true := by
          rw [toPt_val, pgQuadInput_getD_pt]; exact decide_eq_true hmem
        exact ⟨⟨toPt p1, hp1, hv⟩, ⟨toPt p1, hp2, hv⟩⟩
      · rcases quad_has_two_pts heq with ⟨Q, hQ, hmem1, hmem2⟩
        apply hquad_ab Q hQ
        have hv1 : (pgQuadInput Q).getD (toPt p1).val false = true := by
          rw [toPt_val, pgQuadInput_getD_pt]; exact decide_eq_true hmem1
        have hv2 : (pgQuadInput Q).getD (toPt p2).val false = true := by
          rw [toPt_val, pgQuadInput_getD_pt]; exact decide_eq_true hmem2
        exact ⟨⟨toPt p1, hp1, hv1⟩, ⟨toPt p2, hp2, hv2⟩⟩
    have hno_two_lns : ∀ l1 l2 : Fin 13, toLn l1 ∈ liveOrIn C a → toLn l2 ∈ liveOrIn C b → False := by
      intro l1 l2 hl1 hl2
      by_cases heq : l1 = l2
      · subst heq
        rcases quad_misses_line l1 with ⟨Q, hQ, hm⟩
        apply hquad_ab Q hQ
        have hv : (pgQuadInput Q).getD (toLn l1).val false = true := by
          rw [toLn_val, pgQuadInput_getD_ln]; exact decide_eq_true hm
        exact ⟨⟨toLn l1, hl1, hv⟩, ⟨toLn l1, hl2, hv⟩⟩
      · rcases quad_misses_two_lines heq with ⟨Q, hQ, hm1, hm2⟩
        apply hquad_ab Q hQ
        have hv1 : (pgQuadInput Q).getD (toLn l1).val false = true := by
          rw [toLn_val, pgQuadInput_getD_ln]; exact decide_eq_true hm1
        have hv2 : (pgQuadInput Q).getD (toLn l2).val false = true := by
          rw [toLn_val, pgQuadInput_getD_ln]; exact decide_eq_true hm2
        exact ⟨⟨toLn l1, hl1, hv1⟩, ⟨toLn l2, hl2, hv2⟩⟩
    have hcross_adj : ∀ i ∈ liveOrIn C a, ∀ j ∈ liveOrIn C b, adj26 i j := by
      intro i hi j hj
      by_cases h1 : i.val < 13
      · have hiEq : i = toPt ⟨i.val, h1⟩ := Fin.ext rfl
        rw [hiEq] at hi ⊢
        by_cases h2 : j.val < 13
        · have hjEq : j = toPt ⟨j.val, h2⟩ := Fin.ext rfl
          rw [hjEq] at hj
          exact False.elim (hno_two_pts _ _ hi hj)
        · have hjEq : j = toLn ⟨j.val - 13, by omega⟩ := by
            apply Fin.ext; rw [toLn_val]; dsimp; omega
          rw [hjEq] at hj ⊢
          have hinc : ⟨i.val, h1⟩ - ⟨j.val - 13, by omega⟩ ∈ pgD := by
            by_contra hni
            rcases quad_noninc hni with ⟨Q, hQ, hmem, hm⟩
            apply hquad_ab Q hQ
            have hv1 : (pgQuadInput Q).getD (toPt ⟨i.val, h1⟩).val false = true := by
              rw [toPt_val, pgQuadInput_getD_pt]; exact decide_eq_true hmem
            have hv2 : (pgQuadInput Q).getD (toLn ⟨j.val - 13, by omega⟩).val false = true := by
              rw [toLn_val, pgQuadInput_getD_ln]; exact decide_eq_true hm
            exact ⟨⟨toPt ⟨i.val, h1⟩, hi, hv1⟩, ⟨toLn ⟨j.val - 13, by omega⟩, hj, hv2⟩⟩
          exact ⟨⟨i.val, h1⟩, ⟨j.val - 13, by omega⟩, hinc, Or.inl ⟨rfl, rfl⟩⟩
      · have hiEq : i = toLn ⟨i.val - 13, by omega⟩ := by
          apply Fin.ext; rw [toLn_val]; dsimp; omega
        rw [hiEq] at hi ⊢
        by_cases h2 : j.val < 13
        · have hjEq : j = toPt ⟨j.val, h2⟩ := Fin.ext rfl
          rw [hjEq] at hj ⊢
          have hinc : ⟨j.val, h2⟩ - ⟨i.val - 13, by omega⟩ ∈ pgD := by
            by_contra hni
            rcases quad_noninc hni with ⟨Q, hQ, hmem, hm⟩
            apply hquad_ab Q hQ
            have hv1 : (pgQuadInput Q).getD (toLn ⟨i.val - 13, by omega⟩).val false = true := by
              rw [toLn_val, pgQuadInput_getD_ln]; exact decide_eq_true hm
            have hv2 : (pgQuadInput Q).getD (toPt ⟨j.val, h2⟩).val false = true := by
              rw [toPt_val, pgQuadInput_getD_pt]; exact decide_eq_true hmem
            exact ⟨⟨toLn ⟨i.val - 13, by omega⟩, hi, hv1⟩, ⟨toPt ⟨j.val, h2⟩, hj, hv2⟩⟩
          exact ⟨⟨j.val, h2⟩, ⟨i.val - 13, by omega⟩, hinc, Or.inr ⟨rfl, rfl⟩⟩
        · have hjEq : j = toLn ⟨j.val - 13, by omega⟩ := by
            apply Fin.ext; rw [toLn_val]; dsimp; omega
          rw [hjEq] at hj
          exact False.elim (hno_two_lns _ _ hi hj)
    have hcard_one : (liveOrIn C a).card = 1 ∨ (liveOrIn C b).card = 1 := by
      by_contra hboth
      push Not at hboth
      have h1a : 1 < (liveOrIn C a).card := by
        have hposa := Finset.card_pos.mpr hne.1
        omega
      have h1b : 1 < (liveOrIn C b).card := by
        have hposb := Finset.card_pos.mpr hne.2
        omega
      rcases Finset.one_lt_card.mp h1a with ⟨u1, hu1, u2, hu2, hune⟩
      rcases Finset.one_lt_card.mp h1b with ⟨v1, hv1, v2, hv2, hvne⟩
      exact adj26_no_c4 hune hvne (hcross_adj u1 hu1 v1 hv1) (hcross_adj u1 hu1 v2 hv2)
        (hcross_adj u2 hu2 v1 hv1) (hcross_adj u2 hu2 v2 hv2)
    have hpair_getD : ∀ (p l : Fin 13) (i : Fin 26),
        (pgPairInput p l).getD i.val false = true → i = toPt p ∨ i = toLn l := by
      intro p l i hi
      by_cases hlt : i.val < 13
      · left
        have hget := pgPairInput_getD_pt p l ⟨i.val, hlt⟩
        rw [hi] at hget
        have heq : (⟨i.val, hlt⟩ : Fin 13) = p := of_decide_eq_true hget.symm
        have hval : i.val = p.val := congrArg Fin.val heq
        exact Fin.ext hval
      · right
        have hget := pgPairInput_getD_ln p l ⟨i.val - 13, by omega⟩
        have heqv : 13 + (i.val - 13) = i.val := by omega
        rw [heqv, hi] at hget
        have heq : (⟨i.val - 13, by omega⟩ : Fin 13) = l := of_decide_eq_true hget.symm
        apply Fin.ext
        rw [toLn_val]
        have := congrArg Fin.val heq
        dsimp at this
        omega
    rcases hcard_one with ha1 | hb1
    · rcases Finset.card_eq_one.mp ha1 with ⟨c, hc⟩
      refine ⟨c, b, by simp, ?_, ?_⟩
      · intro u hu
        exact hcross_adj c (by rw [hc]; exact Finset.mem_singleton_self c) u hu
      · intro p l hpl
        rcases (hpair_ab p l).mp hpl with ⟨⟨i, hi, hit⟩, ⟨j, hj, hjt⟩⟩
        rw [hc, Finset.mem_singleton] at hi
        rcases hi with rfl
        have hci : i = toPt p ∨ i = toLn l := hpair_getD p l i hit
        have hjj : j = toPt p ∨ j = toLn l := hpair_getD p l j hjt
        rcases hci with hpt | hln <;> rcases hjj with rfl | rfl
        · exfalso
          rw [hpt] at hc
          exact hno_two_pts p p (by rw [hc]; exact Finset.mem_singleton_self _) hj
        · exact Or.inl ⟨hpt, hj⟩
        · exact Or.inr ⟨hln, hj⟩
        · exfalso
          rw [hln] at hc
          exact hno_two_lns l l (by rw [hc]; exact Finset.mem_singleton_self _) hj
    · rcases Finset.card_eq_one.mp hb1 with ⟨c, hc⟩
      refine ⟨c, a, by simp, ?_, ?_⟩
      · intro u hu
        have hadj := hcross_adj u hu c (by rw [hc]; exact Finset.mem_singleton_self c)
        rcases hadj with ⟨p, l, hd, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact ⟨p, l, hd, Or.inr ⟨rfl, rfl⟩⟩
        · exact ⟨p, l, hd, Or.inl ⟨rfl, rfl⟩⟩
      · intro p l hpl
        rcases (hpair_ab p l).mp hpl with ⟨⟨i, hi, hit⟩, ⟨j, hj, hjt⟩⟩
        rw [hc, Finset.mem_singleton] at hj
        rcases hj with rfl
        have hcj : j = toPt p ∨ j = toLn l := hpair_getD p l j hjt
        have hii : i = toPt p ∨ i = toLn l := hpair_getD p l i hit
        rcases hcj with hpt | hln <;> rcases hii with rfl | rfl
        · exfalso
          rw [hpt] at hc
          exact hno_two_pts p p hi (by rw [hc]; exact Finset.mem_singleton_self _)
        · exact Or.inl ⟨hpt, hi⟩
        · exact Or.inr ⟨hln, hi⟩
        · exfalso
          rw [hln] at hc
          exact hno_two_lns l l hi (by rw [hc]; exact Finset.mem_singleton_self _)
  · simp [h] at hlen

private lemma main_bound (p0 l0 : Fin 13) (C : Circuit) (bit : Bool)
    (hMono : Monotone2 C) (hRB : ReadsBack 27 C)

    (hPos : ∀ p l : Fin 13, p - l ∈ pgD → p ≠ p0 ∨ l ≠ l0 →
      C.eval (pgPairInput p l ++ [bit]) = true)
    (hQuad : ∀ Q : Finset (Fin 13), isQuad Q →
      C.eval (pgQuadInput Q ++ [bit]) = false)
    (hNoAnd : ¬ ∃ i j : ℕ, (gateAt C i).op = GateOp.and ∧ (gateAt C j).op = GateOp.and ∧
      InCone 27 C i j) :
    63 ≤ C.size := by
  classical
  have hCov : ∀ p l : Fin 13, p - l ∈ pgD → (p ≠ p0 ∨ l ≠ l0) → ∃ g : ℕ,
      ((gateAt C g).op = GateOp.and ∧
        OrReaches 27 C C.output g ∧
        ∀ Q : Finset (Fin 13), isQuad Q → (C.wires (pgQuadInput Q ++ [bit])).getD (27 + g) false = false) ∧
      (C.wires (pgPairInput p l ++ [bit])).getD (27 + g) false = true := by
    intro p l hinc hne
    have hpos := hPos p l hinc hne
    have hplen := append_bit_length (pgPairInput p l) bit (pgPairInput_length p l)
    rcases wires_true_decomp hMono hRB _ hplen C.output hpos with
      ⟨i, hi, hit⟩ | ⟨g, hgop, hreach, hgt⟩
    · rcases quad_on_active_bit _ _ (pgPairInput_length p l) i hit with ⟨Q, hQ, hQi⟩
      have ht : C.eval (pgQuadInput Q ++ [bit]) = true :=
        wires_true_of_mem_orIn hRB _ (append_bit_length _ _ (pgQuadInput_length Q)) hi hQi
      rw [hQuad Q hQ] at ht
      cases ht
    · refine ⟨g, ⟨hgop, hreach, fun Q hQ => ?_⟩, hgt⟩
      cases hval : (C.wires (pgQuadInput Q ++ [bit])).getD (27 + g) false
      · rfl
      · exfalso
        have ht : C.eval (pgQuadInput Q ++ [bit]) = true :=
          wires_true_of_orReaches hRB _ (append_bit_length _ _ (pgQuadInput_length Q)) C.output g hreach hval
        rw [hQuad Q hQ] at ht
        cases ht
  let good : ℕ → Prop := fun g =>
    (gateAt C g).op = GateOp.and ∧
    OrReaches 27 C C.output g ∧
    (∀ Q : Finset (Fin 13), isQuad Q → (C.wires (pgQuadInput Q ++ [bit])).getD (27 + g) false = false) ∧
    (∃ p l : Fin 13, p - l ∈ pgD ∧ (C.wires (pgPairInput p l ++ [bit])).getD (27 + g) false = true)
  let A : Finset ℕ := (Finset.range C.gates.length).filter good
  let OrTop : Finset ℕ := (Finset.range C.gates.length).filter fun h =>
    (gateAt C h).op = GateOp.or ∧
    OrReaches 27 C C.output h ∧
    ∃ g ∈ A, OrReaches 27 C (27 + h) g
  let OrBot : Finset ℕ := (Finset.range C.gates.length).filter fun h =>
    (gateAt C h).op = GateOp.or ∧
    ∃ g ∈ A, InCone 27 C h g
  have hA_prop : ∀ g ∈ A, g < C.gates.length ∧ good g := by
    intro g hg
    simpa [A, Finset.mem_filter, Finset.mem_range] using hg
  have hA_struct : ∀ g ∈ A, ∃ (c : Fin 26) (w : ℕ), w ∈ (gateAt C g).inputs ∧
      (∀ u ∈ liveOrIn C w, adj26 c u) ∧
      (∀ p l : Fin 13, (C.wires (pgPairInput p l ++ [bit])).getD (27 + g) false = true →
        (c = toPt p ∧ toLn l ∈ liveOrIn C w) ∨ (c = toLn l ∧ toPt p ∈ liveOrIn C w)) := by
    intro g hg
    rcases hA_prop g hg with ⟨_, hgop, _, hquad, hpos⟩
    exact clean_and_structure hMono hRB hNoAnd hgop hquad hpos
  let ctr : ℕ → Fin 26 := fun g =>
    if h : g ∈ A then (hA_struct g h).choose else 0
  let leafOpnd : ℕ → ℕ := fun g =>
    if h : g ∈ A then (hA_struct g h).choose_spec.choose else 0
  have hspec : ∀ g (hg : g ∈ A),
      leafOpnd g ∈ (gateAt C g).inputs ∧
      (∀ u ∈ liveOrIn C (leafOpnd g), adj26 (ctr g) u) ∧
      (∀ p l : Fin 13, (C.wires (pgPairInput p l ++ [bit])).getD (27 + g) false = true →
        (ctr g = toPt p ∧ toLn l ∈ liveOrIn C (leafOpnd g)) ∨
        (ctr g = toLn l ∧ toPt p ∈ liveOrIn C (leafOpnd g))) := by
    intro g hg
    simpa [ctr, leafOpnd, hg] using (hA_struct g hg).choose_spec.choose_spec
  have hdisj_A_Top : Disjoint A OrTop := by
    rw [Finset.disjoint_left]
    intro g hg1 hg2
    have h1 := (hA_prop g hg1).2.1
    have h2 : (gateAt C g).op = GateOp.or := (Finset.mem_filter.mp hg2).2.1
    rw [h1] at h2
    cases h2
  have hdisj_A_Bot : Disjoint A OrBot := by
    rw [Finset.disjoint_left]
    intro g hg1 hg2
    have h1 := (hA_prop g hg1).2.1
    have h2 : (gateAt C g).op = GateOp.or := (Finset.mem_filter.mp hg2).2.1
    rw [h1] at h2
    cases h2
  have hdisj_Top_Bot : Disjoint OrTop OrBot := by
    rw [Finset.disjoint_left]
    intro h h1 h2
    have htop := (Finset.mem_filter.mp h1).2
    have hbot := (Finset.mem_filter.mp h2).2
    rcases htop.2.2 with ⟨g1, hg1, hreach⟩
    rcases hbot.2 with ⟨g2, hg2, hcone2⟩
    have hg1op := (hA_prop g1 hg1).2.1
    have hg2op := (hA_prop g2 hg2).2.1
    have hne : g1 ≠ h := by
      intro heq
      subst heq
      rw [hg1op] at htop
      cases htop.1
    have hcone1 : InCone 27 C g1 h := inCone_of_orReaches_ne hRB h g1 hreach hne
    exact hNoAnd ⟨g1, g2, hg1op, hg2op, inCone_trans hRB g2 g1 h hcone1 hcone2⟩
  have htotal : A.card + OrTop.card + OrBot.card ≤ C.gates.length := by
    have hdisj1 : Disjoint (A ∪ OrTop) OrBot :=
      Finset.disjoint_union_left.mpr ⟨hdisj_A_Bot, hdisj_Top_Bot⟩
    rw [← Finset.card_union_of_disjoint hdisj_A_Top, ← Finset.card_union_of_disjoint hdisj1]
    calc (A ∪ OrTop ∪ OrBot).card
        ≤ (Finset.range C.gates.length).card := by
          apply Finset.card_le_card
          intro x hx
          simp only [Finset.mem_union] at hx
          rcases hx with (hx | hx) | hx
          · exact (Finset.mem_filter.mp hx).1
          · exact (Finset.mem_filter.mp hx).1
          · exact (Finset.mem_filter.mp hx).1
      _ = C.gates.length := Finset.card_range _
  -- A cyclic perfect matching avoiding the omitted edge requires thirteen distinct star centres.
  have h13_le_A : 13 ≤ A.card := by
    let S : Finset (Fin 26) := A.image ctr

    let d0 : Fin 13 := if p0 - l0 = 0 then 1 else 0
    have hd0 : d0 ∈ pgD := by
      dsimp only [d0]
      split_ifs
      · exact pg_one_mem_D
      · exact pg_zero_mem_D
    have hdne : d0 ≠ p0 - l0 := by
      dsimp only [d0]
      split_ifs with h
      · rw [h]
        decide
      · exact Ne.symm h
    have hcover : ∀ i : Fin 13, toPt i ∈ S ∨ toLn (i - d0) ∈ S := by
      intro i
      have heq : i - (i - d0) = d0 := by abel
      have hiD : i - (i - d0) ∈ pgD := by rw [heq]; exact hd0
      have hne : i ≠ p0 ∨ i - d0 ≠ l0 := by
        by_contra h
        push Not at h
        rw [h.2, h.1] at heq
        exact hdne heq.symm
      rcases hCov i (i - d0) hiD hne with ⟨g, ⟨hgop, hreach, hquad⟩, hval⟩
      have hgA : g ∈ A := by
        simp only [A, good, Finset.mem_filter, Finset.mem_range]
        exact ⟨lt_gates_of_and hgop, hgop, hreach, hquad, ⟨i, i - d0, hiD, hval⟩⟩
      rcases (hspec g hgA).2.2 i (i - d0) hval with ⟨hctr, _⟩ | ⟨hctr, _⟩
      · left; exact Finset.mem_image.mpr ⟨g, hgA, hctr⟩
      · right; exact Finset.mem_image.mpr ⟨g, hgA, hctr⟩
    let f : Fin 13 → Fin 26 := fun i => if toPt i ∈ S then toPt i else toLn (i - d0)
    have hfinj : Function.Injective f := by
      intro i j hij
      dsimp only [f] at hij
      split_ifs at hij with h1 h2 h2
      · exact toPt_inj hij
      · exact False.elim (toPt_ne_toLn i (j - d0) hij)
      · exact False.elim (toPt_ne_toLn j (i - d0) hij.symm)
      · exact sub_left_inj.mp (toLn_inj hij)
    have hfmem : (Finset.univ : Finset (Fin 13)).image f ⊆ S := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      dsimp only [f]
      split_ifs with h1
      · exact h1
      · rcases hcover i with hpt | hln
        · exact absurd hpt h1
        · exact hln
    calc 13 = (Finset.univ : Finset (Fin 13)).card := by simp
      _ = ((Finset.univ : Finset (Fin 13)).image f).card :=
          (Finset.card_image_of_injective _ hfinj).symm
      _ ≤ S.card := Finset.card_le_card hfmem
      _ ≤ A.card := Finset.card_image_le
  have hA_le_Top : A.card ≤ OrTop.card + 1 := by
    let U : Finset ℕ := (A ∪ OrTop).image (fun j => 27 + j)
    let U' : Finset ℕ := U.erase C.output
    have hUcard : U.card = A.card + OrTop.card := by
      rw [Finset.card_image_of_injective _ (fun a b h => by omega)]
      exact Finset.card_union_of_disjoint hdisj_A_Top
    have hU'card : U.card ≤ U'.card + 1 := by
      by_cases hm : C.output ∈ U
      · rw [Finset.card_erase_add_one hm]
      · simp only [U', Finset.erase_eq_of_notMem hm]; omega
    have hU'sub : U' ⊆ OrTop.biUnion (fun h => (gateAt C h).inputs.toFinset) := by
      intro u hu
      have huOut : u ≠ C.output := (Finset.mem_erase.mp hu).1
      have huU : u ∈ U := (Finset.mem_erase.mp hu).2
      rcases Finset.mem_image.mp huU with ⟨j, hj, rfl⟩
      have hreach_top : OrReaches 27 C C.output j := by
        rw [Finset.mem_union] at hj
        rcases hj with hjA | hjT
        · exact (hA_prop j hjA).2.2.1
        · exact (Finset.mem_filter.mp hjT).2.2.1
      have hreach_A : ∃ g ∈ A, OrReaches 27 C (27 + j) g := by
        rw [Finset.mem_union] at hj
        rcases hj with hjA | hjT
        · exact ⟨j, hjA, orReaches_self hRB (hA_prop j hjA).1⟩
        · exact (Finset.mem_filter.mp hjT).2.2.2
      rcases hreach_A with ⟨g, hgA, hjg⟩
      rcases orReaches_parent hRB C.output j hreach_top with hEq | ⟨h, hh, hhop, hrh, hmem⟩
      · exact absurd hEq.symm huOut
      · rw [Finset.mem_biUnion]
        refine ⟨h, ?_, List.mem_toFinset.mpr hmem⟩
        simp only [OrTop, Finset.mem_filter, Finset.mem_range]
        exact ⟨hh, hhop, hrh, g, hgA,
          (orReaches_iff hRB (27 + h) g).mpr ⟨h, hh, rfl, Or.inr ⟨hhop, 27 + j, hmem, hjg⟩⟩⟩
    have hU'le : U'.card ≤ 2 * OrTop.card := by
      calc U'.card
          ≤ (OrTop.biUnion (fun h => (gateAt C h).inputs.toFinset)).card := Finset.card_le_card hU'sub
        _ ≤ ∑ h ∈ OrTop, (gateAt C h).inputs.toFinset.card := Finset.card_biUnion_le
        _ ≤ ∑ h ∈ OrTop, (gateAt C h).inputs.length :=
            Finset.sum_le_sum fun h _ => List.toFinset_card_le _
        _ ≤ ∑ _h ∈ OrTop, 2 :=
            Finset.sum_le_sum fun h hh =>
              gate_inputs_len_le hMono (Finset.mem_range.mp (Finset.mem_filter.mp hh).1)
        _ = OrTop.card * 2 := by simp
        _ = 2 * OrTop.card := Nat.mul_comm _ _
    omega
  -- Each shared OR with at least two leaves belongs to at most one star centre.
  have h51_le_AB : 51 ≤ A.card + OrBot.card := by
    let Kc : Fin 26 → Finset ℕ := fun c => A.filter fun g => ctr g = c
    let Wc : Fin 26 → Finset ℕ := fun c => (Kc c).image leafOpnd
    let Lc : Fin 26 → Finset (Fin 26) := fun c => (Wc c).biUnion (liveOrIn C)
    let Mc : Fin 26 → Finset ℕ := fun c => bigOrReach C (Wc c)
    let Eall : Finset (Fin 13 × Fin 13) := Finset.univ.filter fun e => e.1 - e.2 ∈ pgD
    let E : Finset (Fin 13 × Fin 13) := Eall.erase (p0, l0)
    let F : Finset (Fin 13 × Fin 13) :=
      (Finset.univ : Finset (Fin 26)).biUnion fun c => (Lc c).image (mkEdge c)
    have hEF : E ⊆ F := by
      intro e he
      rcases Finset.mem_erase.mp he with ⟨hnePair, heAll⟩
      rcases Finset.mem_filter.mp heAll with ⟨_, hinc⟩
      have hne : e.1 ≠ p0 ∨ e.2 ≠ l0 := by
        by_contra hboth
        push Not at hboth
        exact hnePair (Prod.ext hboth.1 hboth.2)
      rcases hCov e.1 e.2 hinc hne with ⟨g, ⟨hgop, hreach, hquad⟩, hval⟩
      have hgA : g ∈ A := by
        simp only [A, good, Finset.mem_filter, Finset.mem_range]
        exact ⟨lt_gates_of_and hgop, hgop, hreach, hquad, ⟨e.1, e.2, hinc, hval⟩⟩
      have hgK : g ∈ Kc (ctr g) := Finset.mem_filter.mpr ⟨hgA, rfl⟩
      have hwW : leafOpnd g ∈ Wc (ctr g) := Finset.mem_image.mpr ⟨g, hgK, rfl⟩
      rcases (hspec g hgA).2.2 e.1 e.2 hval with ⟨hctr, hleaf⟩ | ⟨hctr, hleaf⟩
      · rw [Finset.mem_biUnion]
        refine ⟨ctr g, Finset.mem_univ _, Finset.mem_image.mpr ⟨toLn e.2, ?_, ?_⟩⟩
        · exact Finset.mem_biUnion.mpr ⟨leafOpnd g, hwW, hleaf⟩
        · rw [hctr, mkEdge_pt_ln]
      · rw [Finset.mem_biUnion]
        refine ⟨ctr g, Finset.mem_univ _, Finset.mem_image.mpr ⟨toPt e.1, ?_, ?_⟩⟩
        · exact Finset.mem_biUnion.mpr ⟨leafOpnd g, hwW, hleaf⟩
        · rw [hctr, mkEdge_ln_pt]
    have h51_F : 51 ≤ F.card := by
      have hEall : Eall.card = 52 := pg_edges_card
      have hEcard : Eall.card ≤ E.card + 1 := by
        by_cases hm : (p0, l0) ∈ Eall
        · rw [Finset.card_erase_add_one hm]
        · simp only [E, Finset.erase_eq_of_notMem hm]; omega
      have hle := Finset.card_le_card hEF
      omega
    have hF_le : F.card ≤ ∑ c : Fin 26, (Lc c).card := by
      calc F.card ≤ ∑ c : Fin 26, ((Lc c).image (mkEdge c)).card := Finset.card_biUnion_le
        _ ≤ ∑ c : Fin 26, (Lc c).card := Finset.sum_le_sum fun c _ => Finset.card_image_le
    have hLc_le : ∀ c : Fin 26, (Lc c).card ≤ (Kc c).card + (Mc c).card := by
      intro c
      have h1 := leaf_count_bound hMono hRB (Mc c).card (Wc c) rfl
      have h2 : (Wc c).card ≤ (Kc c).card := Finset.card_image_le
      exact le_trans h1 (Nat.add_le_add_right h2 _)
    have hsum_L : ∑ c : Fin 26, (Lc c).card ≤
        (∑ c : Fin 26, (Kc c).card) + ∑ c : Fin 26, (Mc c).card := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun c _ => hLc_le c
    have hK_disj : Set.PairwiseDisjoint (Set.univ : Set (Fin 26)) Kc := by
      intro c1 _ c2 _ hcne
      change Disjoint (Kc c1) (Kc c2)
      rw [Finset.disjoint_left]
      intro g hg1 hg2
      have h1 := (Finset.mem_filter.mp hg1).2
      have h2 := (Finset.mem_filter.mp hg2).2
      exact hcne (h1.symm.trans h2)
    have hsum_K : ∑ c : Fin 26, (Kc c).card ≤ A.card := by
      rw [← Finset.card_biUnion (by intro a _ b _ hab; exact hK_disj (by simp) (by simp) hab)]
      apply Finset.card_le_card
      intro g hg
      rcases Finset.mem_biUnion.mp hg with ⟨c, _, hgc⟩
      exact (Finset.mem_filter.mp hgc).1
    have hM_disj : Set.PairwiseDisjoint (Set.univ : Set (Fin 26)) Mc := by
      intro c1 _ c2 _ hcne
      change Disjoint (Mc c1) (Mc c2)
      rw [Finset.disjoint_left]
      intro h hh1 hh2
      simp only [Mc, bigOrReach, Finset.mem_filter, Finset.mem_range] at hh1 hh2
      rcases hh1 with ⟨_, _, hhcard, w1, hw1, hw1h⟩
      rcases hh2 with ⟨_, _, _, w2, hw2, hw2h⟩
      rcases Finset.mem_image.mp hw1 with ⟨g1, hg1, rfl⟩
      rcases Finset.mem_image.mp hw2 with ⟨g2, hg2, rfl⟩
      rcases Finset.mem_filter.mp hg1 with ⟨hg1A, hctr1⟩
      rcases Finset.mem_filter.mp hg2 with ⟨hg2A, hctr2⟩
      have hlt : 1 < (liveOrIn C (27 + h)).card := by omega
      rcases Finset.one_lt_card.mp hlt with ⟨u1, hu1, u2, hu2, hune⟩
      have hsub1 : liveOrIn C (27 + h) ⊆ liveOrIn C (leafOpnd g1) :=
        liveOrIn_subset hRB hw1h
      have hsub2 : liveOrIn C (27 + h) ⊆ liveOrIn C (leafOpnd g2) :=
        liveOrIn_subset hRB hw2h
      have ha11 := (hspec g1 hg1A).2.1 u1 (hsub1 hu1)
      have ha12 := (hspec g1 hg1A).2.1 u2 (hsub1 hu2)
      have ha21 := (hspec g2 hg2A).2.1 u1 (hsub2 hu1)
      have ha22 := (hspec g2 hg2A).2.1 u2 (hsub2 hu2)
      rw [hctr1] at ha11 ha12
      rw [hctr2] at ha21 ha22
      exact adj26_no_c4 hcne hune ha11 ha12 ha21 ha22
    have hsum_M : ∑ c : Fin 26, (Mc c).card ≤ OrBot.card := by
      rw [← Finset.card_biUnion (by intro a _ b _ hab; exact hM_disj (by simp) (by simp) hab)]
      apply Finset.card_le_card
      intro h hh
      rcases Finset.mem_biUnion.mp hh with ⟨c, _, hhc⟩
      simp only [Mc, bigOrReach, Finset.mem_filter, Finset.mem_range] at hhc
      rcases hhc with ⟨hhlt, hhop, _, w, hw, hwh⟩
      rcases Finset.mem_image.mp hw with ⟨g, hg, rfl⟩
      rcases Finset.mem_filter.mp hg with ⟨hgA, _⟩
      simp only [OrBot, Finset.mem_filter, Finset.mem_range]
      exact ⟨hhlt, hhop, g, hgA,
        inCone_of_input_orReaches hRB (hA_prop g hgA).1 (hspec g hgA).1 hwh⟩
    omega
  change 63 ≤ C.gates.length
  omega

private lemma no_and_cone {C : Circuit} (h : andPairs 27 C = 0) :
    ¬ ∃ i j : ℕ, (gateAt C i).op = GateOp.and ∧ (gateAt C j).op = GateOp.and ∧
      InCone 27 C i j := by
  rintro ⟨i, j, hi, hj, hc⟩
  let _ : DecidableEq GateOp := gateOpDecEq
  unfold andPairs at h
  have hm : (i, j) ∈ ((Finset.range C.gates.length ×ˢ Finset.range C.gates.length).filter
      fun (p : ℕ × ℕ) => (gateAt C p.1).op = GateOp.and ∧ (gateAt C p.2).op = GateOp.and ∧ InCone 27 C p.1 p.2) :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (lt_gates_of_and hi), Finset.mem_range.mpr (lt_gates_of_and hj)⟩, hi, hj, hc⟩
  rw [Finset.card_eq_zero.mp h] at hm
  exact Finset.notMem_empty _ hm

private def pgInput (A B : Finset (Fin 13)) (bit : Bool) : List Bool :=
  ((List.ofFn fun i : Fin 13 => decide (i ∈ A)) ++
    List.ofFn fun i : Fin 13 => decide (i ∈ B)) ++ [bit]

private lemma pgInput_pair (p l : Fin 13) (bit : Bool) :
    pgInput {p} {l} bit = pgPairInput p l ++ [bit] := by
  unfold pgInput pgPairInput
  apply congrArg (· ++ [bit])
  exact congrArg₂ (· ++ ·)
    (congrArg List.ofFn (funext fun _ => decide_eq_decide.mpr Finset.mem_singleton))
    (congrArg List.ofFn (funext fun _ => decide_eq_decide.mpr Finset.mem_singleton))

private lemma pgInput_quad (Q : Finset (Fin 13)) (bit : Bool) :
    pgInput Q {l : Fin 13 | ∀ p ∈ Q, p - l ∉ pgD} bit = pgQuadInput Q ++ [bit] := by
  unfold pgInput pgQuadInput
  apply congrArg (· ++ [bit])
  apply congrArg ((List.ofFn fun i : Fin 13 => decide (i ∈ Q)) ++ ·)
  exact congrArg List.ofFn (funext fun _ => decide_eq_decide.mpr (by simp))

end PEqualNP.Outside.L_meta_17820.Donor5809

theorem PEqualNP.Outside.L_meta_17820.Donor5809 :
    ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit) (x2 x3 : Fin (13 : ℕ)) (x4 : Bool),   PEqualNP.MetaComplexity.Monotone2 x1 →     PEqualNP.MetaComplexity.NestedCover.ReadsBack (27 : ℕ) x1 →       PEqualNP.TopForm.andPairs (27 : ℕ) x1 = (0 : ℕ) →         have x8 : Finset (Fin (13 : ℕ)) := {(0 : Fin (13 : ℕ)), (1 : Fin (13 : ℕ)), (3 : Fin (13 : ℕ)), (9 : Fin (13 : ℕ))};         have x9 : Finset (Fin (13 : ℕ)) → Finset (Fin (13 : ℕ)) → List Bool := fun (x9 x10 : Finset (Fin (13 : ℕ))) => ((List.ofFn fun (x11 : Fin (13 : ℕ)) => Decidable.decide (x11 ∈ x9)) ++ List.ofFn fun (x11 : Fin (13 : ℕ)) => Decidable.decide (x11 ∈ x10)) ++ [x4];         (∀ (x10 x11 : Fin (13 : ℕ)), x10 - x11 ∈ x8 → x10 ≠ x2 ∨ x11 ≠ x3 → x1.eval (x9 {x10} {x11}) = Bool.true) → (∀ (x11 : Finset (Fin (13 : ℕ))), x11.card = (4 : ℕ) → (∀ (x13 : Fin (13 : ℕ)), {x14 ∈ x11 | x14 - x13 ∈ x8}.card ≤ (2 : ℕ)) → x1.eval (x9 x11 {x14 : Fin (13 : ℕ) | ∀ x15 ∈ x11, x15 - x14 ∉ x8}) = Bool.false) → (∀ (x12 x13 x14 x15 : Fin (13 : ℕ)), x12 - x14 ∉ x8 → x12 - x15 ∉ x8 → x13 - x14 ∉ x8 → x13 - x15 ∉ x8 → x1.eval (x9 {x12, x13} {x14, x15}) = Bool.false) → (63 : ℕ) ≤ x1.size := by
  intro C p0 l0 bit hMono hRB hPairs x8 x9 hPos hQuad _
  apply PEqualNP.Outside.L_meta_17820.Donor5809.main_bound p0 l0 C bit hMono hRB _ _
    (PEqualNP.Outside.L_meta_17820.Donor5809.no_and_cone hPairs)
  · intro p l hinc hne
    rw [← PEqualNP.Outside.L_meta_17820.Donor5809.pgInput_pair]
    exact hPos p l hinc hne
  · intro Q hQ
    rw [← PEqualNP.Outside.L_meta_17820.Donor5809.pgInput_quad]
    exact hQuad Q hQ.1 hQ.2
namespace PEqualNP.Outside.L_meta_17820.Donor5811

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
  PEqualNP.EdgeOwnership PEqualNP.CleanedNonEdge PEqualNP.TopForm

private def pgD : Finset (Fin 13) := {0, 1, 3, 9}

private def pgPairInput (p l : Fin 13) : List Bool :=
  (List.ofFn fun x : Fin 13 => Decidable.decide (x = p)) ++
    List.ofFn fun x : Fin 13 => Decidable.decide (x = l)

private def pgQuadInput (Q : Finset (Fin 13)) : List Bool :=
  (List.ofFn fun x : Fin 13 => Decidable.decide (x ∈ Q)) ++
    List.ofFn fun x : Fin 13 => Decidable.decide (∀ q ∈ Q, q - x ∉ pgD)

private abbrev isQuad (Q : Finset (Fin 13)) : Prop :=
  Q.card = 4 ∧ ∀ l : Fin 13, {q ∈ Q | q - l ∈ pgD}.card ≤ 2

private abbrev missesLine (Q : Finset (Fin 13)) (l : Fin 13) : Prop :=
  ∀ q ∈ Q, q - l ∉ pgD

private def shiftQuad (t : Fin 13) (Q : Finset (Fin 13)) : Finset (Fin 13) :=
  Q.image (· + t)

private def baseQuad : Fin 6 → Finset (Fin 13)
  | 0 => {0, 1, 4, 6}
  | 1 => {0, 1, 2, 5}
  | 2 => {0, 1, 2, 6}
  | 3 => {0, 1, 4, 8}
  | 4 => {0, 2, 3, 4}
  | 5 => {0, 3, 5, 6}

private lemma pg_edges_card :
    (Finset.univ.filter fun e : Fin 13 × Fin 13 => e.1 - e.2 ∈ pgD).card = 52 := by
  decide

private lemma baseQuad_isQuad : ∀ b : Fin 6, isQuad (baseQuad b) := by
  decide

private lemma baseQuad_mem_zero : ∀ b : Fin 6, (0 : Fin 13) ∈ baseQuad b := by
  decide

private lemma baseQuad_zero_misses_two : missesLine (baseQuad 0) 2 := by
  decide

private lemma baseQuad_pt_diff :
    ∀ d : Fin 13, d ≠ 0 → ∃ b : Fin 6, ∃ a ∈ baseQuad b, a + d ∈ baseQuad b := by
  decide

-- For each nonzero offset, a quadrangle and a line such that both lines miss the quadrangle.
private def lineWitness : Fin 13 → Fin 6 × Fin 13 :=
  ![(0, 0), (1, 7), (0, 7), (3, 6), (1, 3), (0, 2), (0, 9),
    (0, 2), (0, 7), (1, 7), (3, 9), (0, 9), (1, 8)]

private lemma lineWitness_spec : ∀ d : Fin 13, d ≠ 0 →
    missesLine (baseQuad (lineWitness d).1) (lineWitness d).2 ∧
    missesLine (baseQuad (lineWitness d).1) ((lineWitness d).2 + d) := by
  decide

private lemma baseQuad_line_diff :
    ∀ d : Fin 13, d ≠ 0 → ∃ b : Fin 6, ∃ l : Fin 13,
      missesLine (baseQuad b) l ∧ missesLine (baseQuad b) (l + d) :=
  fun d hd => ⟨(lineWitness d).1, (lineWitness d).2, lineWitness_spec d hd⟩

private def nonincWitness : Fin 13 → Fin 6 :=
  ![0, 5, 0, 1, 0, 4, 3, 0, 1, 0, 0, 4, 0]

private lemma nonincWitness_spec : ∀ d : Fin 13, (0 - d) ∉ pgD →
    missesLine (baseQuad (nonincWitness d)) d := by
  decide

private lemma baseQuad_noninc :
    ∀ d : Fin 13, (0 - d) ∉ pgD → ∃ b : Fin 6, missesLine (baseQuad b) d :=
  fun d hd => ⟨nonincWitness d, nonincWitness_spec d hd⟩

private lemma isQuad_shift (t : Fin 13) {Q : Finset (Fin 13)} (hQ : isQuad Q) :
    isQuad (shiftQuad t Q) := by
  refine ⟨?_, ?_⟩
  · unfold shiftQuad
    rw [Finset.card_image_of_injective Q (fun a b h => add_right_cancel h)]
    exact hQ.1
  · intro l
    have hbij : {q ∈ shiftQuad t Q | q - l ∈ pgD} =
        ({q ∈ Q | q - (l - t) ∈ pgD}).image (· + t) := by
      ext x
      simp only [shiftQuad, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, hmem⟩
        refine ⟨a, ⟨ha, ?_⟩, rfl⟩
        have heq : a - (l - t) = a + t - l := by abel
        rwa [heq]
      · rintro ⟨a, ⟨ha, hmem⟩, rfl⟩
        refine ⟨⟨a, ha, rfl⟩, ?_⟩
        have heq : a + t - l = a - (l - t) := by abel
        rwa [heq]
    rw [hbij, Finset.card_image_of_injective _ (fun a b h => add_right_cancel h)]
    exact hQ.2 (l - t)

private lemma missesLine_shift (t : Fin 13) {Q : Finset (Fin 13)} {l : Fin 13}
    (hm : missesLine Q l) : missesLine (shiftQuad t Q) (l + t) := by
  intro q hq
  simp only [shiftQuad, Finset.mem_image] at hq
  rcases hq with ⟨a, ha, rfl⟩
  have heq : a + t - (l + t) = a - l := by abel
  rw [heq]
  exact hm a ha

private lemma quad_has_pt (p : Fin 13) : ∃ Q : Finset (Fin 13), isQuad Q ∧ p ∈ Q := by
  refine ⟨shiftQuad p (baseQuad 0), isQuad_shift p (baseQuad_isQuad 0), ?_⟩
  simp only [shiftQuad, Finset.mem_image]
  exact ⟨0, baseQuad_mem_zero 0, zero_add p⟩

private lemma quad_misses_line (l : Fin 13) :
    ∃ Q : Finset (Fin 13), isQuad Q ∧ missesLine Q l := by
  refine ⟨shiftQuad (l - 2) (baseQuad 0), isQuad_shift (l - 2) (baseQuad_isQuad 0), ?_⟩
  have h := missesLine_shift (l - 2) baseQuad_zero_misses_two
  have heq : (2 : Fin 13) + (l - 2) = l := by abel
  rwa [heq] at h

private lemma quad_has_two_pts {p1 p2 : Fin 13} (hne : p1 ≠ p2) :
    ∃ Q : Finset (Fin 13), isQuad Q ∧ p1 ∈ Q ∧ p2 ∈ Q := by
  have hd : p2 - p1 ≠ 0 := sub_ne_zero.mpr hne.symm
  rcases baseQuad_pt_diff (p2 - p1) hd with ⟨b, a, ha, had⟩
  refine ⟨shiftQuad (p1 - a) (baseQuad b), isQuad_shift (p1 - a) (baseQuad_isQuad b), ?_, ?_⟩
  · simp only [shiftQuad, Finset.mem_image]
    exact ⟨a, ha, by abel⟩
  · simp only [shiftQuad, Finset.mem_image]
    exact ⟨a + (p2 - p1), had, by abel⟩

private lemma quad_misses_two_lines {l1 l2 : Fin 13} (hne : l1 ≠ l2) :
    ∃ Q : Finset (Fin 13), isQuad Q ∧ missesLine Q l1 ∧ missesLine Q l2 := by
  have hd : l2 - l1 ≠ 0 := sub_ne_zero.mpr hne.symm
  rcases baseQuad_line_diff (l2 - l1) hd with ⟨b, l, hm1, hm2⟩
  refine ⟨shiftQuad (l1 - l) (baseQuad b), isQuad_shift (l1 - l) (baseQuad_isQuad b), ?_, ?_⟩
  · have h := missesLine_shift (l1 - l) hm1
    have heq : l + (l1 - l) = l1 := by abel
    rwa [heq] at h
  · have h := missesLine_shift (l1 - l) hm2
    have heq : l + (l2 - l1) + (l1 - l) = l2 := by abel
    rwa [heq] at h

private lemma quad_noninc {p l : Fin 13} (hni : p - l ∉ pgD) :
    ∃ Q : Finset (Fin 13), isQuad Q ∧ p ∈ Q ∧ missesLine Q l := by
  have hni' : (0 : Fin 13) - (l - p) ∉ pgD := by
    have heq : (0 : Fin 13) - (l - p) = p - l := by abel
    rwa [heq]
  rcases baseQuad_noninc (l - p) hni' with ⟨b, hm⟩
  refine ⟨shiftQuad p (baseQuad b), isQuad_shift p (baseQuad_isQuad b), ?_, ?_⟩
  · simp only [shiftQuad, Finset.mem_image]
    exact ⟨0, baseQuad_mem_zero b, zero_add p⟩
  · have h := missesLine_shift p hm
    have heq : l - p + p = l := by abel
    rwa [heq] at h

private lemma pgPairInput_length (p l : Fin 13) : (pgPairInput p l).length = 26 := by
  unfold pgPairInput
  rw [List.length_append, List.length_ofFn, List.length_ofFn]

private lemma pgQuadInput_length (Q : Finset (Fin 13)) : (pgQuadInput Q).length = 26 := by
  unfold pgQuadInput
  rw [List.length_append, List.length_ofFn, List.length_ofFn]

private lemma pgPairInput_getD_pt (p l x : Fin 13) :
    (pgPairInput p l).getD x.val false = Decidable.decide (x = p) := by
  unfold pgPairInput
  have hx : x.val < (List.ofFn fun y : Fin 13 => Decidable.decide (y = p)).length := by
    rw [List.length_ofFn]; exact x.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hx, List.getElem?_eq_getElem hx,
    Option.getD_some, List.getElem_ofFn]

private lemma pgPairInput_getD_ln (p l x : Fin 13) :
    (pgPairInput p l).getD (13 + x.val) false = Decidable.decide (x = l) := by
  unfold pgPairInput
  have h1 : (List.ofFn fun y : Fin 13 => Decidable.decide (y = p)).length = 13 :=
    List.length_ofFn
  have hge : (List.ofFn fun y : Fin 13 => Decidable.decide (y = p)).length ≤ 13 + x.val := by
    omega
  have hx : x.val < (List.ofFn fun y : Fin 13 => Decidable.decide (y = l)).length := by
    rw [List.length_ofFn]; exact x.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, h1, Nat.add_sub_cancel_left,
    List.getElem?_eq_getElem hx, Option.getD_some, List.getElem_ofFn]

private lemma pgQuadInput_getD_pt (Q : Finset (Fin 13)) (x : Fin 13) :
    (pgQuadInput Q).getD x.val false = Decidable.decide (x ∈ Q) := by
  unfold pgQuadInput
  have hx : x.val < (List.ofFn fun y : Fin 13 => Decidable.decide (y ∈ Q)).length := by
    rw [List.length_ofFn]; exact x.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hx, List.getElem?_eq_getElem hx,
    Option.getD_some, List.getElem_ofFn]

private lemma pgQuadInput_getD_ln (Q : Finset (Fin 13)) (x : Fin 13) :
    (pgQuadInput Q).getD (13 + x.val) false = Decidable.decide (∀ q ∈ Q, q - x ∉ pgD) := by
  unfold pgQuadInput
  have h1 : (List.ofFn fun y : Fin 13 => Decidable.decide (y ∈ Q)).length = 13 :=
    List.length_ofFn
  have hge : (List.ofFn fun y : Fin 13 => Decidable.decide (y ∈ Q)).length ≤ 13 + x.val := by
    omega
  have hx : x.val < (List.ofFn fun y : Fin 13 => Decidable.decide (∀ q ∈ Q, q - y ∉ pgD)).length := by
    rw [List.length_ofFn]; exact x.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, h1, Nat.add_sub_cancel_left,
    List.getElem?_eq_getElem hx, Option.getD_some, List.getElem_ofFn]

private lemma quad_on_bit (i : Fin 26) :
    ∃ Q : Finset (Fin 13), isQuad Q ∧ (pgQuadInput Q).getD i.val false = true := by
  by_cases hi : i.val < 13
  · rcases quad_has_pt ⟨i.val, hi⟩ with ⟨Q, hQ, hp⟩
    refine ⟨Q, hQ, ?_⟩
    have hget := pgQuadInput_getD_pt Q ⟨i.val, hi⟩
    simpa [hp] using hget
  · have hl : i.val - 13 < 13 := by omega
    rcases quad_misses_line ⟨i.val - 13, hl⟩ with ⟨Q, hQ, hm⟩
    refine ⟨Q, hQ, ?_⟩
    have hget := pgQuadInput_getD_ln Q ⟨i.val - 13, hl⟩
    have heq : 13 + (i.val - 13) = i.val := by omega
    rw [heq] at hget
    rw [hget]
    exact decide_eq_true hm

private def toPt (p : Fin 13) : Fin 26 := Fin.castAdd 13 p

private def toLn (l : Fin 13) : Fin 26 := Fin.natAdd 13 l

private lemma toPt_val (p : Fin 13) : (toPt p).val = p.val := rfl

private lemma toLn_val (l : Fin 13) : (toLn l).val = 13 + l.val := by
  simp [toLn]
  omega

private def mkEdge (c u : Fin 26) : Fin 13 × Fin 13 :=
  if h : c.val < 13 then
    (⟨c.val, h⟩, ⟨u.val % 13, Nat.mod_lt _ (by decide)⟩)
  else
    (⟨u.val % 13, Nat.mod_lt _ (by decide)⟩, ⟨c.val % 13, Nat.mod_lt _ (by decide)⟩)

private lemma mkEdge_pt_ln (p l : Fin 13) : mkEdge (toPt p) (toLn l) = (p, l) := by
  unfold mkEdge
  have hp : (toPt p).val < 13 := p.isLt
  simp only [hp, ↓reduceDIte]
  apply Prod.ext
  · exact Fin.ext rfl
  · apply Fin.ext
    change (13 + l.val) % 13 = l.val
    rw [Nat.add_mod_left]
    exact Nat.mod_eq_of_lt l.isLt

private lemma mkEdge_ln_pt (l p : Fin 13) : mkEdge (toLn l) (toPt p) = (p, l) := by
  unfold mkEdge
  have hl : ¬ (toLn l).val < 13 := by rw [toLn_val]; omega
  simp only [hl, ↓reduceDIte]
  apply Prod.ext
  · apply Fin.ext
    change p.val % 13 = p.val
    exact Nat.mod_eq_of_lt p.isLt
  · apply Fin.ext
    change (13 + l.val) % 13 = l.val
    rw [Nat.add_mod_left]
    exact Nat.mod_eq_of_lt l.isLt

private lemma foldl_append_length {α β : Type*} (f : List β → α → β) (l : List α) (acc : List β) :
    (l.foldl (fun w g => w ++ [f w g]) acc).length = acc.length + l.length := by
  induction l generalizing acc with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, List.length_append, List.length_singleton]
    omega

private lemma foldl_append_getD_lt {α β : Type*} (f : List β → α → β) (l : List α) (acc : List β)
    (d : β) (k : ℕ) (hk : k < acc.length) :
    (l.foldl (fun w g => w ++ [f w g]) acc).getD k d = acc.getD k d := by
  induction l generalizing acc with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    have hk' : k < (acc ++ [f acc a]).length := by
      rw [List.length_append, List.length_singleton]
      omega
    rw [ih (acc ++ [f acc a]) hk']
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left hk]

private lemma foldl_append_getD_gate {α β : Type*} (f : List β → α → β) (l : List α) (acc : List β)
    (d : β) (j : ℕ) (hj : j < l.length) (defaultA : α) :
    (l.foldl (fun w g => w ++ [f w g]) acc).getD (acc.length + j) d =
      f ((l.take j).foldl (fun w g => w ++ [f w g]) acc) (l.getD j defaultA) := by
  have hsplit : l = l.take j ++ l[j] :: l.drop (j + 1) := by
    have h1 := (List.take_append_drop j l).symm
    have h2 : l.drop j = l[j] :: l.drop (j + 1) := List.drop_eq_getElem_cons hj
    rw [← h2]
    exact h1
  have hget : l.getD j defaultA = l[j] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    rfl
  rw [hget]
  conv_lhs => rw [hsplit]
  rw [List.foldl_append, List.foldl_cons]
  set pre := (l.take j).foldl (fun w g => w ++ [f w g]) acc
  have hprelen : pre.length = acc.length + j := by
    rw [foldl_append_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)]
  have hlt : acc.length + j < (pre ++ [f pre l[j]]).length := by
    rw [List.length_append, List.length_singleton, hprelen]
    omega
  rw [foldl_append_getD_lt f (l.drop (j + 1)) (pre ++ [f pre l[j]]) d (acc.length + j) hlt]
  rw [List.getD_eq_getElem?_getD, ← hprelen]
  simp

private lemma foldl_append_take_getD {α β : Type*} (f : List β → α → β) (l : List α) (acc : List β)
    (d : β) (j i : ℕ) (hj : j ≤ l.length) (hi : i < acc.length + j) :
    ((l.take j).foldl (fun w g => w ++ [f w g]) acc).getD i d =
      (l.foldl (fun w g => w ++ [f w g]) acc).getD i d := by
  have hsplit : l = l.take j ++ l.drop j := (List.take_append_drop j l).symm
  conv_rhs => rw [hsplit, List.foldl_append]
  have hprelen : ((l.take j).foldl (fun w g => w ++ [f w g]) acc).length = acc.length + j := by
    rw [foldl_append_length, List.length_take, Nat.min_eq_left hj]
  rw [foldl_append_getD_lt f (l.drop j) _ d i (hprelen ▸ hi)]

private lemma gateAt_mem {C : Circuit} {j : ℕ} (hj : j < C.gates.length) :
    gateAt C j ∈ C.gates := by
  unfold gateAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  exact List.getElem_mem hj

private lemma lt_gates_of_and {C : Circuit} {j : ℕ} (hop : (gateAt C j).op = GateOp.and) :
    j < C.gates.length := by
  by_contra hge
  push Not at hge
  have hdef : gateAt C j = ⟨GateOp.or, []⟩ := by
    unfold gateAt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
    rfl
  rw [hdef] at hop
  cases hop

private lemma gateOp_and_or {C : Circuit} (hMono : Monotone2 C) {j : ℕ} (hj : j < C.gates.length) :
    (gateAt C j).op = GateOp.and ∨ (gateAt C j).op = GateOp.or := by
  have h := (hMono (gateAt C j) (gateAt_mem hj)).1
  simpa using h

private lemma gate_inputs_len_le {C : Circuit} (hMono : Monotone2 C) {j : ℕ}
    (hj : j < C.gates.length) :
    (gateAt C j).inputs.length ≤ 2 :=
  (hMono (gateAt C j) (gateAt_mem hj)).2

private lemma wires_length (C : Circuit) (inp : List Bool) :
    (C.wires inp).length = inp.length + C.gates.length := by
  unfold Circuit.wires
  exact foldl_append_length _ C.gates inp

private lemma wires_getD_ge (C : Circuit) (inp : List Bool) {w : ℕ}
    (hw : inp.length + C.gates.length ≤ w) :
    (C.wires inp).getD w false = false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]
  · rfl
  · rw [wires_length]; exact hw

private lemma wires_getD_input (C : Circuit) (inp : List Bool) {w : ℕ} (hw : w < inp.length) :
    (C.wires inp).getD w false = inp.getD w false := by
  unfold Circuit.wires
  exact foldl_append_getD_lt _ C.gates inp false w hw

private lemma wires_getD_gate {n : ℕ} {C : Circuit} (hRB : ReadsBack n C)
    (inp : List Bool) (hlen : inp.length = n) {j : ℕ} (hj : j < C.gates.length) :
    (C.wires inp).getD (n + j) false =
      (gateAt C j).op.eval ((gateAt C j).inputs.map fun w => (C.wires inp).getD w false) := by
  unfold Circuit.wires
  have hgate := foldl_append_getD_gate
    (fun w g => g.op.eval (g.inputs.map fun i => w.getD i false))
    C.gates inp false j hj ⟨GateOp.or, []⟩
  rw [hlen] at hgate
  rw [hgate]
  change (gateAt C j).op.eval
      ((gateAt C j).inputs.map fun i =>
        ((C.gates.take j).foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
          inp).getD i false) =
    (gateAt C j).op.eval
      ((gateAt C j).inputs.map fun i =>
        (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
          inp).getD i false)
  congr 1
  apply List.map_congr_left
  intro i hi
  have hilt : i < inp.length + j := by
    rw [hlen]
    exact hRB j hj i hi
  exact foldl_append_take_getD _ C.gates inp false j i (Nat.le_of_lt hj) hilt

private lemma orSets_length (n : ℕ) (C : Circuit) :
    (orSets n C).length = C.gates.length := by
  unfold orSets orStep
  rw [foldl_append_length]
  simp

private lemma orSets_getD_ge (n : ℕ) (C : Circuit) {j : ℕ} (hj : C.gates.length ≤ j) :
    (orSets n C).getD j [] = [] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]
  · rfl
  · rw [orSets_length]; exact hj

private lemma orSets_getD_lt_or (n : ℕ) (C : Circuit) {j : ℕ} (hj : j < C.gates.length)
    (hop : (gateAt C j).op = GateOp.or) :
    (orSets n C).getD j [] =
      j :: ((gateAt C j).inputs.filter (fun w => decide (n ≤ w ∧ w < n + j))).flatMap
        (fun w => (orSets n C).getD (w - n) []) := by
  let _ : DecidableEq GateOp := gateOpDecEq
  unfold orSets orStep
  have h := foldl_append_getD_gate
    (fun cs (g : Gate) => cs.length :: (if g.op = GateOp.or then
      (g.inputs.filter (fun w => decide (n ≤ w ∧ w < n + cs.length))).flatMap
        (fun w => cs.getD (w - n) [])
      else []))
    C.gates [] [] j hj ⟨GateOp.or, []⟩
  simp only [List.length_nil, Nat.zero_add] at h
  rw [h]
  set pre := (C.gates.take j).foldl
    (fun cs (g : Gate) => cs ++ [cs.length :: (if g.op = GateOp.or then
      (g.inputs.filter (fun w => decide (n ≤ w ∧ w < n + cs.length))).flatMap
        (fun w => cs.getD (w - n) [])
      else [])]) []
  have hprelen : pre.length = j := by
    rw [foldl_append_length, List.length_nil, Nat.zero_add, List.length_take,
      Nat.min_eq_left (Nat.le_of_lt hj)]
  change pre.length :: (if (gateAt C j).op = GateOp.or then
      ((gateAt C j).inputs.filter (fun w => decide (n ≤ w ∧ w < n + pre.length))).flatMap
        (fun w => pre.getD (w - n) [])
      else []) = _
  rw [hprelen, ite_eq_left_of_eq_true _ _ (eq_true hop)]
  congr 1
  apply List.flatMap_congr
  intro w hw
  rw [List.mem_filter, decide_eq_true_eq] at hw
  have hlt : w - n < ([] : List (List ℕ)).length + j := by simp; omega
  exact foldl_append_take_getD _ C.gates [] [] j (w - n) (Nat.le_of_lt hj) hlt

private lemma orSets_getD_lt_not_or (n : ℕ) (C : Circuit) {j : ℕ} (hj : j < C.gates.length)
    (hop : (gateAt C j).op ≠ GateOp.or) :
    (orSets n C).getD j [] = [j] := by
  let _ : DecidableEq GateOp := gateOpDecEq
  unfold orSets orStep
  have h := foldl_append_getD_gate
    (fun cs (g : Gate) => cs.length :: (if g.op = GateOp.or then
      (g.inputs.filter (fun w => decide (n ≤ w ∧ w < n + cs.length))).flatMap
        (fun w => cs.getD (w - n) [])
      else []))
    C.gates [] [] j hj ⟨GateOp.or, []⟩
  simp only [List.length_nil, Nat.zero_add] at h
  rw [h]
  set pre := (C.gates.take j).foldl
    (fun cs (g : Gate) => cs ++ [cs.length :: (if g.op = GateOp.or then
      (g.inputs.filter (fun w => decide (n ≤ w ∧ w < n + cs.length))).flatMap
        (fun w => cs.getD (w - n) [])
      else [])]) []
  have hprelen : pre.length = j := by
    rw [foldl_append_length, List.length_nil, Nat.zero_add, List.length_take,
      Nat.min_eq_left (Nat.le_of_lt hj)]
  change pre.length :: (if (gateAt C j).op = GateOp.or then
      ((gateAt C j).inputs.filter (fun w => decide (n ≤ w ∧ w < n + pre.length))).flatMap
        (fun w => pre.getD (w - n) [])
      else []) = [j]
  rw [hprelen, ite_eq_right_of_eq_false _ _ (eq_false hop)]

private lemma orReaches_iff {n : ℕ} {C : Circuit} (hRB : ReadsBack n C) (w g : ℕ) :
    OrReaches n C w g ↔
      ∃ j < C.gates.length, w = n + j ∧
        (g = j ∨ ((gateAt C j).op = GateOp.or ∧ ∃ u ∈ (gateAt C j).inputs, OrReaches n C u g)) := by
  constructor
  · rintro ⟨hnw, hmem⟩
    have hlt : w - n < C.gates.length := by
      by_contra hge
      push Not at hge
      rw [orSets_getD_ge n C hge] at hmem
      simp at hmem
    refine ⟨w - n, hlt, by omega, ?_⟩
    by_cases hop : (gateAt C (w - n)).op = GateOp.or
    · rw [orSets_getD_lt_or n C hlt hop, List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · exact Or.inl rfl
      · right
        rw [List.mem_flatMap] at hmem
        rcases hmem with ⟨u, hu, hgu⟩
        rw [List.mem_filter, decide_eq_true_eq] at hu
        exact ⟨hop, u, hu.1, hu.2.1, hgu⟩
    · rw [orSets_getD_lt_not_or n C hlt hop, List.mem_singleton] at hmem
      exact Or.inl hmem
  · rintro ⟨j, hj, rfl, hcase⟩
    refine ⟨Nat.le_add_right n j, ?_⟩
    rw [Nat.add_sub_cancel_left]
    rcases hcase with rfl | ⟨hop, u, hu, hnu, hgu⟩
    · by_cases hop : (gateAt C g).op = GateOp.or
      · rw [orSets_getD_lt_or n C hj hop]; exact List.mem_cons_self
      · rw [orSets_getD_lt_not_or n C hj hop]; exact List.mem_singleton_self g
    · rw [orSets_getD_lt_or n C hj hop, List.mem_cons]
      right
      rw [List.mem_flatMap]
      refine ⟨u, ?_, hgu⟩
      rw [List.mem_filter, decide_eq_true_eq]
      exact ⟨hu, hnu, hRB j hj u hu⟩

private lemma orReaches_self {n : ℕ} {C : Circuit} (hRB : ReadsBack n C)
    {j : ℕ} (hj : j < C.gates.length) :
    OrReaches n C (n + j) j :=
  (orReaches_iff hRB (n + j) j).mpr ⟨j, hj, rfl, Or.inl rfl⟩

private lemma orReaches_le {n : ℕ} {C : Circuit} (hRB : ReadsBack n C) :
    ∀ w g : ℕ, OrReaches n C w g → n + g ≤ w ∧ g < C.gates.length := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro g hwg
    rw [orReaches_iff hRB] at hwg
    rcases hwg with ⟨j, hj, rfl, rfl | ⟨_, u, hu, hug⟩⟩
    · exact ⟨le_rfl, hj⟩
    · have hlt : u < n + j := hRB j hj u hu
      have hrec := ih _ hlt g hug
      exact ⟨by omega, hrec.2⟩

private lemma orReaches_trans {n : ℕ} {C : Circuit} (hRB : ReadsBack n C) :
    ∀ w g h : ℕ, OrReaches n C w g → OrReaches n C (n + g) h → OrReaches n C w h := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro g h hwg hgh
    rw [orReaches_iff hRB] at hwg
    rcases hwg with ⟨j, hj, rfl, rfl | ⟨hop, u, hu, hug⟩⟩
    · exact hgh
    · have hrec := ih _ (hRB j hj u hu) g h hug hgh
      exact (orReaches_iff hRB (n + j) h).mpr ⟨j, hj, rfl, Or.inr ⟨hop, u, hu, hrec⟩⟩

private lemma orReaches_parent {n : ℕ} {C : Circuit} (hRB : ReadsBack n C) :
    ∀ w g : ℕ, OrReaches n C w g →
      w = n + g ∨
        ∃ h < C.gates.length, (gateAt C h).op = GateOp.or ∧ OrReaches n C w h ∧
          n + g ∈ (gateAt C h).inputs := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro g hwg
    rw [orReaches_iff hRB] at hwg
    rcases hwg with ⟨j, hj, rfl, rfl | ⟨hop, u, hu, hug⟩⟩
    · exact Or.inl rfl
    · right
      rcases ih _ (hRB j hj u hu) g hug with rfl | ⟨h, hh, hhop, hreach, hmem⟩
      · exact ⟨j, hj, hop, orReaches_self hRB hj, hu⟩
      · exact ⟨h, hh, hhop,
          (orReaches_iff hRB (n + j) h).mpr ⟨j, hj, rfl, Or.inr ⟨hop, u, hu, hreach⟩⟩, hmem⟩

private lemma wires_true_of_orReaches {n : ℕ} {C : Circuit} (hRB : ReadsBack n C)
    (inp : List Bool) (hlen : inp.length = n) :
    ∀ w g : ℕ, OrReaches n C w g →
      (C.wires inp).getD (n + g) false = true → (C.wires inp).getD w false = true := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro g hwg hg
    rw [orReaches_iff hRB] at hwg
    rcases hwg with ⟨j, hj, rfl, rfl | ⟨hop, u, hu, hug⟩⟩
    · exact hg
    · have hut : (C.wires inp).getD u false = true := ih u (hRB j hj u hu) g hug hg
      rw [wires_getD_gate hRB inp hlen hj, hop]
      simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq, exists_exists_and_eq_and]
      exact ⟨u, hu, hut⟩

private lemma cones_length (n : ℕ) (C : Circuit) :
    (cones n C).length = C.gates.length := by
  unfold cones coneStep
  rw [foldl_append_length]
  simp

private lemma cones_getD_ge (n : ℕ) (C : Circuit) {j : ℕ} (hj : C.gates.length ≤ j) :
    (cones n C).getD j [] = [] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]
  · rfl
  · rw [cones_length]; exact hj

private lemma cones_getD_lt (n : ℕ) (C : Circuit) {j : ℕ} (hj : j < C.gates.length) :
    (cones n C).getD j [] =
      ((gateAt C j).inputs.filter (fun w => decide (n ≤ w ∧ w < n + j))).flatMap
        (fun w => (w - n) :: (cones n C).getD (w - n) []) := by
  unfold cones coneStep
  have h := foldl_append_getD_gate
    (fun cs (g : Gate) =>
      (g.inputs.filter (fun w => decide (n ≤ w ∧ w < n + cs.length))).flatMap
        (fun w => (w - n) :: cs.getD (w - n) []))
    C.gates [] [] j hj ⟨GateOp.or, []⟩
  simp only [List.length_nil, Nat.zero_add] at h
  rw [h]
  set pre := (C.gates.take j).foldl
    (fun cs (g : Gate) => cs ++
      [(g.inputs.filter (fun w => decide (n ≤ w ∧ w < n + cs.length))).flatMap
        (fun w => (w - n) :: cs.getD (w - n) [])]) []
  have hprelen : pre.length = j := by
    rw [foldl_append_length, List.length_nil, Nat.zero_add, List.length_take,
      Nat.min_eq_left (Nat.le_of_lt hj)]
  change (((gateAt C j).inputs.filter (fun w => decide (n ≤ w ∧ w < n + pre.length))).flatMap
      (fun w => (w - n) :: pre.getD (w - n) [])) = _
  rw [hprelen]
  apply List.flatMap_congr
  intro w hw
  rw [List.mem_filter, decide_eq_true_eq] at hw
  congr 1
  have hlt : w - n < ([] : List (List ℕ)).length + j := by simp; omega
  exact foldl_append_take_getD _ C.gates [] [] j (w - n) (Nat.le_of_lt hj) hlt

private lemma inCone_iff {n : ℕ} {C : Circuit} (hRB : ReadsBack n C) (i j : ℕ) :
    InCone n C i j ↔
      j < C.gates.length ∧
        ∃ w ∈ (gateAt C j).inputs, n ≤ w ∧ (i = w - n ∨ InCone n C i (w - n)) := by
  unfold InCone
  constructor
  · intro hmem
    have hj : j < C.gates.length := by
      by_contra hge
      push Not at hge
      rw [cones_getD_ge n C hge] at hmem
      simp at hmem
    refine ⟨hj, ?_⟩
    rw [cones_getD_lt n C hj, List.mem_flatMap] at hmem
    rcases hmem with ⟨w, hw, hiw⟩
    rw [List.mem_filter, decide_eq_true_eq] at hw
    rw [List.mem_cons] at hiw
    exact ⟨w, hw.1, hw.2.1, hiw⟩
  · rintro ⟨hj, w, hw, hnw, hiw⟩
    rw [cones_getD_lt n C hj, List.mem_flatMap]
    refine ⟨w, ?_, ?_⟩
    · rw [List.mem_filter, decide_eq_true_eq]
      exact ⟨hw, hnw, hRB j hj w hw⟩
    · rw [List.mem_cons]
      exact hiw

private lemma inCone_lt {n : ℕ} {C : Circuit} (hRB : ReadsBack n C) :
    ∀ j i : ℕ, InCone n C i j → i < j ∧ j < C.gates.length := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro i hij
    rw [inCone_iff hRB] at hij
    rcases hij with ⟨hj, w, hw, hnw, rfl | hrec⟩
    · have hwlt := hRB j hj w hw
      exact ⟨by omega, hj⟩
    · have hwlt := hRB j hj w hw
      have hsub := ih (w - n) (by omega) i hrec
      exact ⟨by omega, hj⟩

private lemma inCone_of_orReaches_ne {n : ℕ} {C : Circuit} (hRB : ReadsBack n C) :
    ∀ j i : ℕ, OrReaches n C (n + j) i → i ≠ j → InCone n C i j := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro i hji hne
    rw [orReaches_iff hRB] at hji
    rcases hji with ⟨j', hj', heq, rfl | ⟨_, u, hu, hui⟩⟩
    · exact absurd (by omega) hne
    · rcases (by omega : j = j') with rfl
      have hnu : n ≤ u := hui.1
      have hult : u < n + j := hRB j hj' u hu
      by_cases hiu : i = u - n
      · exact (inCone_iff hRB i j).mpr ⟨hj', u, hu, hnu, Or.inl hiu⟩
      · have hui' : OrReaches n C (n + (u - n)) i := by
          have : n + (u - n) = u := by omega
          rwa [this]
        have hsub := ih (u - n) (by omega) i hui' hiu
        exact (inCone_iff hRB i j).mpr ⟨hj', u, hu, hnu, Or.inr hsub⟩

private lemma inCone_of_input_orReaches {n : ℕ} {C : Circuit} (hRB : ReadsBack n C)
    {j w i : ℕ} (hj : j < C.gates.length) (hw : w ∈ (gateAt C j).inputs)
    (hwi : OrReaches n C w i) :
    InCone n C i j := by
  have hnw : n ≤ w := hwi.1
  by_cases hiw : i = w - n
  · exact (inCone_iff hRB i j).mpr ⟨hj, w, hw, hnw, Or.inl hiw⟩
  · have hwi' : OrReaches n C (n + (w - n)) i := by
      have : n + (w - n) = w := by omega
      rwa [this]
    exact (inCone_iff hRB i j).mpr ⟨hj, w, hw, hnw, Or.inr (inCone_of_orReaches_ne hRB (w - n) i hwi' hiw)⟩

private lemma orIn_input {n : ℕ} {C : Circuit} (i : Fin n) :
    orIn n C i.val = {i} := by
  ext u
  unfold orIn
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro (hu | ⟨k, _, ⟨hni, _⟩, _, _⟩)
    · exact Fin.ext hu
    · omega
  · rintro rfl
    exact Or.inl rfl

private lemma orIn_ge {n : ℕ} {C : Circuit} (hRB : ReadsBack n C) {w : ℕ}
    (hw : n + C.gates.length ≤ w) :
    orIn n C w = ∅ := by
  ext u
  unfold orIn
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  rintro (hu | ⟨k, _, hwk, _, _⟩)
  · omega
  · rw [orReaches_iff hRB] at hwk
    rcases hwk with ⟨j, hj, rfl, _⟩
    omega

private lemma orIn_and {n : ℕ} {C : Circuit} (hRB : ReadsBack n C) {j : ℕ}
    (hj : j < C.gates.length) (hop : (gateAt C j).op = GateOp.and) :
    orIn n C (n + j) = ∅ := by
  ext u
  unfold orIn
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  rintro (hu | ⟨k, _, hjk, hkop, _⟩)
  · omega
  · rw [orReaches_iff hRB] at hjk
    rcases hjk with ⟨j', _, heq, hcase⟩
    have hjj' : j' = j := by omega
    subst hjj'
    rcases hcase with rfl | ⟨hor, _⟩
    · rw [hop] at hkop; cases hkop
    · rw [hop] at hor; cases hor

private lemma mem_orIn_or {n : ℕ} {C : Circuit} (hRB : ReadsBack n C) {j : ℕ}
    (hj : j < C.gates.length) (hop : (gateAt C j).op = GateOp.or) (u : Fin n) :
    u ∈ orIn n C (n + j) ↔ ∃ w ∈ (gateAt C j).inputs, u ∈ orIn n C w := by
  unfold orIn
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (hu | ⟨k, hk, hjk, hkop, huk⟩)
    · omega
    · rw [orReaches_iff hRB] at hjk
      rcases hjk with ⟨j', _, heq, hcase⟩
      have hjj' : j' = j := by omega
      subst hjj'
      rcases hcase with rfl | ⟨_, w, hw, hwk⟩
      · exact ⟨u.val, huk, Or.inl rfl⟩
      · exact ⟨w, hw, Or.inr ⟨k, hk, hwk, hkop, huk⟩⟩
  · rintro ⟨w, hw, hEq | ⟨k, hk, hwk, hkop, huk⟩⟩
    · right
      refine ⟨j, hj, orReaches_self hRB hj, hop, ?_⟩
      rwa [hEq]
    · right
      refine ⟨k, hk, ?_, hkop, huk⟩
      exact (orReaches_iff hRB (n + j) k).mpr ⟨j, hj, rfl, Or.inr ⟨hop, w, hw, hwk⟩⟩

private lemma orIn_subset_of_orReaches {n : ℕ} {C : Circuit} (hRB : ReadsBack n C)
    {w g : ℕ} (hwg : OrReaches n C w g) :
    orIn n C (n + g) ⊆ orIn n C w := by
  intro u hu
  unfold orIn at hu ⊢
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  rcases hu with hEq | ⟨k, hk, hgk, hkop, huk⟩
  · omega
  · exact Or.inr ⟨k, hk, orReaches_trans hRB w g k hwg hgk, hkop, huk⟩

private lemma wires_true_of_mem_orIn {n : ℕ} {C : Circuit} (hRB : ReadsBack n C)
    (inp : List Bool) (hlen : inp.length = n) {w : ℕ} {i : Fin n}
    (hi : i ∈ orIn n C w) (hit : inp.getD i.val false = true) :
    (C.wires inp).getD w false = true := by
  unfold orIn at hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  rcases hi with rfl | ⟨k, hk, hwk, hkop, hik⟩
  · rw [wires_getD_input C inp (hlen.symm ▸ i.isLt)]
    exact hit
  · apply wires_true_of_orReaches hRB inp hlen w k hwk
    rw [wires_getD_gate hRB inp hlen hk, hkop]
    simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq, exists_exists_and_eq_and]
    refine ⟨i.val, hik, ?_⟩
    rw [wires_getD_input C inp (hlen.symm ▸ i.isLt)]
    exact hit

private lemma wires_true_decomp {n : ℕ} {C : Circuit}
    (hMono : Monotone2 C) (hRB : ReadsBack n C)
    (inp : List Bool) (hlen : inp.length = n) :
    ∀ w : ℕ, (C.wires inp).getD w false = true →
      (∃ i ∈ orIn n C w, inp.getD i.val false = true) ∨
      (∃ g : ℕ, (gateAt C g).op = GateOp.and ∧ OrReaches n C w g ∧
        (C.wires inp).getD (n + g) false = true) := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hwt
    by_cases hlt : w < n
    · left
      refine ⟨⟨w, hlt⟩, ?_, ?_⟩
      · rw [orIn_input ⟨w, hlt⟩]; exact Finset.mem_singleton_self _
      · rwa [wires_getD_input C inp (hlen.symm ▸ hlt)] at hwt
    · by_cases hge : n + C.gates.length ≤ w
      · exfalso
        have hf : (C.wires inp).getD w false = false :=
          wires_getD_ge C inp (by omega)
        rw [hf] at hwt
        cases hwt
      · set j := w - n
        have hwj : w = n + j := by omega
        have hj : j < C.gates.length := by omega
        rw [hwj] at hwt ⊢
        rcases gateOp_and_or hMono hj with hand | hor
        · exact Or.inr ⟨j, hand, orReaches_self hRB hj, hwt⟩
        · rw [wires_getD_gate hRB inp hlen hj, hor] at hwt
          simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq, exists_exists_and_eq_and] at hwt
          rcases hwt with ⟨u, hu, hut⟩
          have hult : u < w := by
            have := hRB j hj u hu
            omega
          rcases ih u hult hut with ⟨i, hi, hit⟩ | ⟨g, hgop, hug, hgt⟩
          · exact Or.inl ⟨i, (mem_orIn_or hRB hj hor i).mpr ⟨u, hu, hi⟩, hit⟩
          · exact Or.inr ⟨g, hgop, (orReaches_iff hRB (n + j) g).mpr
              ⟨j, hj, rfl, Or.inr ⟨hor, u, hu, hug⟩⟩, hgt⟩

private lemma append_bit_length (inp : List Bool) (bit : Bool) (h : inp.length = 26) :
    (inp ++ [bit]).length = 27 := by simp [h]

private lemma getD_append_bit_lt (inp : List Bool) (bit : Bool) {i : ℕ} (hi : i < inp.length) :
    (inp ++ [bit]).getD i false = inp.getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma getD_append_bit_last (inp : List Bool) (bit : Bool) (h : inp.length = 26) :
    (inp ++ [bit]).getD 26 false = bit := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), h]
  rfl

private def pt (p : Fin 13) : Fin 27 := (toPt p).castSucc
private def ln (l : Fin 13) : Fin 27 := (toLn l).castSucc

private def near (u v : Fin 27) : Prop :=
  if hu : u.val < 13 then
    if hv : 13 ≤ v.val ∧ v.val < 26 then
      (⟨u.val, hu⟩ : Fin 13) - ⟨v.val - 13, by omega⟩ ∈ pgD
    else False
  else if hv : v.val < 13 then
    if hu' : u.val < 26 then
      (⟨v.val, hv⟩ : Fin 13) - ⟨u.val - 13, by omega⟩ ∈ pgD
    else False
  else False

private abbrev nearDec : DecidableRel near := fun u v => by
  unfold near
  infer_instance

private lemma near_iff {u v : Fin 27} :
    near u v ↔ ∃ p l : Fin 13, p - l ∈ pgD ∧
      ((u = pt p ∧ v = ln l) ∨ (u = ln l ∧ v = pt p)) := by
  constructor
  · intro h
    unfold near at h
    split at h
    next hu =>
      split at h
      next hv =>
        exact ⟨⟨u.val, hu⟩, ⟨v.val - 13, by omega⟩, h, Or.inl
          ⟨Fin.ext rfl, Fin.ext (by change v.val = (toLn _).val; rw [toLn_val]; dsimp; omega)⟩⟩
      next => contradiction
    next hu =>
      split at h
      next hv =>
        split at h
        next hu' =>
          exact ⟨⟨v.val, hv⟩, ⟨u.val - 13, by omega⟩, h, Or.inr
            ⟨Fin.ext (by change u.val = (toLn _).val; rw [toLn_val]; dsimp; omega), Fin.ext rfl⟩⟩
        next => contradiction
      next => contradiction
  · rintro ⟨p, l, h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    all_goals
      have hpl : (pt p).val < 13 := p.isLt
      have hl : (ln l).val = 13 + l.val := toLn_val l
      have hll : 13 ≤ (ln l).val ∧ (ln l).val < 26 := by omega
      unfold near
      simp only [dite_eq_left hpl, dite_eq_left hll, dite_eq_right (not_lt.mpr hll.1), dite_eq_left hll.2]
      have heq : (⟨(ln l).val - 13, by omega⟩ : Fin 13) = l := Fin.ext (by dsimp; omega)
      rw [heq]
      exact h

private lemma near_symm {u v : Fin 27} (h : near u v) : near v u := by
  rcases near_iff.mp h with ⟨p, l, h, h'⟩
  exact near_iff.mpr ⟨p, l, h, h'.elim (fun h => Or.inr ⟨h.2, h.1⟩)
    (fun h => Or.inl ⟨h.2, h.1⟩)⟩

private lemma near_bip : ∀ u v : Fin 27, near u v → (u.val < 13) ≠ (v.val < 13) := by
  let _ := nearDec
  decide

private lemma near_irrefl (u : Fin 27) : ¬ near u u :=
  fun h => near_bip u u h rfl

private def nbr (c : Fin 27) : Finset (Fin 27) :=
  letI := nearDec
  Finset.univ.filter (near c)

private lemma mem_nbr {c u : Fin 27} : u ∈ nbr c ↔ near c u := by simp [nbr]

private lemma nbr_le : ∀ c : Fin 27, (nbr c).card ≤ 4 := by decide

private lemma common_le : ∀ c d : Fin 27, c ≠ d → (nbr c ∩ nbr d).card ≤ 1 := by decide

private lemma no_triangle {c u v : Fin 27} (hu : near c u) (hv : near c v) : ¬ near u v := by
  have h₁ := near_bip _ _ hu
  have h₂ := near_bip _ _ hv
  intro h
  have h₃ := near_bip _ _ h
  by_cases hc : c.val < 13
  · have hn₁ : ¬ u.val < 13 := fun h => h₁ (propext (by simp [hc, h]))
    have hn₂ : ¬ v.val < 13 := fun h => h₂ (propext (by simp [hc, h]))
    exact h₃ (propext (by simp [hn₁, hn₂]))
  · have hn₁ : u.val < 13 := by
      by_contra h
      exact h₁ (propext (by simp [hc, h]))
    have hn₂ : v.val < 13 := by
      by_contra h
      exact h₂ (propext (by simp [hc, h]))
    exact h₃ (propext (by simp [hn₁, hn₂]))

private def atoms (C : Circuit) (bit : Bool) (w : ℕ) : Finset (Fin 27) :=
  (orIn 27 C w).filter fun i => i.val < 26 ∨ bit = true

private def hit (inp : List Bool) (S : Finset (Fin 27)) : Prop :=
  ∃ i ∈ S, inp.getD i.val false = true

private lemma atoms_hit {C : Circuit} {inp : List Bool} {bit : Bool}
    (hlen : inp.length = 26) (w : ℕ) :
    hit (inp ++ [bit]) (atoms C bit w) ↔ hit (inp ++ [bit]) (orIn 27 C w) := by
  constructor
  · rintro ⟨i, hi, h⟩
    exact ⟨i, (Finset.mem_filter.mp hi).1, h⟩
  · rintro ⟨i, hi, h⟩
    refine ⟨i, Finset.mem_filter.mpr ⟨hi, ?_⟩, h⟩
    by_cases hlt : i.val < 26
    · exact Or.inl hlt
    · right
      have hv : i.val = 26 := by omega
      rwa [hv, getD_append_bit_last _ _ hlen] at h

private lemma atoms_or {C : Circuit} {bit : Bool} (hr : ReadsBack 27 C) {j : ℕ}
    (hj : j < C.gates.length) (ho : (gateAt C j).op = GateOp.or) (i : Fin 27) :
    i ∈ atoms C bit (27 + j) ↔ ∃ w ∈ (gateAt C j).inputs, i ∈ atoms C bit w := by
  simp only [atoms, Finset.mem_filter, mem_orIn_or hr hj ho]
  constructor
  · rintro ⟨⟨w, hw, hi⟩, hbit⟩
    exact ⟨w, hw, hi, hbit⟩
  · rintro ⟨w, hw, hi, hbit⟩
    exact ⟨⟨w, hw, hi⟩, hbit⟩

private lemma atoms_reach {C : Circuit} {bit : Bool} (hr : ReadsBack 27 C) {w j : ℕ}
    (h : OrReaches 27 C w j) : atoms C bit (27 + j) ⊆ atoms C bit w := by
  intro i hi
  exact Finset.mem_filter.mpr ⟨orIn_subset_of_orReaches hr h (Finset.mem_filter.mp hi).1,
    (Finset.mem_filter.mp hi).2⟩

private lemma atoms_quad {C : Circuit} {bit : Bool} {w : ℕ} {i : Fin 27}
    (hi : i ∈ atoms C bit w) :
    ∃ Q, isQuad Q ∧ (pgQuadInput Q ++ [bit]).getD i.val false = true := by
  rcases (Finset.mem_filter.mp hi).2 with hlt | hb
  · obtain ⟨Q, hQ, hget⟩ := quad_on_bit ⟨i.val, hlt⟩
    exact ⟨Q, hQ, (getD_append_bit_lt _ _ (by rw [pgQuadInput_length]; exact hlt)).trans hget⟩
  · by_cases hlt : i.val < 26
    · obtain ⟨Q, hQ, hget⟩ := quad_on_bit ⟨i.val, hlt⟩
      exact ⟨Q, hQ, (getD_append_bit_lt _ _ (by rw [pgQuadInput_length]; exact hlt)).trans hget⟩
    · have hv : i.val = 26 := by omega
      exact ⟨baseQuad 0, baseQuad_isQuad 0, by rw [hv, getD_append_bit_last _ _ (pgQuadInput_length _)]; exact hb⟩

private def active (bit : Bool) (i : Fin 27) : Prop := i.val < 26 ∨ bit = true

private lemma active_quad {bit : Bool} {i : Fin 27} (hi : active bit i) :
    ∃ Q, isQuad Q ∧ (pgQuadInput Q ++ [bit]).getD i.val false = true := by
  apply atoms_quad (C := ⟨[], 0⟩) (w := i.val)
  exact Finset.mem_filter.mpr ⟨by rw [orIn_input]; exact Finset.mem_singleton_self _, hi⟩

private lemma two_vertices_quad {bit : Bool} {i j : Fin 27}
    (hi : active bit i) (hj : active bit j) (hn : ¬ near i j) :
    ∃ Q, isQuad Q ∧ (pgQuadInput Q ++ [bit]).getD i.val false = true ∧
      (pgQuadInput Q ++ [bit]).getD j.val false = true := by
  have pts (p : Fin 13) (Q : Finset (Fin 13)) (hp : p ∈ Q) :
      (pgQuadInput Q ++ [bit]).getD (pt p).val false = true := by
    change (pgQuadInput Q ++ [bit]).getD p.val false = true
    rw [getD_append_bit_lt _ _ (by rw [pgQuadInput_length]; omega), pgQuadInput_getD_pt]
    exact decide_eq_true hp
  have lns (l : Fin 13) (Q : Finset (Fin 13)) (hl : missesLine Q l) :
      (pgQuadInput Q ++ [bit]).getD (ln l).val false = true := by
    change (pgQuadInput Q ++ [bit]).getD (toLn l).val false = true
    rw [toLn_val, getD_append_bit_lt _ _ (by rw [pgQuadInput_length]; omega), pgQuadInput_getD_ln]
    exact decide_eq_true hl
  by_cases hit : i.val < 26
  · by_cases hjt : j.val < 26
    · by_cases hip : i.val < 13
      · have hei : i = pt ⟨i.val, hip⟩ := Fin.ext rfl
        rw [hei] at hn ⊢
        by_cases hjp : j.val < 13
        · have hej : j = pt ⟨j.val, hjp⟩ := Fin.ext rfl
          rw [hej]
          by_cases e : (⟨i.val, hip⟩ : Fin 13) = ⟨j.val, hjp⟩
          · obtain ⟨Q, hQ, hp⟩ := quad_has_pt ⟨i.val, hip⟩
            exact ⟨Q, hQ, pts _ _ hp, pts _ _ (e ▸ hp)⟩
          · obtain ⟨Q, hQ, hp, hp'⟩ := quad_has_two_pts e
            exact ⟨Q, hQ, pts _ _ hp, pts _ _ hp'⟩
        · let l : Fin 13 := ⟨j.val - 13, by omega⟩
          have hej : j = ln l := Fin.ext (by change j.val = (toLn l).val; rw [toLn_val]; dsimp [l]; omega)
          rw [hej] at hn ⊢
          obtain ⟨Q, hQ, hp, hl⟩ := quad_noninc (p := ⟨i.val, hip⟩) (l := l)
            (fun h => hn (near_iff.mpr ⟨_, _, h, Or.inl ⟨rfl, rfl⟩⟩))
          exact ⟨Q, hQ, pts _ _ hp, lns _ _ hl⟩
      · let l : Fin 13 := ⟨i.val - 13, by omega⟩
        have hei : i = ln l := Fin.ext (by change i.val = (toLn l).val; rw [toLn_val]; dsimp [l]; omega)
        rw [hei] at hn ⊢
        by_cases hjp : j.val < 13
        · have hej : j = pt ⟨j.val, hjp⟩ := Fin.ext rfl
          rw [hej] at hn ⊢
          obtain ⟨Q, hQ, hp, hl⟩ := quad_noninc (p := ⟨j.val, hjp⟩) (l := l)
            (fun h => hn (near_iff.mpr ⟨_, _, h, Or.inr ⟨rfl, rfl⟩⟩))
          exact ⟨Q, hQ, lns _ _ hl, pts _ _ hp⟩
        · let l' : Fin 13 := ⟨j.val - 13, by omega⟩
          have hej : j = ln l' := Fin.ext (by change j.val = (toLn l').val; rw [toLn_val]; dsimp [l']; omega)
          rw [hej]
          by_cases e : l = l'
          · obtain ⟨Q, hQ, hl⟩ := quad_misses_line l
            exact ⟨Q, hQ, lns _ _ hl, lns _ _ (e ▸ hl)⟩
          · obtain ⟨Q, hQ, hl, hl'⟩ := quad_misses_two_lines e
            exact ⟨Q, hQ, lns _ _ hl, lns _ _ hl'⟩
    · obtain ⟨Q, hQ, h⟩ := active_quad hi
      have hv : j.val = 26 := by omega
      exact ⟨Q, hQ, h, by rw [hv, getD_append_bit_last _ _ (pgQuadInput_length _)]; exact hj.resolve_left hjt⟩
  · obtain ⟨Q, hQ, h⟩ := active_quad hj
    have hv : i.val = 26 := by omega
    exact ⟨Q, hQ, by rw [hv, getD_append_bit_last _ _ (pgQuadInput_length _)]; exact hi.resolve_left hit, h⟩
private abbrev Ed := Fin 13 × Fin 13

private def evalWire (C : Circuit) (inp : List Bool) (w : ℕ) : Prop :=
  (C.wires inp).getD w false = true

private lemma wire_hit_or_and {C : Circuit} (hm : Monotone2 C) (hr : ReadsBack 27 C)
    {inp : List Bool} {bit : Bool} (hl : inp.length = 26) (w : ℕ) :
    evalWire C (inp ++ [bit]) w ↔
      hit (inp ++ [bit]) (atoms C bit w) ∨
      ∃ g, (gateAt C g).op = GateOp.and ∧ OrReaches 27 C w g ∧ evalWire C (inp ++ [bit]) (27 + g) := by
  have hlen := append_bit_length inp bit hl
  constructor
  · intro h
    rcases wires_true_decomp hm hr _ hlen w h with h' | h'
    · exact Or.inl ((atoms_hit hl w).mpr h')
    · exact Or.inr h'
  · rintro (⟨i, hi, h⟩ | ⟨g, _, hrw, h⟩)
    · exact wires_true_of_mem_orIn hr _ hlen (Finset.mem_filter.mp hi).1 h
    · exact wires_true_of_orReaches hr _ hlen w g hrw h

private lemma and_eval_all {C : Circuit} (hr : ReadsBack 27 C) {g : ℕ}
    (hg : (gateAt C g).op = GateOp.and)
    {inp : List Bool} (hl : inp.length = 27) :
    evalWire C inp (27 + g) ↔ ∀ w ∈ (gateAt C g).inputs, evalWire C inp w := by
  unfold evalWire
  rw [wires_getD_gate hr inp hl (lt_gates_of_and hg), hg]
  simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]

private lemma inputs_two {C : Circuit} (hm : Monotone2 C) {g : ℕ}
    (hg : (gateAt C g).op = GateOp.and) :
    (gateAt C g).inputs = [] ∨ ∃ a b,
      a ∈ (gateAt C g).inputs ∧ b ∈ (gateAt C g).inputs ∧
      ∀ P : ℕ → Prop, (∀ w ∈ (gateAt C g).inputs, P w) ↔ P a ∧ P b := by
  have h := gate_inputs_len_le hm (lt_gates_of_and hg)
  rcases he : (gateAt C g).inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨a, a, by simp, by simp, by simp⟩
  · exact Or.inr ⟨a, b, by simp, by simp, by simp⟩
  · simp [he] at h

private def Rect (A B : Finset (Fin 27)) : Prop := ∀ a ∈ A, ∀ b ∈ B, near a b

private lemma Rect.symm {A B : Finset (Fin 27)} (h : Rect A B) : Rect B A :=
  fun _ hb _ ha => near_symm (h _ ha _ hb)

private lemma Rect.sub {A B A' B' : Finset (Fin 27)} (h : Rect A B)
    (ha : A' ⊆ A) (hb : B' ⊆ B) : Rect A' B' :=
  fun _ ha' _ hb' => h _ (ha ha') _ (hb hb')

private lemma mem_adj {a : Fin 27} {B A : Finset (Fin 27)} (h : Rect A B) (ha : a ∈ A) :
    B ⊆ nbr a := fun _ hb => mem_nbr.mpr (h a ha _ hb)

private lemma rect_small_left {A B : Finset (Fin 27)} (h : Rect A B) (hb : 1 < B.card) :
    A.card ≤ 1 := by
  obtain ⟨u, hu, v, hv, hne⟩ := Finset.one_lt_card.mp hb
  have hs : A ⊆ nbr u ∩ nbr v := fun _ ha => Finset.mem_inter.mpr
    ⟨mem_adj h.symm hu ha, mem_adj h.symm hv ha⟩
  exact (Finset.card_le_card hs).trans (common_le _ _ hne)

private lemma singleton_of_small {A : Finset (Fin 27)} {c : Fin 27}
    (hc : c ∈ A) (h : A.card ≤ 1) : A = {c} :=
  Finset.eq_singleton_iff_unique_mem.mpr ⟨hc, fun _ hx => Finset.card_le_one.mp h _ hx _ hc⟩

private lemma pair_hit_atoms {C : Circuit} {bit : Bool} {w : ℕ} (p l : Fin 13) :
    hit (pgPairInput p l ++ [bit]) (atoms C bit w) ↔
      pt p ∈ atoms C bit w ∨ ln l ∈ atoms C bit w ∨
        ((26 : Fin 27) ∈ atoms C bit w) := by
  have hpt : (pgPairInput p l ++ [bit]).getD (pt p).val false = true := by
    change (pgPairInput p l ++ [bit]).getD p.val false = true
    rw [getD_append_bit_lt _ _ (by rw [pgPairInput_length]; omega), pgPairInput_getD_pt]
    simp
  have hln : (pgPairInput p l ++ [bit]).getD (ln l).val false = true := by
    change (pgPairInput p l ++ [bit]).getD (toLn l).val false = true
    rw [toLn_val, getD_append_bit_lt _ _ (by rw [pgPairInput_length]; omega), pgPairInput_getD_ln]
    simp
  constructor
  · rintro ⟨i, hi, h⟩
    by_cases hp : i.val < 13
    · have heq := pgPairInput_getD_pt p l ⟨i.val, hp⟩
      rw [← getD_append_bit_lt _ bit (by rw [pgPairInput_length]; omega), h] at heq
      have e : (⟨i.val, hp⟩ : Fin 13) = p := of_decide_eq_true heq.symm
      have ei : i = pt p := Fin.ext (congrArg (fun x : Fin 13 => x.val) e)
      exact Or.inl (ei ▸ hi)
    · by_cases hl : i.val < 26
      · let b : Fin 13 := ⟨i.val - 13, by omega⟩
        have ei : i = ln b := Fin.ext (by change i.val = (toLn b).val; rw [toLn_val]; dsimp [b]; omega)
        have heq := pgPairInput_getD_ln p l b
        have hval : 13 + b.val = i.val := by dsimp [b]; omega
        rw [hval, ← getD_append_bit_lt _ bit (by rw [pgPairInput_length]; omega), h] at heq
        have e : b = l := of_decide_eq_true heq.symm
        exact Or.inr (Or.inl ((ei.trans (congrArg ln e)) ▸ hi))
      · have e : i = (26 : Fin 27) := Fin.ext (by change i.val = 26; omega)
        exact Or.inr (Or.inr (e ▸ hi))
  · rintro (h | h | h)
    · exact ⟨pt p, h, hpt⟩
    · exact ⟨ln l, h, hln⟩
    · refine ⟨26, h, ?_⟩
      change (pgPairInput p l ++ [bit]).getD 26 false = true
      rw [getD_append_bit_last _ _ (pgPairInput_length _ _)]
      exact (Finset.mem_filter.mp h).2.resolve_left (by decide)

private def pairHit (e : Ed) (S : Finset (Fin 27)) : Prop :=
  pt e.1 ∈ S ∨ ln e.2 ∈ S ∨ (26 : Fin 27) ∈ S

private lemma hit_pair {C : Circuit} {bit : Bool} {w : ℕ} {e : Ed} :
    hit (pgPairInput e.1 e.2 ++ [bit]) (atoms C bit w) ↔ pairHit e (atoms C bit w) :=
  pair_hit_atoms e.1 e.2

private lemma rect_pair {A B : Finset (Fin 27)} {e : Ed}
    (h : Rect A B) (ha : pairHit e A) (hb : pairHit e B) :
    (pt e.1 ∈ A ∧ ln e.2 ∈ B) ∨ (ln e.2 ∈ A ∧ pt e.1 ∈ B) := by
  have hno (u : Fin 27) : ¬ near (26 : Fin 27) u := by
    intro h
    obtain ⟨p, l, _, ⟨hp, _⟩ | ⟨hl, _⟩⟩ := near_iff.mp h
    · have hv := congrArg Fin.val hp
      change 26 = p.val at hv
      omega
    · have hv := congrArg Fin.val hl
      change 26 = (toLn l).val at hv
      rw [toLn_val] at hv
      omega
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
  · exact (near_irrefl _ (h _ ha _ hb)).elim
  · exact Or.inl ⟨ha, hb⟩
  · exact (hno _ (near_symm (h _ ha _ hb))).elim
  · exact Or.inr ⟨ha, hb⟩
  · exact (near_irrefl _ (h _ ha _ hb)).elim
  · exact (hno _ (near_symm (h _ ha _ hb))).elim
  · exact (hno _ (h _ ha _ hb)).elim
  · exact (hno _ (h _ ha _ hb)).elim
  · exact (hno _ (h _ ha _ hb)).elim

private lemma pair_split_three {A B Y : Finset (Fin 27)} {e : Ed}
    (hA : (26 : Fin 27) ∉ A) (hB : (26 : Fin 27) ∉ B) (hY : (26 : Fin 27) ∉ Y)
    (ha : pairHit e A) (hb : pairHit e B) (hy : pairHit e Y) :
    (pairHit e (A ∩ B) ∧ pairHit e Y) ∨
      (pairHit e (A ∩ Y) ∧ pairHit e B) ∨ (pairHit e (B ∩ Y) ∧ pairHit e A) := by
  have ha' := ha
  have hb' := hb
  have hy' := hy
  simp only [pairHit, hA, hB, hY, or_false] at ha' hb' hy'
  rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb' <;> rcases hy' with hy' | hy'
  all_goals first
    | exact Or.inl ⟨Or.inl (Finset.mem_inter.mpr ⟨ha', hb'⟩), hy⟩
    | exact Or.inl ⟨Or.inr (Or.inl (Finset.mem_inter.mpr ⟨ha', hb'⟩)), hy⟩
    | exact Or.inr (Or.inl ⟨Or.inl (Finset.mem_inter.mpr ⟨ha', hy'⟩), hb⟩)
    | exact Or.inr (Or.inl ⟨Or.inr (Or.inl (Finset.mem_inter.mpr ⟨ha', hy'⟩)), hb⟩)
    | exact Or.inr (Or.inr ⟨Or.inl (Finset.mem_inter.mpr ⟨hb', hy'⟩), ha⟩)
    | exact Or.inr (Or.inr ⟨Or.inr (Or.inl (Finset.mem_inter.mpr ⟨hb', hy'⟩)), ha⟩)

private def down (u : Fin 27) : Fin 26 := ⟨u.val % 26, Nat.mod_lt _ (by decide)⟩

private lemma down_pt (p : Fin 13) : down (pt p) = toPt p :=
  Fin.ext (Nat.mod_eq_of_lt (toPt p).isLt)

private lemma down_ln (l : Fin 13) : down (ln l) = toLn l :=
  Fin.ext (Nat.mod_eq_of_lt (toLn l).isLt)

private def star (c : Fin 27) (L : Finset (Fin 27)) : Finset Ed :=
  L.image (fun u => mkEdge (down c) (down u))

private lemma star_mono {c : Fin 27} {L M : Finset (Fin 27)} (h : L ⊆ M) :
    star c L ⊆ star c M := Finset.image_subset_image h

private lemma mem_star_pt {e : Ed} {L : Finset (Fin 27)} (h : ln e.2 ∈ L) :
    e ∈ star (pt e.1) L :=
  Finset.mem_image.mpr ⟨ln e.2, h, by simp [down_pt, down_ln, mkEdge_pt_ln]⟩

private lemma mem_star_ln {e : Ed} {L : Finset (Fin 27)} (h : pt e.1 ∈ L) :
    e ∈ star (ln e.2) L :=
  Finset.mem_image.mpr ⟨pt e.1, h, by simp [down_pt, down_ln, mkEdge_ln_pt]⟩

private lemma rect_star {c : Fin 27} {L : Finset (Fin 27)} {e : Ed}
    (h : Rect {c} L) (hc : pairHit e {c}) (hl : pairHit e L) :
    e ∈ star c L := by
  rcases rect_pair h hc hl with ⟨hc', hl'⟩ | ⟨hc', hl'⟩
  · have he := Finset.mem_singleton.mp hc'
    rw [← he]; exact mem_star_pt hl'
  · have he := Finset.mem_singleton.mp hc'
    rw [← he]; exact mem_star_ln hl'

private abbrev Root := Fin 27 × ℕ

private def leaves (C : Circuit) (bit : Bool) (c : Fin 27) (w : ℕ) : Finset (Fin 27) :=
  atoms C bit w ∩ nbr c

private def covered (C : Circuit) (bit : Bool) (R : Finset Root) : Finset Ed :=
  R.biUnion (fun r => star r.1 (leaves C bit r.1 r.2))

private lemma covered_mono {C : Circuit} {bit : Bool} {R S : Finset Root} (h : R ⊆ S) :
    covered C bit R ⊆ covered C bit S := Finset.biUnion_subset_biUnion_of_subset_left _ h

private lemma covered_insert {C : Circuit} {bit : Bool} {r : Root} {R : Finset Root} :
    covered C bit (insert r R) = star r.1 (leaves C bit r.1 r.2) ∪ covered C bit R := by
  ext e
  simp only [covered, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_union]
  constructor
  · rintro ⟨x, rfl | hx, he⟩
    · exact Or.inl he
    · exact Or.inr ⟨x, hx, he⟩
  · rintro (he | ⟨x, hx, he⟩)
    · exact ⟨r, Or.inl rfl, he⟩
    · exact ⟨x, Or.inr hx, he⟩

private lemma covered_single {C : Circuit} {bit : Bool} {r : Root} :
    covered C bit {r} = star r.1 (leaves C bit r.1 r.2) := by
  ext e
  simp [covered]

private lemma covered_empty (C : Circuit) (bit : Bool) :
    covered C bit ∅ = ∅ := by simp [covered]

private lemma covered_card {C : Circuit} {bit : Bool} {R : Finset Root} :
    (covered C bit R).card ≤ 4 * R.card := by
  calc
    _ ≤ ∑ r ∈ R, (star r.1 (leaves C bit r.1 r.2)).card := Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ R, 4 := Finset.sum_le_sum fun r _ =>
      Finset.card_image_le.trans ((Finset.card_le_card Finset.inter_subset_right).trans (nbr_le r.1))
    _ = _ := by simp [Nat.mul_comm]

private lemma leaves_subset {C : Circuit} {bit : Bool} {c : Fin 27} {w : ℕ} {L : Finset (Fin 27)}
    (h1 : L ⊆ atoms C bit w) (h2 : L ⊆ nbr c) : L ⊆ leaves C bit c w :=
  fun _ h => Finset.mem_inter.mpr ⟨h1 h, h2 h⟩

private lemma rect_root {C : Circuit} {bit : Bool} {c : Fin 27} {w : ℕ} {e : Ed}
    {L : Finset (Fin 27)} (hs : L ⊆ atoms C bit w)
    (h : Rect {c} L) (hc : pairHit e {c}) (hl : pairHit e L) :
    e ∈ star c (leaves C bit c w) :=
  star_mono (leaves_subset hs (mem_adj h (Finset.mem_singleton_self c))) (rect_star h hc hl)

private lemma rect_cover {C : Circuit} {bit : Bool} {a b : ℕ} (hr : ReadsBack 27 C)
    (h : Rect (atoms C bit a) (atoms C bit b)) :
    ∃ r : Root, atoms C bit r.2 ⊆ nbr r.1 ∧
      ∀ e : Ed, pairHit e (atoms C bit a) → pairHit e (atoms C bit b) →
        e ∈ star r.1 (leaves C bit r.1 r.2) := by
  by_cases ha : (atoms C bit a).Nonempty
  · by_cases hb : (atoms C bit b).Nonempty
    · obtain ⟨c, hc⟩ := ha
      obtain ⟨d, hd⟩ := hb
      by_cases hs : (atoms C bit a).card ≤ 1
      · have he := singleton_of_small hc hs
        refine ⟨(c, b), mem_adj h hc, fun e hea heb => rect_root (Finset.Subset.refl _) ?_ ?_ heb⟩
        · rwa [he] at h
        · rwa [he] at hea
      · have he := singleton_of_small hd (rect_small_left h.symm (by omega))
        refine ⟨(d, a), mem_adj h.symm hd, fun e hea heb => rect_root (Finset.Subset.refl _) ?_ ?_ hea⟩
        · have h' := h.symm
          rwa [he] at h'
        · rwa [he] at heb
    · refine ⟨(0, 27 + C.gates.length), ?_, ?_⟩
      · intro i hi
        simp [atoms, orIn_ge hr (Nat.le_refl _)] at hi
      · intro e _ he
        rw [Finset.not_nonempty_iff_eq_empty.mp hb] at he
        simp [pairHit] at he
  · refine ⟨(0, 27 + C.gates.length), ?_, ?_⟩
    · intro i hi
      simp [atoms, orIn_ge hr (Nat.le_refl _)] at hi
    · intro e he
      rw [Finset.not_nonempty_iff_eq_empty.mp ha] at he
      simp [pairHit] at he

private def spare (C : Circuit) (bit : Bool) (j : ℕ) : Prop :=
  j < C.gates.length ∧ (gateAt C j).op = GateOp.or ∧
    (atoms C bit (27 + j)).Nonempty ∧
    ((atoms C bit (27 + j)).card ≤ 1 ∨
      ∃ i ∈ atoms C bit (27 + j), ∃ k ∈ atoms C bit (27 + j), near i k)

private lemma spare_of_mixed {C : Circuit} {bit : Bool}
    (hm : Monotone2 C) (hr : ReadsBack 27 C) {w : ℕ} {i k : Fin 27}
    (hi : i ∈ atoms C bit w) (hk : k ∈ atoms C bit w) (hik : near i k) :
    ∃ j, spare C bit j := by
  have hn : ¬ w < 27 := by
    intro hl
    have hh : orIn 27 C w = {⟨w, hl⟩} := orIn_input ⟨w, hl⟩
    have hi' := (Finset.mem_filter.mp hi).1
    have hk' := (Finset.mem_filter.mp hk).1
    rw [hh, Finset.mem_singleton] at hi' hk'
    exact near_irrefl i ((hk'.trans hi'.symm) ▸ hik)
  have hu : w < 27 + C.gates.length := by
    by_contra h
    have hi' := (Finset.mem_filter.mp hi).1
    rw [orIn_ge hr (by omega)] at hi'
    exact Finset.notMem_empty _ hi'
  let j := w - 27
  have he : 27 + j = w := by dsimp [j]; omega
  have hj : j < C.gates.length := by dsimp [j]; omega
  rcases gateOp_and_or hm hj with h | h
  · have hi' := (Finset.mem_filter.mp hi).1
    rw [← he, orIn_and hr hj h] at hi'
    exact (Finset.notMem_empty _ hi').elim
  · rw [← he] at hi hk
    exact ⟨j, hj, h, ⟨i, hi⟩, Or.inr ⟨i, hi, k, hk, hik⟩⟩

private lemma spare_of_singleton_path {C : Circuit} {bit : Bool}
    (hr : ReadsBack 27 C) {w lo : ℕ} {i : Fin 27}
    (hw : OrReaches 27 C w lo) (hlo : (gateAt C lo).op = GateOp.and)
    (h : atoms C bit w = {i}) :
    ∃ j, spare C bit j := by
  obtain ⟨j, hj, rfl, he | ⟨hor, u, hu, hur⟩⟩ := (orReaches_iff hr _ _).mp hw
  · subst lo
    have hn : i ∈ atoms C bit (27 + j) := h ▸ Finset.mem_singleton_self i
    have hn' := (Finset.mem_filter.mp hn).1
    rw [orIn_and hr hj hlo] at hn'
    exact (Finset.notMem_empty _ hn').elim
  · exact ⟨j, hj, hor, by rw [h]; exact Finset.singleton_nonempty _, Or.inl (by rw [h]; simp)⟩

private def PureRoots (C : Circuit) (bit : Bool) (R : Finset Root) : Prop :=
  ∀ r ∈ R, atoms C bit r.2 ⊆ nbr r.1

private def Coherent (C : Circuit) (bit : Bool) (R : Finset Root) : Prop :=
  ∃ c : Fin 27, ∀ r ∈ R, r.1 ≠ c → atoms C bit r.2 ⊆ nbr r.1

private def Limits (C : Circuit) (bit : Bool) (R : Finset Root) : Prop :=
  (covered C bit R).card ≤ 5 ∨
    (PureRoots C bit R ∧ ∃ j, spare C bit j)

private lemma pure_coherent {C : Circuit} {bit : Bool} {R : Finset Root} (h : PureRoots C bit R) :
    Coherent C bit R := ⟨0, fun r hr _ => h r hr⟩

private lemma singleton_coherent (C : Circuit) (bit : Bool) (r : Root) : Coherent C bit {r} := by
  refine ⟨r.1, ?_⟩
  intro x hx hn
  rw [Finset.mem_singleton.mp hx] at hn
  exact (hn rfl).elim

private lemma same_center_small {C : Circuit} {bit : Bool} {c : Fin 27} {R : Finset Root}
    (hc : ∀ r ∈ R, r.1 = c) : (covered C bit R).card ≤ 5 := by
  have hs : covered C bit R ⊆ star c (nbr c) := by
    intro e he
    obtain ⟨r, hr, he⟩ := Finset.mem_biUnion.mp he
    have he' := star_mono Finset.inter_subset_right he
    rwa [hc r hr] at he'
  exact (Finset.card_le_card hs).trans (Finset.card_image_le.trans ((nbr_le c).trans (by decide)))
private def Box (U V : Finset (Fin 27)) (e : Ed) : Prop := pairHit e U ∧ pairHit e V

private def Plan (C : Circuit) (bit : Bool) (k : ℕ) (Q : Ed → Prop) : Prop :=
  ∃ R : Finset Root, R.card ≤ k ∧ Coherent C bit R ∧ Limits C bit R ∧
    ∀ e, Q e → e ∈ covered C bit R

private lemma plan_imp {C : Circuit} {bit : Bool} {k : ℕ} {P Q : Ed → Prop}
    (h : Plan C bit k Q) (hPQ : ∀ e, P e → Q e) : Plan C bit k P := by
  obtain ⟨R, hk, hc, hl, hh⟩ := h
  exact ⟨R, hk, hc, hl, fun e he => hh e (hPQ e he)⟩

private lemma plan_one {C : Circuit} {bit : Bool} {Q : Ed → Prop} {k : ℕ} (hk : 1 ≤ k)
    (r : Root) (h : ∀ e, Q e → e ∈ star r.1 (leaves C bit r.1 r.2)) : Plan C bit k Q := by
  refine ⟨{r}, by simpa, singleton_coherent C bit r, Or.inl ?_, ?_⟩
  · exact (covered_card (R := {r})).trans (by simp)
  · intro e he
    rw [covered_single]
    exact h e he

private lemma plan_none {C : Circuit} {bit : Bool} {Q : Ed → Prop} {k : ℕ}
    (h : ∀ e, ¬ Q e) : Plan C bit k Q := by
  exact ⟨∅, by simp, pure_coherent (by simp [PureRoots]), Or.inl (by simp [covered_empty]),
    fun e he => (h e he).elim⟩

private lemma plan_box {C : Circuit} {bit : Bool} {a b k : ℕ} (hr : ReadsBack 27 C) (hk : 1 ≤ k)
    (h : Rect (atoms C bit a) (atoms C bit b)) :
    Plan C bit k (Box (atoms C bit a) (atoms C bit b)) := by
  obtain ⟨r, _, hr⟩ := rect_cover hr h
  exact plan_one hk r (fun e he => hr e he.1 he.2)

private lemma plan_two {C : Circuit} {bit : Bool} {P : Ed → Prop} (r s : Root)
    (hc : Coherent C bit {r, s}) (hl : Limits C bit {r, s})
    (h : ∀ e, P e → e ∈ star r.1 (leaves C bit r.1 r.2) ∨
      e ∈ star s.1 (leaves C bit s.1 s.2)) : Plan C bit 2 P := by
  refine ⟨{r, s}, (Finset.card_insert_le _ _).trans (by simp), hc, hl, ?_⟩
  intro e he
  rw [covered_insert, covered_single, Finset.mem_union]
  exact h e he

private lemma plan_same_center {C : Circuit} {bit : Bool} {P : Ed → Prop}
    (c : Fin 27) (a b : ℕ)
    (h : ∀ e, P e → e ∈ star c (leaves C bit c a) ∨ e ∈ star c (leaves C bit c b)) :
    Plan C bit 2 P := by
  have hc : ∀ r ∈ ({(c, a), (c, b)} : Finset Root), r.1 = c := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | h'
    · rfl
    · rw [Finset.mem_singleton.mp h']
  exact plan_two (c, a) (c, b) ⟨c, fun r hr hn => (hn (hc r hr)).elim⟩
    (Or.inl (same_center_small hc)) h

private lemma pure_insert {C : Circuit} {bit : Bool} {p q : Root}
    (hp : atoms C bit p.2 ⊆ nbr p.1) (hq : atoms C bit q.2 ⊆ nbr q.1) :
    PureRoots C bit {p, q} := by
  intro r hr
  rcases Finset.mem_insert.mp hr with rfl | hr
  · exact hp
  · rwa [Finset.mem_singleton.mp hr]

private lemma pairHit_empty (e : Ed) : ¬ pairHit e ∅ := by simp [pairHit]

private lemma pairHit_union {e : Ed} {A B : Finset (Fin 27)} :
    pairHit e (A ∪ B) ↔ pairHit e A ∨ pairHit e B := by
  simp only [pairHit, Finset.mem_union]
  tauto

private lemma rect_singleton_right {C : Circuit} {bit : Bool} {U V : Finset (Fin 27)}
    {c : Fin 27} {w : ℕ} {e : Ed} (heq : V = {c}) (h : Rect U V)
    (hs : U ⊆ atoms C bit w) (he : Box U V e) : e ∈ star c (leaves C bit c w) := by
  have h' := h.symm
  rw [heq] at h'
  exact rect_root hs h' (heq ▸ he.2) he.1

private lemma rect_singleton_left {C : Circuit} {bit : Bool} {U V : Finset (Fin 27)}
    {c : Fin 27} {w : ℕ} {e : Ed} (heq : U = {c}) (h : Rect U V)
    (hs : V ⊆ atoms C bit w) (he : Box U V e) : e ∈ star c (leaves C bit c w) :=
  rect_singleton_right heq h.symm hs ⟨he.2, he.1⟩

private lemma shifted_root {C : Circuit} {bit : Bool} {u : Fin 27} (ha : active bit u) :
    atoms C bit u.val = {u} := by
  unfold atoms
  rw [orIn_input]
  ext v
  simp only [Finset.mem_filter, Finset.mem_singleton]
  exact ⟨And.left, fun h => ⟨h, h.symm ▸ ha⟩⟩

private lemma plan_union_product {C : Circuit} {bit : Bool} {x b y : ℕ}
    (h : Rect (atoms C bit x ∪ atoms C bit b) (atoms C bit y)) :
    Plan C bit 2 (Box (atoms C bit x ∪ atoms C bit b) (atoms C bit y)) := by
  by_cases hY : (atoms C bit y).Nonempty
  · obtain ⟨c, hc⟩ := hY
    by_cases hSmall : (atoms C bit y).card ≤ 1
    · have heq := singleton_of_small hc hSmall
      apply plan_same_center c x b
      intro e he
      rcases pairHit_union.mp he.1 with hx | hb
      · exact Or.inl (rect_singleton_right heq (h.sub Finset.subset_union_left (Finset.Subset.refl _))
          (Finset.Subset.refl _) ⟨hx, he.2⟩)
      · exact Or.inr (rect_singleton_right heq (h.sub Finset.subset_union_right (Finset.Subset.refl _))
          (Finset.Subset.refl _) ⟨hb, he.2⟩)
    · by_cases hX : (atoms C bit x ∪ atoms C bit b).Nonempty
      · obtain ⟨u, hu⟩ := hX
        have heq := singleton_of_small hu (rect_small_left h (by omega))
        exact plan_one (by decide) (u, y) (fun _ he =>
          rect_singleton_left heq h (Finset.Subset.refl _) he)
      · exact plan_none (fun e he => pairHit_empty e
          (Finset.not_nonempty_iff_eq_empty.mp hX ▸ he.1))
  · exact plan_none (fun e he => pairHit_empty e
      (Finset.not_nonempty_iff_eq_empty.mp hY ▸ he.2))

private lemma plan_both_products {C : Circuit} {bit : Bool} {lo a b x y : ℕ}
    (hlo : (gateAt C lo).op = GateOp.and) (hr : ReadsBack 27 C)
    (hx : OrReaches 27 C x lo) (hy : OrReaches 27 C y lo)
    (h₁ : Rect (atoms C bit a) (atoms C bit b))
    (h₂ : Rect (atoms C bit x) (atoms C bit y)) :
    Plan C bit 2 (fun e => Box (atoms C bit a) (atoms C bit b) e ∨
      Box (atoms C bit x) (atoms C bit y) e) := by
  by_cases hX : (atoms C bit x).Nonempty
  · by_cases hY : (atoms C bit y).Nonempty
    · obtain ⟨r, hrp, hrc⟩ := rect_cover hr h₁
      obtain ⟨s, hsp, hsc⟩ := rect_cover hr h₂
      have hs : ∃ j, spare C bit j := by
        by_cases h : (atoms C bit x).card ≤ 1
        · obtain ⟨i, hi⟩ := hX
          exact spare_of_singleton_path hr hx hlo (singleton_of_small hi h)
        · obtain ⟨i, hi⟩ := hY
          exact spare_of_singleton_path hr hy hlo
            (singleton_of_small hi (rect_small_left h₂.symm (by omega)))
      exact plan_two r s (pure_coherent (pure_insert hrp hsp)) (Or.inr ⟨pure_insert hrp hsp, hs⟩)
        (fun e h => h.elim (fun h => Or.inl (hrc e h.1 h.2)) (fun h => Or.inr (hsc e h.1 h.2)))
    · apply plan_imp (plan_box hr (by decide : 1 ≤ 2) h₁)
      rintro e (he | he)
      · exact he
      · exact (pairHit_empty e (Finset.not_nonempty_iff_eq_empty.mp hY ▸ he.2)).elim
  · apply plan_imp (plan_box hr (by decide : 1 ≤ 2) h₁)
    rintro e (he | he)
    · exact he
    · exact (pairHit_empty e (Finset.not_nonempty_iff_eq_empty.mp hX ▸ he.1)).elim
private lemma singleton_Y_plan {C : Circuit} {bit : Bool} {a b x y : ℕ} {c : Fin 27}
    (hy : atoms C bit y = {c})
    (hD : Rect (atoms C bit x ∪ (atoms C bit a ∩ atoms C bit b)) (atoms C bit y))
    (hE : Rect (atoms C bit a ∩ atoms C bit y) (atoms C bit b))
    (hF : Rect (atoms C bit b ∩ atoms C bit y) (atoms C bit a)) :
    Plan C bit 2 (fun e =>
      Box (atoms C bit x ∪ (atoms C bit a ∩ atoms C bit b)) (atoms C bit y) e ∨
      Box (atoms C bit a ∩ atoms C bit y) (atoms C bit b) e ∨
      Box (atoms C bit b ∩ atoms C bit y) (atoms C bit a) e) := by
  have hd (e : Ed) (he : Box (atoms C bit x ∪ (atoms C bit a ∩ atoms C bit b)) (atoms C bit y) e) :
      e ∈ star c (leaves C bit c x) ∨ pairHit e (atoms C bit a ∩ atoms C bit b) := by
    rcases pairHit_union.mp he.1 with hx | hab
    · exact Or.inl (rect_singleton_right hy
        (hD.sub Finset.subset_union_left (Finset.Subset.refl _)) (Finset.Subset.refl _) ⟨hx, he.2⟩)
    · exact Or.inr hab
  have hfin : c ∈ atoms C bit y := hy ▸ Finset.mem_singleton_self c
  by_cases ha : c ∈ atoms C bit a
  · have hb : c ∉ atoms C bit b :=
      fun h => near_irrefl _ (hE _ (Finset.mem_inter.mpr ⟨ha, hfin⟩) _ h)
    apply plan_same_center c x b
    rintro e (he | he | he)
    · rcases hd e he with h | h
      · exact Or.inl h
      · exact Or.inr (rect_singleton_right hy
          (hD.sub Finset.subset_union_right (Finset.Subset.refl _)) Finset.inter_subset_right ⟨h, he.2⟩)
    · have heq := singleton_of_small (Finset.mem_inter.mpr ⟨ha, hfin⟩)
          ((Finset.card_le_card (Finset.inter_subset_right : _ ⊆ atoms C bit y)).trans (by simp [hy]))
      exact Or.inr (rect_singleton_left heq hE (Finset.Subset.refl _) he)
    · exfalso
      have hzero : atoms C bit b ∩ atoms C bit y = ∅ := by simp [hy, hb]
      exact pairHit_empty e (hzero ▸ he.1)
  · apply plan_same_center c x a
    rintro e (he | he | he)
    · rcases hd e he with h | h
      · exact Or.inl h
      · exact Or.inr (rect_singleton_right hy
          (hD.sub Finset.subset_union_right (Finset.Subset.refl _)) Finset.inter_subset_left ⟨h, he.2⟩)
    · exfalso
      have hzero : atoms C bit a ∩ atoms C bit y = ∅ := by simp [hy, ha]
      exact pairHit_empty e (hzero ▸ he.1)
    · have hb : c ∈ atoms C bit b := by
        by_contra hn
        have hzero : atoms C bit b ∩ atoms C bit y = ∅ := by simp [hy, hn]
        exact pairHit_empty e (hzero ▸ he.1)
      have heq := singleton_of_small (Finset.mem_inter.mpr ⟨hb, hfin⟩)
          ((Finset.card_le_card (Finset.inter_subset_right : _ ⊆ atoms C bit y)).trans (by simp [hy]))
      exact Or.inr (rect_singleton_left heq hF (Finset.Subset.refl _) he)

private lemma plan_two_intersections {C : Circuit} {bit : Bool} {a b x y : ℕ}
    (hm : Monotone2 C) (hr : ReadsBack 27 C)
    (hD : Rect (atoms C bit x ∪ (atoms C bit a ∩ atoms C bit b)) (atoms C bit y))
    (hE : Rect (atoms C bit a ∩ atoms C bit y) (atoms C bit b))
    (hF : Rect (atoms C bit b ∩ atoms C bit y) (atoms C bit a))
    {p l : Fin 27} (hp : p ∈ atoms C bit a ∩ atoms C bit y)
    (hl : l ∈ atoms C bit b ∩ atoms C bit y) :
    Plan C bit 2 (fun e =>
      Box (atoms C bit x ∪ (atoms C bit a ∩ atoms C bit b)) (atoms C bit y) e ∨
      Box (atoms C bit a ∩ atoms C bit y) (atoms C bit b) e ∨
      Box (atoms C bit b ∩ atoms C bit y) (atoms C bit a) e) := by
  have hp' := Finset.mem_inter.mp hp
  have hl' := Finset.mem_inter.mp hl
  have hpl := hE _ hp _ hl'.1
  have hD0 : atoms C bit x ∪ (atoms C bit a ∩ atoms C bit b) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro q hq
    exact no_triangle (hD _ hq _ hp'.2) (hD _ hq _ hl'.2) hpl
  have h₁ := mem_adj hE hp
  have h₂ := mem_adj hF hl
  have hpr : PureRoots C bit {(p, b), (l, a)} := pure_insert h₁ h₂
  have hrE {u v : ℕ} {s t : Fin 27} (he : Rect (atoms C bit u ∩ atoms C bit y) (atoms C bit v))
      (hs : s ∈ atoms C bit u ∩ atoms C bit y) (ht : t ∈ atoms C bit v)
      (e : Ed) (h : Box (atoms C bit u ∩ atoms C bit y) (atoms C bit v) e) :
      e ∈ star s (leaves C bit s v) ∨ e ∈ star t (leaves C bit t u) := by
    by_cases hcard : (atoms C bit v).card ≤ 1
    · exact Or.inr (rect_singleton_right (singleton_of_small ht hcard) he Finset.inter_subset_left h)
    · exact Or.inl (rect_singleton_left (singleton_of_small hs (rect_small_left he (by omega)))
        he (Finset.Subset.refl _) h)
  apply plan_two (p, b) (l, a) (pure_coherent hpr)
    (Or.inr ⟨hpr, spare_of_mixed hm hr hp'.2 hl'.2 hpl⟩)
  rintro e (he | he | he)
  · exact (pairHit_empty e (hD0 ▸ he.1)).elim
  · exact hrE hE hp hl'.1 e he
  · exact (hrE hF hl hp'.1 e he).symm

private lemma plan_one_intersection {C : Circuit} {bit : Bool} {lo a b x y : ℕ}
    (hm : Monotone2 C) (hr : ReadsBack 27 C) (hlo : (gateAt C lo).op = GateOp.and)
    (hx : OrReaches 27 C x lo)
    (hD : Rect (atoms C bit x ∪ (atoms C bit a ∩ atoms C bit b)) (atoms C bit y))
    (hE : Rect (atoms C bit a ∩ atoms C bit y) (atoms C bit b)) (hy : 1 < (atoms C bit y).card) :
    Plan C bit 2 (fun e =>
      Box (atoms C bit x ∪ (atoms C bit a ∩ atoms C bit b)) (atoms C bit y) e ∨
      Box (atoms C bit a ∩ atoms C bit y) (atoms C bit b) e) := by
  have noneD : ¬(atoms C bit x ∪ (atoms C bit a ∩ atoms C bit b)).Nonempty →
      ∀ e, ¬ Box (atoms C bit x ∪ (atoms C bit a ∩ atoms C bit b)) (atoms C bit y) e :=
    fun h e he => pairHit_empty e (Finset.not_nonempty_iff_eq_empty.mp h ▸ he.1)
  by_cases hE' : (atoms C bit a ∩ atoms C bit y).Nonempty ∧ (atoms C bit b).Nonempty
  · obtain ⟨⟨p, hp⟩, ⟨l, hl⟩⟩ := hE'
    by_cases hD' : (atoms C bit x ∪ (atoms C bit a ∩ atoms C bit b)).Nonempty
    · obtain ⟨q, hq⟩ := hD'
      have heq := singleton_of_small hq (rect_small_left hD hy)
      have hyq := mem_adj hD hq
      have d (e : Ed) (he : Box (atoms C bit x ∪ (atoms C bit a ∩ atoms C bit b)) (atoms C bit y) e) :
          e ∈ star q (leaves C bit q y) :=
        rect_singleton_left heq hD (Finset.Subset.refl _) he
      by_cases hb : (atoms C bit b).card ≤ 1
      · have hB := singleton_of_small hl hb
        by_cases hql : q = l
        · subst l
          exact plan_one (by decide) (q, y) (fun e he => he.elim (d e)
            (rect_singleton_right hB hE Finset.inter_subset_right))
        · have hsub : atoms C bit a ∩ atoms C bit y ⊆ nbr q ∩ nbr l :=
            fun _ hu => Finset.mem_inter.mpr ⟨hyq (Finset.mem_inter.mp hu).2, mem_adj hE.symm hl hu⟩
          have hAp := singleton_of_small hp ((Finset.card_le_card hsub).trans (common_le _ _ hql))
          have hat : atoms C bit p.val = {p} := shifted_root (Finset.mem_filter.mp (Finset.mem_inter.mp hp).1).2
          have hpr : PureRoots C bit {(q, y), (l, p.val)} := pure_insert hyq (by
            rw [hat, ← hAp]
            exact mem_adj hE.symm hl)
          refine plan_two (q, y) (l, p.val) (pure_coherent hpr) (Or.inl ?_) ?_
          · rw [covered_insert, covered_single]
            have h₁ : (star q (leaves C bit q y)).card ≤ 4 :=
              Finset.card_image_le.trans ((Finset.card_le_card Finset.inter_subset_right).trans (nbr_le q))
            have h₂ : (star l (leaves C bit l p.val)).card ≤ 1 := by
              apply Finset.card_image_le.trans
              exact (Finset.card_le_card Finset.inter_subset_left).trans (by simp [hat])
            exact (Finset.card_union_le _ _).trans (Nat.add_le_add h₁ h₂)
          · rintro e (he | he)
            · exact Or.inl (d e he)
            · exact Or.inr (rect_singleton_right hB hE (by rw [hat, hAp]) he)
      · have hAp := singleton_of_small hp (rect_small_left hE (by omega))
        have hpr : PureRoots C bit {(q, y), (p, b)} := pure_insert hyq (mem_adj hE hp)
        have hex : ∃ j, spare C bit j := by
          rcases Finset.mem_union.mp hq with hq | hq
          · have hX : atoms C bit x = {q} := by
              apply singleton_of_small hq
              exact (Finset.card_le_card (Finset.subset_union_left :
                atoms C bit x ⊆ atoms C bit x ∪ (atoms C bit a ∩ atoms C bit b))).trans (by simp [heq])
            exact spare_of_singleton_path hr hx hlo hX
          · exact spare_of_mixed hm hr (Finset.mem_inter.mp hp).1 (Finset.mem_inter.mp hq).1
              (hD _ (Finset.mem_union_right _ hq) _ (Finset.mem_inter.mp hp).2 |> near_symm)
        exact plan_two (q, y) (p, b) (pure_coherent hpr) (Or.inr ⟨hpr, hex⟩) (fun e he =>
          he.elim (fun h => Or.inl (d e h)) (fun h =>
            Or.inr (rect_singleton_left hAp hE (Finset.Subset.refl _) h)))
    · by_cases hb : (atoms C bit b).card ≤ 1
      · exact plan_one (by decide) (l, y) (fun e he => he.elim
          (fun h => (noneD hD' e h).elim)
          (rect_singleton_right (singleton_of_small hl hb) hE Finset.inter_subset_right))
      · exact plan_one (by decide) (p, b) (fun e he => he.elim
          (fun h => (noneD hD' e h).elim)
          (rect_singleton_left (singleton_of_small hp (rect_small_left hE (by omega)))
            hE (Finset.Subset.refl _)))
  · by_cases hD' : (atoms C bit x ∪ (atoms C bit a ∩ atoms C bit b)).Nonempty
    · obtain ⟨q, hq⟩ := hD'
      have heq := singleton_of_small hq (rect_small_left hD hy)
      apply plan_one (by decide) (q, y)
      rintro e (he | he)
      · exact rect_singleton_left heq hD (Finset.Subset.refl _) he
      · exfalso
        apply hE'
        constructor
        · by_contra h
          exact pairHit_empty e (Finset.not_nonempty_iff_eq_empty.mp h ▸ he.1)
        · by_contra h
          exact pairHit_empty e (Finset.not_nonempty_iff_eq_empty.mp h ▸ he.2)
    · apply plan_none
      rintro e (he | he)
      · exact noneD hD' e he
      · apply hE'
        constructor
        · by_contra h
          exact pairHit_empty e (Finset.not_nonempty_iff_eq_empty.mp h ▸ he.1)
        · by_contra h
          exact pairHit_empty e (Finset.not_nonempty_iff_eq_empty.mp h ▸ he.2)
private lemma quad_rect {bit : Bool} {U V : Finset (Fin 27)}
    (hu : ∀ u ∈ U, active bit u) (hv : ∀ v ∈ V, active bit v)
    (h : ∀ Q, isQuad Q → hit (pgQuadInput Q ++ [bit]) U → ¬ hit (pgQuadInput Q ++ [bit]) V) :
    Rect U V := by
  intro u hum v hvm
  by_contra hn
  obtain ⟨Q, hQ, hqu, hqv⟩ := two_vertices_quad (hu _ hum) (hv _ hvm) hn
  exact h Q hQ ⟨u, hum, hqu⟩ ⟨v, hvm, hqv⟩

private lemma active_atoms {C : Circuit} {bit : Bool} {w : ℕ} : ∀ u ∈ atoms C bit w, active bit u :=
  fun _ h => (Finset.mem_filter.mp h).2

private lemma hit_sub {inp : List Bool} {U V : Finset (Fin 27)} (h : U ⊆ V) : hit inp U → hit inp V :=
  fun ⟨i, hi, hv⟩ => ⟨i, h hi, hv⟩

private lemma hit_union {inp : List Bool} {U V : Finset (Fin 27)} :
    hit inp (U ∪ V) ↔ hit inp U ∨ hit inp V := by
  constructor
  · rintro ⟨i, hi, hv⟩
    exact (Finset.mem_union.mp hi).elim (fun h => Or.inl ⟨i, h, hv⟩) (fun h => Or.inr ⟨i, h, hv⟩)
  · exact fun h => h.elim (hit_sub Finset.subset_union_left) (hit_sub Finset.subset_union_right)

private lemma hit_fixed {C : Circuit} {bit : Bool} {w : ℕ} {inp : List Bool}
    (hlen : inp.length = 26) (h : (26 : Fin 27) ∈ atoms C bit w) :
    hit (inp ++ [bit]) (atoms C bit w) := by
  refine ⟨26, h, ?_⟩
  change (inp ++ [bit]).getD 26 false = true
  rw [getD_append_bit_last _ _ hlen]
  exact (Finset.mem_filter.mp h).2.resolve_left (by decide)

private lemma main_one_reach {C : Circuit} {bit : Bool} {lo a b x y : ℕ}
    (hm : Monotone2 C) (hr : ReadsBack 27 C) (hlo : (gateAt C lo).op = GateOp.and)
    (hx : OrReaches 27 C x lo)
    (hs : ∀ Q, isQuad Q → let inp := pgQuadInput Q ++ [bit];
      ¬ ((hit inp (atoms C bit x) ∨ (hit inp (atoms C bit a) ∧ hit inp (atoms C bit b))) ∧
        hit inp (atoms C bit y))) :
    Plan C bit 2 (fun e => (pairHit e (atoms C bit x) ∨
      (pairHit e (atoms C bit a) ∧ pairHit e (atoms C bit b))) ∧ pairHit e (atoms C bit y)) := by
  let A := atoms C bit a
  let B := atoms C bit b
  let X := atoms C bit x
  let Y := atoms C bit y
  let f : Fin 27 := 26
  by_cases hYf : f ∈ Y
  · have hYQ (Q : Finset (Fin 13)) : hit (pgQuadInput Q ++ [bit]) Y :=
      hit_fixed (pgQuadInput_length Q) hYf
    have hX : X = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro u hu
      obtain ⟨Q, hQ, hqu⟩ := atoms_quad hu
      exact hs Q hQ ⟨Or.inl ⟨u, hu, hqu⟩, hYQ Q⟩
    have hab : Rect A B := quad_rect active_atoms active_atoms
      (fun Q hQ ha hb => hs Q hQ ⟨Or.inr ⟨ha, hb⟩, hYQ Q⟩)
    apply plan_imp (plan_box hr (by decide : 1 ≤ 2) hab)
    rintro e ⟨he | he, _⟩
    · exact (pairHit_empty e (hX ▸ he)).elim
    · exact he
  · by_cases hAf : f ∈ A
    · have h : Rect (X ∪ B) Y := by
        apply quad_rect (fun i hi => (Finset.mem_union.mp hi).elim (active_atoms i) (active_atoms i))
          active_atoms
        intro Q hQ hxb hy'
        exact hs Q hQ ⟨(hit_union.mp hxb).imp id (fun hb =>
          ⟨hit_fixed (pgQuadInput_length Q) hAf, hb⟩), hy'⟩
      exact plan_imp (plan_union_product h) (fun e he =>
        ⟨pairHit_union.mpr (he.1.imp id And.right), he.2⟩)
    · by_cases hBf : f ∈ B
      · have h : Rect (X ∪ A) Y := by
          apply quad_rect (fun i hi => (Finset.mem_union.mp hi).elim (active_atoms i) (active_atoms i))
            active_atoms
          intro Q hQ hxa hy'
          exact hs Q hQ ⟨(hit_union.mp hxa).imp id (fun ha =>
            ⟨ha, hit_fixed (pgQuadInput_length Q) hBf⟩), hy'⟩
        exact plan_imp (plan_union_product h) (fun e he =>
          ⟨pairHit_union.mpr (he.1.imp id And.left), he.2⟩)
      · have hD : Rect (X ∪ (A ∩ B)) Y := by
          apply quad_rect
            (fun i hi => (Finset.mem_union.mp hi).elim (active_atoms i)
              (fun hi => active_atoms i (Finset.mem_inter.mp hi).1))
            active_atoms
          intro Q hQ hxy hy'
          exact hs Q hQ ⟨(hit_union.mp hxy).imp id (fun h =>
            ⟨hit_sub Finset.inter_subset_left h, hit_sub Finset.inter_subset_right h⟩), hy'⟩
        have hE : Rect (A ∩ Y) B := by
          apply quad_rect (fun i hi => active_atoms i (Finset.mem_inter.mp hi).1) active_atoms
          intro Q hQ hay hb
          exact hs Q hQ ⟨Or.inr ⟨hit_sub Finset.inter_subset_left hay, hb⟩, hit_sub Finset.inter_subset_right hay⟩
        have hF : Rect (B ∩ Y) A := by
          apply quad_rect (fun i hi => active_atoms i (Finset.mem_inter.mp hi).1) active_atoms
          intro Q hQ hby ha
          exact hs Q hQ ⟨Or.inr ⟨ha, hit_sub Finset.inter_subset_left hby⟩, hit_sub Finset.inter_subset_right hby⟩
        have hpart (e : Ed) (he : (pairHit e X ∨ (pairHit e A ∧ pairHit e B)) ∧ pairHit e Y) :
            Box (X ∪ (A ∩ B)) Y e ∨ Box (A ∩ Y) B e ∨ Box (B ∩ Y) A e := by
          rcases he with ⟨hx' | ⟨ha, hb⟩, hy'⟩
          · exact Or.inl ⟨pairHit_union.mpr (Or.inl hx'), hy'⟩
          · rcases pair_split_three hAf hBf hYf ha hb hy' with h | h | h
            · exact Or.inl ⟨pairHit_union.mpr (Or.inr h.1), h.2⟩
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
        apply plan_imp ?_ hpart
        by_cases hYn : Y.Nonempty
        · by_cases hy : Y.card ≤ 1
          · obtain ⟨c, hc⟩ := hYn
            exact singleton_Y_plan (singleton_of_small hc hy) hD hE hF
          · have hy' : 1 < (atoms C bit y).card := Nat.lt_of_not_ge hy
            by_cases hE' : (A ∩ Y).Nonempty
            · by_cases hF' : (B ∩ Y).Nonempty
              · exact plan_two_intersections hm hr hD hE hF hE'.choose_spec hF'.choose_spec
              · refine plan_imp (plan_one_intersection hm hr hlo hx hD hE hy') ?_
                rintro e (h | h | h)
                · exact Or.inl h
                · exact Or.inr h
                · exact (pairHit_empty e (Finset.not_nonempty_iff_eq_empty.mp hF' ▸ h.1)).elim
            · have hD' : Rect (X ∪ (B ∩ A)) Y := by simpa [Finset.inter_comm] using hD
              refine plan_imp (plan_one_intersection hm hr hlo hx hD' hF hy') ?_
              rintro e (h | h | h)
              · simpa [Finset.inter_comm] using (Or.inl h : Box (X ∪ (A ∩ B)) Y e ∨ Box (B ∩ Y) A e)
              · exact (pairHit_empty e (Finset.not_nonempty_iff_eq_empty.mp hE' ▸ h.1)).elim
              · exact Or.inr h
        · apply plan_none
          have he := Finset.not_nonempty_iff_eq_empty.mp hYn
          rintro e (h | h | h)
          · exact pairHit_empty e (he ▸ h.2)
          · exact pairHit_empty e (by simpa [he] using h.1)
          · exact pairHit_empty e (by simpa [he] using h.1)

private lemma unique_and_cone {C : Circuit} (h : andPairs 27 C = 1) :
    ∃ lo hi : ℕ, (gateAt C lo).op = GateOp.and ∧ (gateAt C hi).op = GateOp.and ∧
      InCone 27 C lo hi ∧
      ∀ i j, (gateAt C i).op = GateOp.and → (gateAt C j).op = GateOp.and →
        InCone 27 C i j → i = lo ∧ j = hi := by
  let _ : DecidableEq GateOp := gateOpDecEq
  unfold andPairs at h
  obtain ⟨⟨lo, hi⟩, he⟩ := Finset.card_eq_one.mp h
  have hm : (lo, hi) ∈ ((Finset.range C.gates.length ×ˢ Finset.range C.gates.length).filter
      fun (p : ℕ × ℕ) => (gateAt C p.1).op = GateOp.and ∧ (gateAt C p.2).op = GateOp.and ∧ InCone 27 C p.1 p.2) := by
    rw [he]
    exact Finset.mem_singleton_self _
  have hf := (Finset.mem_filter.mp hm).2
  refine ⟨lo, hi, hf.1, hf.2.1, hf.2.2, ?_⟩
  intro i j hi' hj' hcone
  have hm' : (i, j) ∈ ((Finset.range C.gates.length ×ˢ Finset.range C.gates.length).filter
      fun (p : ℕ × ℕ) => (gateAt C p.1).op = GateOp.and ∧ (gateAt C p.2).op = GateOp.and ∧ InCone 27 C p.1 p.2) :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (lt_gates_of_and hi'), Finset.mem_range.mpr (lt_gates_of_and hj')⟩, hi', hj', hcone⟩
  rw [he, Finset.mem_singleton, Prod.mk.injEq] at hm'
  exact hm'

private lemma eval_Pure {C : Circuit} {bit : Bool} {lo hi g w : ℕ}
    (hm : Monotone2 C) (hr : ReadsBack 27 C)
    (hu : ∀ i j, (gateAt C i).op = GateOp.and → (gateAt C j).op = GateOp.and →
      InCone 27 C i j → i = lo ∧ j = hi)
    (hg : (gateAt C g).op = GateOp.and) (hw : w ∈ (gateAt C g).inputs) (hne : g ≠ hi)
    {inp : List Bool} (hl : inp.length = 26) :
    evalWire C (inp ++ [bit]) w ↔ hit (inp ++ [bit]) (atoms C bit w) := by
  rw [wire_hit_or_and hm hr hl]
  exact or_iff_left_of_imp (fun ⟨j, hj, hjr, _⟩ =>
    (hne (hu j g hj hg (inCone_of_input_orReaches hr (lt_gates_of_and hg) hw hjr)).2).elim)

private lemma eval_Mixed {C : Circuit} {bit : Bool} {lo hi w : ℕ}
    (hm : Monotone2 C) (hr : ReadsBack 27 C)
    (hu : ∀ i j, (gateAt C i).op = GateOp.and → (gateAt C j).op = GateOp.and →
      InCone 27 C i j → i = lo ∧ j = hi)
    (hlo : (gateAt C lo).op = GateOp.and)
    (hhi : (gateAt C hi).op = GateOp.and) (hw : w ∈ (gateAt C hi).inputs)
    {inp : List Bool} (hl : inp.length = 26) :
    evalWire C (inp ++ [bit]) w ↔ hit (inp ++ [bit]) (atoms C bit w) ∨
      (OrReaches 27 C w lo ∧ evalWire C (inp ++ [bit]) (27 + lo)) := by
  rw [wire_hit_or_and hm hr hl]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨j, hj, hjr, h⟩
    have he := (hu j hi hj hhi (inCone_of_input_orReaches hr (lt_gates_of_and hhi) hw hjr)).1
    subst j
    exact ⟨hjr, h⟩
  · exact fun ⟨h, he⟩ => ⟨lo, hlo, h, he⟩
private lemma ordinary_root {C : Circuit} {bit : Bool} {lo hi g : ℕ}
    (hm : Monotone2 C) (hr : ReadsBack 27 C)
    (hu : ∀ i j, (gateAt C i).op = GateOp.and → (gateAt C j).op = GateOp.and →
      InCone 27 C i j → i = lo ∧ j = hi)
    (hg : (gateAt C g).op = GateOp.and) (hne : g ≠ hi)
    (hs : ∀ Q, isQuad Q → ¬ evalWire C (pgQuadInput Q ++ [bit]) (27 + g)) :
    ∃ r : Root, atoms C bit r.2 ⊆ nbr r.1 ∧ ∀ e : Ed,
      evalWire C (pgPairInput e.1 e.2 ++ [bit]) (27 + g) → e ∈ star r.1 (leaves C bit r.1 r.2) := by
  rcases inputs_two hm hg with hz | ⟨a, b, ha, hb, hab⟩
  · exfalso
    apply hs (baseQuad 0) (baseQuad_isQuad 0)
    apply (and_eval_all hr hg (append_bit_length _ _ (pgQuadInput_length _))).mpr
    simp [hz]
  · have hcalc (s : List Bool) (hs : s.length = 26) :
        evalWire C (s ++ [bit]) (27 + g) ↔
          hit (s ++ [bit]) (atoms C bit a) ∧ hit (s ++ [bit]) (atoms C bit b) := by
        rw [and_eval_all hr hg (append_bit_length _ _ hs), hab,
          eval_Pure hm hr hu hg ha hne hs, eval_Pure hm hr hu hg hb hne hs]
    have hrect : Rect (atoms C bit a) (atoms C bit b) :=
      quad_rect active_atoms active_atoms (fun Q hQ h₁ h₂ =>
        hs Q hQ ((hcalc _ (pgQuadInput_length Q)).mpr ⟨h₁, h₂⟩))
    obtain ⟨r, hp, hc⟩ := rect_cover hr hrect
    refine ⟨r, hp, fun e he => ?_⟩
    have h := (hcalc _ (pgPairInput_length e.1 e.2)).mp he
    exact hc e (hit_pair.mp h.1) (hit_pair.mp h.2)

private lemma exception_plan {C : Circuit} {bit : Bool} {lo hi : ℕ}
    (hm : Monotone2 C) (hr : ReadsBack 27 C)
    (hu : ∀ i j, (gateAt C i).op = GateOp.and → (gateAt C j).op = GateOp.and →
      InCone 27 C i j → i = lo ∧ j = hi)
    (hlo : (gateAt C lo).op = GateOp.and) (hhi : (gateAt C hi).op = GateOp.and)
    (hne : lo ≠ hi)
    (hs : ∀ Q, isQuad Q → ¬ evalWire C (pgQuadInput Q ++ [bit]) (27 + hi)) :
    let exposed := OrReaches 27 C C.output lo
    Plan C bit (if exposed then 1 else 2) (fun e =>
      let inp := pgPairInput e.1 e.2 ++ [bit]
      evalWire C inp (27 + hi) ∧ (exposed → ¬ evalWire C inp (27 + lo))) := by
  classical
  dsimp only
  rcases inputs_two hm hhi with hz | ⟨x, y, hx, hy, hxy⟩
  · exfalso
    apply hs (baseQuad 0) (baseQuad_isQuad 0)
    apply (and_eval_all hr hhi (append_bit_length _ _ (pgQuadInput_length _))).mpr
    simp [hz]
  · have hcalc (s : List Bool) (hlen : s.length = 26) :
        let inp := s ++ [bit]
        evalWire C inp (27 + hi) ↔
          (hit inp (atoms C bit x) ∨ (OrReaches 27 C x lo ∧ evalWire C inp (27 + lo))) ∧
          (hit inp (atoms C bit y) ∨ (OrReaches 27 C y lo ∧ evalWire C inp (27 + lo))) := by
        dsimp only
        rw [and_eval_all hr hhi (append_bit_length _ _ hlen), hxy, eval_Mixed hm hr hu hlo hhi hx hlen,
          eval_Mixed hm hr hu hlo hhi hy hlen]
    have hrect : Rect (atoms C bit x) (atoms C bit y) :=
      quad_rect active_atoms active_atoms (fun Q hQ h₁ h₂ =>
        hs Q hQ ((hcalc _ (pgQuadInput_length Q)).mpr ⟨Or.inl h₁, Or.inl h₂⟩))
    by_cases he : OrReaches 27 C C.output lo
    · rw [ite_eq_left he]
      refine plan_imp (plan_box hr (by decide : 1 ≤ 1) hrect) ?_
      intro e h
      have hs' := (hcalc _ (pgPairInput_length e.1 e.2)).mp h.1
      exact ⟨hit_pair.mp (hs'.1.resolve_right (fun h' => h.2 he h'.2)),
        hit_pair.mp (hs'.2.resolve_right (fun h' => h.2 he h'.2))⟩
    · rw [ite_eq_right he]
      have hStep (u v : ℕ) (hu' : OrReaches 27 C u lo) (_hv' : ¬ OrReaches 27 C v lo)
          (hUV : ∀ s : List Bool, s.length = 26 →
            let inp := s ++ [bit];
            evalWire C inp (27 + hi) ↔ (hit inp (atoms C bit u) ∨ evalWire C inp (27 + lo)) ∧
              hit inp (atoms C bit v)) :
          Plan C bit 2 (fun e => let inp := pgPairInput e.1 e.2 ++ [bit];
            evalWire C inp (27 + hi) ∧ (OrReaches 27 C C.output lo → ¬ evalWire C inp (27 + lo))) := by
        rcases inputs_two hm hlo with hz | ⟨a, b, ha, hb, hab⟩
        · have hconst (s : List Bool) (hlen : s.length = 26) : evalWire C (s ++ [bit]) (27 + lo) := by
            apply (and_eval_all hr hlo (append_bit_length _ _ hlen)).mpr
            simp [hz]
          apply plan_none
          intro e h
          obtain ⟨i, him, _⟩ := ((hUV _ (pgPairInput_length e.1 e.2)).mp h.1).2
          obtain ⟨Q, hQ, hqi⟩ := atoms_quad him
          exact hs Q hQ ((hUV _ (pgQuadInput_length Q)).mpr ⟨Or.inr (hconst _ (pgQuadInput_length Q)),
            i, him, hqi⟩)
        · have hlow (s : List Bool) (hlen : s.length = 26) :
              evalWire C (s ++ [bit]) (27 + lo) ↔
                hit (s ++ [bit]) (atoms C bit a) ∧ hit (s ++ [bit]) (atoms C bit b) := by
              rw [and_eval_all hr hlo (append_bit_length _ _ hlen), hab, eval_Pure hm hr hu hlo ha hne hlen,
                eval_Pure hm hr hu hlo hb hne hlen]
          refine plan_imp (main_one_reach (a := a) (b := b) (y := v) hm hr hlo hu' ?_) ?_
          · intro Q hQ
            dsimp only
            intro hq
            exact hs Q hQ ((hUV _ (pgQuadInput_length Q)).mpr
              ⟨hq.1.imp id (hlow _ (pgQuadInput_length Q)).mpr, hq.2⟩)
          · intro e h
            have hp := (hUV _ (pgPairInput_length e.1 e.2)).mp h.1
            exact ⟨hp.1.imp hit_pair.mp (fun ht =>
              let h' := (hlow _ (pgPairInput_length e.1 e.2)).mp ht
              ⟨hit_pair.mp h'.1, hit_pair.mp h'.2⟩), hit_pair.mp hp.2⟩
      by_cases hx' : OrReaches 27 C x lo
      · by_cases hy' : OrReaches 27 C y lo
        · rcases inputs_two hm hlo with hz | ⟨a, b, ha, hb, hab⟩
          · exfalso
            let Q := baseQuad 0
            have hf : evalWire C (pgQuadInput Q ++ [bit]) (27 + lo) := by
              apply (and_eval_all hr hlo (append_bit_length _ _ (pgQuadInput_length Q))).mpr
              simp [hz]
            exact hs Q (baseQuad_isQuad 0) ((hcalc _ (pgQuadInput_length Q)).mpr
              ⟨Or.inr ⟨hx', hf⟩, Or.inr ⟨hy', hf⟩⟩)
          · have hlow (s : List Bool) (hlen : s.length = 26) :
                evalWire C (s ++ [bit]) (27 + lo) ↔
                  hit (s ++ [bit]) (atoms C bit a) ∧ hit (s ++ [bit]) (atoms C bit b) := by
                rw [and_eval_all hr hlo (append_bit_length _ _ hlen), hab, eval_Pure hm hr hu hlo ha hne hlen,
                  eval_Pure hm hr hu hlo hb hne hlen]
            have habr : Rect (atoms C bit a) (atoms C bit b) := by
              apply quad_rect active_atoms active_atoms
              intro Q hQ ha' hb'
              have ht := (hlow _ (pgQuadInput_length Q)).mpr ⟨ha', hb'⟩
              exact hs Q hQ ((hcalc _ (pgQuadInput_length Q)).mpr ⟨Or.inr ⟨hx', ht⟩, Or.inr ⟨hy', ht⟩⟩)
            refine plan_imp (plan_both_products hlo hr hx' hy' habr hrect) ?_
            intro e ht
            have h := (hcalc _ (pgPairInput_length e.1 e.2)).mp ht.1
            by_cases hl : evalWire C (pgPairInput e.1 e.2 ++ [bit]) (27 + lo)
            · have hs' := (hlow _ (pgPairInput_length e.1 e.2)).mp hl
              exact Or.inl ⟨hit_pair.mp hs'.1, hit_pair.mp hs'.2⟩
            · exact Or.inr ⟨hit_pair.mp (h.1.resolve_right (fun h' => hl h'.2)),
                hit_pair.mp (h.2.resolve_right (fun h' => hl h'.2))⟩
        · apply hStep x y hx' hy'
          intro s hlen
          simpa only [hx', hy', true_and, false_and, or_false] using hcalc s hlen
      · by_cases hy' : OrReaches 27 C y lo
        · apply hStep y x hy' hx'
          intro s hlen
          simpa only [hx', hy', true_and, false_and, or_false, and_comm] using hcalc s hlen
        · refine plan_imp (plan_box hr (by decide : 1 ≤ 2) hrect) ?_
          intro e h
          have hs' := (hcalc _ (pgPairInput_length e.1 e.2)).mp h.1
          exact ⟨hit_pair.mp (hs'.1.resolve_right (fun h' => hx' h'.1)),
            hit_pair.mp (hs'.2.resolve_right (fun h' => hy' h'.1))⟩
private lemma leaves_or {C : Circuit} {bit : Bool} {c : Fin 27} (hr : ReadsBack 27 C)
    {j : ℕ} (hj : j < C.gates.length) (hop : (gateAt C j).op = GateOp.or) (u : Fin 27) :
    u ∈ leaves C bit c (27 + j) ↔ ∃ w ∈ (gateAt C j).inputs, u ∈ leaves C bit c w := by
  simp only [leaves, Finset.mem_inter, atoms_or hr hj hop]
  constructor
  · rintro ⟨⟨w, hw, hu⟩, hn⟩
    exact ⟨w, hw, hu, hn⟩
  · rintro ⟨w, hw, hu, hn⟩
    exact ⟨⟨w, hw, hu⟩, hn⟩

private lemma leaves_reach {C : Circuit} {bit : Bool} {c : Fin 27} (hr : ReadsBack 27 C)
    {w j : ℕ} (h : OrReaches 27 C w j) : leaves C bit c (27 + j) ⊆ leaves C bit c w :=
by
  intro i hi
  obtain ⟨ha, hb⟩ := Finset.mem_inter.mp hi
  exact Finset.mem_inter.mpr ⟨atoms_reach hr h ha, hb⟩

private lemma leaves_ge {C : Circuit} {bit : Bool} {c : Fin 27} (hr : ReadsBack 27 C)
    {w : ℕ} (h : 27 + C.gates.length ≤ w) : leaves C bit c w = ∅ := by
  simp [leaves, atoms, orIn_ge hr h]

private lemma leaves_and {C : Circuit} {bit : Bool} {c : Fin 27} (hr : ReadsBack 27 C)
    {j : ℕ} (hj : j < C.gates.length) (hop : (gateAt C j).op = GateOp.and) :
    leaves C bit c (27 + j) = ∅ := by
  simp [leaves, atoms, orIn_and hr hj hop]

private lemma leaves_card_le_one {C : Circuit} {bit : Bool} {c : Fin 27} {w : ℕ} (hw : w < 27) :
    (leaves C bit c w).card ≤ 1 := by
  have h : orIn 27 C w = {⟨w, hw⟩} := orIn_input ⟨w, hw⟩
  have hs : leaves C bit c w ⊆ orIn 27 C w :=
    fun _ h => (Finset.mem_filter.mp (Finset.mem_inter.mp h).1).1
  exact (Finset.card_le_card hs).trans (by simp [h])
open Classical in
private noncomputable def bigOrReach (C : Circuit) (bit : Bool) (c : Fin 27) (W : Finset ℕ) : Finset ℕ :=
  (Finset.range C.gates.length).filter fun g =>
    (gateAt C g).op = GateOp.or ∧ 2 ≤ (leaves C bit c (27 + g)).card ∧ ∃ w ∈ W, OrReaches 27 C w g

private lemma leaf_count_bound {C : Circuit} {bit : Bool} {c : Fin 27} (hMono : Monotone2 C) (hRB : ReadsBack 27 C) :
    ∀ k : ℕ, ∀ W : Finset ℕ, (bigOrReach C bit c W).card = k →
      (W.biUnion (leaves C bit c)).card ≤ W.card + k := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro W hk
    by_cases hne : (bigOrReach C bit c W).Nonempty
    · set M := bigOrReach C bit c W
      set m := M.max' hne
      have hmM : m ∈ M := Finset.max'_mem M hne
      have hm_props : m < C.gates.length ∧ (gateAt C m).op = GateOp.or ∧
          2 ≤ (leaves C bit c (27 + m)).card ∧ ∃ w ∈ W, OrReaches 27 C w m := by
        simpa [M, bigOrReach, Finset.mem_filter, Finset.mem_range] using hmM
      have hmax_unique : ∀ w ∈ W, OrReaches 27 C w m → w = 27 + m := by
        intro w hw hwm
        have hle := orReaches_le hRB w m hwm
        rw [orReaches_iff hRB] at hwm
        rcases hwm with ⟨j, hj, rfl, hcase⟩
        by_contra hne_w
        have hmj : m ≠ j := fun h => hne_w (by omega)
        rcases hcase with hEq | ⟨hjop, u, hu, hug⟩
        · exact hmj hEq
        · have hjM : j ∈ M := by
            simp only [M, bigOrReach, Finset.mem_filter, Finset.mem_range]
            refine ⟨hj, hjop, ?_, 27 + j, hw, orReaches_self hRB hj⟩
            have hsub : leaves C bit c (27 + m) ⊆ leaves C bit c (27 + j) :=
              leaves_reach hRB
                ((orReaches_iff hRB (27 + j) m).mpr ⟨j, hj, rfl, Or.inr ⟨hjop, u, hu, hug⟩⟩)
            exact le_trans hm_props.2.2.1 (Finset.card_le_card hsub)
          have hjle : j ≤ m := Finset.le_max' M j hjM
          omega
      have hnmW : 27 + m ∈ W := by
        rcases hm_props.2.2.2 with ⟨w, hw, hwm⟩
        rwa [hmax_unique w hw hwm] at hw
      set W' : Finset ℕ := (gateAt C m).inputs.toFinset ∪ (W.erase (27 + m))
      have hbi : W.biUnion (leaves C bit c) ⊆ W'.biUnion (leaves C bit c) := by
        intro u hu
        rw [Finset.mem_biUnion] at hu ⊢
        rcases hu with ⟨w, hw, huw⟩
        by_cases hwm : w = 27 + m
        · subst hwm
          rcases (leaves_or hRB hm_props.1 hm_props.2.1 u).mp huw with ⟨v, hv, huv⟩
          exact ⟨v, Finset.mem_union_left _ (List.mem_toFinset.mpr hv), huv⟩
        · exact ⟨w, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hwm, hw⟩), huw⟩
      have hW'card : W'.card ≤ W.card + 1 := by
        have h1 : W'.card ≤ (gateAt C m).inputs.toFinset.card + (W.erase (27 + m)).card :=
          Finset.card_union_le _ _
        have h2 : (gateAt C m).inputs.toFinset.card ≤ (gateAt C m).inputs.length :=
          List.toFinset_card_le _
        have h3 : (gateAt C m).inputs.length ≤ 2 := gate_inputs_len_le hMono hm_props.1
        have h4 : (W.erase (27 + m)).card + 1 = W.card := Finset.card_erase_add_one hnmW
        omega
      have hM'sub : bigOrReach C bit c W' ⊆ M.erase m := by
        intro g hg
        simp only [bigOrReach, Finset.mem_filter, Finset.mem_range] at hg
        rcases hg with ⟨hglt, hgop, hgcard, w', hw', hw'g⟩
        rw [Finset.mem_erase]
        have hgM : g ∈ M := by
          simp only [M, bigOrReach, Finset.mem_filter, Finset.mem_range]
          refine ⟨hglt, hgop, hgcard, ?_⟩
          rw [Finset.mem_union] at hw'
          rcases hw' with hmem | herase
          · rw [List.mem_toFinset] at hmem
            exact ⟨27 + m, hnmW,
              (orReaches_iff hRB (27 + m) g).mpr ⟨m, hm_props.1, rfl, Or.inr ⟨hm_props.2.1, w', hmem, hw'g⟩⟩⟩
          · exact ⟨w', (Finset.mem_erase.mp herase).2, hw'g⟩
        refine ⟨?_, hgM⟩
        intro hgm
        subst hgm
        rw [Finset.mem_union] at hw'
        rcases hw' with hmem | herase
        · rw [List.mem_toFinset] at hmem
          have hle := (orReaches_le hRB _ _ hw'g).1
          have hlt := hRB m hm_props.1 w' hmem
          omega
        · rcases Finset.mem_erase.mp herase with ⟨hne', hw'W⟩
          exact hne' (hmax_unique w' hw'W hw'g)
      have hM'card_le : (bigOrReach C bit c W').card ≤ (M.erase m).card :=
        Finset.card_le_card hM'sub
      have hMerase : (M.erase m).card + 1 = k := by
        rw [Finset.card_erase_add_one hmM, hk]
      have hM'lt : (bigOrReach C bit c W').card < k := by omega
      have hrec := ih _ hM'lt W' rfl
      have hbi_card : (W.biUnion (leaves C bit c)).card ≤ (W'.biUnion (leaves C bit c)).card :=
        Finset.card_le_card hbi
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hle1 : ∀ w ∈ W, (leaves C bit c w).card ≤ 1 := by
        intro w hw
        by_contra hgt
        push Not at hgt
        have hge2 : 2 ≤ (leaves C bit c w).card := hgt
        by_cases hlt : w < 27
        · have hle := leaves_card_le_one (C := C) (bit := bit) (c := c) (w := w) hlt
          omega
        · by_cases hge : 27 + C.gates.length ≤ w
          · rw [leaves_ge hRB hge, Finset.card_empty] at hge2
            omega
          · set j := w - 27
            have hwEq : w = 27 + j := by omega
            have hj : j < C.gates.length := by omega
            rw [hwEq] at hge2 hw
            rcases gateOp_and_or hMono hj with hop | hop
            · rw [leaves_and hRB hj hop, Finset.card_empty] at hge2
              omega
            · have hjM : j ∈ bigOrReach C bit c W := by
                simp only [bigOrReach, Finset.mem_filter, Finset.mem_range]
                exact ⟨hj, hop, hge2, 27 + j, hw, orReaches_self hRB hj⟩
              rw [hne] at hjM
              simp at hjM
      have hbi : (W.biUnion (leaves C bit c)).card ≤ ∑ w ∈ W, (leaves C bit c w).card :=
        Finset.card_biUnion_le
      have hsum : ∑ w ∈ W, (leaves C bit c w).card ≤ ∑ _w ∈ W, 1 :=
        Finset.sum_le_sum hle1
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum
      omega
open Classical in
private noncomputable def topOr (C : Circuit) : Finset ℕ :=
  (Finset.range C.gates.length).filter fun j =>
    (gateAt C j).op = GateOp.or ∧ OrReaches 27 C C.output j

private lemma top_empty {C : Circuit} {bit : Bool} (hr : ReadsBack 27 C)
    (hs : ∀ Q, isQuad Q → ¬ evalWire C (pgQuadInput Q ++ [bit]) C.output)
    {j : ℕ} (hj : j ∈ topOr C) : atoms C bit (27 + j) = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  have hreach := (Finset.mem_filter.mp hj).2.2
  obtain ⟨Q, hQ, hqi⟩ := atoms_quad hi
  have hi' := (Finset.mem_filter.mp (atoms_reach hr hreach hi)).1
  exact hs Q hQ (wires_true_of_mem_orIn hr _ (append_bit_length _ _ (pgQuadInput_length Q)) hi' hqi)

private lemma top_count {C : Circuit} (hm : Monotone2 C) (hr : ReadsBack 27 C)
    (T : Finset ℕ) (hT : ∀ j ∈ T, (gateAt C j).op = GateOp.and ∧ OrReaches 27 C C.output j) :
    T.card ≤ (topOr C).card + 1 := by
  classical
  have hd : Disjoint T (topOr C) := by
    rw [Finset.disjoint_left]
    intro j hj hj'
    have ht := (Finset.mem_filter.mp hj').2.1
    rw [(hT j hj).1] at ht
    cases ht
  let U : Finset ℕ := (T ∪ topOr C).image (fun j => 27 + j)
  let V : Finset ℕ := U.erase C.output
  have hu : U.card = T.card + (topOr C).card := by
    rw [Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_union_of_disjoint hd]
  have hv : U.card ≤ V.card + 1 := by
    by_cases hmem : C.output ∈ U
    · exact (Finset.card_erase_add_one hmem).ge
    · simp [V, Finset.erase_eq_of_notMem hmem]
  have hsub : V ⊆ (topOr C).biUnion (fun j => (gateAt C j).inputs.toFinset) := by
    intro w hw
    obtain ⟨hneq, hw⟩ := Finset.mem_erase.mp hw
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
    have hreach : OrReaches 27 C C.output j :=
      (Finset.mem_union.mp hj).elim (fun h => (hT j h).2) (fun h => (Finset.mem_filter.mp h).2.2)
    rcases orReaches_parent hr C.output j hreach with h | ⟨k, hk, hko, hkr, hkm⟩
    · exact (hneq h.symm).elim
    · exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hko, hkr⟩,
        List.mem_toFinset.mpr hkm⟩
  have hv' : V.card ≤ 2 * (topOr C).card := by
    calc
      _ ≤ ((topOr C).biUnion (fun j => (gateAt C j).inputs.toFinset)).card := Finset.card_le_card hsub
      _ ≤ ∑ j ∈ topOr C, (gateAt C j).inputs.toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ j ∈ topOr C, 2 := Finset.sum_le_sum (fun j hj =>
        (List.toFinset_card_le _).trans (gate_inputs_len_le hm (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)))
      _ = _ := by simp [Nat.mul_comm]
  omega

open Classical in
private noncomputable def rootOr (C : Circuit) (bit : Bool) (R : Finset Root) : Finset ℕ :=
  (Finset.univ : Finset (Fin 27)).biUnion fun c =>
    bigOrReach C bit c ((R.filter fun r => r.1 = c).image Prod.snd)

private lemma cover_cost {C : Circuit} {bit : Bool} (hm : Monotone2 C) (hr : ReadsBack 27 C)
    (R : Finset Root) (hcoh : Coherent C bit R) :
    (covered C bit R).card ≤ R.card + (rootOr C bit R).card := by
  classical
  let K := fun c : Fin 27 => R.filter (fun r => r.1 = c)
  let W := fun c => (K c).image Prod.snd
  let L := fun c => (W c).biUnion (leaves C bit c)
  let M := fun c => bigOrReach C bit c (W c)
  have he : covered C bit R ⊆ (Finset.univ : Finset (Fin 27)).biUnion (fun c => star c (L c)) := by
    intro e he
    obtain ⟨⟨c, w⟩, hr, he⟩ := Finset.mem_biUnion.mp he
    apply Finset.mem_biUnion.mpr
    refine ⟨c, Finset.mem_univ _, star_mono ?_ he⟩
    intro u hu
    exact Finset.mem_biUnion.mpr ⟨w, Finset.mem_image.mpr
      ⟨(c, w), Finset.mem_filter.mpr ⟨hr, rfl⟩, rfl⟩, hu⟩
  have hK : ∑ c : Fin 27, (K c).card ≤ R.card := by
    rw [← Finset.card_biUnion]
    · apply Finset.card_le_card
      rintro r hr
      obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp hr
      exact (Finset.mem_filter.mp hc).1
    · intro c _ d _ hne
      change Disjoint (K c) (K d)
      rw [Finset.disjoint_left]
      intro r hc hd
      exact hne ((Finset.mem_filter.mp hc).2.symm.trans (Finset.mem_filter.mp hd).2)
  have hM : ∑ c : Fin 27, (M c).card = (rootOr C bit R).card := by
    unfold rootOr
    apply Eq.symm
    apply Finset.card_biUnion
    intro c _ d _ hne
    change Disjoint (M c) (M d)
    rw [Finset.disjoint_left]
    intro j hc hd
    simp only [M, bigOrReach, Finset.mem_filter, Finset.mem_range] at hc hd
    obtain ⟨c0, hc0⟩ := hcoh
    have hbad {u v : Fin 27} (hn : u ≠ v) (hv : v ≠ c0)
        (huC : 2 ≤ (leaves C bit u (27 + j)).card)
        (hvC : ∃ w ∈ W v, OrReaches 27 C w j) : False := by
      obtain ⟨w, hw, hwj⟩ := hvC
      obtain ⟨r, hkr, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨hrr, hr'⟩ := Finset.mem_filter.mp hkr
      have hsup : atoms C bit r.2 ⊆ nbr v := by
        rw [← hr']
        exact hc0 r hrr (fun h => hv (hr'.symm.trans h))
      have hsub : leaves C bit u (27 + j) ⊆ nbr u ∩ nbr v := by
        intro x hx
        obtain ⟨ha, hb⟩ := Finset.mem_inter.mp hx
        exact Finset.mem_inter.mpr ⟨hb, hsup (atoms_reach hr hwj ha)⟩
      have hcard := (Finset.card_le_card hsub).trans (common_le _ _ hn)
      omega
    by_cases h : d = c0
    · exact hbad hne.symm (fun h' => hne (h'.trans h.symm)) hd.2.2.1 hc.2.2.2
    · exact hbad hne h hc.2.2.1 hd.2.2.2
  have hL : ∑ c : Fin 27, (L c).card ≤
      (∑ c : Fin 27, (K c).card) + ∑ c : Fin 27, (M c).card := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun c _ =>
      (leaf_count_bound hm hr (M c).card (W c) rfl).trans
        (Nat.add_le_add_right Finset.card_image_le _))
  have hc' : (covered C bit R).card ≤ ∑ c : Fin 27, (L c).card :=
    (Finset.card_le_card he).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun _ _ => Finset.card_image_le)))
  omega

private lemma extra_not_rootOr {C : Circuit} {bit : Bool} {R : Finset Root} {j : ℕ}
    (hr : ReadsBack 27 C) (hp : PureRoots C bit R) (he : spare C bit j) :
    j ∉ rootOr C bit R := by
  intro hj
  obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp hj
  simp only [bigOrReach, Finset.mem_filter, Finset.mem_range] at hc
  rcases he.2.2.2 with h | ⟨i, hi, k, hk, hik⟩
  · have hl : (leaves C bit c (27 + j)).card ≤ 1 :=
      (Finset.card_le_card Finset.inter_subset_left).trans h
    omega
  · obtain ⟨w, hw, hwj⟩ := hc.2.2.2
    obtain ⟨r, hr', rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hm, heq⟩ := Finset.mem_filter.mp hr'
    have hsub := (atoms_reach hr hwj).trans (hp r hm)
    exact no_triangle (mem_nbr.mp (hsub hi)) (mem_nbr.mp (hsub hk)) hik
open Classical in
private noncomputable def allAnd (C : Circuit) : Finset ℕ :=
  (Finset.range C.gates.length).filter fun j => (gateAt C j).op = GateOp.and

private lemma count_gates {C : Circuit} {bit : Bool} (hr : ReadsBack 27 C)
    (hs : ∀ Q, isQuad Q → ¬ evalWire C (pgQuadInput Q ++ [bit]) C.output)
    (R : Finset Root) :
    (allAnd C).card + (topOr C).card + (rootOr C bit R).card ≤ C.gates.length ∧
    (PureRoots C bit R → (∃ j, spare C bit j) →
      (allAnd C).card + (topOr C).card + (rootOr C bit R).card + 1 ≤ C.gates.length) := by
  classical
  let N := allAnd C
  let T := topOr C
  let B := rootOr C bit R
  have hd₁ : Disjoint N T := by
    rw [Finset.disjoint_left]
    intro j hj ht
    have hand := (Finset.mem_filter.mp hj).2
    have hor := (Finset.mem_filter.mp ht).2.1
    rw [hand] at hor
    cases hor
  have hB (j : ℕ) (hj : j ∈ B) :
      j < C.gates.length ∧ (gateAt C j).op = GateOp.or ∧ (atoms C bit (27 + j)).Nonempty := by
    obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp hj
    simp only [bigOrReach, Finset.mem_filter, Finset.mem_range] at hc
    refine ⟨hc.1, hc.2.1, ?_⟩
    have hpos : 0 < (leaves C bit c (27 + j)).card := by have := hc.2.2.1; omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    exact ⟨i, (Finset.mem_inter.mp hi).1⟩
  have hd₂ : Disjoint (N ∪ T) B := by
    rw [Finset.disjoint_left]
    intro j hj hb
    obtain ⟨_, ho, hn⟩ := hB j hb
    rcases Finset.mem_union.mp hj with hj | hj
    · rw [(Finset.mem_filter.mp hj).2] at ho
      cases ho
    · rw [top_empty hr hs hj] at hn
      exact Finset.not_nonempty_empty hn
  have heq : (N ∪ T ∪ B).card = N.card + T.card + B.card := by
    rw [Finset.card_union_of_disjoint hd₂, Finset.card_union_of_disjoint hd₁]
  have hsub : N ∪ T ∪ B ⊆ Finset.range C.gates.length := by
    intro j hj
    rcases Finset.mem_union.mp hj with ht | hb
    · rcases Finset.mem_union.mp ht with hn | ht
      · exact (Finset.mem_filter.mp hn).1
      · exact (Finset.mem_filter.mp ht).1
    · exact Finset.mem_range.mpr (hB j hb).1
  constructor
  · rw [← heq, ← Finset.card_range C.gates.length]
    exact Finset.card_le_card hsub
  · rintro hp ⟨j, hj⟩
    have hnot : j ∉ N ∪ T ∪ B := by
      intro hm
      rcases Finset.mem_union.mp hm with ht | hb
      · rcases Finset.mem_union.mp ht with hn | ht
        · have ho := hj.2.1
          rw [(Finset.mem_filter.mp hn).2] at ho
          cases ho
        · have he := top_empty hr hs ht
          exact Finset.not_nonempty_empty (he ▸ hj.2.2.1)
      · exact extra_not_rootOr hr hp hj hb
    have hsub' : insert j (N ∪ T ∪ B) ⊆ Finset.range C.gates.length := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact Finset.mem_range.mpr hj.1
      · exact hsub hk
    rw [← heq, ← Finset.card_insert_of_notMem hnot, ← Finset.card_range C.gates.length]
    exact Finset.card_le_card hsub'

private lemma root_union_cover {C : Circuit} {bit : Bool} {A R : Finset Root} :
    covered C bit (A ∪ R) = covered C bit A ∪ covered C bit R := by
  ext e
  simp only [covered, Finset.mem_biUnion, Finset.mem_union]
  constructor
  · rintro ⟨r, hr | hr, he⟩
    · exact Or.inl ⟨r, hr, he⟩
    · exact Or.inr ⟨r, hr, he⟩
  · rintro (⟨r, hr, he⟩ | ⟨r, hr, he⟩)
    · exact ⟨r, Or.inl hr, he⟩
    · exact ⟨r, Or.inr hr, he⟩

private lemma main_bound (p0 l0 : Fin 13) (C : Circuit) (bit : Bool)
    (hm : Monotone2 C) (hr : ReadsBack 27 C) (hPairs : andPairs 27 C = 1)
    (hPos : ∀ p l : Fin 13, p - l ∈ pgD → p ≠ p0 ∨ l ≠ l0 →
      C.eval (pgPairInput p l ++ [bit]) = true)
    (hQuad : ∀ Q : Finset (Fin 13), isQuad Q →
      C.eval (pgQuadInput Q ++ [bit]) = false) :
    63 ≤ C.size := by
  classical
  obtain ⟨lo, hi, hlo, hhi, hcone, hu⟩ := unique_and_cone hPairs
  have hne : lo ≠ hi := (inCone_lt hr hi lo hcone).1.ne
  have houtQ : ∀ Q, isQuad Q → ¬ evalWire C (pgQuadInput Q ++ [bit]) C.output := by
    intro Q hQ hh
    change C.eval _ = true at hh
    rw [hQuad Q hQ] at hh
    cases hh
  have hs (g : ℕ) (hg : OrReaches 27 C C.output g) :
      ∀ Q, isQuad Q → ¬ evalWire C (pgQuadInput Q ++ [bit]) (27 + g) := by
    intro Q hQ he
    exact houtQ Q hQ (wires_true_of_orReaches hr _ (append_bit_length _ _ (pgQuadInput_length Q))
      C.output g hg he)
  let T : Finset ℕ := (allAnd C).filter fun j => OrReaches 27 C C.output j
  let A := T.erase hi
  have ht (j : ℕ) (hj : j ∈ T) : (gateAt C j).op = GateOp.and ∧ OrReaches 27 C C.output j :=
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2, (Finset.mem_filter.mp hj).2⟩
  have ha (j : ℕ) (hj : j ∈ A) : (gateAt C j).op = GateOp.and ∧ OrReaches 27 C C.output j :=
    ht j (Finset.mem_erase.mp hj).2
  have hx (j : ℕ) (hj : j ∈ A) : ∃ r : Root, atoms C bit r.2 ⊆ nbr r.1 ∧
      ∀ e : Ed, evalWire C (pgPairInput e.1 e.2 ++ [bit]) (27 + j) →
        e ∈ star r.1 (leaves C bit r.1 r.2) :=
    ordinary_root hm hr hu (ha j hj).1 (Finset.mem_erase.mp hj).1 (hs j (ha j hj).2)
  let f : ℕ → Root := fun j => if h : j ∈ A then (hx j h).choose else (0, 0)
  let S := A.image f
  have hSc : S.card ≤ A.card := Finset.card_image_le
  have hS : PureRoots C bit S := by
    rintro r hr'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr'
    simpa [f, hj] using (hx j hj).choose_spec.1
  have hScover (j : ℕ) (hj : j ∈ A) (e : Ed)
      (he : evalWire C (pgPairInput e.1 e.2 ++ [bit]) (27 + j)) : e ∈ covered C bit S := by
    refine Finset.mem_biUnion.mpr ⟨f j, Finset.mem_image.mpr ⟨j, hj, rfl⟩, ?_⟩
    simpa [f, hj] using (hx j hj).choose_spec.2 e he
  have hloN : lo ∈ allAnd C := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_gates_of_and hlo), hlo⟩
  have hhiN : hi ∈ allAnd C := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_gates_of_and hhi), hhi⟩
  have hAt : A ⊆ allAnd C := fun _ h => (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).1
  let E0 : Finset Ed := Finset.univ.filter fun e => e.1 - e.2 ∈ pgD
  let E : Finset Ed := E0.erase (p0, l0)
  have hEc : 51 ≤ E.card := by
    have hE0 : E0.card = 52 := pg_edges_card
    by_cases hmem : (p0, l0) ∈ E0
    · have heq := Finset.card_erase_add_one hmem
      change E.card + 1 = E0.card at heq
      omega
    · simp [E, Finset.erase_eq_of_notMem hmem, hE0]
  have hE (e : Ed) (he : e ∈ E) :
      ∃ j ∈ T, evalWire C (pgPairInput e.1 e.2 ++ [bit]) (27 + j) := by
    obtain ⟨hne, he0⟩ := Finset.mem_erase.mp he
    have hn : e.1 ≠ p0 ∨ e.2 ≠ l0 := by
      by_contra h
      push Not at h
      exact hne (Prod.ext h.1 h.2)
    have hpos : evalWire C (pgPairInput e.1 e.2 ++ [bit]) C.output :=
      hPos e.1 e.2 (Finset.mem_filter.mp he0).2 hn
    rcases (wire_hit_or_and hm hr (pgPairInput_length e.1 e.2) C.output).mp hpos with
      ⟨i, hi', _⟩ | ⟨j, hj, hjr, hv⟩
    · obtain ⟨Q, hQ, hqi⟩ := atoms_quad hi'
      exact (houtQ Q hQ (wires_true_of_mem_orIn hr _ (append_bit_length _ _ (pgQuadInput_length Q))
        (Finset.mem_filter.mp hi').1 hqi)).elim
    · refine ⟨j, Finset.mem_filter.mpr ⟨?_, hjr⟩, hv⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_gates_of_and hj), hj⟩
  have hTop := top_count hm hr T ht
  change 63 ≤ C.gates.length
  by_cases hOut : OrReaches 27 C C.output hi
  · have hhiT : hi ∈ T := Finset.mem_filter.mpr ⟨hhiN, hOut⟩
    have hTA : A.card + 1 = T.card := Finset.card_erase_add_one hhiT
    obtain ⟨R, hRc, hcoh, hlim, hcov⟩ := exception_plan hm hr hu hlo hhi hne (hs hi hOut)
    let U := S ∪ R
    have hsU : S ⊆ U := Finset.subset_union_left
    have hrU : R ⊆ U := Finset.subset_union_right
    have hE' : E ⊆ covered C bit U := by
      intro e he
      obtain ⟨j, hj, hv⟩ := hE e he
      by_cases h : j = hi
      · subst j
        by_cases hlow : OrReaches 27 C C.output lo ∧
            evalWire C (pgPairInput e.1 e.2 ++ [bit]) (27 + lo)
        · have hloT : lo ∈ T := Finset.mem_filter.mpr ⟨hloN, hlow.1⟩
          exact covered_mono hsU (hScover lo (Finset.mem_erase.mpr ⟨hne, hloT⟩) e hlow.2)
        · exact covered_mono hrU (hcov e ⟨hv, fun hr' hv' => hlow ⟨hr', hv'⟩⟩)
      · exact covered_mono hsU (hScover j (Finset.mem_erase.mpr ⟨h, hj⟩) e hv)
    obtain ⟨c, hc⟩ := hcoh
    have hUC : Coherent C bit U := by
      refine ⟨c, ?_⟩
      intro r hr' hn
      exact (Finset.mem_union.mp hr').elim (fun h => hS r h) (fun h => hc r h hn)
    have hUcard : U.card ≤ (allAnd C).card := by
      have hcard : U.card ≤ S.card + R.card := Finset.card_union_le _ _
      have hAhi : hi ∉ A := Finset.notMem_erase _ _
      by_cases hlo' : OrReaches 27 C C.output lo
      · rw [ite_eq_left hlo'] at hRc
        have ha' : insert hi A ⊆ allAnd C := Finset.insert_subset_iff.mpr ⟨hhiN, hAt⟩
        have hle := Finset.card_le_card ha'
        rw [Finset.card_insert_of_notMem hAhi] at hle
        omega
      · rw [ite_eq_right hlo'] at hRc
        have ha' : insert lo (insert hi A) ⊆ allAnd C :=
          Finset.insert_subset_iff.mpr ⟨hloN, Finset.insert_subset_iff.mpr ⟨hhiN, hAt⟩⟩
        have hn : lo ∉ insert hi A := by
          intro hj
          rcases Finset.mem_insert.mp hj with h | h
          · exact hne h
          · exact hlo' (ha lo h).2
        have hle := Finset.card_le_card ha'
        rw [Finset.card_insert_of_notMem hn, Finset.card_insert_of_notMem hAhi] at hle
        omega
    have hEcost := (Finset.card_le_card hE').trans (cover_cost hm hr U hUC)
    have hG := count_gates hr houtQ U
    have hEdgeCap (k : ℕ) (hk : (covered C bit R).card ≤ k) : 51 ≤ 4 * A.card + k := by
      have hle := Finset.card_le_card hE'
      rw [show U = S ∪ R by rfl, root_union_cover] at hle
      have hUnion := Finset.card_union_le (covered C bit S) (covered C bit R)
      have hS4 := covered_card (C := C) (bit := bit) (R := S)
      omega
    rcases hlim with hSmall | ⟨hP, hExtra⟩
    · have h51 := hEdgeCap 5 hSmall
      have hG' := hG.1
      omega
    · have hr2 : R.card ≤ 2 := by
        by_cases h : OrReaches 27 C C.output lo
        · rw [ite_eq_left h] at hRc
          omega
        · rwa [ite_eq_right h] at hRc
      have hR8 := covered_card (C := C) (bit := bit) (R := R)
      have h51 := hEdgeCap 8 (by omega)
      have hPU : PureRoots C bit U := fun r hr' =>
        (Finset.mem_union.mp hr').elim (hS r) (hP r)
      have hG' := hG.2 hPU hExtra
      omega
  · have heq : A = T := Finset.erase_eq_of_notMem (fun h => hOut (ht hi h).2)
    have hE' : E ⊆ covered C bit S := by
      intro e he
      obtain ⟨j, hj, hv⟩ := hE e he
      exact hScover j (heq ▸ hj) e hv
    have hEdge := Finset.card_le_card hE'
    have hS4 := covered_card (C := C) (bit := bit) (R := S)
    have hCost := hEdge.trans (cover_cost hm hr S (pure_coherent hS))
    have hG := (count_gates hr houtQ S).1
    have hN := Finset.card_le_card hAt
    rw [heq] at hSc hN
    omega
private def pgInput (A B : Finset (Fin 13)) (bit : Bool) : List Bool :=
  ((List.ofFn fun i : Fin 13 => decide (i ∈ A)) ++
    List.ofFn fun i : Fin 13 => decide (i ∈ B)) ++ [bit]

private lemma pgInput_pair (p l : Fin 13) (bit : Bool) :
    pgInput {p} {l} bit = pgPairInput p l ++ [bit] := by
  unfold pgInput pgPairInput
  apply congrArg (· ++ [bit])
  exact congrArg₂ (· ++ ·)
    (congrArg List.ofFn (funext fun _ => decide_eq_decide.mpr Finset.mem_singleton))
    (congrArg List.ofFn (funext fun _ => decide_eq_decide.mpr Finset.mem_singleton))

private lemma pgInput_quad (Q : Finset (Fin 13)) (bit : Bool) :
    pgInput Q {l : Fin 13 | ∀ p ∈ Q, p - l ∉ pgD} bit = pgQuadInput Q ++ [bit] := by
  unfold pgInput pgQuadInput
  apply congrArg (· ++ [bit])
  apply congrArg ((List.ofFn fun i : Fin 13 => decide (i ∈ Q)) ++ ·)
  exact congrArg List.ofFn (funext fun _ => decide_eq_decide.mpr (by simp))

end PEqualNP.Outside.L_meta_17820.Donor5811

theorem PEqualNP.Outside.L_meta_17820.Donor5811 :
    ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit) (x2 x3 : Fin (13 : ℕ)) (x4 : Bool),   PEqualNP.MetaComplexity.Monotone2 x1 →     PEqualNP.MetaComplexity.NestedCover.ReadsBack (27 : ℕ) x1 →       PEqualNP.TopForm.andPairs (27 : ℕ) x1 = (1 : ℕ) →         have x8 : Finset (Fin (13 : ℕ)) := {(0 : Fin (13 : ℕ)), (1 : Fin (13 : ℕ)), (3 : Fin (13 : ℕ)), (9 : Fin (13 : ℕ))};         have x9 : Finset (Fin (13 : ℕ)) → Finset (Fin (13 : ℕ)) → List Bool := fun (x9 x10 : Finset (Fin (13 : ℕ))) => ((List.ofFn fun (x11 : Fin (13 : ℕ)) => Decidable.decide (x11 ∈ x9)) ++ List.ofFn fun (x11 : Fin (13 : ℕ)) => Decidable.decide (x11 ∈ x10)) ++ [x4];         (∀ (x10 x11 : Fin (13 : ℕ)), x10 - x11 ∈ x8 → x10 ≠ x2 ∨ x11 ≠ x3 → x1.eval (x9 {x10} {x11}) = Bool.true) → (∀ (x11 : Finset (Fin (13 : ℕ))), x11.card = (4 : ℕ) → (∀ (x13 : Fin (13 : ℕ)), {x14 ∈ x11 | x14 - x13 ∈ x8}.card ≤ (2 : ℕ)) → x1.eval (x9 x11 {x14 : Fin (13 : ℕ) | ∀ x15 ∈ x11, x15 - x14 ∉ x8}) = Bool.false) → (∀ (x12 x13 x14 x15 : Fin (13 : ℕ)), x12 - x14 ∉ x8 → x12 - x15 ∉ x8 → x13 - x14 ∉ x8 → x13 - x15 ∉ x8 → x1.eval (x9 {x12, x13} {x14, x15}) = Bool.false) → (63 : ℕ) ≤ x1.size := by
  intro C p0 l0 bit hMono hRB hPairs x8 x9 hPos hQuad _
  apply PEqualNP.Outside.L_meta_17820.Donor5811.main_bound p0 l0 C bit hMono hRB hPairs
  · intro p l hinc hne
    rw [← PEqualNP.Outside.L_meta_17820.Donor5811.pgInput_pair]
    exact hPos p l hinc hne
  · intro Q hQ
    rw [← PEqualNP.Outside.L_meta_17820.Donor5811.pgInput_quad]
    exact hQuad Q hQ.1 hQ.2
namespace PEqualNP.Outside.L_meta_17820
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open PEqualNP.EdgeOwnership PEqualNP.TopForm
abbrev I := Fin 13
def D : Finset I := {0,1,3,9}
def row (b : Bool) (P L : Finset I) := (List.ofFn (fun p : I=>decide (p∈P)) ++
    List.ofFn (fun l : I=>decide (l∈L)))++[b]
def Qd (P : Finset I) := P.card=4 ∧ ∀l : I,(P.filter fun p=>p-l∈D).card≤2
def misses (P : Finset I) := Finset.univ.filter fun l : I=>∀p∈P,p-l∉D
def Y (C : Circuit) (b : Bool) (p0 l0 : I) := ∀p l : I,p-l∈D → p≠p0 ∨ l≠l0 → C.eval (row b {p} {l})=true
def N (C : Circuit) (b : Bool) := ∀P : Finset I,Qd P → C.eval (row b P (misses P))=false
def Promise (b : Bool) (p0 l0 : I) (x : List Bool) : Prop :=
  (∃p l : I,p-l∈D ∧ (p≠p0 ∨ l≠l0) ∧ x=row b {p} {l}) ∨
  (∃P : Finset I,Qd P ∧ x=row b P (misses P))
theorem sparsePrice (C : Circuit) (b : Bool) (p l : I) (hm : Monotone2 C)
    (hr : ReadsBack 27 C) (small : andPairs 27 C≤1) (y : Y C b p l) (n : N C b) : 63≤C.size := by
  have alt : andPairs 27 C=0 ∨ andPairs 27 C=1 := by omega
  rcases alt with h|h
  · apply Donor5809.main_bound p l C b hm hr _ _ (Donor5809.no_and_cone h)
    · intro u v e off
      rw [←Donor5809.pgInput_pair]
      exact y u v e off
    · intro P hP
      rw [←Donor5809.pgInput_quad]
      exact n P hP
  · apply Donor5811.main_bound p l C b hm hr h
    · intro u v e off
      rw [←Donor5811.pgInput_pair]
      exact y u v e off
    · intro P hP
      rw [←Donor5811.pgInput_quad]
      exact n P hP
def posPanel (b : Bool) (p l : I) : Unique.Panel := {x | ∃u v : I,u-v∈D ∧
    (u≠p ∨ v≠l) ∧ List.ofFn x=row b {u} {v}}
def negPanel (b : Bool) (p l : I) : Unique.Panel := {x |
    (∃Q : Finset I,Qd Q ∧ List.ofFn x=row b Q (misses Q)) ∨
    List.ofFn x=row b {p} {l} ∨
    (∃a c f g : I,a-f∉D ∧ a-g∉D ∧ c-f∉D ∧ c-g∉D ∧ List.ofFn x=row b {a,c} {f,g})}
theorem pget (b : Bool) (P L : Finset I) (p : I) :
    (row b P L).getD p.val false=decide (p∈P) := by
  have h : p.val<13+13 := by omega
  simp [row,List.getD_eq_getElem?_getD,List.getElem?_append,p.isLt,h]
theorem lget (b : Bool) (P L : Finset I) (l : I) :
    (row b P L).getD (13+l.val) false=decide (l∈L) := by
  have h : 13+l.val<13+13 := by omega
  have k : ¬13+l.val<13 := by omega
  simp [row,List.getD_eq_getElem?_getD,List.getElem?_append,l.isLt,h,k]
def pi27 (p : I) : Fin 27 := ⟨p.val,by omega⟩
def li27 (l : I) : Fin 27 := ⟨13+l.val,by omega⟩
theorem ptr {b : Bool} {P L : Finset I} {x : Fin 27→Bool} (h : List.ofFn x=row b P L) (p : I) :
    x (pi27 p)=true ↔ p∈P := by
  have e := congrArg (fun t : List Bool=>t.getD p.val false) h
  change (List.ofFn x).getD p.val false=(row b P L).getD p.val false at e
  rw [pget] at e
  simpa [pi27,List.getD_eq_getElem?_getD,show p.val<27 from by omega] using
    (show (List.ofFn x).getD p.val false=true ↔ decide (p∈P)=true by rw [e])
theorem ltr {b : Bool} {P L : Finset I} {x : Fin 27→Bool} (h : List.ofFn x=row b P L) (l : I) :
    x (li27 l)=true ↔ l∈L := by
  have e := congrArg (fun t : List Bool=>t.getD (13+l.val) false) h
  change (List.ofFn x).getD (13+l.val) false=(row b P L).getD (13+l.val) false at e
  rw [lget] at e
  have k : 13+l.val<27 := by omega
  simpa [li27,List.getD_eq_getElem?_getD,k] using
    (show (List.ofFn x).getD (13+l.val) false=true ↔ decide (l∈L)=true by rw [e])
theorem separates (b : Bool) (p l : I) :
    ∀x∈posPanel b p l, ∃ a c : Fin 27, x a=true ∧ x c=true ∧
      ∀y∈negPanel b p l,¬(y a=true ∧ y c=true) := by
  rintro x ⟨u,v,inc,off,hx⟩
  refine ⟨pi27 u,li27 v,(ptr hx u).mpr (by simp),(ltr hx v).mpr (by simp),?_⟩
  rintro y (⟨Q,hQ,hy⟩|hy|⟨a,c,f,g,af,ag,cf,cg,hy⟩) ⟨ha,hb⟩
  · have hp := (ptr hy u).mp ha
    have hl := (ltr hy v).mp hb
    exact (Finset.mem_filter.mp hl).2 u hp inc
  · have hp := Finset.mem_singleton.mp ((ptr hy u).mp ha)
    have hl := Finset.mem_singleton.mp ((ltr hy v).mp hb)
    exact off.elim (fun n=>n hp) (fun n=>n hl)
  · have hp := (ptr hy u).mp ha
    have hl := (ltr hy v).mp hb
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp hl
    rcases hp with rfl|rfl <;> rcases hl with rfl|rfl <;> contradiction
theorem rowVec (b : Bool) (P L : Finset I) : ∃x : Fin 27→Bool,List.ofFn x=row b P L :=
  Nested.ofFn_of_len _ 27 (by simp [row])
def costs (P R : Unique.Panel) (E : Circuit) := Monotone2 E ∧ ReadsBack 27 E ∧ Unique.fits P R E
private theorem leastCost {α : Type*} (P : α → Prop) (k : α → ℕ) (ex : ∃x,P x) :
    ∃x,P x ∧ ∀y,P y → k x≤k y := by
  classical
  obtain ⟨x,h⟩:=ex
  let T (j : ℕ) := ∃x,P x ∧ k x=j
  have n : ∃j,T j := ⟨k x,x,h,rfl⟩
  obtain ⟨z,hz,eq⟩ := Nat.find_spec n
  exact ⟨z,hz,fun y hy=>eq ▸ Nat.find_min' n ⟨y,hy,rfl⟩⟩

theorem twoRequired (b : Bool) (p l : I) (C : Circuit)
    (hm : Monotone2 C) (rb : ReadsBack 27 C) (y : Y C b p l) (n : N C b)
    (hole : C.eval (row b {p} {l})=false)
    (dy : ∀ a c f g : I,a-f∉D → a-g∉D → c-f∉D → c-g∉D → C.eval (row b {a,c} {f,g})=false)
    (small : C.size<63) :
    ∃E : Circuit, costs (posPanel b p l) (negPanel b p l) E ∧ E.size≤C.size ∧ 2≤andPairs 27 E ∧
      ∀i j,Unique.NestedPair E i j →
        ∃ x∈posPanel b p l, ∃ z∈posPanel b p l, x≠z ∧ Unique.needsGate E i x ∧ Unique.needsGate E i z := by
  let P := posPanel b p l
  let R := negPanel b p l
  have start : costs P R C := by
    refine ⟨hm,rb,?_,?_⟩
    · rintro x ⟨u,v,inc,off,hx⟩
      rw [hx]
      exact y u v inc off
    · rintro x (⟨Q,h,hx⟩|hx|⟨a,c,f,g,af,ag,cf,cg,hx⟩) <;> rw [hx]
      · exact n Q h
      · exact hole
      · exact dy a c f g af ag cf cg
  obtain ⟨K,hK,minsize⟩ := leastCost (costs P R) Circuit.size ⟨C,start⟩
  obtain ⟨E,⟨hE,eqsz⟩,minpair⟩ := leastCost (fun Z=> costs P R Z ∧ Z.size=K.size) (andPairs 27) ⟨K,hK,rfl⟩
  have le : E.size≤C.size := eqsz ▸ minsize C start
  have pos : Y E b p l := by
    intro u v e off
    obtain ⟨x,hx⟩:=rowVec b {u} {v}
    exact hx ▸ hE.2.2.1 x ⟨u,v,e,off,hx⟩
  have neg : N E b := by
    intro Q h
    obtain ⟨x,hx⟩:=rowVec b Q (misses Q)
    exact hx ▸ hE.2.2.2 x (Or.inl ⟨Q,h,hx⟩)
  have bound : 2≤andPairs 27 E := by
    by_contra! hn
    have lb:=sparsePrice E b p l hE.1 hE.2.1 (by omega) pos neg
    omega
  refine ⟨E,hE,le,bound,?_⟩
  intro i j nest
  have exist : ∀p l : I,∃u v : I,u-v∈D ∧ (u≠p ∨ v≠l) := by decide +kernel
  obtain ⟨u,v,flag,off⟩:=exist p l
  obtain ⟨x,hx⟩:=rowVec b {u} {v}
  obtain ⟨z,hz⟩:=rowVec b {p} {l}
  apply Unique.twoFlags P R ⟨x,u,v,flag,off,hx⟩ ⟨z,Or.inr (Or.inl hz)⟩ (separates b p l) E hE.1 hE.2.1 hE.2.2 _ i j nest
  rintro ⟨M,mm,mr,mf,hlt|⟨same,klt⟩⟩
  · have h:=minsize M ⟨mm,mr,mf⟩
    omega
  · have h:=minpair M ⟨⟨mm,mr,mf⟩,same.trans eqsz⟩
    omega
end PEqualNP.Outside.L_meta_17820
