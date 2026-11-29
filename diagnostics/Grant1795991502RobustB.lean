import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_8935.Normal

namespace A1527

open PEqualNP.CircuitLowerBounds

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

lemma step_len (w : List Bool) (g : Gate) : (step w g).length = w.length + 1 := by
  simp [step]

lemma step_lt (w : List Bool) (g : Gate) (i : ℕ) (hi : i < w.length) :
    (step w g).getD i false = w.getD i false := by
  simp [step, List.getD, List.getElem?_append_left hi]

lemma step_last (w : List Bool) (g : Gate) (k : ℕ) (hk : k = w.length) :
    (step w g).getD k false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  subst hk
  simp [step, List.getD]

def W {n : ℕ} (gs : List Gate) (x : Fin n → Bool) : List Bool :=
  gs.foldl step (List.ofFn x)

lemma W_len {n : ℕ} (gs : List Gate) (x : Fin n → Bool) :
    (W gs x).length = n + gs.length := by
  have h : ∀ (gs : List Gate) (w : List Bool), (gs.foldl step w).length = w.length + gs.length := by
    intro gs
    induction gs with
    | nil => intro w; simp
    | cons g gs ih =>
      intro w
      rw [List.foldl_cons, ih, step_len, List.length_cons]
      omega
  rw [W, h]
  simp

lemma W_snoc {n : ℕ} (gs : List Gate) (g : Gate) (x : Fin n → Bool) :
    W (gs ++ [g]) x = step (W gs x) g := by
  simp [W, List.foldl_append]

lemma W_val {n : ℕ} (gs : List Gate) (g : Gate) (x : Fin n → Bool) (t : ℕ) :
    (W (gs ++ [g]) x).getD t false =
      if t = n + gs.length then g.op.eval (g.inputs.map fun i => (W gs x).getD i false)
      else (W gs x).getD t false := by
  rw [W_snoc]
  by_cases ht : t = n + gs.length
  · rw [if_pos ht, step_last _ _ _ (by rw [W_len]; exact ht)]
  · rw [if_neg ht]
    by_cases hlt : t < n + gs.length
    · exact step_lt _ _ _ (by rw [W_len]; exact hlt)
    · rw [List.getD_eq_default _ _ (by rw [step_len, W_len]; omega),
        List.getD_eq_default _ _ (by rw [W_len]; omega)]

def Rep {n : ℕ} (new : List Gate) (f : (Fin n → Bool) → Bool) : Prop :=
  (∃ c : Bool, ∀ x : Fin n → Bool, f x = c) ∨
    (∃ j : ℕ, j < n + new.length ∧ ∀ x : Fin n → Bool, (W new x).getD j false = f x)

def Fan (g : Gate) : Prop :=
  (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2

def Ext (n : ℕ) (new new' : List Gate) : Prop :=
  new' = new ∨ ∃ h : Gate, new' = new ++ [h] ∧ Fan h ∧ ∀ i ∈ h.inputs, i < n + new.length

lemma rep_congr {n : ℕ} {new : List Gate} {f g : (Fin n → Bool) → Bool}
    (h : ∀ x, f x = g x) (hf : Rep new f) : Rep new g := by
  obtain rfl : f = g := funext h
  exact hf

lemma rep_mono {n : ℕ} {new new' : List Gate} (he : Ext n new new')
    (f : (Fin n → Bool) → Bool) (h : Rep new f) : Rep new' f := by
  rcases he with rfl | ⟨k, rfl, _⟩
  · exact h
  · rcases h with hc | ⟨j, hj, hv⟩
    · exact Or.inl hc
    · have hne : ¬ j = n + new.length := by omega
      refine Or.inr ⟨j, by rw [List.length_append, List.length_singleton]; omega, fun x => ?_⟩
      rw [W_val, if_neg hne]
      exact hv x

lemma rep_and {n : ℕ} (new : List Gate) (f g : (Fin n → Bool) → Bool) (hf : Rep new f)
    (hg : Rep new g) : ∃ new', Ext n new new' ∧ Rep new' (fun x => f x && g x) := by
  rcases hf with ⟨c1, h1⟩ | ⟨j, hj, hjv⟩
  · cases c1 with
    | false =>
      exact ⟨new, Or.inl rfl, Or.inl ⟨false, fun x => by
        show (f x && g x) = false
        simp [h1 x]⟩⟩
    | true =>
      exact ⟨new, Or.inl rfl, rep_congr (fun x => by
        show g x = (f x && g x)
        simp [h1 x]) hg⟩
  · rcases hg with ⟨c2, h2⟩ | ⟨k, hk, hkv⟩
    · cases c2 with
      | false =>
        exact ⟨new, Or.inl rfl, Or.inl ⟨false, fun x => by
          show (f x && g x) = false
          simp [h2 x]⟩⟩
      | true =>
        exact ⟨new, Or.inl rfl, Or.inr ⟨j, hj, fun x => by
          show (W new x).getD j false = (f x && g x)
          rw [hjv x]
          simp [h2 x]⟩⟩
    · refine ⟨new ++ [⟨GateOp.and, [j, k]⟩], Or.inr ⟨_, rfl, ⟨Or.inl rfl, rfl⟩, (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> assumption)⟩,
        Or.inr ⟨n + new.length, by rw [List.length_append, List.length_singleton]; omega,
          fun x => ?_⟩⟩
      show (W (new ++ [⟨GateOp.and, [j, k]⟩]) x).getD (n + new.length) false = (f x && g x)
      rw [W_val, if_pos rfl]
      show GateOp.and.eval [(W new x).getD j false, (W new x).getD k false] = _
      rw [hjv x, hkv x]
      simp [GateOp.eval]

lemma rep_or {n : ℕ} (new : List Gate) (f g : (Fin n → Bool) → Bool) (hf : Rep new f)
    (hg : Rep new g) : ∃ new', Ext n new new' ∧ Rep new' (fun x => f x || g x) := by
  rcases hf with ⟨c1, h1⟩ | ⟨j, hj, hjv⟩
  · cases c1 with
    | true =>
      exact ⟨new, Or.inl rfl, Or.inl ⟨true, fun x => by
        show (f x || g x) = true
        simp [h1 x]⟩⟩
    | false =>
      exact ⟨new, Or.inl rfl, rep_congr (fun x => by
        show g x = (f x || g x)
        simp [h1 x]) hg⟩
  · rcases hg with ⟨c2, h2⟩ | ⟨k, hk, hkv⟩
    · cases c2 with
      | true =>
        exact ⟨new, Or.inl rfl, Or.inl ⟨true, fun x => by
          show (f x || g x) = true
          simp [h2 x]⟩⟩
      | false =>
        exact ⟨new, Or.inl rfl, Or.inr ⟨j, hj, fun x => by
          show (W new x).getD j false = (f x || g x)
          rw [hjv x]
          simp [h2 x]⟩⟩
    · refine ⟨new ++ [⟨GateOp.or, [j, k]⟩], Or.inr ⟨_, rfl, ⟨Or.inr rfl, rfl⟩, (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> assumption)⟩,
        Or.inr ⟨n + new.length, by rw [List.length_append, List.length_singleton]; omega,
          fun x => ?_⟩⟩
      show (W (new ++ [⟨GateOp.or, [j, k]⟩]) x).getD (n + new.length) false = (f x || g x)
      rw [W_val, if_pos rfl]
      show GateOp.or.eval [(W new x).getD j false, (W new x).getD k false] = _
      rw [hjv x, hkv x]
      simp [GateOp.eval]

lemma rep_input {n : ℕ} (ρ : (Fin n → Bool) → Fin n → Bool)
    (hρ : ∀ i : Fin n, (∃ c : Bool, ∀ x : Fin n → Bool, ρ x i = c) ∨
      (∀ x : Fin n → Bool, ρ x i = x i)) (t : ℕ) :
    Rep ([] : List Gate) (fun x => (W [] (ρ x)).getD t false) := by
  by_cases ht : t < n
  · have hval : ∀ y : Fin n → Bool, (W [] y).getD t false = y ⟨t, ht⟩ := by
      intro y
      show (List.ofFn y).getD t false = _
      rw [List.getD_eq_getElem _ _ (by simpa using ht)]
      simp
    rcases hρ ⟨t, ht⟩ with ⟨c, hc⟩ | hid
    · exact Or.inl ⟨c, fun x => by
        show (W [] (ρ x)).getD t false = c
        rw [hval, hc x]⟩
    · exact Or.inr ⟨t, by simpa using ht, fun x => by
        show (W [] x).getD t false = (W [] (ρ x)).getD t false
        rw [hval, hval, hid x]⟩
  · exact Or.inl ⟨false, fun x =>
      List.getD_eq_default _ _ (by rw [W_len, List.length_nil]; omega)⟩

lemma gate_rep {n : ℕ} (ρ : (Fin n → Bool) → Fin n → Bool) (old new : List Gate)
    (op : GateOp) (l : List ℕ) (hop : op = GateOp.and ∨ op = GateOp.or) (hlen : l.length ≤ 2)
    (h : ∀ t : ℕ, Rep new (fun x => (W old (ρ x)).getD t false)) :
    ∃ new', Ext n new new' ∧
      Rep new' (fun x => op.eval (l.map fun i => (W old (ρ x)).getD i false)) := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c3, rest⟩⟩⟩
  · rcases hop with rfl | rfl
    · exact ⟨new, Or.inl rfl, Or.inl ⟨true, fun x => by simp [GateOp.eval]⟩⟩
    · exact ⟨new, Or.inl rfl, Or.inl ⟨false, fun x => by simp [GateOp.eval]⟩⟩
  · rcases hop with rfl | rfl
    · exact ⟨new, Or.inl rfl, rep_congr (fun x => by simp [GateOp.eval]) (h a)⟩
    · exact ⟨new, Or.inl rfl, rep_congr (fun x => by simp [GateOp.eval]) (h a)⟩
  · rcases hop with rfl | rfl
    · obtain ⟨new', he, hr⟩ := rep_and new _ _ (h a) (h b)
      exact ⟨new', he, rep_congr (fun x => by simp [GateOp.eval]) hr⟩
    · obtain ⟨new', he, hr⟩ := rep_or new _ _ (h a) (h b)
      exact ⟨new', he, rep_congr (fun x => by simp [GateOp.eval]) hr⟩
  · simp only [List.length_cons] at hlen
    omega

def RB (n : ℕ) (new : List Gate) : Prop :=
  ∀ j < new.length, ∀ i ∈ (new.getD j ⟨GateOp.or, []⟩).inputs, i < n + j

lemma rb_snoc {n : ℕ} {new : List Gate} {h : Gate} (hrb : RB n new)
    (hh : ∀ i ∈ h.inputs, i < n + new.length) : RB n (new ++ [h]) := by
  intro j hj i hi
  rw [List.length_append, List.length_singleton] at hj
  by_cases hlt : j < new.length
  · have e : (new ++ [h]).getD j ⟨GateOp.or, []⟩ = new.getD j ⟨GateOp.or, []⟩ := by
      simp [List.getD, List.getElem?_append_left hlt]
    rw [e] at hi
    exact hrb j hlt i hi
  · have hj' : j = new.length := by omega
    subst hj'
    have e : (new ++ [h]).getD new.length ⟨GateOp.or, []⟩ = h := by simp [List.getD]
    rw [e] at hi
    exact hh i hi

def Inv {n : ℕ} (ρ : (Fin n → Bool) → Fin n → Bool) (old : List Gate) : Prop :=
  ∃ new : List Gate, (∀ g ∈ new, Fan g) ∧ RB n new ∧ new.length ≤ old.length ∧
    ∀ t : ℕ, Rep new (fun x => (W old (ρ x)).getD t false)

lemma inv_step {n : ℕ} (ρ : (Fin n → Bool) → Fin n → Bool) (old : List Gate) (g : Gate)
    (hop : g.op = GateOp.and ∨ g.op = GateOp.or) (hlen : g.inputs.length ≤ 2)
    (h : Inv ρ old) : Inv ρ (old ++ [g]) := by
  obtain ⟨new, hfan, hrb, hl, hrep⟩ := h
  obtain ⟨new', he, hr⟩ := gate_rep ρ old new g.op g.inputs hop hlen hrep
  refine ⟨new', ?_, ?_, ?_, ?_⟩
  · rcases he with rfl | ⟨k, rfl, hk, _⟩
    · exact hfan
    · intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact hfan q hq
      · rw [List.mem_singleton] at hq
        rw [hq]
        exact hk
  · rcases he with rfl | ⟨k, rfl, _, hkb⟩
    · exact hrb
    · exact rb_snoc hrb hkb
  · rcases he with rfl | ⟨k, rfl, hk, _⟩
    · rw [List.length_append, List.length_singleton]
      omega
    · rw [List.length_append, List.length_append, List.length_singleton, List.length_singleton]
      omega
  · intro t
    by_cases ht : t = n + old.length
    · exact rep_congr (fun x => by
        show _ = (W (old ++ [g]) (ρ x)).getD t false
        rw [W_val, if_pos ht]) hr
    · exact rep_congr (fun x => by
        show _ = (W (old ++ [g]) (ρ x)).getD t false
        rw [W_val, if_neg ht]) (rep_mono he _ (hrep t))

lemma inv_all {n : ℕ} (ρ : (Fin n → Bool) → Fin n → Bool)
    (hρ : ∀ i : Fin n, (∃ c : Bool, ∀ x : Fin n → Bool, ρ x i = c) ∨
      (∀ x : Fin n → Bool, ρ x i = x i)) (gates : List Gate)
    (hg : ∀ g ∈ gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) :
    Inv ρ gates := by
  have hall : ∀ (post pre : List Gate), pre ++ post = gates → Inv ρ pre → Inv ρ gates := by
    intro post
    induction post with
    | nil =>
      intro pre h hinv
      rw [List.append_nil] at h
      rw [← h]
      exact hinv
    | cons g post ih =>
      intro pre h hinv
      have hmem : g ∈ gates := by
        rw [← h]
        simp
      exact ih (pre ++ [g]) (by rw [List.append_assoc]; exact h)
        (inv_step ρ pre g (hg g hmem).1 (hg g hmem).2 hinv)
  exact hall gates [] (List.nil_append _)
    ⟨[], by simp, (by intro j hj; simp at hj), le_refl _, rep_input ρ hρ⟩

lemma eval_eq {n : ℕ} (gs : List Gate) (o : ℕ) (x : Fin n → Bool) :
    Circuit.eval ⟨gs, o⟩ (List.ofFn x) = (W gs x).getD o false := rfl

theorem main_aux : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj) (C : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.MetaComplexity.Monotone2 C →
    (∀ x : Fin n → Bool,
      (C.eval (List.ofFn x) = true ↔ ∃ u v : Fin n, G.Adj u v ∧ x u = true ∧ x v = true)) →
    ∃ C' : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.TopForm.IsAO2 n C' ∧ PEqualNP.MetaComplexity.circuitFun n C' = PEqualNP.MetaComplexity.NestedCover.graphFun G ∅ ∧ C'.size ≤ C.size := by
  intro n G inst C hm hC
  have hg : ∀ g ∈ C.gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
    intro g hgm
    have h := hm g hgm
    refine ⟨?_, h.2⟩
    have h1 := h.1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
    exact h1
  obtain ⟨new, hfan, hrb, hl, hrep⟩ :=
    inv_all (fun (x : Fin n → Bool) => x) (fun i => Or.inr (fun x => rfl)) C.gates hg
  have hev : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = (W C.gates x).getD C.output false :=
    fun x => rfl
  have hgf : ∀ x : Fin n → Bool, PEqualNP.MetaComplexity.NestedCover.graphFun G ∅ x
      = C.eval (List.ofFn x) := by
    intro x
    rw [Bool.eq_iff_iff, hC x]
    simp [PEqualNP.MetaComplexity.NestedCover.graphFun]
  rcases hrep C.output with ⟨c, hc⟩ | ⟨j, _, hj⟩
  · have hc' : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = c := fun x => (hev x).trans (hc x)
    have hcf : c = false := by
      have h0 := hC (fun _ => false)
      rw [hc'] at h0
      cases c with
      | false => rfl
      | true =>
        obtain ⟨u, v, _, hu, _⟩ := h0.mp rfl
        exact absurd hu (by simp)
    subst hcf
    refine ⟨⟨[], n⟩, ⟨?_, ?_, ?_⟩, ?_, Nat.zero_le _⟩
    · intro g hgm
      simp at hgm
    · intro k hk
      simp at hk
    · intro g hgm
      simp at hgm
    · funext x
      rw [hgf x, hc' x]
      show (W ([] : List Gate) x).getD n false = false
      exact List.getD_eq_default _ _ (by rw [W_len, List.length_nil]; omega)
  · refine ⟨⟨new, j⟩, ⟨?_, ?_, ?_⟩, ?_, hl⟩
    · intro g hgm
      exact (hfan g hgm).1
    · exact hrb
    · intro g hgm
      exact (hfan g hgm).2
    · funext x
      rw [hgf x, hev x]
      exact hj x

end A1527

namespace A1501

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover PEqualNP.EdgeOwnership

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

def Least (n : ℕ) (C : Circuit) : Prop :=
  AO2 n C ∧ ∀ D : Circuit, AO2 n D → (∀ x, wv n D x D.output = wv n C x C.output) →
    C.gates.length ≤ D.gates.length

lemma reader_or (n : ℕ) (C : Circuit) (hL : Least n C) (hout : C.output < n + C.gates.length)
    (i r : ℕ) (hr : r < C.gates.length)
    (hbel : ∀ x, wv n C x (n + i) = true → wv n C x C.output = true)
    (hin : n + i ∈ (gateAt C r).inputs) :
    (gateAt C r).op = GateOp.or ∧ ∃ c, c ≠ n + i ∧ c < n + r ∧
      ((gateAt C r).inputs = [n + i, c] ∨ (gateAt C r).inputs = [c, n + i]) := by
  obtain ⟨hop, ⟨a, c0, hab⟩, hlt⟩ := hL.1 r hr
  have hir : n + i < n + r := hlt _ hin
  have hin' : n + i = a ∨ n + i = c0 := by rw [hab] at hin; simpa using hin
  by_contra hcon
  have key : ∀ x, wv n C x (n + i) = false → wv n C x (n + r) = false := by
    intro x hx
    rw [wv_rec n C x (aob hL.1) r hr, hab]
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
  have hfun : ∀ x, wv n (V1 n C r (n + i)) x (V1 n C r (n + i)).output = wv n C x C.output :=
    fun x => V1_fun n C r (n + i) x hL.1 hr hir hout (hbel x) (key x)
  have hle := hL.2 _ (V1_AO2 n C r (n + i) hL.1 hr hir) hfun
  rw [V1_len] at hle
  omega

lemma reader_unique (n : ℕ) (C : Circuit) (hL : Least n C)
    (hout : C.output < n + C.gates.length) (i r1 r2 : ℕ) (h12 : r1 < r2)
    (hr2 : r2 < C.gates.length)
    (hbel : ∀ x, wv n C x (n + i) = true → wv n C x C.output = true)
    (hin1 : n + i ∈ (gateAt C r1).inputs) (hin2 : n + i ∈ (gateAt C r2).inputs) : False := by
  have hr1 : r1 < C.gates.length := by omega
  obtain ⟨hop1, c1, hc1, hc1lt, hi1⟩ := reader_or n C hL hout i r1 hr1 hbel hin1
  obtain ⟨hop2, c2, hc2, hc2lt, hi2⟩ := reader_or n C hL hout i r2 hr2 hbel hin2
  have hir1 : i < r1 := by have := (hL.1 r1 hr1).2.2 _ hin1; omega
  have hir2 : i < r2 := by omega
  have k2 : ∀ x, wv n C x (n + i) = false → wv n C x (n + r2) = wv n C x c2 := by
    intro x hx
    rw [wv_rec n C x (aob hL.1) r2 hr2, hop2]
    rcases hi2 with h | h
    · rw [h, eval_or_pair, hx]; rfl
    · rw [h, eval_or_pair, hx]; simp
  have k1 : ∀ x, wv n C x (n + i) = false → wv n C x (n + r1) = wv n C x c1 := by
    intro x hx
    rw [wv_rec n C x (aob hL.1) r1 hr1, hop1]
    rcases hi1 with h | h
    · rw [h, eval_or_pair, hx]; rfl
    · rw [h, eval_or_pair, hx]; simp
  have hD : AO2 n (V2 n C r2 c2 i) := V2_AO2 n C r2 c2 i hL.1 hr2 hc2lt hir2 hout
  have hDlen := V2_len n C r2 c2 i
  have hDfun : ∀ x, wv n (V2 n C r2 c2 i) x (V2 n C r2 c2 i).output = wv n C x C.output :=
    fun x => V2_out n C r2 c2 i x hL.1 hr2 hc2lt hir2 hout (hbel x) (k2 x)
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
    rw [V2_low n C r2 c2 i x hL.1 hr2 hc2lt hir2 hout (n + i) (by omega)] at hx
    rw [V2_low n C r2 c2 i x hL.1 hr2 hc2lt hir2 hout (n + r1) (by omega),
      V2_low n C r2 c2 i x hL.1 hr2 hc2lt hir2 hout c1 (by omega)]
    exact k1 x hx
  have hEfun : ∀ x, wv n (V1 n (V2 n C r2 c2 i) r1 c1) x (V1 n (V2 n C r2 c2 i) r1 c1).output =
      wv n C x C.output := fun x =>
    (V1_fun_top n (V2 n C r2 c2 i) r1 c1 i (tau n r2 c2 C.output) x hD (by rw [hDlen]; omega)
      hc1lt hir1 hDout hDtop (h0 x)).trans (hDfun x)
  have hle := hL.2 _ (V1_AO2 n (V2 n C r2 c2 i) r1 c1 hD (by rw [hDlen]; omega) hc1lt) hEfun
  rw [V1_len, hDlen] at hle
  omega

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

lemma step3_core (n : ℕ) (C : Circuit) (hL : Least n C) (hout : C.output < n + C.gates.length)
    (i j : ℕ) (hbel : ∀ x, wv n C x (n + i) = true → wv n C x C.output = true)
    (hcone : InCone n C i j) :
    ∃ r c, r < C.gates.length ∧ i < r ∧ c < n + r ∧ c ≠ n + i ∧ c ∈ (gateAt C r).inputs ∧
      (gateAt C r).op = GateOp.or ∧
      (∀ k, k < C.gates.length → n + i ∈ (gateAt C k).inputs → k = r) ∧
      (∀ x, wv n C x (n + i) = false → wv n C x (n + r) = wv n C x c) := by
  obtain ⟨r, hr, hir, hrin, _⟩ := inCone_reader n C i j hcone
  obtain ⟨hop, c, hc, hclt, hi⟩ := reader_or n C hL hout i r hr hbel hrin
  refine ⟨r, c, hr, hir, hclt, hc, ?_, hop, ?_, ?_⟩
  · rcases hi with h | h <;> rw [h] <;> simp
  · intro k hk hkin
    rcases Nat.lt_trichotomy k r with h | h | h
    · exact (reader_unique n C hL hout i k r h hr hbel hkin hrin).elim
    · exact h
    · exact (reader_unique n C hL hout i r k h hk hbel hrin hkin).elim
  · intro x hx
    rw [wv_rec n C x (aob hL.1) r hr, hop]
    rcases hi with h | h
    · rw [h, eval_or_pair, hx]; rfl
    · rw [h, eval_or_pair, hx]; simp

lemma least_of_same (n : ℕ) (C D : Circuit) (hL : Least n C) (hD : AO2 n D)
    (hfun : ∀ x, wv n D x D.output = wv n C x C.output)
    (hlen : D.gates.length = C.gates.length) : Least n D :=
  ⟨hD, fun E hE hEf => by rw [hlen]; exact hL.2 E hE (fun x => (hEf x).trans (hfun x))⟩

lemma V2_gateval (n : ℕ) (C : Circuit) (r c i : ℕ) (x : Fin n → Bool) (hC : AO2 n C)
    (hr : r < C.gates.length) (hb : c < n + r) (hi : i < r)
    (hout : C.output < n + C.gates.length) (h0 : wv n C x (n + r) = wv n C x c)
    (k' : ℕ) (hk' : k' < C.gates.length - 1) :
    wv n (V2 n C r c i) x (n + k') = wv n C x (n + rho r k') := by
  have h := V2_same n C r c i x hC hr hb hi hout h0 (n + rho r k')
    (by have := rho_lt r k' _ hr hk'; omega)
  rw [tau_rho] at h
  exact h

lemma V2_below (n : ℕ) (C : Circuit) (r c i : ℕ) (F : (Fin n → Bool) → Bool) (hC : AO2 n C)
    (hr : r < C.gates.length) (hb : c < n + r) (hi : i < r)
    (hout : C.output < n + C.gates.length)
    (hbelF : ∀ x, wv n C x (n + i) = true → F x = true)
    (h0 : ∀ x, wv n C x (n + i) = false → wv n C x (n + r) = wv n C x c)
    (k' : ℕ) (hk' : k' < C.gates.length - 1) :
    (∀ x, wv n (V2 n C r c i) x (n + k') = true → F x = true) ↔
      (∀ x, wv n C x (n + rho r k') = true → F x = true) := by
  constructor
  · intro h x hv
    cases hx : wv n C x (n + i) with
    | true => exact hbelF x hx
    | false =>
      apply h x
      rw [V2_gateval n C r c i x hC hr hb hi hout (h0 x hx) k' hk']
      exact hv
  · intro h x hv
    cases hx : wv n C x (n + i) with
    | true => exact hbelF x hx
    | false =>
      apply h x
      rw [← V2_gateval n C r c i x hC hr hb hi hout (h0 x hx) k' hk']
      exact hv


lemma card_filter_rho (m r : ℕ) (hr : r < m) (P Q : ℕ → Prop) [DecidablePred P]
    [DecidablePred Q]
    (hPQ : ∀ k', k' < m - 1 → (Q k' ↔ P (rho r k'))) (hPr : ¬ P r) (hQ : ¬ Q (m - 1)) :
    ((Finset.range m).filter Q).card = ((Finset.range m).filter P).card := by
  apply Finset.card_bij (fun k' _ => rho r k')
  · intro k' hk'
    rw [Finset.mem_filter, Finset.mem_range] at hk' ⊢
    have hlt : k' < m - 1 := by
      rcases Nat.lt_or_ge k' (m - 1) with h | h
      · exact h
      · have hk'' : k' = m - 1 := by omega
        rw [hk''] at hk'
        exact absurd hk'.2 hQ
    exact ⟨rho_lt r k' m hr hlt, (hPQ k' hlt).mp hk'.2⟩
  · intro a _ b _ h
    exact rho_inj r h
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    have hne : k ≠ r := fun h => hPr (h ▸ hk.2)
    obtain ⟨k', hk'1, hk'2⟩ := rho_surj r k m hr hk.1 hne
    refine ⟨k', ?_, hk'2⟩
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, (hPQ k' hk'1).mpr (hk'2 ▸ hk.2)⟩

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


lemma step3_struct (n : ℕ) (C : Circuit) (F : (Fin n → Bool) → Bool) (hL : Least n C)
    (hF : ∀ x, wv n C x C.output = F x) (hout : C.output < n + C.gates.length)
    (i j : ℕ) (hbel : ∀ x, wv n C x (n + i) = true → F x = true)
    (hcone : InCone n C i j) :
    ∃ (C' : Circuit) (r : ℕ), r < C.gates.length ∧ i < r ∧ Least n C' ∧
      (∀ x, wv n C' x C'.output = F x) ∧ C'.gates.length = C.gates.length ∧
      (∀ k', k' < C.gates.length - 1 → (gateAt C' k').op = (gateAt C (rho r k')).op) ∧
      (gateAt C' (C.gates.length - 1)).op = GateOp.or ∧ (gateAt C r).op = GateOp.or ∧
      (∀ k', k' < C.gates.length - 1 →
        ((∀ x, wv n C' x (n + k') = true → F x = true) ↔
          (∀ x, wv n C x (n + rho r k') = true → F x = true))) ∧
      (∀ a' b', b' < C.gates.length - 1 → InCone n C' a' b' →
        InCone n C (rho r a') (rho r b')) ∧
      (∀ j', j' < C.gates.length - 1 → ¬ InCone n C' i j') := by
  have hbel' : ∀ x, wv n C x (n + i) = true → wv n C x C.output = true :=
    fun x h => by rw [hF]; exact hbel x h
  obtain ⟨r, c, hr, hir, hclt, hci, hcin, hop, huniq, h0⟩ :=
    step3_core n C hL hout i j hbel' hcone
  have hD := V2_AO2 n C r c i hL.1 hr hclt hir hout
  have hfun : ∀ x, wv n (V2 n C r c i) x (V2 n C r c i).output = wv n C x C.output :=
    fun x => V2_out n C r c i x hL.1 hr hclt hir hout (hbel' x) (h0 x)
  refine ⟨V2 n C r c i, r, hr, hir, least_of_same n C _ hL hD hfun (V2_len n C r c i),
    fun x => (hfun x).trans (hF x), V2_len n C r c i, ?_, ?_, hop, ?_, ?_, ?_⟩
  · intro k' hk'
    rw [V2_gate n C r c i k' hk']
  · rw [V2_top n C r c i (by omega)]
  · intro k' hk'
    exact V2_below n C r c i F hL.1 hr hclt hir hout hbel h0 k' hk'
  · intro a' b' hb' h
    exact V2_cone n C r c i hL.1 hr hclt hcin a' b' hb' h
  · exact V2_no_cone n C r c i hr hir hci huniq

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

lemma card_mem_rho (m r : ℕ) (hr : r < m) (P Q : ℕ → Prop) (S S' : Finset ℕ)
    (hS : ∀ k, k ∈ S ↔ k < m ∧ P k) (hS' : ∀ k, k ∈ S' ↔ k < m ∧ Q k)
    (hPQ : ∀ k', k' < m - 1 → (Q k' ↔ P (rho r k'))) (hPr : ¬ P r) (hQ : ¬ Q (m - 1)) :
    S'.card = S.card := by
  apply Finset.card_bij (fun k' _ => rho r k')
  · intro k' hk'
    rw [hS'] at hk'
    rw [hS]
    have hlt : k' < m - 1 := by
      rcases Nat.lt_or_ge k' (m - 1) with h | h
      · exact h
      · have hk'' : k' = m - 1 := by omega
        rw [hk''] at hk'
        exact absurd hk'.2 hQ
    exact ⟨rho_lt r k' m hr hlt, (hPQ k' hlt).mp hk'.2⟩
  · intro a _ b _ h
    exact rho_inj r h
  · intro k hk
    rw [hS] at hk
    have hne : k ≠ r := fun h => hPr (h ▸ hk.2)
    obtain ⟨k', hk'1, hk'2⟩ := rho_surj r k m hr hk.1 hne
    refine ⟨k', ?_, hk'2⟩
    rw [hS']
    exact ⟨by omega, (hPQ k' hk'1).mpr (hk'2 ▸ hk.2)⟩

lemma junk_eq (n : ℕ) (C C' : Circuit) (F : (Fin n → Bool) → Bool) (r : ℕ)
    (hr : r < C.gates.length)
    (hlen : C'.gates.length = C.gates.length)
    (hops : ∀ k', k' < C.gates.length - 1 → (gateAt C' k').op = (gateAt C (rho r k')).op)
    (htop : (gateAt C' (C.gates.length - 1)).op = GateOp.or)
    (hopr : (gateAt C r).op = GateOp.or)
    (hbelow : ∀ k', k' < C.gates.length - 1 →
        ((∀ x, wv n C' x (n + k') = true → F x = true) ↔
          (∀ x, wv n C x (n + rho r k') = true → F x = true)))
    (S S' : Finset ℕ)
    (hS : ∀ k, k ∈ S ↔ k < C.gates.length ∧ (gateAt C k).op = GateOp.and ∧
      ¬ ∀ x, wv n C x (n + k) = true → F x = true)
    (hS' : ∀ k, k ∈ S' ↔ k < C'.gates.length ∧ (gateAt C' k).op = GateOp.and ∧
      ¬ ∀ x, wv n C' x (n + k) = true → F x = true) :
    S'.card = S.card := by
  rw [hlen] at hS'
  apply card_mem_rho C.gates.length r hr _ _ S S' hS hS'
  · intro k' hk'
    rw [hops k' hk', hbelow k' hk']
  · rintro ⟨h, _⟩
    rw [hopr] at h
    exact absurd h (by simp)
  · rintro ⟨h, _⟩
    rw [htop] at h
    exact absurd h (by simp)


lemma gateAt_mem (C : Circuit) (j : ℕ) (hj : j < C.gates.length) : gateAt C j ∈ C.gates := by
  unfold gateAt
  rw [List.getD_eq_getElem _ _ hj]
  exact List.getElem_mem hj

lemma mem_gateAt (C : Circuit) (g : Gate) (hg : g ∈ C.gates) :
    ∃ j, j < C.gates.length ∧ gateAt C j = g := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
  exact ⟨j, hj, by unfold gateAt; rw [List.getD_eq_getElem _ _ hj]⟩


lemma ao2_of (n : ℕ) (C : Circuit) (h : PEqualNP.TopForm.IsAO2 n C) : AO2 n C := by
  obtain ⟨h1, h2, h3⟩ := h
  intro j hj
  have hm := gateAt_mem C j hj
  exact ⟨h1 _ hm, List.length_eq_two.mp (h3 _ hm), h2 j hj⟩

lemma ao2_to (n : ℕ) (C : Circuit) (h : AO2 n C) : PEqualNP.TopForm.IsAO2 n C := by
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨j, hj, rfl⟩ := mem_gateAt C g hg
    exact (h j hj).1
  · intro j hj
    exact (h j hj).2.2
  · intro g hg
    obtain ⟨j, hj, rfl⟩ := mem_gateAt C g hg
    obtain ⟨a, b, hab⟩ := (h j hj).2.1
    rw [hab]
    rfl

lemma least_glue (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Circuit)
    (hL : PEqualNP.TopForm.IsLeastAO G C) :
    Least n C ∧ ∀ x, wv n C x C.output = graphFun G ∅ x := by
  obtain ⟨h1, h2, h3⟩ := hL
  have hF : ∀ x, wv n C x C.output = graphFun G ∅ x := fun x => congrFun h2 x
  refine ⟨⟨ao2_of n C h1, ?_⟩, hF⟩
  intro D hD hDf
  exact h3 D (ao2_to n D hD) (funext fun x => (hDf x).trans (hF x))

lemma least_glue' (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Circuit)
    (hL : Least n C) (hF : ∀ x, wv n C x C.output = graphFun G ∅ x) :
    PEqualNP.TopForm.IsLeastAO G C := by
  refine ⟨ao2_to n C hL.1, funext hF, ?_⟩
  intro D hD hDf
  exact hL.2 D (ao2_of n D hD) (fun x => (congrFun hDf x).trans (hF x).symm)

lemma exists_true (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.edgeFinset.Nonempty) : ∃ x : Fin n → Bool, graphFun G ∅ x = true := by
  refine ⟨fun _ => true, ?_⟩
  obtain ⟨e, he⟩ := hG
  rw [SimpleGraph.mem_edgeFinset] at he
  revert he
  refine Sym2.inductionOn e ?_
  intro u v he
  have hadj : G.Adj u v := he
  unfold graphFun
  have hd : decide (∃ u v, G.Adj u v ∧ (fun _ : Fin n => true) u = true ∧
      (fun _ : Fin n => true) v = true) = true := decide_eq_true ⟨u, v, hadj, rfl, rfl⟩
  rw [hd]
  simp

lemma mem_junk (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Circuit) (k : ℕ) :
    k ∈ PEqualNP.TopForm.junk G C ↔ k < C.gates.length ∧ (gateAt C k).op = GateOp.and ∧
      ¬ ∀ x, wv n C x (n + k) = true → graphFun G ∅ x = true := by
  unfold PEqualNP.TopForm.junk PEqualNP.TopForm.gatesWhere
  rw [Finset.mem_filter, Finset.mem_range]
  unfold PEqualNP.CleanedNonEdge.IsDirtyAnd PEqualNP.CleanedNonEdge.IsDirty
  constructor
  · rintro ⟨h1, h2, _, x, hx1, hx2⟩
    refine ⟨h1, h2, fun h => ?_⟩
    have h3 := h x hx1
    rw [hx2] at h3
    exact absurd h3 (by simp)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, h1, ?_⟩
    by_contra hne
    apply h3
    intro x hx
    by_contra hF
    exact hne ⟨x, hx, by simpa using hF⟩

open Classical in
lemma main_ind (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.edgeFinset.Nonempty) :
    ∀ k : ℕ, ∀ C : Circuit, PEqualNP.TopForm.IsLeastAO G C →
      ((Finset.range C.gates.length ×ˢ Finset.range C.gates.length).filter
        (fun p : ℕ × ℕ => (gateAt C p.1).op = GateOp.and ∧
          (gateAt C p.2).op = GateOp.and ∧ InCone n C p.1 p.2)).card = k →
      ∃ C' : Circuit, PEqualNP.TopForm.IsLeastAO G C' ∧ C'.size = C.size ∧
        (PEqualNP.TopForm.junk G C').card = (PEqualNP.TopForm.junk G C).card ∧
        PEqualNP.TopForm.TopForm G C' := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro C hC hk
    by_cases htop : PEqualNP.TopForm.TopForm G C
    · exact ⟨C, hC, rfl, rfl, htop⟩
    · have hex : ∃ i j, i < C.gates.length ∧ j < C.gates.length ∧
          (gateAt C i).op = GateOp.and ∧ PEqualNP.TopForm.BelowF G C i ∧
          (gateAt C j).op = GateOp.and ∧ InCone n C i j := by
        by_contra hne
        apply htop
        intro i hi j hj h1 h2 h3 h4
        exact hne ⟨i, j, hi, hj, h1, h2, h3, h4⟩
      obtain ⟨i, j, hi, hj, hopi, hbi, hopj, hcone⟩ := hex
      obtain ⟨hL, hF⟩ := least_glue n G C hC
      obtain ⟨x1, hx1⟩ := exists_true n G hG
      have hout : C.output < n + C.gates.length := out_lt n C x1 (by rw [hF]; exact hx1)
      obtain ⟨C', r, hr, hir, hL', hF', hlen, hops, htop', hopr, hbelow, hcn, hno⟩ :=
        step3_struct n C (graphFun G ∅) hL hF hout i j hbi hcone
      have hlt := pairs_lt n C C' r i j hr hir hlen hops htop' hcn hno hopi hopj hcone
      rw [hk] at hlt
      obtain ⟨C'', h1, h2, h3, h4⟩ := ih _ hlt C' (least_glue' n G C' hL' hF') rfl
      refine ⟨C'', h1, h2.trans hlen, h3.trans ?_, h4⟩
      refine junk_eq n C C' (graphFun G ∅) r hr hlen hops htop' hopr hbelow _ _ ?_ ?_
      · intro k
        exact mem_junk n G C k
      · intro k
        exact mem_junk n G C' k

end A1501
namespace Glue

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

theorem exists_least (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C' : Circuit)
    (h1 : PEqualNP.TopForm.IsAO2 n C') (h2 : circuitFun n C' = graphFun G ∅) :
    ∃ C : Circuit, PEqualNP.TopForm.IsLeastAO G C ∧ C.size ≤ C'.size := by
  classical
  have hex : ∃ k : ℕ, ∃ C : Circuit, PEqualNP.TopForm.IsAO2 n C ∧ circuitFun n C = graphFun G ∅ ∧
      C.size = k := ⟨_, C', h1, h2, rfl⟩
  obtain ⟨C, hC1, hC2, hC3⟩ := Nat.find_spec hex
  refine ⟨C, ⟨hC1, hC2, ?_⟩, ?_⟩
  · intro D hD1 hD2
    rw [hC3]
    exact Nat.find_min' hex ⟨D, hD1, hD2, rfl⟩
  · rw [hC3]
    exact Nat.find_min' hex ⟨C', h1, h2, rfl⟩

end Glue


theorem base4181 : ∀ (x1 : ℕ) (x2 : SimpleGraph (Fin x1)) [x3 : DecidableRel x2.Adj] (x4 : PEqualNP.CircuitLowerBounds.Circuit), x2.edgeFinset.Nonempty → PEqualNP.MetaComplexity.Monotone2 x4 → PEqualNP.MetaComplexity.circuitFun x1 x4 = PEqualNP.MetaComplexity.NestedCover.graphFun x2 ∅ → ∃ (x8 : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.TopForm.IsLeastAO x2 x8 ∧ PEqualNP.TopForm.TopForm x2 x8 ∧ x8.size ≤ x4.size := by
  classical
  intro x1 x2 x3 x4 hne hm hf
  have hf' : ∀ x : Fin x1 → Bool,
      x4.eval (List.ofFn x) = true ↔ ∃ u v : Fin x1, x2.Adj u v ∧ x u = true ∧ x v = true := by
    intro x
    have h : x4.eval (List.ofFn x) = PEqualNP.MetaComplexity.NestedCover.graphFun x2 ∅ x :=
      congrFun hf x
    have hg : PEqualNP.MetaComplexity.NestedCover.graphFun x2 ∅ x =
        Decidable.decide (∃ u v : Fin x1, x2.Adj u v ∧ x u = true ∧ x v = true) := by
      simp [PEqualNP.MetaComplexity.NestedCover.graphFun]
    rw [h, hg, decide_eq_true_iff]
  obtain ⟨C1, hA, hF, hS⟩ :=
    PEqualNP.Outside.L_meta_8935.Normal.A1527.main_aux x1 x2 x3 x4 hm hf'
  obtain ⟨C2, hL2, hS2⟩ := PEqualNP.Outside.L_meta_8935.Normal.Glue.exists_least x1 x2 C1 hA hF
  obtain ⟨C3, hL3, hS3, -, hT3⟩ :=
    PEqualNP.Outside.L_meta_8935.Normal.A1501.main_ind x1 x2 hne _ C2 hL2 rfl
  exact ⟨C3, hL3, hT3, by omega⟩

end PEqualNP.Outside.L_meta_8935.Normal





namespace PEqualNP.Outside.L_meta_8935.Unique

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open PEqualNP.EdgeOwnership PEqualNP.TopForm PEqualNP.ReadK

def stepWire (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
lemma wires_eq_foldl (C : Circuit) (x : List Bool) :
    C.wires x = C.gates.foldl stepWire x := rfl
lemma foldl_length (gs : List Gate) (w : List Bool) :
    (gs.foldl stepWire w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp [stepWire]
    omega
lemma foldl_getD_lt (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (gs.foldl stepWire w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hlt : i < (stepWire w g).length := by simp [stepWire]; omega
    rw [ih (stepWire w g) hlt]
    simp [stepWire, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
lemma getD_ge (w : List Bool) (i : ℕ) (hi : w.length ≤ i) : w.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]
lemma foldl_getD_gate (gs : List Gate) (w : List Bool) (j : ℕ) (hj : j < gs.length) :
    (gs.foldl stepWire w).getD (w.length + j) false =
      (gs[j]).op.eval ((gs[j]).inputs.map fun i =>
        if i < w.length + j then (gs.foldl stepWire w).getD i false else false) := by
  induction gs generalizing w j with
  | nil => simp at hj
  | cons g gs ih =>
    rw [List.foldl_cons]
    cases j with
    | zero =>
      have h1 : w.length < (stepWire w g).length := by simp [stepWire]
      rw [Nat.add_zero, foldl_getD_lt gs (stepWire w g) w.length h1]
      simp only [List.getElem_cons_zero]
      have h2 : (stepWire w g).getD w.length false =
          g.op.eval (g.inputs.map fun i => w.getD i false) := by
        simp [stepWire, List.getD_eq_getElem?_getD]
      rw [h2]
      congr 1
      apply List.map_congr_left
      intro i _
      by_cases hi : i < w.length
      · rw [ite_eq_left hi, foldl_getD_lt gs (stepWire w g) i (by simp [stepWire]; omega)]
        simp [stepWire, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
      · rw [ite_eq_right hi]; exact getD_ge w i (by omega)
    | succ j =>
      have hj' : j < gs.length := by simpa using hj
      have key := ih (stepWire w g) j hj'
      have hl : (stepWire w g).length = w.length + 1 := by simp [stepWire]
      rw [hl] at key
      have e : w.length + (j + 1) = w.length + 1 + j := by omega
      simp only [List.getElem_cons_succ]
      rw [e]
      exact key
def val (C : Circuit) (x : List Bool) (u : ℕ) : Bool := (C.wires x).getD u false
lemma eval_eq_val (C : Circuit) (x : List Bool) : C.eval x = val C x C.output := rfl
lemma gateAt_eq {C : Circuit} {j : ℕ} (hj : j < C.gates.length) : gateAt C j = C.gates[j] := by
  simp [gateAt, List.getD_eq_getElem?_getD, hj]
lemma gateAt_mem {C : Circuit} {j : ℕ} (hj : j < C.gates.length) : gateAt C j ∈ C.gates := by
  rw [gateAt_eq hj]; exact List.getElem_mem hj
lemma val_input {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {u : ℕ} (hu : u < n) :
    val C x u = x.getD u false := by
  unfold val; rw [wires_eq_foldl]; exact foldl_getD_lt _ _ _ (by omega)
lemma val_ge {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {u : ℕ}
    (hu : n + C.gates.length ≤ u) : val C x u = false := by
  unfold val; apply getD_ge; rw [wires_eq_foldl, foldl_length]; omega
lemma val_gate {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {j : ℕ}
    (hj : j < C.gates.length) :
    val C x (n + j) = (gateAt C j).op.eval ((gateAt C j).inputs.map fun i =>
      if i < n + j then val C x i else false) := by
  subst hx
  rw [gateAt_eq hj]
  exact foldl_getD_gate C.gates x j hj
lemma val_or {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {r : ℕ}
    (hr : r < C.gates.length) (hop : (gateAt C r).op = GateOp.or) :
    val C x (n + r) = true ↔ ∃ i ∈ (gateAt C r).inputs, i < n + r ∧ val C x i = true := by
  rw [val_gate hx hr, hop]
  simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id_eq]
  constructor
  · rintro ⟨i, hi, h⟩
    by_cases hlt : i < n + r
    · rw [ite_eq_left hlt] at h; exact ⟨i, hi, hlt, h⟩
    · rw [ite_eq_right hlt] at h; cases h
  · rintro ⟨i, hi, hlt, h⟩
    exact ⟨i, hi, by rw [ite_eq_left hlt]; exact h⟩
lemma val_and {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {r : ℕ}
    (hr : r < C.gates.length) (hop : (gateAt C r).op = GateOp.and) :
    val C x (n + r) = true ↔ ∀ i ∈ (gateAt C r).inputs, i < n + r ∧ val C x i = true := by
  rw [val_gate hx hr, hop]
  simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id_eq]
  constructor
  · intro h i hi
    have h' := h i hi
    by_cases hlt : i < n + r
    · rw [ite_eq_left hlt] at h'; exact ⟨hlt, h'⟩
    · rw [ite_eq_right hlt] at h'; cases h'
  · intro h i hi
    rw [ite_eq_left (h i hi).1]; exact (h i hi).2
lemma val_ofFn {n : ℕ} (C : Circuit) (x : Fin n → Bool) (u : Fin n) :
    val C (List.ofFn x) u.val = x u := by
  rw [val_input (n := n) (by simp) u.isLt]
  simp [List.getD_eq_getElem?_getD]
lemma gateVal_eq_val (n : ℕ) (C : Circuit) (j : ℕ) (x : Fin n → Bool) :
    PEqualNP.EdgeOwnership.gateVal n C j x = val C (List.ofFn x) (n + j) := rfl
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

def reachable (n : ℕ) (C : Circuit) (k : ℕ) : Prop :=
  k < C.gates.length ∧ (n + k = C.output ∨ InCone n C k (C.output - n))

lemma reachable_child {n : ℕ} {C : Circuit} (rb : ReadsBack n C)
    {k j : ℕ} (hk : reachable n C k) (hj : n + j ∈ (gateAt C k).inputs) :
    reachable n C j := by
  have hlt := rb k hk.1 (n + j) hj
  have hbound := hk.1
  refine ⟨by omega, Or.inr ?_⟩
  have hcone : InCone n C j k := (inCone_iff n C j k).2
    ⟨hk.1, j, by omega, hj, Or.inl rfl⟩
  rcases hk.2 with h | h
  · rwa [show C.output - n = k by omega]
  · exact inCone_trans n C j k hcone _ h

lemma cone_reader {n : ℕ} {C : Circuit} {i j : ℕ} (h : InCone n C i j) :
    ∃ k, k < C.gates.length ∧ (k = j ∨ InCone n C k j) ∧
      n + i ∈ (gateAt C k).inputs := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    obtain ⟨hj, k, hkj, hin, rfl | hc⟩ := (inCone_iff n C i j).1 h
    · exact ⟨j, hj, Or.inl rfl, hin⟩
    · obtain ⟨l, hl, rfl | hlc, hread⟩ := ih k hkj hc
      · exact ⟨l, hl, Or.inr ((inCone_iff n C l j).2
          ⟨hj, l, hkj, hin, Or.inl rfl⟩), hread⟩
      · exact ⟨l, hl, Or.inr ((inCone_iff n C l j).2
          ⟨hj, k, hkj, hin, Or.inr hlc⟩), hread⟩

lemma reachable_reader {n : ℕ} {C : Circuit} {i : ℕ}
    (hi : reachable n C i) (hne : i ≠ C.output - n) :
    ∃ k, reachable n C k ∧ n + i ∈ (gateAt C k).inputs := by
  rcases hi.2 with he | hc
  · omega
  · obtain ⟨k, hk, hr | hr, hin⟩ := cone_reader hc
    · have hn : n ≤ C.output := by
        by_contra h
        obtain ⟨_, j, hj, _, _⟩ := (inCone_iff n C i (C.output - n)).1 hc
        omega
      exact ⟨k, ⟨hk, Or.inl (by omega)⟩, hin⟩
    · exact ⟨k, ⟨hk, Or.inr hr⟩, hin⟩

def singletonSupport (n : ℕ) (C : Circuit) (w : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun u => val C (List.ofFn (pairInput u u)) w = true

lemma mem_support {n : ℕ} {C : Circuit} {w : ℕ} {u : Fin n} :
    u ∈ singletonSupport n C w ↔ val C (List.ofFn (pairInput u u)) w = true := by
  simp [singletonSupport]

lemma support_input {n : ℕ} {C : Circuit} (u : Fin n) :
    singletonSupport n C u.val = {u} := by
  ext v
  rw [mem_support, val_ofFn]
  simp [pairInput, eq_comm]

lemma support_or {n : ℕ} {C : Circuit} (rb : ReadsBack n C)
    {k : ℕ} (hk : k < C.gates.length) (hop : (gateAt C k).op = GateOp.or) (u : Fin n) :
    u ∈ singletonSupport n C (n + k) ↔
      ∃ w ∈ (gateAt C k).inputs, u ∈ singletonSupport n C w := by
  simp only [mem_support, val_or (by simp : (List.ofFn (pairInput u u)).length = n) hk hop]
  exact ⟨fun ⟨w, hw, _, ht⟩ => ⟨w, hw, ht⟩, fun ⟨w, hw, ht⟩ => ⟨w, hw, rb k hk w hw, ht⟩⟩

lemma gate_op {C : Circuit} (hm : Monotone2 C) {k : ℕ} (hk : k < C.gates.length) :
    (gateAt C k).op = GateOp.and ∨ (gateAt C k).op = GateOp.or := by
  simpa using (hm _ (gateAt_mem hk)).1

lemma input_card {C : Circuit} (hm : Monotone2 C) {k : ℕ} (hk : k < C.gates.length) :
    (gateAt C k).inputs.toFinset.card ≤ 2 :=
  (List.toFinset_card_le _).trans (hm _ (gateAt_mem hk)).2

noncomputable def births (n : ℕ) (C : Circuit) : Finset ℕ := by
  classical
  exact (Finset.range C.gates.length).filter fun k =>
    reachable n C k ∧ (gateAt C k).op = GateOp.and ∧
      ∃ a b, (gateAt C k).inputs = [a, b] ∧
        (singletonSupport n C a).Nonempty ∧ (singletonSupport n C b).Nonempty

lemma mem_births {n : ℕ} {C : Circuit} {k : ℕ} :
    k ∈ births n C ↔ reachable n C k ∧ (gateAt C k).op = GateOp.and ∧
      ∃ a b, (gateAt C k).inputs = [a, b] ∧
        (singletonSupport n C a).Nonempty ∧ (singletonSupport n C b).Nonempty := by
  classical
  simp only [births, Finset.mem_filter, Finset.mem_range]
  exact ⟨And.right, fun h => ⟨h.1.1, h⟩⟩

def positiveInputs (n : ℕ) (C : Circuit) (k : ℕ) : Finset ℕ := by
  classical
  exact (gateAt C k).inputs.toFinset.filter fun w => (singletonSupport n C w).Nonempty

lemma mem_positiveInputs {n : ℕ} {C : Circuit} {k w : ℕ} :
    w ∈ positiveInputs n C k ↔ w ∈ (gateAt C k).inputs ∧ (singletonSupport n C w).Nonempty := by
  classical
  simp [positiveInputs]

noncomputable def merges (n : ℕ) (C : Circuit) : Finset ℕ := by
  classical
  exact (Finset.range C.gates.length).filter fun k =>
    reachable n C k ∧ (gateAt C k).op = GateOp.or ∧
      1 < (singletonSupport n C (n + k)).card ∧ 1 < (positiveInputs n C k).card

lemma mem_merges {n : ℕ} {C : Circuit} {k : ℕ} :
    k ∈ merges n C ↔ reachable n C k ∧ (gateAt C k).op = GateOp.or ∧
      1 < (singletonSupport n C (n + k)).card ∧ 1 < (positiveInputs n C k).card := by
  classical
  simp only [merges, Finset.mem_filter, Finset.mem_range]
  exact ⟨And.right, fun h => ⟨h.1.1, h⟩⟩

-- Each reachable wire with empty singleton support other than the output
-- is read by some reachable gate. Counting these reads pays for connecting
-- the edge-producing AND gates, even when the circuit shares subcircuits.
lemma gate_budget {n : ℕ} {C : Circuit} (hm : Monotone2 C) (rb : ReadsBack n C)
    (hclean : ∀ k, reachable n C k → (gateAt C k).op = GateOp.and →
      singletonSupport n C (n + k) = ∅) :
    2 * (births n C).card + (merges n C).card ≤ C.size + 1 := by
  classical
  let R := (Finset.range C.gates.length).filter (reachable n C)
  let Z := R.filter fun k => singletonSupport n C (n + k) = ∅
  let D := fun k => (gateAt C k).inputs.toFinset.filter fun w =>
    n ≤ w ∧ singletonSupport n C w = ∅
  let E := fun k => (D k).image fun w => w - n
  have hR (k) : k ∈ R ↔ reachable n C k := by
    simp only [R, Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun h => ⟨h.1, h⟩⟩
  have hZ (k) : k ∈ Z ↔ k ∈ R ∧ singletonSupport n C (n + k) = ∅ := Finset.mem_filter
  have hread : Z.erase (C.output - n) ⊆ R.biUnion E := by
    intro j hj
    obtain ⟨hne, hz⟩ := Finset.mem_erase.1 hj
    obtain ⟨k, hk, hin⟩ := reachable_reader ((hR j).1 ((hZ j).1 hz).1) hne
    refine Finset.mem_biUnion.2 ⟨k, (hR k).2 hk, Finset.mem_image.2 ⟨n + j, ?_, by omega⟩⟩
    exact Finset.mem_filter.2 ⟨List.mem_toFinset.2 hin, by omega, ((hZ j).1 hz).2⟩
  have hsum : Z.card ≤ (∑ k ∈ R, (D k).card) + 1 := by
    calc
      Z.card ≤ (Z.erase (C.output - n)).card + 1 := by
        by_cases h : C.output - n ∈ Z
        · exact Nat.le_of_eq (Finset.card_erase_add_one h).symm
        · rw [Finset.erase_eq_of_notMem h]; omega
      _ ≤ (R.biUnion E).card + 1 := Nat.add_le_add_right (Finset.card_le_card hread) _
      _ ≤ (∑ k ∈ R, (E k).card) + 1 := Nat.add_le_add_right Finset.card_biUnion_le _
      _ ≤ _ := Nat.add_le_add_right (Finset.sum_le_sum fun _ _ => Finset.card_image_le) _
  have hlocal : ∀ k ∈ R, (D k).card + 2 * (if k ∈ births n C then 1 else 0) +
      (if k ∈ merges n C then 1 else 0) ≤ 1 + (if k ∈ Z then 1 else 0) := by
    intro k hk
    have hr := (hR k).1 hk
    have hdp : Disjoint (D k) (positiveInputs n C k) := by
      rw [Finset.disjoint_left]
      intro w hd hp
      have he := (Finset.mem_filter.1 hd).2.2
      simpa [he] using (mem_positiveInputs.1 hp).2
    have hcap : (D k).card + (positiveInputs n C k).card ≤ 2 := by
      rw [← Finset.card_union_of_disjoint hdp]
      exact (Finset.card_le_card (Finset.union_subset
        (Finset.filter_subset _ _) (Finset.filter_subset _ _))).trans (input_card hm hr.1)
    by_cases hb : k ∈ births n C
    · obtain ⟨_, hop, a, b, hab, ha, hb'⟩ := mem_births.1 hb
      have hz := (hZ k).2 ⟨hk, hclean k hr hop⟩
      have hl : k ∉ merges n C := by
        intro h
        have hh := (mem_merges.1 h).2.1
        rw [hop] at hh
        cases hh
      have hd : D k = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.2
        intro w hw
        have hw' := Finset.mem_filter.1 hw
        have hh : w = a ∨ w = b := by simpa [hab] using hw'.1
        rcases hh with rfl | rfl
        · simp [hw'.2.2] at ha
        · simp [hw'.2.2] at hb'
      simp [hb, hz, hl, hd]
    · by_cases hl : k ∈ merges n C
      · have hpos := (mem_merges.1 hl).2.2.2
        simp only [hb, hl, ite_false, ite_true, Nat.mul_zero, Nat.add_zero]
        split_ifs <;> omega
      · by_cases hz : k ∈ Z
        · simp only [hb, hl, hz, ite_false, ite_true, Nat.mul_zero, Nat.add_zero]
          omega
        · have hs : (singletonSupport n C (n + k)).Nonempty :=
            Finset.nonempty_iff_ne_empty.2 fun h => hz ((hZ k).2 ⟨hk, h⟩)
          have hop : (gateAt C k).op = GateOp.or :=
            (gate_op hm hr.1).resolve_left fun h => hs.ne_empty (hclean k hr h)
          obtain ⟨u, hu⟩ := hs
          obtain ⟨w, hw, huw⟩ := (support_or rb hr.1 hop u).1 hu
          have hpos := Finset.card_pos.2 ⟨w, mem_positiveInputs.2 ⟨hw, u, huw⟩⟩
          simp only [hb, hl, hz, ite_false, Nat.mul_zero, Nat.add_zero]
          omega
  have count (T : Finset ℕ) (hT : T ⊆ R) :
      (∑ k ∈ R, if k ∈ T then 1 else 0) = T.card := by
    rw [← Finset.card_filter]
    congr 1
    ext k
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun h => ⟨hT h, h⟩⟩
  have hB : births n C ⊆ R := fun _ h => (hR _).2 (mem_births.1 h).1
  have hL : merges n C ⊆ R := fun _ h => (hR _).2 (mem_merges.1 h).1
  have h := Finset.sum_le_sum hlocal
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    count _ hB, count _ hL, Finset.sum_add_distrib,
    count Z (Finset.filter_subset _ _)] at h
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
  have hRc : R.card ≤ C.size := by
    change R.card ≤ C.gates.length
    exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  omega

noncomputable def mergePool {n : ℕ} (C : Circuit) (G : SimpleGraph (Fin n))
    (c : Fin n) (m : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range m).filter fun k => k ∈ merges n C ∧
    ∀ v ∈ singletonSupport n C (n + k), G.Adj c v

lemma mem_mergePool {n : ℕ} {C : Circuit} {G : SimpleGraph (Fin n)} {c : Fin n}
    {m k : ℕ} : k ∈ mergePool C G c m ↔ k < m ∧ k ∈ merges n C ∧
      ∀ v ∈ singletonSupport n C (n + k), G.Adj c v := by
  classical
  simp [mergePool]

-- Expand the largest root with wide singleton support into its positive inputs.
-- A two-input expansion can add one root and is charged to that OR gate.
lemma leaf_budget {n : ℕ} {C : Circuit} {G : SimpleGraph (Fin n)} {c : Fin n}
    (hm : Monotone2 C) (rb : ReadsBack n C)
    (hclean : ∀ k, reachable n C k → (gateAt C k).op = GateOp.and →
      singletonSupport n C (n + k) = ∅)
    (m : ℕ) (roots : Finset ℕ)
    (hvalid : ∀ w ∈ roots, w < n ∨ reachable n C (w - n))
    (hadj : ∀ w ∈ roots, ∀ v ∈ singletonSupport n C w, G.Adj c v)
    (hbound : ∀ w ∈ roots, 1 < (singletonSupport n C w).card → w < n + m) :
    (roots.biUnion (singletonSupport n C)).card ≤ roots.card + (mergePool C G c m).card := by
  classical
  induction m generalizing roots with
  | zero =>
    have hsmall : ∀ w ∈ roots, (singletonSupport n C w).card ≤ 1 := by
      intro w hw
      by_contra! hb
      have hw' := hbound w hw hb
      have hs := support_input (C := C) (⟨w, by omega⟩ : Fin n)
      simp [hs] at hb
    calc
      _ ≤ ∑ w ∈ roots, (singletonSupport n C w).card := Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ roots, 1 := Finset.sum_le_sum hsmall
      _ = _ := by simp [mergePool]
  | succ m ih =>
    have hpool : mergePool C G c m ⊆ mergePool C G c (m + 1) := by
      intro k hk
      obtain ⟨hk, hh⟩ := mem_mergePool.1 hk
      exact mem_mergePool.2 ⟨by omega, hh⟩
    by_cases htop : n + m ∈ roots ∧ 1 < (singletonSupport n C (n + m)).card
    · obtain ⟨hmem, hlarge⟩ := htop
      have hr : reachable n C m := by
        rcases hvalid _ hmem with h | h
        · omega
        · simpa using h
      have hor : (gateAt C m).op = GateOp.or := (gate_op hm hr.1).resolve_left fun h => by
        simp [hclean m hr h] at hlarge
      let P := positiveInputs n C m
      let T := roots.erase (n + m) ∪ P
      have hback : ∀ w ∈ P, w < n + m :=
        fun w hw => rb m hr.1 w (mem_positiveInputs.1 hw).1
      have hup : ∀ w ∈ P, singletonSupport n C w ⊆ singletonSupport n C (n + m) := by
        intro w hw u hu
        exact (support_or rb hr.1 hor u).2 ⟨w, (mem_positiveInputs.1 hw).1, hu⟩
      have hTvalid : ∀ w ∈ T, w < n ∨ reachable n C (w - n) := by
        intro w hw
        rcases Finset.mem_union.1 hw with hw | hw
        · exact hvalid _ (Finset.mem_of_mem_erase hw)
        · by_cases hn : w < n
          · exact Or.inl hn
          · exact Or.inr (reachable_child rb hr (by
              rw [show n + (w - n) = w by omega]
              exact (mem_positiveInputs.1 hw).1))
      have hTadj : ∀ w ∈ T, ∀ v ∈ singletonSupport n C w, G.Adj c v := by
        intro w hw v hv
        rcases Finset.mem_union.1 hw with hw | hw
        · exact hadj _ (Finset.mem_of_mem_erase hw) v hv
        · exact hadj _ hmem v (hup _ hw hv)
      have hTbound : ∀ w ∈ T, 1 < (singletonSupport n C w).card → w < n + m := by
        intro w hw hcard
        rcases Finset.mem_union.1 hw with hw | hw
        · have hlt := hbound w (Finset.mem_of_mem_erase hw) hcard
          have hne := (Finset.mem_erase.1 hw).1
          omega
        · exact hback w hw
      have hsub : roots.biUnion (singletonSupport n C) ⊆ T.biUnion (singletonSupport n C) := by
        intro u hu
        obtain ⟨w, hw, huw⟩ := Finset.mem_biUnion.1 hu
        by_cases he : w = n + m
        · subst w
          obtain ⟨a, ha, hua⟩ := (support_or rb hr.1 hor u).1 huw
          exact Finset.mem_biUnion.2 ⟨a, Finset.mem_union_right _
            (mem_positiveInputs.2 ⟨ha, u, hua⟩), hua⟩
        · exact Finset.mem_biUnion.2 ⟨w, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨he, hw⟩), huw⟩
      have hfirst := (Finset.card_le_card hsub).trans (ih T hTvalid hTadj hTbound)
      have hTcard := Finset.card_union_le (roots.erase (n + m)) P
      have herase := Finset.card_erase_add_one hmem
      have hPc : P.card ≤ 2 := (Finset.card_filter_le _ _).trans (input_card hm hr.1)
      by_cases hp : 1 < P.card
      · have hnew : m ∈ mergePool C G c (m + 1) := mem_mergePool.2
          ⟨by omega, mem_merges.2 ⟨hr, hor, hlarge, hp⟩, hadj _ hmem⟩
        have hn : m ∉ mergePool C G c m := fun h => (Nat.lt_irrefl m) (mem_mergePool.1 h).1
        have hsubpool : insert m (mergePool C G c m) ⊆ mergePool C G c (m + 1) :=
          Finset.insert_subset_iff.2 ⟨hnew, hpool⟩
        have hinc := Finset.card_le_card hsubpool
        rw [Finset.card_insert_of_notMem hn] at hinc
        change T.card ≤ (roots.erase (n + m)).card + P.card at hTcard
        omega
      · have hinc := Finset.card_le_card hpool
        change T.card ≤ (roots.erase (n + m)).card + P.card at hTcard
        omega
    · have hnew : ∀ w ∈ roots, 1 < (singletonSupport n C w).card → w < n + m := by
        intro w hw hw'
        have hlt := hbound w hw hw'
        have hne : w ≠ n + m := fun he => htop ⟨he ▸ hw, he ▸ hw'⟩
        omega
      have hfirst := ih roots hvalid hadj hnew
      have hinc := Finset.card_le_card hpool
      omega

lemma pair_mono {n : ℕ} {C : Circuit} (hm : Monotone2 C)
    {x y : Fin n → Bool} (hxy : ∀ u, x u = true → y u = true) :
    ∀ w, val C (List.ofFn x) w = true → val C (List.ofFn y) w = true := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw
    by_cases hinput : w < n
    · let u : Fin n := ⟨w, hinput⟩
      change val C (List.ofFn x) u.val = true at hw
      change val C (List.ofFn y) u.val = true
      rw [val_ofFn] at *
      exact hxy u hw
    · have hwlt : w < n + C.gates.length := by
        by_contra! h
        rw [val_ge (by simp : (List.ofFn x).length = n) h] at hw
        cases hw
      obtain ⟨k, rfl⟩ : ∃ k, w = n + k := ⟨w - n, by omega⟩
      have hk : k < C.gates.length := by omega
      rcases gate_op hm hk with hop | hop
      · apply (val_and (by simp) hk hop).2
        intro i hi
        obtain ⟨hlt, ht⟩ := (val_and (by simp) hk hop).1 hw i hi
        exact ⟨hlt, ih i hlt ht⟩
      · obtain ⟨i, hi, hlt, ht⟩ := (val_or (by simp) hk hop).1 hw
        exact (val_or (by simp) hk hop).2 ⟨i, hi, hlt, ih i hlt ht⟩

lemma crossing {n : ℕ} {C : Circuit} {G : SimpleGraph (Fin n)}
    (hm : Monotone2 C) (rb : ReadsBack n C)
    (hsafe : ∀ k, reachable n C k → (gateAt C k).op = GateOp.and →
      ∀ u v, gateVal n C k (pairInput u v) = true → G.Adj u v)
    {k a b : ℕ} (hk : reachable n C k) (hop : (gateAt C k).op = GateOp.and)
    (hab : (gateAt C k).inputs = [a,b]) :
    ∀ u ∈ singletonSupport n C a, ∀ v ∈ singletonSupport n C b, G.Adj u v := by
  intro u hu v hv
  apply hsafe k hk hop u v
  rw [gateVal_eq_val]
  apply (val_and (by simp) hk.1 hop).2
  intro w hw
  refine ⟨rb k hk.1 w hw, ?_⟩
  have hw' : w = a ∨ w = b := by simpa [hab] using hw
  rcases hw' with rfl | rfl
  · exact pair_mono hm (by intro i; simp [pairInput]; exact Or.inl) _ (mem_support.1 hu)
  · exact pair_mono hm (by intro i; simp [pairInput]; exact Or.inr) _ (mem_support.1 hv)

lemma birth_route {n : ℕ} {C : Circuit} (hm : Monotone2 C) (rb : ReadsBack n C)
    (hclean : ∀ k, reachable n C k → (gateAt C k).op = GateOp.and →
      singletonSupport n C (n + k) = ∅)
    (hempty : ∀ k, reachable n C k → (gateAt C k).op = GateOp.and →
      gateVal n C k (fun _ => false) = false)
    (u v : Fin n) :
    ∀ w, (w < n ∨ reachable n C (w - n)) → val C (List.ofFn (pairInput u v)) w = true →
      (∃ k ∈ births n C, ∀ a ∈ (gateAt C k).inputs,
        u ∈ singletonSupport n C a ∨ v ∈ singletonSupport n C a) ∨
      u ∈ singletonSupport n C w ∨ v ∈ singletonSupport n C w := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw ht
    by_cases hi : w < n
    · let t : Fin n := ⟨w, hi⟩
      change val C (List.ofFn (pairInput u v)) t.val = true at ht
      change _ ∨ u ∈ singletonSupport n C t.val ∨ v ∈ singletonSupport n C t.val
      rw [val_ofFn] at ht
      rw [support_input]
      have he : t = u ∨ t = v := of_decide_eq_true ht
      exact Or.inr (he.imp (fun h => Finset.mem_singleton.2 h.symm) (fun h => Finset.mem_singleton.2 h.symm))
    · obtain ⟨k, rfl⟩ : ∃ k, w = n + k := ⟨w - n, by omega⟩
      have hk : reachable n C k := by simpa using hw.resolve_left hi
      have sub (a) (ha : a ∈ (gateAt C k).inputs)
          (ht' : val C (List.ofFn (pairInput u v)) a = true) := by
        apply ih a (rb k hk.1 a ha) _ ht'
        by_cases hn : a < n
        · exact Or.inl hn
        · exact Or.inr (reachable_child rb hk (by rwa [show n + (a - n) = a by omega]))
      rcases gate_op hm hk.1 with hop | hop
      · by_cases hborn : ∃ k ∈ births n C, ∀ a ∈ (gateAt C k).inputs,
            u ∈ singletonSupport n C a ∨ v ∈ singletonSupport n C a
        · exact Or.inl hborn
        · have hone : ∀ a ∈ (gateAt C k).inputs,
              u ∈ singletonSupport n C a ∨ v ∈ singletonSupport n C a :=
            fun a ha => (sub a ha ((val_and (by simp) hk.1 hop).1 ht a ha).2).resolve_left hborn
          have hno (t : Fin n) : ¬ ∀ a ∈ (gateAt C k).inputs, t ∈ singletonSupport n C a := by
            intro h
            have hh := (val_and (by simp) hk.1 hop).2 (fun a ha => ⟨rb k hk.1 a ha,
              mem_support.1 (h a ha)⟩ : ∀ a ∈ (gateAt C k).inputs,
                a < n + k ∧ val C (List.ofFn (pairInput t t)) a = true)
            have hs := mem_support.2 hh
            simp [hclean k hk hop] at hs
          have hlen := (hm _ (gateAt_mem hk.1)).2
          generalize he : (gateAt C k).inputs = l at hlen
          cases l with
          | nil =>
            have hz := hempty k hk hop
            rw [gateVal_eq_val, (show val C (List.ofFn (fun _ : Fin n => false)) (n + k) = true from
              (val_and (by simp) hk.1 hop).2 (by simp [he]))] at hz
            cases hz
          | cons a as =>
            cases as with
            | nil =>
              rcases hone a (by simp [he]) with ha | ha
              · exact (hno u (by simpa [he] using ha)).elim
              · exact (hno v (by simpa [he] using ha)).elim
            | cons b bs =>
              have hb0 : bs = [] := List.length_eq_zero_iff.1 (by simp only [List.length_cons] at hlen; omega)
              subst bs
              have nonemp (a) (ha : a ∈ (gateAt C k).inputs) :
                  (singletonSupport n C a).Nonempty := by
                rcases hone a ha with hu | hv
                · exact ⟨u, hu⟩
                · exact ⟨v, hv⟩
              exact Or.inl ⟨k, mem_births.2 ⟨hk, hop, a, b, he,
                nonemp a (by simp [he]), nonemp b (by simp [he])⟩, hone⟩
      · obtain ⟨a, ha, _, ht'⟩ := (val_or (by simp) hk.1 hop).1 ht
        rcases sub a ha ht' with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl ((support_or rb hk.1 hop u).2 ⟨a, ha, h⟩))
        · exact Or.inr (Or.inr ((support_or rb hk.1 hop v).2 ⟨a, ha, h⟩))

lemma birth_star {n : ℕ} {C : Circuit} {G : SimpleGraph (Fin n)}
    (hm : Monotone2 C) (rb : ReadsBack n C)
    (hsafe : ∀ k, reachable n C k → (gateAt C k).op = GateOp.and →
      ∀ u v, gateVal n C k (pairInput u v) = true → G.Adj u v)
    (hcommon : ∀ c d v w : Fin n, c ≠ d → v ≠ w →
      G.Adj c v → G.Adj c w → G.Adj d v → G.Adj d w → False)
    {k : ℕ} (hk : k ∈ births n C) :
    ∃ (c : Fin n) (w : ℕ), w ∈ (gateAt C k).inputs ∧
      (∀ v ∈ singletonSupport n C w, G.Adj c v) ∧
      ∀ u v : Fin n, (∀ a ∈ (gateAt C k).inputs,
        u ∈ singletonSupport n C a ∨ v ∈ singletonSupport n C a) →
        (u = c ∧ v ∈ singletonSupport n C w) ∨ (v = c ∧ u ∈ singletonSupport n C w) := by
  obtain ⟨hr, hop, a, b, hab, ha, hb⟩ := mem_births.1 hk
  have hex := crossing hm rb hsafe hr hop hab
  have hsmall : (singletonSupport n C a).card ≤ 1 ∨ (singletonSupport n C b).card ≤ 1 := by
    by_contra! h
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.1 h.1
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 h.2
    exact hcommon u v x y huv hxy (hex u hu x hx) (hex u hu y hy) (hex v hv x hx) (hex v hv y hy)
  have star (s w : ℕ) (hs : (singletonSupport n C s).Nonempty)
      (hcard : (singletonSupport n C s).card ≤ 1)
      (hsin : s ∈ (gateAt C k).inputs) (hwin : w ∈ (gateAt C k).inputs)
      (hcross : ∀ u ∈ singletonSupport n C s, ∀ v ∈ singletonSupport n C w, G.Adj u v) :
      ∃ (c : Fin n) (w : ℕ), w ∈ (gateAt C k).inputs ∧
        (∀ v ∈ singletonSupport n C w, G.Adj c v) ∧
        ∀ u v : Fin n, (∀ a ∈ (gateAt C k).inputs,
          u ∈ singletonSupport n C a ∨ v ∈ singletonSupport n C a) →
          (u = c ∧ v ∈ singletonSupport n C w) ∨ (v = c ∧ u ∈ singletonSupport n C w) := by
    obtain ⟨c, hc⟩ := hs
    have heq : ∀ t ∈ singletonSupport n C s, t = c :=
      fun t ht => Finset.card_le_one.1 hcard t ht c hc
    refine ⟨c, w, hwin, hcross c hc, ?_⟩
    intro u v h
    rcases h s hsin with hu | hv
    · left
      refine ⟨heq u hu, (h w hwin).resolve_left fun hw => ?_⟩
      exact G.irrefl (hcross u hu u hw)
    · right
      refine ⟨heq v hv, (h w hwin).resolve_right fun hw => ?_⟩
      exact G.irrefl (hcross v hv v hw)
  rcases hsmall with h | h
  · exact star a b ha h (by simp [hab]) (by simp [hab]) hex
  · exact star b a hb h (by simp [hab]) (by simp [hab]) (fun u hu v hv => (hex v hv u hu).symm)

def edgeKey {n : ℕ} (c v : Fin n) : Fin n × Fin n := (min c v, max c v)

lemma edgeKey_comm {n : ℕ} (c v : Fin n) : edgeKey c v = edgeKey v c := by
  simp only [edgeKey, min_comm c v, max_comm c v]

lemma graph_budget {n : ℕ} {C : Circuit} (G : SimpleGraph (Fin n)) (seed : Fin n)
    (hm : Monotone2 C) (rb : ReadsBack n C)
    (hsafe : ∀ k, reachable n C k → (gateAt C k).op = GateOp.and →
      ∀ u v, gateVal n C k (pairInput u v) = true → G.Adj u v)
    (hempty : ∀ k, reachable n C k → (gateAt C k).op = GateOp.and →
      gateVal n C k (fun _ => false) = false)
    (hcommon : ∀ c d v w : Fin n, c ≠ d → v ≠ w →
      G.Adj c v → G.Adj c w → G.Adj d v → G.Adj d w → False)
    (hout : singletonSupport n C C.output = ∅)
    (hpair : ∀ u v, G.Adj u v → C.eval (List.ofFn (pairInput u v)) = true)
    (E : Finset (Fin n × Fin n))
    (hE : ∀ p ∈ E, G.Adj p.1 p.2 ∧ p.1 ≤ p.2) :
    ∃ T : Finset (Fin n), (∀ u v, G.Adj u v → u ∈ T ∨ v ∈ T) ∧
      T.card ≤ (births n C).card ∧ E.card + (births n C).card ≤ C.size + 1 := by
  classical
  have hclean (k) (hk : reachable n C k) (hop : (gateAt C k).op = GateOp.and) :
      singletonSupport n C (n + k) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.2
    intro u hu
    exact G.irrefl (hsafe k hk hop u u (mem_support.1 hu))
  let B := births n C
  let star (k : ℕ) (hk : k ∈ B) := birth_star hm rb hsafe hcommon hk
  let c (k : ℕ) := if hk : k ∈ B then (star k hk).choose else seed
  let w (k : ℕ) := if hk : k ∈ B then (star k hk).choose_spec.choose else 0
  have choose_spec (k) (hk : k ∈ B) :
    w k ∈ (gateAt C k).inputs ∧
      (∀ v ∈ singletonSupport n C (w k), G.Adj (c k) v) ∧
      ∀ u v : Fin n, (∀ a ∈ (gateAt C k).inputs,
        u ∈ singletonSupport n C a ∨ v ∈ singletonSupport n C a) →
        (u = c k ∧ v ∈ singletonSupport n C (w k)) ∨ (v = c k ∧ u ∈ singletonSupport n C (w k)) := by
    simpa only [c, w, dite_eq_left hk] using (star k hk).choose_spec.choose_spec
  have cover (u v) (huv : G.Adj u v) :
      ∃ k ∈ B, (u = c k ∧ v ∈ singletonSupport n C (w k)) ∨
        (v = c k ∧ u ∈ singletonSupport n C (w k)) := by
    have hv := hpair u v huv
    rw [eval_eq_val] at hv
    have hl : C.output < n + C.gates.length := by
      by_contra! hh
      rw [val_ge (by simp : (List.ofFn (pairInput u v)).length = n) hh] at hv
      cases hv
    have hn : n ≤ C.output := by
      by_contra! hh
      have he := support_input (C := C) (⟨C.output, hh⟩ : Fin n)
      rw [hout] at he
      exact (Finset.singleton_nonempty _).ne_empty he.symm
    have hr : reachable n C (C.output - n) := ⟨by omega, Or.inl (by omega)⟩
    rcases birth_route hm rb hclean hempty u v C.output (Or.inr hr) hv with h | h
    · obtain ⟨k, hk, ha⟩ := h
      exact ⟨k, hk, (choose_spec k hk).2.2 u v ha⟩
    · simp [hout] at h
  let T := B.image c
  let fiber (u : Fin n) := B.filter fun k => c k = u
  let roots (u : Fin n) := (fiber u).image w
  let leaves (u : Fin n) := (roots u).biUnion (singletonSupport n C)
  have hcov : ∀ u v, G.Adj u v → u ∈ T ∨ v ∈ T := by
    intro u v huv
    obtain ⟨k, hk, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ := cover u v huv
    · exact Or.inl (Finset.mem_image_of_mem c hk)
    · exact Or.inr (Finset.mem_image_of_mem c hk)
  have hEsub : E ⊆ T.biUnion (fun t => (leaves t).image (edgeKey t)) := by
    rintro ⟨u, v⟩ hp
    obtain ⟨huv, huv'⟩ := hE _ hp
    obtain ⟨k, hk, h⟩ := cover u v huv
    have hroot : w k ∈ roots (c k) := Finset.mem_image_of_mem w (Finset.mem_filter.2 ⟨hk, rfl⟩)
    refine Finset.mem_biUnion.2 ⟨c k, Finset.mem_image_of_mem c hk, ?_⟩
    have hkey : edgeKey u v = (u, v) := by simp [edgeKey, min_eq_left huv', max_eq_right huv']
    rcases h with ⟨he, h⟩ | ⟨he, h⟩
    · exact Finset.mem_image.2 ⟨v, Finset.mem_biUnion.2 ⟨w k, hroot, h⟩, by rwa [← he]⟩
    · exact Finset.mem_image.2 ⟨u, Finset.mem_biUnion.2 ⟨w k, hroot, h⟩, by rwa [← he, edgeKey_comm]⟩
  have hleaf (t : Fin n) : (leaves t).card ≤ (fiber t).card +
      (mergePool C G t C.gates.length).card := by
    have hr (a) (ha : a ∈ roots t) : ∃ k ∈ B, c k = t ∧ w k = a := by
      obtain ⟨k, hk, he⟩ := Finset.mem_image.1 ha
      exact ⟨k, (Finset.mem_filter.1 hk).1, (Finset.mem_filter.1 hk).2, he⟩
    have h := leaf_budget (G := G) (c := t) hm rb hclean C.gates.length (roots t) (by
      intro a ha
      obtain ⟨k, hk, _, rfl⟩ := hr a ha
      by_cases hn : w k < n
      · exact Or.inl hn
      · apply Or.inr
        exact reachable_child rb (mem_births.1 hk).1 (by
          rw [show n + (w k - n) = w k by omega]
          exact (choose_spec k hk).1)) (by
      intro a ha v hv
      obtain ⟨k, hk, rfl, rfl⟩ := hr a ha
      exact (choose_spec k hk).2.1 v hv) (by
      intro a ha _
      obtain ⟨k, hk, _, rfl⟩ := hr a ha
      have hk' := (mem_births.1 hk).1.1
      have := rb k hk' (w k) (choose_spec k hk).1
      omega)
    exact h.trans (Nat.add_le_add_right Finset.card_image_le _)
  have hdisjFib : (T : Set (Fin n)).PairwiseDisjoint fiber := by
    intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro k hka hkb
    exact hab ((Finset.mem_filter.1 hka).2.symm.trans (Finset.mem_filter.1 hkb).2)
  have hsumB : (∑ t ∈ T, (fiber t).card) = B.card := by
    rw [← Finset.card_biUnion hdisjFib]
    congr 1
    ext k
    constructor
    · intro hk
      obtain ⟨_, _, hf⟩ := Finset.mem_biUnion.1 hk
      exact (Finset.mem_filter.1 hf).1
    · intro hk
      exact Finset.mem_biUnion.2 ⟨c k, Finset.mem_image_of_mem c hk, Finset.mem_filter.2 ⟨hk, rfl⟩⟩
  have hdisjPool : (T : Set (Fin n)).PairwiseDisjoint (fun t => mergePool C G t C.gates.length) := by
    intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro k hka hkb
    obtain ⟨_, hk, ha⟩ := mem_mergePool.1 hka
    have hb := (mem_mergePool.1 hkb).2.2
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.1 (mem_merges.1 hk).2.2.1
    exact hcommon a b u v hab huv (ha u hu) (ha v hv) (hb u hu) (hb v hv)
  have hsumL : (∑ t ∈ T, (mergePool C G t C.gates.length).card) ≤ (merges n C).card := by
    rw [← Finset.card_biUnion hdisjPool]
    apply Finset.card_le_card
    intro k hk
    obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.1 hk
    exact (mem_mergePool.1 ht).2.1
  have hEL : E.card ≤ B.card + (merges n C).card := by
    calc
      _ ≤ (T.biUnion fun t => (leaves t).image (edgeKey t)).card := Finset.card_le_card hEsub
      _ ≤ ∑ t ∈ T, ((leaves t).image (edgeKey t)).card := Finset.card_biUnion_le
      _ ≤ ∑ t ∈ T, (leaves t).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ ≤ ∑ t ∈ T, ((fiber t).card + (mergePool C G t C.gates.length).card) :=
        Finset.sum_le_sum fun t _ => hleaf t
      _ ≤ _ := by rw [Finset.sum_add_distrib, hsumB]; exact Nat.add_le_add_left hsumL _
  have hgate := gate_budget hm rb hclean
  change 2 * B.card + (merges n C).card ≤ C.size + 1 at hgate
  exact ⟨T, hcov, Finset.card_image_le, by change E.card + B.card ≤ C.size + 1; omega⟩

private lemma no_four_cycle {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hNoC4 : NoFourCycle G) {a b w1 w2 : Fin n} (hab : a ≠ b) (hw : w1 ≠ w2)
    (haw1 : G.Adj a w1) (haw2 : G.Adj a w2) (hbw1 : G.Adj b w1) (hbw2 : G.Adj b w2) : False := by
  have hle : (Finset.univ.filter fun w => G.Adj a w ∧ G.Adj b w).card ≤ 1 := hNoC4 a b hab
  have h1 : w1 ∈ Finset.univ.filter fun w => G.Adj a w ∧ G.Adj b w := by
    simp [haw1, hbw1]
  have h2 : w2 ∈ Finset.univ.filter fun w => G.Adj a w ∧ G.Adj b w := by
    simp [haw2, hbw2]
  have hgt : 1 < (Finset.univ.filter fun w => G.Adj a w ∧ G.Adj b w).card :=
    Finset.one_lt_card.mpr ⟨w1, h1, w2, h2, hw⟩
  omega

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

private lemma inputs_eq_pair {n : ℕ} {C : Circuit} (hAO : IsAO2 n C)
    {j : ℕ} (hj : j < C.gates.length) :
    (gateAt C j).inputs = [opnd C j 0, opnd C j 1] := by
  have hmem : gateAt C j ∈ C.gates := by
    unfold gateAt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    exact List.getElem_mem hj
  have hlen : (gateAt C j).inputs.length = 2 := hAO.2.2 _ hmem
  unfold opnd
  rcases h : (gateAt C j).inputs with _ | ⟨x, _ | ⟨y, _ | _⟩⟩
  · simp [h] at hlen
  · simp [h] at hlen
  · simp
  · simp [h] at hlen

private lemma opnd_mem_inputs {n : ℕ} {C : Circuit} (hAO : IsAO2 n C)
    {j : ℕ} (hj : j < C.gates.length) (b : Fin 2) :
    opnd C j b ∈ (gateAt C j).inputs := by
  rw [inputs_eq_pair hAO hj]
  fin_cases b <;> simp

private lemma opnd_lt {n : ℕ} {C : Circuit} (hAO : IsAO2 n C)
    {j : ℕ} (hj : j < C.gates.length) (b : Fin 2) :
    opnd C j b < n + j :=
  hAO.2.1 j hj _ (opnd_mem_inputs hAO hj b)

private lemma mem_insertNew {A : List (List ℕ)} {u v : List ℕ} :
    v ∈ insertNew A u ↔ v ∈ A ∨ v = u := by
  unfold insertNew
  split_ifs with h
  · constructor
    · intro hv; exact Or.inl hv
    · rintro (hv | rfl)
      · exact hv
      · exact h
  · simp

private lemma mem_foldl_insertNew {l acc : List (List ℕ)} {v : List ℕ} :
    v ∈ l.foldl insertNew acc ↔ v ∈ acc ∨ v ∈ l := by
  induction l generalizing acc with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih, mem_insertNew]
    tauto

private lemma mem_andStep {k : ℕ} {A B : List (List ℕ)} {v : List ℕ} :
    v ∈ andStep k A B ↔ ∃ u ∈ A, ∃ w ∈ B, v = capAdd k u w := by
  unfold andStep
  rw [mem_foldl_insertNew]
  simp only [List.not_mem_nil, false_or, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨u, hu, w, hw, rfl⟩
    exact ⟨u, hu, w, hw, rfl⟩
  · rintro ⟨u, hu, w, hw, rfl⟩
    exact ⟨u, hu, w, hw, rfl⟩

private lemma readVectors_length (C : Circuit) (n : ℕ) (S : List ℕ) (k : ℕ) :
    (readVectors C n S k).length = n + C.gates.length := by
  unfold readVectors
  rw [foldl_append_length, List.length_map, List.length_range]

private lemma readVectors_getD_ge (C : Circuit) (n : ℕ) (S : List ℕ) (k : ℕ)
    {w : ℕ} (hw : n + C.gates.length ≤ w) :
    (readVectors C n S k).getD w [] = [] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]
  · rfl
  · rw [readVectors_length]; exact hw

private lemma readVectors_getD_lt (C : Circuit) (n : ℕ) (S : List ℕ) (k : ℕ)
    {w : ℕ} (hw : w < n) :
    (readVectors C n S k).getD w [] = leafVectors S k w := by
  unfold readVectors
  have hlt : w < ((List.range n).map (leafVectors S k)).length := by
    rw [List.length_map, List.length_range]; exact hw
  rw [foldl_append_getD_lt _ C.gates ((List.range n).map (leafVectors S k)) [] w hlt]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  simp

private lemma readVectors_getD_gate {n : ℕ} {C : Circuit} (hAO : IsAO2 n C)
    (S : List ℕ) (k : ℕ) {j : ℕ} (hj : j < C.gates.length) :
    (readVectors C n S k).getD (n + j) [] =
      let ins := (gateAt C j).inputs.map fun i => (readVectors C n S k).getD i []
      match (gateAt C j).op with
      | GateOp.or => ins.foldl (fun acc A => A.foldl insertNew acc) []
      | GateOp.and => ins.foldl (andStep k) [S.map fun _ => 0]
      | _ => [] := by
  let step : List (List (List ℕ)) → Gate → List (List ℕ) := fun R g =>
    match g.op with
    | GateOp.or => (g.inputs.map fun i => R.getD i []).foldl (fun acc A => A.foldl insertNew acc) []
    | GateOp.and => (g.inputs.map fun i => R.getD i []).foldl (andStep k) [S.map fun _ => 0]
    | _ => []
  have hrv : readVectors C n S k =
      C.gates.foldl (fun R g => R ++ [step R g]) ((List.range n).map (leafVectors S k)) := rfl
  rw [hrv]
  have hgate := foldl_append_getD_gate step
    C.gates ((List.range n).map (leafVectors S k)) [] j hj ⟨GateOp.or, []⟩
  rw [List.length_map, List.length_range] at hgate
  rw [hgate]
  have hmap :
      (gateAt C j).inputs.map (fun i =>
        ((C.gates.take j).foldl (fun R g => R ++ [step R g])
          ((List.range n).map (leafVectors S k))).getD i []) =
      (gateAt C j).inputs.map (fun i =>
        (C.gates.foldl (fun R g => R ++ [step R g])
          ((List.range n).map (leafVectors S k))).getD i []) := by
    apply List.map_congr_left
    intro i hi
    have hilt : i < ((List.range n).map (leafVectors S k)).length + j := by
      rw [List.length_map, List.length_range]
      exact hAO.2.1 j hj i hi
    exact foldl_append_take_getD step C.gates ((List.range n).map (leafVectors S k)) [] j i
      (Nat.le_of_lt hj) hilt
  change (match (gateAt C j).op with
    | GateOp.or =>
      ((gateAt C j).inputs.map fun i => _).foldl (fun acc (A : List (List ℕ)) => A.foldl insertNew acc) []
    | GateOp.and =>
      ((gateAt C j).inputs.map fun i => _).foldl (andStep k) [S.map fun _ => 0]
    | _ => []) = _
  rw [hmap]

private lemma mem_readVectors_or {n : ℕ} {C : Circuit} (hAO : IsAO2 n C)
    (S : List ℕ) (k : ℕ) {j : ℕ} (hj : j < C.gates.length)
    (hop : (gateAt C j).op = GateOp.or) (v : List ℕ) :
    v ∈ (readVectors C n S k).getD (n + j) [] ↔
      v ∈ (readVectors C n S k).getD (opnd C j 0) [] ∨
      v ∈ (readVectors C n S k).getD (opnd C j 1) [] := by
  rw [readVectors_getD_gate hAO S k hj, hop, inputs_eq_pair hAO hj]
  simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
  rw [mem_foldl_insertNew, mem_foldl_insertNew]
  simp

private lemma mem_readVectors_and {n : ℕ} {C : Circuit} (hAO : IsAO2 n C)
    (S : List ℕ) (k : ℕ) {j : ℕ} (hj : j < C.gates.length)
    (hop : (gateAt C j).op = GateOp.and) (v : List ℕ) :
    v ∈ (readVectors C n S k).getD (n + j) [] ↔
      ∃ u0 ∈ (readVectors C n S k).getD (opnd C j 0) [],
      ∃ u1 ∈ (readVectors C n S k).getD (opnd C j 1) [],
        v = capAdd k (capAdd k (S.map fun _ => 0) u0) u1 := by
  rw [readVectors_getD_gate hAO S k hj, hop, inputs_eq_pair hAO hj]
  simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
  rw [mem_andStep]
  constructor
  · rintro ⟨t, ht, u1, hu1, rfl⟩
    rw [mem_andStep] at ht
    rcases ht with ⟨z, hz, u0, hu0, rfl⟩
    rw [List.mem_singleton] at hz
    subst hz
    exact ⟨u0, hu0, u1, hu1, rfl⟩
  · rintro ⟨u0, hu0, u1, hu1, rfl⟩
    refine ⟨capAdd k (S.map fun _ => 0) u0, ?_, u1, hu1, rfl⟩
    rw [mem_andStep]
    exact ⟨S.map fun _ => 0, List.mem_singleton_self _, u0, hu0, rfl⟩

private lemma readVectors_pair_inv {n : ℕ} {C : Circuit} (hAO : IsAO2 n C)
    {p q : Fin n} (hpq : p ≠ q) :
    ∀ w : ℕ, ∀ v ∈ (readVectors C n [p.val, q.val] 1).getD w [],
      ∃ a b : ℕ, v = [a, b] ∧ a ≤ 2 ∧ b ≤ 2 ∧ 1 ≤ a + b := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro v hv
    by_cases hlt : w < n
    · rw [readVectors_getD_lt C n [p.val, q.val] 1 hlt] at hv
      unfold leafVectors at hv
      split_ifs at hv with hmem
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        simp only [List.mem_singleton, List.map_cons, List.map_nil] at hv
        rcases hmem with rfl | rfl
        · have hne : q.val ≠ p.val := fun h => hpq (Fin.ext h.symm)
          simp only [ite_true, hne, ite_false] at hv
          exact ⟨1, 0, hv, by omega, by omega, by omega⟩
        · have hne : p.val ≠ q.val := fun h => hpq (Fin.ext h)
          simp only [hne, ite_false, ite_true] at hv
          exact ⟨0, 1, hv, by omega, by omega, by omega⟩
      · simp at hv
    · by_cases hge : n + C.gates.length ≤ w
      · rw [readVectors_getD_ge C n [p.val, q.val] 1 hge] at hv
        simp at hv
      · set j := w - n
        have hw : w = n + j := by omega
        have hj : j < C.gates.length := by omega
        have hmem : gateAt C j ∈ C.gates := by
          unfold gateAt
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
          exact List.getElem_mem hj
        rw [hw] at hv
        rcases hAO.1 _ hmem with hop | hop
        · rw [mem_readVectors_and hAO [p.val, q.val] 1 hj hop] at hv
          rcases hv with ⟨u0, hu0, u1, hu1, rfl⟩
          rcases ih _ (hw ▸ opnd_lt hAO hj 0) u0 hu0 with ⟨a0, b0, rfl, ha0, hb0, hs0⟩
          rcases ih _ (hw ▸ opnd_lt hAO hj 1) u1 hu1 with ⟨a1, b1, rfl, ha1, hb1, hs1⟩
          refine ⟨min (min (0 + a0) 2 + a1) 2, min (min (0 + b0) 2 + b1) 2, ?_,
            Nat.min_le_right _ _, Nat.min_le_right _ _, by omega⟩
          simp [capAdd]
        · rw [mem_readVectors_or hAO [p.val, q.val] 1 hj hop] at hv
          rcases hv with h0 | h1
          · exact ih _ (hw ▸ opnd_lt hAO hj 0) v h0
          · exact ih _ (hw ▸ opnd_lt hAO hj 1) v h1

private def edgeTrue {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → Bool) : Prop :=
  ∃ u v, G.Adj u v ∧ x u = true ∧ x v = true

private lemma graph_true {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {x : Fin n → Bool} : graphFun G ∅ x = true ↔ edgeTrue G x := by
  simp [graphFun, edgeTrue]

private lemma edge_true_pair {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n} :
    edgeTrue G (pairInput u v) ↔ G.Adj u v := by
  constructor
  · rintro ⟨a, b, hab, ha, hb⟩
    simp only [pairInput, decide_eq_true_eq] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (G.irrefl hab).elim
    · exact hab
    · exact hab.symm
    · exact (G.irrefl hab).elim
  · intro h
    exact ⟨u, v, h, by simp [pairInput], by simp [pairInput]⟩

private def dirty {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (C : Circuit) (j : ℕ) : Prop :=
  (gateAt C j).op = GateOp.and ∧ ¬ BelowF G C j

private def badHit {n : ℕ} (G : SimpleGraph (Fin n)) (C : Circuit)
    (j : ℕ) (p : Fin n × Fin n) : Prop :=
  G.Adj p.1 p.2 ∧ readsAtMost C n [p.1.val, p.2.val] 1 = false ∧
    gateVal n C j (pairInput p.1 p.2) = true

private noncomputable def selectEdge {n : ℕ} (G : SimpleGraph (Fin n)) (C : Circuit)
    (fallback : Fin n × Fin n) (j : ℕ) : Fin n × Fin n := by
  classical
  exact if h : ∃ p, badHit G C j p then h.choose else fallback

private lemma select_hit {n : ℕ} {G : SimpleGraph (Fin n)} {C : Circuit}
    {fallback : Fin n × Fin n} {j : ℕ} {p : Fin n × Fin n}
    (h : badHit G C j p) : badHit G C j (selectEdge G C fallback j) := by
  classical
  have hex : ∃ p, badHit G C j p := ⟨p, h⟩
  simpa only [selectEdge, dite_eq_left hex] using hex.choose_spec

private lemma select_adj {n : ℕ} {G : SimpleGraph (Fin n)} {C : Circuit}
    {fallback : Fin n × Fin n} (hf : G.Adj fallback.1 fallback.2) (j : ℕ) :
    G.Adj (selectEdge G C fallback j).1 (selectEdge G C fallback j).2 := by
  classical
  by_cases h : ∃ p, badHit G C j p
  · exact (select_hit (fallback := fallback) h.choose_spec).1
  · simpa only [selectEdge, dite_eq_right h] using hf

-- Keep each gate index and replace a dirty AND by a test for its selected edge.
private noncomputable def repair {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (C : Circuit) (pick : ℕ → Fin n × Fin n) : Circuit := by
  classical
  exact ⟨(List.range C.gates.length).map fun j =>
    if dirty G C j then ⟨GateOp.and, [(pick j).1.val, (pick j).2.val]⟩ else gateAt C j,
    C.output⟩

private lemma repair_len {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (C : Circuit) (pick : ℕ → Fin n × Fin n) :
    (repair G C pick).gates.length = C.gates.length := by
  simp [repair]

private lemma repair_gate {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {C : Circuit} (pick : ℕ → Fin n × Fin n) {j : ℕ} (hj : j < C.gates.length) :
    gateAt (repair G C pick) j =
      @ite Gate (dirty G C j) (Classical.propDecidable _)
        ⟨GateOp.and, [(pick j).1.val, (pick j).2.val]⟩ (gateAt C j) := by
  classical
  have hj' : j < (repair G C pick).gates.length := by rwa [repair_len]
  rw [gateAt_eq hj']
  simp [repair]

private lemma repair_ao {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {C : Circuit} (hC : IsAO2 n C) (pick : ℕ → Fin n × Fin n) :
    IsAO2 n (repair G C pick) := by
  classical
  have hgate (j : ℕ) (hj : j < (repair G C pick).gates.length) :
      ((gateAt (repair G C pick) j).op = GateOp.and ∨
        (gateAt (repair G C pick) j).op = GateOp.or) ∧
      (gateAt (repair G C pick) j).inputs.length = 2 ∧
      ∀ w ∈ (gateAt (repair G C pick) j).inputs, w < n + j := by
    rw [repair_len] at hj
    rw [repair_gate pick hj]
    split_ifs
    · refine ⟨Or.inl rfl, rfl, ?_⟩
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · have := (pick j).1.isLt
        omega
      · have := (pick j).2.isLt
        omega
    · exact ⟨hC.1 _ (gateAt_mem hj), hC.2.2 _ (gateAt_mem hj), hC.2.1 j hj⟩
  refine ⟨?_, fun j hj => (hgate j hj).2.2, ?_⟩
  · intro g hg
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
    rw [← gateAt_eq hj]
    exact (hgate j hj).1
  · intro g hg
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
    rw [← gateAt_eq hj]
    exact (hgate j hj).2.1

private lemma repair_kept {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {C : Circuit} (pick : ℕ → Fin n × Fin n) {j : ℕ} (hj : j < C.gates.length)
    (h : ¬ dirty G C j) : gateAt (repair G C pick) j = gateAt C j := by
  classical
  rw [repair_gate pick hj, ite_eq_right h]

private lemma repair_replaced_val {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {C : Circuit} (pick : ℕ → Fin n × Fin n) {j : ℕ} (hj : j < C.gates.length)
    (hd : dirty G C j) (x : Fin n → Bool) :
    val (repair G C pick) (List.ofFn x) (n + j) = true ↔
      x (pick j).1 = true ∧ x (pick j).2 = true := by
  classical
  have hj' : j < (repair G C pick).gates.length := by rwa [repair_len]
  have hg := (repair_gate (G := G) pick hj).trans (ite_eq_left hd)
  rw [val_and (by simp) hj' (congrArg Gate.op hg), hg]
  have h₁ : (pick j).1.val < n + j := by have := (pick j).1.isLt; omega
  have h₂ : (pick j).2.val < n + j := by have := (pick j).2.isLt; omega
  simp [h₁, h₂, val_ofFn]

private lemma repair_compare {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {C : Circuit} (hC : IsAO2 n C) (pick : ℕ → Fin n × Fin n)
    (x : Fin n → Bool) (forward : Bool)
    (hreplaced : ∀ j < C.gates.length, dirty G C j →
      if forward then
        val C (List.ofFn x) (n + j) = true → val (repair G C pick) (List.ofFn x) (n + j) = true
      else
        val (repair G C pick) (List.ofFn x) (n + j) = true → val C (List.ofFn x) (n + j) = true) :
    ∀ w : ℕ, if forward then
      val C (List.ofFn x) w = true → val (repair G C pick) (List.ofFn x) w = true
    else
      val (repair G C pick) (List.ofFn x) w = true → val C (List.ofFn x) w = true := by
  let D := repair G C pick
  let xs := List.ofFn x
  have hl : D.gates.length = C.gates.length := repair_len G C pick
  have hx : xs.length = n := List.length_ofFn
  have transfer (A B : Circuit) (heq : A.gates.length = C.gates.length)
      (heq' : B.gates.length = C.gates.length)
      (hkeep : ∀ j < C.gates.length, ¬ dirty G C j →
        gateAt A j = gateAt C j ∧ gateAt B j = gateAt C j)
      (hchange : ∀ j < C.gates.length, dirty G C j →
        val A xs (n + j) = true → val B xs (n + j) = true) :
      ∀ w, val A xs w = true → val B xs w = true := by
    intro w
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      intro ht
      by_cases hi : w < n
      · rwa [val_input hx hi, ← val_input (C := A) hx hi]
      by_cases hj : w < n + C.gates.length
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hi)
        have hj' : j < C.gates.length := by omega
        by_cases hd : dirty G C j
        · exact hchange j hj' hd ht
        obtain ⟨ha, hb⟩ := hkeep j hj' hd
        have hjA : j < A.gates.length := by rwa [heq]
        have hjB : j < B.gates.length := by rwa [heq']
        rcases hC.1 _ (gateAt_mem hj') with op | op
        · rw [val_and hx hjA (by rwa [ha]), ha] at ht
          rw [val_and hx hjB (by rwa [hb]), hb]
          exact fun i hi => ⟨(ht i hi).1, ih i (ht i hi).1 (ht i hi).2⟩
        · rw [val_or hx hjA (by rwa [ha]), ha] at ht
          rw [val_or hx hjB (by rwa [hb]), hb]
          obtain ⟨i, hi, hlt, hv⟩ := ht
          exact ⟨i, hi, hlt, ih i hlt hv⟩
      · rw [val_ge hx (by omega)] at ht
        cases ht
  cases forward
  · exact transfer D C hl rfl (fun j hj hn => ⟨repair_kept pick hj hn, rfl⟩) hreplaced
  · exact transfer C D rfl hl (fun j hj hn => ⟨rfl, repair_kept pick hj hn⟩) hreplaced

-- With at most two leaves, an AND can occur only at a wire below the graph function.
-- At that AND, each operand has a one-leaf witness.
private lemma repair_read_vector {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {C : Circuit} (hC : IsAO2 n C) (pick : ℕ → Fin n × Fin n)
    {u v : Fin n} (hne : u ≠ v) :
    ∀ w a b : ℕ, a ≤ 1 → b ≤ 1 →
      [a, b] ∈ (readVectors C n [u.val, v.val] 1).getD w [] →
      (a + b ≤ 1 ∨ ∀ x : Fin n → Bool, val C (List.ofFn x) w = true → graphFun G ∅ x = true) →
      val (repair G C pick) (List.ofFn (pairInput u v)) w = true := by
  let D := repair G C pick
  let xs := List.ofFn (pairInput u v)
  have hx : xs.length = n := List.length_ofFn
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro a b ha hb hv hsafe
    by_cases hi : w < n
    · rw [readVectors_getD_lt C n _ 1 hi] at hv
      unfold leafVectors at hv
      split_ifs at hv with he
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> simp [val_ofFn, pairInput]
      · simp at hv
    by_cases hj : w < n + C.gates.length
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hi)
      have hj' : j < C.gates.length := by omega
      have hjD : j < D.gates.length := by rwa [repair_len]
      rcases hC.1 _ (gateAt_mem hj') with hop | hop
      · rw [mem_readVectors_and hC _ _ hj' hop] at hv
        obtain ⟨x, hxv, y, hyv, hsum⟩ := hv
        have h0 := opnd_lt hC hj' 0
        have h1 := opnd_lt hC hj' 1
        obtain ⟨a₀, b₀, rfl, ha₀, hb₀, hn₀⟩ := readVectors_pair_inv hC hne _ _ hxv
        obtain ⟨a₁, b₁, rfl, ha₁, hb₁, hn₁⟩ := readVectors_pair_inv hC hne _ _ hyv
        simp only [capAdd, List.map_cons, List.map_nil, List.zipWith_cons_cons,
          List.zipWith_nil_right, List.cons.injEq, and_true] at hsum
        have htotal : a = a₀ + a₁ ∧ b = b₀ + b₁ := by omega
        have hbelow : BelowF G C j := by
          intro z hz
          exact (hsafe.resolve_left (by omega)) z hz
        have hg : gateAt D j = gateAt C j :=
          repair_kept pick hj' (fun hd => hd.2 hbelow)
        change val D xs (n + j) = true
        rw [val_and hx hjD (by rwa [hg]), hg, inputs_eq_pair hC hj']
        intro i hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl
        · exact ⟨h0, ih _ h0 a₀ b₀ (by omega) (by omega) hxv (Or.inl (by omega))⟩
        · exact ⟨h1, ih _ h1 a₁ b₁ (by omega) (by omega) hyv (Or.inl (by omega))⟩
      · rw [mem_readVectors_or hC _ _ hj' hop] at hv
        have hg : gateAt D j = gateAt C j :=
          repair_kept pick hj' (fun hd => by cases hop.symm.trans hd.1)
        change val D xs (n + j) = true
        rw [val_or hx hjD (by rwa [hg]), hg]
        have step (k : Fin 2) (hk : [a, b] ∈
            (readVectors C n [u.val, v.val] 1).getD (opnd C j k) []) :
            ∃ i ∈ (gateAt C j).inputs, i < n + j ∧ val D xs i = true := by
          have hm := opnd_mem_inputs hC hj' k
          have lt := opnd_lt hC hj' k
          refine ⟨_, hm, lt, ih _ lt a b ha hb hk (hsafe.imp_right ?_)⟩
          intro h x hval
          exact h x ((val_or (by simp) hj' hop).2 ⟨_, hm, lt, hval⟩)
        exact hv.elim (step 0) (step 1)
    · rw [readVectors_getD_ge C n _ 1 (by omega)] at hv
      simp at hv

private lemma repair_read_one {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {C : Circuit} (hC : IsAO2 n C) (pick : ℕ → Fin n × Fin n)
    (hc : circuitFun n C = graphFun G ∅) {u v : Fin n} (hne : u ≠ v)
    (hread : readsAtMost C n [u.val, v.val] 1 = true) :
    circuitFun n (repair G C pick) (pairInput u v) = true := by
  obtain ⟨l, hl, hle⟩ := List.any_eq_true.1 hread
  obtain ⟨a, b, rfl, _, _, _⟩ := readVectors_pair_inv hC hne _ _ hl
  have hbound : a ≤ 1 ∧ b ≤ 1 := by simpa using hle
  exact repair_read_vector hC pick hne _ _ _ hbound.1 hbound.2 hl (Or.inr (by
    intro x hx
    rw [← hc]
    exact hx))

-- On a graph-false input every replaced gate is false. On a bad edge, uniqueness
-- preserves each dirty gate that was true. The read-vector argument handles the other edges.
private lemma repaired_graph {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {C : Circuit} (hC : IsAO2 n C) (hc : circuitFun n C = graphFun G ∅)
    (fallback : Fin n × Fin n) (hf : G.Adj fallback.1 fallback.2)
    (hu : ∀ j < C.gates.length, dirty G C j →
      ∀ p q, badHit G C j p → badHit G C j q → s(p.1, p.2) = s(q.1, q.2)) :
    let pick := selectEdge G C fallback
    let D := repair G C pick
    (∀ j < D.gates.length, (gateAt D j).op = GateOp.and → BelowF G D j) ∧
    (∀ u v, G.Adj u v → circuitFun n D (pairInput u v) = true) ∧
    (∀ x : Fin n → Bool, circuitFun n D x = true → graphFun G ∅ x = true) := by
  intro pick D
  have hp : ∀ j, G.Adj (pick j).1 (pick j).2 := select_adj hf
  have hreflect (x : Fin n → Bool) (hn : graphFun G ∅ x ≠ true) (w : ℕ) :
      val D (List.ofFn x) w = true → val C (List.ofFn x) w = true :=
    repair_compare hC pick x false (by
      intro j hj hd hval
      have hpv := (repair_replaced_val pick hj hd x).1 hval
      exact (hn (graph_true.2 ⟨_, _, hp j, hpv.1, hpv.2⟩)).elim) w
  refine ⟨?_, ?_, ?_⟩
  · intro j hj hop x hv
    have hj' : j < C.gates.length := by rwa [repair_len] at hj
    by_cases hd : dirty G C j
    · have h := (repair_replaced_val pick hj' hd x).1 hv
      exact graph_true.2 ⟨_, _, hp j, h.1, h.2⟩
    · have hop' : (gateAt C j).op = GateOp.and := by
        rwa [repair_kept pick hj' hd] at hop
      by_contra hn
      have hbelow : BelowF G C j := by
        by_contra h
        exact hd ⟨hop', h⟩
      exact hn (hbelow x (hreflect x hn (n + j) hv))
  · intro u v huv
    cases hread : readsAtMost C n [u.val, v.val] 1
    · have htrue : circuitFun n C (pairInput u v) = true := by
        rw [hc]
        exact graph_true.2 (edge_true_pair.2 huv)
      exact repair_compare hC pick (pairInput u v) true (by
        intro j hj hd hv
        have hhit : badHit G C j (u, v) := ⟨huv, hread, hv⟩
        have hs : s((pick j).1, (pick j).2) = s(u, v) :=
          hu j hj hd _ _ (select_hit (fallback := fallback) hhit) hhit
        apply (repair_replaced_val pick hj hd _).2
        rcases Sym2.eq_iff.1 hs with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp [h₁, h₂, pairInput]
      ) C.output htrue
    · exact repair_read_one hC pick hc (G.ne_of_adj huv) hread
  · intro x hx
    by_contra hn
    have h := hreflect x hn C.output hx
    change circuitFun n C x = true at h
    rw [hc] at h
    exact hn h

private lemma sorted_edges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∃ E : Finset (Fin n × Fin n), E.card = G.edgeFinset.card ∧
      ∀ p ∈ E, G.Adj p.1 p.2 ∧ p.1 ≤ p.2 := by
  let E := Finset.univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2 ∧ p.1 ≤ p.2
  refine ⟨E, ?_, fun p hp => (Finset.mem_filter.1 hp).2⟩
  apply Finset.card_bij (fun p _ => s(p.1, p.2))
  · exact fun p hp => SimpleGraph.mem_edgeFinset.2 (Finset.mem_filter.1 hp).2.1
  · intro a ha b hb hab
    rcases Sym2.eq_iff.1 hab with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Prod.ext h₁ h₂
    · have hle₁ := (Finset.mem_filter.1 ha).2.2
      have hle₂ := (Finset.mem_filter.1 hb).2.2
      have he : b.1 = b.2 := le_antisymm hle₂ (by rwa [h₁, h₂] at hle₁)
      exact Prod.ext (h₁.trans he.symm) (h₂.trans he)
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have h := SimpleGraph.mem_edgeFinset.1 he
      rcases le_total u v with huv | hvu
      · exact ⟨(u, v), Finset.mem_filter.2 ⟨Finset.mem_univ _, h, huv⟩, rfl⟩
      · exact ⟨(v, u), Finset.mem_filter.2 ⟨Finset.mem_univ _, h.symm, hvu⟩, Sym2.eq_swap⟩

private lemma main_bound {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (C : Circuit) (hfour : NoFourCycle G) (hne : G.edgeFinset.Nonempty)
    (hC : IsAO2 n C) (hc : circuitFun n C = graphFun G ∅)
    (hu : ∀ j < C.gates.length, dirty G C j →
      ∀ p q, badHit G C j p → badHit G C j q → s(p.1, p.2) = s(q.1, q.2)) :
    ∃ T : Finset (Fin n), G.IsVertexCover ↑T ∧ G.edgeFinset.card + T.card ≤ C.size + 1 := by
  classical
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with
  | _ u v =>
    have hadj := SimpleGraph.mem_edgeFinset.1 he
    let pick := selectEdge G C (u, v)
    let D := repair G C pick
    have hD : IsAO2 n D := repair_ao hC pick
    obtain ⟨hclean, hpair, hfun⟩ := repaired_graph hC hc (u, v) hadj hu
    have hm : Monotone2 D := by
      intro g hg
      exact ⟨by simpa using hD.1 g hg, (hD.2.2 g hg).le⟩
    obtain ⟨E, hcard, hE⟩ := sorted_edges G
    obtain ⟨T, hcover, hT, hbound⟩ := graph_budget (C := D) G u hm hD.2.1
      (fun j hj hop a b ht => edge_true_pair.1 (graph_true.1 (hclean j hj.1 hop _ ht)))
      (by
        intro j hj hop
        cases h : gateVal n D j (fun _ => false)
        · rfl
        · obtain ⟨a, b, hab, ha, hb⟩ := graph_true.1 (hclean j hj.1 hop _ h)
          cases ha)
      (fun _ _ _ _ => no_four_cycle hfour)
      (by
        apply Finset.eq_empty_iff_forall_notMem.2
        intro a ha
        have hh : circuitFun n D (pairInput a a) = true := mem_support.1 ha
        exact G.irrefl (edge_true_pair.1 (graph_true.1 (hfun _ hh))))
      hpair E hE
    refine ⟨T, ?_, ?_⟩
    · exact hcover
    · have hlen : D.size = C.size := repair_len G C pick
      omega

end PEqualNP.Outside.L_meta_8935.Unique

theorem PEqualNP.Outside.L_meta_8935.Unique :
∀ (x1 : ℕ) (x2 : SimpleGraph (Fin x1)) [x3 : DecidableRel x2.Adj] (x4 : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.TopForm.NoFourCycle x2 → x2.edgeFinset.Nonempty → PEqualNP.TopForm.IsAO2 x1 x4 → PEqualNP.MetaComplexity.circuitFun x1 x4 = PEqualNP.MetaComplexity.NestedCover.graphFun x2 ∅ → (¬∃ x9 < x4.size, (PEqualNP.MetaComplexity.NestedCover.gateAt x4 x9).op = PEqualNP.CircuitLowerBounds.GateOp.and ∧ ¬PEqualNP.TopForm.BelowF x2 x4 x9 ∧ ∃ (x10 : Fin x1) (x11 : Fin x1) (x12 : Fin x1) (x13 : Fin x1), x2.Adj x10 x11 ∧ x2.Adj x12 x13 ∧ s(x10, x11) ≠ s(x12, x13) ∧ PEqualNP.ReadK.readsAtMost x4 x1 [↑x10, ↑x11] (1 : ℕ) = Bool.false ∧ PEqualNP.ReadK.readsAtMost x4 x1 [↑x12, ↑x13] (1 : ℕ) = Bool.false ∧ PEqualNP.EdgeOwnership.gateVal x1 x4 x9 (PEqualNP.EdgeOwnership.pairInput x10 x11) = Bool.true ∧ PEqualNP.EdgeOwnership.gateVal x1 x4 x9 (PEqualNP.EdgeOwnership.pairInput x12 x13) = Bool.true) → ∃ (x10 : Finset (Fin x1)), x2.IsVertexCover ↑x10 ∧ x2.edgeFinset.card + x10.card ≤ x4.size + (1 : ℕ) := by
  intro n G _ C hfour hne hC hc hbad
  apply PEqualNP.Outside.L_meta_8935.Unique.main_bound G C hfour hne hC hc
  intro j hj hd p q hp hq
  by_contra h
  exact hbad ⟨j, hj, hd.1, hd.2, p.1, p.2, q.1, q.2,
    hp.1, hq.1, h, hp.2.1, hq.2.1, hp.2.2, hq.2.2⟩

namespace PEqualNP.Outside.L_meta_8935
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open PEqualNP.TopForm PEqualNP.ReadK PEqualNP.EdgeOwnership
abbrev Posted : Prop := ∀ (x1 : ℕ) (x2 : SimpleGraph (Fin x1)) [x3 : DecidableRel x2.Adj] (x4 : PEqualNP.CircuitLowerBounds.Circuit), x2.IsBipartite → ¬x2.IsAcyclic → PEqualNP.TopForm.NoFourCycle x2 → PEqualNP.TopForm.IsLeastAO x2 x4 → PEqualNP.TopForm.TopForm x2 x4 → (∃ x10 < x4.size, (PEqualNP.MetaComplexity.NestedCover.gateAt x4 x10).op = PEqualNP.CircuitLowerBounds.GateOp.and ∧ ¬PEqualNP.TopForm.BelowF x2 x4 x10 ∧ ∃ (x11 : Fin x1) (x12 : Fin x1) (x13 : Fin x1) (x14 : Fin x1), x2.Adj x11 x12 ∧ x2.Adj x13 x14 ∧ s(x11, x12) ≠ s(x13, x14) ∧ PEqualNP.ReadK.readsAtMost x4 x1 [↑x11, ↑x12] (1 : ℕ) = Bool.false ∧ PEqualNP.ReadK.readsAtMost x4 x1 [↑x13, ↑x14] (1 : ℕ) = Bool.false ∧ PEqualNP.EdgeOwnership.gateVal x1 x4 x10 (PEqualNP.EdgeOwnership.pairInput x11 x12) = Bool.true ∧ PEqualNP.EdgeOwnership.gateVal x1 x4 x10 (PEqualNP.EdgeOwnership.pairInput x13 x14) = Bool.true) → ∃ (x11 : Finset (Fin x1)), x2.IsVertexCover ↑x11 ∧ x2.edgeFinset.card + x11.card ≤ x4.size + (1 : ℕ)

def failureWitness {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Circuit) : Prop :=
  ∃ j<C.size, (gateAt C j).op=.and ∧ ¬BelowF G C j ∧
    ∃ a b c d : Fin n, G.Adj a b ∧ G.Adj c d ∧ s(a,b)≠s(c,d) ∧
      readsAtMost C n [a.val,b.val] 1=false ∧ readsAtMost C n [c.val,d.val] 1=false ∧
      gateVal n C j (pairInput a b)=true ∧ gateVal n C j (pairInput c d)=true

def Price : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Circuit),
  G.IsBipartite → ¬G.IsAcyclic → NoFourCycle G → G.edgeFinset.Nonempty →
  Monotone2 C → circuitFun n C=graphFun G ∅ →
  ∃ S : Finset (Fin n), G.IsVertexCover ↑S ∧ G.edgeFinset.card+S.card≤C.size+1

theorem exactEquivalence : Posted ↔ Price := by
  constructor
  · intro post n G _ C bip cyc four nonempty hm hc
    obtain ⟨D,least,form,small⟩ := Normal.base4181 n G C nonempty hm hc
    by_cases h : failureWitness G D
    · obtain ⟨T,cov,sz⟩ := post n G D bip cyc four least form h
      exact ⟨T,cov,by omega⟩
    · obtain ⟨T,cov,sz⟩ := Unique n G D four nonempty least.1 least.2.1 h
      exact ⟨T,cov,by omega⟩
  · intro price n G _ C bip cyc four least form wit
    have ne : G.edgeFinset.Nonempty := by
      obtain ⟨_,_,_,_,a,b,_,_,ab,_⟩ := wit
      exact ⟨s(a,b),SimpleGraph.mem_edgeFinset.mpr ab⟩
    have hm : Monotone2 C := by
      intro g hg
      exact ⟨by simpa using least.1.1 g hg, (least.1.2.2 g hg).le⟩
    exact price n G C bip cyc four ne hm least.2.1

end PEqualNP.Outside.L_meta_8935



namespace PEqualNP.Outside.L_meta_3525

open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds
open SimpleGraph

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = wiresFrom C.gates x := rfl

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

theorem final_gates (v : List Bool) (k o0 o1 : ℕ) (hk : k < v.length) (h0 : o0 < v.length)
    (h1 : o1 < v.length) :
    (wiresFrom [⟨GateOp.not, [k]⟩, ⟨GateOp.and, [v.length, o0]⟩, ⟨GateOp.and, [k, o1]⟩,
      ⟨GateOp.or, [v.length + 1, v.length + 2]⟩] v).getD (v.length + 3) false
      = ((!(v.getD k false) && v.getD o0 false) || (v.getD k false && v.getD o1 false)) := by
  have A : ∀ (t : List Bool) (i : ℕ), i < v.length → (v ++ t)[i]?.getD false = v[i]?.getD false := by
    intro t i h; rw [List.getElem?_append_left h]
  simp [wiresFrom, GateOp.eval, A _ _ hk, A _ _ h0, A _ _ h1]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem shannon (k : ℕ) : ∀ (f : (Fin k → Bool) → Bool) (m : ℕ), k ≤ m →
    ∃ (gs : List Gate) (out : ℕ), (∀ g ∈ gs, Ok g) ∧ gs.length + 4 ≤ 5 * 2 ^ k ∧
      out < m + gs.length ∧
      ∀ w : List Bool, w.length = m →
        (wiresFrom gs w).getD out false = f (fun i : Fin k => w.getD i false) := by
  induction k with
  | zero =>
    intro f m _
    refine ⟨[⟨if f (fun i => i.elim0) = true then GateOp.and else GateOp.or, []⟩], m, ?_, by simp,
      by simp, ?_⟩
    · intro g hg
      simp only [List.mem_singleton] at hg
      subst hg
      refine ⟨?_, by simp⟩
      by_cases h : f (fun i => i.elim0) = true <;> simp [h]
    · intro w hw
      have hf : (fun i : Fin 0 => w.getD i false) = (fun i => i.elim0) := Subsingleton.elim _ _
      rw [hf]
      by_cases h : f (fun i => i.elim0) = true <;>
        simp [wiresFrom, h, ← hw, GateOp.eval]
  | succ k ih =>
    intro f m hm
    obtain ⟨gs0, o0, ok0, len0, ho0, ev0⟩ :=
      ih (fun y => f (Fin.snoc y false)) m (by omega)
    obtain ⟨gs1, o1, ok1, len1, ho1, ev1⟩ :=
      ih (fun y => f (Fin.snoc y true)) (m + gs0.length) (by omega)
    let M := m + gs0.length + gs1.length
    refine ⟨gs0 ++ gs1 ++ [⟨GateOp.not, [k]⟩, ⟨GateOp.and, [M, o0]⟩, ⟨GateOp.and, [k, o1]⟩,
      ⟨GateOp.or, [M + 1, M + 2]⟩], M + 3, ?_, ?_, ?_, ?_⟩
    · intro g hg
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with (hg | hg) | hg | hg | hg | hg
      · exact ok0 g hg
      · exact ok1 g hg
      all_goals (subst hg; simp [Ok])
    · simp only [List.length_append, List.length_cons, List.length_nil]
      rw [pow_succ]; omega
    · simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · intro w hw
      rw [wiresFrom_append, wiresFrom_append]
      set w1 := wiresFrom gs0 w with hw1
      set w2 := wiresFrom gs1 w1 with hw2
      have l1 : w1.length = m + gs0.length := by rw [hw1, length_wiresFrom, hw]
      have l2 : w2.length = M := by rw [hw2, length_wiresFrom, l1]
      have e0 : w2.getD o0 false = f (Fin.snoc (fun i : Fin k => w.getD i false) false) := by
        rw [hw2, getD_wiresFrom _ _ _ (by omega)]; exact ev0 w hw
      have e1 : w2.getD o1 false = f (Fin.snoc (fun i : Fin k => w.getD i false) true) := by
        rw [ev1 w1 l1]
        congr 2; funext i
        exact getD_wiresFrom _ _ _ (by have := i.isLt; omega)
      have ek : w2.getD k false = w.getD k false := by
        rw [hw2, getD_wiresFrom _ _ _ (by omega), hw1, getD_wiresFrom _ _ _ (by omega)]
      have hx : (fun i : Fin (k + 1) => w.getD i false)
          = Fin.snoc (fun i : Fin k => w.getD i false) (w.getD k false) := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      rw [hx]
      have hk2 : k < w2.length := by omega
      have h02 : o0 < w2.length := by omega
      have h12 : o1 < w2.length := by omega
      rw [show M = w2.length from l2.symm, final_gates w2 k o0 o1 hk2 h02 h12, ek, e0, e1]
      cases w.getD k false <;> simp


variable {n : ℕ}

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

def gateSupp (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def Cnt (t : ℕ) (L : List (Finset (Fin n))) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card ≤ t + W.card

theorem cnt_inputs : Cnt 0 (inputSupps n) := by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro j _
  by_cases hjn : j < n
  · simp [inputSupps, hjn]
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem cnt_step (t : ℕ) (L : List (Finset (Fin n))) (g : Gate) (hg : g.inputs.length ≤ 2)
    (h : Cnt t L) : Cnt (t + 1) (L ++ [gateSupp L g]) := by
  intro W
  by_cases hW : L.length ∈ W
  · have hsub : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        ⊆ ((W.erase L.length ∪ g.inputs.toFinset).biUnion fun j => L.getD j ∅) := by
      intro i hi
      rw [Finset.mem_biUnion] at hi ⊢
      obtain ⟨j, hjW, hij⟩ := hi
      by_cases hjl : j = L.length
      · subst hjl
        rw [getD_snoc_eq] at hij
        obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g i).1 hij
        exact ⟨a, Finset.mem_union_right _ (List.mem_toFinset.2 ha), hia⟩
      · rw [getD_snoc_ne _ _ _ _ hjl] at hij
        exact ⟨j, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hjl, hjW⟩), hij⟩
    have hc1 : (W.erase L.length ∪ g.inputs.toFinset).card ≤ (W.card - 1) + 2 := by
      refine le_trans (Finset.card_union_le _ _) ?_
      rw [Finset.card_erase_of_mem hW]
      exact Nat.add_le_add_left (le_trans (List.toFinset_card_le _) hg) _
    have hWpos : 1 ≤ W.card := Finset.card_pos.2 ⟨_, hW⟩
    have := h (W.erase L.length ∪ g.inputs.toFinset)
    have := Finset.card_le_card hsub
    omega
  · have heq : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        = (W.biUnion fun j => L.getD j ∅) := by
      apply Finset.biUnion_congr rfl
      intro j hj
      exact getD_snoc_ne _ _ _ _ (fun e => hW (e ▸ hj))
    rw [heq]
    have := h W
    omega

theorem cnt_suppsFrom (gs : List Gate) : ∀ (t : ℕ) (L : List (Finset (Fin n))),
    (∀ g ∈ gs, Ok g) → Cnt t L → Cnt (t + gs.length) (suppsFrom gs L) := by
  induction gs with
  | nil => intro t L _ h; exact h
  | cons g gs ih =>
    intro t L hok h
    have := ih (t + 1) (L ++ [gateSupp L g]) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (cnt_step t L g (hok g List.mem_cons_self).2 h)
    rw [List.length_cons, show t + (gs.length + 1) = t + 1 + gs.length by omega]
    exact this

theorem dep_lower (n : ℕ) (f : (Fin n → Bool) → Bool)
    (hdep : ∀ i : Fin n, ∃ x : Fin n → Bool, f (Function.update x i (!x i)) ≠ f x)
    (s : ℕ) (h : HasCircuitSize n f s) : n ≤ s + 1 := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set S := (suppsFrom C.gates (inputSupps n)).getD C.output ∅ with hS
  have hall : ∀ i : Fin n, i ∈ S := by
    intro i
    by_contra hi
    obtain ⟨x, hx⟩ := hdep i
    apply hx
    have hag := (agree_wiresFrom (Function.update x i (!x i)) x C.gates _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ i := fun e => hi (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hev, ← hev]
    exact hag
  have hcard : S.card = n := by
    rw [Finset.eq_univ_of_forall hall]; simp
  have hc := cnt_suppsFrom C.gates 0 (inputSupps n) ok cnt_inputs {C.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at hc
  rw [← hS, hcard] at hc
  omega


def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

abbrev Stat : Type := Bool ⊕ ℕ

def Stat.val (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def Stat.Valid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Sum.inl c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, s.Valid w.length) :
    ((simplify op w.length ins).2).Valid (w.length + (simplify op w.length ins).1.toList.length) ∧
    ((simplify op w.length ins).2).val (wiresFrom (simplify op w.length ins).1.toList w)
      = op.eval (ins.map (Stat.val w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      omega

theorem Stat.valid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, s.Valid m → s.Valid m'
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem Stat.val_append (w t : List Bool) : ∀ s : Stat, s.Valid w.length →
    s.val (w ++ t) = s.val w
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    (acc.1.getD i (Sum.inl false)).Valid (n + acc.2.length) ∧
    (acc.1.getD i (Sum.inl false)).val (wiresFrom acc.2 y) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (Stat.val w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, htl⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show ((acc.1 ++ [r.2]).getD i (Sum.inl false)).Valid (n + (acc.2 ++ r.1.toList).length) ∧
      ((acc.1 ++ [r.2]).getD i (Sum.inl false)).val (wiresFrom (acc.2 ++ r.1.toList) y) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨Stat.valid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, Stat.val_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => (Sum.inr (i : ℕ) : Stat)) ++ [(Sum.inl b : Stat)]

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => (Sum.inr (i : ℕ) : Stat))).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, Stat.Valid, Stat.val, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

theorem ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

theorem supp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem inputSupps_getD (m j : ℕ) (h : j < m) :
    (inputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [inputSupps, h]

theorem inputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (inputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (inputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := inputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem gate_elim (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f (s + 1)) :
    HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s + 1 := hsz
  set gs := C.gates.map normGate with hgs
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  set acc := elim n gs (initStats n b, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool))) acc := by
    intro y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ y : Fin n → Bool,
      (acc.1.getD C.output (Sum.inl false)).val (wiresFrom acc.2 (List.ofFn y))
        = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  have hvalid : (acc.1.getD C.output (Sum.inl false)).Valid (n + acc.2.length) := by
    obtain ⟨y, _, _⟩ := hnc
    exact ((hinv y).2 C.output).1
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | inr j =>
    have hlen : acc.2.length ≤ s := by
      by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
      · have := elim_len_lt n n gs (initStats n b, []) hnok (by simp [initStats])
          ⟨b, getD_snoc_len _ _ _ _ (by simp)⟩ hread
        rw [← hacc] at this
        have hl : gs.length = C.gates.length := by simp [hgs]
        simp only [List.length_nil, zero_add] at this
        omega
      · exfalso
        push Not at hread
        have hout : C.output ≠ n := by
          intro e
          rw [e, hacc, elim_getD n n _ gs _ (by simp [initStats])] at hst
          have hb : (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
            getD_snoc_len _ _ _ _ (by simp)
          rw [show ((initStats n b, ([] : List Gate))).1 = initStats n b from rfl, hb] at hst
          cases hst
        obtain ⟨x, hx⟩ := hdep
        apply hx
        have hns := supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) C.output hout
        have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
          (agree_inputs _ _)).2.2 C.output (by
            intro k hk
            have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
            simp [Function.update_of_ne this])
        rw [← hevg, ← hevg]
        exact hag
    refine ⟨⟨acc.2, j⟩, elim_ok n gs _ (by simp), hlen, ?_⟩
    intro y
    have := hval y
    rw [hst] at this
    exact this

theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

theorem elim_append (n : ℕ) (pre post : List Gate) (acc : List Stat × List Gate) :
    elim n (pre ++ post) acc = elim n post (elim n pre acc) := by
  simp [elim, List.foldl_append]

theorem elim_fst_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs with
  | nil => intro acc; rfl
  | cons g gs ih =>
    intro acc
    rw [elim_cons, ih]
    simp only [elimStep, List.length_append, List.length_cons, List.length_nil]
    omega

theorem initStats_last (n : ℕ) (b : Bool) :
    (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
  getD_snoc_len _ _ _ _ (by simp)

theorem simplify_const (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (b : Bool)
    (hand : op = GateOp.and → b = false) (hor : op = GateOp.or → b = true)
    (hc : Sum.inl b ∈ ins) : ∃ c, (simplify op m ins).2 = Sum.inl c := by
  rcases hop with rfl | rfl | rfl
  · have := hand rfl
    subst this
    rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify, simpAnd]
  · have := hor rfl
    subst this
    rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨d, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem elimStep_none (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (c : Bool) (hc : acc.1.getD k (Sum.inl false) = Sum.inl c) :
    (elimStep n acc g).2.length = acc.2.length := by
  have hnone : (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
    apply simplify_count
    · exact hg.1.1
    · simpa using hg.1.2
    · intro h; simpa using hg.2 h
    · exact ⟨c, List.mem_map.2 ⟨k, hk, hc⟩⟩
  show (acc.2 ++ (simplify g.op (n + acc.2.length)
    (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
  rw [hnone]; simp

def fixBit (g : Gate) : Bool :=
  match g.op with
  | GateOp.or => true
  | _ => false

theorem elimStep_const (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (hc : acc.1.getD k (Sum.inl false) = Sum.inl (fixBit g)) :
    ∃ c, (elimStep n acc g).1.getD acc.1.length (Sum.inl false) = Sum.inl c := by
  have e : (elimStep n acc g).1.getD acc.1.length (Sum.inl false)
      = (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2 := getD_snoc_eq _ _ _
  rw [e]
  apply simplify_const _ _ _ hg.1.1 (by simpa using hg.1.2) (fun h => by simpa using hg.2 h)
    (fixBit g)
  · intro h; simp [fixBit, h]
  · intro h; simp [fixBit, h]
  · exact List.mem_map.2 ⟨k, hk, hc⟩

theorem suppsFrom_append {n : ℕ} (pre post : List Gate) (L : List (Finset (Fin n))) :
    suppsFrom (pre ++ post) L = suppsFrom post (suppsFrom pre L) := by
  simp [suppsFrom, List.foldl_append]

theorem length_suppsFrom {n : ℕ} (gs : List Gate) : ∀ L : List (Finset (Fin n)),
    (suppsFrom gs L).length = L.length + gs.length := by
  induction gs with
  | nil => intro L; rfl
  | cons g gs ih =>
    intro L
    have h : suppsFrom (g :: gs) L = suppsFrom gs (L ++ [gateSupp L g]) := rfl
    rw [h, ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem supp_noreadD (n : ℕ) (D : ℕ → Prop) (gs : List Gate) :
    ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, ∀ a ∈ g.inputs, ¬ D a) → (∀ j : ℕ, ¬ D j → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, ¬ D j → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (hno g List.mem_cons_self a ha) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem two_saved (n : ℕ) (gs : List Gate) (hnok : ∀ g ∈ gs, NOk g) (o : ℕ)
    (hdep : Fin.last n ∈ (suppsFrom gs (inputSupps (n + 1))).getD o ∅)
    (hout : ∀ b c, (elim n gs (initStats n b, [])).1.getD o (Sum.inl false) ≠ Sum.inl c) :
    ∃ b, (elim n gs (initStats n b, [])).2.length + 2 ≤ gs.length := by
  have hon : o ≠ n := by
    intro e
    apply hout false false
    rw [e, elim_getD n n _ gs _ (by simp [initStats])]
    exact initStats_last n false
  by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
  swap
  · exfalso
    push Not at hread
    exact supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) o hon hdep
  obtain ⟨g, hg, hng⟩ := hread
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hg
  have hgn : NOk g := hnok g hg
  have hpren : ∀ g' ∈ pre, NOk g' := fun g' h => hnok g' (List.mem_append_left _ h)
  have hpostn : ∀ g' ∈ post, NOk g' :=
    fun g' h => hnok g' (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have hsplit : ∀ b, elim n (pre ++ g :: post) (initStats n b, [])
      = elim n post (elimStep n (elim n pre (initStats n b, [])) g) :=
    fun b => by rw [elim_append, elim_cons]
  have hAn : ∀ b, (elim n pre (initStats n b, [])).1.getD n (Sum.inl false) = Sum.inl b := by
    intro b
    rw [elim_getD n n _ pre _ (by simp [initStats])]
    exact initStats_last n b
  have hAl : ∀ b, (elim n pre (initStats n b, [])).1.length = n + 1 + pre.length := by
    intro b
    rw [elim_fst_len]
    simp [initStats]
  have hA2 : ∀ b, (elim n pre (initStats n b, [])).2.length ≤ 0 + pre.length :=
    fun b => elim_len n pre (initStats n b, [])
  have hB2 := fun b => elimStep_none n (elim n pre (initStats n b, [])) g hgn n hng b (hAn b)
  have hBl : ∀ b, (elimStep n (elim n pre (initStats n b, [])) g).1.length
      = n + 1 + pre.length + 1 := by
    intro b
    simp [elimStep, hAl b]
  have hBn : ∀ b, (elimStep n (elim n pre (initStats n b, [])) g).1.getD n (Sum.inl false)
      = Sum.inl b := by
    intro b
    show ((elim n pre (initStats n b, [])).1 ++ [_]).getD n _ = _
    rw [getD_snoc_ne _ _ _ _ (by rw [hAl b]; omega)]
    exact hAn b
  have hF := fun b => elim_len n post (elimStep n (elim n pre (initStats n b, [])) g)
  have hlen : (pre ++ g :: post).length = pre.length + post.length + 1 := by
    simp only [List.length_append, List.length_cons]; omega
  by_cases h1 : ∃ g' ∈ pre, n ∈ g'.inputs
  · refine ⟨false, ?_⟩
    have a1 : (elim n pre (initStats n false, [])).2.length + 1 ≤ 0 + pre.length :=
      elim_len_lt n n pre (initStats n false, []) hpren (by simp [initStats])
        ⟨false, initStats_last n false⟩ h1
    have := hF false
    have := hB2 false
    rw [hsplit, hlen]
    omega
  by_cases h2 : ∃ g' ∈ post, n ∈ g'.inputs
  · refine ⟨false, ?_⟩
    have a1 := elim_len_lt n n post (elimStep n (elim n pre (initStats n false, [])) g) hpostn
      (by rw [hBl]; omega) ⟨false, hBn false⟩ h2
    have := hA2 false
    have := hB2 false
    rw [hsplit, hlen]
    omega
  obtain ⟨c, hc⟩ := elimStep_const n (elim n pre (initStats n (fixBit g), [])) g hgn n hng
    (hAn (fixBit g))
  rw [hAl (fixBit g)] at hc
  refine ⟨fixBit g, ?_⟩
  by_cases h3 : ∃ g' ∈ post, (n + 1 + pre.length) ∈ g'.inputs
  · have a1 := elim_len_lt n (n + 1 + pre.length) post
      (elimStep n (elim n pre (initStats n (fixBit g), [])) g) hpostn
      (by rw [hBl]; omega) ⟨c, hc⟩ h3
    have := hA2 (fixBit g)
    have := hB2 (fixBit g)
    rw [hsplit, hlen]
    omega
  · exfalso
    have hom : o ≠ n + 1 + pre.length := by
      intro e
      apply hout (fixBit g) c
      rw [hsplit, e, elim_getD n _ _ post _ (by rw [hBl]; omega)]
      exact hc
    push Not at h1 h2 h3
    have hs : suppsFrom (pre ++ g :: post) (inputSupps (n + 1))
        = suppsFrom post (suppsFrom pre (inputSupps (n + 1))
          ++ [gateSupp (suppsFrom pre (inputSupps (n + 1))) g]) := by
      rw [suppsFrom_append]; rfl
    rw [hs] at hdep
    have hL := supp_noread n pre (inputSupps (n + 1)) h1 (inputSupps_noread n)
    have hLl : (suppsFrom pre (inputSupps (n + 1))).length = n + 1 + pre.length := by
      rw [length_suppsFrom]
      simp [inputSupps]
    refine supp_noreadD n (fun j => j = n ∨ j = n + 1 + pre.length) post _ ?_ ?_ o
      (by simp [hon, hom]) hdep
    · intro g' hg' a ha hD
      rcases hD with rfl | rfl
      · exact h2 g' hg' ha
      · exact h3 g' hg' ha
    · intro j hj
      have hj' : j ≠ n ∧ j ≠ n + 1 + pre.length := by
        constructor
        · exact fun e => hj (Or.inl e)
        · exact fun e => hj (Or.inr e)
      rw [getD_snoc_ne _ _ _ _ (by rw [hLl]; exact hj'.2)]
      exact hL j hj'.1

theorem gate_elim_two (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∀ b : Bool, ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ (b : Bool) (s' : ℕ), s' + 2 ≤ s ∧
      HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s' := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set gs := C.gates.map normGate with hgs
  have hl : gs.length = C.gates.length := by simp [hgs]
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  have hinv : ∀ (b : Bool) (y : Fin n → Bool),
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool)))
        (elim n gs (initStats n b, [])) := by
    intro b y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ (b : Bool) (y : Fin n → Bool),
      ((elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false)).val
        (wiresFrom (elim n gs (initStats n b, [])).2 (List.ofFn y)) = f (Fin.snoc y b) := by
    intro b y
    rw [((hinv b y).2 C.output).2, hevg]
  have hout : ∀ b c,
      (elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false) ≠ Sum.inl c := by
    intro b c hst
    obtain ⟨y, y', hne⟩ := hnc b
    apply hne
    rw [← hval b y, ← hval b y', hst]; rfl
  have hsupp : Fin.last n ∈ (suppsFrom gs (inputSupps (n + 1))).getD C.output ∅ := by
    by_contra hns
    obtain ⟨x, hx⟩ := hdep
    apply hx
    have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hevg, ← hevg]
    exact hag
  obtain ⟨b, hb⟩ := two_saved n gs hnok C.output hsupp hout
  cases hst : (elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false) with
  | inl c => exact absurd hst (hout b c)
  | inr j =>
    refine ⟨b, (elim n gs (initStats n b, [])).2.length, by omega,
      ⟨(elim n gs (initStats n b, [])).2, j⟩, elim_ok n gs _ (by simp), le_refl _, ?_⟩
    intro y
    have := hval b y
    rw [hst] at this
    exact this

def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m

def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩

def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

theorem rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw, getD_snoc_eq, getD_snoc_eq]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

theorem rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]

theorem relabel_size {n m : ℕ} (π : Fin n → Fin m) (h : (Fin n → Bool) → Bool) (s : ℕ)
    (hc : HasCircuitSize n h s) : HasCircuitSize m (fun x => h (x ∘ π)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := hc
  refine ⟨relabel n m π C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1, by simpa [relGate] using (ok g0 hg0).2⟩
  · simpa [relabel, Circuit.size] using hsz
  · intro x
    show _ = h (x ∘ π)
    rw [← hev (x ∘ π)]
    have := (rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output
    exact this

theorem dep_lower_set (n : ℕ) (f : (Fin n → Bool) → Bool) (T : Finset (Fin n))
    (hdep : ∀ i ∈ T, ∃ x : Fin n → Bool, f (Function.update x i (!x i)) ≠ f x)
    (s : ℕ) (h : HasCircuitSize n f s) : T.card ≤ s + 1 := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set S := (suppsFrom C.gates (inputSupps n)).getD C.output ∅ with hS
  have hall : T ⊆ S := by
    intro i hiT
    by_contra hi
    obtain ⟨x, hx⟩ := hdep i hiT
    apply hx
    have hag := (agree_wiresFrom (Function.update x i (!x i)) x C.gates _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ i := fun e => hi (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hev, ← hev]
    exact hag
  have hc := cnt_suppsFrom C.gates 0 (inputSupps n) ok cnt_inputs {C.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at hc
  rw [← hS] at hc
  have := Finset.card_le_card hall
  omega

theorem snoc_swap (n : ℕ) (p : Fin (n + 1)) (x : Fin (n + 1) → Bool) (b : Bool) :
    (Fin.snoc (fun j : Fin n => x (Equiv.swap p (Fin.last n) j.castSucc)) b :
        Fin (n + 1) → Bool) ∘ (Equiv.swap p (Fin.last n))
      = Function.update x p b := by
  funext j
  simp only [Function.comp_apply]
  by_cases hj : j = p
  · subst hj
    rw [Equiv.swap_apply_left, Fin.snoc_last, Function.update_self]
  · have hl : Equiv.swap p (Fin.last n) j ≠ Fin.last n := by
      intro e
      apply hj
      have := congrArg (Equiv.swap p (Fin.last n)) e
      rwa [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
    obtain ⟨t, ht⟩ := Fin.exists_castSucc_eq.2 hl
    rw [← ht, Fin.snoc_castSucc, ht, Equiv.swap_apply_self, Function.update_of_ne hj]

theorem gate_elim_at (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (p : Fin (n + 1)) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x p (!x p)) ≠ f x)
    (hnc : ∀ b : Bool, ∃ x y : Fin (n + 1) → Bool,
      f (Function.update x p b) ≠ f (Function.update y p b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ (b : Bool) (s' : ℕ), s' + 2 ≤ s ∧
      HasCircuitSize (n + 1) (fun x => f (Function.update x p b)) s' := by
  set σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap p (Fin.last n) with hσ
  have hg : HasCircuitSize (n + 1) (fun x => f (x ∘ σ)) s := relabel_size (⇑σ) f s h
  have hss : ∀ x : Fin (n + 1) → Bool, (x ∘ σ) ∘ σ = x := by
    intro x; funext j; simp [hσ, Equiv.swap_apply_self]
  have hsl : σ.symm (Fin.last n) = p := by
    rw [hσ, Equiv.symm_swap, Equiv.swap_apply_right]
  have hdep' : ∃ x : Fin (n + 1) → Bool,
      (fun x => f (x ∘ σ)) (Function.update x (Fin.last n) (!x (Fin.last n)))
        ≠ (fun x => f (x ∘ σ)) x := by
    obtain ⟨x0, hx0⟩ := hdep
    refine ⟨x0 ∘ σ, ?_⟩
    simp only
    rw [Function.update_comp_equiv, hsl, hss]
    have : (x0 ∘ ⇑σ) (Fin.last n) = x0 p := by
      simp [hσ, Equiv.swap_apply_right]
    rw [this]
    exact hx0
  have hnc' : ∀ b : Bool, ∃ y y' : Fin n → Bool,
      (fun x => f (x ∘ σ)) (Fin.snoc y b) ≠ (fun x => f (x ∘ σ)) (Fin.snoc y' b) := by
    intro b
    obtain ⟨x, y, hxy⟩ := hnc b
    refine ⟨fun j => x (σ j.castSucc), fun j => y (σ j.castSucc), ?_⟩
    simp only
    rw [snoc_swap, snoc_swap]
    exact hxy
  obtain ⟨b, s', hs, h'⟩ := gate_elim_two n _ s hdep' hnc' hg
  refine ⟨b, s', hs, ?_⟩
  have h'' := relabel_size (fun j : Fin n => σ j.castSucc) _ s' h'
  have e : (fun x : Fin (n + 1) → Bool =>
      (fun y : Fin n → Bool => (fun x => f (x ∘ σ)) (Fin.snoc y b))
        (x ∘ fun j : Fin n => σ j.castSucc))
      = fun x => f (Function.update x p b) := by
    funext x
    simp only
    exact congrArg f (snoc_swap n p x b)
  rw [e] at h''
  exact h''

theorem fix_many {N : ℕ} (T : Finset (Fin N)) (hT : T.Nonempty) :
    ∀ (L : List (Fin N)) (f : (Fin N → Bool) → Bool), L.Nodup → (∀ p ∈ L, p ∉ T) →
    (∀ (a : Fin N → Bool) (pre post : List (Fin N)) (p : Fin N), L = pre ++ p :: post →
      ∃ x : Fin N → Bool, (∀ q ∈ pre, x q = a q) ∧ f (Function.update x p (!x p)) ≠ f x) →
    (∀ (a : Fin N → Bool), ∀ i ∈ T, ∃ x : Fin N → Bool, (∀ q ∈ L, x q = a q) ∧
      f (Function.update x i (!x i)) ≠ f x) →
    ∀ s : ℕ, HasCircuitSize N f s → T.card + 2 * L.length ≤ s + 1 := by
  obtain ⟨i0, hi0⟩ := hT
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := i0.2; omega⟩
  intro L
  induction L with
  | nil =>
    intro f _ _ _ hC s h
    have := dep_lower_set (n + 1) f T (fun i hi => by
      obtain ⟨x, _, hx⟩ := hC (fun _ => false) i hi
      exact ⟨x, hx⟩) s h
    simpa using this
  | cons p L ih =>
    intro f hnd hdis hA hC s h
    have hpL : p ∉ L := (List.nodup_cons.1 hnd).1
    have hpT : p ∉ T := hdis p List.mem_cons_self
    have hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x p (!x p)) ≠ f x := by
      obtain ⟨x, _, hx⟩ := hA (fun _ => false) [] L p rfl
      exact ⟨x, hx⟩
    have hnc : ∀ b : Bool, ∃ x y : Fin (n + 1) → Bool,
        f (Function.update x p b) ≠ f (Function.update y p b) := by
      intro b
      obtain ⟨x, hxa, hx⟩ := hC (fun _ => b) i0 hi0
      have hxp : x p = b := hxa p List.mem_cons_self
      have hi0p : i0 ≠ p := fun e => hpT (e ▸ hi0)
      refine ⟨Function.update x i0 (!x i0), x, ?_⟩
      have e1 : Function.update (Function.update x i0 (!x i0)) p b
          = Function.update x i0 (!x i0) :=
        Function.update_eq_self_iff.2 (by rw [Function.update_of_ne (Ne.symm hi0p), hxp])
      have e2 : Function.update x p b = x := Function.update_eq_self_iff.2 hxp.symm
      rw [e1, e2]
      exact hx
    obtain ⟨b, s', hs, h'⟩ := gate_elim_at n f p s hdep hnc h
    have := ih (fun x => f (Function.update x p b)) (List.nodup_cons.1 hnd).2
      (fun q hq => hdis q (List.mem_cons_of_mem _ hq)) ?_ ?_ s' h'
    · simp only [List.length_cons]; omega
    · intro a pre post p' hL
      obtain ⟨x, hxa, hx⟩ := hA (Function.update a p b) (p :: pre) post p' (by rw [hL]; rfl)
      have hxp : x p = b := by
        rw [hxa p List.mem_cons_self, Function.update_self]
      have hp' : p' ≠ p := by
        intro e; apply hpL; rw [← e, hL]; simp
      refine ⟨x, fun q hq => ?_, ?_⟩
      · have hqp : q ≠ p := by
          intro e; apply hpL; rw [← e, hL]; simp [hq]
        rw [hxa q (List.mem_cons_of_mem _ hq), Function.update_of_ne hqp]
      · have e1 : Function.update (Function.update x p' (!x p')) p b
            = Function.update x p' (!x p') :=
          Function.update_eq_self_iff.2 (by rw [Function.update_of_ne (Ne.symm hp'), hxp])
        have e2 : Function.update x p b = x := Function.update_eq_self_iff.2 hxp.symm
        show f _ ≠ f _
        rw [e1, e2]
        exact hx
    · intro a i hi
      obtain ⟨x, hxa, hx⟩ := hC (Function.update a p b) i hi
      have hxp : x p = b := by
        rw [hxa p List.mem_cons_self, Function.update_self]
      have hip : i ≠ p := fun e => hpT (e ▸ hi)
      refine ⟨x, fun q hq => ?_, ?_⟩
      · have hqp : q ≠ p := fun e => hpL (e ▸ hq)
        rw [hxa q (List.mem_cons_of_mem _ hq), Function.update_of_ne hqp]
      · have e1 : Function.update (Function.update x i (!x i)) p b
            = Function.update x i (!x i) :=
          Function.update_eq_self_iff.2 (by rw [Function.update_of_ne (Ne.symm hip), hxp])
        have e2 : Function.update x p b = x := Function.update_eq_self_iff.2 hxp.symm
        show f _ ≠ f _
        rw [e1, e2]
        exact hx

theorem one_gate_at (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (p : Fin (n + 1)) (b : Bool)
    (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x p (!x p)) ≠ f x)
    (hnc : ∃ x y : Fin (n + 1) → Bool,
      f (Function.update x p b) ≠ f (Function.update y p b))
    (h : HasCircuitSize (n + 1) f (s + 1)) :
    HasCircuitSize (n + 1) (fun x => f (Function.update x p b)) s := by
  set σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap p (Fin.last n) with hσ
  have hg : HasCircuitSize (n + 1) (fun x => f (x ∘ σ)) (s + 1) := relabel_size (⇑σ) f _ h
  have hss : ∀ x : Fin (n + 1) → Bool, (x ∘ σ) ∘ σ = x := by
    intro x; funext j; simp [hσ, Equiv.swap_apply_self]
  have hsl : σ.symm (Fin.last n) = p := by
    rw [hσ, Equiv.symm_swap, Equiv.swap_apply_right]
  have hdep' : ∃ x : Fin (n + 1) → Bool,
      (fun x => f (x ∘ σ)) (Function.update x (Fin.last n) (!x (Fin.last n)))
        ≠ (fun x => f (x ∘ σ)) x := by
    obtain ⟨x0, hx0⟩ := hdep
    refine ⟨x0 ∘ σ, ?_⟩
    simp only
    rw [Function.update_comp_equiv, hsl, hss]
    have : (x0 ∘ ⇑σ) (Fin.last n) = x0 p := by
      simp [hσ, Equiv.swap_apply_right]
    rw [this]
    exact hx0
  have hnc' : ∃ y y' : Fin n → Bool,
      (fun x => f (x ∘ σ)) (Fin.snoc y b) ≠ (fun x => f (x ∘ σ)) (Fin.snoc y' b) := by
    obtain ⟨x, y, hxy⟩ := hnc
    refine ⟨fun j => x (σ j.castSucc), fun j => y (σ j.castSucc), ?_⟩
    simp only
    rw [snoc_swap, snoc_swap]
    exact hxy
  have h' := PEqualNP.Outside.L_meta_3525.gate_elim n _ b s hdep' hnc' hg
  have h'' := relabel_size (fun j : Fin n => σ j.castSucc) _ s h'
  have e : (fun x : Fin (n + 1) → Bool =>
      (fun y : Fin n → Bool => (fun x => f (x ∘ σ)) (Fin.snoc y b))
        (x ∘ fun j : Fin n => σ j.castSucc))
      = fun x => f (Function.update x p b) := by
    funext x
    simp only
    exact congrArg f (snoc_swap n p x b)
  rw [e] at h''
  exact h''

theorem exists_longest_path {V : Type*} [Fintype V] (G : SimpleGraph V) [Nonempty V] :
    ∃ (a b : V) (P : G.Walk a b), P.IsPath ∧
      ∀ (c d : V) (Q : G.Walk c d), Q.IsPath → Q.length ≤ P.length := by
  by_contra hno
  push_neg at hno
  have hk : ∀ k : ℕ, ∃ (a b : V) (P : G.Walk a b), P.IsPath ∧ k ≤ P.length := by
    intro k
    induction k with
    | zero =>
      obtain ⟨v⟩ := ‹Nonempty V›
      exact ⟨v, v, Walk.nil, Walk.IsPath.nil, le_refl _⟩
    | succ k ih =>
      obtain ⟨a, b, P, hP, hk⟩ := ih
      obtain ⟨c, d, Q, hQ, hlt⟩ := hno a b P hP
      exact ⟨c, d, Q, hQ, by omega⟩
  obtain ⟨a, b, P, hP, hle⟩ := hk (Fintype.card V)
  have := hP.length_lt
  omega

theorem forest_good_leaf {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.IsAcyclic)
    (he : ∃ u v : V, G.Adj u v) :
    ∃ l p : V, G.Adj l p ∧ (∀ w, G.Adj l w → w = p) ∧
      ((∃ q : V, ∀ w, G.Adj p w → w = l ∨ w = q) ∨
        (∃ l' : V, l' ≠ l ∧ G.Adj p l' ∧ ∀ w, G.Adj l' w → w = p)) := by
  classical
  obtain ⟨u0, v0, h0⟩ := he
  haveI : Nonempty V := ⟨u0⟩
  obtain ⟨l, z, P, hP, hmax⟩ := exists_longest_path G
  have h1 : 1 ≤ P.length := by
    have := hmax u0 v0 (Walk.cons h0 Walk.nil) (by simp [Walk.cons_isPath_iff, h0.ne])
    simpa using this
  cases P with
  | nil => simp at h1
  | @cons _ p _ hlp P' =>
    rw [Walk.cons_isPath_iff] at hP
    obtain ⟨hP', hlP'⟩ := hP
    have hmax' : ∀ (c d : V) (Q : G.Walk c d), Q.IsPath → Q.length ≤ P'.length + 1 := by
      intro c d Q hQ
      have := hmax c d Q hQ
      simpa using this
    have hPfull : (Walk.cons hlp P').IsPath := (Walk.cons_isPath_iff _ _).2 ⟨hP', hlP'⟩
    have hleaf : ∀ w, G.Adj l w → w = p := by
      intro w hw
      by_cases hm : w ∈ (Walk.cons hlp P').support
      · have := hG.eq_snd_of_adj_start hPfull hw hm
        simpa using this
      · exfalso
        have hQ : (Walk.cons hw.symm (Walk.cons hlp P')).IsPath :=
          (Walk.cons_isPath_iff _ _).2 ⟨hPfull, hm⟩
        have := hmax' _ _ _ hQ
        simp at this
    refine ⟨l, p, hlp, hleaf, ?_⟩
    have hoff : ∀ w, G.Adj p w → w ∉ (Walk.cons hlp P').support →
        ∀ u, G.Adj w u → u = p := by
      intro w hw hwm u hu
      have hwP' : w ∉ P'.support := by
        intro h; exact hwm (by simp [h])
      have hQ : (Walk.cons hw.symm P').IsPath := (Walk.cons_isPath_iff _ _).2 ⟨hP', hwP'⟩
      by_cases hm : u ∈ (Walk.cons hw.symm P').support
      · have := hG.eq_snd_of_adj_start hQ hu hm
        simpa using this
      · exfalso
        have hQ2 : (Walk.cons hu.symm (Walk.cons hw.symm P')).IsPath :=
          (Walk.cons_isPath_iff _ _).2 ⟨hQ, hm⟩
        have := hmax' _ _ _ hQ2
        simp at this
    by_cases hex : ∃ l' : V, l' ≠ l ∧ G.Adj p l' ∧ ∀ w, G.Adj l' w → w = p
    · exact Or.inr hex
    · left
      refine ⟨P'.snd, fun w hw => ?_⟩
      by_cases hwl : w = l
      · exact Or.inl hwl
      · right
        by_cases hm : w ∈ P'.support
        · exact hG.eq_snd_of_adj_start hP' hw hm
        · exfalso
          apply hex
          refine ⟨w, hwl, hw, hoff w hw ?_⟩
          simp [hwl, hm]

noncomputable def F {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (x : Fin n → Bool) :
    Bool :=
  @decide ((∃ a ∈ A, x a = true) ∨ ∃ i j : Fin n, G.Adj i j ∧ x i = true ∧ x j = true)
    (Classical.propDecidable _)

theorem F_true {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (x : Fin n → Bool) :
    F G A x = true ↔
      ((∃ a ∈ A, x a = true) ∨ ∃ i j : Fin n, G.Adj i j ∧ x i = true ∧ x j = true) := by
  unfold F
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

theorem F_eq {n : ℕ} (G G' : SimpleGraph (Fin n)) (A A' : Finset (Fin n)) (x y : Fin n → Bool)
    (h : ((∃ a ∈ A, x a = true) ∨ ∃ i j : Fin n, G.Adj i j ∧ x i = true ∧ x j = true) ↔
      ((∃ a ∈ A', y a = true) ∨ ∃ i j : Fin n, G'.Adj i j ∧ y i = true ∧ y j = true)) :
    F G A x = F G' A' y := by
  rw [Bool.eq_iff_iff, F_true, F_true]
  exact h

theorem F_zero {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    F G A (fun _ => false) = false := by
  rw [Bool.eq_false_iff, ne_eq, F_true]
  simp

theorem F_nc {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (h : A.Nonempty ∨ ∃ i j : Fin n, G.Adj i j) :
    ∃ x y : Fin n → Bool, F G A x ≠ F G A y := by
  refine ⟨fun _ => true, fun _ => false, ?_⟩
  rw [F_zero]
  have : F G A (fun _ => true) = true := by
    rw [F_true]
    rcases h with ⟨a, ha⟩ | ⟨i, j, hij⟩
    · exact Or.inl ⟨a, ha, rfl⟩
    · exact Or.inr ⟨i, j, hij, rfl, rfl⟩
  rw [this]
  simp

theorem F_dep {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (u v : Fin n)
    (huv : G.Adj u v) (hv : v ∉ A) :
    ∃ x : Fin n → Bool, F G A (Function.update x u (!x u)) ≠ F G A x := by
  have hne : u ≠ v := huv.ne
  refine ⟨Function.update (fun _ => false) v true, ?_⟩
  have h1 : F G A (Function.update (Function.update (fun _ => false) v true) u
      (!(Function.update (fun _ => false) v true u))) = true := by
    rw [F_true]
    right
    refine ⟨u, v, huv, ?_, ?_⟩
    · simp [Function.update_of_ne hne]
    · simp [Function.update_of_ne hne.symm]
  have h2 : F G A (Function.update (fun _ => false) v true) = false := by
    rw [Bool.eq_false_iff, ne_eq, F_true]
    rintro (⟨a, ha, hx⟩ | ⟨i, j, hij, hi, hj⟩)
    · by_cases hav : a = v
      · exact hv (hav ▸ ha)
      · simp [Function.update_of_ne hav] at hx
    · have hiv : i = v := by
        by_contra h; simp [Function.update_of_ne h] at hi
      have hjv : j = v := by
        by_contra h; simp [Function.update_of_ne h] at hj
      exact hij.ne (hiv.trans hjv.symm)
  rw [h1, h2]
  simp

theorem F_dep_A {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (a : Fin n)
    (ha : a ∈ A) :
    ∃ x : Fin n → Bool, F G A (Function.update x a (!x a)) ≠ F G A x := by
  refine ⟨fun _ => false, ?_⟩
  rw [F_zero]
  have : F G A (Function.update (fun _ => false) a (!false)) = true := by
    rw [F_true]
    exact Or.inl ⟨a, ha, by simp⟩
  rw [this]
  simp

theorem restrict_false {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (l p : Fin n)
    (hlA : l ∉ A) (hleaf : ∀ w, G.Adj l w → w = p) (x : Fin n → Bool) :
    F G A (Function.update x l false) = F (G.deleteEdges {s(l, p)}) A x := by
  apply F_eq
  apply or_congr
  · constructor
    · rintro ⟨a, ha, h⟩
      have hal : a ≠ l := fun e => hlA (e ▸ ha)
      exact ⟨a, ha, by rwa [Function.update_of_ne hal] at h⟩
    · rintro ⟨a, ha, h⟩
      have hal : a ≠ l := fun e => hlA (e ▸ ha)
      exact ⟨a, ha, by rwa [Function.update_of_ne hal]⟩
  · constructor
    · rintro ⟨i, j, hij, hi, hj⟩
      have hil : i ≠ l := by rintro rfl; simp at hi
      have hjl : j ≠ l := by rintro rfl; simp at hj
      refine ⟨i, j, ?_, by rwa [Function.update_of_ne hil] at hi,
        by rwa [Function.update_of_ne hjl] at hj⟩
      rw [deleteEdges_adj]
      refine ⟨hij, ?_⟩
      simp [Sym2.eq_iff, hil, hjl]
    · rintro ⟨i, j, hij, hi, hj⟩
      rw [deleteEdges_adj] at hij
      obtain ⟨hij, hne⟩ := hij
      have hil : i ≠ l := by
        rintro rfl
        have := hleaf j hij
        subst this
        exact hne rfl
      have hjl : j ≠ l := by
        rintro rfl
        have := hleaf i hij.symm
        subst this
        exact hne (Sym2.eq_swap)
      exact ⟨i, j, hij, by rwa [Function.update_of_ne hil], by rwa [Function.update_of_ne hjl]⟩

theorem restrict_true {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (l p q : Fin n)
    (hlA : l ∉ A) (hlp : G.Adj l p) (hleaf : ∀ w, G.Adj l w → w = p)
    (hp : ∀ w, G.Adj p w → w = l ∨ w = q) (x : Fin n → Bool) :
    F G A (Function.update x l true) = F (G.deleteEdges {s(p, l), s(p, q)}) (insert p A) x := by
  have hpl : p ≠ l := hlp.ne.symm
  have hA : ∀ a ∈ A, Function.update x l true a = x a := fun a ha =>
    Function.update_of_ne (by rintro rfl; exact hlA ha) _ _
  have hG1 : ∀ i j, (G.deleteEdges {s(p, l), s(p, q)}).Adj i j → i ≠ p ∧ i ≠ l := by
    intro i j hij
    rw [deleteEdges_adj] at hij
    obtain ⟨hij, hne⟩ := hij
    constructor
    · rintro rfl
      rcases hp j hij with rfl | rfl
      · exact hne (by simp)
      · exact hne (by simp)
    · rintro rfl
      have := hleaf j hij
      subst this
      exact hne (by simp [Sym2.eq_swap])
  apply F_eq
  constructor
  · rintro (⟨a, ha, h⟩ | ⟨i, j, hij, hi, hj⟩)
    · exact Or.inl ⟨a, Finset.mem_insert_of_mem ha, by rwa [hA a ha] at h⟩
    · by_cases hip : i = p
      · subst hip
        exact Or.inl ⟨i, Finset.mem_insert_self _ _, by rwa [Function.update_of_ne hpl] at hi⟩
      by_cases hjp : j = p
      · subst hjp
        exact Or.inl ⟨j, Finset.mem_insert_self _ _, by rwa [Function.update_of_ne hpl] at hj⟩
      have hil : i ≠ l := by
        rintro rfl; exact hjp (hleaf j hij)
      have hjl : j ≠ l := by
        rintro rfl; exact hip (hleaf i hij.symm)
      right
      refine ⟨i, j, ?_, by rwa [Function.update_of_ne hil] at hi,
        by rwa [Function.update_of_ne hjl] at hj⟩
      rw [deleteEdges_adj]
      refine ⟨hij, ?_⟩
      simp [Sym2.eq_iff, hip, hjp]
  · rintro (⟨a, ha, h⟩ | ⟨i, j, hij, hi, hj⟩)
    · rcases Finset.mem_insert.1 ha with rfl | ha
      · right
        exact ⟨l, a, hlp, by simp, by rwa [Function.update_of_ne hpl]⟩
      · exact Or.inl ⟨a, ha, by rwa [hA a ha]⟩
    · right
      have hi' := hG1 i j hij
      have hj' := hG1 j i hij.symm
      rw [deleteEdges_adj] at hij
      exact ⟨i, j, hij.1, by rwa [Function.update_of_ne hi'.2],
        by rwa [Function.update_of_ne hj'.2]⟩

def Cov {n : ℕ} (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) : Prop :=
  ∀ i j, G.Adj i j → i ∈ T ∨ j ∈ T

theorem cov_insert {n : ℕ} (G : SimpleGraph (Fin n)) (S : Set (Sym2 (Fin n))) (p : Fin n)
    (hS : ∀ e ∈ S, p ∈ e) (T : Finset (Fin n)) (hT : Cov (G.deleteEdges S) T) :
    Cov G (insert p T) := by
  intro i j hij
  by_cases he : s(i, j) ∈ S
  · have := hS _ he
    rcases Sym2.mem_iff.1 this with rfl | rfl
    · exact Or.inl (Finset.mem_insert_self _ _)
    · exact Or.inr (Finset.mem_insert_self _ _)
  · rcases hT i j ((deleteEdges_adj).2 ⟨hij, he⟩) with h | h
    · exact Or.inl (Finset.mem_insert_of_mem h)
    · exact Or.inr (Finset.mem_insert_of_mem h)

theorem cov_swap {n : ℕ} (G : SimpleGraph (Fin n)) (l p l' : Fin n) (k : ℕ)
    (hll' : l' ≠ l) (hl'p : G.Adj p l') (hleaf' : ∀ w, G.Adj l' w → w = p)
    (hk : ∀ T, Cov G T → k ≤ T.card) (T : Finset (Fin n))
    (hT : Cov (G.deleteEdges {s(l, p)}) T) : k ≤ T.card := by
  have hS : ∀ e ∈ ({s(l, p)} : Set (Sym2 (Fin n))), p ∈ e := by
    intro e he
    rw [Set.mem_singleton_iff] at he
    subst he
    exact Sym2.mem_mk_right _ _
  by_cases hpT : p ∈ T
  · have := hk _ (cov_insert G _ p hS T hT)
    rwa [Finset.insert_eq_of_mem hpT] at this
  · have hl'T : l' ∈ T := by
      have hpl' : p ≠ l' := hl'p.ne
      rcases hT p l' ((deleteEdges_adj).2 ⟨hl'p, by
          simp [Sym2.eq_iff, hll', hpl'.symm]⟩) with h | h
      · exact absurd h hpT
      · exact h
    have hcov : Cov G (insert p (T.erase l')) := by
      intro i j hij
      by_cases hip : i = p
      · exact Or.inl (hip ▸ Finset.mem_insert_self _ _)
      by_cases hjp : j = p
      · exact Or.inr (hjp ▸ Finset.mem_insert_self _ _)
      have h0 : (G.deleteEdges {s(l, p)}).Adj i j :=
        (deleteEdges_adj).2 ⟨hij, by simp [Sym2.eq_iff, hip, hjp]⟩
      rcases hT i j h0 with h | h
      · have hil' : i ≠ l' := by
          rintro rfl; exact hjp (hleaf' j hij)
        exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hil', h⟩))
      · have hjl' : j ≠ l' := by
          rintro rfl; exact hip (hleaf' i hij.symm)
        exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hjl', h⟩))
    have h1 := hk _ hcov
    have h2 := Finset.card_insert_le p (T.erase l')
    have h3 := Finset.card_erase_add_one hl'T
    omega

theorem ncard_del1 {n : ℕ} (G : SimpleGraph (Fin n)) (l p : Fin n) (h : G.Adj l p) :
    (G.deleteEdges {s(l, p)}).edgeSet.ncard + 1 = G.edgeSet.ncard := by
  rw [edgeSet_deleteEdges]
  exact Set.ncard_sdiff_singleton_add_one (G.mem_edgeSet.2 h)

theorem ncard_del2 {n : ℕ} (G : SimpleGraph (Fin n)) (l p q : Fin n) (h : G.Adj l p) :
    G.edgeSet.ncard ≤ (G.deleteEdges {s(p, l), s(p, q)}).edgeSet.ncard + 2 ∧
      (G.deleteEdges {s(p, l), s(p, q)}).edgeSet.ncard < G.edgeSet.ncard := by
  rw [edgeSet_deleteEdges]
  constructor
  · have h1 := Set.ncard_le_ncard_sdiff_add_ncard G.edgeSet ({s(p, l), s(p, q)} : Set (Sym2 (Fin n)))
    have h2 := Set.ncard_insert_le (s(p, l)) ({s(p, q)} : Set (Sym2 (Fin n)))
    rw [Set.ncard_singleton] at h2
    omega
  · have hmem : s(l, p) ∈ G.edgeSet := G.mem_edgeSet.2 h
    have hsub : G.edgeSet \ {s(p, l), s(p, q)} ⊆ G.edgeSet \ {s(l, p)} := by
      intro e he
      refine ⟨he.1, ?_⟩
      intro he'
      apply he.2
      rw [Set.mem_singleton_iff] at he'
      rw [he', Sym2.eq_swap]
      exact Set.mem_insert _ _
    have h1 := Set.ncard_le_ncard hsub
    have h2 := Set.ncard_sdiff_singleton_lt_of_mem hmem
    omega

theorem noedge_ncard {n : ℕ} (G : SimpleGraph (Fin n)) (h : ∀ i j, ¬ G.Adj i j) :
    G.edgeSet.ncard = 0 := by
  have : G.edgeSet = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.2
    intro e
    induction e using Sym2.ind with
    | _ i j => exact fun he => h i j (G.mem_edgeSet.1 he)
  rw [this, Set.ncard_empty]

theorem del_p_adj {n : ℕ} (G : SimpleGraph (Fin n)) (l p q : Fin n)
    (hp : ∀ w, G.Adj p w → w = l ∨ w = q) (i j : Fin n)
    (hij : (G.deleteEdges {s(p, l), s(p, q)}).Adj i j) : i ≠ p := by
  rw [deleteEdges_adj] at hij
  obtain ⟨hij, hne⟩ := hij
  rintro rfl
  rcases hp j hij with rfl | rfl
  · exact hne (by simp)
  · exact hne (by simp)

theorem claimQ : ∀ (m n : ℕ) (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (k s : ℕ),
    G.edgeSet.ncard = m → G.IsAcyclic → (∀ i j, G.Adj i j → i ∉ A) →
    (∀ T, Cov G T → k ≤ T.card) → (A.Nonempty ∨ ∃ i j, G.Adj i j) →
    HasCircuitSize n (F G A) s → A.card + m + k ≤ s + 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro n G A k s hm hac hinv hk hne hC
  by_cases hE : ∃ i j, G.Adj i j
  swap
  · push_neg at hE
    have hk0 : k ≤ (∅ : Finset (Fin n)).card := hk ∅ (fun i j h => absurd h (hE i j))
    have hm0 : m = 0 := by rw [← hm]; exact noedge_ncard G hE
    have := dep_lower_set n (F G A) A (fun a ha => F_dep_A G A a ha) s hC
    simp at hk0
    omega
  obtain ⟨l, p, hlp, hleaf, hcase⟩ := forest_good_leaf G hac hE
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := l.2; omega⟩
  have hlA : l ∉ A := hinv l p hlp
  have hpA : p ∉ A := hinv p l hlp.symm
  have hdepl := F_dep G A l p hlp hpA
  have hdepp := F_dep G A p l hlp.symm hlA
  have hs1 : 2 ≤ s + 1 := by
    have := dep_lower_set _ (F G A) {l, p} (by
      intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact hdepl
      · rw [Finset.mem_singleton] at hi
        subst hi
        exact hdepp) s hC
    rwa [Finset.card_pair hlp.ne] at this
  set G0 := G.deleteEdges {s(l, p)} with hG0
  have hm0 : G0.edgeSet.ncard + 1 = m := by rw [← hm]; exact ncard_del1 G l p hlp
  have hac0 : G0.IsAcyclic := hac.anti (deleteEdges_le _)
  have hinv0 : ∀ i j, G0.Adj i j → i ∉ A := fun i j h => hinv i j ((deleteEdges_adj).1 h).1
  have hS0 : ∀ e ∈ ({s(l, p)} : Set (Sym2 (Fin (n' + 1)))), p ∈ e := by
    intro e he
    rw [Set.mem_singleton_iff] at he
    subst he
    exact Sym2.mem_mk_right _ _
  have hrf : (fun x => F G A (Function.update x l false)) = F G0 A :=
    funext (restrict_false G A l p hlA hleaf)
  rcases hcase with ⟨q, hq⟩ | ⟨l', hl'l, hpl', hleaf'⟩
  · set G1 := G.deleteEdges {s(p, l), s(p, q)} with hG1
    by_cases h0 : A.Nonempty ∨ ∃ i j, G0.Adj i j
    · have hrt : (fun x => F G A (Function.update x l true)) = F G1 (insert p A) :=
        funext (restrict_true G A l p q hlA hlp hleaf hq)
      have hnc : ∀ b : Bool, ∃ x y : Fin (n' + 1) → Bool,
          F G A (Function.update x l b) ≠ F G A (Function.update y l b) := by
        intro b
        cases b
        · obtain ⟨x, y, hxy⟩ := F_nc G0 A h0
          refine ⟨x, y, ?_⟩
          have e1 := congrFun hrf x
          have e2 := congrFun hrf y
          rw [e1, e2]; exact hxy
        · obtain ⟨x, y, hxy⟩ := F_nc G1 (insert p A) (Or.inl (Finset.insert_nonempty _ _))
          refine ⟨x, y, ?_⟩
          have e1 := congrFun hrt x
          have e2 := congrFun hrt y
          rw [e1, e2]; exact hxy
      obtain ⟨b, s', hs', hC'⟩ := gate_elim_at n' (F G A) l s hdepl hnc hC
      cases b
      · rw [hrf] at hC'
        have hk0 : ∀ T, Cov G0 T → k - 1 ≤ T.card := fun T hT => by
          have := hk _ (cov_insert G _ p hS0 T hT)
          have := Finset.card_insert_le p T
          omega
        have := ih G0.edgeSet.ncard (by omega) _ G0 A (k - 1) s' rfl hac0 hinv0 hk0 h0 hC'
        omega
      · rw [hrt] at hC'
        have hS1 : ∀ e ∈ ({s(p, l), s(p, q)} : Set (Sym2 (Fin (n' + 1)))), p ∈ e := by
          intro e he
          rcases he with rfl | he
          · exact Sym2.mem_mk_left _ _
          · rw [Set.mem_singleton_iff] at he
            subst he
            exact Sym2.mem_mk_left _ _
        have hk1 : ∀ T, Cov G1 T → k - 1 ≤ T.card := fun T hT => by
          have := hk _ (cov_insert G _ p hS1 T hT)
          have := Finset.card_insert_le p T
          omega
        have hac1 : G1.IsAcyclic := hac.anti (deleteEdges_le _)
        have hinv1 : ∀ i j, G1.Adj i j → i ∉ insert p A := by
          intro i j h hi
          rcases Finset.mem_insert.1 hi with heq | hi
          · exact del_p_adj G l p q hq i j h heq
          · exact hinv i j ((deleteEdges_adj).1 h).1 hi
        obtain ⟨hc1, hc2⟩ := ncard_del2 G l p q hlp
        rw [← hG1] at hc1 hc2
        have := ih G1.edgeSet.ncard (by omega) _ G1 (insert p A) (k - 1) s' rfl hac1 hinv1
          hk1 (Or.inl (Finset.insert_nonempty _ _)) hC'
        rw [Finset.card_insert_of_notMem hpA] at this
        omega
    · push_neg at h0
      obtain ⟨hA0, hG00⟩ := h0
      have hm1 : m = 1 := by
        have := noedge_ncard G0 hG00
        omega
      have hk1 : k ≤ ({p} : Finset (Fin (n' + 1))).card := by
        apply hk
        intro i j hij
        have h1 := hG00 i j
        rw [deleteEdges_adj] at h1
        push_neg at h1
        have h2 := h1 hij
        rw [Set.mem_singleton_iff, Sym2.eq_iff] at h2
        rcases h2 with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact Or.inr (Finset.mem_singleton_self _)
        · exact Or.inl (Finset.mem_singleton_self _)
      rw [Finset.card_singleton] at hk1
      subst hA0
      simp only [Finset.card_empty]
      omega
  · obtain ⟨s0, rfl⟩ : ∃ s0, s = s0 + 1 := ⟨s - 1, by omega⟩
    have hpl'0 : G0.Adj p l' := (deleteEdges_adj).2 ⟨hpl', by
      simp [Sym2.eq_iff, hl'l, hpl'.ne.symm]⟩
    have hnc0 : ∃ x y : Fin (n' + 1) → Bool,
        F G A (Function.update x l false) ≠ F G A (Function.update y l false) := by
      obtain ⟨x, y, hxy⟩ := F_nc G0 A (Or.inr ⟨p, l', hpl'0⟩)
      refine ⟨x, y, ?_⟩
      have e1 := congrFun hrf x
      have e2 := congrFun hrf y
      rw [e1, e2]; exact hxy
    have hC' := one_gate_at n' (F G A) l false s0 hdepl hnc0 hC
    rw [hrf] at hC'
    have hk0 : ∀ T, Cov G0 T → k ≤ T.card := cov_swap G l p l' k hl'l hpl' hleaf' hk
    have := ih G0.edgeSet.ncard (by omega) _ G0 A k s0 rfl hac0 hinv0 hk0
      (Or.inr ⟨p, l', hpl'0⟩) hC'
    omega

end PEqualNP.Outside.L_meta_3525

theorem PEqualNP.Outside.L_meta_3525 : ∀ (x1 x2 : ℕ) (x3 : SimpleGraph (Fin x1)) (x4 : PEqualNP.CircuitLowerBounds.Circuit), x3.IsAcyclic → (∀ (x6 : Finset (Fin x1)), PEqualNP.MetaComplexity.CoverPromise.IsVertexCover x3 x6 → x2 ≤ x6.card) → PEqualNP.MetaComplexity.Monotone2 x4 → (∀ (x8 : Fin x1 → Bool), x4.eval (List.ofFn x8) = Bool.true ↔ ∃ (x9 : Fin x1) (x10 : Fin x1), x3.Adj x9 x10 ∧ x8 x9 = Bool.true ∧ x8 x10 = Bool.true) → x3.edgeSet.ncard + x2 ≤ x4.size + (1 : ℕ) := by
  intro n t G C hac hmin hM hev
  by_cases hE : ∃ (a : Fin n) (b : Fin n), G.Adj a b
  · have hC : PEqualNP.MetaComplexity.HasCircuitSize n (PEqualNP.Outside.L_meta_3525.F G ∅) C.size := by
      refine ⟨C, fun g hg => ⟨?_, (hM g hg).2⟩, le_refl _, fun x => ?_⟩
      · rcases (hM g hg).1 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rw [Bool.eq_iff_iff, hev x, PEqualNP.Outside.L_meta_3525.F_true]
        simp
    have h := PEqualNP.Outside.L_meta_3525.claimQ G.edgeSet.ncard n G ∅ t C.size rfl hac
      (fun _ _ _ => Finset.notMem_empty _) (fun T hT => hmin T hT) (Or.inr hE) hC
    simpa using h
  · have h0 : t ≤ (∅ : Finset (Fin n)).card := by
      refine hmin ∅ ?_
      intro u v huv
      exact absurd ⟨u, v, huv⟩ hE
    have he : G.edgeSet = ∅ := by
      ext e
      refine e.ind ?_
      intro u v
      simp only [SimpleGraph.mem_edgeSet, Set.mem_empty_iff_false, iff_false]
      intro huv
      exact hE ⟨u, v, huv⟩
    rw [he, Set.ncard_empty]
    simp at h0
    omega
namespace PEqualNP.Outside.L_meta_18603

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
  PEqualNP.TopForm

/-! ### Section 1: Konig decomposition of a finite bipartite graph -/

lemma has_edge_of_not_acyclic {n : ℕ} (G : SimpleGraph (Fin n)) (hcyc : ¬G.IsAcyclic) :
    ∃ u v : Fin n, G.Adj u v := by
  unfold SimpleGraph.IsAcyclic at hcyc
  push Not at hcyc
  obtain ⟨u, p, hp⟩ := hcyc
  cases p with
  | nil => exact absurd rfl hp.ne_nil
  | cons h _ => exact ⟨_, _, h⟩

lemma vertexCoverNum_pos_of_adj {n : ℕ} (G : SimpleGraph (Fin n)) {u v : Fin n} (h : G.Adj u v) :
    1 ≤ G.vertexCoverNum.toNat := by
  classical
  obtain ⟨S, hScard, hScov⟩ := G.vertexCoverNum_exists
  have hfin : S.Finite := Set.toFinite S
  have hne : S.Nonempty := by
    rcases hScov h with hu | hv
    · exact ⟨u, hu⟩
    · exact ⟨v, hv⟩
  have hpos : 0 < hfin.toFinset.card := Finset.card_pos.mpr (hfin.toFinset_nonempty.mpr hne)
  have heq : G.vertexCoverNum.toNat = hfin.toFinset.card := by
    have h1 : S.encard = (hfin.toFinset.card : ℕ∞) := by
      simpa using Set.encard_eq_coe_toFinset_card S
    rw [← hScard, h1]; rfl
  omega

lemma konig_decomp {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hbip : G.IsBipartite) (hcyc : ¬G.IsAcyclic) :
    ∃ (uL uR : ℕ) (e : (Fin G.vertexCoverNum.toNat ⊕ Fin uL) ⊕ (Fin G.vertexCoverNum.toNat ⊕ Fin uR) ≃ Fin n),
      1 ≤ G.vertexCoverNum.toNat ∧
      (∀ r : Fin G.vertexCoverNum.toNat,
        G.Adj (e (Sum.inl (Sum.inl r))) (e (Sum.inr (Sum.inl r)))) ∧
      (∀ x y : Fin G.vertexCoverNum.toNat ⊕ Fin uL,
        ¬G.Adj (e (Sum.inl x)) (e (Sum.inl y))) ∧
      (∀ x y : Fin G.vertexCoverNum.toNat ⊕ Fin uR,
        ¬G.Adj (e (Sum.inr x)) (e (Sum.inr y))) ∧
      (∀ (j : Fin uL) (k : Fin uR),
        ¬G.Adj (e (Sum.inl (Sum.inr j))) (e (Sum.inr (Sum.inr k)))) := by
  classical
  obtain ⟨u0, v0, huv0⟩ := has_edge_of_not_acyclic G hcyc
  have htpos : 1 ≤ G.vertexCoverNum.toNat := vertexCoverNum_pos_of_adj G huv0
  obtain ⟨col⟩ := hbip
  obtain ⟨Sset, hSenc, hScov⟩ := G.vertexCoverNum_exists
  let S : Finset (Fin n) := Sset.toFinset
  have hScard : S.card = G.vertexCoverNum.toNat := by
    have h1 : Sset.encard = (S.card : ℕ∞) := by
      simpa [S] using Set.encard_eq_coe_toFinset_card Sset
    rw [← hSenc, h1]; rfl
  have hScov' : ∀ a b : Fin n, G.Adj a b → a ∈ S ∨ b ∈ S := by
    intro a b hab
    simpa [S] using hScov hab
  have hSmin : ∀ T : Finset (Fin n), (∀ a b : Fin n, G.Adj a b → a ∈ T ∨ b ∈ T) → S.card ≤ T.card := by
    intro T hT
    have hTcov : G.IsVertexCover (T : Set (Fin n)) := fun a b hab => by simpa using hT a b hab
    have hle := hTcov.vertexCoverNum_le
    rw [← hSenc, Set.encard_eq_coe_toFinset_card Sset, Set.encard_coe_eq_coe_finsetCard] at hle
    exact_mod_cast hle
  let L : Finset (Fin n) := Finset.univ.filter fun v => col v = 0
  let R : Finset (Fin n) := Finset.univ.filter fun v => col v = 1
  have hLR_disj : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro v hvL hvR
    simp only [L, R, Finset.mem_filter, Finset.mem_univ, true_and] at hvL hvR
    rw [hvL] at hvR; exact absurd hvR (by decide)
  have hLR_univ : ∀ v : Fin n, v ∈ L ∨ v ∈ R := by
    intro v
    have hfin := (col v).isLt
    by_cases h0 : (col v).val = 0
    · left; simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]; exact Fin.ext h0
    · right; simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]; exact Fin.ext (by omega)
  have hAdj_LR : ∀ a b : Fin n, G.Adj a b → (a ∈ L ∧ b ∈ R) ∨ (a ∈ R ∧ b ∈ L) := by
    intro a b hab
    have hne : col a ≠ col b := col.valid hab
    rcases hLR_univ a with ha | ha <;> rcases hLR_univ b with hb | hb
    · exfalso; simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb; exact hne (ha.trans hb.symm)
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨ha, hb⟩
    · exfalso; simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb; exact hne (ha.trans hb.symm)
  let SL : Finset (Fin n) := S ∩ L
  let SR : Finset (Fin n) := S ∩ R
  let UL0 : Finset (Fin n) := L \ SL
  let UR0 : Finset (Fin n) := R \ SR
  have hSL_SR_disj : Disjoint SL SR :=
    Finset.disjoint_of_subset_left Finset.inter_subset_right
      (Finset.disjoint_of_subset_right Finset.inter_subset_right hLR_disj)
  have hS_eq : SL ∪ SR = S := by
    ext v; simp only [SL, SR, Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; rcases hLR_univ v with hv | hv
      · exact Or.inl ⟨h, hv⟩
      · exact Or.inr ⟨h, hv⟩
  -- Hall matching from SL into UR0
  let nbL : {x // x ∈ SL} → Finset (Fin n) := fun u => UR0.filter (G.Adj u.1)
  have hHallL : ∀ A : Finset {x // x ∈ SL}, A.card ≤ (A.biUnion nbL).card := by
    intro A
    by_contra! hlt
    let A' : Finset (Fin n) := A.image Subtype.val
    let N' : Finset (Fin n) := A.biUnion nbL
    let T : Finset (Fin n) := (S \ A') ∪ N'
    have hA'sub : A' ⊆ S := by
      intro x hx
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_inter.mp u.2).1
    have hA'card : A'.card = A.card := Finset.card_image_of_injective A Subtype.val_injective
    have hTcov : ∀ a b : Fin n, G.Adj a b → a ∈ T ∨ b ∈ T := by
      intro a b hab
      have aux : ∀ x y : Fin n, G.Adj x y → x ∈ L → y ∈ R → x ∈ T ∨ y ∈ T := by
        intro x y hxy hxL hyR
        by_cases hyS : y ∈ S
        · right
          apply Finset.mem_union_left
          refine Finset.mem_sdiff.mpr ⟨hyS, ?_⟩
          intro hyA'
          obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hyA'
          have huL : u.1 ∈ L := (Finset.mem_inter.mp u.2).2
          rw [hu] at huL
          exact Finset.disjoint_left.mp hLR_disj huL hyR
        · have hxS : x ∈ S := (hScov' x y hxy).resolve_right hyS
          have hxSL : x ∈ SL := Finset.mem_inter.mpr ⟨hxS, hxL⟩
          by_cases hxA : (⟨x, hxSL⟩ : {z // z ∈ SL}) ∈ A
          · right
            apply Finset.mem_union_right
            refine Finset.mem_biUnion.mpr ⟨⟨x, hxSL⟩, hxA, ?_⟩
            simp only [nbL, UR0, SR, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter]
            exact ⟨⟨hyR, fun h => hyS h.1⟩, hxy⟩
          · left
            apply Finset.mem_union_left
            refine Finset.mem_sdiff.mpr ⟨hxS, ?_⟩
            intro hxA'
            obtain ⟨u, huA, hu⟩ := Finset.mem_image.mp hxA'
            have heq_sub : (⟨x, hxSL⟩ : {z // z ∈ SL}) = u := Subtype.ext hu.symm
            exact hxA (heq_sub ▸ huA)
      rcases hAdj_LR a b hab with ⟨haL, hbR⟩ | ⟨haR, hbL⟩
      · exact aux a b hab haL hbR
      · exact (aux b a hab.symm hbL haR).symm
    have hle := hSmin T hTcov
    have hTcard : T.card ≤ (S \ A').card + N'.card := Finset.card_union_le _ _
    have hsdiff : (S \ A').card + A'.card = S.card := Finset.card_sdiff_add_card_eq_card hA'sub
    have hN'lt : N'.card < A.card := hlt
    omega
  obtain ⟨fL, hfLinj, hfLmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective nbL).mp hHallL
  -- Hall matching from SR into UL0
  let nbR : {x // x ∈ SR} → Finset (Fin n) := fun v => UL0.filter (G.Adj v.1)
  have hHallR : ∀ A : Finset {x // x ∈ SR}, A.card ≤ (A.biUnion nbR).card := by
    intro A
    by_contra! hlt
    let A' : Finset (Fin n) := A.image Subtype.val
    let N' : Finset (Fin n) := A.biUnion nbR
    let T : Finset (Fin n) := (S \ A') ∪ N'
    have hA'sub : A' ⊆ S := by
      intro x hx
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_inter.mp u.2).1
    have hA'card : A'.card = A.card := Finset.card_image_of_injective A Subtype.val_injective
    have hTcov : ∀ a b : Fin n, G.Adj a b → a ∈ T ∨ b ∈ T := by
      intro a b hab
      have aux : ∀ x y : Fin n, G.Adj x y → x ∈ R → y ∈ L → x ∈ T ∨ y ∈ T := by
        intro x y hxy hxR hyL
        by_cases hyS : y ∈ S
        · right
          apply Finset.mem_union_left
          refine Finset.mem_sdiff.mpr ⟨hyS, ?_⟩
          intro hyA'
          obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hyA'
          have huR : u.1 ∈ R := (Finset.mem_inter.mp u.2).2
          rw [hu] at huR
          exact Finset.disjoint_left.mp hLR_disj hyL huR
        · have hxS : x ∈ S := (hScov' x y hxy).resolve_right hyS
          have hxSR : x ∈ SR := Finset.mem_inter.mpr ⟨hxS, hxR⟩
          by_cases hxA : (⟨x, hxSR⟩ : {z // z ∈ SR}) ∈ A
          · right
            apply Finset.mem_union_right
            refine Finset.mem_biUnion.mpr ⟨⟨x, hxSR⟩, hxA, ?_⟩
            simp only [nbR, UL0, SL, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter]
            exact ⟨⟨hyL, fun h => hyS h.1⟩, hxy⟩
          · left
            apply Finset.mem_union_left
            refine Finset.mem_sdiff.mpr ⟨hxS, ?_⟩
            intro hxA'
            obtain ⟨u, huA, hu⟩ := Finset.mem_image.mp hxA'
            have heq_sub : (⟨x, hxSR⟩ : {z // z ∈ SR}) = u := Subtype.ext hu.symm
            exact hxA (heq_sub ▸ huA)
      rcases hAdj_LR a b hab with ⟨haL, hbR⟩ | ⟨haR, hbL⟩
      · exact (aux b a hab.symm hbR haL).symm
      · exact aux a b hab haR hbL
    have hle := hSmin T hTcov
    have hTcard : T.card ≤ (S \ A').card + N'.card := Finset.card_union_le _ _
    have hsdiff : (S \ A').card + A'.card = S.card := Finset.card_sdiff_add_card_eq_card hA'sub
    have hN'lt : N'.card < A.card := hlt
    omega
  obtain ⟨fR, hfRinj, hfRmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective nbR).mp hHallR
  -- Matched left/right sets and unmatched remainders
  let M1L : Finset (Fin n) := SL
  let M2L : Finset (Fin n) := Finset.univ.image fR
  let M1R : Finset (Fin n) := Finset.univ.image fL
  let M2R : Finset (Fin n) := SR
  have hM2L_sub : M2L ⊆ UL0 := by
    intro x hx
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp (hfRmem v)).1
  have hM1R_sub : M1R ⊆ UR0 := by
    intro x hx
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp (hfLmem u)).1
  have hML_disj : Disjoint M1L M2L :=
    Finset.disjoint_of_subset_right hM2L_sub Finset.disjoint_sdiff
  have hMR_disj : Disjoint M1R M2R :=
    Finset.disjoint_of_subset_left hM1R_sub Finset.sdiff_disjoint
  let ML : Finset (Fin n) := M1L ∪ M2L
  let MR : Finset (Fin n) := M1R ∪ M2R
  let UL : Finset (Fin n) := L \ ML
  let UR : Finset (Fin n) := R \ MR
  have hML_sub : ML ⊆ L := Finset.union_subset Finset.inter_subset_right
    (hM2L_sub.trans Finset.sdiff_subset)
  have hMR_sub : MR ⊆ R := Finset.union_subset (hM1R_sub.trans Finset.sdiff_subset)
    Finset.inter_subset_right
  -- Enumerate SL ⊕ SR ≃ Fin t
  have ht_eq : SL.card + SR.card = G.vertexCoverNum.toNat := by
    rw [← Finset.card_union_of_disjoint hSL_SR_disj, hS_eq, hScard]
  let eSL : {x // x ∈ SL} ≃ Fin SL.card := Fintype.equivFinOfCardEq (Fintype.card_coe SL)
  let eSR : {x // x ∈ SR} ≃ Fin SR.card := Fintype.equivFinOfCardEq (Fintype.card_coe SR)
  let eT : {x // x ∈ SL} ⊕ {x // x ∈ SR} ≃ Fin G.vertexCoverNum.toNat :=
    (Equiv.sumCongr eSL eSR).trans (finSumFinEquiv.trans (finCongr ht_eq))
  let eUL : Fin UL.card ≃ {x // x ∈ UL} := (Fintype.equivFinOfCardEq (Fintype.card_coe UL)).symm
  let eUR : Fin UR.card ≃ {x // x ∈ UR} := (Fintype.equivFinOfCardEq (Fintype.card_coe UR)).symm
  let mapL : Fin G.vertexCoverNum.toNat ⊕ Fin UL.card → Fin n
    | Sum.inl r => match eT.symm r with
      | Sum.inl u => u.1
      | Sum.inr v => fR v
    | Sum.inr j => (eUL j).1
  let mapR : Fin G.vertexCoverNum.toNat ⊕ Fin UR.card → Fin n
    | Sum.inl r => match eT.symm r with
      | Sum.inl u => fL u
      | Sum.inr v => v.1
    | Sum.inr k => (eUR k).1
  let mapAll : (Fin G.vertexCoverNum.toNat ⊕ Fin UL.card) ⊕ (Fin G.vertexCoverNum.toNat ⊕ Fin UR.card) → Fin n
    | Sum.inl x => mapL x
    | Sum.inr y => mapR y
  have hmapL_mem : ∀ x, mapL x ∈ L := by
    rintro (r | j)
    · simp only [mapL]
      cases hr : eT.symm r with
      | inl u => exact (Finset.mem_inter.mp u.2).2
      | inr v => exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hfRmem v)).1).1
    · exact (Finset.mem_sdiff.mp (eUL j).2).1
  have hmapR_mem : ∀ y, mapR y ∈ R := by
    rintro (r | k)
    · simp only [mapR]
      cases hr : eT.symm r with
      | inl u => exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hfLmem u)).1).1
      | inr v => exact (Finset.mem_inter.mp v.2).2
    · exact (Finset.mem_sdiff.mp (eUR k).2).1
  have hmapL_inj : Function.Injective mapL := by
    intro x1 x2 heq
    rcases x1 with r1 | j1 <;> rcases x2 with r2 | j2
    · congr 1
      apply eT.symm.injective
      simp only [mapL] at heq
      cases h1 : eT.symm r1 with
      | inl u1 =>
        cases h2 : eT.symm r2 with
        | inl u2 => rw [h1, h2] at heq; dsimp only at heq; exact congrArg Sum.inl (Subtype.ext heq)
        | inr v2 =>
          rw [h1, h2] at heq; dsimp only at heq
          have hv2 : fR v2 ∈ UL0 := (Finset.mem_filter.mp (hfRmem v2)).1
          rw [← heq] at hv2
          exact absurd u1.2 (Finset.mem_sdiff.mp hv2).2
      | inr v1 =>
        cases h2 : eT.symm r2 with
        | inl u2 =>
          rw [h1, h2] at heq; dsimp only at heq
          have hv1 : fR v1 ∈ UL0 := (Finset.mem_filter.mp (hfRmem v1)).1
          rw [heq] at hv1
          exact absurd u2.2 (Finset.mem_sdiff.mp hv1).2
        | inr v2 =>
          rw [h1, h2] at heq; dsimp only at heq
          exact congrArg Sum.inr (hfRinj heq)
    · exfalso
      have hj : (eUL j2).1 ∉ ML := (Finset.mem_sdiff.mp (eUL j2).2).2
      apply hj
      simp only [mapL] at heq
      rw [← heq]
      cases hr : eT.symm r1 with
      | inl u => exact Finset.mem_union_left _ u.2
      | inr v => exact Finset.mem_union_right _ (Finset.mem_image_of_mem fR (Finset.mem_univ v))
    · exfalso
      have hj : (eUL j1).1 ∉ ML := (Finset.mem_sdiff.mp (eUL j1).2).2
      apply hj
      simp only [mapL] at heq
      rw [heq]
      cases hr : eT.symm r2 with
      | inl u => exact Finset.mem_union_left _ u.2
      | inr v => exact Finset.mem_union_right _ (Finset.mem_image_of_mem fR (Finset.mem_univ v))
    · exact congrArg Sum.inr (eUL.injective (Subtype.ext heq))
  have hmapR_inj : Function.Injective mapR := by
    intro x1 x2 heq
    rcases x1 with r1 | k1 <;> rcases x2 with r2 | k2
    · congr 1
      apply eT.symm.injective
      simp only [mapR] at heq
      cases h1 : eT.symm r1 with
      | inl u1 =>
        cases h2 : eT.symm r2 with
        | inl u2 => rw [h1, h2] at heq; dsimp only at heq; exact congrArg Sum.inl (hfLinj heq)
        | inr v2 =>
          rw [h1, h2] at heq; dsimp only at heq
          have hu1 : fL u1 ∈ UR0 := (Finset.mem_filter.mp (hfLmem u1)).1
          rw [heq] at hu1
          exact absurd v2.2 (Finset.mem_sdiff.mp hu1).2
      | inr v1 =>
        cases h2 : eT.symm r2 with
        | inl u2 =>
          rw [h1, h2] at heq; dsimp only at heq
          have hu2 : fL u2 ∈ UR0 := (Finset.mem_filter.mp (hfLmem u2)).1
          rw [← heq] at hu2
          exact absurd v1.2 (Finset.mem_sdiff.mp hu2).2
        | inr v2 =>
          rw [h1, h2] at heq; dsimp only at heq
          exact congrArg Sum.inr (Subtype.ext heq)
    · exfalso
      have hk : (eUR k2).1 ∉ MR := (Finset.mem_sdiff.mp (eUR k2).2).2
      apply hk
      simp only [mapR] at heq
      rw [← heq]
      cases hr : eT.symm r1 with
      | inl u => exact Finset.mem_union_left _ (Finset.mem_image_of_mem fL (Finset.mem_univ u))
      | inr v => exact Finset.mem_union_right _ v.2
    · exfalso
      have hk : (eUR k1).1 ∉ MR := (Finset.mem_sdiff.mp (eUR k1).2).2
      apply hk
      simp only [mapR] at heq
      rw [heq]
      cases hr : eT.symm r2 with
      | inl u => exact Finset.mem_union_left _ (Finset.mem_image_of_mem fL (Finset.mem_univ u))
      | inr v => exact Finset.mem_union_right _ v.2
    · exact congrArg Sum.inr (eUR.injective (Subtype.ext heq))
  have hmapAll_inj : Function.Injective mapAll := by
    intro x1 x2 heq
    rcases x1 with a1 | b1 <;> rcases x2 with a2 | b2
    · exact congrArg Sum.inl (hmapL_inj heq)
    · exfalso
      have heq' : mapL a1 = mapR b2 := heq
      exact Finset.disjoint_left.mp hLR_disj (hmapL_mem a1) (heq' ▸ hmapR_mem b2)
    · exfalso
      have heq' : mapR b1 = mapL a2 := heq
      exact Finset.disjoint_left.mp hLR_disj (heq' ▸ hmapL_mem a2) (hmapR_mem b1)
    · exact congrArg Sum.inr (hmapR_inj heq)
  have hcard_all : Fintype.card ((Fin G.vertexCoverNum.toNat ⊕ Fin UL.card) ⊕ (Fin G.vertexCoverNum.toNat ⊕ Fin UR.card)) = Fintype.card (Fin n) := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    have hML_card : ML.card = G.vertexCoverNum.toNat := by
      rw [Finset.card_union_of_disjoint hML_disj]
      have h2 : M2L.card = SR.card := by
        rw [Finset.card_image_of_injective _ hfRinj, Finset.card_univ, Fintype.card_coe]
      rw [h2]; exact ht_eq
    have hMR_card : MR.card = G.vertexCoverNum.toNat := by
      rw [Finset.card_union_of_disjoint hMR_disj]
      have h1 : M1R.card = SL.card := by
        rw [Finset.card_image_of_injective _ hfLinj, Finset.card_univ, Fintype.card_coe]
      rw [h1]; exact ht_eq
    have hL_split : UL.card + ML.card = L.card := Finset.card_sdiff_add_card_eq_card hML_sub
    have hR_split : UR.card + MR.card = R.card := Finset.card_sdiff_add_card_eq_card hMR_sub
    have hLR_sum : L.card + R.card = n := by
      rw [← Finset.card_union_of_disjoint hLR_disj]
      have huniv : L ∪ R = Finset.univ := by
        ext v; simp only [Finset.mem_union, Finset.mem_univ, iff_true]; exact hLR_univ v
      rw [huniv, Finset.card_univ, Fintype.card_fin]
    omega
  let e := Equiv.ofBijective mapAll
    ((Fintype.bijective_iff_injective_and_card mapAll).mpr ⟨hmapAll_inj, hcard_all⟩)
  refine ⟨UL.card, UR.card, e, htpos, ?_, ?_, ?_, ?_⟩
  · intro r
    change G.Adj (mapL (Sum.inl r)) (mapR (Sum.inl r))
    simp only [mapL, mapR]
    cases hr : eT.symm r with
    | inl u => exact (Finset.mem_filter.mp (hfLmem u)).2
    | inr v => exact ((Finset.mem_filter.mp (hfRmem v)).2).symm
  · intro x y hab
    rcases hAdj_LR _ _ hab with ⟨_, hyR⟩ | ⟨hxR, _⟩
    · exact Finset.disjoint_left.mp hLR_disj (hmapL_mem y) hyR
    · exact Finset.disjoint_left.mp hLR_disj (hmapL_mem x) hxR
  · intro x y hab
    rcases hAdj_LR _ _ hab with ⟨hxL, _⟩ | ⟨_, hyL⟩
    · exact Finset.disjoint_left.mp hLR_disj hxL (hmapR_mem x)
    · exact Finset.disjoint_left.mp hLR_disj hyL (hmapR_mem y)
  · intro j k hab
    have hnotSL : (eUL j).1 ∉ S := by
      intro hS
      have hmem : (eUL j).1 ∈ ML :=
        Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hS, (Finset.mem_sdiff.mp (eUL j).2).1⟩)
      exact (Finset.mem_sdiff.mp (eUL j).2).2 hmem
    have hnotSR : (eUR k).1 ∉ S := by
      intro hS
      have hmem : (eUR k).1 ∈ MR :=
        Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hS, (Finset.mem_sdiff.mp (eUR k).2).1⟩)
      exact (Finset.mem_sdiff.mp (eUR k).2).2 hmem
    rcases hScov' _ _ hab with h | h
    · exact hnotSL h
    · exact hnotSR h

/-! ### Section 2: Cyclic 3-regular C4-free 3-connected bipartite scaffold -/

def cycAdj (q : ℕ) (a b : Fin q) : Prop :=
  b.val = a.val ∨ b.val = (a.val + 1) % q ∨ b.val = (a.val + 3) % q

lemma mod_add_left_cancel {q c x y : ℕ} (hx : x < q) (hy : y < q)
    (h : (c + x) % q = (c + y) % q) : x = y := by
  have hq : 0 < q := by omega
  have h1 : (q - c % q + (c + x)) % q = (q - c % q + (c + y)) % q := by
    rw [Nat.add_mod, h, ← Nat.add_mod]
  have hcm : c % q < q := Nat.mod_lt c hq
  have hdiv := Nat.div_add_mod c q
  have hmul : q * (c / q + 1) = q * (c / q) + q := Nat.mul_succ q (c / q)
  have hx' : (q - c % q + (c + x)) % q = x := by
    rw [show q - c % q + (c + x) = x + q * (c / q + 1) by omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  have hy' : (q - c % q + (c + y)) % q = y := by
    rw [show q - c % q + (c + y) = y + q * (c / q + 1) by omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]
  rw [hx', hy'] at h1
  exact h1

lemma cycAdj_iff_exists_shift {q : ℕ} (a b : Fin q) :
    cycAdj q a b ↔ ∃ d : ℕ, (d = 0 ∨ d = 1 ∨ d = 3) ∧ b.val = (a.val + d) % q := by
  constructor
  · rintro (h | h | h)
    · exact ⟨0, Or.inl rfl, by simpa [Nat.mod_eq_of_lt a.isLt] using h⟩
    · exact ⟨1, Or.inr (Or.inl rfl), h⟩
    · exact ⟨3, Or.inr (Or.inr rfl), h⟩
  · rintro ⟨d, rfl | rfl | rfl, h⟩
    · left; simpa [Nat.mod_eq_of_lt a.isLt] using h
    · right; left; exact h
    · right; right; exact h

lemma cycAdj_noC4_left {q : ℕ} (hq : 10 ≤ q) (a1 a2 : Fin q) (hne : a1 ≠ a2)
    {b1 b2 : Fin q} (h11 : cycAdj q a1 b1) (h21 : cycAdj q a2 b1)
    (h12 : cycAdj q a1 b2) (h22 : cycAdj q a2 b2) : b1 = b2 := by
  obtain ⟨d1, hd1, hb1_1⟩ := (cycAdj_iff_exists_shift a1 b1).mp h11
  obtain ⟨e1, he1, hb1_2⟩ := (cycAdj_iff_exists_shift a2 b1).mp h21
  obtain ⟨d2, hd2, hb2_1⟩ := (cycAdj_iff_exists_shift a1 b2).mp h12
  obtain ⟨e2, he2, hb2_2⟩ := (cycAdj_iff_exists_shift a2 b2).mp h22
  have hsum : (a1.val + a2.val + (d1 + e2)) % q = (a1.val + a2.val + (d2 + e1)) % q := by
    calc (a1.val + a2.val + (d1 + e2)) % q
        = ((a1.val + d1) + (a2.val + e2)) % q := by congr 1; omega
      _ = ((a1.val + d1) % q + (a2.val + e2) % q) % q := Nat.add_mod _ _ _
      _ = (b1.val + b2.val) % q := by rw [← hb1_1, ← hb2_2]
      _ = ((a2.val + e1) % q + (a1.val + d2) % q) % q := by rw [hb1_2, hb2_1]
      _ = ((a2.val + e1) + (a1.val + d2)) % q := (Nat.add_mod _ _ _).symm
      _ = (a1.val + a2.val + (d2 + e1)) % q := by congr 1; omega
  have hde : d1 + e2 = d2 + e1 :=
    mod_add_left_cancel (by omega) (by omega) hsum
  by_cases hdd : d1 = d2
  · apply Fin.ext; rw [hb1_1, hb2_1, hdd]
  · exfalso
    have heq : d1 = e1 := by omega
    have ha : (d1 + a1.val) % q = (d1 + a2.val) % q := by
      rw [Nat.add_comm d1 a1.val, Nat.add_comm d1 a2.val, ← hb1_1, heq, ← hb1_2]
    exact hne (Fin.ext (mod_add_left_cancel a1.isLt a2.isLt ha))

lemma cycAdj_noC4_right {q : ℕ} (hq : 10 ≤ q) (b1 b2 : Fin q) (hne : b1 ≠ b2)
    {a1 a2 : Fin q} (h11 : cycAdj q a1 b1) (h12 : cycAdj q a1 b2)
    (h21 : cycAdj q a2 b1) (h22 : cycAdj q a2 b2) : a1 = a2 := by
  by_contra hane
  exact hne (cycAdj_noC4_left hq a1 a2 hane h11 h21 h12 h22)

lemma cycAdj_hit_mul10 {q0 : ℕ} (a b1 b2 : Fin (10 * q0))
    (h1 : cycAdj (10 * q0) a b1) (h2 : cycAdj (10 * q0) a b2)
    (hm1 : b1.val % 10 = 0) (hm2 : b2.val % 10 = 0) : b1 = b2 := by
  have hmod10 : ∀ x : ℕ, (x % (10 * q0)) % 10 = x % 10 := fun x =>
    Nat.mod_mod_of_dvd x ⟨q0, rfl⟩
  obtain ⟨d1, hd1, hb1⟩ := (cycAdj_iff_exists_shift a b1).mp h1
  obtain ⟨d2, hd2, hb2⟩ := (cycAdj_iff_exists_shift a b2).mp h2
  have h1' : (a.val + d1) % 10 = 0 := by rw [← hmod10, ← hb1]; exact hm1
  have h2' : (a.val + d2) % 10 = 0 := by rw [← hmod10, ← hb2]; exact hm2
  have hd : d1 = d2 := by omega
  apply Fin.ext; rw [hb1, hb2, hd]

lemma cycAdj_mul10_slot {q0 : ℕ} (s : ℕ) (hs : s < q0)
    (b : Fin (10 * q0)) (h : cycAdj (10 * q0) ⟨10 * s, by omega⟩ b) :
    b.val / 10 = s := by
  rcases h with h | h | h <;> dsimp only at h
  · omega
  · have hlt : 10 * s + 1 < 10 * q0 := by omega
    rw [Nat.mod_eq_of_lt hlt] at h; omega
  · have hlt : 10 * s + 3 < 10 * q0 := by omega
    rw [Nat.mod_eq_of_lt hlt] at h; omega

lemma cycAdj_right_neighbors {q : ℕ} (hq : 10 ≤ q) (a : Fin q) [DecidablePred (cycAdj q a)] :
    (Finset.univ.filter fun b : Fin q => cycAdj q a b).card = 3 := by
  let b0 : Fin q := a
  let b1 : Fin q := ⟨(a.val + 1) % q, Nat.mod_lt _ (by omega)⟩
  let b3 : Fin q := ⟨(a.val + 3) % q, Nat.mod_lt _ (by omega)⟩
  have heq : (Finset.univ.filter fun b : Fin q => cycAdj q a b) = {b0, b1, b3} := by
    ext b
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, cycAdj, Fin.ext_iff, b0, b1, b3]
  rw [heq]
  have h01 : b0 ≠ b1 := by
    intro h; have hv := congrArg Fin.val h; dsimp [b0, b1] at hv
    have := mod_add_left_cancel (q := q) (c := a.val) (x := 0) (y := 1) (by omega) (by omega)
      (by simpa [Nat.mod_eq_of_lt a.isLt] using hv)
    omega
  have h03 : b0 ≠ b3 := by
    intro h; have hv := congrArg Fin.val h; dsimp [b0, b3] at hv
    have := mod_add_left_cancel (q := q) (c := a.val) (x := 0) (y := 3) (by omega) (by omega)
      (by simpa [Nat.mod_eq_of_lt a.isLt] using hv)
    omega
  have h13 : b1 ≠ b3 := by
    intro h; have hv := congrArg Fin.val h; dsimp [b1, b3] at hv
    have := mod_add_left_cancel (q := q) (c := a.val) (x := 1) (y := 3) (by omega) (by omega) hv
    omega
  rw [Finset.card_insert_of_notMem (by simp [h01, h03]),
      Finset.card_insert_of_notMem (by simp [h13]), Finset.card_singleton]

lemma cycAdj_left_neighbors {q : ℕ} (hq : 10 ≤ q) (b : Fin q) [DecidablePred (fun a => cycAdj q a b)] :
    (Finset.univ.filter fun a : Fin q => cycAdj q a b).card = 3 := by
  let a0 : Fin q := b
  let a1 : Fin q := ⟨(b.val + q - 1) % q, Nat.mod_lt _ (by omega)⟩
  let a3 : Fin q := ⟨(b.val + q - 3) % q, Nat.mod_lt _ (by omega)⟩
  have hiff : ∀ a : Fin q, cycAdj q a b ↔ a = a0 ∨ a = a1 ∨ a = a3 := by
    intro a
    constructor
    · rintro (h | h | h)
      · left; exact Fin.ext h.symm
      · right; left; apply Fin.ext; dsimp [a1]
        have ha : (1 + a.val) % q = (1 + (b.val + q - 1) % q) % q := by
          rw [Nat.add_comm 1 a.val, ← h]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              show 1 + (b.val + q - 1) = b.val + q * 1 by omega,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt]
        exact mod_add_left_cancel a.isLt (Nat.mod_lt _ (by omega)) ha
      · right; right; apply Fin.ext; dsimp [a3]
        have ha : (3 + a.val) % q = (3 + (b.val + q - 3) % q) % q := by
          rw [Nat.add_comm 3 a.val, ← h]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              show 3 + (b.val + q - 3) = b.val + q * 1 by omega,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt]
        exact mod_add_left_cancel a.isLt (Nat.mod_lt _ (by omega)) ha
    · rintro (rfl | rfl | rfl)
      · left; rfl
      · right; left; dsimp [a1]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show b.val + q - 1 + 1 = b.val + q * 1 by omega,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt]
      · right; right; dsimp [a3]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show b.val + q - 3 + 3 = b.val + q * 1 by omega,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt]
  have heq : (Finset.univ.filter fun a : Fin q => cycAdj q a b) = {a0, a1, a3} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, hiff]
  rw [heq]
  have h01 : a0 ≠ a1 := by
    intro h; have hv := congrArg Fin.val h; dsimp [a0, a1] at hv
    have hb1 : (1 + (b.val + q - 1) % q) % q = b.val := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show 1 + (b.val + q - 1) = b.val + q * 1 by omega,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt]
    rw [← hv] at hb1
    have := mod_add_left_cancel (q := q) (c := b.val) (x := 1) (y := 0) (by omega) (by omega)
      (by simpa [Nat.add_comm, Nat.mod_eq_of_lt b.isLt] using hb1)
    omega
  have h03 : a0 ≠ a3 := by
    intro h; have hv := congrArg Fin.val h; dsimp [a0, a3] at hv
    have hb3 : (3 + (b.val + q - 3) % q) % q = b.val := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show 3 + (b.val + q - 3) = b.val + q * 1 by omega,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt]
    rw [← hv] at hb3
    have := mod_add_left_cancel (q := q) (c := b.val) (x := 3) (y := 0) (by omega) (by omega)
      (by simpa [Nat.add_comm, Nat.mod_eq_of_lt b.isLt] using hb3)
    omega
  have h13 : a1 ≠ a3 := by
    intro h; have hv := congrArg Fin.val h; dsimp [a1, a3] at hv
    have hb1 : ((b.val + q - 1) % q + 1) % q = b.val := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show b.val + q - 1 + 1 = b.val + q * 1 by omega,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt]
    have hb3 : ((b.val + q - 3) % q + 3) % q = b.val := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show b.val + q - 3 + 3 = b.val + q * 1 by omega,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt]
    rw [hv] at hb1
    have := mod_add_left_cancel (q := q) (c := (b.val + q - 3) % q) (x := 1) (y := 3)
      (by omega) (by omega) (hb1.trans hb3.symm)
    omega
  rw [Finset.card_insert_of_notMem (by simp [h01, h03]),
      Finset.card_insert_of_notMem (by simp [h13]), Finset.card_singleton]

def cycGraph (q : ℕ) : SimpleGraph (Fin q ⊕ Fin q) where
  Adj u v := match u, v with
    | Sum.inl a, Sum.inr b => cycAdj q a b
    | Sum.inr b, Sum.inl a => cycAdj q a b
    | _, _ => False
  symm := ⟨fun u v h => by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h => by cases u <;> exact h⟩

def cycPos {q : ℕ} (hq : 0 < q) (p : Fin (2 * q)) : Fin q ⊕ Fin q :=
  if p.val % 2 = 0 then
    Sum.inl ⟨p.val / 2, by omega⟩
  else
    Sum.inr ⟨(p.val / 2 + 1) % q, Nat.mod_lt _ hq⟩

lemma cycPos_bij {q : ℕ} (hq : 0 < q) : Function.Bijective (cycPos hq) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp [two_mul]⟩
  intro p1 p2 heq
  unfold cycPos at heq
  by_cases h1 : p1.val % 2 = 0 <;> by_cases h2 : p2.val % 2 = 0
  · simp only [h1, h2, ↓reduceIte, Sum.inl.injEq, Fin.mk.injEq] at heq
    exact Fin.ext (by omega)
  · simp only [h1, h2, ↓reduceIte, reduceCtorEq] at heq
  · simp only [h1, h2, ↓reduceIte, reduceCtorEq] at heq
  · simp only [h1, h2, ↓reduceIte, Sum.inr.injEq, Fin.mk.injEq] at heq
    have hd : p1.val / 2 = p2.val / 2 :=
      mod_add_left_cancel (q := q) (c := 1) (x := p1.val / 2) (y := p2.val / 2)
        (by omega) (by omega) (by simpa [Nat.add_comm] using heq)
    exact Fin.ext (by omega)

lemma cycPos_step {q : ℕ} (hq : 10 ≤ q) (p : Fin (2 * q)) :
    (cycGraph q).Adj (cycPos (by omega : 0 < q) p)
      (cycPos (by omega : 0 < q) ⟨(p.val + 1) % (2 * q), Nat.mod_lt _ (by omega)⟩) := by
  unfold cycPos
  by_cases hp : p.val % 2 = 0
  · have hp1 : (p.val + 1) % (2 * q) = p.val + 1 := Nat.mod_eq_of_lt (by omega)
    have hodd : ¬(p.val + 1) % (2 * q) % 2 = 0 := by omega
    simp only [hp, hodd, ↓reduceIte]
    change cycAdj q ⟨p.val / 2, _⟩ ⟨((p.val + 1) % (2 * q) / 2 + 1) % q, _⟩
    right; left; dsimp
    rw [hp1, show (p.val + 1) / 2 = p.val / 2 by omega]
  · have heven : (p.val + 1) % (2 * q) % 2 = 0 := by
      have h2 : 2 ∣ 2 * q := ⟨q, rfl⟩
      rw [Nat.mod_mod_of_dvd _ h2]; omega
    simp only [hp, heven, ↓reduceIte]
    change cycAdj q ⟨(p.val + 1) % (2 * q) / 2, _⟩ ⟨(p.val / 2 + 1) % q, _⟩
    left; dsimp
    by_cases hlast : p.val + 1 < 2 * q
    · rw [Nat.mod_eq_of_lt hlast]
      have hlt : p.val / 2 + 1 < q := by omega
      rw [Nat.mod_eq_of_lt hlt]; omega
    · have hEq : p.val + 1 = 2 * q := by omega
      rw [hEq, Nat.mod_self]
      have hd : p.val / 2 + 1 = q := by omega
      rw [hd, Nat.mod_self]

lemma cycPos_chord_even {q : ℕ} (hq : 10 ≤ q) (p : Fin (2 * q)) (he : p.val % 2 = 0) :
    (cycGraph q).Adj (cycPos (by omega : 0 < q) p)
      (cycPos (by omega : 0 < q) ⟨(p.val + 5) % (2 * q), Nat.mod_lt _ (by omega)⟩) := by
  unfold cycPos
  have hodd : ¬(p.val + 5) % (2 * q) % 2 = 0 := by
    have h2 : 2 ∣ 2 * q := ⟨q, rfl⟩
    rw [Nat.mod_mod_of_dvd _ h2]; omega
  simp only [he, hodd, ↓reduceIte]
  change cycAdj q ⟨p.val / 2, _⟩ ⟨((p.val + 5) % (2 * q) / 2 + 1) % q, _⟩
  right; right; dsimp
  by_cases hlt : p.val + 5 < 2 * q
  · rw [Nat.mod_eq_of_lt hlt]
    have hdiv : (p.val + 5) / 2 + 1 = p.val / 2 + 3 := by omega
    rw [hdiv]
  · have hwrap : (p.val + 5) % (2 * q) = p.val + 5 - 2 * q := by
      have : p.val + 5 < 2 * (2 * q) := by omega
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hwrap]
    have hdiv : (p.val + 5 - 2 * q) / 2 + 1 = p.val / 2 + 3 - q := by omega
    have hmod : (p.val / 2 + 3) % q = p.val / 2 + 3 - q := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hdiv, hmod, Nat.mod_eq_of_lt (by omega)]

lemma cycPos_chord_odd {q : ℕ} (hq : 10 ≤ q) (p : Fin (2 * q)) (ho : p.val % 2 = 1) :
    (cycGraph q).Adj (cycPos (by omega : 0 < q) p)
      (cycPos (by omega : 0 < q) ⟨(p.val + 2 * q - 5) % (2 * q), Nat.mod_lt _ (by omega)⟩) := by
  let p' : Fin (2 * q) := ⟨(p.val + 2 * q - 5) % (2 * q), Nat.mod_lt _ (by omega)⟩
  have he : p'.val % 2 = 0 := by
    dsimp [p']
    have h2 : 2 ∣ 2 * q := ⟨q, rfl⟩
    rw [Nat.mod_mod_of_dvd _ h2]; omega
  have hback : (⟨(p'.val + 5) % (2 * q), Nat.mod_lt _ (by omega)⟩ : Fin (2 * q)) = p := by
    apply Fin.ext; dsimp [p']
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show p.val + 2 * q - 5 + 5 = p.val + 2 * q * 1 by omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.isLt]
  have hadj := cycPos_chord_even hq p' he
  rw [hback] at hadj
  exact hadj.symm

lemma mod_lt_two_mul {M u : ℕ} (hu : u < 2 * M) :
    u % M = if u < M then u else u - M := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

lemma cyc_add_mod_ne {M a j : ℕ} (ha : a < M) (hj1 : 1 ≤ j) (hj2 : j < M) :
    (a + j) % M ≠ a := by
  rw [mod_lt_two_mul (by omega)]; split_ifs <;> omega

lemma cycGraph_threeConn {q : ℕ} (hq : 10 ≤ q) (S : Finset (Fin q ⊕ Fin q)) (hS : S.card ≤ 2) :
    ((cycGraph q).induce (↑S : Set (Fin q ⊕ Fin q))ᶜ).Connected := by
  classical
  have hq0 : 0 < q := by omega
  let M : ℕ := 2 * q
  have hM : 20 ≤ M := by omega
  let e := Equiv.ofBijective (cycPos hq0) (cycPos_bij hq0)
  let T : Finset (Fin M) := S.preimage (cycPos hq0) (by intro a _ b _ h; exact e.injective h)
  have hmemT : ∀ p : Fin M, p ∈ T ↔ cycPos hq0 p ∈ S := fun p => Finset.mem_preimage
  have hTcard : T.card ≤ 2 := by
    have himg : T.image (cycPos hq0) ⊆ S := by
      intro z hz
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
      exact (hmemT p).mp hp
    have hle : T.card ≤ S.card := by
      calc T.card = (T.image (cycPos hq0)).card := (Finset.card_image_of_injective T e.injective).symm
        _ ≤ S.card := Finset.card_le_card himg
    omega
  let H := (cycGraph q).induce (↑S : Set (Fin q ⊕ Fin q))ᶜ
  let mkV (p : Fin M) (hp : p ∉ T) : ((↑S : Set (Fin q ⊕ Fin q))ᶜ : Set (Fin q ⊕ Fin q)) :=
    ⟨cycPos hq0 p, fun h => hp ((hmemT p).mpr (by simpa using h))⟩
  have hreach_arc : ∀ (s k : ℕ)
      (hgood : ∀ j ≤ k, (⟨(s + j) % M, Nat.mod_lt _ (by omega)⟩ : Fin M) ∉ T),
      H.Reachable (mkV ⟨s % M, Nat.mod_lt _ (by omega)⟩ (by simpa using hgood 0 (Nat.zero_le _)))
        (mkV ⟨(s + k) % M, Nat.mod_lt _ (by omega)⟩ (hgood k le_rfl)) := by
    intro s k
    induction k with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hgood
      have h1 := ih (fun j hj => hgood j (Nat.le_succ_of_le hj))
      have hstep : H.Adj
          (mkV ⟨(s + k) % M, Nat.mod_lt _ (by omega)⟩ (hgood k (Nat.le_succ k)))
          (mkV ⟨(s + (k + 1)) % M, Nat.mod_lt _ (by omega)⟩ (hgood (k + 1) le_rfl)) := by
        have heq : (⟨(((s + k) % M) + 1) % M, Nat.mod_lt _ (by omega)⟩ : Fin M) =
            ⟨(s + (k + 1)) % M, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; dsimp
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        have hadj := cycPos_step hq ⟨(s + k) % M, Nat.mod_lt _ (by omega)⟩
        rw [heq] at hadj
        exact hadj
      exact h1.trans hstep.reachable
  have hconnect_from_base : ∀ (base : Fin M) (hb : base ∉ T),
      (∀ p : Fin M, (hp : p ∉ T) → H.Reachable (mkV base hb) (mkV p hp)) → H.Connected := by
    intro base hb hall
    have : Nonempty ((↑S : Set (Fin q ⊕ Fin q))ᶜ : Set (Fin q ⊕ Fin q)) := ⟨mkV base hb⟩
    refine ⟨fun u v => ?_⟩
    let pu : Fin M := e.symm u.1
    let pv : Fin M := e.symm v.1
    have hpu : pu ∉ T := fun h => u.2 (by
      have := (hmemT pu).mp h
      have heu : cycPos hq0 pu = u.1 := e.apply_symm_apply u.1
      rw [heu] at this; exact this)
    have hpv : pv ∉ T := fun h => v.2 (by
      have := (hmemT pv).mp h
      have hev : cycPos hq0 pv = v.1 := e.apply_symm_apply v.1
      rw [hev] at this; exact this)
    have hu_eq : mkV pu hpu = u := Subtype.ext (e.apply_symm_apply u.1)
    have hv_eq : mkV pv hpv = v := Subtype.ext (e.apply_symm_apply v.1)
    rw [← hu_eq, ← hv_eq]
    exact (hall pu hpu).symm.trans (hall pv hpv)
  -- Helper: clockwise distance from a to b in [0, M)
  let cdist (a b : Fin M) : ℕ := if a.val ≤ b.val then b.val - a.val else M + b.val - a.val
  have hcdist_lt : ∀ a b : Fin M, cdist a b < M := fun a b => by
    dsimp [cdist]; split_ifs <;> omega
  have hcdist_add : ∀ a b : Fin M, (a.val + cdist a b) % M = b.val := fun a b => by
    dsimp [cdist]; split_ifs with h
    · rw [show a.val + (b.val - a.val) = b.val by omega, Nat.mod_eq_of_lt b.isLt]
    · rw [show a.val + (M + b.val - a.val) = b.val + M * 1 by omega,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt]
  have hcdist_pos : ∀ a b : Fin M, a ≠ b → 1 ≤ cdist a b := fun a b hne => by
    have hv : a.val ≠ b.val := fun h => hne (Fin.ext h)
    dsimp [cdist]; split_ifs <;> omega
  have hcdist_symm : ∀ a b : Fin M, a ≠ b → cdist a b + cdist b a = M := fun a b hne => by
    have hv : a.val ≠ b.val := fun h => hne (Fin.ext h)
    dsimp [cdist]; split_ifs <;> omega
  have hmod_step_eq : ∀ (a k1 k2 : ℕ), a < M → k1 < M → k2 < M →
      (a + k1) % M = (a + k2) % M → k1 = k2 := fun a k1 k2 _ hk1 hk2 h =>
    mod_add_left_cancel hk1 hk2 h
  by_cases hT2 : T.card ≤ 1
  · obtain ⟨x, hx⟩ : ∃ x : Fin M, ∀ z ∈ T, z = x := by
      have hle1 : ∀ a b : Fin M, a ∈ T → b ∈ T → a = b :=
        fun _ _ ha hb => Finset.card_le_one_iff.mp hT2 ha hb
      by_cases hne : T.Nonempty
      · obtain ⟨x, hxT⟩ := hne
        exact ⟨x, fun z hz => hle1 z x hz hxT⟩
      · exact ⟨⟨0, by omega⟩, fun z hz => absurd ⟨z, hz⟩ hne⟩
    let base : Fin M := ⟨(x.val + 1) % M, Nat.mod_lt _ (by omega)⟩
    have hbase : base ∉ T := by
      intro h
      have hv := congrArg Fin.val (hx base h)
      exact cyc_add_mod_ne x.isLt (by omega) (by omega) hv
    apply hconnect_from_base base hbase
    intro p hp
    by_cases hpx' : p = x
    · have hTempty : T = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz; exact hp (by rw [hpx', ← hx z hz]; exact hz)
      have hgood : ∀ j ≤ M - 1, (⟨(x.val + 1 + j) % M, Nat.mod_lt _ (by omega)⟩ : Fin M) ∉ T := by
        intro j _; rw [hTempty]; simp
      have hreach := hreach_arc (x.val + 1) (M - 1) hgood
      have hlast : (⟨(x.val + 1 + (M - 1)) % M, Nat.mod_lt _ (by omega)⟩ : Fin M) = p := by
        apply Fin.ext; dsimp
        rw [show x.val + 1 + (M - 1) = x.val + M * 1 by omega,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.isLt, hpx']
      have hlast_eq : mkV ⟨(x.val + 1 + (M - 1)) % M, Nat.mod_lt _ (by omega)⟩ (hgood (M - 1) le_rfl) = mkV p hp :=
        Subtype.ext (congrArg (cycPos hq0) hlast)
      rw [← hlast_eq]; exact hreach
    · let k : ℕ := cdist x p - 1
      have hdp1 : 1 ≤ cdist x p := hcdist_pos x p (Ne.symm hpx')
      have hdplt : cdist x p < M := hcdist_lt x p
      have hgood : ∀ j ≤ k, (⟨(x.val + 1 + j) % M, Nat.mod_lt _ (by omega)⟩ : Fin M) ∉ T := by
        intro j hj hmem
        have hv := congrArg Fin.val (hx _ hmem)
        dsimp at hv
        rw [Nat.add_assoc] at hv
        exact cyc_add_mod_ne x.isLt (by omega) (by omega) hv
      have hreach := hreach_arc (x.val + 1) k hgood
      have hlast : (⟨(x.val + 1 + k) % M, Nat.mod_lt _ (by omega)⟩ : Fin M) = p := by
        apply Fin.ext; dsimp
        rw [show x.val + 1 + k = x.val + cdist x p by omega, hcdist_add x p]
      have hlast_eq : mkV ⟨(x.val + 1 + k) % M, Nat.mod_lt _ (by omega)⟩ (hgood k le_rfl) = mkV p hp :=
        Subtype.ext (congrArg (cycPos hq0) hlast)
      rw [← hlast_eq]; exact hreach
  · have hT_eq2 : T.card = 2 := by omega
    obtain ⟨a, b, hab, hTab⟩ := Finset.card_eq_two.mp hT_eq2
    obtain ⟨x, y, hxy_ne, hTxy, hd_lo, hd_hi⟩ :
        ∃ x y : Fin M, x ≠ y ∧ T = {x, y} ∧ 1 ≤ cdist x y ∧ cdist x y ≤ q := by
      have hsum := hcdist_symm a b hab
      have hpos1 := hcdist_pos a b hab
      have hpos2 := hcdist_pos b a hab.symm
      by_cases hdir : cdist a b ≤ q
      · exact ⟨a, b, hab, hTab, hpos1, hdir⟩
      · exact ⟨b, a, hab.symm, by rw [hTab, Finset.pair_comm], hpos2, by omega⟩
    let d : ℕ := cdist x y
    have hy_mod : (x.val + d) % M = y.val := hcdist_add x y
    have hnotT_from_x : ∀ r : ℕ, 1 ≤ r → r < M → r ≠ d →
        (⟨(x.val + r) % M, Nat.mod_lt _ (by omega)⟩ : Fin M) ∉ T := by
      intro r hr1 hr2 hrd hmem
      rw [hTxy] at hmem
      rcases Finset.mem_insert.mp hmem with hx' | hy'
      · exact cyc_add_mod_ne x.isLt hr1 hr2 (congrArg Fin.val hx')
      · have hy'' := congrArg Fin.val (Finset.mem_singleton.mp hy')
        dsimp at hy''
        exact hrd (hmod_step_eq x.val r d x.isLt hr2 (by omega) (hy''.trans hy_mod.symm))
    have hstep_y : ∀ k : ℕ, (y.val + k) % M = (x.val + (d + k)) % M := fun k => by
      rw [← hy_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    -- Base vertex in arc 2: x + (d + 1) = y + 1
    let base : Fin M := ⟨(x.val + (d + 1)) % M, Nat.mod_lt _ (by omega)⟩
    have hbase : base ∉ T := hnotT_from_x (d + 1) (by omega) (by omega) (by omega)
    have harc2 : ∀ (r : ℕ) (hr1 : d + 1 ≤ r) (hr2 : r < M),
        H.Reachable (mkV base hbase)
          (mkV ⟨(x.val + r) % M, Nat.mod_lt _ (by omega)⟩ (hnotT_from_x r (by omega) hr2 (by omega))) := by
      intro r hr1 hr2
      let k := r - (d + 1)
      have hgood : ∀ j ≤ k, (⟨(x.val + (d + 1) + j) % M, Nat.mod_lt _ (by omega)⟩ : Fin M) ∉ T := by
        intro j hj
        rw [show x.val + (d + 1) + j = x.val + (d + 1 + j) by omega]
        exact hnotT_from_x (d + 1 + j) (by omega) (by omega) (by omega)
      have hreach := hreach_arc (x.val + (d + 1)) k hgood
      have hlast : (⟨(x.val + (d + 1) + k) % M, Nat.mod_lt _ (by omega)⟩ : Fin M) =
          ⟨(x.val + r) % M, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp; congr 1; omega
      have hlast_eq : mkV ⟨(x.val + (d + 1) + k) % M, Nat.mod_lt _ (by omega)⟩ (hgood k le_rfl) =
          mkV ⟨(x.val + r) % M, Nat.mod_lt _ (by omega)⟩ (hnotT_from_x r (by omega) hr2 (by omega)) :=
        Subtype.ext (congrArg (cycPos hq0) hlast)
      rw [← hlast_eq]; exact hreach
    apply hconnect_from_base base hbase
    intro p hp
    have hpx : p ≠ x := fun h => hp (by rw [hTxy, h]; exact Finset.mem_insert_self x {y})
    have hpy : p ≠ y := fun h => hp (by rw [hTxy, h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    let r : ℕ := cdist x p
    have hr1 : 1 ≤ r := hcdist_pos x p hpx.symm
    have hr2 : r < M := hcdist_lt x p
    have hpeq : (⟨(x.val + r) % M, Nat.mod_lt _ (by omega)⟩ : Fin M) = p :=
      Fin.ext (hcdist_add x p)
    have hrd : r ≠ d := by
      intro heq
      apply hpy; apply Fin.ext
      rw [← hcdist_add x p, ← hcdist_add x y]; exact congrArg (fun z => (x.val + z) % M) heq
    have hp_mk : mkV ⟨(x.val + r) % M, Nat.mod_lt _ (by omega)⟩ (hnotT_from_x r hr1 hr2 hrd) = mkV p hp :=
      Subtype.ext (congrArg (cycPos hq0) hpeq)
    rw [← hp_mk]
    by_cases hside : d + 1 ≤ r
    · exact harc2 r hside hr2
    · -- p is in arc 1: 1 <= r < d, so d >= 2
      have hd2 : 2 ≤ d := by omega
      let a1 : Fin M := ⟨(x.val + 1) % M, Nat.mod_lt _ (by omega)⟩
      have ha1 : a1 ∉ T := hnotT_from_x 1 (by omega) (by omega) (by omega)
      have ha1_to_p : H.Reachable (mkV a1 ha1)
          (mkV ⟨(x.val + r) % M, Nat.mod_lt _ (by omega)⟩ (hnotT_from_x r hr1 hr2 hrd)) := by
        let k := r - 1
        have hgood : ∀ j ≤ k, (⟨(x.val + 1 + j) % M, Nat.mod_lt _ (by omega)⟩ : Fin M) ∉ T := by
          intro j hj
          rw [show x.val + 1 + j = x.val + (1 + j) by omega]
          exact hnotT_from_x (1 + j) (by omega) (by omega) (by omega)
        have hreach := hreach_arc (x.val + 1) k hgood
        have hlast : (⟨(x.val + 1 + k) % M, Nat.mod_lt _ (by omega)⟩ : Fin M) =
            ⟨(x.val + r) % M, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; dsimp; congr 1; omega
        have hlast_eq : mkV ⟨(x.val + 1 + k) % M, Nat.mod_lt _ (by omega)⟩ (hgood k le_rfl) =
            mkV ⟨(x.val + r) % M, Nat.mod_lt _ (by omega)⟩ (hnotT_from_x r hr1 hr2 hrd) :=
          Subtype.ext (congrArg (cycPos hq0) hlast)
        rw [← hlast_eq]; exact hreach
      have hbase_to_a1 : H.Reachable (mkV base hbase) (mkV a1 ha1) := by
        by_cases ha1_odd : a1.val % 2 = 1
        · -- Case 1: a1 is odd -> chordOdd goes to a1 + M - 5 = x + (M - 4) in arc 2
          have hw_eq : (⟨(a1.val + M - 5) % M, Nat.mod_lt _ (by omega)⟩ : Fin M) =
              ⟨(x.val + (M - 4)) % M, Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext; dsimp [a1]
            have h1 : (x.val + 1) % M + M - 5 = ((x.val + 1) % M + (M - 5)) := by omega
            rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            congr 1; omega
          have hw : (⟨(x.val + (M - 4)) % M, Nat.mod_lt _ (by omega)⟩ : Fin M) ∉ T :=
            hnotT_from_x (M - 4) (by omega) (by omega) (by omega)
          have hr1 := harc2 (M - 4) (by omega) (by omega)
          have hadj0 := cycPos_chord_odd hq a1 ha1_odd
          rw [hw_eq] at hadj0
          exact hr1.trans (SimpleGraph.Adj.reachable hadj0.symm)
        · by_cases hd3 : 3 ≤ d
          · -- Case 2: a1 even, d >= 3 -> a2 = x + 2 is odd -> chordOdd goes to x + (M - 3) in arc 2
            let a2 : Fin M := ⟨(x.val + 2) % M, Nat.mod_lt _ (by omega)⟩
            have ha2 : a2 ∉ T := hnotT_from_x 2 (by omega) (by omega) (by omega)
            have ha2_odd : a2.val % 2 = 1 := by
              have h2 : 2 ∣ M := ⟨q, rfl⟩
              have ha1e : (x.val + 1) % M % 2 = 0 := by dsimp [a1] at ha1_odd; omega
              dsimp [a2]
              rw [Nat.mod_mod_of_dvd _ h2] at ha1e ⊢; omega
            have hw_eq : (⟨(a2.val + M - 5) % M, Nat.mod_lt _ (by omega)⟩ : Fin M) =
                ⟨(x.val + (M - 3)) % M, Nat.mod_lt _ (by omega)⟩ := by
              apply Fin.ext; dsimp [a2]
              have h1 : (x.val + 2) % M + M - 5 = ((x.val + 2) % M + (M - 5)) := by omega
              rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              congr 1; omega
            have hr1 := harc2 (M - 3) (by omega) (by omega)
            have hadj1 := cycPos_chord_odd hq a2 ha2_odd
            rw [hw_eq] at hadj1
            have ha2_step : (⟨(a1.val + 1) % M, Nat.mod_lt _ (by omega)⟩ : Fin M) = a2 := by
              apply Fin.ext; dsimp [a1, a2]
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have hadj2 := cycPos_step hq a1
            rw [ha2_step] at hadj2
            have hs1 : H.Adj (mkV ⟨(x.val + (M - 3)) % M, Nat.mod_lt _ (by omega)⟩
                (hnotT_from_x (M - 3) (by omega) (by omega) (by omega))) (mkV a2 ha2) := hadj1.symm
            have hs2 : H.Adj (mkV a2 ha2) (mkV a1 ha1) := hadj2.symm
            exact hr1.trans (hs1.reachable.trans hs2.reachable)
          · -- Case 3: a1 even, d = 2 -> chordEven goes to a1 + 5 = x + 6 in arc 2
            have ha1_even : a1.val % 2 = 0 := by omega
            have hw_eq : (⟨(a1.val + 5) % M, Nat.mod_lt _ (by omega)⟩ : Fin M) =
                ⟨(x.val + 6) % M, Nat.mod_lt _ (by omega)⟩ := by
              apply Fin.ext; dsimp [a1]
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have hr1 := harc2 6 (by omega) (by omega)
            have hadj0 := cycPos_chord_even hq a1 ha1_even
            rw [hw_eq] at hadj0
            exact hr1.trans (SimpleGraph.Adj.reachable hadj0.symm)
      exact hbase_to_a1.trans ha1_to_p

/-! ### Section 3: Modular IsAO2 circuit builder -/

def stepW (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def evalAll (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl stepW w

lemma evalAll_append (gs1 gs2 : List Gate) (w : List Bool) :
    evalAll (gs1 ++ gs2) w = evalAll gs2 (evalAll gs1 w) := by
  simp [evalAll, List.foldl_append]

lemma evalAll_snoc (gs : List Gate) (g : Gate) (w : List Bool) :
    evalAll (gs ++ [g]) w = stepW (evalAll gs w) g := by
  simp [evalAll, List.foldl_append]

lemma evalAll_length (gs : List Gate) (w : List Bool) :
    (evalAll gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [evalAll]
  | cons g gs ih =>
    simp only [evalAll, List.foldl_cons] at ih ⊢
    rw [ih (stepW w g)]
    simp [stepW]; omega

lemma evalAll_getD_lt (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (evalAll gs w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [evalAll, List.foldl_cons] at ih ⊢
    have hlt : i < (stepW w g).length := by simp [stepW]; omega
    rw [ih (stepW w g) hlt]
    simp [stepW, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

def Valid (N : ℕ) (gs : List Gate) (fs : List ((Fin N → Bool) → Bool)) : Prop :=
  (∀ x : Fin N → Bool, evalAll gs (List.ofFn x) = List.ofFn x ++ fs.map (fun f => f x)) ∧
  fs.length = gs.length ∧
  (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2) ∧
  (∀ j < gs.length, ∀ i ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, i < N + j)

def Wire (N : ℕ) (fs : List ((Fin N → Bool) → Bool)) (w : ℕ) (F : (Fin N → Bool) → Bool) : Prop :=
  w < N + fs.length ∧
  ∀ x : Fin N → Bool, (List.ofFn x ++ fs.map (fun f => f x)).getD w false = F x

lemma valid_nil (N : ℕ) : Valid N [] [] := by
  refine ⟨fun x => by simp [evalAll], rfl, ?_, ?_⟩ <;> simp

lemma wire_in {N : ℕ} (fs : List ((Fin N → Bool) → Bool)) (v : Fin N) :
    Wire N fs v.val (fun x => x v) := by
  refine ⟨by omega, fun x => ?_⟩
  rw [List.getD_append _ _ _ _ (by simp)]
  simp [List.getD_eq_getElem?_getD]

lemma wire_mono {N : ℕ} {fs : List ((Fin N → Bool) → Bool)} {w : ℕ}
    {F : (Fin N → Bool) → Bool} (h : Wire N fs w F) (fs' : List ((Fin N → Bool) → Bool)) :
    Wire N (fs ++ fs') w F := by
  refine ⟨by have := h.1; simp; omega, fun x => ?_⟩
  have hlen : w < (List.ofFn x ++ fs.map (fun f => f x)).length := by
    simp; exact h.1
  rw [List.map_append, ← List.append_assoc, List.getD_append _ _ _ _ hlen]
  exact h.2 x

lemma wire_new {N : ℕ} (fs : List ((Fin N → Bool) → Bool)) (F : (Fin N → Bool) → Bool) :
    Wire N (fs ++ [F]) (N + fs.length) F := by
  refine ⟨by simp, fun x => ?_⟩
  rw [List.map_append, ← List.append_assoc,
      List.getD_append_right _ _ _ _ (by simp)]
  have hsub : N + fs.length - (List.ofFn x ++ fs.map (fun f => f x)).length = 0 := by
    simp
  rw [hsub]; simp

lemma push_gate {N : ℕ} {gs : List Gate} {fs : List ((Fin N → Bool) → Bool)}
    (hv : Valid N gs fs) (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or)
    (a b : ℕ) (A B : (Fin N → Bool) → Bool) (ha : Wire N fs a A) (hb : Wire N fs b B) :
    Valid N (gs ++ [⟨op, [a, b]⟩]) (fs ++ [fun x => op.eval [A x, B x]]) ∧
      Wire N (fs ++ [fun x => op.eval [A x, B x]]) (N + fs.length)
        (fun x => op.eval [A x, B x]) := by
  obtain ⟨hsem, hlen, hgates, hrb⟩ := hv
  refine ⟨⟨?_, by simp [hlen], ?_, ?_⟩, wire_new fs _⟩
  · intro x
    rw [evalAll_snoc, hsem x]
    simp only [stepW, List.map_cons, List.map_nil, ha.2 x, hb.2 x, List.map_append,
      List.append_assoc]
  · intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact hgates g hg
    · simp only [List.mem_singleton] at hg; subst hg; exact ⟨hop, rfl⟩
  · intro j hj i hi
    rw [List.length_append, List.length_singleton] at hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · rw [List.getD_append _ _ _ _ hlt] at hi
      exact hrb j hlt i hi
    · rw [List.getD_append_right _ _ _ _ le_rfl] at hi
      simp only [Nat.sub_self, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · have := ha.1; omega
      · have := hb.1; omega

lemma push_or_chain {N : ℕ} :
    ∀ (rest : List (ℕ × ((Fin N → Bool) → Bool))) (gs : List Gate)
      (fs : List ((Fin N → Bool) → Bool)) (acc : ℕ) (F : (Fin N → Bool) → Bool),
      Valid N gs fs →
      Wire N fs acc F →
      (∀ p ∈ rest, Wire N fs p.1 p.2) →
      ∃ (gs' : List Gate) (fs' : List ((Fin N → Bool) → Bool)) (out : ℕ),
        gs'.length = rest.length ∧
        Valid N (gs ++ gs') (fs ++ fs') ∧
        Wire N (fs ++ fs') out (fun x => F x || rest.any (fun p => p.2 x)) := by
  intro rest
  induction rest with
  | nil =>
    intro gs fs acc F hv hacc _
    refine ⟨[], [], acc, rfl, by simpa using hv, ?_⟩
    simpa [Bool.or_false] using hacc
  | cons hd tl ih =>
    intro gs fs acc F hv hacc hrest
    have hhd : Wire N fs hd.1 hd.2 := hrest hd (List.mem_cons_self ..)
    obtain ⟨hv1, hw1⟩ := push_gate hv GateOp.or (Or.inr rfl) acc hd.1 F hd.2 hacc hhd
    have htl : ∀ p ∈ tl, Wire N (fs ++ [fun x => GateOp.or.eval [F x, hd.2 x]]) p.1 p.2 :=
      fun p hp => wire_mono (hrest p (List.mem_cons_of_mem hd hp)) _
    obtain ⟨gs', fs', out, hlen', hv2, hw2⟩ := ih _ _ _ _ hv1 hw1 htl
    refine ⟨[⟨GateOp.or, [acc, hd.1]⟩] ++ gs',
      [fun x => GateOp.or.eval [F x, hd.2 x]] ++ fs', out, by simp [hlen'],
      by simpa [List.append_assoc] using hv2, ?_⟩
    have heq : (fun x => GateOp.or.eval [F x, hd.2 x] || tl.any (fun p => p.2 x)) =
        (fun x => F x || (hd :: tl).any (fun p => p.2 x)) := by
      funext x
      simp [GateOp.eval, Bool.or_assoc]
    rw [heq] at hw2
    simpa [List.append_assoc] using hw2

lemma push_star {N : ℕ} {gs : List Gate} {fs : List ((Fin N → Bool) → Bool)}
    (hv : Valid N gs fs) (center : Fin N) (nbrs : List (Fin N)) (hne : nbrs ≠ []) :
    ∃ (gs' : List Gate) (fs' : List ((Fin N → Bool) → Bool)) (out : ℕ),
      gs'.length = nbrs.length ∧
      Valid N (gs ++ gs') (fs ++ fs') ∧
      Wire N (fs ++ fs') out (fun x => x center && nbrs.any (fun v => x v)) := by
  cases nbrs with
  | nil => exact absurd rfl hne
  | cons v0 rest =>
    let pairs := rest.map fun v => (v.val, fun x : Fin N → Bool => x v)
    have hrest : ∀ p ∈ pairs, Wire N fs p.1 p.2 := by
      intro p hp
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hp
      exact wire_in fs v
    obtain ⟨gs1, fs1, wOr, hlen1, hv1, hw1⟩ :=
      push_or_chain pairs gs fs v0.val (fun x => x v0) hv (wire_in fs v0) hrest
    obtain ⟨hv2, hw2⟩ := push_gate hv1 GateOp.and (Or.inl rfl) center.val wOr
      (fun x => x center) (fun x => x v0 || pairs.any (fun p => p.2 x))
      (wire_in (fs ++ fs1) center) hw1
    refine ⟨gs1 ++ [⟨GateOp.and, [center.val, wOr]⟩],
      fs1 ++ [fun x => GateOp.and.eval [x center, x v0 || pairs.any (fun p => p.2 x)]],
      N + (fs ++ fs1).length, by simp [hlen1, pairs],
      by simpa [List.append_assoc] using hv2, ?_⟩
    refine ⟨by have := hw2.1; simp only [List.length_append] at this ⊢; omega, fun x => ?_⟩
    have h := hw2.2 x
    rw [List.append_assoc] at h
    rw [h]
    simp [GateOp.eval, pairs, List.any_map, Function.comp_def]

lemma push_stars {N : ℕ} :
    ∀ (stars : List (Fin N × List (Fin N))) (gs : List Gate) (fs : List ((Fin N → Bool) → Bool)),
      Valid N gs fs →
      (∀ s ∈ stars, s.2 ≠ []) →
      ∃ (gs' : List Gate) (fs' : List ((Fin N → Bool) → Bool))
        (outs : List (ℕ × ((Fin N → Bool) → Bool))),
        gs'.length = (stars.map fun s => s.2.length).sum ∧
        outs.length = stars.length ∧
        Valid N (gs ++ gs') (fs ++ fs') ∧
        (∀ p ∈ outs, Wire N (fs ++ fs') p.1 p.2) ∧
        (∀ x, outs.any (fun p => p.2 x) =
          stars.any (fun s => x s.1 && s.2.any (fun v => x v))) := by
  intro stars
  induction stars with
  | nil =>
    intro gs fs hv _
    exact ⟨[], [], [], rfl, rfl, by simpa using hv, by simp, fun _ => rfl⟩
  | cons s tl ih =>
    intro gs fs hv hne
    obtain ⟨gs1, fs1, out1, hlen1, hv1, hw1⟩ := push_star hv s.1 s.2 (hne s (List.mem_cons_self ..))
    obtain ⟨gs2, fs2, outs2, hlen2, hol2, hv2, hws2, hany2⟩ :=
      ih _ _ hv1 (fun s' hs' => hne s' (List.mem_cons_of_mem s hs'))
    refine ⟨gs1 ++ gs2, fs1 ++ fs2,
      (out1, fun x => x s.1 && s.2.any (fun v => x v)) :: outs2,
      by simp [hlen1, hlen2], by simp [hol2],
      by simpa [List.append_assoc] using hv2, ?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · simpa [List.append_assoc] using wire_mono hw1 fs2
      · simpa [List.append_assoc] using hws2 p hp
    · intro x
      simp [hany2 x]

def shiftWire (n N off : ℕ) (emb : Fin n → Fin N) (w : ℕ) : ℕ :=
  if h : w < n then (emb ⟨w, h⟩).val else N + off + (w - n)

def shiftGate (n N off : ℕ) (emb : Fin n → Fin N) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (shiftWire n N off emb)⟩

lemma push_copy_prefix {n N : ℕ} (emb : Fin n → Fin N) (off : ℕ)
    (gsC : List Gate) (gs0 : List Gate) (fs0 : List ((Fin N → Bool) → Bool))
    (hoff : off = gs0.length)
    (hv0 : Valid N gs0 fs0)
    (hAO : ∀ g ∈ gsC, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2)
    (hRB : ∀ j < gsC.length, ∀ i ∈ (gsC.getD j ⟨GateOp.or, []⟩).inputs, i < n + j) :
    ∃ fsC : List ((Fin N → Bool) → Bool),
      fsC.length = gsC.length ∧
      Valid N (gs0 ++ gsC.map (shiftGate n N off emb)) (fs0 ++ fsC) ∧
      ∀ (x : Fin N → Bool) (w : ℕ), w < n + gsC.length →
        (List.ofFn x ++ (fs0 ++ fsC).map (fun f => f x)).getD (shiftWire n N off emb w) false =
          (evalAll gsC (List.ofFn (x ∘ emb))).getD w false := by
  induction gsC using List.reverseRecOn with
  | nil =>
    refine ⟨[], rfl, by simpa using hv0, ?_⟩
    intro x w hw
    have hw' : w < n := by simpa using hw
    simp only [shiftWire, hw', ↓reduceDIte, List.append_nil, evalAll, List.foldl_nil]
    rw [List.getD_append _ _ _ _ (by simp)]
    simp [List.getD_eq_getElem?_getD, hw', Function.comp_def]
  | append_singleton gsC g ih =>
    have hAO' : ∀ g' ∈ gsC, (g'.op = GateOp.and ∨ g'.op = GateOp.or) ∧ g'.inputs.length = 2 :=
      fun g' hg' => hAO g' (List.mem_append_left _ hg')
    have hRB' : ∀ j < gsC.length, ∀ i ∈ (gsC.getD j ⟨GateOp.or, []⟩).inputs, i < n + j := by
      intro j hj i hi
      have hi' : i ∈ ((gsC ++ [g]).getD j ⟨GateOp.or, []⟩).inputs := by
        rwa [List.getD_append _ _ _ _ hj]
      exact hRB j (by simp; omega) i hi'
    obtain ⟨fsC, hfsClen, hv1, hsim1⟩ := ih hAO' hRB'
    have hgAO := hAO g (by simp)
    have hgRB : ∀ i ∈ g.inputs, i < n + gsC.length := by
      intro i hi
      have hget : (gsC ++ [g]).getD gsC.length ⟨GateOp.or, []⟩ = g := by
        rw [List.getD_append_right _ _ _ _ le_rfl]; simp
      have hi' : i ∈ ((gsC ++ [g]).getD gsC.length ⟨GateOp.or, []⟩).inputs := by
        rw [hget]; exact hi
      exact hRB gsC.length (by simp) i hi'
    rcases hgAO with ⟨hgop, hglen⟩
    rcases List.length_eq_two.mp hglen with ⟨i1, i2, hginp⟩
    have hi1 : i1 < n + gsC.length := hgRB i1 (by rw [hginp]; simp)
    have hi2 : i2 < n + gsC.length := hgRB i2 (by rw [hginp]; simp)
    have hsw_lt : ∀ w, w < n + gsC.length → shiftWire n N off emb w < N + (fs0 ++ fsC).length := by
      intro w hw
      have hfs0len : fs0.length = gs0.length := hv0.2.1
      unfold shiftWire
      split_ifs with hwn
      · have := (emb ⟨w, hwn⟩).isLt; omega
      · simp [hfs0len, hfsClen, hoff]; omega
    have hw1 : Wire N (fs0 ++ fsC) (shiftWire n N off emb i1)
        (fun x => (evalAll gsC (List.ofFn (x ∘ emb))).getD i1 false) :=
      ⟨hsw_lt i1 hi1, fun x => hsim1 x i1 hi1⟩
    have hw2 : Wire N (fs0 ++ fsC) (shiftWire n N off emb i2)
        (fun x => (evalAll gsC (List.ofFn (x ∘ emb))).getD i2 false) :=
      ⟨hsw_lt i2 hi2, fun x => hsim1 x i2 hi2⟩
    let Fnew : (Fin N → Bool) → Bool := fun x =>
      g.op.eval [(evalAll gsC (List.ofFn (x ∘ emb))).getD i1 false,
                 (evalAll gsC (List.ofFn (x ∘ emb))).getD i2 false]
    obtain ⟨hv2, hwnew⟩ := push_gate hv1 g.op hgop
      (shiftWire n N off emb i1) (shiftWire n N off emb i2) _ _ hw1 hw2
    have hsg : shiftGate n N off emb g =
        ⟨g.op, [shiftWire n N off emb i1, shiftWire n N off emb i2]⟩ := by
      simp [shiftGate, hginp]
    refine ⟨fsC ++ [Fnew], by simp [hfsClen], ?_, ?_⟩
    · rw [List.map_append, List.map_singleton, hsg, ← List.append_assoc, ← List.append_assoc]
      exact hv2
    · intro x w hw
      rw [List.length_append, List.length_singleton] at hw
      rw [evalAll_snoc]
      by_cases hlt : w < n + gsC.length
      · have hw_len : w < (evalAll gsC (List.ofFn (x ∘ emb))).length := by
          rw [evalAll_length]; simp; exact hlt
        rw [show stepW (evalAll gsC (List.ofFn (x ∘ emb))) g =
              evalAll gsC (List.ofFn (x ∘ emb)) ++
                [g.op.eval (g.inputs.map fun i => (evalAll gsC (List.ofFn (x ∘ emb))).getD i false)]
              from rfl,
            List.getD_append _ _ _ _ hw_len]
        have hwm := wire_mono (⟨hsw_lt w hlt, fun y => hsim1 y w hlt⟩ :
          Wire N (fs0 ++ fsC) (shiftWire n N off emb w)
            (fun y => (evalAll gsC (List.ofFn (y ∘ emb))).getD w false)) [Fnew]
        rw [← List.append_assoc]
        exact hwm.2 x
      · have heqw : w = n + gsC.length := by omega
        subst heqw
        have hfs0len : fs0.length = gs0.length := hv0.2.1
        have hsw_eq : shiftWire n N off emb (n + gsC.length) = N + (fs0 ++ fsC).length := by
          unfold shiftWire
          have hnot : ¬n + gsC.length < n := by omega
          simp only [hnot, ↓reduceDIte]
          simp [hfs0len, hfsClen, hoff]; omega
        rw [← List.append_assoc, hsw_eq, hwnew.2 x]
        have hlen_c : (evalAll gsC (List.ofFn (x ∘ emb))).length = n + gsC.length := by
          rw [evalAll_length]; simp
        unfold stepW
        rw [List.getD_append_right _ _ _ _ (by omega), hlen_c, Nat.sub_self]
        simp [hginp]

lemma push_copies {n N : ℕ} (C : Circuit) (hAO : IsAO2 n C) (hout : C.output < n + C.size) :
    ∀ (embs : List (Fin n → Fin N)) (gs : List Gate) (fs : List ((Fin N → Bool) → Bool)),
      Valid N gs fs →
      ∃ (gs' : List Gate) (fs' : List ((Fin N → Bool) → Bool))
        (outs : List (ℕ × ((Fin N → Bool) → Bool))),
        gs'.length = embs.length * C.size ∧
        outs.length = embs.length ∧
        Valid N (gs ++ gs') (fs ++ fs') ∧
        (∀ p ∈ outs, Wire N (fs ++ fs') p.1 p.2) ∧
        (∀ x, outs.any (fun p => p.2 x) =
          embs.any (fun emb => C.eval (List.ofFn (x ∘ emb)))) := by
  intro embs
  induction embs with
  | nil =>
    intro gs fs hv
    exact ⟨[], [], [], by simp, rfl, by simpa using hv, by simp, fun _ => rfl⟩
  | cons emb tl ih =>
    intro gs fs hv
    have hAO' : ∀ g ∈ C.gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2 :=
      fun g hg => ⟨hAO.1 g hg, hAO.2.2 g hg⟩
    have hRB' : ∀ j < C.gates.length, ∀ i ∈ (C.gates.getD j ⟨GateOp.or, []⟩).inputs, i < n + j :=
      fun j hj i hi => hAO.2.1 j hj i hi
    obtain ⟨fs1, hfs1len, hv1, hsim1⟩ := push_copy_prefix emb gs.length C.gates gs fs rfl hv hAO' hRB'
    have hfs0len : fs.length = gs.length := hv.2.1
    have hout_lt : shiftWire n N gs.length emb C.output < N + (fs ++ fs1).length := by
      unfold shiftWire
      split_ifs with hlt
      · have := (emb ⟨C.output, hlt⟩).isLt; omega
      · simp [hfs0len, hfs1len]; unfold Circuit.size at hout; omega
    have hw1 : Wire N (fs ++ fs1) (shiftWire n N gs.length emb C.output)
        (fun x => C.eval (List.ofFn (x ∘ emb))) :=
      ⟨hout_lt, fun x => hsim1 x C.output hout⟩
    obtain ⟨gs2, fs2, outs2, hlen2, hol2, hv2, hws2, hany2⟩ := ih _ _ hv1
    refine ⟨C.gates.map (shiftGate n N gs.length emb) ++ gs2, fs1 ++ fs2,
      (shiftWire n N gs.length emb C.output, fun x => C.eval (List.ofFn (x ∘ emb))) :: outs2,
      by simp only [List.length_append, List.length_map, List.length_cons, hlen2, Circuit.size]
         rw [Nat.add_mul, one_mul, Nat.add_comm], by simp [hol2],
      by simpa [List.append_assoc] using hv2, ?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · simpa [List.append_assoc] using wire_mono hw1 fs2
      · simpa [List.append_assoc] using hws2 p hp
    · intro x
      simp [hany2 x]

lemma valid_to_isAO2 {N : ℕ} {gs : List Gate} {fs : List ((Fin N → Bool) → Bool)} {out : ℕ}
    {F : (Fin N → Bool) → Bool} (hv : Valid N gs fs) (hw : Wire N fs out F) :
    IsAO2 N ⟨gs, out⟩ ∧ circuitFun N ⟨gs, out⟩ = F := by
  obtain ⟨hsem, _, hgates, hrb⟩ := hv
  refine ⟨⟨fun g hg => (hgates g hg).1, fun j hj i hi => hrb j hj i hi,
           fun g hg => (hgates g hg).2⟩, ?_⟩
  funext x
  change (evalAll gs (List.ofFn x)).getD out false = F x
  rw [hsem x]
  exact hw.2 x

/-! ### Section 4: The amplified graph on AmpV m t (10 * q0) -/

abbrev LeftV (m t q : ℕ) := (Fin m × Fin t) ⊕ Fin q ⊕ Fin q
abbrev RightV (m t q : ℕ) := (Fin m × Fin t) ⊕ Fin q ⊕ Fin q
abbrev AmpV (m t q : ℕ) := LeftV m t q ⊕ RightV m t q

def vA0 {m t q : ℕ} (i : Fin m) (r : Fin t) : AmpV m t q := Sum.inl (Sum.inl (i, r))
def vX1 {m t q : ℕ} (x : Fin q) : AmpV m t q := Sum.inl (Sum.inr (Sum.inl x))
def vWL {m t q : ℕ} (x : Fin q) : AmpV m t q := Sum.inl (Sum.inr (Sum.inr x))
def vB0 {m t q : ℕ} (i : Fin m) (r : Fin t) : AmpV m t q := Sum.inr (Sum.inl (i, r))
def vWR {m t q : ℕ} (x : Fin q) : AmpV m t q := Sum.inr (Sum.inr (Sum.inl x))
def vY2 {m t q : ℕ} (x : Fin q) : AmpV m t q := Sum.inr (Sum.inr (Sum.inr x))

lemma mul_add_lt_mul {a b c d : ℕ} (ha : a < c) (hb : b < d) : a * d + b < c * d := by
  have h1 : (a + 1) * d ≤ c * d := Nat.mul_le_mul_right d ha
  rw [Nat.add_mul, one_mul] at h1
  omega

lemma mul_add_inj {a1 a2 b1 b2 d : ℕ} (hb1 : b1 < d) (hb2 : b2 < d)
    (heq : a1 * d + b1 = a2 * d + b2) : a1 = a2 ∧ b1 = b2 := by
  have ha : a1 = a2 := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := Nat.mul_le_mul_right d h; rw [Nat.succ_mul] at this; omega
    · have := Nat.mul_le_mul_right d h; rw [Nat.succ_mul] at this; omega
  exact ⟨ha, by subst ha; omega⟩

def slotUL {m t uL q0 : ℕ} (hs : m * uL + 3 * (m * t) + 3 ≤ q0) (i : Fin m) (j : Fin uL) :
    Fin (10 * q0) :=
  ⟨10 * (i.val * uL + j.val), by have := mul_add_lt_mul i.isLt j.isLt; omega⟩

def slotAttA {m t uL q0 : ℕ} (hs : m * uL + 3 * (m * t) + 3 ≤ q0)
    (i : Fin m) (r : Fin t) (d : Fin 3) : Fin (10 * q0) :=
  ⟨10 * (m * uL + 3 * (i.val * t + r.val) + d.val), by
    have := mul_add_lt_mul i.isLt r.isLt; have := d.isLt; omega⟩

def slotBrR {m t uL q0 : ℕ} (hs : m * uL + 3 * (m * t) + 3 ≤ q0) (d : Fin 3) : Fin (10 * q0) :=
  ⟨10 * (m * uL + 3 * (m * t) + d.val), by have := d.isLt; omega⟩

def slotUR {m t uR q0 : ℕ} (hs : m * uR + 3 * (m * t) + 3 ≤ q0) (i : Fin m) (k : Fin uR) :
    Fin (10 * q0) :=
  ⟨10 * (i.val * uR + k.val), by have := mul_add_lt_mul i.isLt k.isLt; omega⟩

def slotAttB {m t uR q0 : ℕ} (hs : m * uR + 3 * (m * t) + 3 ≤ q0)
    (i : Fin m) (r : Fin t) (d : Fin 3) : Fin (10 * q0) :=
  ⟨10 * (m * uR + 3 * (i.val * t + r.val) + d.val), by
    have := mul_add_lt_mul i.isLt r.isLt; have := d.isLt; omega⟩

def slotBrL {m t uR q0 : ℕ} (hs : m * uR + 3 * (m * t) + 3 ≤ q0) (d : Fin 3) : Fin (10 * q0) :=
  ⟨10 * (m * uR + 3 * (m * t) + d.val), by have := d.isLt; omega⟩

lemma slotUL_inj {m t uL q0 : ℕ} (hs : m * uL + 3 * (m * t) + 3 ≤ q0)
    {i1 i2 : Fin m} {j1 j2 : Fin uL} (h : slotUL hs i1 j1 = slotUL hs i2 j2) :
    i1 = i2 ∧ j1 = j2 := by
  have hv : i1.val * uL + j1.val = i2.val * uL + j2.val := by
    have := congrArg Fin.val h; dsimp [slotUL] at this; omega
  obtain ⟨hi, hj⟩ := mul_add_inj j1.isLt j2.isLt hv
  exact ⟨Fin.ext hi, Fin.ext hj⟩

lemma slotUR_inj {m t uR q0 : ℕ} (hs : m * uR + 3 * (m * t) + 3 ≤ q0)
    {i1 i2 : Fin m} {k1 k2 : Fin uR} (h : slotUR hs i1 k1 = slotUR hs i2 k2) :
    i1 = i2 ∧ k1 = k2 := by
  have hv : i1.val * uR + k1.val = i2.val * uR + k2.val := by
    have := congrArg Fin.val h; dsimp [slotUR] at this; omega
  obtain ⟨hi, hk⟩ := mul_add_inj k1.isLt k2.isLt hv
  exact ⟨Fin.ext hi, Fin.ext hk⟩

lemma slotAttA_inj {m t uL q0 : ℕ} (hs : m * uL + 3 * (m * t) + 3 ≤ q0)
    {i1 i2 : Fin m} {r1 r2 : Fin t} {d1 d2 : Fin 3}
    (h : slotAttA hs i1 r1 d1 = slotAttA hs i2 r2 d2) :
    i1 = i2 ∧ r1 = r2 ∧ d1 = d2 := by
  have hv : 3 * (i1.val * t + r1.val) + d1.val = 3 * (i2.val * t + r2.val) + d2.val := by
    have := congrArg Fin.val h; dsimp [slotAttA] at this; omega
  have hd : d1.val = d2.val := by omega
  have hir : i1.val * t + r1.val = i2.val * t + r2.val := by omega
  obtain ⟨hi, hr⟩ := mul_add_inj r1.isLt r2.isLt hir
  exact ⟨Fin.ext hi, Fin.ext hr, Fin.ext hd⟩

lemma slotAttB_inj {m t uR q0 : ℕ} (hs : m * uR + 3 * (m * t) + 3 ≤ q0)
    {i1 i2 : Fin m} {r1 r2 : Fin t} {d1 d2 : Fin 3}
    (h : slotAttB hs i1 r1 d1 = slotAttB hs i2 r2 d2) :
    i1 = i2 ∧ r1 = r2 ∧ d1 = d2 := by
  have hv : 3 * (i1.val * t + r1.val) + d1.val = 3 * (i2.val * t + r2.val) + d2.val := by
    have := congrArg Fin.val h; dsimp [slotAttB] at this; omega
  have hd : d1.val = d2.val := by omega
  have hir : i1.val * t + r1.val = i2.val * t + r2.val := by omega
  obtain ⟨hi, hr⟩ := mul_add_inj r1.isLt r2.isLt hir
  exact ⟨Fin.ext hi, Fin.ext hr, Fin.ext hd⟩

lemma slotBrR_inj {m t uL q0 : ℕ} (hs : m * uL + 3 * (m * t) + 3 ≤ q0)
    {d1 d2 : Fin 3} (h : slotBrR hs d1 = slotBrR hs d2) : d1 = d2 := by
  apply Fin.ext; have := congrArg Fin.val h; dsimp [slotBrR] at this; omega

lemma slotBrL_inj {m t uR q0 : ℕ} (hs : m * uR + 3 * (m * t) + 3 ≤ q0)
    {d1 d2 : Fin 3} (h : slotBrL hs d1 = slotBrL hs d2) : d1 = d2 := by
  apply Fin.ext; have := congrArg Fin.val h; dsimp [slotBrL] at this; omega

def dirAdj {n t uL uR m q0 : ℕ} (G : SimpleGraph (Fin n))
    (eG : (Fin t ⊕ Fin uL) ⊕ (Fin t ⊕ Fin uR) ≃ Fin n)
    (hsL : m * uL + 3 * (m * t) + 3 ≤ q0) (hsR : m * uR + 3 * (m * t) + 3 ≤ q0) :
    LeftV m t (10 * q0) → RightV m t (10 * q0) → Prop
  | Sum.inl (i, r), Sum.inl (i', r') =>
      i = i' ∧ G.Adj (eG (Sum.inl (Sum.inl r))) (eG (Sum.inr (Sum.inl r')))
  | Sum.inl (i, r), Sum.inr (Sum.inr y) =>
      ∃ k : Fin uR, y = slotUR hsR i k ∧
        G.Adj (eG (Sum.inl (Sum.inl r))) (eG (Sum.inr (Sum.inr k)))
  | Sum.inl (i, r), Sum.inr (Sum.inl wR) =>
      ∃ d : Fin 3, wR = slotAttA hsL i r d
  | Sum.inr (Sum.inl x), Sum.inl (i, r') =>
      ∃ j : Fin uL, x = slotUL hsL i j ∧
        G.Adj (eG (Sum.inl (Sum.inr j))) (eG (Sum.inr (Sum.inl r')))
  | Sum.inr (Sum.inl x), Sum.inr (Sum.inl wR) =>
      cycAdj (10 * q0) x wR
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) =>
      False
  | Sum.inr (Sum.inr wL), Sum.inl (i, r') =>
      ∃ d : Fin 3, wL = slotAttB hsR i r' d
  | Sum.inr (Sum.inr wL), Sum.inr (Sum.inl wR) =>
      ∃ d : Fin 3, wL = slotBrL hsR d ∧ wR = slotBrR hsL d
  | Sum.inr (Sum.inr wL), Sum.inr (Sum.inr y) =>
      cycAdj (10 * q0) y wL

def ampGraph0 {n t uL uR m q0 : ℕ} (G : SimpleGraph (Fin n))
    (eG : (Fin t ⊕ Fin uL) ⊕ (Fin t ⊕ Fin uR) ≃ Fin n)
    (hsL : m * uL + 3 * (m * t) + 3 ≤ q0) (hsR : m * uR + 3 * (m * t) + 3 ≤ q0) :
    SimpleGraph (AmpV m t (10 * q0)) where
  Adj u v := match u, v with
    | Sum.inl l, Sum.inr r => dirAdj G eG hsL hsR l r
    | Sum.inr r, Sum.inl l => dirAdj G eG hsL hsR l r
    | _, _ => False
  symm := ⟨fun u v h => by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h => by cases u <;> exact h⟩

def copyEmb0 {n t uL uR m q0 : ℕ}
    (eG : (Fin t ⊕ Fin uL) ⊕ (Fin t ⊕ Fin uR) ≃ Fin n)
    (hsL : m * uL + 3 * (m * t) + 3 ≤ q0) (hsR : m * uR + 3 * (m * t) + 3 ≤ q0)
    (i : Fin m) (v : Fin n) : AmpV m t (10 * q0) :=
  match eG.symm v with
  | Sum.inl (Sum.inl r) => vA0 i r
  | Sum.inl (Sum.inr j) => vX1 (slotUL hsL i j)
  | Sum.inr (Sum.inl r) => vB0 i r
  | Sum.inr (Sum.inr k) => vY2 (slotUR hsR i k)

lemma noFourCycle_unique {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (h : NoFourCycle G) {a b w1 w2 : Fin n} (hne : a ≠ b)
    (h1a : G.Adj a w1) (h1b : G.Adj b w1) (h2a : G.Adj a w2) (h2b : G.Adj b w2) :
    w1 = w2 :=
  Finset.card_le_one.mp (h a b hne) w1
    (Finset.mem_filter.mpr ⟨Finset.mem_univ w1, h1a, h1b⟩) w2
    (Finset.mem_filter.mpr ⟨Finset.mem_univ w2, h2a, h2b⟩)

lemma ampGraph0_bipartite {n t uL uR m q0 : ℕ} (G : SimpleGraph (Fin n))
    (eG : (Fin t ⊕ Fin uL) ⊕ (Fin t ⊕ Fin uR) ≃ Fin n)
    (hsL : m * uL + 3 * (m * t) + 3 ≤ q0) (hsR : m * uR + 3 * (m * t) + 3 ≤ q0) :
    (ampGraph0 G eG hsL hsR).IsBipartite :=
  ⟨SimpleGraph.Coloring.mk
    (fun u => match u with | Sum.inl _ => (0 : Fin 2) | Sum.inr _ => (1 : Fin 2))
    (fun {u v} h => by cases u <;> cases v <;> simp [ampGraph0] at h ⊢)⟩

lemma ampGraph0_perfectMatching {n t uL uR m q0 : ℕ} (G : SimpleGraph (Fin n))
    (eG : (Fin t ⊕ Fin uL) ⊕ (Fin t ⊕ Fin uR) ≃ Fin n)
    (hsL : m * uL + 3 * (m * t) + 3 ≤ q0) (hsR : m * uR + 3 * (m * t) + 3 ≤ q0)
    (hmatch : ∀ r : Fin t, G.Adj (eG (Sum.inl (Sum.inl r))) (eG (Sum.inr (Sum.inl r)))) :
    ∃ M : (ampGraph0 G eG hsL hsR).Subgraph, M.IsPerfectMatching := by
  let mate : AmpV m t (10 * q0) → AmpV m t (10 * q0)
    | Sum.inl (Sum.inl p) => Sum.inr (Sum.inl p)
    | Sum.inr (Sum.inl p) => Sum.inl (Sum.inl p)
    | Sum.inl (Sum.inr (Sum.inl x)) => Sum.inr (Sum.inr (Sum.inl x))
    | Sum.inr (Sum.inr (Sum.inl x)) => Sum.inl (Sum.inr (Sum.inl x))
    | Sum.inl (Sum.inr (Sum.inr x)) => Sum.inr (Sum.inr (Sum.inr x))
    | Sum.inr (Sum.inr (Sum.inr x)) => Sum.inl (Sum.inr (Sum.inr x))
  have hmate_inv : ∀ u, mate (mate u) = u := by
    intro u; rcases u with (p | x | x) | (p | x | x) <;> rfl
  have hmate_adj : ∀ u, (ampGraph0 G eG hsL hsR).Adj u (mate u) := by
    intro u
    rcases u with (⟨i, r⟩ | x | x) | (⟨i, r⟩ | x | x)
    · exact ⟨rfl, hmatch r⟩
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact ⟨rfl, hmatch r⟩
    · exact Or.inl rfl
    · exact Or.inl rfl
  let M : (ampGraph0 G eG hsL hsR).Subgraph := {
    verts := Set.univ
    Adj := fun u v => v = mate u
    adj_sub := fun {u v} h => by rw [h]; exact hmate_adj u
    edge_vert := fun _ => Set.mem_univ _
    symm := ⟨fun {u v} h => by rw [h, hmate_inv]⟩
  }
  refine ⟨M, SimpleGraph.Subgraph.isPerfectMatching_iff.mpr fun v => ?_⟩
  exact ⟨mate v, rfl, fun w hw => hw⟩

def isRightOutside {m t uR q0 : ℕ} (hsR : m * uR + 3 * (m * t) + 3 ≤ q0) :
    RightV m t (10 * q0) → Prop
  | Sum.inl _ => True
  | Sum.inr (Sum.inl _) => True
  | Sum.inr (Sum.inr y) => ∃ i k, y = slotUR hsR i k

def isLeftOutside {m t uL q0 : ℕ} (hsL : m * uL + 3 * (m * t) + 3 ≤ q0) :
    LeftV m t (10 * q0) → Prop
  | Sum.inl _ => True
  | Sum.inr (Sum.inr _) => True
  | Sum.inr (Sum.inl x) => ∃ i j, x = slotUL hsL i j

lemma wL_unique_outside {n t uL uR m q0 : ℕ} (G : SimpleGraph (Fin n))
    (eG : (Fin t ⊕ Fin uL) ⊕ (Fin t ⊕ Fin uR) ≃ Fin n)
    (hsL : m * uL + 3 * (m * t) + 3 ≤ q0) (hsR : m * uR + 3 * (m * t) + 3 ≤ q0)
    (wL : Fin (10 * q0)) (r1 r2 : RightV m t (10 * q0))
    (h1 : dirAdj G eG hsL hsR (Sum.inr (Sum.inr wL)) r1)
    (h2 : dirAdj G eG hsL hsR (Sum.inr (Sum.inr wL)) r2)
    (ho1 : isRightOutside hsR r1) (ho2 : isRightOutside hsR r2) :
    r1 = r2 := by
  rcases r1 with ⟨i1, p1⟩ | wR1 | y1 <;> rcases r2 with ⟨i2, p2⟩ | wR2 | y2
  · obtain ⟨d1, hd1⟩ := h1; obtain ⟨d2, hd2⟩ := h2
    obtain ⟨hi, hp, _⟩ := slotAttB_inj hsR (hd1.symm.trans hd2)
    subst hi; subst hp; rfl
  · exfalso
    obtain ⟨d1, hd1⟩ := h1; obtain ⟨d2, hd2, _⟩ := h2
    have hv := congrArg Fin.val (hd1.symm.trans hd2)
    dsimp [slotAttB, slotBrL] at hv
    have := mul_add_lt_mul i1.isLt p1.isLt; have := d1.isLt; have := d2.isLt; omega
  · exfalso
    obtain ⟨d1, hd1⟩ := h1; obtain ⟨i2, k2, rfl⟩ := ho2
    have hslot := cycAdj_mul10_slot (i2.val * uR + k2.val)
      (by have := mul_add_lt_mul i2.isLt k2.isLt; omega) wL h2
    have hdiv : wL.val / 10 = m * uR + 3 * (i1.val * t + p1.val) + d1.val := by
      rw [hd1]; dsimp [slotAttB]; omega
    have := mul_add_lt_mul i2.isLt k2.isLt; omega
  · exfalso
    obtain ⟨d1, hd1, _⟩ := h1; obtain ⟨d2, hd2⟩ := h2
    have hv := congrArg Fin.val (hd1.symm.trans hd2)
    dsimp [slotAttB, slotBrL] at hv
    have := mul_add_lt_mul i2.isLt p2.isLt; have := d1.isLt; have := d2.isLt; omega
  · obtain ⟨d1, hd1, hw1⟩ := h1; obtain ⟨d2, hd2, hw2⟩ := h2
    have hd := slotBrL_inj hsR (hd1.symm.trans hd2)
    subst hd; rw [hw1, hw2]
  · exfalso
    obtain ⟨d1, hd1, _⟩ := h1; obtain ⟨i2, k2, rfl⟩ := ho2
    have hslot := cycAdj_mul10_slot (i2.val * uR + k2.val)
      (by have := mul_add_lt_mul i2.isLt k2.isLt; omega) wL h2
    have hdiv : wL.val / 10 = m * uR + 3 * (m * t) + d1.val := by
      rw [hd1]; dsimp [slotBrL]; omega
    have := mul_add_lt_mul i2.isLt k2.isLt; omega
  · exfalso
    obtain ⟨i1, k1, rfl⟩ := ho1; obtain ⟨d2, hd2⟩ := h2
    have hslot := cycAdj_mul10_slot (i1.val * uR + k1.val)
      (by have := mul_add_lt_mul i1.isLt k1.isLt; omega) wL h1
    have hdiv : wL.val / 10 = m * uR + 3 * (i2.val * t + p2.val) + d2.val := by
      rw [hd2]; dsimp [slotAttB]; omega
    have := mul_add_lt_mul i1.isLt k1.isLt; omega
  · exfalso
    obtain ⟨i1, k1, rfl⟩ := ho1; obtain ⟨d2, hd2, _⟩ := h2
    have hslot := cycAdj_mul10_slot (i1.val * uR + k1.val)
      (by have := mul_add_lt_mul i1.isLt k1.isLt; omega) wL h1
    have hdiv : wL.val / 10 = m * uR + 3 * (m * t) + d2.val := by
      rw [hd2]; dsimp [slotBrL]; omega
    have := mul_add_lt_mul i1.isLt k1.isLt; omega
  · obtain ⟨i1, k1, rfl⟩ := ho1; obtain ⟨i2, k2, rfl⟩ := ho2
    have hs1 := cycAdj_mul10_slot (i1.val * uR + k1.val)
      (by have := mul_add_lt_mul i1.isLt k1.isLt; omega) wL h1
    have hs2 := cycAdj_mul10_slot (i2.val * uR + k2.val)
      (by have := mul_add_lt_mul i2.isLt k2.isLt; omega) wL h2
    obtain ⟨hi, hk⟩ := mul_add_inj k1.isLt k2.isLt (hs1.symm.trans hs2)
    have hi' : i1 = i2 := Fin.ext hi
    have hk' : k1 = k2 := Fin.ext hk
    subst hi'; subst hk'; rfl

lemma wR_unique_outside {n t uL uR m q0 : ℕ} (G : SimpleGraph (Fin n))
    (eG : (Fin t ⊕ Fin uL) ⊕ (Fin t ⊕ Fin uR) ≃ Fin n)
    (hsL : m * uL + 3 * (m * t) + 3 ≤ q0) (hsR : m * uR + 3 * (m * t) + 3 ≤ q0)
    (wR : Fin (10 * q0)) (l1 l2 : LeftV m t (10 * q0))
    (h1 : dirAdj G eG hsL hsR l1 (Sum.inr (Sum.inl wR)))
    (h2 : dirAdj G eG hsL hsR l2 (Sum.inr (Sum.inl wR)))
    (ho1 : isLeftOutside hsL l1) (ho2 : isLeftOutside hsL l2) :
    l1 = l2 := by
  rcases l1 with ⟨i1, p1⟩ | x1 | wL1 <;> rcases l2 with ⟨i2, p2⟩ | x2 | wL2
  · obtain ⟨d1, hd1⟩ := h1; obtain ⟨d2, hd2⟩ := h2
    obtain ⟨hi, hp, _⟩ := slotAttA_inj hsL (hd1.symm.trans hd2)
    subst hi; subst hp; rfl
  · exfalso
    obtain ⟨d1, hd1⟩ := h1; obtain ⟨i2, j2, rfl⟩ := ho2
    have hslot := cycAdj_mul10_slot (i2.val * uL + j2.val)
      (by have := mul_add_lt_mul i2.isLt j2.isLt; omega) wR h2
    have hdiv : wR.val / 10 = m * uL + 3 * (i1.val * t + p1.val) + d1.val := by
      rw [hd1]; dsimp [slotAttA]; omega
    have := mul_add_lt_mul i2.isLt j2.isLt; omega
  · exfalso
    obtain ⟨d1, hd1⟩ := h1; obtain ⟨d2, _, hd2⟩ := h2
    have hv := congrArg Fin.val (hd1.symm.trans hd2)
    dsimp [slotAttA, slotBrR] at hv
    have := mul_add_lt_mul i1.isLt p1.isLt; have := d1.isLt; have := d2.isLt; omega
  · exfalso
    obtain ⟨i1, j1, rfl⟩ := ho1; obtain ⟨d2, hd2⟩ := h2
    have hslot := cycAdj_mul10_slot (i1.val * uL + j1.val)
      (by have := mul_add_lt_mul i1.isLt j1.isLt; omega) wR h1
    have hdiv : wR.val / 10 = m * uL + 3 * (i2.val * t + p2.val) + d2.val := by
      rw [hd2]; dsimp [slotAttA]; omega
    have := mul_add_lt_mul i1.isLt j1.isLt; omega
  · obtain ⟨i1, j1, rfl⟩ := ho1; obtain ⟨i2, j2, rfl⟩ := ho2
    have hs1 := cycAdj_mul10_slot (i1.val * uL + j1.val)
      (by have := mul_add_lt_mul i1.isLt j1.isLt; omega) wR h1
    have hs2 := cycAdj_mul10_slot (i2.val * uL + j2.val)
      (by have := mul_add_lt_mul i2.isLt j2.isLt; omega) wR h2
    obtain ⟨hi, hj⟩ := mul_add_inj j1.isLt j2.isLt (hs1.symm.trans hs2)
    have hi' : i1 = i2 := Fin.ext hi
    have hj' : j1 = j2 := Fin.ext hj
    subst hi'; subst hj'; rfl
  · exfalso
    obtain ⟨i1, j1, rfl⟩ := ho1; obtain ⟨d2, _, hd2⟩ := h2
    have hslot := cycAdj_mul10_slot (i1.val * uL + j1.val)
      (by have := mul_add_lt_mul i1.isLt j1.isLt; omega) wR h1
    have hdiv : wR.val / 10 = m * uL + 3 * (m * t) + d2.val := by
      rw [hd2]; dsimp [slotBrR]; omega
    have := mul_add_lt_mul i1.isLt j1.isLt; omega
  · exfalso
    obtain ⟨d1, _, hd1⟩ := h1; obtain ⟨d2, hd2⟩ := h2
    have hv := congrArg Fin.val (hd1.symm.trans hd2)
    dsimp [slotAttA, slotBrR] at hv
    have := mul_add_lt_mul i2.isLt p2.isLt; have := d1.isLt; have := d2.isLt; omega
  · exfalso
    obtain ⟨d1, _, hd1⟩ := h1; obtain ⟨i2, j2, rfl⟩ := ho2
    have hslot := cycAdj_mul10_slot (i2.val * uL + j2.val)
      (by have := mul_add_lt_mul i2.isLt j2.isLt; omega) wR h2
    have hdiv : wR.val / 10 = m * uL + 3 * (m * t) + d1.val := by
      rw [hd1]; dsimp [slotBrR]; omega
    have := mul_add_lt_mul i2.isLt j2.isLt; omega
  · obtain ⟨d1, hw1, hd1⟩ := h1; obtain ⟨d2, hw2, hd2⟩ := h2
    have hd := slotBrR_inj hsL (hd1.symm.trans hd2)
    subst hd; rw [hw1, hw2]

lemma dirAdj_noC4_left {n t uL uR m q0 : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hno4 : NoFourCycle G)
    (eG : (Fin t ⊕ Fin uL) ⊕ (Fin t ⊕ Fin uR) ≃ Fin n)
    (hq0 : 1 ≤ q0)
    (hsL : m * uL + 3 * (m * t) + 3 ≤ q0) (hsR : m * uR + 3 * (m * t) + 3 ≤ q0)
    {l1 l2 : LeftV m t (10 * q0)} (hne : l1 ≠ l2)
    {r1 r2 : RightV m t (10 * q0)}
    (h11 : dirAdj G eG hsL hsR l1 r1) (h21 : dirAdj G eG hsL hsR l2 r1)
    (h12 : dirAdj G eG hsL hsR l1 r2) (h22 : dirAdj G eG hsL hsR l2 r2) :
    r1 = r2 := by
  have hq : 10 ≤ 10 * q0 := by omega
  have hA0_out : ∀ (p : Fin m × Fin t) (r : RightV m t (10 * q0)),
      dirAdj G eG hsL hsR (Sum.inl p) r → isRightOutside hsR r := by
    intro ⟨i, p⟩ r hr
    rcases r with _ | _ | y
    · trivial
    · trivial
    · obtain ⟨k, hy, _⟩ := hr; exact ⟨i, k, hy⟩
  have hX1_out : ∀ (x : Fin (10 * q0)) (r : RightV m t (10 * q0)),
      dirAdj G eG hsL hsR (Sum.inr (Sum.inl x)) r → isRightOutside hsR r := by
    intro x r hr
    rcases r with _ | _ | y
    · trivial
    · trivial
    · exact False.elim hr
  have hG_from_A0 : ∀ (i : Fin m) (p1 p2 : Fin t) (hp : p1 ≠ p2)
      (r1 r2 : RightV m t (10 * q0)),
      dirAdj G eG hsL hsR (Sum.inl (i, p1)) r1 →
      dirAdj G eG hsL hsR (Sum.inl (i, p2)) r1 →
      dirAdj G eG hsL hsR (Sum.inl (i, p1)) r2 →
      dirAdj G eG hsL hsR (Sum.inl (i, p2)) r2 →
      r1 = r2 := by
    intro i p1 p2 hp r1 r2 ha1 hb1 ha2 hb2
    have hnotWR : ∀ wR, ¬(dirAdj G eG hsL hsR (Sum.inl (i, p1)) (Sum.inr (Sum.inl wR)) ∧
        dirAdj G eG hsL hsR (Sum.inl (i, p2)) (Sum.inr (Sum.inl wR))) := by
      rintro wR ⟨h1, h2⟩
      have heq := wR_unique_outside G eG hsL hsR wR _ _ h1 h2 trivial trivial
      exact hp (congrArg Prod.snd (Sum.inl.inj heq))
    have hneG : eG (Sum.inl (Sum.inl p1)) ≠ eG (Sum.inl (Sum.inl p2)) :=
      fun h => hp (Sum.inl.inj (Sum.inl.inj (eG.injective h)))
    rcases r1 with ⟨i1, q1⟩ | wR1 | y1 <;> rcases r2 with ⟨i2, q2⟩ | wR2 | y2
    · obtain ⟨rfl, hg11⟩ := ha1; obtain ⟨_, hg21⟩ := hb1
      obtain ⟨rfl, hg12⟩ := ha2; obtain ⟨_, hg22⟩ := hb2
      have hq := noFourCycle_unique hno4 hneG hg11 hg21 hg12 hg22
      have hq' : q1 = q2 := Sum.inl.inj (Sum.inr.inj (eG.injective hq))
      subst hq'; rfl
    · exact False.elim (hnotWR wR2 ⟨ha2, hb2⟩)
    · obtain ⟨rfl, hg11⟩ := ha1; obtain ⟨_, hg21⟩ := hb1
      obtain ⟨k2, rfl, hg12⟩ := ha2; obtain ⟨k2', hk2, hg22⟩ := hb2
      have hq := noFourCycle_unique hno4 hneG hg11 hg21 hg12 (by rw [(slotUR_inj hsR hk2).2]; exact hg22)
      have := Sum.inr.inj (eG.injective hq)
      exact absurd this (by simp)
    · exact False.elim (hnotWR wR1 ⟨ha1, hb1⟩)
    · exact False.elim (hnotWR wR1 ⟨ha1, hb1⟩)
    · exact False.elim (hnotWR wR1 ⟨ha1, hb1⟩)
    · obtain ⟨k1, rfl, hg11⟩ := ha1; obtain ⟨k1', hk1, hg21⟩ := hb1
      obtain ⟨rfl, hg12⟩ := ha2; obtain ⟨_, hg22⟩ := hb2
      have hq := noFourCycle_unique hno4 hneG hg11 (by rw [(slotUR_inj hsR hk1).2]; exact hg21) hg12 hg22
      have := Sum.inr.inj (eG.injective hq)
      exact absurd this (by simp)
    · exact False.elim (hnotWR wR2 ⟨ha2, hb2⟩)
    · obtain ⟨k1, rfl, hg11⟩ := ha1; obtain ⟨k1', hk1, hg21⟩ := hb1
      obtain ⟨k2, rfl, hg12⟩ := ha2; obtain ⟨k2', hk2, hg22⟩ := hb2
      have hq := noFourCycle_unique hno4 hneG hg11 (by rw [(slotUR_inj hsR hk1).2]; exact hg21)
        hg12 (by rw [(slotUR_inj hsR hk2).2]; exact hg22)
      have hk : k1 = k2 := Sum.inr.inj (Sum.inr.inj (eG.injective hq))
      subst hk; rfl
  rcases l1 with ⟨i1, p1⟩ | x1 | wL1 <;> rcases l2 with ⟨i2, p2⟩ | x2 | wL2
  · by_cases hi : i1 = i2
    · subst hi
      have hp : p1 ≠ p2 := fun h => hne (by subst h; rfl)
      exact hG_from_A0 i1 p1 p2 hp r1 r2 h11 h21 h12 h22
    · exfalso
      rcases r1 with ⟨ir, qr⟩ | wR1 | y1
      · exact hi (h11.1.trans h21.1.symm)
      · have heq := wR_unique_outside G eG hsL hsR wR1 _ _ h11 h21 trivial trivial
        exact hi (congrArg Prod.fst (Sum.inl.inj heq))
      · obtain ⟨k1, hy1, _⟩ := h11; obtain ⟨k2, hy2, _⟩ := h21
        exact hi (slotUR_inj hsR (hy1.symm.trans hy2)).1
  · by_cases hx2 : ∃ i j, x2 = slotUL hsL i j
    · obtain ⟨i2, j2, rfl⟩ := hx2
      have hnotWR : ∀ wR, ¬(dirAdj G eG hsL hsR (Sum.inl (i1, p1)) (Sum.inr (Sum.inl wR)) ∧
          dirAdj G eG hsL hsR (Sum.inr (Sum.inl (slotUL hsL i2 j2))) (Sum.inr (Sum.inl wR))) := by
        rintro wR ⟨ha, hb⟩
        have heq := wR_unique_outside G eG hsL hsR wR _ _ ha hb trivial ⟨i2, j2, rfl⟩
        exact absurd heq (by simp)
      rcases r1 with ⟨ir1, qr1⟩ | wR1 | y1 <;> rcases r2 with ⟨ir2, qr2⟩ | wR2 | y2
      · obtain ⟨rfl, hg11⟩ := h11; obtain ⟨j1', hj1, hg21⟩ := h21
        obtain ⟨rfl, hg12⟩ := h12; obtain ⟨j2', hj2, hg22⟩ := h22
        obtain ⟨_, hj1eq⟩ := slotUL_inj hsL hj1
        obtain ⟨_, hj2eq⟩ := slotUL_inj hsL hj2
        subst hj1eq; subst hj2eq
        have hneG : eG (Sum.inl (Sum.inl p1)) ≠ eG (Sum.inl (Sum.inr j2)) :=
          fun h => by have := Sum.inl.inj (eG.injective h); simp at this
        have hq := noFourCycle_unique hno4 hneG hg11 hg21 hg12 hg22
        have hq' : qr1 = qr2 := Sum.inl.inj (Sum.inr.inj (eG.injective hq))
        subst hq'; rfl
      · exact False.elim (hnotWR wR2 ⟨h12, h22⟩)
      · exact False.elim h22
      · exact False.elim (hnotWR wR1 ⟨h11, h21⟩)
      · exact False.elim (hnotWR wR1 ⟨h11, h21⟩)
      · exact False.elim h22
      · exact False.elim h21
      · exact False.elim h21
      · exact False.elim h21
    · have honlyWR : ∀ r, dirAdj G eG hsL hsR (Sum.inr (Sum.inl x2)) r →
          ∃ wR, r = Sum.inr (Sum.inl wR) ∧ cycAdj (10 * q0) x2 wR := by
        intro r hr
        rcases r with ⟨ir, qr⟩ | wR | y
        · obtain ⟨j, hj, _⟩ := hr; exact absurd ⟨ir, j, hj⟩ hx2
        · exact ⟨wR, rfl, hr⟩
        · exact False.elim hr
      obtain ⟨wR1, rfl, hc1⟩ := honlyWR r1 h21
      obtain ⟨wR2, rfl, hc2⟩ := honlyWR r2 h22
      obtain ⟨d1, hd1⟩ := h11; obtain ⟨d2, hd2⟩ := h12
      have hm1 : wR1.val % 10 = 0 := by rw [hd1]; dsimp [slotAttA]; omega
      have hm2 : wR2.val % 10 = 0 := by rw [hd2]; dsimp [slotAttA]; omega
      rw [cycAdj_hit_mul10 x2 wR1 wR2 hc1 hc2 hm1 hm2]
  · exact wL_unique_outside G eG hsL hsR wL2 r1 r2 h21 h22 (hA0_out _ r1 h11) (hA0_out _ r2 h12)
  · by_cases hx1 : ∃ i j, x1 = slotUL hsL i j
    · obtain ⟨i1, j1, rfl⟩ := hx1
      have hnotWR : ∀ wR, ¬(dirAdj G eG hsL hsR (Sum.inr (Sum.inl (slotUL hsL i1 j1))) (Sum.inr (Sum.inl wR)) ∧
          dirAdj G eG hsL hsR (Sum.inl (i2, p2)) (Sum.inr (Sum.inl wR))) := by
        rintro wR ⟨ha, hb⟩
        have heq := wR_unique_outside G eG hsL hsR wR _ _ ha hb ⟨i1, j1, rfl⟩ trivial
        exact absurd heq (by simp)
      rcases r1 with ⟨ir1, qr1⟩ | wR1 | y1 <;> rcases r2 with ⟨ir2, qr2⟩ | wR2 | y2
      · obtain ⟨j1', hj1, hg11⟩ := h11; obtain ⟨rfl, hg21⟩ := h21
        obtain ⟨j2', hj2, hg12⟩ := h12; obtain ⟨rfl, hg22⟩ := h22
        obtain ⟨_, hj1eq⟩ := slotUL_inj hsL hj1
        obtain ⟨_, hj2eq⟩ := slotUL_inj hsL hj2
        subst hj1eq; subst hj2eq
        have hneG : eG (Sum.inl (Sum.inr j1)) ≠ eG (Sum.inl (Sum.inl p2)) :=
          fun h => by have := Sum.inl.inj (eG.injective h); simp at this
        have hq := noFourCycle_unique hno4 hneG hg11 hg21 hg12 hg22
        have hq' : qr1 = qr2 := Sum.inl.inj (Sum.inr.inj (eG.injective hq))
        subst hq'; rfl
      · exact False.elim (hnotWR wR2 ⟨h12, h22⟩)
      · exact False.elim h12
      · exact False.elim (hnotWR wR1 ⟨h11, h21⟩)
      · exact False.elim (hnotWR wR1 ⟨h11, h21⟩)
      · exact False.elim h12
      · exact False.elim h11
      · exact False.elim h11
      · exact False.elim h11
    · have honlyWR : ∀ r, dirAdj G eG hsL hsR (Sum.inr (Sum.inl x1)) r →
          ∃ wR, r = Sum.inr (Sum.inl wR) ∧ cycAdj (10 * q0) x1 wR := by
        intro r hr
        rcases r with ⟨ir, qr⟩ | wR | y
        · obtain ⟨j, hj, _⟩ := hr; exact absurd ⟨ir, j, hj⟩ hx1
        · exact ⟨wR, rfl, hr⟩
        · exact False.elim hr
      obtain ⟨wR1, rfl, hc1⟩ := honlyWR r1 h11
      obtain ⟨wR2, rfl, hc2⟩ := honlyWR r2 h12
      obtain ⟨d1, hd1⟩ := h21; obtain ⟨d2, hd2⟩ := h22
      have hm1 : wR1.val % 10 = 0 := by rw [hd1]; dsimp [slotAttA]; omega
      have hm2 : wR2.val % 10 = 0 := by rw [hd2]; dsimp [slotAttA]; omega
      rw [cycAdj_hit_mul10 x1 wR1 wR2 hc1 hc2 hm1 hm2]
  · have hxne : x1 ≠ x2 := fun h => hne (by subst h; rfl)
    by_cases hboth : (∃ i j, x1 = slotUL hsL i j) ∧ (∃ i j, x2 = slotUL hsL i j)
    · obtain ⟨⟨i1, j1, rfl⟩, ⟨i2, j2, rfl⟩⟩ := hboth
      have hnotWR : ∀ wR, ¬(dirAdj G eG hsL hsR (Sum.inr (Sum.inl (slotUL hsL i1 j1))) (Sum.inr (Sum.inl wR)) ∧
          dirAdj G eG hsL hsR (Sum.inr (Sum.inl (slotUL hsL i2 j2))) (Sum.inr (Sum.inl wR))) := by
        rintro wR ⟨ha, hb⟩
        have heq := wR_unique_outside G eG hsL hsR wR _ _ ha hb ⟨i1, j1, rfl⟩ ⟨i2, j2, rfl⟩
        exact hne heq
      rcases r1 with ⟨ir1, qr1⟩ | wR1 | y1 <;> rcases r2 with ⟨ir2, qr2⟩ | wR2 | y2
      · obtain ⟨j1a, hj1a, hg11⟩ := h11; obtain ⟨j2a, hj2a, hg21⟩ := h21
        obtain ⟨j1b, hj1b, hg12⟩ := h12; obtain ⟨j2b, hj2b, hg22⟩ := h22
        obtain ⟨hi1a, hj1a'⟩ := slotUL_inj hsL hj1a
        obtain ⟨hi2a, hj2a'⟩ := slotUL_inj hsL hj2a
        obtain ⟨hi1b, hj1b'⟩ := slotUL_inj hsL hj1b
        obtain ⟨hi2b, hj2b'⟩ := slotUL_inj hsL hj2b
        subst hj1a'; subst hj2a'; subst hj1b'; subst hj2b'
        have hieq : ir1 = ir2 := hi1a.symm.trans hi1b
        have hi12 : i1 = i2 := hi1a.trans hi2a.symm
        subst hieq; subst hi1a; subst hi12
        have hjne : j1 ≠ j2 := fun h => hxne (by subst h; rfl)
        have hneG : eG (Sum.inl (Sum.inr j1)) ≠ eG (Sum.inl (Sum.inr j2)) :=
          fun h => hjne (Sum.inr.inj (Sum.inl.inj (eG.injective h)))
        have hq := noFourCycle_unique hno4 hneG hg11 hg21 hg12 hg22
        have hq' : qr1 = qr2 := Sum.inl.inj (Sum.inr.inj (eG.injective hq))
        subst hq'; rfl
      · exact False.elim (hnotWR wR2 ⟨h12, h22⟩)
      · exact False.elim h12
      · exact False.elim (hnotWR wR1 ⟨h11, h21⟩)
      · exact False.elim (hnotWR wR1 ⟨h11, h21⟩)
      · exact False.elim h12
      · exact False.elim h11
      · exact False.elim h11
      · exact False.elim h11
    · have hmustWR : ∀ r, dirAdj G eG hsL hsR (Sum.inr (Sum.inl x1)) r →
          dirAdj G eG hsL hsR (Sum.inr (Sum.inl x2)) r →
          ∃ wR, r = Sum.inr (Sum.inl wR) ∧ cycAdj (10 * q0) x1 wR ∧ cycAdj (10 * q0) x2 wR := by
        intro r ha hb
        rcases r with ⟨ir, qr⟩ | wR | y
        · obtain ⟨j1, hj1, _⟩ := ha; obtain ⟨j2, hj2, _⟩ := hb
          exact absurd ⟨⟨ir, j1, hj1⟩, ⟨ir, j2, hj2⟩⟩ hboth
        · exact ⟨wR, rfl, ha, hb⟩
        · exact False.elim ha
      obtain ⟨wR1, rfl, hc11, hc21⟩ := hmustWR r1 h11 h21
      obtain ⟨wR2, rfl, hc12, hc22⟩ := hmustWR r2 h12 h22
      rw [cycAdj_noC4_left hq x1 x2 hxne hc11 hc21 hc12 hc22]
  · exact wL_unique_outside G eG hsL hsR wL2 r1 r2 h21 h22 (hX1_out _ r1 h11) (hX1_out _ r2 h12)
  · exact wL_unique_outside G eG hsL hsR wL1 r1 r2 h11 h12 (hA0_out _ r1 h21) (hA0_out _ r2 h22)
  · exact wL_unique_outside G eG hsL hsR wL1 r1 r2 h11 h12 (hX1_out _ r1 h21) (hX1_out _ r2 h22)
  · have hwne : wL1 ≠ wL2 := fun h => hne (by subst h; rfl)
    have hnotWR : ∀ wR, ¬(dirAdj G eG hsL hsR (Sum.inr (Sum.inr wL1)) (Sum.inr (Sum.inl wR)) ∧
        dirAdj G eG hsL hsR (Sum.inr (Sum.inr wL2)) (Sum.inr (Sum.inl wR))) := by
      rintro wR ⟨⟨d1, hl1, hr1⟩, ⟨d2, hl2, hr2⟩⟩
      have hd := slotBrR_inj hsL (hr1.symm.trans hr2)
      subst hd; exact hwne (hl1.trans hl2.symm)
    rcases r1 with ⟨ir1, qr1⟩ | wR1 | y1 <;> rcases r2 with ⟨ir2, qr2⟩ | wR2 | y2
    · exact wL_unique_outside G eG hsL hsR wL1 _ _ h11 h12 trivial trivial
    · exact False.elim (hnotWR wR2 ⟨h12, h22⟩)
    · exfalso
      obtain ⟨d1, hd1⟩ := h11; obtain ⟨d2, hd2⟩ := h21
      have hm1 : wL1.val % 10 = 0 := by rw [hd1]; dsimp [slotAttB]; omega
      have hm2 : wL2.val % 10 = 0 := by rw [hd2]; dsimp [slotAttB]; omega
      exact hwne (cycAdj_hit_mul10 y2 wL1 wL2 h12 h22 hm1 hm2)
    · exact False.elim (hnotWR wR1 ⟨h11, h21⟩)
    · exact False.elim (hnotWR wR1 ⟨h11, h21⟩)
    · exact False.elim (hnotWR wR1 ⟨h11, h21⟩)
    · exfalso
      obtain ⟨d1, hd1⟩ := h12; obtain ⟨d2, hd2⟩ := h22
      have hm1 : wL1.val % 10 = 0 := by rw [hd1]; dsimp [slotAttB]; omega
      have hm2 : wL2.val % 10 = 0 := by rw [hd2]; dsimp [slotAttB]; omega
      exact hwne (cycAdj_hit_mul10 y1 wL1 wL2 h11 h21 hm1 hm2)
    · exact False.elim (hnotWR wR2 ⟨h12, h22⟩)
    · rw [cycAdj_noC4_right hq wL1 wL2 hwne h11 h21 h12 h22]

lemma dirAdj_noC4_right {n t uL uR m q0 : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hno4 : NoFourCycle G)
    (eG : (Fin t ⊕ Fin uL) ⊕ (Fin t ⊕ Fin uR) ≃ Fin n)
    (hq0 : 1 ≤ q0)
    (hsL : m * uL + 3 * (m * t) + 3 ≤ q0) (hsR : m * uR + 3 * (m * t) + 3 ≤ q0)
    {r1 r2 : RightV m t (10 * q0)} (hne : r1 ≠ r2)
    {l1 l2 : LeftV m t (10 * q0)}
    (h11 : dirAdj G eG hsL hsR l1 r1) (h12 : dirAdj G eG hsL hsR l1 r2)
    (h21 : dirAdj G eG hsL hsR l2 r1) (h22 : dirAdj G eG hsL hsR l2 r2) :
    l1 = l2 := by
  by_contra hlne
  exact hne (dirAdj_noC4_left G hno4 eG hq0 hsL hsR hlne h11 h21 h12 h22)

lemma ampGraph0_noFourCycle {n t uL uR m q0 : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hno4 : NoFourCycle G)
    (eG : (Fin t ⊕ Fin uL) ⊕ (Fin t ⊕ Fin uR) ≃ Fin n)
    (hq0 : 1 ≤ q0)
    (hsL : m * uL + 3 * (m * t) + 3 ≤ q0) (hsR : m * uR + 3 * (m * t) + 3 ≤ q0)
    {a b w1 w2 : AmpV m t (10 * q0)} (hne : a ≠ b)
    (h1a : (ampGraph0 G eG hsL hsR).Adj a w1) (h1b : (ampGraph0 G eG hsL hsR).Adj b w1)
    (h2a : (ampGraph0 G eG hsL hsR).Adj a w2) (h2b : (ampGraph0 G eG hsL hsR).Adj b w2) :
    w1 = w2 := by
  rcases a with l1 | r1 <;> rcases b with l2 | r2 <;>
    rcases w1 with wl1 | wr1 <;> rcases w2 with wl2 | wr2
  all_goals first
    | exact False.elim h1a
    | exact False.elim h1b
    | exact False.elim h2a
    | (have hlne : l1 ≠ l2 := fun h => hne (by subst h; rfl)
       exact congrArg Sum.inr (dirAdj_noC4_left G hno4 eG hq0 hsL hsR hlne h1a h1b h2a h2b))
    | (have hrne : r1 ≠ r2 := fun h => hne (by subst h; rfl)
       exact congrArg Sum.inl (dirAdj_noC4_right G hno4 eG hq0 hsL hsR hrne h1a h1b h2a h2b))

lemma ampGraph0_threeConn {n t uL uR m q0 : ℕ} (G : SimpleGraph (Fin n))
    (eG : (Fin t ⊕ Fin uL) ⊕ (Fin t ⊕ Fin uR) ≃ Fin n)
    (hq0 : 1 ≤ q0)
    (hsL : m * uL + 3 * (m * t) + 3 ≤ q0) (hsR : m * uR + 3 * (m * t) + 3 ≤ q0)
    (S : Finset (AmpV m t (10 * q0))) (hS : S.card ≤ 2) :
    ((ampGraph0 G eG hsL hsR).induce (↑S : Set (AmpV m t (10 * q0)))ᶜ).Connected := by
  classical
  let q := 10 * q0
  have hq : 10 ≤ q := by omega
  let H := (ampGraph0 G eG hsL hsR).induce (↑S : Set (AmpV m t q))ᶜ
  let embB1 : Fin q ⊕ Fin q → AmpV m t q
    | Sum.inl x => vX1 x
    | Sum.inr w => vWR w
  let embB2 : Fin q ⊕ Fin q → AmpV m t q
    | Sum.inl y => vY2 y
    | Sum.inr w => vWL w
  have hembB1_inj : Function.Injective embB1 := by
    rintro (x1 | w1) (x2 | w2) h <;> simp [embB1, vX1, vWR] at h <;> simp [h]
  have hembB2_inj : Function.Injective embB2 := by
    rintro (y1 | w1) (y2 | w2) h <;> simp [embB2, vY2, vWL] at h <;> simp [h]
  let S1 : Finset (Fin q ⊕ Fin q) := S.preimage embB1 (fun _ _ _ _ h => hembB1_inj h)
  let S2 : Finset (Fin q ⊕ Fin q) := S.preimage embB2 (fun _ _ _ _ h => hembB2_inj h)
  have hS1 : S1.card ≤ 2 := by
    have himg : S1.image embB1 ⊆ S := fun z hz => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz; exact Finset.mem_preimage.mp hp
    have := (Finset.card_image_of_injective S1 hembB1_inj).symm.le.trans (Finset.card_le_card himg)
    omega
  have hS2 : S2.card ≤ 2 := by
    have himg : S2.image embB2 ⊆ S := fun z hz => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz; exact Finset.mem_preimage.mp hp
    have := (Finset.card_image_of_injective S2 hembB2_inj).symm.le.trans (Finset.card_le_card himg)
    omega
  have hC1 := cycGraph_threeConn hq S1 hS1
  have hC2 := cycGraph_threeConn hq S2 hS2
  have hlift1 : ∀ (a b : Fin q ⊕ Fin q) (ha : embB1 a ∉ S) (hb : embB1 b ∉ S),
      H.Reachable ⟨embB1 a, ha⟩ ⟨embB1 b, hb⟩ := by
    intro a b ha hb
    have ha1 : a ∉ S1 := fun h => ha (Finset.mem_preimage.mp h)
    have hb1 : b ∉ S1 := fun h => hb (Finset.mem_preimage.mp h)
    let f1 : ((cycGraph q).induce (↑S1 : Set (Fin q ⊕ Fin q))ᶜ) →g H := {
      toFun := fun u => ⟨embB1 u.1, fun h => u.2 (Finset.mem_preimage.mpr (by simpa using h))⟩
      map_rel' := by
        rintro ⟨u, _⟩ ⟨v, _⟩ huv
        change (ampGraph0 G eG hsL hsR).Adj (embB1 u) (embB1 v)
        rcases u with x1 | w1 <;> rcases v with x2 | w2 <;> exact huv
    }
    exact (hC1.preconnected ⟨a, ha1⟩ ⟨b, hb1⟩).map f1
  have hlift2 : ∀ (a b : Fin q ⊕ Fin q) (ha : embB2 a ∉ S) (hb : embB2 b ∉ S),
      H.Reachable ⟨embB2 a, ha⟩ ⟨embB2 b, hb⟩ := by
    intro a b ha hb
    have ha2 : a ∉ S2 := fun h => ha (Finset.mem_preimage.mp h)
    have hb2 : b ∉ S2 := fun h => hb (Finset.mem_preimage.mp h)
    let f2 : ((cycGraph q).induce (↑S2 : Set (Fin q ⊕ Fin q))ᶜ) →g H := {
      toFun := fun u => ⟨embB2 u.1, fun h => u.2 (Finset.mem_preimage.mpr (by simpa using h))⟩
      map_rel' := by
        rintro ⟨u, _⟩ ⟨v, _⟩ huv
        change (ampGraph0 G eG hsL hsR).Adj (embB2 u) (embB2 v)
        rcases u with y1 | w1 <;> rcases v with y2 | w2 <;> exact huv
    }
    exact (hC2.preconnected ⟨a, ha2⟩ ⟨b, hb2⟩).map f2
  obtain ⟨d0, hd0L, hd0R⟩ : ∃ d : Fin 3, vWL (slotBrL hsR d) ∉ S ∧ vWR (slotBrR hsL d) ∉ S := by
    by_contra! hall
    have hcard : ∀ d : Fin 3, 1 ≤ ({vWL (slotBrL hsR d), vWR (slotBrR hsL d)} ∩ S).card := by
      intro d
      by_cases hL : vWL (slotBrL hsR d) ∈ S
      · exact Finset.card_pos.mpr ⟨vWL (slotBrL hsR d), Finset.mem_inter.mpr ⟨by simp, hL⟩⟩
      · have hR := hall d hL
        exact Finset.card_pos.mpr ⟨vWR (slotBrR hsL d), Finset.mem_inter.mpr ⟨by simp, hR⟩⟩
    let P (d : Fin 3) : Finset (AmpV m t q) := {vWL (slotBrL hsR d), vWR (slotBrR hsL d)} ∩ S
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 3)) P := by
      intro d1 _ d2 _ hne
      show Disjoint (P d1) (P d2)
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      have h1 := (Finset.mem_inter.mp hz1).1
      have h2 := (Finset.mem_inter.mp hz2).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with h | h
      · exact hne (slotBrL_inj hsR (Sum.inr.inj (Sum.inr.inj (Sum.inl.inj h))))
      · simp [vWL, vWR] at h
      · simp [vWL, vWR] at h
      · exact hne (slotBrR_inj hsL (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))))
    have hsub : Finset.univ.biUnion P ⊆ S := by
      intro z hz; obtain ⟨_, _, hzP⟩ := Finset.mem_biUnion.mp hz; exact (Finset.mem_inter.mp hzP).2
    have hsum : 3 ≤ S.card := by
      calc 3 = ∑ _d : Fin 3, 1 := by decide
        _ ≤ ∑ d : Fin 3, (P d).card := Finset.sum_le_sum fun d _ => hcard d
        _ = (Finset.univ.biUnion P).card := (Finset.card_biUnion hdisj).symm
        _ ≤ S.card := Finset.card_le_card hsub
    omega
  let baseR : ((↑S : Set (AmpV m t q))ᶜ : Set (AmpV m t q)) := ⟨vWR (slotBrR hsL d0), hd0R⟩
  let baseL : ((↑S : Set (AmpV m t q))ᶜ : Set (AmpV m t q)) := ⟨vWL (slotBrL hsR d0), hd0L⟩
  have hbridge : H.Reachable baseL baseR := by
    have hadj : H.Adj baseL baseR :=
      show dirAdj G eG hsL hsR (Sum.inr (Sum.inr (slotBrL hsR d0)))
        (Sum.inr (Sum.inl (slotBrR hsL d0))) from ⟨d0, rfl, rfl⟩
    exact hadj.reachable
  have hreach_all : ∀ u : ((↑S : Set (AmpV m t q))ᶜ : Set (AmpV m t q)),
      H.Reachable baseR u := by
    intro ⟨u, hu⟩
    have huS : u ∉ S := hu
    rcases u with (⟨i, r⟩ | x | wL) | (⟨i, r⟩ | wR | y)
    · -- A0: 3 distinct WR neighbors -> at least one not in S
      obtain ⟨d, hd⟩ : ∃ d : Fin 3, vWR (slotAttA hsL i r d) ∉ S := by
        by_contra! hall
        let f : Fin 3 → AmpV m t q := fun d => vWR (slotAttA hsL i r d)
        have hfinj : Function.Injective f := fun d1 d2 h =>
          (slotAttA_inj hsL (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h)))).2.2
        have hsub : Finset.univ.image f ⊆ S := fun z hz => by
          obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hz; exact hall d
        have h3 : 3 ≤ S.card := by
          calc 3 = (Finset.univ.image f).card := by
                rw [Finset.card_image_of_injective _ hfinj]; simp
            _ ≤ S.card := Finset.card_le_card hsub
        omega
      have hr1 : H.Reachable baseR ⟨vWR (slotAttA hsL i r d), hd⟩ :=
        hlift1 (Sum.inr (slotBrR hsL d0)) (Sum.inr (slotAttA hsL i r d)) hd0R hd
      have hadj : H.Adj ⟨vWR (slotAttA hsL i r d), hd⟩ ⟨vA0 i r, hu⟩ :=
        show dirAdj G eG hsL hsR (Sum.inl (i, r)) (Sum.inr (Sum.inl (slotAttA hsL i r d))) from ⟨d, rfl⟩
      exact hr1.trans hadj.reachable
    · exact hlift1 (Sum.inr (slotBrR hsL d0)) (Sum.inl x) hd0R huS
    · exact hbridge.symm.trans (hlift2 (Sum.inr (slotBrL hsR d0)) (Sum.inr wL) hd0L huS)
    · -- B0: 3 distinct WL neighbors -> at least one not in S
      obtain ⟨d, hd⟩ : ∃ d : Fin 3, vWL (slotAttB hsR i r d) ∉ S := by
        by_contra! hall
        let f : Fin 3 → AmpV m t q := fun d => vWL (slotAttB hsR i r d)
        have hfinj : Function.Injective f := fun d1 d2 h =>
          (slotAttB_inj hsR (Sum.inr.inj (Sum.inr.inj (Sum.inl.inj h)))).2.2
        have hsub : Finset.univ.image f ⊆ S := fun z hz => by
          obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hz; exact hall d
        have h3 : 3 ≤ S.card := by
          calc 3 = (Finset.univ.image f).card := by
                rw [Finset.card_image_of_injective _ hfinj]; simp
            _ ≤ S.card := Finset.card_le_card hsub
        omega
      have hr1 : H.Reachable baseL ⟨vWL (slotAttB hsR i r d), hd⟩ :=
        hlift2 (Sum.inr (slotBrL hsR d0)) (Sum.inr (slotAttB hsR i r d)) hd0L hd
      have hadj : H.Adj ⟨vWL (slotAttB hsR i r d), hd⟩ ⟨vB0 i r, hu⟩ :=
        show dirAdj G eG hsL hsR (Sum.inr (Sum.inr (slotAttB hsR i r d))) (Sum.inl (i, r)) from ⟨d, rfl⟩
      exact hbridge.symm.trans (hr1.trans hadj.reachable)
    · exact hlift1 (Sum.inr (slotBrR hsL d0)) (Sum.inr wR) hd0R huS
    · exact hbridge.symm.trans (hlift2 (Sum.inr (slotBrL hsR d0)) (Sum.inl y) hd0L huS)
  have : Nonempty ((↑S : Set (AmpV m t q))ᶜ : Set (AmpV m t q)) := ⟨baseR⟩
  exact ⟨fun u v => (hreach_all u).symm.trans (hreach_all v)⟩

lemma edgeFinset_card_bipartite {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (K : SimpleGraph (α ⊕ β)) [DecidableRel K.Adj]
    (hL : ∀ a1 a2 : α, ¬K.Adj (Sum.inl a1) (Sum.inl a2))
    (hR : ∀ b1 b2 : β, ¬K.Adj (Sum.inr b1) (Sum.inr b2)) :
    K.edgeFinset.card = (Finset.univ.filter fun p : α × β => K.Adj (Sum.inl p.1) (Sum.inr p.2)).card := by
  classical
  let P := Finset.univ.filter fun p : α × β => K.Adj (Sum.inl p.1) (Sum.inr p.2)
  let f : α × β → Sym2 (α ⊕ β) := fun p => s(Sum.inl p.1, Sum.inr p.2)
  have hfinj : Function.Injective f := by
    rintro ⟨a1, b1⟩ ⟨a2, b2⟩ h
    simp only [f, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and, or_false] at h
    exact Prod.ext h.1 h.2
  have himg : P.image f = K.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_image, P, Finset.mem_filter, Finset.mem_univ, true_and,
        SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, f]
      constructor
      · rintro ⟨⟨a, b⟩, hab, heq⟩
        rw [← SimpleGraph.mem_edgeSet, ← heq]; exact hab
      · intro huv
        rcases u with a | b <;> rcases v with a' | b'
        · exact False.elim (hL a a' huv)
        · exact ⟨⟨a, b'⟩, huv, rfl⟩
        · exact ⟨⟨a', b⟩, huv.symm, Sym2.eq_swap⟩
        · exact False.elim (hR b b' huv)
  rw [← himg, Finset.card_image_of_injective P hfinj]

lemma ampGraph0_edgeCard {n t uL uR m q0 : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (eG : (Fin t ⊕ Fin uL) ⊕ (Fin t ⊕ Fin uR) ≃ Fin n)
    (hL : ∀ x y : Fin t ⊕ Fin uL, ¬G.Adj (eG (Sum.inl x)) (eG (Sum.inl y)))
    (hR : ∀ x y : Fin t ⊕ Fin uR, ¬G.Adj (eG (Sum.inr x)) (eG (Sum.inr y)))
    (hnoU : ∀ (j : Fin uL) (k : Fin uR),
      ¬G.Adj (eG (Sum.inl (Sum.inr j))) (eG (Sum.inr (Sum.inr k))))
    (hq0 : 1 ≤ q0)
    (hsL : m * uL + 3 * (m * t) + 3 ≤ q0) (hsR : m * uR + 3 * (m * t) + 3 ≤ q0) :
    letI : DecidableRel (ampGraph0 G eG hsL hsR).Adj := Classical.decRel _
    (ampGraph0 G eG hsL hsR).edgeFinset.card =
      m * G.edgeFinset.card + 6 * (10 * q0) + 6 * (m * t) + 3 := by
  classical
  let q := 10 * q0
  have hq : 10 ≤ q := by omega
  let H0 := ampGraph0 G eG hsL hsR
  rw [edgeFinset_card_bipartite H0 (fun _ _ h => h) (fun _ _ h => h)]
  let G' : SimpleGraph ((Fin t ⊕ Fin uL) ⊕ (Fin t ⊕ Fin uR)) := SimpleGraph.comap eG G
  have hGcard : G.edgeFinset.card =
      (Finset.univ.filter fun p : (Fin t ⊕ Fin uL) × (Fin t ⊕ Fin uR) =>
        G.Adj (eG (Sum.inl p.1)) (eG (Sum.inr p.2))).card := by
    have he1 : G.edgeFinset.card = G'.edgeFinset.card := by
      have h1 : G'.edgeFinset.image (Sym2.map eG) = G.edgeFinset := by
        ext e
        induction e using Sym2.ind with
        | _ u v =>
          simp only [Finset.mem_image, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
          constructor
          · rintro ⟨e', he', heq⟩
            induction e' using Sym2.ind with
            | _ a b =>
              change s(eG a, eG b) = s(u, v) at heq
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact he'
              · exact he'.symm
          · intro huv
            refine ⟨s(eG.symm u, eG.symm v), ?_, ?_⟩
            · simp [G', huv]
            · simp
      rw [← h1, Finset.card_image_of_injective _ (Sym2.map.injective eG.injective)]
    rw [he1, edgeFinset_card_bipartite G' hL hR]
    rfl
  let Eall : Finset (LeftV m t q × RightV m t q) :=
    Finset.univ.filter fun p => dirAdj G eG hsL hsR p.1 p.2
  let E1 : Finset (LeftV m t q × RightV m t q) :=
    Eall.filter fun p =>
      match p with
      | (Sum.inl _, Sum.inl _) => True
      | (Sum.inl _, Sum.inr (Sum.inr _)) => True
      | (Sum.inr (Sum.inl _), Sum.inl _) => True
      | _ => False
  let E2 : Finset (LeftV m t q × RightV m t q) :=
    Eall.filter fun p => match p with | (Sum.inl _, Sum.inr (Sum.inl _)) => True | _ => False
  let E3 : Finset (LeftV m t q × RightV m t q) :=
    Eall.filter fun p => match p with | (Sum.inr (Sum.inl _), Sum.inr (Sum.inl _)) => True | _ => False
  let E4 : Finset (LeftV m t q × RightV m t q) :=
    Eall.filter fun p => match p with | (Sum.inr (Sum.inr _), Sum.inl _) => True | _ => False
  let E5 : Finset (LeftV m t q × RightV m t q) :=
    Eall.filter fun p => match p with | (Sum.inr (Sum.inr _), Sum.inr (Sum.inl _)) => True | _ => False
  let E6 : Finset (LeftV m t q × RightV m t q) :=
    Eall.filter fun p => match p with | (Sum.inr (Sum.inr _), Sum.inr (Sum.inr _)) => True | _ => False
  let GP := Finset.univ.filter fun p : (Fin t ⊕ Fin uL) × (Fin t ⊕ Fin uR) =>
    G.Adj (eG (Sum.inl p.1)) (eG (Sum.inr p.2))
  have hE1 : E1.card = m * G.edgeFinset.card := by
    rw [hGcard]
    let f1 : Fin m × ((Fin t ⊕ Fin uL) × (Fin t ⊕ Fin uR)) → LeftV m t q × RightV m t q :=
      fun ⟨i, a, b⟩ =>
        (match a with | Sum.inl r => Sum.inl (i, r) | Sum.inr j => Sum.inr (Sum.inl (slotUL hsL i j)),
         match b with | Sum.inl r => Sum.inl (i, r) | Sum.inr k => Sum.inr (Sum.inr (slotUR hsR i k)))
    have hf1_inj : ∀ p1 ∈ (Finset.univ : Finset (Fin m)) ×ˢ GP,
        ∀ p2 ∈ (Finset.univ : Finset (Fin m)) ×ˢ GP, f1 p1 = f1 p2 → p1 = p2 := by
      rintro ⟨i1, a1, b1⟩ _ ⟨i2, a2, b2⟩ _ heq
      have hl := congrArg Prod.fst heq
      have hr := congrArg Prod.snd heq
      rcases a1 with r1 | j1 <;> rcases a2 with r2 | j2 <;>
        rcases b1 with s1 | k1 <;> rcases b2 with s2 | k2
      all_goals simp [f1] at hl hr
      · rcases hl with ⟨rfl, rfl⟩; rcases hr with ⟨_, rfl⟩; rfl
      · rcases hl with ⟨rfl, rfl⟩; obtain ⟨_, rfl⟩ := slotUR_inj hsR hr; rfl
      · obtain ⟨rfl, rfl⟩ := slotUL_inj hsL hl; rcases hr with ⟨_, rfl⟩; rfl
      · obtain ⟨rfl, rfl⟩ := slotUL_inj hsL hl; obtain ⟨_, rfl⟩ := slotUR_inj hsR hr; rfl
    have hf1_img : ((Finset.univ : Finset (Fin m)) ×ˢ GP).image f1 = E1 := by
      ext ⟨l, r⟩
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and,
        GP, E1, Eall, Finset.mem_filter]
      constructor
      · rintro ⟨⟨i, a, b⟩, hab, heq⟩
        cases heq
        rcases a with r1 | j1 <;> rcases b with s1 | k1
        · exact ⟨⟨rfl, hab⟩, trivial⟩
        · exact ⟨⟨k1, rfl, hab⟩, trivial⟩
        · exact ⟨⟨j1, rfl, hab⟩, trivial⟩
        · exact False.elim (hnoU j1 k1 hab)
      · rintro ⟨hadj, hblk⟩
        rcases l with ⟨i1, r1⟩ | x1 | wL1 <;> rcases r with ⟨i2, s2⟩ | wR2 | y2
        · obtain ⟨rfl, hg⟩ := hadj; exact ⟨⟨i1, Sum.inl r1, Sum.inl s2⟩, hg, rfl⟩
        · exact False.elim hblk
        · obtain ⟨k, rfl, hg⟩ := hadj; exact ⟨⟨i1, Sum.inl r1, Sum.inr k⟩, hg, rfl⟩
        · obtain ⟨j, rfl, hg⟩ := hadj; exact ⟨⟨i2, Sum.inr j, Sum.inl s2⟩, hg, rfl⟩
        · exact False.elim hblk
        · exact False.elim hadj
        · exact False.elim hblk
        · exact False.elim hblk
        · exact False.elim hblk
    rw [← hf1_img, Finset.card_image_of_injOn (fun x hx y hy h => hf1_inj x hx y hy h),
        Finset.card_product, Finset.card_univ, Fintype.card_fin]
  have hE2 : E2.card = 3 * (m * t) := by
    let f2 : (Fin m × Fin t) × Fin 3 → LeftV m t q × RightV m t q :=
      fun ⟨⟨i, r⟩, d⟩ => (Sum.inl (i, r), Sum.inr (Sum.inl (slotAttA hsL i r d)))
    have hf2_inj : Function.Injective f2 := by
      rintro ⟨⟨i1, r1⟩, d1⟩ ⟨⟨i2, r2⟩, d2⟩ h
      simp only [f2, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at h
      obtain ⟨_, _, hd⟩ := slotAttA_inj hsL h.2
      rw [h.1.1, h.1.2, hd]
    have hf2_img : Finset.univ.image f2 = E2 := by
      ext ⟨l, r⟩
      simp only [Finset.mem_image, Finset.mem_univ, true_and, E2, Eall, Finset.mem_filter, f2]
      constructor
      · rintro ⟨⟨⟨i, p⟩, d⟩, heq⟩; cases heq; exact ⟨⟨d, rfl⟩, trivial⟩
      · rintro ⟨hadj, hblk⟩
        rcases l with ⟨i, p⟩ | x | wL <;> rcases r with ⟨i', p'⟩ | wR | y
        all_goals first | exact False.elim hblk | (obtain ⟨d, rfl⟩ := hadj; exact ⟨⟨⟨i, p⟩, d⟩, rfl⟩)
    rw [← hf2_img, Finset.card_image_of_injective _ hf2_inj, Finset.card_univ]
    simp only [Fintype.card_prod, Fintype.card_fin]; ring
  have hE3 : E3.card = 3 * q := by
    let S3 := Finset.univ.filter fun p : Fin q × Fin q => cycAdj q p.1 p.2
    let f3 : Fin q × Fin q → LeftV m t q × RightV m t q :=
      fun p => (Sum.inr (Sum.inl p.1), Sum.inr (Sum.inl p.2))
    have hf3_inj : Function.Injective f3 := by
      rintro ⟨a1, b1⟩ ⟨a2, b2⟩ h
      simp only [f3, Prod.mk.injEq, Sum.inr.injEq, Sum.inl.injEq] at h
      exact Prod.ext h.1 h.2
    have hf3_img : S3.image f3 = E3 := by
      ext ⟨l, r⟩
      simp only [Finset.mem_image, S3, E3, Eall, Finset.mem_filter, Finset.mem_univ, true_and, f3]
      constructor
      · rintro ⟨⟨a, b⟩, hab, heq⟩; cases heq; exact ⟨hab, trivial⟩
      · rintro ⟨hadj, hblk⟩
        rcases l with ⟨i, p⟩ | x | wL <;> rcases r with ⟨i', p'⟩ | wR | y
        all_goals first | exact False.elim hblk | exact ⟨⟨x, wR⟩, hadj, rfl⟩
    rw [← hf3_img, Finset.card_image_of_injective _ hf3_inj]
    have hS3 : S3 = Finset.univ.biUnion fun a : Fin q =>
        (Finset.univ.filter fun b : Fin q => cycAdj q a b).image fun b => (a, b) := by
      ext ⟨a, b⟩
      simp [S3]
    rw [hS3, Finset.card_biUnion]
    · trans ∑ _a : Fin q, 3
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
        exact cycAdj_right_neighbors hq a
      · simp [Nat.mul_comm]
    · intro a1 _ a2 _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hz1
      obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hz2
      exact hne (congrArg Prod.fst h2).symm
  have hE4 : E4.card = 3 * (m * t) := by
    let f4 : (Fin m × Fin t) × Fin 3 → LeftV m t q × RightV m t q :=
      fun ⟨⟨i, r⟩, d⟩ => (Sum.inr (Sum.inr (slotAttB hsR i r d)), Sum.inl (i, r))
    have hf4_inj : Function.Injective f4 := by
      rintro ⟨⟨i1, r1⟩, d1⟩ ⟨⟨i2, r2⟩, d2⟩ h
      simp only [f4, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at h
      obtain ⟨_, _, hd⟩ := slotAttB_inj hsR h.1
      rw [h.2.1, h.2.2, hd]
    have hf4_img : Finset.univ.image f4 = E4 := by
      ext ⟨l, r⟩
      simp only [Finset.mem_image, Finset.mem_univ, true_and, E4, Eall, Finset.mem_filter, f4]
      constructor
      · rintro ⟨⟨⟨i, p⟩, d⟩, heq⟩; cases heq; exact ⟨⟨d, rfl⟩, trivial⟩
      · rintro ⟨hadj, hblk⟩
        rcases l with ⟨i, p⟩ | x | wL <;> rcases r with ⟨i', p'⟩ | wR | y
        all_goals first | exact False.elim hblk | (obtain ⟨d, rfl⟩ := hadj; exact ⟨⟨⟨i', p'⟩, d⟩, rfl⟩)
    rw [← hf4_img, Finset.card_image_of_injective _ hf4_inj, Finset.card_univ]
    simp only [Fintype.card_prod, Fintype.card_fin]; ring
  have hE5 : E5.card = 3 := by
    let f5 : Fin 3 → LeftV m t q × RightV m t q :=
      fun d => (Sum.inr (Sum.inr (slotBrL hsR d)), Sum.inr (Sum.inl (slotBrR hsL d)))
    have hf5_inj : Function.Injective f5 := by
      intro d1 d2 h
      simp only [f5, Prod.mk.injEq, Sum.inr.injEq, Sum.inl.injEq] at h
      exact slotBrL_inj hsR h.1
    have hf5_img : Finset.univ.image f5 = E5 := by
      ext ⟨l, r⟩
      simp only [Finset.mem_image, Finset.mem_univ, true_and, E5, Eall, Finset.mem_filter, f5]
      constructor
      · rintro ⟨d, heq⟩; cases heq; exact ⟨⟨d, rfl, rfl⟩, trivial⟩
      · rintro ⟨hadj, hblk⟩
        rcases l with ⟨i, p⟩ | x | wL <;> rcases r with ⟨i', p'⟩ | wR | y
        all_goals first | exact False.elim hblk | (obtain ⟨d, rfl, rfl⟩ := hadj; exact ⟨d, rfl⟩)
    rw [← hf5_img, Finset.card_image_of_injective _ hf5_inj, Finset.card_univ, Fintype.card_fin]
  have hE6 : E6.card = 3 * q := by
    let S6 := Finset.univ.filter fun p : Fin q × Fin q => cycAdj q p.1 p.2
    let f6 : Fin q × Fin q → LeftV m t q × RightV m t q :=
      fun p => (Sum.inr (Sum.inr p.2), Sum.inr (Sum.inr p.1))
    have hf6_inj : Function.Injective f6 := by
      rintro ⟨a1, b1⟩ ⟨a2, b2⟩ h
      simp only [f6, Prod.mk.injEq, Sum.inr.injEq] at h
      exact Prod.ext h.2 h.1
    have hf6_img : S6.image f6 = E6 := by
      ext ⟨l, r⟩
      simp only [Finset.mem_image, S6, E6, Eall, Finset.mem_filter, Finset.mem_univ, true_and, f6]
      constructor
      · rintro ⟨⟨a, b⟩, hab, heq⟩; cases heq; exact ⟨hab, trivial⟩
      · rintro ⟨hadj, hblk⟩
        rcases l with ⟨i, p⟩ | x | wL <;> rcases r with ⟨i', p'⟩ | wR | y
        all_goals first | exact False.elim hblk | exact ⟨⟨y, wL⟩, hadj, rfl⟩
    rw [← hf6_img, Finset.card_image_of_injective _ hf6_inj]
    have hS6 : S6 = Finset.univ.biUnion fun a : Fin q =>
        (Finset.univ.filter fun b : Fin q => cycAdj q a b).image fun b => (a, b) := by
      ext ⟨a, b⟩
      simp [S6]
    rw [hS6, Finset.card_biUnion]
    · trans ∑ _a : Fin q, 3
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
        exact cycAdj_right_neighbors hq a
      · simp [Nat.mul_comm]
    · intro a1 _ a2 _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hz1
      obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hz2
      exact hne (congrArg Prod.fst h2).symm
  have hunion : Eall = E1 ∪ E2 ∪ E3 ∪ E4 ∪ E5 ∪ E6 := by
    ext ⟨l, r⟩
    simp only [E1, E2, E3, E4, E5, E6, Eall, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    rcases l with ⟨i, p⟩ | x | wL <;> rcases r with ⟨i', p'⟩ | wR | y <;> simp [dirAdj]
  have hd12 : Disjoint E1 E2 := Finset.disjoint_left.mpr fun ⟨l, r⟩ h1 h2 => by
    simp only [E1, E2, Finset.mem_filter] at h1 h2
    rcases l with _ | _ | _ <;> rcases r with _ | _ | _ <;> simp at h1 h2
  have hd123 : Disjoint (E1 ∪ E2) E3 := Finset.disjoint_left.mpr fun ⟨l, r⟩ h1 h2 => by
    simp only [E1, E2, E3, Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases l with _ | _ | _ <;> rcases r with _ | _ | _ <;> simp at h1 h2
  have hd1234 : Disjoint (E1 ∪ E2 ∪ E3) E4 := Finset.disjoint_left.mpr fun ⟨l, r⟩ h1 h2 => by
    simp only [E1, E2, E3, E4, Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases l with _ | _ | _ <;> rcases r with _ | _ | _ <;> simp at h1 h2
  have hd12345 : Disjoint (E1 ∪ E2 ∪ E3 ∪ E4) E5 := Finset.disjoint_left.mpr fun ⟨l, r⟩ h1 h2 => by
    simp only [E1, E2, E3, E4, E5, Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases l with _ | _ | _ <;> rcases r with _ | _ | _ <;> simp at h1 h2
  have hd123456 : Disjoint (E1 ∪ E2 ∪ E3 ∪ E4 ∪ E5) E6 := Finset.disjoint_left.mpr fun ⟨l, r⟩ h1 h2 => by
    simp only [E1, E2, E3, E4, E5, E6, Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases l with _ | _ | _ <;> rcases r with _ | _ | _ <;> simp at h1 h2
  change Eall.card = m * G.edgeFinset.card + 6 * q + 6 * (m * t) + 3
  rw [hunion, Finset.card_union_of_disjoint hd123456, Finset.card_union_of_disjoint hd12345,
      Finset.card_union_of_disjoint hd1234, Finset.card_union_of_disjoint hd123,
      Finset.card_union_of_disjoint hd12, hE1, hE2, hE3, hE4, hE5, hE6]
  omega

/-! ### Section 5: Explicit star lists and final circuit assembly -/

def nbrsWR {m t uL uR q0 : ℕ} (ht : 1 ≤ t) (hq0 : 1 ≤ q0)
    (hsR : m * uR + 3 * (m * t) + 3 ≤ q0)
    (wR : Fin (10 * q0)) : List (AmpV m t (10 * q0)) :=
  let q := 10 * q0
  [vX1 wR,
   vX1 ⟨(wR.val + q - 1) % q, Nat.mod_lt _ (by omega)⟩,
   vX1 ⟨(wR.val + q - 3) % q, Nat.mod_lt _ (by omega)⟩] ++
  (if h1 : wR.val % 10 = 0 ∧ m * uL ≤ wR.val / 10 ∧ wR.val / 10 < m * uL + 3 * (m * t) then
    let idx := (wR.val / 10 - m * uL) / 3
    have hidx : idx < m * t := by omega
    [vA0 ⟨idx / t, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)⟩
         ⟨idx % t, Nat.mod_lt _ (by omega)⟩]
   else []) ++
  (if h2 : wR.val % 10 = 0 ∧ m * uL + 3 * (m * t) ≤ wR.val / 10 ∧ wR.val / 10 < m * uL + 3 * (m * t) + 3 then
    let d : Fin 3 := ⟨wR.val / 10 - (m * uL + 3 * (m * t)), by omega⟩
    [vWL (slotBrL hsR d)]
   else [])

def nbrsWL {m t uR q0 : ℕ} (ht : 1 ≤ t) (hq0 : 1 ≤ q0)
    (wL : Fin (10 * q0)) : List (AmpV m t (10 * q0)) :=
  let q := 10 * q0
  [vY2 wL,
   vY2 ⟨(wL.val + q - 1) % q, Nat.mod_lt _ (by omega)⟩,
   vY2 ⟨(wL.val + q - 3) % q, Nat.mod_lt _ (by omega)⟩] ++
  (if h1 : wL.val % 10 = 0 ∧ m * uR ≤ wL.val / 10 ∧ wL.val / 10 < m * uR + 3 * (m * t) then
    let idx := (wL.val / 10 - m * uR) / 3
    have hidx : idx < m * t := by omega
    [vB0 ⟨idx / t, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)⟩
         ⟨idx % t, Nat.mod_lt _ (by omega)⟩]
   else [])

lemma cycAdj_iff_sub {q : ℕ} (hq : 10 ≤ q) (a b : Fin q) :
    cycAdj q a b ↔
      a = b ∨
      a = ⟨(b.val + q - 1) % q, Nat.mod_lt _ (by omega)⟩ ∨
      a = ⟨(b.val + q - 3) % q, Nat.mod_lt _ (by omega)⟩ := by
  constructor
  · rintro (h | h | h)
    · left; exact Fin.ext h.symm
    · right; left; apply Fin.ext; dsimp
      have ha : (1 + a.val) % q = (1 + (b.val + q - 1) % q) % q := by
        rw [Nat.add_comm 1 a.val, ← h, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show 1 + (b.val + q - 1) = b.val + q * 1 by omega,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt]
      exact mod_add_left_cancel a.isLt (Nat.mod_lt _ (by omega)) ha
    · right; right; apply Fin.ext; dsimp
      have ha : (3 + a.val) % q = (3 + (b.val + q - 3) % q) % q := by
        rw [Nat.add_comm 3 a.val, ← h, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show 3 + (b.val + q - 3) = b.val + q * 1 by omega,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt]
      exact mod_add_left_cancel a.isLt (Nat.mod_lt _ (by omega)) ha
  · rintro (rfl | rfl | rfl)
    · left; rfl
    · right; left; dsimp
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show b.val + q - 1 + 1 = b.val + q * 1 by omega,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt]
    · right; right; dsimp
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show b.val + q - 3 + 3 = b.val + q * 1 by omega,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt]

lemma mem_nbrsWR_iff {n t uL uR m q0 : ℕ} (G : SimpleGraph (Fin n))
    (eG : (Fin t ⊕ Fin uL) ⊕ (Fin t ⊕ Fin uR) ≃ Fin n)
    (ht : 1 ≤ t) (hq0 : 1 ≤ q0)
    (hsL : m * uL + 3 * (m * t) + 3 ≤ q0) (hsR : m * uR + 3 * (m * t) + 3 ≤ q0)
    (wR : Fin (10 * q0)) (u : AmpV m t (10 * q0)) :
    u ∈ nbrsWR (m := m) (uL := uL) ht hq0 hsR wR ↔
      (ampGraph0 G eG hsL hsR).Adj u (vWR wR) := by
  have hq : 10 ≤ 10 * q0 := by omega
  unfold nbrsWR
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ((h0 | h1) | h2)
    · rcases h0 with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact (cycAdj_iff_sub hq _ wR).mpr (Or.inr (Or.inl rfl))
      · exact (cycAdj_iff_sub hq _ wR).mpr (Or.inr (Or.inr rfl))
    · split_ifs at h1 with hc
      · simp only [List.mem_singleton] at h1
        subst h1
        let idx := (wR.val / 10 - m * uL) / 3
        let d : Fin 3 := ⟨(wR.val / 10 - m * uL) % 3, Nat.mod_lt _ (by omega)⟩
        refine ⟨d, ?_⟩
        apply Fin.ext; dsimp [slotAttA, d]
        have hdm := Nat.div_add_mod idx t
        have hdm3 := Nat.div_add_mod (wR.val / 10 - m * uL) 3
        have hdm10 := Nat.div_add_mod wR.val 10
        have hmul : idx / t * t = t * (idx / t) := Nat.mul_comm _ _
        dsimp [idx] at hdm hmul
        omega
      · simp at h1
    · split_ifs at h2 with hc
      · simp only [List.mem_singleton] at h2
        subst h2
        let d : Fin 3 := ⟨wR.val / 10 - (m * uL + 3 * (m * t)), by omega⟩
        refine ⟨d, rfl, ?_⟩
        apply Fin.ext; dsimp [slotBrR, d]
        have hdm10 := Nat.div_add_mod wR.val 10
        omega
      · simp at h2
  · intro hadj
    rcases u with (⟨i, r⟩ | x | wL) | (⟨i, r⟩ | wR' | y)
    · obtain ⟨d, rfl⟩ := hadj
      left; right
      have hc : (slotAttA hsL i r d).val % 10 = 0 ∧
          m * uL ≤ (slotAttA hsL i r d).val / 10 ∧
          (slotAttA hsL i r d).val / 10 < m * uL + 3 * (m * t) := by
        dsimp [slotAttA]
        have := mul_add_lt_mul i.isLt r.isLt; have := d.isLt; omega
      simp only [hc, and_self, ↓reduceDIte, List.mem_singleton]
      congr 1; congr 1
      have hdiv : ((slotAttA hsL i r d).val / 10 - m * uL) / 3 = i.val * t + r.val := by
        dsimp [slotAttA]; have := d.isLt; omega
      ext
      · dsimp; rw [hdiv, Nat.mul_comm i.val t, Nat.mul_add_div (by omega), Nat.div_eq_of_lt r.isLt]; omega
      · dsimp; rw [hdiv, Nat.mul_comm i.val t, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
    · left; left
      rcases (cycAdj_iff_sub hq x wR).mp hadj with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · obtain ⟨d, rfl, rfl⟩ := hadj
      right
      have hc : (slotBrR hsL d).val % 10 = 0 ∧
          m * uL + 3 * (m * t) ≤ (slotBrR hsL d).val / 10 ∧
          (slotBrR hsL d).val / 10 < m * uL + 3 * (m * t) + 3 := by
        dsimp [slotBrR]; have := d.isLt; omega
      simp only [hc, and_self, ↓reduceDIte, List.mem_singleton]
      congr 1; congr 1; congr 1; congr 1; apply Fin.ext; dsimp [slotBrR]; omega
    · exact False.elim hadj
    · exact False.elim hadj
    · exact False.elim hadj

lemma mem_nbrsWL_iff {n t uL uR m q0 : ℕ} (G : SimpleGraph (Fin n))
    (eG : (Fin t ⊕ Fin uL) ⊕ (Fin t ⊕ Fin uR) ≃ Fin n)
    (ht : 1 ≤ t) (hq0 : 1 ≤ q0)
    (hsL : m * uL + 3 * (m * t) + 3 ≤ q0) (hsR : m * uR + 3 * (m * t) + 3 ≤ q0)
    (wL : Fin (10 * q0)) (v : AmpV m t (10 * q0)) :
    v ∈ nbrsWL (m := m) (uR := uR) ht hq0 wL ↔
      ((ampGraph0 G eG hsL hsR).Adj (vWL wL) v ∧ ∀ wR, v ≠ vWR wR) := by
  have hq : 10 ≤ 10 * q0 := by omega
  unfold nbrsWL
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ((rfl | rfl | rfl) | h1)
    · exact ⟨Or.inl rfl, fun _ h => by simp [vY2, vWR] at h⟩
    · exact ⟨(cycAdj_iff_sub hq _ wL).mpr (Or.inr (Or.inl rfl)), fun _ h => by simp [vY2, vWR] at h⟩
    · exact ⟨(cycAdj_iff_sub hq _ wL).mpr (Or.inr (Or.inr rfl)), fun _ h => by simp [vY2, vWR] at h⟩
    · split_ifs at h1 with hc
      · simp only [List.mem_singleton] at h1
        subst h1
        refine ⟨?_, fun _ h => by simp [vB0, vWR] at h⟩
        let idx := (wL.val / 10 - m * uR) / 3
        let d : Fin 3 := ⟨(wL.val / 10 - m * uR) % 3, Nat.mod_lt _ (by omega)⟩
        refine ⟨d, ?_⟩
        apply Fin.ext; dsimp [slotAttB, d]
        have hdm := Nat.div_add_mod idx t
        have hdm3 := Nat.div_add_mod (wL.val / 10 - m * uR) 3
        have hdm10 := Nat.div_add_mod wL.val 10
        have hmul : idx / t * t = t * (idx / t) := Nat.mul_comm _ _
        dsimp [idx] at hdm hmul
        omega
      · simp at h1
  · rintro ⟨hadj, hnotWR⟩
    rcases v with (⟨i, r⟩ | x | wL') | (⟨i, r⟩ | wR | y)
    · exact False.elim hadj
    · exact False.elim hadj
    · exact False.elim hadj
    · obtain ⟨d, rfl⟩ := hadj
      right
      have hc : (slotAttB hsR i r d).val % 10 = 0 ∧
          m * uR ≤ (slotAttB hsR i r d).val / 10 ∧
          (slotAttB hsR i r d).val / 10 < m * uR + 3 * (m * t) := by
        dsimp [slotAttB]
        have := mul_add_lt_mul i.isLt r.isLt; have := d.isLt; omega
      simp only [hc, and_self, ↓reduceDIte, List.mem_singleton]
      congr 1; congr 1
      have hdiv : ((slotAttB hsR i r d).val / 10 - m * uR) / 3 = i.val * t + r.val := by
        dsimp [slotAttB]; have := d.isLt; omega
      ext
      · dsimp; rw [hdiv, Nat.mul_comm i.val t, Nat.mul_add_div (by omega), Nat.div_eq_of_lt r.isLt]; omega
      · dsimp; rw [hdiv, Nat.mul_comm i.val t, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
    · exact absurd rfl (hnotWR wR)
    · left
      rcases (cycAdj_iff_sub hq y wL).mp hadj with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)

lemma list_sum_map_finRange {q : ℕ} (f : Fin q → ℕ) :
    ((List.finRange q).map f).sum = ∑ x : Fin q, f x := by
  have h1 : (Finset.univ : Finset (Fin q)) = (List.finRange q).toFinset := by
    ext x; simp
  rw [h1, List.sum_toFinset f (List.nodup_finRange q)]

lemma sum_nbrsWR_len {m t uL uR q0 : ℕ} (ht : 1 ≤ t) (hq0 : 1 ≤ q0)
    (hsL : m * uL + 3 * (m * t) + 3 ≤ q0) (hsR : m * uR + 3 * (m * t) + 3 ≤ q0) :
    ((List.finRange (10 * q0)).map fun wR =>
      (nbrsWR (m := m) (uL := uL) ht hq0 hsR wR).length).sum =
      3 * (10 * q0) + 3 * (m * t) + 3 := by
  classical
  rw [list_sum_map_finRange]
  let P1 (wR : Fin (10 * q0)) : Prop :=
    wR.val % 10 = 0 ∧ m * uL ≤ wR.val / 10 ∧ wR.val / 10 < m * uL + 3 * (m * t)
  let P2 (wR : Fin (10 * q0)) : Prop :=
    wR.val % 10 = 0 ∧ m * uL + 3 * (m * t) ≤ wR.val / 10 ∧ wR.val / 10 < m * uL + 3 * (m * t) + 3
  have hlen : ∀ wR : Fin (10 * q0),
      (nbrsWR (m := m) (uL := uL) ht hq0 hsR wR).length =
        3 + (if P1 wR then 1 else 0) + (if P2 wR then 1 else 0) := by
    intro wR
    unfold nbrsWR
    simp only [List.length_append, List.length_cons, List.length_nil]
    dsimp only [P1, P2]
    split_ifs <;> simp only [List.length_cons, List.length_nil]
  simp_rw [hlen, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, Finset.sum_boole, Nat.cast_id]
  have hP1 : (Finset.univ.filter P1).card = 3 * (m * t) := by
    let f : (Fin m × Fin t) × Fin 3 → Fin (10 * q0) := fun ⟨⟨i, r⟩, d⟩ => slotAttA hsL i r d
    have hfinj : Function.Injective f := by
      rintro ⟨⟨i1, r1⟩, d1⟩ ⟨⟨i2, r2⟩, d2⟩ h
      obtain ⟨rfl, rfl, rfl⟩ := slotAttA_inj hsL h; rfl
    have himg : Finset.univ.image f = Finset.univ.filter P1 := by
      ext wR
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, f, P1]
      constructor
      · rintro ⟨⟨⟨i, r⟩, d⟩, rfl⟩
        dsimp [slotAttA]; have := mul_add_lt_mul i.isLt r.isLt; have := d.isLt; omega
      · rintro ⟨hmod, hlo, hhi⟩
        let idx := (wR.val / 10 - m * uL) / 3
        have hidx : idx < m * t := by omega
        let i : Fin m := ⟨idx / t, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)⟩
        let r : Fin t := ⟨idx % t, Nat.mod_lt _ (by omega)⟩
        let d : Fin 3 := ⟨(wR.val / 10 - m * uL) % 3, Nat.mod_lt _ (by omega)⟩
        refine ⟨⟨⟨i, r⟩, d⟩, Fin.ext ?_⟩
        dsimp [slotAttA, i, r, d]
        have hdm : t * (idx / t) + idx % t = idx := Nat.div_add_mod idx t
        have hdm3 : 3 * idx + (wR.val / 10 - m * uL) % 3 = wR.val / 10 - m * uL := Nat.div_add_mod _ 3
        have hdm10 := Nat.div_add_mod wR.val 10
        have hmul : idx / t * t = t * (idx / t) := Nat.mul_comm _ _
        omega
    rw [← himg, Finset.card_image_of_injective _ hfinj, Finset.card_univ]
    simp only [Fintype.card_prod, Fintype.card_fin]; ring
  have hP2 : (Finset.univ.filter P2).card = 3 := by
    let f : Fin 3 → Fin (10 * q0) := fun d => slotBrR hsL d
    have hfinj : Function.Injective f := fun _ _ h => slotBrR_inj hsL h
    have himg : Finset.univ.image f = Finset.univ.filter P2 := by
      ext wR
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, f, P2]
      constructor
      · rintro ⟨d, rfl⟩; dsimp [slotBrR]; have := d.isLt; omega
      · rintro ⟨hmod, hlo, hhi⟩
        refine ⟨⟨wR.val / 10 - (m * uL + 3 * (m * t)), by omega⟩, Fin.ext ?_⟩
        dsimp [slotBrR]
        have hdm10 := Nat.div_add_mod wR.val 10
        omega
    rw [← himg, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
  rw [hP1, hP2]; omega

lemma sum_nbrsWL_len {m t uR q0 : ℕ} (ht : 1 ≤ t) (hq0 : 1 ≤ q0)
    (hsR : m * uR + 3 * (m * t) + 3 ≤ q0) :
    ((List.finRange (10 * q0)).map fun wL =>
      (nbrsWL (m := m) (uR := uR) ht hq0 wL).length).sum =
      3 * (10 * q0) + 3 * (m * t) := by
  classical
  rw [list_sum_map_finRange]
  let P1 (wL : Fin (10 * q0)) : Prop :=
    wL.val % 10 = 0 ∧ m * uR ≤ wL.val / 10 ∧ wL.val / 10 < m * uR + 3 * (m * t)
  have hlen : ∀ wL : Fin (10 * q0),
      (nbrsWL (m := m) (uR := uR) ht hq0 wL).length = 3 + (if P1 wL then 1 else 0) := by
    intro wL
    unfold nbrsWL
    simp only [List.length_append, List.length_cons, List.length_nil]
    dsimp only [P1]
    split_ifs <;> simp only [List.length_cons, List.length_nil]
  simp_rw [hlen, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, Finset.sum_boole, Nat.cast_id]
  have hP1 : (Finset.univ.filter P1).card = 3 * (m * t) := by
    let f : (Fin m × Fin t) × Fin 3 → Fin (10 * q0) := fun ⟨⟨i, r⟩, d⟩ => slotAttB hsR i r d
    have hfinj : Function.Injective f := by
      rintro ⟨⟨i1, r1⟩, d1⟩ ⟨⟨i2, r2⟩, d2⟩ h
      obtain ⟨rfl, rfl, rfl⟩ := slotAttB_inj hsR h; rfl
    have himg : Finset.univ.image f = Finset.univ.filter P1 := by
      ext wL
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, f, P1]
      constructor
      · rintro ⟨⟨⟨i, r⟩, d⟩, rfl⟩
        dsimp [slotAttB]; have := mul_add_lt_mul i.isLt r.isLt; have := d.isLt; omega
      · rintro ⟨hmod, hlo, hhi⟩
        let idx := (wL.val / 10 - m * uR) / 3
        have hidx : idx < m * t := by omega
        let i : Fin m := ⟨idx / t, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)⟩
        let r : Fin t := ⟨idx % t, Nat.mod_lt _ (by omega)⟩
        let d : Fin 3 := ⟨(wL.val / 10 - m * uR) % 3, Nat.mod_lt _ (by omega)⟩
        refine ⟨⟨⟨i, r⟩, d⟩, Fin.ext ?_⟩
        dsimp [slotAttB, i, r, d]
        have hdm : t * (idx / t) + idx % t = idx := Nat.div_add_mod idx t
        have hdm3 : 3 * idx + (wL.val / 10 - m * uR) % 3 = wL.val / 10 - m * uR := Nat.div_add_mod _ 3
        have hdm10 := Nat.div_add_mod wL.val 10
        have hmul : idx / t * t = t * (idx / t) := Nat.mul_comm _ _
        omega
    rw [← himg, Finset.card_image_of_injective _ hfinj, Finset.card_univ]
    simp only [Fintype.card_prod, Fintype.card_fin]; ring
  rw [hP1]; omega

lemma comap_ampGraph0_edgeCard {n t uL uR m q0 N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (eG : (Fin t ⊕ Fin uL) ⊕ (Fin t ⊕ Fin uR) ≃ Fin n)
    (hL : ∀ x y : Fin t ⊕ Fin uL, ¬G.Adj (eG (Sum.inl x)) (eG (Sum.inl y)))
    (hR : ∀ x y : Fin t ⊕ Fin uR, ¬G.Adj (eG (Sum.inr x)) (eG (Sum.inr y)))
    (hnoU : ∀ (j : Fin uL) (k : Fin uR),
      ¬G.Adj (eG (Sum.inl (Sum.inr j))) (eG (Sum.inr (Sum.inr k))))
    (hq0 : 1 ≤ q0)
    (hsL : m * uL + 3 * (m * t) + 3 ≤ q0) (hsR : m * uR + 3 * (m * t) + 3 ≤ q0)
    (equivV : AmpV m t (10 * q0) ≃ Fin N)
    [DecidableRel (SimpleGraph.comap equivV.symm (ampGraph0 G eG hsL hsR)).Adj] :
    (SimpleGraph.comap equivV.symm (ampGraph0 G eG hsL hsR)).edgeFinset.card =
      m * G.edgeFinset.card + 6 * (10 * q0) + 6 * (m * t) + 3 := by
  let H0 := ampGraph0 G eG hsL hsR
  let H := SimpleGraph.comap equivV.symm H0
  have hcard0 := ampGraph0_edgeCard G eG hL hR hnoU hq0 hsL hsR
  rw [← hcard0]
  have _ : DecidableRel H0.Adj := Classical.decRel _
  have himg : H0.edgeFinset.image (Sym2.map equivV) = H.edgeFinset := by
    ext ed
    induction ed using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_image, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      constructor
      · rintro ⟨e', he', heq⟩
        induction e' using Sym2.ind with
        | _ a b =>
          change s(equivV a, equivV b) = s(u, v) at heq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · change H0.Adj (equivV.symm (equivV a)) (equivV.symm (equivV b))
            simpa using he'
          · change H0.Adj (equivV.symm (equivV b)) (equivV.symm (equivV a))
            simpa using he'.symm
      · intro huv
        exact ⟨s(equivV.symm u, equivV.symm v), huv, by simp⟩
  rw [← himg, Finset.card_image_of_injective _ (Sym2.map.injective equivV.injective)]
  exact congrArg Finset.card (Finset.ext fun ed => by simp [SimpleGraph.mem_edgeFinset, H0])

lemma circuit_output_lt {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (C : Circuit) (hcyc : ¬G.IsAcyclic) (hfun : circuitFun n C = graphFun G ∅) :
    C.output < n + C.size := by
  obtain ⟨u0, v0, huv0⟩ := has_edge_of_not_acyclic G hcyc
  by_contra! hge
  let x0 : Fin n → Bool := fun v => decide (v = u0 ∨ v = v0)
  have htrue : graphFun G ∅ x0 = true := by
    simp only [graphFun, Finset.notMem_empty, false_and, exists_false, decide_false,
      Bool.false_or, decide_eq_true_eq]
    exact ⟨u0, v0, huv0, by simp [x0], by simp [x0]⟩
  have hev : C.eval (List.ofFn x0) = true := by
    have := congrFun hfun x0
    simpa [circuitFun, htrue] using this
  have hlen : (C.wires (List.ofFn x0)).length = n + C.size := by
    change (evalAll C.gates (List.ofFn x0)).length = n + C.gates.length
    rw [evalAll_length, List.length_ofFn]
  have hfalse : C.eval (List.ofFn x0) = false := by
    unfold Circuit.eval
    rw [List.getD_eq_default _ _ (by omega)]
  rw [hfalse] at hev
  exact Bool.false_ne_true hev

set_option maxHeartbeats 1200000 in
theorem main_proof (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Circuit)
    (hbip : G.IsBipartite) (hcyc : ¬G.IsAcyclic) (hno4 : NoFourCycle G)
    (hleast : IsLeastAO G C) :
    ∃ (m N : ℕ) (H : SimpleGraph (Fin N)) (_ : DecidableRel H.Adj) (D : Circuit),
      N < m ^ (2 : ℕ) ∧ H.IsBipartite ∧ NoFourCycle H ∧
      (∀ (S : Finset (Fin N)), S.card ≤ (2 : ℕ) → (SimpleGraph.induce (↑S)ᶜ H).Connected) ∧
      (∃ (M : H.Subgraph), M.IsPerfectMatching) ∧
      ((2 : ℕ) * H.edgeFinset.card - (3 : ℕ) * N) ^ (3 : ℕ) ≤ N ^ (2 : ℕ) ∧
      IsAO2 N D ∧ circuitFun N D = graphFun H ∅ ∧
      m * (G.edgeFinset.card + G.vertexCoverNum.toNat) + (D.size + (1 : ℕ)) ≤
        H.edgeFinset.card + N / (2 : ℕ) + m * (C.size + (1 : ℕ)) := by
  classical
  obtain ⟨uL, uR, eG, htpos, hmatch, hL_indep, hR_indep, hnoU⟩ := konig_decomp G hbip hcyc
  let t : ℕ := G.vertexCoverNum.toNat
  let e : ℕ := G.edgeFinset.card
  have hn_eq : 2 * t + uL + uR = n := by
    have hcard := Fintype.card_congr eG
    simp only [Fintype.card_sum, Fintype.card_fin] at hcard
    omega
  have ht_le : t ≤ n := by omega
  have huL_le : uL ≤ n := by omega
  have huR_le : uR ≤ n := by omega
  let P : ℕ := 2 * e + 6 * t + 6
  have hP6 : 6 ≤ P := by omega
  let B : ℕ := 50 * P ^ 2 + 30 * n + 100
  have hB100 : 100 ≤ B := by omega
  let m : ℕ := B ^ 2
  let q0 : ℕ := P ^ 2 * B ^ 3
  let q : ℕ := 10 * q0
  let N : ℕ := 2 * (m * t + 2 * q)
  have hm1 : 1 ≤ m := by
    have : 100 * 100 ≤ B * B := Nat.mul_le_mul hB100 hB100
    dsimp [m]; rw [sq]; omega
  have hP2pos : 1 ≤ P ^ 2 := by rw [sq]; nlinarith
  have hB3pos : 1 ≤ B ^ 3 := by rw [pow_three]; nlinarith
  have hq0_pos : 1 ≤ q0 := by dsimp [q0]; nlinarith
  have hsL : m * uL + 3 * (m * t) + 3 ≤ q0 := by
    have h1 : m * uL + 3 * (m * t) + 3 ≤ (3 * n + 3) * B ^ 2 := by
      dsimp [m]; nlinarith
    have h2 : (3 * n + 3) * B ^ 2 ≤ B * B ^ 2 :=
      Nat.mul_le_mul_right (B ^ 2) (by omega)
    have h3 : B * B ^ 2 = B ^ 3 := by ring
    have h4 : B ^ 3 ≤ P ^ 2 * B ^ 3 := Nat.le_mul_of_pos_left (B ^ 3) hP2pos
    omega
  have hsR : m * uR + 3 * (m * t) + 3 ≤ q0 := by
    have h1 : m * uR + 3 * (m * t) + 3 ≤ (3 * n + 3) * B ^ 2 := by
      dsimp [m]; nlinarith
    have h2 : (3 * n + 3) * B ^ 2 ≤ B * B ^ 2 :=
      Nat.mul_le_mul_right (B ^ 2) (by omega)
    have h3 : B * B ^ 2 = B ^ 3 := by ring
    have h4 : B ^ 3 ≤ P ^ 2 * B ^ 3 := Nat.le_mul_of_pos_left (B ^ 3) hP2pos
    omega
  have hcardN : Fintype.card (AmpV m t (10 * q0)) = N := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    dsimp [N, q]; ring
  let equivV : AmpV m t (10 * q0) ≃ Fin N := Fintype.equivFinOfCardEq hcardN
  let H0 : SimpleGraph (AmpV m t (10 * q0)) := ampGraph0 G eG hsL hsR
  let H : SimpleGraph (Fin N) := SimpleGraph.comap equivV.symm H0
  have : DecidableRel H.Adj := Classical.decRel H.Adj
  have : DecidableRel H0.Adj := Classical.decRel H0.Adj
  have hAO : IsAO2 n C := hleast.1
  have hCfun : circuitFun n C = graphFun G ∅ := hleast.2.1
  have hCout : C.output < n + C.size := circuit_output_lt G C hcyc hCfun
  let copyEmbs : List (Fin n → Fin N) :=
    (List.finRange m).map fun i v => equivV (copyEmb0 eG hsL hsR i v)
  let starsWR : List (Fin N × List (Fin N)) :=
    (List.finRange (10 * q0)).map fun wR =>
      (equivV (vWR wR), (nbrsWR (m := m) (uL := uL) htpos hq0_pos hsR wR).map equivV)
  let starsWL : List (Fin N × List (Fin N)) :=
    (List.finRange (10 * q0)).map fun wL =>
      (equivV (vWL wL), (nbrsWL (m := m) (uR := uR) htpos hq0_pos wL).map equivV)
  obtain ⟨gs1, fs1, outs1, hlen1, hol1, hv1, hws1, hany1⟩ :=
    push_copies C hAO hCout copyEmbs [] [] (valid_nil N)
  have hneWR : ∀ s ∈ starsWR, s.2 ≠ [] := by
    intro s hs
    obtain ⟨wR, _, rfl⟩ := List.mem_map.mp hs
    simp [nbrsWR]
  have hneWL : ∀ s ∈ starsWL, s.2 ≠ [] := by
    intro s hs
    obtain ⟨wL, _, rfl⟩ := List.mem_map.mp hs
    simp [nbrsWL]
  obtain ⟨gs2, fs2, outs2, hlen2, hol2, hv2, hws2, hany2⟩ :=
    push_stars starsWR gs1 fs1 (by simpa using hv1) hneWR
  obtain ⟨gs3, fs3, outs3, hlen3, hol3, hv3, hws3, hany3⟩ :=
    push_stars starsWL (gs1 ++ gs2) (fs1 ++ fs2) hv2 hneWL
  let allOuts := outs1 ++ outs2 ++ outs3
  have hall_len : allOuts.length = m + 2 * q := by
    simp only [allOuts, List.length_append, hol1, hol2, hol3, copyEmbs, starsWR, starsWL,
      List.length_map, List.length_finRange, q]; omega
  have hall_wires : ∀ p ∈ allOuts, Wire N (fs1 ++ fs2 ++ fs3) p.1 p.2 := by
    intro p hp
    simp only [allOuts, List.mem_append] at hp
    rcases hp with (hp | hp) | hp
    · rw [List.append_assoc]; exact wire_mono (by simpa using hws1 p hp) (fs2 ++ fs3)
    · exact wire_mono (hws2 p hp) fs3
    · exact hws3 p hp
  cases hall_cases : allOuts with
  | nil =>
    have := congrArg List.length hall_cases
    rw [hall_len] at this; dsimp at this; omega
  | cons hd tl =>
    have hhd : Wire N (fs1 ++ fs2 ++ fs3) hd.1 hd.2 :=
      hall_wires hd (by rw [hall_cases]; exact List.mem_cons_self ..)
    have htl : ∀ p ∈ tl, Wire N (fs1 ++ fs2 ++ fs3) p.1 p.2 :=
      fun p hp => hall_wires p (by rw [hall_cases]; exact List.mem_cons_of_mem hd hp)
    obtain ⟨gs4, fs4, outW, hlen4, hv4, hw4⟩ := push_or_chain tl _ _ hd.1 hd.2 hv3 hhd htl
    let D : Circuit := ⟨gs1 ++ gs2 ++ gs3 ++ gs4, outW⟩
    obtain ⟨hD_AO, hD_fun_raw⟩ := valid_to_isAO2 hv4 hw4
    have hD_size : D.size = m * C.size + (6 * q + 6 * (m * t) + 3) + (m + 2 * q - 1) := by
      have htl_len : tl.length = m + 2 * q - 1 := by
        have := congrArg List.length hall_cases
        rw [hall_len, List.length_cons] at this; omega
      have hlen2' : gs2.length = 3 * q + 3 * (m * t) + 3 := by
        rw [hlen2]
        have hm2 : (starsWR.map fun s => s.2.length) =
            (List.finRange (10 * q0)).map fun wR =>
              (nbrsWR (m := m) (uL := uL) htpos hq0_pos hsR wR).length := by
          simp [starsWR, List.map_map, Function.comp_def]
        rw [hm2]
        exact sum_nbrsWR_len htpos hq0_pos hsL hsR
      have hlen3' : gs3.length = 3 * q + 3 * (m * t) := by
        rw [hlen3]
        have hm3 : (starsWL.map fun s => s.2.length) =
            (List.finRange (10 * q0)).map fun wL =>
              (nbrsWL (m := m) (uR := uR) htpos hq0_pos wL).length := by
          simp [starsWL, List.map_map, Function.comp_def]
        rw [hm3]
        exact sum_nbrsWL_len htpos hq0_pos hsR
      have hlen1' : gs1.length = m * C.size := by
        rw [hlen1]; simp [copyEmbs]
      change (gs1 ++ gs2 ++ gs3 ++ gs4).length = _
      simp only [List.length_append, hlen1', hlen2', hlen3', hlen4, htl_len]
      omega
    have hD_fun : circuitFun N D = graphFun H ∅ := by
      rw [hD_fun_raw]
      funext x
      have hraw : (hd.2 x || tl.any fun p => p.2 x) = allOuts.any (fun p => p.2 x) := by
        rw [hall_cases]; rfl
      rw [hraw]
      apply Bool.eq_iff_iff.mpr
      simp only [allOuts, List.any_append, Bool.or_eq_true, hany1 x, hany2 x, hany3 x,
        graphFun, Finset.notMem_empty, false_and, exists_false, decide_false, Bool.false_or,
        decide_eq_true_eq]
      constructor
      · rintro ((hc | hwr) | hwl)
        · simp only [copyEmbs, List.any_map, List.any_eq_true, List.mem_finRange, true_and,
            Function.comp_def] at hc
          obtain ⟨i, hi⟩ := hc
          have hg := congrFun hCfun (fun v => x (equivV (copyEmb0 eG hsL hsR i v)))
          change C.eval (List.ofFn (fun v => x (equivV (copyEmb0 eG hsL hsR i v)))) = _ at hg
          rw [hi] at hg
          have hg' : graphFun G ∅ (fun v => x (equivV (copyEmb0 eG hsL hsR i v))) = true := hg.symm
          simp only [graphFun, Finset.notMem_empty, false_and, exists_false, decide_false,
            Bool.false_or, decide_eq_true_eq] at hg'
          obtain ⟨a, b, hab, hxa, hxb⟩ := hg'
          refine ⟨equivV (copyEmb0 eG hsL hsR i a), equivV (copyEmb0 eG hsL hsR i b), ?_, hxa, hxb⟩
          change H0.Adj (equivV.symm (equivV (copyEmb0 eG hsL hsR i a)))
            (equivV.symm (equivV (copyEmb0 eG hsL hsR i b)))
          rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
          have hAB : ∀ (u v : Fin n), G.Adj u v →
              (∃ xL yR, eG.symm u = Sum.inl xL ∧ eG.symm v = Sum.inr yR) ∨
              (∃ xL yR, eG.symm v = Sum.inl xL ∧ eG.symm u = Sum.inr yR) := by
            intro u v huv
            cases hu : eG.symm u with
            | inl xL =>
              cases hv : eG.symm v with
              | inl yL =>
                exfalso
                have hu' : u = eG (Sum.inl xL) := (eG.symm_apply_eq.mp hu)
                have hv' : v = eG (Sum.inl yL) := (eG.symm_apply_eq.mp hv)
                rw [hu', hv'] at huv
                exact hL_indep xL yL huv
              | inr yR => exact Or.inl ⟨xL, yR, rfl, rfl⟩
            | inr xR =>
              cases hv : eG.symm v with
              | inl yL => exact Or.inr ⟨yL, xR, rfl, rfl⟩
              | inr yR =>
                exfalso
                have hu' : u = eG (Sum.inr xR) := (eG.symm_apply_eq.mp hu)
                have hv' : v = eG (Sum.inr yR) := (eG.symm_apply_eq.mp hv)
                rw [hu', hv'] at huv
                exact hR_indep xR yR huv
          have hdir : ∀ (xL : Fin t ⊕ Fin uL) (yR : Fin t ⊕ Fin uR),
              G.Adj (eG (Sum.inl xL)) (eG (Sum.inr yR)) →
              H0.Adj (copyEmb0 eG hsL hsR i (eG (Sum.inl xL)))
                (copyEmb0 eG hsL hsR i (eG (Sum.inr yR))) := by
            intro xL yR hxy
            simp only [copyEmb0, Equiv.symm_apply_apply]
            rcases xL with r | j <;> rcases yR with r' | k
            · exact ⟨rfl, hxy⟩
            · exact ⟨k, rfl, hxy⟩
            · exact ⟨j, rfl, hxy⟩
            · exact False.elim (hnoU j k hxy)
          rcases hAB a b hab with ⟨xL, yR, ha', hb'⟩ | ⟨xL, yR, hb', ha'⟩
          · have ha'' : a = eG (Sum.inl xL) := eG.symm_apply_eq.mp ha'
            have hb'' : b = eG (Sum.inr yR) := eG.symm_apply_eq.mp hb'
            rw [ha'', hb''] at hab ⊢
            exact hdir xL yR hab
          · have hb'' : b = eG (Sum.inl xL) := eG.symm_apply_eq.mp hb'
            have ha'' : a = eG (Sum.inr yR) := eG.symm_apply_eq.mp ha'
            rw [ha'', hb''] at hab ⊢
            exact (hdir xL yR hab.symm).symm
        · simp only [starsWR, List.any_map, List.any_eq_true, List.mem_finRange, true_and,
            Function.comp_def, Bool.and_eq_true] at hwr
          obtain ⟨wR, hxwR, v, hvmem, hxv⟩ := hwr
          have hadj0 : H0.Adj v (vWR wR) :=
            (mem_nbrsWR_iff G eG htpos hq0_pos hsL hsR wR v).mp hvmem
          refine ⟨equivV v, equivV (vWR wR), ?_, hxv, hxwR⟩
          change H0.Adj (equivV.symm (equivV v)) (equivV.symm (equivV (vWR wR)))
          rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
          exact hadj0
        · simp only [starsWL, List.any_map, List.any_eq_true, List.mem_finRange, true_and,
            Function.comp_def, Bool.and_eq_true] at hwl
          obtain ⟨wL, hxwL, v, hvmem, hxv⟩ := hwl
          have hadj0 : H0.Adj (vWL wL) v :=
            ((mem_nbrsWL_iff G eG htpos hq0_pos hsL hsR wL v).mp hvmem).1
          refine ⟨equivV (vWL wL), equivV v, ?_, hxwL, hxv⟩
          change H0.Adj (equivV.symm (equivV (vWL wL))) (equivV.symm (equivV v))
          rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
          exact hadj0
      · rintro ⟨u, v, huv, hxu, hxv⟩
        let u0 := equivV.symm u
        let v0 := equivV.symm v
        have huv0 : H0.Adj u0 v0 := huv
        have hxu0 : x (equivV u0) = true := by simpa [u0] using hxu
        have hxv0 : x (equivV v0) = true := by simpa [v0] using hxv
        have hfrom_dir : ∀ (l : LeftV m t (10 * q0)) (r : RightV m t (10 * q0)),
            dirAdj G eG hsL hsR l r → x (equivV (Sum.inl l)) = true → x (equivV (Sum.inr r)) = true →
            (copyEmbs.any fun emb => C.eval (List.ofFn (x ∘ emb))) = true ∨
            (starsWR.any fun s => x s.1 && s.2.any fun w => x w) = true ∨
            (starsWL.any fun s => x s.1 && s.2.any fun w => x w) = true := by
          intro l r hlr hxl hxr
          have hcopy_hit : ∀ (i : Fin m) (a b : Fin n), G.Adj a b →
              x (equivV (copyEmb0 eG hsL hsR i a)) = true →
              x (equivV (copyEmb0 eG hsL hsR i b)) = true →
              (copyEmbs.any fun emb => C.eval (List.ofFn (x ∘ emb))) = true := by
            intro i a b hab hxa hxb
            simp only [copyEmbs, List.any_map, List.any_eq_true, List.mem_finRange, true_and,
              Function.comp_def]
            refine ⟨i, ?_⟩
            have hg := congrFun hCfun (fun v => x (equivV (copyEmb0 eG hsL hsR i v)))
            change C.eval (List.ofFn (fun v => x (equivV (copyEmb0 eG hsL hsR i v)))) = _ at hg
            rw [hg]
            simp only [graphFun, Finset.notMem_empty, false_and, exists_false, decide_false,
              Bool.false_or, decide_eq_true_eq]
            exact ⟨a, b, hab, hxa, hxb⟩
          have hWR_hit : ∀ (wR : Fin (10 * q0)), H0.Adj (Sum.inl l) (vWR wR) →
              x (equivV (vWR wR)) = true →
              (starsWR.any fun s => x s.1 && s.2.any fun w => x w) = true := by
            intro wR hadj hxwR
            simp only [starsWR, List.any_map, List.any_eq_true, List.mem_finRange, true_and,
              Function.comp_def, Bool.and_eq_true]
            exact ⟨wR, hxwR, Sum.inl l,
              (mem_nbrsWR_iff G eG htpos hq0_pos hsL hsR wR (Sum.inl l)).mpr hadj, hxl⟩
          have hWL_hit : ∀ (wL : Fin (10 * q0)), H0.Adj (vWL wL) (Sum.inr r) →
              (∀ wR, Sum.inr r ≠ vWR wR) →
              x (equivV (vWL wL)) = true →
              (starsWL.any fun s => x s.1 && s.2.any fun w => x w) = true := by
            intro wL hadj hneWR' hxwL
            simp only [starsWL, List.any_map, List.any_eq_true, List.mem_finRange, true_and,
              Function.comp_def, Bool.and_eq_true]
            exact ⟨wL, hxwL, Sum.inr r,
              (mem_nbrsWL_iff G eG htpos hq0_pos hsL hsR wL (Sum.inr r)).mpr ⟨hadj, hneWR'⟩, hxr⟩
          rcases l with ⟨i, p⟩ | x1 | wL <;> rcases r with ⟨i', p'⟩ | wR | y
          · obtain ⟨rfl, hg⟩ := hlr
            left
            refine hcopy_hit i (eG (Sum.inl (Sum.inl p))) (eG (Sum.inr (Sum.inl p'))) hg ?_ ?_
            · simpa [copyEmb0, vA0] using hxl
            · simpa [copyEmb0, vB0] using hxr
          · right; left; exact hWR_hit wR hlr hxr
          · obtain ⟨k, rfl, hg⟩ := hlr
            left
            refine hcopy_hit i (eG (Sum.inl (Sum.inl p))) (eG (Sum.inr (Sum.inr k))) hg ?_ ?_
            · simpa [copyEmb0, vA0] using hxl
            · simpa [copyEmb0, vY2] using hxr
          · obtain ⟨j, rfl, hg⟩ := hlr
            left
            refine hcopy_hit i' (eG (Sum.inl (Sum.inr j))) (eG (Sum.inr (Sum.inl p'))) hg ?_ ?_
            · simpa [copyEmb0, vX1] using hxl
            · simpa [copyEmb0, vB0] using hxr
          · right; left; exact hWR_hit wR hlr hxr
          · exact False.elim hlr
          · right; right; exact hWL_hit wL hlr (fun _ h => by simp [vWR] at h) hxl
          · right; left; exact hWR_hit wR hlr hxr
          · right; right; exact hWL_hit wL hlr (fun _ h => by simp [vWR] at h) hxl
        rcases u0 with l | r <;> rcases v0 with l' | r'
        · exact False.elim huv0
        · rcases hfrom_dir l r' huv0 hxu0 hxv0 with h | h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr h
        · rcases hfrom_dir l' r huv0 hxv0 hxu0 with h | h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr h
        · exact False.elim huv0
    have hH_edgeCard : H.edgeFinset.card = m * e + 6 * q + 6 * (m * t) + 3 :=
      comap_ampGraph0_edgeCard G eG hL_indep hR_indep hnoU hq0_pos hsL hsR equivV
    refine ⟨m, N, H, inferInstance, D, ?_, ?_, ?_, ?_, ?_, ?_, hD_AO, hD_fun, ?_⟩
    · have htB : t ≤ B := by omega
      have hP2_36 : 36 ≤ P ^ 2 := by rw [sq]; nlinarith
      have h1 : 2 * m * t ≤ 2 * B ^ 3 := by dsimp [m]; nlinarith
      have h2 : N = 2 * m * t + 40 * P ^ 2 * B ^ 3 := by dsimp [N, q, q0]; ring
      have h3 : m ^ 2 = B * B ^ 3 := by dsimp [m]; ring
      have h4 : 2 * B ^ 3 + 40 * P ^ 2 * B ^ 3 < 50 * P ^ 2 * B ^ 3 := by
        have base : 2 + 40 * (P ^ 2) < 50 * (P ^ 2) := by omega
        have bpos : 0 < B := by omega
        simpa [Nat.add_mul] using Nat.mul_lt_mul_of_pos_right base (show 0 < B^3 from Nat.pow_pos bpos)
      have h5 : 50 * P ^ 2 * B ^ 3 ≤ B * B ^ 3 :=
        Nat.mul_le_mul_right (B ^ 3) (by dsimp [B]; omega)
      omega
    · obtain ⟨col0⟩ := ampGraph0_bipartite G eG hsL hsR
      exact ⟨SimpleGraph.Coloring.mk (fun v => col0 (equivV.symm v)) (fun h => col0.valid h)⟩
    · intro a b hne
      apply Finset.card_le_one.mpr
      intro w1 hw1 w2 hw2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
      have hne0 : equivV.symm a ≠ equivV.symm b := fun h => hne (equivV.symm.injective h)
      have heq0 := ampGraph0_noFourCycle G hno4 eG hq0_pos hsL hsR hne0 hw1.1 hw1.2 hw2.1 hw2.2
      exact equivV.symm.injective heq0
    · intro S hS
      let S0 : Finset (AmpV m t (10 * q0)) :=
        S.preimage equivV (fun _ _ _ _ h => equivV.injective h)
      have hS0 : S0.card ≤ 2 := by
        have himg : S0.image equivV ⊆ S := fun z hz => by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz; exact Finset.mem_preimage.mp hp
        have := (Finset.card_image_of_injective S0 equivV.injective).symm.le.trans (Finset.card_le_card himg)
        omega
      have hconn0 := ampGraph0_threeConn G eG hq0_pos hsL hsR S0 hS0
      let f : (H0.induce (↑S0 : Set (AmpV m t (10 * q0)))ᶜ) →g (H.induce (↑S : Set (Fin N))ᶜ) := {
        toFun := fun u => ⟨equivV u.1, fun h => u.2 (Finset.mem_preimage.mpr (by simpa using h))⟩
        map_rel' := fun {u v} huv => by
          change H0.Adj (equivV.symm (equivV u.1)) (equivV.symm (equivV v.1))
          simpa using huv
      }
      have hf_surj : Function.Surjective f := by
        rintro ⟨v, hv⟩
        refine ⟨⟨equivV.symm v, fun h => hv (by
          have := Finset.mem_preimage.mp h; simpa using this)⟩, Subtype.ext (equivV.apply_symm_apply v)⟩
      obtain ⟨u0⟩ := hconn0.nonempty
      have : Nonempty ((↑S : Set (Fin N))ᶜ : Set (Fin N)) := ⟨f u0⟩
      refine ⟨fun x y => ?_⟩
      obtain ⟨x0, rfl⟩ := hf_surj x
      obtain ⟨y0, rfl⟩ := hf_surj y
      exact (hconn0.preconnected x0 y0).map f
    · obtain ⟨M0, hM0⟩ := ampGraph0_perfectMatching G eG hsL hsR hmatch
      let M : H.Subgraph := {
        verts := Set.univ
        Adj := fun u v => M0.Adj (equivV.symm u) (equivV.symm v)
        adj_sub := fun h => M0.adj_sub h
        edge_vert := fun _ => Set.mem_univ _
        symm := ⟨fun _ _ h => M0.adj_symm h⟩
      }
      refine ⟨M, SimpleGraph.Subgraph.isPerfectMatching_iff.mpr fun v => ?_⟩
      obtain ⟨w0, hw0, huniq⟩ := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM0 (equivV.symm v)
      refine ⟨equivV w0, by simpa [M] using hw0, fun w hw => ?_⟩
      have := huniq (equivV.symm w) hw
      rw [← this, equivV.apply_symm_apply]
    · rw [hH_edgeCard]
      have hdiff : 2 * (m * e + 6 * q + 6 * (m * t) + 3) - 3 * N ≤ P * B ^ 2 := by
        have hN3 : 3 * N = 6 * (m * t) + 12 * q := by dsimp [N]; ring
        rw [hN3]
        have hsub : 2 * (m * e + 6 * q + 6 * (m * t) + 3) - (6 * (m * t) + 12 * q) =
            2 * (m * e) + 6 * (m * t) + 6 := by
          have : 2 * (m * e + 6 * q + 6 * (m * t) + 3) =
              (2 * (m * e) + 6 * (m * t) + 6) + (6 * (m * t) + 12 * q) := by ring
          rw [this, Nat.add_sub_cancel]
        rw [hsub]
        have hB2 : 1 ≤ B ^ 2 := hm1
        dsimp [P, m]; nlinarith
      have hcube : (2 * (m * e + 6 * q + 6 * (m * t) + 3) - 3 * N) ^ 3 ≤ (P * B ^ 2) ^ 3 :=
        Nat.pow_le_pow_left hdiff 3
      have hNge : 40 * P ^ 2 * B ^ 3 ≤ N := by
        have h40 : 40 * P ^ 2 * B ^ 3 = 4 * q := by dsimp [q, q0]; ring
        have hN4 : N = 2 * (m * t) + 4 * q := by dsimp [N]; ring
        rw [h40, hN4]; exact Nat.le_add_left _ _
      have hNsq : (40 * P ^ 2 * B ^ 3) ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hNge 2
      have hcmp : (P * B ^ 2) ^ 3 ≤ (40 * P ^ 2 * B ^ 3) ^ 2 := by
        have hL1 : (P * B ^ 2) ^ 3 = P ^ 3 * B ^ 6 := by ring
        have hR1 : (40 * P ^ 2 * B ^ 3) ^ 2 = 1600 * P * (P ^ 3 * B ^ 6) := by ring
        rw [hL1, hR1]
        have hPpos : 0 < P := Nat.lt_of_lt_of_le (show 0 < 6 by decide) hP6
        have h1600 : 0 < 1600 * P := Nat.mul_pos (show 0 < 1600 by decide) hPpos
        exact Nat.le_mul_of_pos_left (P ^ 3 * B ^ 6) h1600
      exact hcube.trans (hcmp.trans hNsq)
    · rw [hH_edgeCard, hD_size]
      have hNhalf : N / 2 = m * t + 2 * q :=
        Nat.mul_div_cancel_left (m * t + 2 * q) (show 0 < 2 by decide)
      rw [hNhalf]
      change m * (e + t) + (m * C.size + (6 * q + 6 * (m * t) + 3) + (m + 2 * q - 1) + 1) ≤
        (m * e + 6 * q + 6 * (m * t) + 3) + (m * t + 2 * q) + m * (C.size + 1)
      have hsub1 : m + 2 * q - 1 + 1 = m + 2 * q :=
        Nat.sub_add_cancel (le_trans hm1 (Nat.le_add_right m (2 * q)))
      rw [Nat.add_assoc (m * C.size + (6 * q + 6 * (m * t) + 3)), hsub1]
      exact le_of_eq (by ring)

end PEqualNP.Outside.L_meta_18603

theorem PEqualNP.Outside.L_meta_18603 : ∀ (x1 : ℕ) (x2 : SimpleGraph (Fin x1)) [DecidableRel x2.Adj] (x4 : PEqualNP.CircuitLowerBounds.Circuit), x2.IsBipartite → ¬x2.IsAcyclic → PEqualNP.TopForm.NoFourCycle x2 → PEqualNP.TopForm.IsLeastAO x2 x4 → ∃ (x9 : ℕ) (x10 : ℕ) (x11 : SimpleGraph (Fin x10)) (_ : DecidableRel x11.Adj) (x13 : PEqualNP.CircuitLowerBounds.Circuit), x10 < x9 ^ (2 : ℕ) ∧ x11.IsBipartite ∧ PEqualNP.TopForm.NoFourCycle x11 ∧ (∀ (x14 : Finset (Fin x10)), x14.card ≤ (2 : ℕ) → (SimpleGraph.induce (↑x14)ᶜ x11).Connected) ∧ (∃ (x14 : x11.Subgraph), x14.IsPerfectMatching) ∧ ((2 : ℕ) * x11.edgeFinset.card - (3 : ℕ) * x10) ^ (3 : ℕ) ≤ x10 ^ (2 : ℕ) ∧ PEqualNP.TopForm.IsAO2 x10 x13 ∧ PEqualNP.MetaComplexity.circuitFun x10 x13 = PEqualNP.MetaComplexity.NestedCover.graphFun x11 ∅ ∧ x9 * (x2.edgeFinset.card + x2.vertexCoverNum.toNat) + (x13.size + (1 : ℕ)) ≤ x11.edgeFinset.card + x10 / (2 : ℕ) + x9 * (x4.size + (1 : ℕ)) :=
  PEqualNP.Outside.L_meta_18603.main_proof

namespace Test18601
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm
abbrev Posted : Prop := ∀ (x1 : ℕ) (x2 : SimpleGraph (Fin x1)) [x3 : DecidableRel x2.Adj] (x4 : PEqualNP.CircuitLowerBounds.Circuit), x2.IsBipartite → PEqualNP.TopForm.NoFourCycle x2 → (∀ (x7 : Finset (Fin x1)), x7.card ≤ (2 : ℕ) → (SimpleGraph.induce (↑x7)ᶜ x2).Connected) → (∃ (x8 : x2.Subgraph), x8.IsPerfectMatching) → ((2 : ℕ) * x2.edgeFinset.card - (3 : ℕ) * x1) ^ (3 : ℕ) ≤ x1 ^ (2 : ℕ) → PEqualNP.TopForm.IsAO2 x1 x4 → PEqualNP.MetaComplexity.circuitFun x1 x4 = PEqualNP.MetaComplexity.NestedCover.graphFun x2 ∅ → x2.edgeFinset.card + x1 / (2 : ℕ) ≤ x4.size + (1 : ℕ) + x1.sqrt

def Global : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Circuit),
  G.IsBipartite → NoFourCycle G → IsAO2 n C → circuitFun n C=graphFun G ∅ →
    G.edgeFinset.card+G.vertexCoverNum.toNat≤C.size+1

theorem paidScale (e t c m N bigEdges bigCost : ℕ) (scale : N < m ^ 2)
    (approximate : bigEdges+N/2 ≤ bigCost+1+N.sqrt)
    (copied : m*(e+t)+(bigCost+1) ≤ bigEdges+N/2+m*(c+1)) :
    e+t≤c+1 := by
  have hsmall : N.sqrt < m := Nat.sqrt_lt.mpr (by simpa [pow_two] using scale)
  by_contra! missing
  have h := Nat.mul_le_mul_left m (show c+1+1≤e+t by omega)
  rw [Nat.mul_add m (c+1) 1,Nat.mul_one] at h
  omega

theorem cyclic (post : Posted) {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (C : Circuit) (bp : G.IsBipartite) (cy : ¬G.IsAcyclic) (four : NoFourCycle G)
    (least : IsLeastAO G C) : G.edgeFinset.card+G.vertexCoverNum.toNat≤C.size+1 := by
  obtain ⟨m,N,H,hd,D,hscale,hb,hc,hconn,hmat,hsparse,ha,hf,hcost⟩ :=
    PEqualNP.Outside.L_meta_18603 n G C bp cy four least
  letI : DecidableRel H.Adj := hd
  exact paidScale _ _ _ _ _ _ _ hscale (post N H D hb hc hconn hmat hsparse ha hf) hcost

theorem leastBelow {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {C : Circuit} (hm : IsAO2 n C) (hf : circuitFun n C=graphFun G ∅) :
    ∃ D, IsLeastAO G D ∧ D.size≤C.size := by
  classical
  let P (k : ℕ) := ∃ D : Circuit, IsAO2 n D ∧ circuitFun n D=graphFun G ∅ ∧ D.size=k
  have has : ∃k, P k := ⟨C.size,C,hm,hf,rfl⟩
  obtain ⟨D,hd,he,eq⟩ := Nat.find_spec has
  refine ⟨D,⟨hd,he,?_⟩,?_⟩
  · intro D' hd' he'
    rw [eq]
    exact Nat.find_min' has ⟨D',hd',he',rfl⟩
  · rw [eq]
    exact Nat.find_min' has ⟨C,hm,hf,rfl⟩

theorem minimumCover {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ S : Finset (Fin n), (∀ a b, G.Adj a b → a∈S ∨ b∈S) ∧ S.card=G.vertexCoverNum.toNat ∧
       ∀ T : Finset (Fin n), (∀ a b, G.Adj a b → a∈T ∨ b∈T) → S.card≤T.card := by
  classical
  obtain ⟨Sset,hSenc,hScov⟩ := G.vertexCoverNum_exists
  let S : Finset (Fin n) := Sset.toFinset
  refine ⟨S,?_,?_,?_⟩
  · intro a b hab
    simpa [S] using hScov hab
  · have h1 : Sset.encard = (S.card : ℕ∞) := by
      simpa [S] using Set.encard_eq_coe_toFinset_card Sset
    rw [←hSenc,h1];rfl
  · intro T hT
    have hc : G.IsVertexCover (T : Set (Fin n)) := fun a b hab => by simpa using hT a b hab
    have le := hc.vertexCoverNum_le
    rw [←hSenc,Set.encard_eq_coe_toFinset_card Sset,Set.encard_coe_eq_coe_finsetCard] at le
    exact_mod_cast le

theorem matchingCover {n : ℕ} (G : SimpleGraph (Fin n)) (M : G.Subgraph)
    (mat : M.IsPerfectMatching) (S : Finset (Fin n)) (hc : ∀a b,G.Adj a b → a∈S ∨ b∈S) :
    n≤2*S.card := by
  classical
  have unique := SimpleGraph.Subgraph.isPerfectMatching_iff.mp mat
  let mate (i : Fin n) := Classical.choose (unique i)
  have spec (i : Fin n) : M.Adj i (mate i) := (Classical.choose_spec (unique i)).1
  have inv (i : Fin n) : mate (mate i)=i :=
    ((Classical.choose_spec (unique (mate i))).2 i (M.adj_symm (spec i))).symm
  have sub : Sᶜ ⊆ S.image mate := by
    intro i hi
    have ni := Finset.mem_compl.mp hi
    have yes := (hc i (mate i) (M.adj_sub (spec i))).resolve_left ni
    exact Finset.mem_image.mpr ⟨mate i,yes,inv i⟩
  have le := (Finset.card_le_card sub).trans (Finset.card_image_le)
  have ct := Finset.card_compl_add_card S
  simp only [Fintype.card_fin] at ct
  omega

theorem equivalence : Posted ↔ Global := by
  constructor
  · intro post n G inst C bp four hm hf
    by_cases tree : G.IsAcyclic
    · obtain ⟨S,_,hs,hmin⟩ := minimumCover G
      have mono : Monotone2 C := by
        intro gate hg
        exact ⟨by simpa using hm.1 gate hg,(hm.2.2 gate hg).le⟩
      have run (x : Fin n → Bool) : C.eval (List.ofFn x)=true ↔
          ∃ u v, G.Adj u v ∧ x u=true ∧ x v=true := by
        change circuitFun n C x=true ↔ _
        rw [hf]
        simp [graphFun]
      have lower := PEqualNP.Outside.L_meta_3525 n S.card G C tree hmin mono run
      rw [←SimpleGraph.coe_edgeFinset,Set.ncard_coe_finset,hs] at lower
      exact lower
    · obtain ⟨D,least,below⟩ := leastBelow hm hf
      have paid := cyclic post G D bp tree four least
      omega
  · intro glob n G inst C bp four _ perfect _ hm hf
    obtain ⟨M,mat⟩ := perfect
    obtain ⟨S,cov,hs,_⟩ := minimumCover G
    have count := matchingCover G M mat S cov
    have pay := glob n G C bp four hm hf
    rw [←hs] at pay
    omega
end Test18601

namespace PEqualNP.Outside.L_meta_8935.Robust
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm
theorem approximation : PEqualNP.Outside.L_meta_8935.Posted ↔ Test18601.Posted := by
  classical
  constructor
  · intro post
    apply Test18601.equivalence.mpr
    intro n G inst C bp four hm hf
    obtain ⟨S,cov,hs,hmin⟩ := Test18601.minimumCover G
    have mono : Monotone2 C := by
      intro g hg
      exact ⟨by simpa using hm.1 g hg,(hm.2.2 g hg).le⟩
    by_cases tree : G.IsAcyclic
    · have run (x : Fin n → Bool) : C.eval (List.ofFn x)=true ↔
          ∃ u v, G.Adj u v ∧ x u=true ∧ x v=true := by
        change circuitFun n C x=true ↔ _
        rw [hf];simp [graphFun]
      have l := PEqualNP.Outside.L_meta_3525 n S.card G C tree hmin mono run
      rw [←SimpleGraph.coe_edgeFinset,Set.ncard_coe_finset,hs] at l
      exact l
    · by_cases has : G.edgeFinset.Nonempty
      · obtain ⟨T,cover,pay⟩ := PEqualNP.Outside.L_meta_8935.exactEquivalence.mp post n G C bp tree four has mono hf
        have lo := hmin T (fun a b h => cover h)
        omega
      · have nil : G.edgeFinset=∅ := Finset.not_nonempty_iff_eq_empty.mp has
        have lo := hmin ∅ (fun a b h => (has ⟨s(a,b),SimpleGraph.mem_edgeFinset.mpr h⟩).elim)
        rw [nil, ←hs]
        simpa using (Nat.le_trans lo (show (∅ : Finset (Fin n)).card ≤ C.size+1 by simp))
  · intro post n G inst C bp cy four least _ _
    have pay := Test18601.cyclic post G C bp cy four least
    obtain ⟨S,cov,hs,_⟩ := Test18601.minimumCover G
    exact ⟨S,fun {_ _} h => cov _ _ h,by omega⟩
end PEqualNP.Outside.L_meta_8935.Robust
