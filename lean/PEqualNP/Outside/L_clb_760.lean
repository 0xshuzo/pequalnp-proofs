import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_760

open PEqualNP.CircuitLowerBounds

theorem fold_snoc {α β : Type} (f : List α → β → α) : ∀ (gs : List β) (init : List α),
    (gs.foldl (fun w g => w ++ [f w g]) init).length = init.length + gs.length ∧
    (gs.foldl (fun w g => w ++ [f w g]) init).take init.length = init ∧
    ∀ j (h : j < gs.length), (gs.foldl (fun w g => w ++ [f w g]) init)[init.length + j]? =
      some (f ((gs.foldl (fun w g => w ++ [f w g]) init).take (init.length + j)) gs[j]) := by
  intro gs
  induction gs with
  | nil => intro init; simp
  | cons g gs ih =>
    intro init
    obtain ⟨h1, h2, h3⟩ := ih (init ++ [f init g])
    simp only [List.foldl_cons]
    simp only [List.length_append, List.length_singleton] at h1 h2 h3
    have ht : (List.foldl (fun w g => w ++ [f w g]) (init ++ [f init g]) gs).take init.length
        = init := by
      have := congrArg (List.take init.length) h2
      rw [List.take_take] at this
      simpa using this
    refine ⟨?_, ht, ?_⟩
    · rw [h1]; simp; omega
    · intro j hj
      cases j with
      | zero =>
        have := congrArg (fun l => l[init.length]?) h2
        simp only [List.getElem?_take] at this
        simp only [Nat.add_zero, ht, List.getElem_cons_zero]
        rw [if_pos (by omega)] at this
        simpa using this
      | succ j =>
        have := h3 j (by simp at hj; omega)
        rw [show init.length + (j + 1) = init.length + 1 + j by omega, this]
        simp

theorem take_getD {α : Type} (L : List α) (k i : ℕ) (d : α) :
    (L.take k).getD i d = if i < k then L.getD i d else d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take]
  split_ifs <;> simp

theorem wires_spec (C : Circuit) (y : List Bool) :
    (C.wires y).length = y.length + C.gates.length ∧
    (∀ i, i < y.length → (C.wires y).getD i false = y.getD i false) ∧
    ∀ j (hj : j < C.gates.length), (C.wires y).getD (y.length + j) false =
      C.gates[j].op.eval (C.gates[j].inputs.map fun i =>
        if i < y.length + j then (C.wires y).getD i false else false) := by
  obtain ⟨h1, h2, h3⟩ := fold_snoc (fun w (g : Gate) => g.op.eval
    (g.inputs.map fun i => w.getD i false)) C.gates y
  refine ⟨h1, ?_, ?_⟩
  · intro i hi
    have : (C.wires y).getD i false = ((C.wires y).take y.length).getD i false := by
      rw [take_getD, if_pos hi]
    rw [this]
    exact congrArg (fun l => l.getD i false) h2
  · intro j hj
    have := h3 j hj
    rw [List.getD_eq_getElem?_getD]
    unfold Circuit.wires
    rw [this]
    simp only [Option.getD_some]
    congr 2
    funext i
    rw [take_getD]

theorem depths_spec (C : Circuit) (n : ℕ) :
    (C.depths n).length = n + C.gates.length ∧
    (∀ i, i < n → (C.depths n).getD i 0 = 0) ∧
    ∀ j (hj : j < C.gates.length), (C.depths n).getD (n + j) 0 =
      (C.gates[j].inputs.map fun i =>
        if i < n + j then (C.depths n).getD i 0 else 0).foldr max 0 + 1 := by
  obtain ⟨h1, h2, h3⟩ := fold_snoc (fun d (g : Gate) =>
    (g.inputs.map fun i => d.getD i 0).foldr max 0 + 1) C.gates (List.replicate n 0)
  simp only [List.length_replicate] at h1 h2 h3
  refine ⟨h1, ?_, ?_⟩
  · intro i hi
    have : (C.depths n).getD i 0 = ((C.depths n).take n).getD i 0 := by
      rw [take_getD, if_pos hi]
    rw [this]
    have h2' := congrArg (fun l => l.getD i 0) h2
    unfold Circuit.depths
    rw [h2']
    simp [List.getD_eq_getElem?_getD, List.getElem?_replicate, hi]
  · intro j hj
    have := h3 j hj
    rw [List.getD_eq_getElem?_getD]
    unfold Circuit.depths
    rw [this]
    simp only [Option.getD_some]
    congr 2
    apply List.map_congr_left
    intro i _
    rw [take_getD]

def yy (m : ℕ) (x : Fin m → Bool) : List Bool := List.ofFn x ++ (List.ofFn x).map (fun b => !b)

def V (C : Circuit) {m : ℕ} (x : Fin m → Bool) (i : ℕ) : Bool := (C.wires (yy m x)).getD i false

def Dp (C : Circuit) (m i : ℕ) : ℕ := (C.depths (2 * m)).getD i 0

def rd (C : Circuit) {m : ℕ} (x : Fin m → Bool) (j i : ℕ) : Bool :=
  if i < 2 * m + j then V C x i else false

def rdD (C : Circuit) (m j i : ℕ) : ℕ := if i < 2 * m + j then Dp C m i else 0

def E {m : ℕ} (k : Fin m) : Fin m → Bool := fun i => decide (i = k)

def P {m : ℕ} (a b : Fin m) : Fin m → Bool := fun i => decide (i = a ∨ i = b)

def Lit {m : ℕ} (f : (Fin m → Bool) → Bool) : Prop :=
  (∀ x, f x = false) ∨ (∃ a, ∀ x, f x = x a) ∨ (∃ a, ∀ x, f x = !x a)

def Sup {m : ℕ} (f : (Fin m → Bool) → Bool) : Prop := ∀ a b : Fin m, a ≠ b → f (P a b) = true

theorem yy_length (m : ℕ) (x : Fin m → Bool) : (yy m x).length = 2 * m := by
  simp [yy]; omega

theorem V_gate (C : Circuit) {m : ℕ} (x : Fin m → Bool) (j : ℕ) (hj : j < C.gates.length) :
    V C x (2 * m + j) = C.gates[j].op.eval (C.gates[j].inputs.map (rd C x j)) := by
  have := (wires_spec C (yy m x)).2.2 j hj
  rw [yy_length] at this
  exact this

theorem Dp_gate (C : Circuit) (m j : ℕ) (hj : j < C.gates.length) :
    Dp C m (2 * m + j) = (C.gates[j].inputs.map (rdD C m j)).foldr max 0 + 1 :=
  (depths_spec C (2 * m)).2.2 j hj

theorem Dp_lo (C : Circuit) (m i : ℕ) (hi : i < 2 * m) : Dp C m i = 0 :=
  (depths_spec C (2 * m)).2.1 i hi

theorem Dp_hi (C : Circuit) (m i : ℕ) (hi : 2 * m + C.gates.length ≤ i) : Dp C m i = 0 := by
  unfold Dp
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]
  · rfl
  · rw [(depths_spec C (2 * m)).1]; exact hi

theorem V_hi (C : Circuit) {m : ℕ} (x : Fin m → Bool) (i : ℕ)
    (hi : 2 * m + C.gates.length ≤ i) : V C x i = false := by
  unfold V
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]
  · rfl
  · rw [(wires_spec C (yy m x)).1, yy_length]; exact hi

theorem V_lo (C : Circuit) {m : ℕ} (x : Fin m → Bool) (i : ℕ) (hi : i < m) :
    V C x i = x ⟨i, hi⟩ := by
  unfold V
  rw [(wires_spec C (yy m x)).2.1 i (by rw [yy_length]; omega)]
  simp [yy, List.getD_eq_getElem?_getD, List.getElem?_append_left, hi]

theorem V_mid (C : Circuit) {m : ℕ} (x : Fin m → Bool) (i : ℕ) (h1 : m ≤ i) (h2 : i < 2 * m) :
    V C x i = !x ⟨i - m, by omega⟩ := by
  unfold V
  rw [(wires_spec C (yy m x)).2.1 i (by rw [yy_length]; omega)]
  simp [yy, List.getD_eq_getElem?_getD, List.getElem?_append_right, h1]
  rw [dif_pos (by omega)]; rfl

theorem le_foldr_max (l : List ℕ) (a : ℕ) (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with h | h
    · subst h; exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

theorem rd_lit (C : Circuit) (m j i : ℕ) (h : rdD C m j i = 0) :
    Lit (fun x : Fin m → Bool => rd C x j i) := by
  unfold rdD at h
  unfold rd
  by_cases hij : i < 2 * m + j
  · rw [if_pos hij] at h
    simp only [hij, if_true]
    by_cases hlo : i < m
    · exact Or.inr (Or.inl ⟨⟨i, hlo⟩, fun x => V_lo C x i hlo⟩)
    by_cases hmid : i < 2 * m
    · exact Or.inr (Or.inr ⟨⟨i - m, by omega⟩, fun x => V_mid C x i (by omega) hmid⟩)
    by_cases hbig : 2 * m + C.gates.length ≤ i
    · exact Or.inl (fun x => V_hi C x i hbig)
    exfalso
    have := Dp_gate C m (i - 2 * m) (by omega)
    rw [show 2 * m + (i - 2 * m) = i by omega] at this
    omega
  · simp only [hij, if_false]
    exact Or.inl (fun _ => rfl)

theorem rd_gate (C : Circuit) (m j i : ℕ) (h : rdD C m j i ≠ 0) :
    ∃ j', j' < j ∧ j' < C.gates.length ∧ i = 2 * m + j' ∧
      (∀ x : Fin m → Bool, rd C x j i = V C x (2 * m + j')) ∧ rdD C m j i = Dp C m (2 * m + j') := by
  unfold rdD at h
  by_cases hij : i < 2 * m + j
  · rw [if_pos hij] at h
    have h2 : 2 * m ≤ i := by
      by_contra hc; exact h (Dp_lo C m i (by omega))
    have h3 : i < 2 * m + C.gates.length := by
      by_contra hc; exact h (Dp_hi C m i (by omega))
    refine ⟨i - 2 * m, by omega, by omega, by omega, ?_, ?_⟩
    · intro x; unfold rd; rw [if_pos hij, show 2 * m + (i - 2 * m) = i by omega]
    · unfold rdD; rw [if_pos hij, show 2 * m + (i - 2 * m) = i by omega]
  · rw [if_neg hij] at h; exact absurd rfl h

theorem three {m : ℕ} (hm : 3 ≤ m) (a : Fin m) : ∃ b c : Fin m, b ≠ c ∧ b ≠ a ∧ c ≠ a := by
  by_cases h0 : a.val = 0
  · exact ⟨⟨1, by omega⟩, ⟨2, by omega⟩, by simp [Fin.ext_iff], by simp [Fin.ext_iff]; omega,
      by simp [Fin.ext_iff]; omega⟩
  by_cases h1 : a.val = 1
  · exact ⟨⟨0, by omega⟩, ⟨2, by omega⟩, by simp [Fin.ext_iff], by simp [Fin.ext_iff]; omega,
      by simp [Fin.ext_iff]; omega⟩
  · exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff], by simp [Fin.ext_iff]; omega,
      by simp [Fin.ext_iff]; omega⟩

theorem lit_not_sup {m : ℕ} (hm : 3 ≤ m) (f : (Fin m → Bool) → Bool) (hl : Lit f) : ¬ Sup f := by
  intro hs
  rcases hl with h | ⟨a, h⟩ | ⟨a, h⟩
  · have := hs ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff])
    rw [h] at this; exact Bool.false_ne_true this
  · obtain ⟨b, c, hbc, hba, hca⟩ := three hm a
    have := hs b c hbc
    rw [h] at this
    simp [P] at this
    rcases this with h' | h'
    · exact hba h'.symm
    · exact hca h'.symm
  · obtain ⟨b, c, hbc, hba, hca⟩ := three hm a
    have := hs a b hba.symm
    rw [h] at this
    simp [P] at this

theorem lit_pair {m : ℕ} (f : (Fin m → Bool) → Bool) (hl : Lit f) (a b : Fin m) (hab : a ≠ b)
    (h1 : f (E a) = false) (h2 : f (P a b) = true) : ∀ x, f x = x b := by
  rcases hl with h | ⟨c, h⟩ | ⟨c, h⟩
  · rw [h] at h2; exact absurd h2 (by simp)
  · rw [h] at h1 h2
    simp [E] at h1
    simp [P] at h2
    rcases h2 with h2 | h2
    · exact absurd h2 h1
    · subst h2; exact h
  · rw [h] at h1 h2
    simp [E] at h1
    simp [P] at h2
    exact absurd h1 h2.1

theorem and_child (C : Circuit) {m : ℕ} (hm : 3 ≤ m) (k : Fin m) (j : ℕ) (hj : j < C.gates.length)
    (hop : C.gates[j].op = GateOp.and) (hs : Sup (fun x : Fin m → Bool => V C x (2 * m + j)))
    (hk : V C (E k) (2 * m + j) = false) :
    ∃ j', ∃ hj' : j' < C.gates.length, Dp C m (2 * m + j') + 1 ≤ Dp C m (2 * m + j) ∧
      Sup (fun x : Fin m → Bool => V C x (2 * m + j')) ∧ V C (E k) (2 * m + j') = false := by
  have hV : ∀ x : Fin m → Bool, V C x (2 * m + j) = true ↔
      ∀ i ∈ C.gates[j].inputs, rd C x j i = true := by
    intro x
    rw [V_gate C x j hj, hop]
    simp [GateOp.eval, List.all_eq_true]
  have hk' : ¬ V C (E k) (2 * m + j) = true := by rw [hk]; simp
  rw [hV] at hk'
  push_neg at hk'
  obtain ⟨i, hi, hik⟩ := hk'
  have hsi : Sup (fun x : Fin m → Bool => rd C x j i) := by
    intro a b hab
    exact (hV (P a b)).mp (hs a b hab) i hi
  have hD : rdD C m j i + 1 ≤ Dp C m (2 * m + j) := by
    rw [Dp_gate C m j hj]
    have := le_foldr_max _ _ (List.mem_map_of_mem (f := rdD C m j) hi)
    omega
  by_cases h0 : rdD C m j i = 0
  · exact absurd hsi (lit_not_sup hm _ (rd_lit C m j i h0))
  obtain ⟨j', -, hj', rfl, hrd, hdd⟩ := rd_gate C m j i h0
  refine ⟨j', hj', by rw [← hdd]; exact hD, ?_, ?_⟩
  · intro a b hab; show V C (P a b) (2 * m + j') = true; rw [← hrd]; exact hsi a b hab
  · rw [← hrd]; simpa using hik

theorem descend (C : Circuit) {m : ℕ} (hm : 3 ≤ m)
    (hops : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or) (k : Fin m) :
    ∀ d j (hj : j < C.gates.length), C.gates[j].op = GateOp.and → Dp C m (2 * m + j) ≤ d + 1 →
      Sup (fun x : Fin m → Bool => V C x (2 * m + j)) → V C (E k) (2 * m + j) = false →
      ∃ j', ∃ hj' : j' < C.gates.length, C.gates[j'].op = GateOp.or ∧ Dp C m (2 * m + j') ≤ d ∧
        Sup (fun x : Fin m → Bool => V C x (2 * m + j')) ∧ V C (E k) (2 * m + j') = false := by
  intro d
  induction d with
  | zero =>
    intro j hj hop hd hs hk
    obtain ⟨j', hj', hd', -, -⟩ := and_child C hm k j hj hop hs hk
    have := Dp_gate C m j' hj'
    omega
  | succ d ih =>
    intro j hj hop hd hs hk
    obtain ⟨j', hj', hd', hs', hk'⟩ := and_child C hm k j hj hop hs hk
    rcases hops _ (List.getElem_mem hj') with h | h
    · obtain ⟨j'', hj'', h1, h2, h3, h4⟩ := ih j' hj' h (by omega) hs' hk'
      exact ⟨j'', hj'', h1, by omega, h3, h4⟩
    · exact ⟨j', hj', h, by omega, hs', hk'⟩

theorem P_comm {m : ℕ} (a b : Fin m) : P a b = P b a := by
  funext i; simp [P, or_comm]

theorem pair (C : Circuit) {m : ℕ} (hm : 3 ≤ m)
    (hops : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or)
    (j : ℕ) (hj : j < C.gates.length) (hop : C.gates[j].op = GateOp.or)
    (hd : Dp C m (2 * m + j) ≤ 2) (hs : Sup (fun x : Fin m → Bool => V C x (2 * m + j)))
    (a b : Fin m) (hab : a ≠ b) (ha : V C (E a) (2 * m + j) = false)
    (hb : V C (E b) (2 * m + j) = false) :
    ∃ j', ∃ hj' : j' < C.gates.length, C.gates[j'].op = GateOp.and ∧
      V C (P a b) (2 * m + j') = true ∧
      ∀ x : Fin m → Bool, V C x (2 * m + j') = true → x a = true ∧ x b = true := by
  have hV : ∀ x : Fin m → Bool, V C x (2 * m + j) = true ↔
      ∃ i ∈ C.gates[j].inputs, rd C x j i = true := by
    intro x
    rw [V_gate C x j hj, hop]
    simp [GateOp.eval, List.any_eq_true]
  obtain ⟨i, hi, hip⟩ := (hV (P a b)).mp (hs a b hab)
  have hia : rd C (E a) j i = false := by
    by_contra hc
    have : V C (E a) (2 * m + j) = true := (hV _).mpr ⟨i, hi, by simpa using hc⟩
    rw [ha] at this; exact Bool.false_ne_true this
  have hib : rd C (E b) j i = false := by
    by_contra hc
    have : V C (E b) (2 * m + j) = true := (hV _).mpr ⟨i, hi, by simpa using hc⟩
    rw [hb] at this; exact Bool.false_ne_true this
  have hD : rdD C m j i + 1 ≤ Dp C m (2 * m + j) := by
    rw [Dp_gate C m j hj]
    have := le_foldr_max _ _ (List.mem_map_of_mem (f := rdD C m j) hi)
    omega
  by_cases h0 : rdD C m j i = 0
  · have := lit_pair _ (rd_lit C m j i h0) a b hab hia hip (E b)
    rw [hib] at this; simp [E] at this
  obtain ⟨j', -, hj', rfl, hrd, hdd⟩ := rd_gate C m j i h0
  rw [hrd] at hia hib hip

  have hlit : ∀ i' ∈ C.gates[j'].inputs, Lit (fun x : Fin m → Bool => rd C x j' i') := by
    intro i' hi'
    apply rd_lit
    have := Dp_gate C m j' hj'
    have := le_foldr_max _ _ (List.mem_map_of_mem (f := rdD C m j') hi')
    omega
  rcases hops _ (List.getElem_mem hj') with hop' | hop'
  · have hV' : ∀ x : Fin m → Bool, V C x (2 * m + j') = true ↔
        ∀ i ∈ C.gates[j'].inputs, rd C x j' i = true := by
      intro x
      rw [V_gate C x j' hj', hop']
      simp [GateOp.eval, List.all_eq_true]
    have key : ∀ (c e : Fin m), c ≠ e → V C (E c) (2 * m + j') = false →
        V C (P c e) (2 * m + j') = true → ∃ i' ∈ C.gates[j'].inputs, ∀ x, rd C x j' i' = x e := by
      intro c e hce hc hpe
      have hc' : ¬ V C (E c) (2 * m + j') = true := by rw [hc]; simp
      rw [hV'] at hc'
      push_neg at hc'
      obtain ⟨i', hi', hic⟩ := hc'
      refine ⟨i', hi', lit_pair _ (hlit i' hi') c e hce (by simpa using hic) ?_⟩
      exact (hV' _).mp hpe i' hi'
    obtain ⟨ib, hib', hfb⟩ := key a b hab hia hip
    obtain ⟨ia, hia', hfa⟩ := key b a hab.symm hib (by rw [← P_comm]; exact hip)
    refine ⟨j', hj', hop', hip, fun x hx => ?_⟩
    have h1 := (hV' x).mp hx ia hia'
    have h2 := (hV' x).mp hx ib hib'
    rw [hfa] at h1; rw [hfb] at h2
    exact ⟨h1, h2⟩
  · exfalso
    have hV' : ∀ x : Fin m → Bool, V C x (2 * m + j') = true ↔
        ∃ i ∈ C.gates[j'].inputs, rd C x j' i = true := by
      intro x
      rw [V_gate C x j' hj', hop']
      simp [GateOp.eval, List.any_eq_true]
    obtain ⟨i', hi', hip'⟩ := (hV' _).mp hip
    have hia' : rd C (E a) j' i' = false := by
      by_contra hc
      have : V C (E a) (2 * m + j') = true := (hV' _).mpr ⟨i', hi', by simpa using hc⟩
      rw [hia] at this; exact Bool.false_ne_true this
    have hib' : rd C (E b) j' i' = false := by
      by_contra hc
      have : V C (E b) (2 * m + j') = true := (hV' _).mpr ⟨i', hi', by simpa using hc⟩
      rw [hib] at this; exact Bool.false_ne_true this
    have := lit_pair _ (hlit i' hi') a b hab hia' hip' (E b)
    rw [hib'] at this; simp [E] at this

theorem gate_congr (gs : List Gate) (i i' : ℕ) (h : i < gs.length) (h' : i' < gs.length)
    (e : i = i') : gs[i] = gs[i'] := by subst e; rfl

theorem main_bound (m : ℕ) (C : Circuit) (hm : 3 ≤ m)
    (hops : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or)
    (hdep : C.depth (2 * m) ≤ 3) (hout : 2 * m ≤ C.output) (g : Gate)
    (hg : C.gates[C.output - 2 * m]? = some g) (hgop : g.op = GateOp.and)
    (hspec : ∀ x : List Bool, x.length = m →
      (C.eval (x ++ x.map (fun b => !b)) = true ↔ 2 ≤ x.count true)) :
    m + 1 ≤ C.size := by
  obtain ⟨jo, hjo⟩ : ∃ jo, jo = C.output - 2 * m := ⟨_, rfl⟩
  rw [← hjo] at hg
  have hjo_lt : jo < C.gates.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hg; exact absurd hg (by simp)
  have hgo : C.gates[jo] = g := by
    rw [List.getElem?_eq_getElem hjo_lt] at hg; exact Option.some.inj hg
  have hoeq : C.output = 2 * m + jo := by omega
  have hval : ∀ x : Fin m → Bool, V C x (2 * m + jo) = true ↔
      2 ≤ (Finset.univ.filter (fun i => x i = true)).card := by
    intro x
    rw [← hoeq]
    have := hspec (List.ofFn x) (by simp)
    rw [List.count_ofFn] at this
    exact this
  have cardE : ∀ k : Fin m, (Finset.univ.filter (fun i => E k i = true)).card = 1 := by
    intro k
    rw [show (Finset.univ.filter (fun i => E k i = true)) = {k} by ext i; simp [E]]
    simp
  have cardP : ∀ a b : Fin m, a ≠ b → (Finset.univ.filter (fun i => P a b i = true)).card = 2 := by
    intro a b hab
    rw [show (Finset.univ.filter (fun i => P a b i = true)) = {a, b} by ext i; simp [P]]
    exact Finset.card_pair hab
  have hoS : Sup (fun x : Fin m → Bool => V C x (2 * m + jo)) := by
    intro a b hab; show V C (P a b) (2 * m + jo) = true; rw [hval, cardP a b hab]
  have hoE : ∀ k : Fin m, V C (E k) (2 * m + jo) = false := by
    intro k
    have := hval (E k)
    rw [cardE] at this
    cases h : V C (E k) (2 * m + jo)
    · rfl
    · rw [h] at this; exact absurd (this.mp rfl) (by norm_num)
  have hDo : Dp C m (2 * m + jo) ≤ 2 + 1 := by
    have : Dp C m (2 * m + jo) = C.depth (2 * m) := by unfold Dp Circuit.depth; rw [hoeq]
    omega
  have hopo : C.gates[jo].op = GateOp.and := by rw [hgo]; exact hgop
  have hw : ∀ k : Fin m, ∃ j', ∃ hj' : j' < C.gates.length, C.gates[j'].op = GateOp.or ∧
      Dp C m (2 * m + j') ≤ 2 ∧ Sup (fun x : Fin m → Bool => V C x (2 * m + j')) ∧
      V C (E k) (2 * m + j') = false :=
    fun k => descend C hm hops k 2 jo hjo_lt hopo hDo hoS (hoE k)
  choose w hwl hwop hwd hws hwk using hw
  have hphi : ∀ k : Fin m, ∃ j : Fin C.gates.length, j.val ≠ jo ∧
      ((∃ a : Fin m, a < k ∧ C.gates[j].op = GateOp.and ∧
          V C (P a k) (2 * m + j) = true ∧
          ∀ x : Fin m → Bool, V C x (2 * m + j) = true → x a = true ∧ x k = true) ∨
        ((∀ a : Fin m, a < k → V C (E a) (2 * m + w k) = true) ∧ j.val = w k)) := by
    intro k
    by_cases hex : ∃ a : Fin m, a < k ∧ V C (E a) (2 * m + w k) = false
    · obtain ⟨a, hak, ha⟩ := hex
      obtain ⟨u, hu, huop, hup, hux⟩ := pair C hm hops (w k) (hwl k) (hwop k) (hwd k) (hws k)
        a k (ne_of_lt hak) ha (hwk k)
      refine ⟨⟨u, hu⟩, ?_, Or.inl ⟨a, hak, huop, hup, hux⟩⟩
      intro hueq
      simp only at hueq
      rw [hueq] at hux
      obtain ⟨b, c, hbc, hba, hca⟩ := three hm a
      have hak' : a ≠ k := ne_of_lt hak
      by_cases hbk : b = k
      · have := (hux (P a c) (hoS a c (Ne.symm hca))).2
        simp [P] at this
        rcases this with h | h
        · exact hak' h.symm
        · exact hbc (hbk.trans h)
      · have := (hux (P a b) (hoS a b (Ne.symm hba))).2
        simp [P] at this
        rcases this with h | h
        · exact hak' h.symm
        · exact hbk h.symm
    · push_neg at hex
      refine ⟨⟨w k, hwl k⟩, ?_, Or.inr ⟨fun a ha => ?_, rfl⟩⟩
      · intro heq
        have h1 := hwop k
        rw [gate_congr C.gates (w k) jo (hwl k) hjo_lt heq, hopo] at h1
        exact GateOp.noConfusion h1
      · cases h : V C (E a) (2 * m + w k)
        · exact absurd h (hex a ha)
        · rfl
  choose φ hφne hφ using hphi
  have hcard := Finset.card_le_card_of_injOn φ (s := Finset.univ)
    (t := Finset.univ.erase ⟨jo, hjo_lt⟩) ?_ ?_
  · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin] at hcard
    unfold Circuit.size
    omega
  · intro k _
    simp only [Finset.coe_erase, Finset.coe_univ, Set.mem_diff, Set.mem_univ,
      Set.mem_singleton_iff, true_and]
    intro h
    exact hφne k (by rw [h])
  · intro k _ k' _ heq
    have hv : (φ k).val = (φ k').val := by rw [heq]
    rcases hφ k with ⟨a, hak, hop, hup, hux⟩ | ⟨hlt, hwv⟩ <;>
      rcases hφ k' with ⟨a', hak', hop', hup', hux'⟩ | ⟨hlt', hwv'⟩
    · rw [hv] at hup hux
      have h1 := hux' (P a k) hup
      have h2 := hux (P a' k') hup'
      simp only [P, decide_eq_true_eq] at h1 h2
      rw [Fin.lt_def] at hak hak'
      simp only [Fin.ext_iff] at h1 h2 ⊢
      omega
    · exfalso
      have h1 := hwop k'
      have h2 : C.gates[(φ k).val].op = GateOp.and := hop
      rw [gate_congr C.gates (w k') (φ k) (hwl k') (φ k).isLt (by omega), h2] at h1
      exact GateOp.noConfusion h1
    · exfalso
      have h1 := hwop k
      have h2 : C.gates[(φ k').val].op = GateOp.and := hop'
      rw [gate_congr C.gates (w k) (φ k') (hwl k) (φ k').isLt (by omega), h2] at h1
      exact GateOp.noConfusion h1
    · have hww : w k = w k' := by omega
      rcases lt_trichotomy k k' with h | h | h
      · have := hlt' k h
        rw [← hww, hwk k] at this; exact absurd this (by simp)
      · exact h
      · have := hlt k' h
        rw [hww, hwk k'] at this; exact absurd this (by simp)

end PEqualNP.Outside.L_clb_760

theorem PEqualNP.Outside.L_clb_760 : ∀ (m : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), 3 ≤ m →
  (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
  C.depth (2 * m) ≤ 3 →
  (2 * m ≤ C.output ∧ ∃ g : PEqualNP.CircuitLowerBounds.Gate, C.gates[C.output - 2 * m]? = some g ∧ g.op = PEqualNP.CircuitLowerBounds.GateOp.and) →
  (∀ x : List Bool, x.length = m →
    (C.eval (x ++ x.map (fun b => !b)) = true ↔ 2 ≤ x.count true)) →
  m + 1 ≤ C.size := by
  intro m C hm hops hdep ⟨hout, g, hg, hgop⟩ hspec
  exact PEqualNP.Outside.L_clb_760.main_bound m C hm hops hdep hout g hg hgop hspec
