import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_761
open PEqualNP.CircuitLowerBounds

def stp (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem wires_eq (C : Circuit) (y : List Bool) : C.wires y = C.gates.foldl stp y := rfl

theorem foldl_stp_prefix (gs : List Gate) (w : List Bool) :
    ∃ r, gs.foldl stp w = w ++ r := by
  induction gs generalizing w with
  | nil => exact ⟨[], by simp⟩
  | cons g gs ih =>
    obtain ⟨r, hr⟩ := ih (stp w g)
    refine ⟨[g.op.eval (g.inputs.map fun i => w.getD i false)] ++ r, ?_⟩
    rw [List.foldl_cons, hr]; simp [stp]

theorem foldl_stp_length (gs : List Gate) (w : List Bool) :
    (gs.foldl stp w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih => simp [ih, stp]; omega

theorem getD_append_lt' (w r : List Bool) (i : ℕ) (h : i < w.length) :
    (w ++ r).getD i false = w.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem wire_gate (C : Circuit) (y : List Bool) (j : ℕ) (hj : j < C.gates.length) :
    (C.wires y).getD (y.length + j) false =
      C.gates[j].op.eval (C.gates[j].inputs.map fun i =>
        if i < y.length + j then (C.wires y).getD i false else false) := by
  rw [wires_eq]
  have hsplit : C.gates = C.gates.take j ++ (C.gates[j] :: C.gates.drop (j+1)) := by
    simp
  set w := (C.gates.take j).foldl stp y with hw
  have hwl : w.length = y.length + j := by
    rw [hw, foldl_stp_length]; simp; omega
  have key : C.gates.foldl stp y = (C.gates[j] :: C.gates.drop (j+1)).foldl stp w := by
    conv_lhs => rw [hsplit]
    rw [List.foldl_append]
  rw [key, List.foldl_cons]
  obtain ⟨r, hr⟩ := foldl_stp_prefix (C.gates.drop (j+1)) (stp w C.gates[j])
  rw [hr]
  simp only [stp, List.append_assoc]
  rw [← hwl]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _)]
  simp only [Nat.sub_self, List.cons_append, List.getElem?_cons_zero, Option.getD_some]
  congr 1
  apply List.map_congr_left
  intro i _
  split_ifs with hi
  · rw [getD_append_lt' _ _ _ hi]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl

theorem wire_input (C : Circuit) (y : List Bool) (i : ℕ) (hi : i < y.length) :
    (C.wires y).getD i false = y.getD i false := by
  rw [wires_eq]
  obtain ⟨r, hr⟩ := foldl_stp_prefix C.gates y
  rw [hr, getD_append_lt' _ _ _ hi]

def inp (x : List Bool) : List Bool := x ++ x.map (fun b => !b)

theorem inp_length (x : List Bool) : (inp x).length = 2 * x.length := by
  simp [inp]; omega

def val (C : Circuit) (x : List Bool) (i : ℕ) : Bool := (C.wires (inp x)).getD i false

def rd (C : Circuit) (N : ℕ) (x : List Bool) (j i : ℕ) : Bool :=
  if i < 2 * N + j then val C x i else false

theorem val_gate (C : Circuit) (N : ℕ) (x : List Bool) (hx : x.length = N) (j : ℕ)
    (hj : j < C.gates.length) :
    val C x (2 * N + j) = C.gates[j].op.eval (C.gates[j].inputs.map fun i => rd C N x j i) := by
  have := wire_gate C (inp x) j hj
  rw [inp_length, hx] at this
  exact this

theorem val_lit (C : Circuit) (N : ℕ) (x : List Bool) (hx : x.length = N) (i : ℕ)
    (hi : i < 2 * N) :
    val C x i = if i < N then x.getD i false else !(x.getD (i - N) false) := by
  unfold val
  rw [wire_input C (inp x) i (by rw [inp_length]; omega)]
  unfold inp
  split_ifs with h
  · rw [getD_append_lt' _ _ _ (by omega)]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
    rw [List.getElem?_map]
    rw [List.getD_eq_getElem?_getD]
    rw [hx]
    rcases h2 : x[i - N]? with _ | b
    · have : ¬ (i - N < x.length) := by
        intro hc; rw [List.getElem?_eq_getElem hc] at h2; cases h2
      omega
    · simp

theorem eval_and (l : List Bool) : GateOp.and.eval l = true ↔ ∀ b ∈ l, b = true := by
  simp [GateOp.eval]

theorem eval_or (l : List Bool) : GateOp.or.eval l = true ↔ ∃ b ∈ l, b = true := by
  simp [GateOp.eval]

section Sem
variable (C : Circuit) (N : ℕ)

def G (x : List Bool) (j : ℕ) : Bool := val C x (2 * N + j)

def NC (D : List Bool → Prop) (j : ℕ) : Prop := ∃ x y, D x ∧ D y ∧ G C N x j ≠ G C N y j

def WC (D : List Bool → Prop) (i : ℕ) : Prop := ∀ x y, D x → D y → val C x i = val C y i

open Classical in
noncomputable def cnt (D : List Bool → Prop) : ℕ :=
  ((Finset.range C.gates.length).filter (fun j => NC C N D j)).card

theorem gate_and (hAO : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or)
    (x : List Bool) (hx : x.length = N) (j : ℕ) (hj : j < C.gates.length)
    (hop : C.gates[j].op = GateOp.and) :
    G C N x j = true ↔ ∀ i ∈ C.gates[j].inputs, rd C N x j i = true := by
  unfold G; rw [val_gate C N x hx j hj, hop, eval_and]; simp

theorem gate_or (x : List Bool) (hx : x.length = N) (j : ℕ) (hj : j < C.gates.length)
    (hop : C.gates[j].op = GateOp.or) :
    G C N x j = true ↔ ∃ i ∈ C.gates[j].inputs, rd C N x j i = true := by
  unfold G; rw [val_gate C N x hx j hj, hop, eval_or]; simp

theorem gate_const (D : List Bool → Prop) (hD : ∀ x, D x → x.length = N) (j : ℕ)
    (hj : j < C.gates.length)
    (h : ∀ i ∈ C.gates[j].inputs, ∀ x y, D x → D y → rd C N x j i = rd C N y j i) :
    ¬ NC C N D j := by
  rintro ⟨x, y, hx, hy, hne⟩
  apply hne
  unfold G
  rw [val_gate C N x (hD x hx) j hj, val_gate C N y (hD y hy) j hj]
  congr 1
  apply List.map_congr_left
  intro i hi
  exact h i hi x y hx hy

theorem rd_gate (x : List Bool) (j u : ℕ) (hu : u < j) : rd C N x j (2 * N + u) = G C N x u := by
  unfold rd G; rw [if_pos (by omega)]

theorem rd_lit (x : List Bool) (j i : ℕ) (hi : i < 2 * N) : rd C N x j i = val C x i := by
  unfold rd; rw [if_pos (by omega)]

theorem rd_high (x : List Bool) (j i : ℕ) (hi : ¬ i < 2 * N + j) : rd C N x j i = false := by
  unfold rd; rw [if_neg hi]

theorem read_const (D : List Bool → Prop) (j i : ℕ)
    (hlit : i < 2 * N → WC C D i)
    (hgate : ∀ u, i = 2 * N + u → u < j → ¬ NC C N D u) :
    ∀ x y, D x → D y → rd C N x j i = rd C N y j i := by
  intro x y hx hy
  by_cases h1 : i < 2 * N
  · rw [rd_lit C N x j i h1, rd_lit C N y j i h1]; exact hlit h1 x y hx hy
  by_cases h2 : i < 2 * N + j
  · obtain ⟨u, rfl⟩ : ∃ u, i = 2 * N + u := ⟨i - 2 * N, by omega⟩
    have hu : u < j := by omega
    rw [rd_gate C N x j u hu, rd_gate C N y j u hu]
    have := hgate u rfl hu
    by_contra hne
    exact this ⟨x, y, hx, hy, hne⟩
  · rw [rd_high C N x j i h2, rd_high C N y j i h2]

theorem cnt_step (D D' : List Bool → Prop) (hsub : ∀ x, D' x → D x) (j : ℕ)
    (hj : j < C.gates.length) (h1 : NC C N D j) (h2 : ¬ NC C N D' j) :
    cnt C N D' + 1 ≤ cnt C N D := by
  classical
  unfold cnt
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨j, ?_, ?_⟩
    · simp [hj, h1]
    · simp [h2]
  · intro u
    simp only [Finset.mem_filter, Finset.mem_range]
    rintro ⟨hu, x, y, hx, hy, hne⟩
    exact ⟨hu, x, y, hsub x hx, hsub y hy, hne⟩

theorem min_nc (D : List Bool → Prop) (hD : ∀ x, D x → x.length = N)
    (hex : ∃ j, j < C.gates.length ∧ NC C N D j) :
    ∃ j, ∃ hj : j < C.gates.length, NC C N D j ∧ (∀ u < j, ¬ NC C N D u) ∧
      ∃ i ∈ C.gates[j].inputs, i < 2 * N ∧ ¬ WC C D i := by
  classical
  let j := Nat.find hex
  have hjs := Nat.find_spec hex
  have hmin : ∀ u < j, ¬ NC C N D u := by
    intro u hu hnc
    have := Nat.find_min hex hu
    exact this ⟨by have := hjs.1; omega, hnc⟩
  refine ⟨j, hjs.1, hjs.2, hmin, ?_⟩
  by_contra hno
  push_neg at hno
  apply gate_const C N D hD j hjs.1 _ hjs.2
  intro i hi
  apply read_const C N D j i
  · intro h; exact hno i hi h
  · intro u _ hu; exact hmin u hu

end Sem

section Blocks
variable (N : ℕ) (P Q : ℕ → ℕ)

def InD (bg : ℕ → Bool) (V : Finset ℕ) (x : List Bool) : Prop :=
  x.length = N ∧ ∀ i < N, (∀ v ∈ V, i ≠ P v ∧ i ≠ Q v) → x.getD i false = bg i

def mk (σ : ℕ → Bool) : List Bool := (List.range N).map σ

theorem mk_length (σ : ℕ → Bool) : (mk N σ).length = N := by simp [mk]

theorem mk_getD (σ : ℕ → Bool) (i : ℕ) (hi : i < N) : (mk N σ).getD i false = σ i := by
  simp [mk, List.getD_eq_getElem?_getD, hi]

def HB (V : Finset ℕ) : Prop :=
  (∀ v ∈ V, P v < N ∧ Q v < N) ∧ (∀ v ∈ V, ∀ w ∈ V, P v ≠ Q w) ∧
  (∀ v ∈ V, ∀ w ∈ V, P v = P w → v = w) ∧ (∀ v ∈ V, ∀ w ∈ V, Q v = Q w → v = w)

def HF (C : Circuit) (bg : ℕ → Bool) (V : Finset ℕ) : Prop :=
  ∀ x, InD N P Q bg V x →
    (val C x C.output = true ↔ ∃ v ∈ V, x.getD (P v) false = true ∧ x.getD (Q v) false = true)

theorem lit_block (C : Circuit) (bg : ℕ → Bool) (V : Finset ℕ) (i : ℕ) (hi : i < 2 * N)
    (hnc : ¬ WC C (InD N P Q bg V) i) :
    ∃ v ∈ V, (if i < N then i else i - N) = P v ∨ (if i < N then i else i - N) = Q v := by
  by_contra hno
  push_neg at hno
  apply hnc
  intro x y hx hy
  rw [val_lit C N x hx.1 i hi, val_lit C N y hy.1 i hi]
  split_ifs with h
  · rw [if_pos h] at hno
    rw [hx.2 i h (fun v hv => hno v hv), hy.2 i h (fun v hv => hno v hv)]
  · rw [if_neg h] at hno
    rw [hx.2 (i - N) (by omega) (fun v hv => hno v hv), hy.2 (i - N) (by omega) (fun v hv => hno v hv)]

theorem step (C : Circuit) (jT : ℕ) (hjT : jT < C.gates.length) (hout : C.output = 2 * N + jT)
    (hAO : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or) (t : ℕ)
    (IH : ∀ bg V, V.card = t + 2 → HB N P Q V → HF N P Q C bg V →
      t + 4 ≤ cnt C N (InD N P Q bg V)) :
    ∀ bg V, V.card = t + 3 → HB N P Q V → HF N P Q C bg V →
      t + 5 ≤ cnt C N (InD N P Q bg V) := by
  classical
  intro bg V hcard hB hF
  have hD : ∀ x, InD N P Q bg V x → x.length = N := fun x hx => hx.1

  have hne : V.Nonempty := by rw [← Finset.card_pos]; omega
  obtain ⟨v0, hv0⟩ := hne
  let σ0 : ℕ → Bool := fun p => if ∃ v ∈ V, p = P v ∨ p = Q v then false else bg p
  let σ1 : ℕ → Bool := fun p => if p = P v0 ∨ p = Q v0 then true else σ0 p
  have hx0 : InD N P Q bg V (mk N σ0) := by
    refine ⟨mk_length N σ0, fun i hi hnb => ?_⟩
    rw [mk_getD N σ0 i hi]
    simp only [σ0]
    rw [if_neg]
    rintro ⟨v, hv, h | h⟩
    · exact (hnb v hv).1 h
    · exact (hnb v hv).2 h
  have hx1 : InD N P Q bg V (mk N σ1) := by
    refine ⟨mk_length N σ1, fun i hi hnb => ?_⟩
    rw [mk_getD N σ1 i hi]
    simp only [σ1]
    rw [if_neg]
    · simp only [σ0]
      rw [if_neg]
      rintro ⟨v, hv, h | h⟩
      · exact (hnb v hv).1 h
      · exact (hnb v hv).2 h
    · rintro (h | h)
      · exact (hnb v0 hv0).1 h
      · exact (hnb v0 hv0).2 h
  have hf0 : val C (mk N σ0) C.output = false := by
    by_contra hc
    rw [Bool.not_eq_false] at hc
    obtain ⟨v, hv, h1, _⟩ := (hF _ hx0).1 hc
    rw [mk_getD N σ0 _ (hB.1 v hv).1] at h1
    simp only [σ0] at h1
    rw [if_pos ⟨v, hv, Or.inl rfl⟩] at h1
    cases h1
  have hf1 : val C (mk N σ1) C.output = true := by
    rw [hF _ hx1]
    refine ⟨v0, hv0, ?_, ?_⟩
    · rw [mk_getD N σ1 _ (hB.1 v0 hv0).1]; simp [σ1]
    · rw [mk_getD N σ1 _ (hB.1 v0 hv0).2]; simp [σ1]
  have hncT : NC C N (InD N P Q bg V) jT := by
    refine ⟨mk N σ0, mk N σ1, hx0, hx1, ?_⟩
    unfold G; rw [← hout, hf0, hf1]; simp
  obtain ⟨j, hj, hncj, _, i, hiin, hi2, hiw⟩ := min_nc C N _ hD ⟨jT, hjT, hncT⟩
  obtain ⟨v, hv, hev⟩ := lit_block N P Q C bg V i hi2 hiw
  set e := (if i < N then i else i - N) with he_def
  let s : Bool := decide (C.gates[j].op = GateOp.or)
  let β : Bool := if i < N then s else !s
  let bg' : ℕ → Bool := fun p => if p = e then β else if p = P v ∨ p = Q v then false else bg p
  let V' := V.erase v
  have hPQv : P v ≠ Q v := hB.2.1 v hv v hv

  have hfree : ∀ p, (p = P v ∨ p = Q v) → ∀ u ∈ V', p ≠ P u ∧ p ≠ Q u := by
    intro p hp u hu
    have hu' := Finset.mem_of_mem_erase hu
    have huv := Finset.ne_of_mem_erase hu
    rcases hp with rfl | rfl
    · exact ⟨fun h => huv (hB.2.2.1 u hu' v hv h.symm), hB.2.1 v hv u hu'⟩
    · exact ⟨fun h => hB.2.1 u hu' v hv h.symm, fun h => huv (hB.2.2.2 u hu' v hv h.symm)⟩
  have hsub : ∀ x, InD N P Q bg' V' x → InD N P Q bg V x := by
    intro x hx
    refine ⟨hx.1, fun p hp hnb => ?_⟩
    have hnb' : ∀ u ∈ V', p ≠ P u ∧ p ≠ Q u := fun u hu => hnb u (Finset.mem_of_mem_erase hu)
    rw [hx.2 p hp hnb']
    have h1 : p ≠ e := by
      rcases hev with h | h
      · rw [h]; exact (hnb v hv).1
      · rw [h]; exact (hnb v hv).2
    simp only [bg']
    rw [if_neg h1, if_neg]
    rintro (h | h)
    · exact (hnb v hv).1 h
    · exact (hnb v hv).2 h
  have hblk : ∀ x, InD N P Q bg' V' x →
      x.getD (P v) false = bg' (P v) ∧ x.getD (Q v) false = bg' (Q v) :=
    fun x hx => ⟨hx.2 _ (hB.1 v hv).1 (hfree _ (Or.inl rfl)),
      hx.2 _ (hB.1 v hv).2 (hfree _ (Or.inr rfl))⟩
  have hdead : ¬ (bg' (P v) = true ∧ bg' (Q v) = true) := by
    rintro ⟨h1, h2⟩
    simp only [bg'] at h1 h2
    rcases hev with h | h
    · rw [if_neg (show Q v ≠ e from fun h' => hPQv (h'.trans h).symm)] at h2
      simp at h2
    · rw [if_neg (show P v ≠ e from fun h' => hPQv (h'.trans h))] at h1
      simp at h1
  have hF' : HF N P Q C bg' V' := by
    intro x hx
    rw [hF x (hsub x hx)]
    constructor
    · rintro ⟨u, hu, h1, h2⟩
      by_cases huv : u = v
      · subst huv
        exact absurd ⟨(hblk x hx).1 ▸ h1, (hblk x hx).2 ▸ h2⟩ hdead
      · exact ⟨u, Finset.mem_erase.2 ⟨huv, hu⟩, h1, h2⟩
    · rintro ⟨u, hu, h1, h2⟩
      exact ⟨u, Finset.mem_of_mem_erase hu, h1, h2⟩
  have hB' : HB N P Q V' := by
    refine ⟨fun u hu => hB.1 u (Finset.mem_of_mem_erase hu), fun u hu w hw => ?_,
      fun u hu w hw => ?_, fun u hu w hw => ?_⟩
    · exact hB.2.1 u (Finset.mem_of_mem_erase hu) w (Finset.mem_of_mem_erase hw)
    · exact hB.2.2.1 u (Finset.mem_of_mem_erase hu) w (Finset.mem_of_mem_erase hw)
    · exact hB.2.2.2 u (Finset.mem_of_mem_erase hu) w (Finset.mem_of_mem_erase hw)
  have hcard' : V'.card = t + 2 := by
    rw [Finset.card_erase_of_mem hv]; omega

  have he_lt : e < N := by
    simp only [he_def]; split_ifs <;> omega
  have hlitval : ∀ x, InD N P Q bg' V' x → val C x i = s := by
    intro x hx
    have hxe : x.getD e false = β := by
      rw [hx.2 e he_lt (hfree e hev)]
      simp [bg']
    rw [val_lit C N x hx.1 i hi2]
    simp only [he_def] at hxe
    split_ifs with h
    · rw [if_pos h] at hxe; rw [hxe]; simp [β, h]
    · rw [if_neg h] at hxe; rw [hxe]; simp [β, h]
  have hconst : ∀ x, InD N P Q bg' V' x → G C N x j = s := by
    intro x hx
    rcases hAO _ (List.getElem_mem hj) with hop | hop
    · have hs : s = false := by simp [s, hop]
      rw [hs]
      by_contra hc
      rw [Bool.not_eq_false] at hc
      have := (gate_and C N hAO x hx.1 j hj hop).1 hc i hiin
      rw [rd_lit C N x j i hi2, hlitval x hx, hs] at this
      cases this
    · have hs : s = true := by simp [s, hop]
      rw [hs, gate_or C N x hx.1 j hj hop]
      exact ⟨i, hiin, by rw [rd_lit C N x j i hi2, hlitval x hx, hs]⟩
  have hnc' : ¬ NC C N (InD N P Q bg' V') j := by
    rintro ⟨x, y, hx, hy, hne⟩
    exact hne ((hconst x hx).trans (hconst y hy).symm)
  have := cnt_step C N _ _ hsub j hj hncj hnc'
  have := IH bg' V' hcard' hB' hF'
  omega

end Blocks

section Base
variable (N : ℕ) (P Q : ℕ → ℕ)

def pt4 (bg : ℕ → Bool) (a b c d : ℕ) (α β γ δ : Bool) : List Bool :=
  mk N (fun p => if p = a then α else if p = b then β else if p = c then γ else
    if p = d then δ else bg p)

theorem four_nc (C : Circuit) (D : List Bool → Prop) (hlt : cnt C N D < 4)
    (g1 g2 g3 g4 : ℕ) (h1 : g1 < C.gates.length) (h2 : g2 < C.gates.length)
    (h3 : g3 < C.gates.length) (h4 : g4 < C.gates.length)
    (n1 : NC C N D g1) (n2 : NC C N D g2) (n3 : NC C N D g3) (n4 : NC C N D g4)
    (d12 : g1 ≠ g2) (d13 : g1 ≠ g3) (d14 : g1 ≠ g4) (d23 : g2 ≠ g3) (d24 : g2 ≠ g4)
    (d34 : g3 ≠ g4) : False := by
  classical
  have hsub : [g1, g2, g3, g4].toFinset ⊆
      (Finset.range C.gates.length).filter (fun j => NC C N D j) := by
    intro x hx
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx
    simp only [Finset.mem_filter, Finset.mem_range]
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨h1, n1⟩
    · exact ⟨h2, n2⟩
    · exact ⟨h3, n3⟩
    · exact ⟨h4, n4⟩
  have hnd : [g1, g2, g3, g4].Nodup := by
    simp [d12, d13, d14, d23, d24, d34]
  have hc := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd] at hc
  unfold cnt at hlt
  simp at hc
  omega

theorem base (C : Circuit) (jT : ℕ) (hjT : jT < C.gates.length) (hout : C.output = 2 * N + jT)
    (hAO : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or)
    (hopT : C.gates[jT].op = GateOp.and) :
    ∀ bg V, V.card = 2 → HB N P Q V → HF N P Q C bg V →
      4 ≤ cnt C N (InD N P Q bg V) := by
  classical
  intro bg V hcard hB hF
  obtain ⟨v, w, hvw, rfl⟩ := Finset.card_eq_two.1 hcard
  have hv : v ∈ ({v, w} : Finset ℕ) := by simp
  have hw : w ∈ ({v, w} : Finset ℕ) := by simp
  set a := P v with ha
  set b := Q v with hb
  set c := P w with hc
  set d := Q w with hd
  have hab : a ≠ b := hB.2.1 v hv v hv
  have hac : a ≠ c := fun h => hvw (hB.2.2.1 v hv w hw h)
  have had : a ≠ d := hB.2.1 v hv w hw
  have hbc : b ≠ c := fun h => hB.2.1 w hw v hv h.symm
  have hbd : b ≠ d := fun h => hvw (hB.2.2.2 v hv w hw h)
  have hcd : c ≠ d := hB.2.1 w hw w hw
  have haN : a < N := (hB.1 v hv).1
  have hbN : b < N := (hB.1 v hv).2
  have hcN : c < N := (hB.1 w hw).1
  have hdN : d < N := (hB.1 w hw).2
  set D := InD N P Q bg {v, w} with hDdef
  let pt := pt4 N bg a b c d
  have hptD : ∀ α β γ δ, D (pt α β γ δ) := by
    intro α β γ δ
    refine ⟨mk_length N _, fun p hp hnb => ?_⟩
    simp only [pt, pt4]
    rw [mk_getD N _ p hp]
    have := hnb v hv; have := hnb w hw
    rw [if_neg (by tauto), if_neg (by tauto), if_neg (by tauto), if_neg (by tauto)]
  have hpta : ∀ α β γ δ, (pt α β γ δ).getD a false = α := by
    intro α β γ δ; simp only [pt, pt4]; rw [mk_getD N _ a haN]; simp
  have hptb : ∀ α β γ δ, (pt α β γ δ).getD b false = β := by
    intro α β γ δ; simp only [pt, pt4]; rw [mk_getD N _ b hbN]; simp [hab.symm]
  have hptc : ∀ α β γ δ, (pt α β γ δ).getD c false = γ := by
    intro α β γ δ; simp only [pt, pt4]; rw [mk_getD N _ c hcN]; simp [hac.symm, hbc.symm]
  have hptd : ∀ α β γ δ, (pt α β γ δ).getD d false = δ := by
    intro α β γ δ; simp only [pt, pt4]; rw [mk_getD N _ d hdN]
    simp [had.symm, hbd.symm, hcd.symm]
  have hDlen : ∀ x, D x → x.length = N := fun x hx => hx.1

  have hFpt : ∀ α β γ δ, G C N (pt α β γ δ) jT = ((α && β) || (γ && δ)) := by
    intro α β γ δ
    have := hF _ (hptD α β γ δ)
    unfold G; rw [← hout]
    simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left] at this
    rw [← ha, ← hb, ← hc, ← hd] at this
    rw [hpta, hptb, hptc, hptd] at this
    rw [Bool.eq_iff_iff, this]
    simp [Bool.and_eq_true, Bool.or_eq_true]

  have LC : ∀ i, i < 2 * N → WC C D i ∨ ∃ (k : Fin 4) (ng : Bool), ∀ α β γ δ,
      val C (pt α β γ δ) i = Bool.xor ng (![α, β, γ, δ] k) := by
    intro i hi
    by_cases hwc : WC C D i
    · exact Or.inl hwc
    right
    obtain ⟨u, hu, he⟩ := lit_block N P Q C bg {v, w} i hi hwc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    have hcases : (if i < N then i else i - N) = a ∨ (if i < N then i else i - N) = b ∨
        (if i < N then i else i - N) = c ∨ (if i < N then i else i - N) = d := by
      rcases hu with rfl | rfl <;> tauto
    have hval : ∀ α β γ δ, val C (pt α β γ δ) i = Bool.xor (!decide (i < N))
        ((pt α β γ δ).getD (if i < N then i else i - N) false) := by
      intro α β γ δ
      rw [val_lit C N _ (hptD α β γ δ).1 i hi]
      by_cases h : i < N
      · simp [h]
      · simp [h]
    rcases hcases with h | h | h | h
    · exact ⟨0, _, fun α β γ δ => by rw [hval, h, hpta]; rfl⟩
    · exact ⟨1, _, fun α β γ δ => by rw [hval, h, hptb]; rfl⟩
    · exact ⟨2, _, fun α β γ δ => by rw [hval, h, hptc]; rfl⟩
    · exact ⟨3, _, fun α β γ δ => by rw [hval, h, hptd]; rfl⟩
  have D1 : ∀ (k : Fin 4) (ng : Bool), ¬ (Bool.xor ng (![true, true, false, false] k) = true ∧
      Bool.xor ng (![false, false, true, true] k) = true) := by decide
  have D2 : ∀ (k : Fin 4) (ng : Bool), ¬ (Bool.xor ng (![false, true, false, true] k) = false ∧
      Bool.xor ng (![false, true, true, false] k) = false ∧
      Bool.xor ng (![true, false, false, true] k) = false ∧
      Bool.xor ng (![true, false, true, false] k) = false) := by decide
  have D3 : ∀ (k : Fin 4) (ng : Bool), Bool.xor ng (![false, true, false, true] k) = false →
      Bool.xor ng (![false, true, true, true] k) = true →
      Bool.xor ng (![false, true, true, false] k) = true := by decide
  have D4 : ∀ (k : Fin 4) (ng : Bool), Bool.xor ng (![false, true, false, true] k) = false →
      Bool.xor ng (![true, true, false, true] k) = true →
      Bool.xor ng (![true, false, false, true] k) = true := by decide
  have D5 : ∀ (k : Fin 4) (ng : Bool), Bool.xor ng (![false, true, true, false] k) = false →
      Bool.xor ng (![true, true, true, false] k) = true →
      Bool.xor ng (![true, false, false, true] k) = true := by decide
  have orlit : ∀ x, D x → ∀ g (hg : g < C.gates.length), C.gates[g].op = GateOp.or →
      G C N x g = false → ∀ i ∈ C.gates[g].inputs, i < 2 * N → val C x i = false := by
    intro x hx g hg hop h0 i hi hi2
    by_contra hc
    rw [Bool.not_eq_false] at hc
    rw [(gate_or C N x hx.1 g hg hop).2 ⟨i, hi, by rw [rd_lit C N x g i hi2]; exact hc⟩] at h0
    cases h0
  have andlit : ∀ x, D x → ∀ g (hg : g < C.gates.length), C.gates[g].op = GateOp.and →
      G C N x g = true → ∀ i ∈ C.gates[g].inputs, i < 2 * N → val C x i = true := by
    intro x hx g hg hop h1 i hi hi2
    have := (gate_and C N hAO x hx.1 g hg hop).1 h1 i hi
    rwa [rd_lit C N x g i hi2] at this
  let GE : ℕ → Prop := fun h => ∀ x, D x → G C N x jT = true → G C N x h = true
  have hT1 : G C N (pt true true false false) jT = true := by rw [hFpt]; rfl
  have hT2 : G C N (pt false false true true) jT = true := by rw [hFpt]; rfl
  have desc : ∀ z, D z → ∀ j, j < C.gates.length → G C N z j = false → GE j →
      ∃ h, h ≤ j ∧ ∃ hh : h < C.gates.length, C.gates[h].op = GateOp.or ∧
        G C N z h = false ∧ GE h := by
    intro z hz j
    induction j using Nat.strong_induction_on with
    | _ j IH =>
    intro hj hzj hge
    rcases hAO _ (List.getElem_mem hj) with hop | hop
    · have hn : ¬ ∀ i ∈ C.gates[j].inputs, rd C N z j i = true := by
        intro hall
        rw [(gate_and C N hAO z hz.1 j hj hop).2 hall] at hzj
        cases hzj
      push_neg at hn
      obtain ⟨i, hi, hrd⟩ := hn
      have ho1 := (gate_and C N hAO _ (hptD _ _ _ _).1 j hj hop).1
        (hge _ (hptD _ _ _ _) hT1) i hi
      have ho2 := (gate_and C N hAO _ (hptD _ _ _ _).1 j hj hop).1
        (hge _ (hptD _ _ _ _) hT2) i hi
      by_cases h1 : i < 2 * N
      · exfalso
        rw [rd_lit C N _ j i h1] at ho1 ho2 hrd
        rcases LC i h1 with hwc | ⟨k, ng, hk⟩
        · exact hrd (by rw [hwc z _ hz (hptD _ _ _ _)]; exact ho1)
        · rw [hk] at ho1 ho2
          exact D1 k ng ⟨ho1, ho2⟩
      by_cases h2 : i < 2 * N + j
      · obtain ⟨u, rfl⟩ : ∃ u, i = 2 * N + u := ⟨i - 2 * N, by omega⟩
        have hu : u < j := by omega
        rw [rd_gate C N _ j u hu] at hrd
        have hgeu : GE u := by
          intro x hx hfx
          have := (gate_and C N hAO x hx.1 j hj hop).1 (hge x hx hfx) _ hi
          rwa [rd_gate C N x j u hu] at this
        obtain ⟨h, hle, rest⟩ := IH u hu (by omega) (by simpa using hrd) hgeu
        exact ⟨h, by omega, rest⟩
      · rw [rd_high C N _ j i h2] at ho1
        cases ho1
    · exact ⟨j, le_refl _, hj, hop, hzj, hge⟩
  have rej : ∀ α β γ δ, G C N (pt α β γ δ) jT = false → ∃ h, h < jT ∧
      ∃ hh : h < C.gates.length, C.gates[h].op = GateOp.or ∧
        G C N (pt α β γ δ) h = false ∧ GE h := by
    intro α β γ δ hz
    obtain ⟨h, hle, hh, hop, h0, hge⟩ := desc _ (hptD _ _ _ _) jT hjT hz (fun x _ hx => hx)
    refine ⟨h, lt_of_le_of_ne hle ?_, hh, hop, h0, hge⟩
    rintro rfl
    rw [hopT] at hop
    cases hop
  have ncOf : ∀ α β γ δ h, G C N (pt α β γ δ) h = false → GE h → NC C N D h := by
    intro α β γ δ h h0 hge
    refine ⟨pt α β γ δ, pt true true false false, hptD _ _ _ _, hptD _ _ _ _, ?_⟩
    rw [h0, hge _ (hptD _ _ _ _) hT1]
    simp
  have ncT : NC C N D jT := by
    refine ⟨pt false true false true, pt true true false false, hptD _ _ _ _, hptD _ _ _ _, ?_⟩
    rw [hFpt, hFpt]
    decide
  have hZ1 : G C N (pt false true false true) jT = false := by rw [hFpt]; rfl
  have hZ2 : G C N (pt false true true false) jT = false := by rw [hFpt]; rfl
  have hZ3 : G C N (pt true false false true) jT = false := by rw [hFpt]; rfl
  have hZ4 : G C N (pt true false true false) jT = false := by rw [hFpt]; rfl
  by_contra hlt
  push_neg at hlt
  have caseI : ∀ h, h < jT → ∀ hh : h < C.gates.length, C.gates[h].op = GateOp.or → GE h →
      NC C N D h → ∀ u, u < h → NC C N D u → 2 * N + u ∈ C.gates[h].inputs → False := by
    intro h hT hh hoph hgeh hnch u hu hncu hread
    have hlu : u < C.gates.length := by omega
    have only3 : ∀ g, g < C.gates.length → NC C N D g → g = jT ∨ g = h ∨ g = u := by
      intro g hg hncg
      by_contra hne
      push_neg at hne
      exact four_nc N C D hlt g jT h u hg hjT hh hlu hncg ncT hnch hncu hne.1 hne.2.1 hne.2.2
        (by omega) (by omega) (by omega)
    have hzu : ∀ α β γ δ, G C N (pt α β γ δ) jT = false → G C N (pt α β γ δ) u = false := by
      intro α β γ δ hz
      obtain ⟨g, gT, hg, opg, g0, geg⟩ := rej α β γ δ hz
      rcases only3 g hg (ncOf α β γ δ g g0 geg) with e | e | e
      · omega
      · subst e
        by_contra hc
        rw [Bool.not_eq_false] at hc
        rw [(gate_or C N _ (hptD _ _ _ _).1 g hg opg).2
          ⟨_, hread, by rw [rd_gate C N _ g u hu]; exact hc⟩] at g0
        cases g0
      · subst e; exact g0
    apply (gate_const C N D hDlen u hlu ?_) hncu
    intro i hi
    have hreadsU : ∀ u', i = 2 * N + u' → u' < u → ¬ NC C N D u' := by
      intro u' _ hu' hnc'
      rcases only3 u' (by omega) hnc' with e | e | e <;> omega
    apply read_const C N D u i _ hreadsU
    intro hi2
    rcases hAO _ (List.getElem_mem hlu) with hopu | hopu
    · have hzh : ∀ α β γ δ, G C N (pt α β γ δ) jT = false → G C N (pt α β γ δ) h = false := by
        intro α β γ δ hz
        obtain ⟨g, gT, hg, opg, g0, geg⟩ := rej α β γ δ hz
        rcases only3 g hg (ncOf α β γ δ g g0 geg) with e | e | e
        · omega
        · subst e; exact g0
        · exfalso; subst e; rw [hopu] at opg; cases opg
      have hhconst : ∀ i' ∈ C.gates[h].inputs, i' ≠ 2 * N + u →
          ∀ x y, D x → D y → rd C N x h i' = rd C N y h i' := by
        intro i' hi' hne
        apply read_const C N D h i'
        · intro hi'2
          rcases LC i' hi'2 with hwc | ⟨k, ng, hk⟩
          · exact hwc
          · exfalso
            have r1 := orlit _ (hptD _ _ _ _) h hh hoph (hzh _ _ _ _ hZ1) i' hi' hi'2
            have r2 := orlit _ (hptD _ _ _ _) h hh hoph (hzh _ _ _ _ hZ2) i' hi' hi'2
            have r3 := orlit _ (hptD _ _ _ _) h hh hoph (hzh _ _ _ _ hZ3) i' hi' hi'2
            have r4 := orlit _ (hptD _ _ _ _) h hh hoph (hzh _ _ _ _ hZ4) i' hi' hi'2
            rw [hk] at r1 r2 r3 r4
            exact D2 k ng ⟨r1, r2, r3, r4⟩
        · intro u' e hu' hnc'
          rcases only3 u' (by omega) hnc' with e' | e' | e'
          · omega
          · omega
          · exact hne (by rw [e, e'])
      have huo : ∀ α β γ δ, G C N (pt α β γ δ) jT = true → G C N (pt α β γ δ) u = true := by
        intro α β γ δ hf
        have := hgeh _ (hptD _ _ _ _) hf
        obtain ⟨i', hi', hr⟩ := (gate_or C N _ (hptD _ _ _ _).1 h hh hoph).1 this
        by_cases hne : i' = 2 * N + u
        · rw [hne, rd_gate C N _ h u hu] at hr; exact hr
        · exfalso
          have hz := hzh false true false true hZ1
          have : rd C N (pt false true false true) h i' = true := by
            rw [hhconst i' hi' hne _ _ (hptD _ _ _ _) (hptD _ _ _ _)]; exact hr
          rw [(gate_or C N _ (hptD _ _ _ _).1 h hh hoph).2 ⟨i', hi', this⟩] at hz
          cases hz
      have r1 := andlit _ (hptD _ _ _ _) u hlu hopu (huo _ _ _ _ hT1) i hi hi2
      have r2 := andlit _ (hptD _ _ _ _) u hlu hopu (huo _ _ _ _ hT2) i hi hi2
      rcases LC i hi2 with hwc | ⟨k, ng, hk⟩
      · exact hwc
      · exfalso
        rw [hk] at r1 r2
        exact D1 k ng ⟨r1, r2⟩
    · rcases LC i hi2 with hwc | ⟨k, ng, hk⟩
      · exact hwc
      · exfalso
        have r1 := orlit _ (hptD _ _ _ _) u hlu hopu (hzu _ _ _ _ hZ1) i hi hi2
        have r2 := orlit _ (hptD _ _ _ _) u hlu hopu (hzu _ _ _ _ hZ2) i hi hi2
        have r3 := orlit _ (hptD _ _ _ _) u hlu hopu (hzu _ _ _ _ hZ3) i hi hi2
        have r4 := orlit _ (hptD _ _ _ _) u hlu hopu (hzu _ _ _ _ hZ4) i hi hi2
        rw [hk] at r1 r2 r3 r4
        exact D2 k ng ⟨r1, r2, r3, r4⟩
  have wit : ∀ h (hh : h < C.gates.length), C.gates[h].op = GateOp.or →
      (∀ u, u < h → NC C N D u → 2 * N + u ∉ C.gates[h].inputs) →
      ∀ x y, D x → D y → G C N x h = false → G C N y h = true →
      ∃ i, i < 2 * N ∧ val C x i = false ∧ val C y i = true ∧
        ∀ z, D z → val C z i = true → G C N z h = true := by
    intro h hh hop hno x y hx hy hx0 hy1
    obtain ⟨i, hi, hr⟩ := (gate_or C N y hy.1 h hh hop).1 hy1
    by_cases h1 : i < 2 * N
    · rw [rd_lit C N y h i h1] at hr
      refine ⟨i, h1, orlit x hx h hh hop hx0 i hi h1, hr, fun z hz hzi => ?_⟩
      exact (gate_or C N z hz.1 h hh hop).2 ⟨i, hi, by rw [rd_lit C N z h i h1]; exact hzi⟩
    exfalso
    by_cases h2 : i < 2 * N + h
    · obtain ⟨u, rfl⟩ : ∃ u, i = 2 * N + u := ⟨i - 2 * N, by omega⟩
      have hu : u < h := by omega
      by_cases hnc : NC C N D u
      · exact hno u hu hnc hi
      · have : rd C N x h (2 * N + u) = true := by
          rw [rd_gate C N x h u hu]
          rw [rd_gate C N y h u hu] at hr
          by_contra hc
          exact hnc ⟨x, y, hx, hy, by rw [hr]; simpa using hc⟩
        rw [(gate_or C N x hx.1 h hh hop).2 ⟨_, hi, this⟩] at hx0
        cases hx0
    · rw [rd_high C N y h i h2] at hr
      cases hr
  obtain ⟨h1, h1T, hh1, op1, z1h1, ge1⟩ := rej _ _ _ _ hZ1
  obtain ⟨h2, h2T, hh2, op2, z2h2, ge2⟩ := rej _ _ _ _ hZ2
  obtain ⟨h3, h3T, hh3, op3, z3h3, ge3⟩ := rej _ _ _ _ hZ3
  by_cases c1 : ∃ u, u < h1 ∧ NC C N D u ∧ 2 * N + u ∈ C.gates[h1].inputs
  · obtain ⟨u, hu, hnc, hr⟩ := c1
    exact caseI h1 h1T hh1 op1 ge1 (ncOf _ _ _ _ h1 z1h1 ge1) u hu hnc hr
  by_cases c2 : ∃ u, u < h2 ∧ NC C N D u ∧ 2 * N + u ∈ C.gates[h2].inputs
  · obtain ⟨u, hu, hnc, hr⟩ := c2
    exact caseI h2 h2T hh2 op2 ge2 (ncOf _ _ _ _ h2 z2h2 ge2) u hu hnc hr
  push_neg at c1 c2
  have tC : G C N (pt false true true true) jT = true := by rw [hFpt]; rfl
  have tA : G C N (pt true true false true) jT = true := by rw [hFpt]; rfl
  have tA2 : G C N (pt true true true false) jT = true := by rw [hFpt]; rfl
  obtain ⟨i, hi2, v0, v1, himp⟩ := wit h1 hh1 op1 c1 _ _ (hptD _ _ _ _) (hptD _ _ _ _) z1h1
    (ge1 _ (hptD _ _ _ _) tC)
  have d12 : h1 ≠ h2 := by
    intro e
    have hv : val C (pt false true true false) i = true := by
      rcases LC i hi2 with hwc | ⟨k, ng, hk⟩
      · rw [hwc _ _ (hptD _ _ _ _) (hptD false true true true)] at v0
        rw [v0] at v1; cases v1
      · rw [hk] at v0 v1 ⊢; exact D3 k ng v0 v1
    have := himp _ (hptD _ _ _ _) hv
    rw [e, z2h2] at this
    cases this
  obtain ⟨i, hi2, v0, v1, himp⟩ := wit h1 hh1 op1 c1 _ _ (hptD _ _ _ _) (hptD _ _ _ _) z1h1
    (ge1 _ (hptD _ _ _ _) tA)
  have d13 : h1 ≠ h3 := by
    intro e
    have hv : val C (pt true false false true) i = true := by
      rcases LC i hi2 with hwc | ⟨k, ng, hk⟩
      · rw [hwc _ _ (hptD _ _ _ _) (hptD true true false true)] at v0
        rw [v0] at v1; cases v1
      · rw [hk] at v0 v1 ⊢; exact D4 k ng v0 v1
    have := himp _ (hptD _ _ _ _) hv
    rw [e, z3h3] at this
    cases this
  obtain ⟨i, hi2, v0, v1, himp⟩ := wit h2 hh2 op2 c2 _ _ (hptD _ _ _ _) (hptD _ _ _ _) z2h2
    (ge2 _ (hptD _ _ _ _) tA2)
  have d23 : h2 ≠ h3 := by
    intro e
    have hv : val C (pt true false false true) i = true := by
      rcases LC i hi2 with hwc | ⟨k, ng, hk⟩
      · rw [hwc _ _ (hptD _ _ _ _) (hptD true true true false)] at v0
        rw [v0] at v1; cases v1
      · rw [hk] at v0 v1 ⊢; exact D5 k ng v0 v1
    have := himp _ (hptD _ _ _ _) hv
    rw [e, z3h3] at this
    cases this
  exact four_nc N C D hlt jT h1 h2 h3 hjT hh1 hh2 hh3 ncT (ncOf _ _ _ _ h1 z1h1 ge1)
    (ncOf _ _ _ _ h2 z2h2 ge2) (ncOf _ _ _ _ h3 z3h3 ge3) (by omega) (by omega) (by omega)
    d12 d13 d23

end Base

theorem main_ind (N : ℕ) (P Q : ℕ → ℕ) (C : Circuit) (jT : ℕ) (hjT : jT < C.gates.length)
    (hout : C.output = 2 * N + jT)
    (hAO : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or)
    (hopT : C.gates[jT].op = GateOp.and) :
    ∀ t bg V, V.card = t + 2 → HB N P Q V → HF N P Q C bg V →
      t + 4 ≤ cnt C N (InD N P Q bg V) := by
  intro t
  induction t with
  | zero =>
    intro bg V h1 h2 h3
    simpa using base N P Q C jT hjT hout hAO hopT bg V (by simpa using h1) h2 h3
  | succ t ih =>
    intro bg V h1 h2 h3
    have := step N P Q C jT hjT hout hAO t ih bg V (by omega) h2 h3
    omega

theorem cnt_le (C : Circuit) (N : ℕ) (D : List Bool → Prop) : cnt C N D ≤ C.size := by
  classical
  unfold cnt Circuit.size
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem tri_succ (j : ℕ) : (j + 1) * (j + 1 - 1) / 2 = j * (j - 1) / 2 + j := by
  rw [← Nat.choose_two_right, ← Nat.choose_two_right]
  have := Nat.choose_succ_succ j 1
  simp at this
  omega

theorem tri_mono {j j' : ℕ} (h : j ≤ j') : j * (j - 1) / 2 ≤ j' * (j' - 1) / 2 := by
  rw [← Nat.choose_two_right, ← Nat.choose_two_right]
  exact Nat.choose_le_choose 2 h

theorem idx_inj {i j i' j' : ℕ} (h1 : i < j) (h2 : i' < j')
    (h : j * (j - 1) / 2 + i = j' * (j' - 1) / 2 + i') : i = i' ∧ j = j' := by
  rcases lt_trichotomy j j' with hj | hj | hj
  · exfalso
    have := tri_succ j
    have := tri_mono (show j + 1 ≤ j' by omega)
    omega
  · subst hj; omega
  · exfalso
    have := tri_succ j'
    have := tri_mono (show j' + 1 ≤ j by omega)
    omega

theorem idx_lt {i j n : ℕ} (h1 : i < j) (h2 : j < n) :
    j * (j - 1) / 2 + i < n.choose 2 := by
  rw [Nat.choose_two_right]
  have := tri_succ j
  have := tri_mono (show j + 1 ≤ n by omega)
  omega

def Pc (v : ℕ) : ℕ := v * (v - 1) / 2
def Qc (v : ℕ) : ℕ := v * (v - 1) / 2 + 1

open Classical in
noncomputable def bgc (n k : ℕ) (e : ℕ) : Bool :=
  decide (∃ j, j < n ∧ ∃ i, i < j ∧ e = j * (j - 1) / 2 + i ∧ (j < k - 1 ∨ (2 ≤ i ∧ i < k - 1)))

theorem edge_fixed (n k : ℕ) (hk3 : 3 ≤ k) (x : List Bool)
    (hx : InD (n.choose 2) Pc Qc (bgc n k) (Finset.Ico (k - 1) n) x)
    (i j : ℕ) (hij : i < j) (hjn : j < n) (hnb : ¬ (i ≤ 1 ∧ k - 1 ≤ j)) :
    x.getD (j * (j - 1) / 2 + i) false = decide (j < k - 1 ∨ (2 ≤ i ∧ i < k - 1)) := by
  classical
  rw [hx.2 _ (idx_lt hij hjn)]
  · unfold bgc
    apply Bool.eq_iff_iff.2
    simp only [decide_eq_true_iff]
    constructor
    · rintro ⟨j', _, i', hi', he, hc⟩
      obtain ⟨rfl, rfl⟩ := idx_inj hij hi' he
      exact hc
    · intro hc
      exact ⟨j, hjn, i, hij, rfl, hc⟩
  · intro v hv
    rw [Finset.mem_Ico] at hv
    constructor
    · intro he
      have := idx_inj (i' := 0) (j' := v) hij (by omega) (by simpa [Pc] using he)
      omega
    · intro he
      have := idx_inj (i' := 1) (j' := v) hij (by omega) (by simpa [Qc] using he)
      omega

theorem clique_iff (n k : ℕ) (hk3 : 3 ≤ k) (hkn : k < n) (x : List Bool)
    (hx : InD (n.choose 2) Pc Qc (bgc n k) (Finset.Ico (k - 1) n) x) :
    (∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
        x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) ↔
      ∃ v ∈ Finset.Ico (k - 1) n, x.getD (Pc v) false = true ∧ x.getD (Qc v) false = true := by
  classical
  constructor
  · rintro ⟨S, hS, hcl⟩
    set T := S.map Fin.valEmbedding with hT
    have hTc : T.card = k := by rw [hT, Finset.card_map, hS]
    have hTm : ∀ a, a ∈ T ↔ ∃ h : a < n, (⟨a, h⟩ : Fin n) ∈ S := by
      intro a
      simp only [hT, Finset.mem_map, Fin.valEmbedding_apply]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨i.2, hi⟩
      · rintro ⟨h, hm⟩; exact ⟨_, hm, rfl⟩
    have hTcl : ∀ a ∈ T, ∀ b ∈ T, a < b → x.getD (b * (b - 1) / 2 + a) false = true := by
      intro a ha b hb hab
      obtain ⟨ha', ha⟩ := (hTm a).1 ha
      obtain ⟨hb', hb⟩ := (hTm b).1 hb
      exact hcl _ ha _ hb hab
    have hTn : ∀ a ∈ T, a < n := fun a ha => ((hTm a).1 ha).1

    obtain ⟨u, hu, hku⟩ : ∃ u ∈ T, k - 1 ≤ u := by
      by_contra hno
      push_neg at hno
      have : T ⊆ Finset.range (k - 1) := fun a ha => Finset.mem_range.2 (hno a ha)
      have := Finset.card_le_card this
      simp at this
      omega
    have hsub : T ⊆ insert u (Finset.range (k - 1)) := by
      intro a ha
      rw [Finset.mem_insert, Finset.mem_range]
      by_contra hc
      push_neg at hc
      rcases lt_or_gt_of_ne hc.1 with hlt | hlt
      · have h1 := hTcl a ha u hu hlt
        rw [edge_fixed n k hk3 x hx a u hlt (hTn u hu) (by omega)] at h1
        simp at h1
        omega
      · have h1 := hTcl u hu a ha hlt
        rw [edge_fixed n k hk3 x hx u a hlt (hTn a ha) (by omega)] at h1
        simp at h1
        omega
    have hcard2 : (insert u (Finset.range (k - 1))).card ≤ T.card := by
      rw [Finset.card_insert_of_notMem (by simp; omega), hTc]
      simp; omega
    have heq := Finset.eq_of_subset_of_card_le hsub hcard2
    have h0 : 0 ∈ T := by rw [heq]; simp; omega
    have h1 : 1 ∈ T := by rw [heq]; simp; omega
    refine ⟨u, Finset.mem_Ico.2 ⟨hku, hTn u hu⟩, ?_, ?_⟩
    · have := hTcl 0 h0 u hu (by omega)
      simpa [Pc] using this
    · have := hTcl 1 h1 u hu (by omega)
      simpa [Qc] using this
  · rintro ⟨v, hv, hP, hQ⟩
    rw [Finset.mem_Ico] at hv
    let S : Finset (Fin n) := Finset.univ.filter (fun i => (i : ℕ) < k - 1 ∨ (i : ℕ) = v)
    refine ⟨S, ?_, ?_⟩
    · have hm : S.map Fin.valEmbedding = insert v (Finset.range (k - 1)) := by
        ext a
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.valEmbedding_apply, Finset.mem_insert, Finset.mem_range, S]
        constructor
        · rintro ⟨i, hi, rfl⟩; omega
        · intro ha
          exact ⟨⟨a, by omega⟩, by simp; omega, rfl⟩
      have := congrArg Finset.card hm
      rw [Finset.card_map, Finset.card_insert_of_notMem (by simp; omega)] at this
      simp at this
      omega
    · intro i hi j hj hij
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hi hj
      have hjn := j.2
      by_cases hb : (i : ℕ) ≤ 1 ∧ k - 1 ≤ (j : ℕ)
      · have hjv : (j : ℕ) = v := by omega
        rw [hjv]
        rcases (show (i : ℕ) = 0 ∨ (i : ℕ) = 1 by omega) with h | h
        · rw [h]; simpa [Pc] using hP
        · rw [h]; simpa [Qc] using hQ
      · rw [edge_fixed n k hk3 x hx i j hij hjn hb]
        simp
        omega

end PEqualNP.Outside.L_clb_761

open PEqualNP.Outside.L_clb_761 in
theorem PEqualNP.Outside.L_clb_761 : ∀ (n k : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), 3 ≤ k → k < n →
  (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
  C.depth (2 * n.choose 2) ≤ 3 →
  (2 * n.choose 2 ≤ C.output ∧ ∃ g : PEqualNP.CircuitLowerBounds.Gate, C.gates[C.output - 2 * n.choose 2]? = some g ∧ g.op = PEqualNP.CircuitLowerBounds.GateOp.and) →
  (∀ x : List Bool, x.length = n.choose 2 →
    (C.eval (x ++ x.map (fun b => !b)) = true ↔
      ∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
        x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) →
  n - k + 3 ≤ C.size := by
  intro n k C hk3 hkn hAO _hdepth hout hcl
  obtain ⟨hle, g, hg, hgop⟩ := hout
  have hjT : C.output - 2 * n.choose 2 < C.gates.length := (List.getElem?_eq_some_iff.1 hg).1
  have hopT : C.gates[C.output - 2 * n.choose 2].op = PEqualNP.CircuitLowerBounds.GateOp.and := by
    rw [(List.getElem?_eq_some_iff.1 hg).2]; exact hgop
  have hout' : C.output = 2 * n.choose 2 + (C.output - 2 * n.choose 2) := by omega
  have hB : HB (n.choose 2) Pc Qc (Finset.Ico (k - 1) n) := by
    refine ⟨fun v hv => ?_, fun v hv w hw => ?_, fun v hv w hw h => ?_, fun v hv w hw h => ?_⟩
    · rw [Finset.mem_Ico] at hv
      exact ⟨by simpa [Pc] using idx_lt (i := 0) (by omega) hv.2,
        by simpa [Qc] using idx_lt (i := 1) (by omega) hv.2⟩
    · rw [Finset.mem_Ico] at hv hw
      intro h
      have := idx_inj (i := 0) (j := v) (i' := 1) (j' := w) (by omega) (by omega)
        (by simpa [Pc, Qc] using h)
      omega
    · rw [Finset.mem_Ico] at hv hw
      exact (idx_inj (i := 0) (j := v) (i' := 0) (j' := w) (by omega) (by omega)
        (by simpa [Pc] using h)).2
    · rw [Finset.mem_Ico] at hv hw
      exact (idx_inj (i := 1) (j := v) (i' := 1) (j' := w) (by omega) (by omega)
        (by simpa [Qc] using h)).2
  have hF : HF (n.choose 2) Pc Qc C (bgc n k) (Finset.Ico (k - 1) n) := by
    intro x hx
    rw [show val C x C.output = C.eval (x ++ x.map (fun b => !b)) from rfl, hcl x hx.1]
    exact clique_iff n k hk3 hkn x hx
  have hcard : (Finset.Ico (k - 1) n).card = (n - k - 1) + 2 := by simp; omega
  have h1 := main_ind (n.choose 2) Pc Qc C _ hjT hout' hAO hopT (n - k - 1) (bgc n k)
    (Finset.Ico (k - 1) n) hcard hB hF
  have h2 := cnt_le C (n.choose 2) (InD (n.choose 2) Pc Qc (bgc n k) (Finset.Ico (k - 1) n))
  omega
