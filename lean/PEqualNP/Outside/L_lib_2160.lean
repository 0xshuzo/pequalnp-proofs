import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2160
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl step x := rfl

theorem foldl_prefix (gs : List Gate) : ∀ w : List Bool, ∃ t, gs.foldl step w = w ++ t := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht⟩ := ih (step w g)
    exact ⟨(g.op.eval (g.inputs.map fun i => w.getD i false)) :: t, by rw [List.foldl_cons, ht]; simp [step]⟩

theorem getD_prefix (w t : List Bool) (i : ℕ) (hi : i < w.length) :
    (w ++ t).getD i false = w.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem foldl_len (gs : List Gate) : ∀ w : List Bool,
    (gs.foldl step w).length = w.length + gs.length := by
  induction gs with
  | nil => intro w; simp
  | cons g gs ih => intro w; rw [List.foldl_cons, ih]; simp [step]; omega

theorem foldl_gate (gs : List Gate) (x : List Bool) (j : ℕ) (hj : j < gs.length)
    (hr : ∀ i ∈ (gs[j]).inputs, i < x.length + j) :
    (gs.foldl step x).getD (x.length + j) false =
      (gs[j]).op.eval ((gs[j]).inputs.map fun i => (gs.foldl step x).getD i false) := by
  have hsplit : gs = (gs.take j ++ [gs[j]]) ++ gs.drop (j+1) := by
    rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hj,
      List.take_append_drop]
  set F := (gs.take j).foldl step x with hF
  have hFlen : F.length = x.length + j := by
    rw [hF, foldl_len]; simp; omega
  obtain ⟨t, ht⟩ := foldl_prefix (gs.drop (j+1)) (step F gs[j])
  have hfull : gs.foldl step x = step F gs[j] ++ t := by
    conv_lhs => rw [hsplit]
    rw [List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil, ht]
  have hin : ∀ i, i < x.length + j → (gs.foldl step x).getD i false = F.getD i false := by
    intro i hi
    rw [hfull, step, List.append_assoc, getD_prefix _ _ _ (by omega)]
  rw [List.map_congr_left (fun i hi => hin i (hr i hi))]
  rw [hfull, step, List.append_assoc, ← hFlen]
  simp [List.getD_eq_getElem?_getD]

theorem oneEach_getD {n m : ℕ} (i : Fin n) (j : Fin m) (w : ℕ) :
    (PEqualNP.Represents.oneEach i j).getD w false =
      (decide (w = i.val) || decide (w = n + j.val)) := by
  unfold PEqualNP.Represents.oneEach
  rw [List.getD_eq_getElem?_getD]
  by_cases h1 : w < n
  · rw [List.getElem?_append_left (by simpa using h1)]
    simp [h1]
    rw [Bool.eq_iff_iff]; simp [Fin.ext_iff]; omega
  · rw [List.getElem?_append_right (by simpa using h1)]
    simp only [List.length_ofFn, List.getElem?_ofFn]
    by_cases h2 : w - n < m
    · simp [h2]
      rw [Bool.eq_iff_iff]; simp [Fin.ext_iff]; omega
    · simp [h2]; omega

def W {n m : ℕ} (C : Circuit) (i : Fin n) (j : Fin m) (w : ℕ) : Bool :=
  (C.wires (PEqualNP.Represents.oneEach i j)).getD w false

theorem W_input {n m : ℕ} (C : Circuit) (i : Fin n) (j : Fin m) (w : ℕ) (hw : w < n + m) :
    W C i j w = (decide (w = i.val) || decide (w = n + j.val)) := by
  unfold W
  rw [wires_eq]
  obtain ⟨t, ht⟩ := foldl_prefix C.gates (PEqualNP.Represents.oneEach i j)
  rw [ht, getD_prefix _ _ _ (by simp [PEqualNP.Represents.oneEach]; omega), oneEach_getD]

theorem W_gate {n m : ℕ} (C : Circuit) (hRB : ReadsBack (n+m) C) (i : Fin n) (j : Fin m)
    (s : ℕ) (hs : s < C.gates.length) :
    W C i j (n + m + s) = (gateAt C s).op.eval ((gateAt C s).inputs.map (W C i j)) := by
  have hga : gateAt C s = C.gates[s] := by
    simp [gateAt, List.getD_eq_getElem?_getD, hs]
  have hlen : (PEqualNP.Represents.oneEach i j).length = n + m := by
    simp [PEqualNP.Represents.oneEach]
  unfold W
  rw [hga, wires_eq, ← hlen]
  apply foldl_gate
  intro w hw
  rw [hlen]
  exact hRB s hs w (by rw [hga]; exact hw)

section Abstract
variable {n m k : ℕ} (code : Fin n → Fin m → Fin k → Bool) (A : Fin n → Fin m → Bool)

def Flip (h : Fin k) (d : Bool) : Prop :=
  ∃ i j i' j', code i j h = false ∧ code i' j' h = true ∧
    (∀ p, p ≠ h → code i j p = code i' j' p) ∧ A i j = d ∧ A i' j' = !d

theorem bool_ne {a b : Bool} (h : a ≠ b) : b = !a := by
  revert h; cases a <;> cases b <;> simp

theorem chain (hdet : ∀ i j i' j', code i j = code i' j' → A i j = A i' j')
    (hdc : ∀ i j (x : Fin k → Bool), (∀ h, x h = true → code i j h = true) →
      ∃ i' j', code i' j' = x) :
    ∀ (t : ℕ) (i : Fin n) (j : Fin m) (i' : Fin n) (j' : Fin m),
      (Finset.univ.filter fun h => code i j h ≠ code i' j' h).card = t →
      (∀ h, code i j h = true → code i' j' h = true) → A i j ≠ A i' j' →
      ∃ h, code i j h = false ∧ code i' j' h = true ∧ Flip code A h (A i j) := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro i j i' j' ht hle hA
  have hne : code i j ≠ code i' j' := fun e => hA (hdet _ _ _ _ e)
  obtain ⟨h, hh⟩ : ∃ h, code i j h ≠ code i' j' h := by
    by_contra hc; push Not at hc; exact hne (funext hc)
  have hlo : code i j h = false := by
    cases e : code i j h
    · rfl
    · exact absurd (hle h e) (by rw [e] at hh; intro h2; exact hh h2.symm)
  have hhi : code i' j' h = true := by
    have := bool_ne hh; rw [this, hlo]; rfl
  obtain ⟨a, b, hab⟩ := hdc i' j' (Function.update (code i' j') h false) (by
    intro p hp
    by_cases hph : p = h
    · subst hph; simp at hp
    · simpa [Function.update_apply, hph] using hp)
  by_cases hm : A a b = A i j
  · refine ⟨h, hlo, hhi, a, b, i', j', ?_, hhi, ?_, hm, ?_⟩
    · rw [hab]; simp
    · intro p hp; rw [hab]; simp [Function.update_apply, hp]
    · exact bool_ne hA
  · have hsub : (Finset.univ.filter fun p => code i j p ≠ code a b p) ⊂
        (Finset.univ.filter fun p => code i j p ≠ code i' j' p) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨h, by simp [hlo, hhi], ?_⟩
        simp [hab, hlo]
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        by_cases hph : p = h
        · subst hph; rw [hab] at hp; simp [hlo] at hp
        · rw [hab] at hp; simpa [Function.update_apply, hph] using hp
    obtain ⟨h', h1, h2, h3⟩ := ih _ (ht ▸ Finset.card_lt_card hsub) i j a b rfl (by
      intro p hp
      have hph : p ≠ h := by rintro rfl; rw [hlo] at hp; exact absurd hp (by simp)
      rw [hab]; simp [Function.update_apply, hph]; exact hle p hp) (fun e => hm e.symm)
    refine ⟨h', h1, ?_, h3⟩
    have hph : h' ≠ h := by rintro rfl; rw [hab] at h2; simp at h2
    rw [hab] at h2; simpa [Function.update_apply, hph] using h2

theorem extend (hdet : ∀ i j i' j', code i j = code i' j' → A i j = A i' j')
    (hdc : ∀ i j (x : Fin k → Bool), (∀ h, x h = true → code i j h = true) →
      ∃ i' j', code i' j' = x) :
    ∃ f : (Fin k → Bool) → Bool, (∀ i j, f (code i j) = A i j) ∧
      ∀ (h : Fin k) (d : Bool),
        (∃ x : Fin k → Bool, f (Function.update x h false) = d ∧
          f (Function.update x h true) = !d) ↔ Flip code A h d := by
  classical
  let P : (Fin k → Bool) → Prop := fun x =>
    ∃ i j, A i j = true ∧ ∀ h, code i j h = x h ∨ ¬ Flip code A h (!code i j h)
  have key : ∀ i j i' j', A i j = true → A i' j' = false →
      (∀ h, code i j h = code i' j' h ∨ ¬ Flip code A h (!code i j h)) → False := by
    intro i j i' j' hA hB hr
    obtain ⟨a, b, hab⟩ := hdc i j (fun h => code i j h && code i' j' h) (by
      intro h hh; simp at hh; exact hh.1)
    cases hX : A a b
    · obtain ⟨h, h1, h2, h3⟩ := chain code A hdet hdc _ a b i j rfl (by
        intro p hp; rw [hab] at hp; simp at hp; exact hp.1) (by rw [hX, hA]; simp)
      rw [hX] at h3
      have h4 : code i' j' h = false := by
        have := congrFun hab h; simp [h1, h2] at this; first | exact this | exact this.symm
      rcases hr h with e | e
      · rw [h2, h4] at e; exact absurd e (by simp)
      · rw [h2] at e; exact e h3
    · obtain ⟨h, h1, h2, h3⟩ := chain code A hdet hdc _ a b i' j' rfl (by
        intro p hp; rw [hab] at hp; simp at hp; exact hp.2) (by rw [hX, hB]; simp)
      rw [hX] at h3
      have h4 : code i j h = false := by
        have := congrFun hab h; simp [h1, h2] at this; first | exact this | exact this.symm
      rcases hr h with e | e
      · rw [h2, h4] at e; exact absurd e (by simp)
      · rw [h4] at e; exact e h3
  have fcode : ∀ i j, decide (P (code i j)) = A i j := by
    intro i j
    cases hA : A i j
    · simp only [decide_eq_false_iff_not]
      rintro ⟨a, b, ha, hr⟩
      exact key a b i j ha hA hr
    · simp only [decide_eq_true_eq]
      exact ⟨i, j, hA, fun h => Or.inl rfl⟩
  refine ⟨fun x => decide (P x), fcode, ?_⟩
  intro h d
  constructor
  · rintro ⟨x, h0, h1⟩
    cases d
    · simp only [decide_eq_false_iff_not, Bool.not_false, decide_eq_true_eq] at h0 h1
      obtain ⟨a, b, ha, hr⟩ := h1
      have : ¬ ∀ p, code a b p = Function.update x h false p ∨
          ¬ Flip code A p (!code a b p) := fun hh => h0 ⟨a, b, ha, hh⟩
      push Not at this
      obtain ⟨p, hp1, hp2⟩ := this
      by_cases hph : p = h
      · subst hph
        simp at hp1
        rw [hp1] at hp2; simpa using hp2
      · exfalso
        rcases hr p with e | e
        · exact hp1 (by rw [e]; simp [Function.update_apply, hph])
        · exact e hp2
    · simp only [decide_eq_true_eq, Bool.not_true, decide_eq_false_iff_not] at h0 h1
      obtain ⟨a, b, ha, hr⟩ := h0
      have : ¬ ∀ p, code a b p = Function.update x h true p ∨
          ¬ Flip code A p (!code a b p) := fun hh => h1 ⟨a, b, ha, hh⟩
      push Not at this
      obtain ⟨p, hp1, hp2⟩ := this
      by_cases hph : p = h
      · subst hph
        simp at hp1
        rw [hp1] at hp2; simpa using hp2
      · exfalso
        rcases hr p with e | e
        · exact hp1 (by rw [e]; simp [Function.update_apply, hph])
        · exact e hp2
  · rintro ⟨i, j, i', j', h1, h2, h3, h4, h5⟩
    refine ⟨code i j, ?_, ?_⟩
    · rw [Function.update_eq_self_iff.mpr h1.symm]; exact (fcode i j).trans h4
    · have : Function.update (code i j) h true = code i' j' := by
        funext p
        by_cases hph : p = h
        · subst hph; simp [h2]
        · simp [Function.update_apply, hph, h3 p hph]
      rw [this]; exact (fcode i' j').trans h5

end Abstract

section Main
variable {n m : ℕ}

def tr (A : Fin n → Fin m → Bool) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun r => ∀ c, A r c = A i c).card
def tc (A : Fin n → Fin m → Bool) (j : Fin m) : ℕ :=
  (Finset.univ.filter fun c => ∀ r, A r c = A r j).card
def Bv (A : Fin n → Fin m → Bool) : ℕ :=
  (n - Finset.univ.sup (tr A)) + (m - Finset.univ.sup (tc A))

def Det (C : Circuit) (A : Fin n → Fin m → Bool) (T : Finset ℕ) : Prop :=
  ∀ i j i' j', (∀ w ∈ T, W C i j w = W C i' j' w) → A i j = A i' j'

def DC (n m : ℕ) (C : Circuit) (T : Finset ℕ) : Prop :=
  ∀ (i : Fin n) (j : Fin m) (x : ℕ → Bool), (∀ w ∈ T, x w = true → W C i j w = true) →
    ∃ (i' : Fin n) (j' : Fin m), ∀ w ∈ T, W C i' j' w = x w

theorem base (A : Fin n → Fin m → Bool) (C : Circuit) (hn : 0 < n) (hm : 0 < m)
    (T : Finset ℕ) (hT : ∀ w ∈ T, w < n + m) (hdet : Det C A T) :
    Bv A ≤ T.card ∧ (T.card = Bv A → DC n m C T) := by
  classical
  have hTR : (Finset.univ.filter fun r : Fin n => r.val ∈ T).card ≤ (T.filter (· < n)).card :=
    Finset.card_le_card_of_injOn (fun r => r.val)
      (by intro r hr; simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hr ⊢; exact ⟨hr, r.isLt⟩) (by intro a _ b _ h; exact Fin.ext h)
  have hTC : (Finset.univ.filter fun c : Fin m => n + c.val ∈ T).card ≤
      (T.filter (fun w => ¬ w < n)).card :=
    Finset.card_le_card_of_injOn (fun c => n + c.val)
      (by intro c hc; simp at hc ⊢; exact hc)
      (by intro a _ b _ h; apply Fin.ext; simp at h; exact h)
  have hsplit := Finset.card_filter_add_card_filter_not (s := T) (fun w => w < n)
  have hrow : n - Finset.univ.sup (tr A) ≤ (Finset.univ.filter fun r : Fin n => r.val ∈ T).card := by
    by_cases hex : ∃ r0 : Fin n, r0.val ∉ T
    · obtain ⟨r0, hr0⟩ := hex
      have hsub : (Finset.univ.filter fun r : Fin n => r.val ∉ T) ⊆
          Finset.univ.filter (fun r => ∀ c, A r c = A r0 c) := by
        intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        intro c
        apply hdet
        intro w hw
        rw [W_input _ _ _ _ (hT w hw), W_input _ _ _ _ (hT w hw)]
        have e1 : w ≠ r.val := fun e => hr (e ▸ hw)
        have e2 : w ≠ r0.val := fun e => hr0 (e ▸ hw)
        simp [e1, e2]
      have h1 := Finset.card_le_card hsub
      have h2 : (Finset.univ.filter (fun r => ∀ c, A r c = A r0 c)).card ≤
          Finset.univ.sup (tr A) := Finset.le_sup (f := tr A) (Finset.mem_univ r0)
      have h3 : (Finset.univ.filter fun r : Fin n => r.val ∈ T).card +
          (Finset.univ.filter fun r : Fin n => r.val ∉ T).card = n := by
        rw [Finset.card_filter_add_card_filter_not]; simp
      omega
    · push Not at hex
      have : (Finset.univ.filter fun r : Fin n => r.val ∈ T) = Finset.univ := by
        ext r; simp [hex r]
      rw [this, Finset.card_univ, Fintype.card_fin]; omega
  have hcol : m - Finset.univ.sup (tc A) ≤ (Finset.univ.filter fun c : Fin m => n + c.val ∈ T).card := by
    by_cases hex : ∃ c0 : Fin m, n + c0.val ∉ T
    · obtain ⟨c0, hc0⟩ := hex
      have hsub : (Finset.univ.filter fun c : Fin m => n + c.val ∉ T) ⊆
          Finset.univ.filter (fun c => ∀ r, A r c = A r c0) := by
        intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        intro r
        apply hdet
        intro w hw
        rw [W_input _ _ _ _ (hT w hw), W_input _ _ _ _ (hT w hw)]
        have e1 : w ≠ n + c.val := fun e => hc (e ▸ hw)
        have e2 : w ≠ n + c0.val := fun e => hc0 (e ▸ hw)
        simp [e1, e2]
      have h1 := Finset.card_le_card hsub
      have h2 : (Finset.univ.filter (fun c => ∀ r, A r c = A r c0)).card ≤
          Finset.univ.sup (tc A) := Finset.le_sup (f := tc A) (Finset.mem_univ c0)
      have h3 : (Finset.univ.filter fun c : Fin m => n + c.val ∈ T).card +
          (Finset.univ.filter fun c : Fin m => n + c.val ∉ T).card = m := by
        rw [Finset.card_filter_add_card_filter_not]; simp
      omega
    · push Not at hex
      have : (Finset.univ.filter fun c : Fin m => n + c.val ∈ T) = Finset.univ := by
        ext c; simp [hex c]
      rw [this, Finset.card_univ, Fintype.card_fin]; omega
  refine ⟨by unfold Bv; omega, ?_⟩
  intro htight
  unfold Bv at htight
  have hsr : 1 ≤ Finset.univ.sup (tr A) := by
    have : 1 ≤ tr A ⟨0, hn⟩ := Finset.card_pos.mpr ⟨⟨0, hn⟩, by simp⟩
    exact this.trans (Finset.le_sup (Finset.mem_univ _))
  have hsc : 1 ≤ Finset.univ.sup (tc A) := by
    have : 1 ≤ tc A ⟨0, hm⟩ := Finset.card_pos.mpr ⟨⟨0, hm⟩, by simp⟩
    exact this.trans (Finset.le_sup (Finset.mem_univ _))
  obtain ⟨r0, hr0⟩ : ∃ r0 : Fin n, r0.val ∉ T := by
    by_contra hc
    push Not at hc
    have : (Finset.univ.filter fun r : Fin n => r.val ∈ T) = Finset.univ := by
      ext r; simp [hc r]
    rw [this, Finset.card_univ, Fintype.card_fin] at hrow hTR
    omega
  obtain ⟨c0, hc0⟩ : ∃ c0 : Fin m, n + c0.val ∉ T := by
    by_contra hc
    push Not at hc
    have : (Finset.univ.filter fun c : Fin m => n + c.val ∈ T) = Finset.univ := by
      ext c; simp [hc c]
    rw [this, Finset.card_univ, Fintype.card_fin] at hcol hTC
    omega
  intro i j x hx
  refine ⟨if x i.val = true then i else r0, if x (n + j.val) = true then j else c0, ?_⟩
  intro w hw
  have hxw := hx w hw
  rw [W_input _ _ _ _ (hT w hw)] at hxw ⊢
  have e1 : w ≠ r0.val := fun e => hr0 (e ▸ hw)
  have e2 : w ≠ n + c0.val := fun e => hc0 (e ▸ hw)
  have hi := i.isLt
  have hj := j.isLt
  by_cases wi : w = i.val
  · subst wi
    have : i.val ≠ n + j.val := by omega
    have : i.val ≠ n + c0.val := by omega
    by_cases h1 : x i.val = true <;> by_cases h2 : x (n + j.val) = true <;> simp_all
  · by_cases wj : w = n + j.val
    · subst wj
      have : n + j.val ≠ r0.val := by have := r0.isLt; omega
      by_cases h1 : x i.val = true <;> by_cases h2 : x (n + j.val) = true <;> simp_all
    · have hxf : x w = false := by
        cases e : x w
        · rfl
        · have := hxw e; simp [wi, wj] at this
      rw [hxf]
      split_ifs <;> simp [wi, wj, e1, e2]

theorem gate_mem (C : Circuit) (s : ℕ) (hs : s < C.gates.length) : gateAt C s ∈ C.gates := by
  have : gateAt C s = C.gates[s] := by simp [gateAt, List.getD_eq_getElem?_getD, hs]
  rw [this]; exact List.getElem_mem hs

theorem main (A : Fin n → Fin m → Bool) (C : Circuit) (hn : 0 < n) (hm : 0 < m)
    (hRB : ReadsBack (n+m) C)
    (hg : ∀ gate ∈ C.gates, (gate.op = .and ∨ gate.op = .or) ∧ gate.inputs.length ≤ 2) :
    ∀ s, s ≤ C.gates.length → ∀ T : Finset ℕ, (∀ w ∈ T, w < n + m + s) → Det C A T →
      Bv A ≤ s + T.card ∧ (s + T.card = Bv A → DC n m C T) := by
  classical
  intro s
  induction s with
  | zero =>
    intro _ T hT hdet
    simpa using base A C hn hm T (by simpa using hT) hdet
  | succ s ih =>
    intro hs T hT hdet
    have hslt : s < C.gates.length := hs
    by_cases hw0 : n + m + s ∈ T
    · obtain ⟨hop, hlen⟩ := hg _ (gate_mem C s hslt)
      have hT' : ∀ w ∈ T.erase (n + m + s) ∪ (gateAt C s).inputs.toFinset, w < n + m + s := by
        intro w hw
        rcases Finset.mem_union.mp hw with h | h
        · obtain ⟨h1, h2⟩ := Finset.mem_erase.mp h
          have := hT w h2; omega
        · exact hRB s hslt w (List.mem_toFinset.mp h)
      have hdet' : Det C A (T.erase (n + m + s) ∪ (gateAt C s).inputs.toFinset) := by
        intro i j i' j' hag
        apply hdet
        intro w hw
        by_cases hww : w = n + m + s
        · subst hww
          rw [W_gate C hRB i j s hslt, W_gate C hRB i' j' s hslt]
          congr 1
          apply List.map_congr_left
          intro v hv
          exact hag v (Finset.mem_union_right _ (List.mem_toFinset.mpr hv))
        · exact hag w (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hww, hw⟩))
      have hIc : (gateAt C s).inputs.toFinset.card ≤ 2 :=
        (List.toFinset_card_le _).trans hlen
      have hTpos : 0 < T.card := Finset.card_pos.mpr ⟨_, hw0⟩
      have herase := Finset.card_erase_of_mem hw0
      have hui := Finset.card_union_add_card_inter (T.erase (n + m + s))
        ((gateAt C s).inputs.toFinset)
      obtain ⟨ih1, ih2⟩ := ih (by omega) _ hT' hdet'
      refine ⟨by omega, ?_⟩
      intro htight
      have hdc' := ih2 (by omega)
      have hI2 : (gateAt C s).inputs.toFinset.card = 2 := by omega
      have hint : (T.erase (n + m + s) ∩ (gateAt C s).inputs.toFinset).card = 0 := by omega
      have hdisj : ∀ w ∈ (gateAt C s).inputs.toFinset, w ∉ T.erase (n + m + s) := by
        intro w hw hw'
        have : w ∈ T.erase (n + m + s) ∩ (gateAt C s).inputs.toFinset :=
          Finset.mem_inter.mpr ⟨hw', hw⟩
        rw [Finset.card_eq_zero] at hint
        rw [hint] at this; simp at this
      obtain ⟨a, b, hab⟩ : ∃ a b, (gateAt C s).inputs = [a, b] := by
        rcases hl : (gateAt C s).inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
        · rw [hl] at hI2; simp at hI2
        · rw [hl] at hI2; simp at hI2
        · exact ⟨a, b, rfl⟩
        · rw [hl] at hlen; simp at hlen
      have haI : a ∈ (gateAt C s).inputs.toFinset := by simp [hab]
      have hbI : b ∈ (gateAt C s).inputs.toFinset := by simp [hab]
      intro i j x hx
      obtain ⟨i', j', h'⟩ := hdc' i j
        (fun w => if w ∈ (gateAt C s).inputs.toFinset then (x (n + m + s) && W C i j w) else x w)
        (by
          intro w hw hxw
          by_cases hwI : w ∈ (gateAt C s).inputs.toFinset
          · rw [if_pos hwI] at hxw
            exact (Bool.and_eq_true _ _ ▸ hxw).2
          · rw [if_neg hwI] at hxw
            rcases Finset.mem_union.mp hw with h | h
            · exact hx w (Finset.mem_of_mem_erase h) hxw
            · exact absurd h hwI)
      refine ⟨i', j', ?_⟩
      intro w hw
      by_cases hww : w = n + m + s
      · subst hww
        have ha := h' a (Finset.mem_union_right _ haI)
        have hb := h' b (Finset.mem_union_right _ hbI)
        rw [if_pos haI] at ha
        rw [if_pos hbI] at hb
        rw [W_gate C hRB i' j' s hslt, hab]
        simp only [List.map_cons, List.map_nil]
        rw [ha, hb]
        cases hx0 : x (n + m + s)
        · rcases hop with e | e <;> rw [e] <;> simp [GateOp.eval]
        · have hWt := hx _ hw hx0
          rw [W_gate C hRB i j s hslt, hab] at hWt
          simpa using hWt
      · have hmem : w ∈ T.erase (n + m + s) := Finset.mem_erase.mpr ⟨hww, hw⟩
        have hnI : w ∉ (gateAt C s).inputs.toFinset := fun h => hdisj w h hmem
        rw [h' w (Finset.mem_union_left _ hmem), if_neg hnI]
    · have hT' : ∀ w ∈ T, w < n + m + s := by
        intro w hw
        have := hT w hw
        have : w ≠ n + m + s := fun e => hw0 (e ▸ hw)
        omega
      obtain ⟨ih1, ih2⟩ := ih (by omega) T hT' hdet
      refine ⟨by omega, ?_⟩
      intro htight
      omega

end Main

end PEqualNP.Outside.L_lib_2160

open PEqualNP.Outside.L_lib_2160 in
theorem PEqualNP.Outside.L_lib_2160 : ∀ (n m k g : ℕ) (A : Fin n → Fin m → Bool),
  0 < n → 0 < m → 0 < k →
  let tr := fun i : Fin n => (Finset.univ.filter fun r => ∀ c, A r c = A i c).card
  let tc := fun j : Fin m => (Finset.univ.filter fun c => ∀ r, A r c = A r j).card
  let B := (n - Finset.univ.sup tr) + (m - Finset.univ.sup tc)
  g+k = B →
  ∀ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin k → ℕ),
    C.size ≤ g → PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m) C →
    (∀ gate ∈ C.gates, (gate.op = .and ∨ gate.op = .or) ∧ gate.inputs.length ≤ 2) →
    (∀ h, tap h < n+m+C.size) →
    let code := fun (i : Fin n) (j : Fin m) (h : Fin k) =>
      (C.wires (PEqualNP.Represents.oneEach i j)).getD (tap h) false
    (∃ f : (Fin k → Bool) → Bool, ∀ i j, f (code i j) = A i j) →
    (∀ i j (x : Fin k → Bool), (∀ h, x h = true → code i j h = true) →
      ∃ i' j', code i' j' = x) ∧
    ∃ f : (Fin k → Bool) → Bool, (∀ i j, f (code i j) = A i j) ∧
      ∀ (h : Fin k) (d : Bool),
        (∃ x : Fin k → Bool, f (Function.update x h false) = d ∧
          f (Function.update x h true) = !d) ↔
        ∃ i j i' j', code i j h = false ∧ code i' j' h = true ∧
          (∀ p, p ≠ h → code i j p = code i' j' p) ∧ A i j = d ∧ A i' j' = !d := by
  intro n m k g A hn hm hk tr tc B hB C tap hsize hRB hgates htap code hf0
  classical
  obtain ⟨f0, hf0⟩ := hf0
  have hcode : ∀ i j h, code i j h = W C i j (tap h) := fun _ _ _ => rfl
  have hdetc : ∀ i j i' j', code i j = code i' j' → A i j = A i' j' := by
    intro i j i' j' e
    rw [← hf0 i j, ← hf0 i' j', e]
  have hdetT : Det C A (Finset.univ.image tap) := by
    intro i j i' j' hag
    apply hdetc
    funext h
    rw [hcode, hcode]
    exact hag (tap h) (Finset.mem_image_of_mem _ (Finset.mem_univ h))
  obtain ⟨h1, h2⟩ := main A C hn hm hRB hgates C.gates.length le_rfl (Finset.univ.image tap)
    (by
      intro w hw
      obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp hw
      exact htap h) hdetT
  have hBv : Bv A = g + k := hB.symm
  have hTk : (Finset.univ.image tap).card ≤ k := by
    have := Finset.card_image_le (s := (Finset.univ : Finset (Fin k))) (f := tap)
    simpa using this
  have hsz : C.size = C.gates.length := rfl
  have hdcT := h2 (by omega)
  have hTk' : (Finset.univ.image tap).card = (Finset.univ : Finset (Fin k)).card := by
    simp only [Finset.card_univ, Fintype.card_fin]; omega
  have hinj := Finset.card_image_iff.mp hTk'
  have hDC : ∀ i j (x : Fin k → Bool), (∀ h, x h = true → code i j h = true) →
      ∃ i' j', code i' j' = x := by
    intro i j x hx
    obtain ⟨i', j', h'⟩ := hdcT i j (fun w => decide (∃ h, tap h = w ∧ x h = true)) (by
      intro w hw hxw
      simp only [decide_eq_true_eq] at hxw
      obtain ⟨h, rfl, hh⟩ := hxw
      rw [← hcode]; exact hx h hh)
    refine ⟨i', j', funext fun h => ?_⟩
    rw [hcode, h' (tap h) (Finset.mem_image_of_mem _ (Finset.mem_univ h))]
    cases hxh : x h
    · simp only [decide_eq_false_iff_not, not_exists, not_and]
      intro h'' e
      have : h'' = h := hinj (by simp) (by simp) e
      rw [this, hxh]; simp
    · simp only [decide_eq_true_eq]
      exact ⟨h, rfl, hxh⟩
  refine ⟨hDC, ?_⟩
  obtain ⟨f, hf1, hf2⟩ := extend code A hdetc hDC
  exact ⟨f, hf1, hf2⟩
