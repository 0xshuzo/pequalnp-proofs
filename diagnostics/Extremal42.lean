import PEqualNP.Defs

-- The 36 two-input edges and the 12 auxiliary singleton hits give the positive tests.
-- A subset of the nine retained points determines a dominating negative test: allow
-- every discarded point and every line that is not adjacent to the selected points.
-- The auxiliary outputs depend only on lines, so all point inputs are enabled there.
private theorem registeredCriterion :
    (∀ (C : PEqualNP.CircuitLowerBounds.Circuit) (n w : ℕ), PEqualNP.TopForm.IsAO2 n C →
      Monotone (fun x : Fin n → Bool => PEqualNP.BlindGate.wireValue C n x w)) →
    (let B := PEqualNP.HeptadCover.singerLines3 0
     let E := fun (q p l : Fin 13) => l ≠ 0 ∧ p ∈ PEqualNP.HeptadCover.singerLines3 l ∧
       (if q ∈ B then p = q else p ∉ B)
     ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (W : Fin 13 → ℕ), C.size ≤ 50 ∧ PEqualNP.TopForm.IsAO2 26 C ∧
       (∀ g ∈ C.gates, g.inputs.Nodup) ∧ C.output < 26 + C.size ∧
       (∀ p ∈ B, W p < 26 + C.size ∧ W p ≠ p.val) ∧
       ∀ q, let o := if q ∈ B then W q else C.output
            (∀ p l, E q p l →
              PEqualNP.BlindGate.wireValue C 26 (fun i => decide (i = Fin.natAdd 13 l ∨
                (q ∉ B ∧ i = Fin.castAdd 13 p))) o = true) ∧
            (∀ P : Finset (Fin 13), (∀ p ∈ P, p ∉ B) → (q ∈ B → P = Bᶜ) →
              PEqualNP.BlindGate.wireValue C 26 (fun i => @Fin.addCases 13 13 (fun _ => Bool)
                (fun p => decide (p ∈ P ∨ p ∈ B))
                (fun l => decide (¬ ∃ p, E q p l ∧ (p ∈ P ∨ q ∈ B))) i) o = false)) →
(∃ (x1 : PEqualNP.CircuitLowerBounds.Circuit) (x2 : Fin (13 : ℕ) → ℕ), x1.size ≤ (50 : ℕ) ∧ PEqualNP.TopForm.IsAO2 (26 : ℕ) x1 ∧ (∀ x3 ∈ x1.gates, x3.inputs.Nodup) ∧ x1.output < (26 : ℕ) + x1.size ∧ (∀ x3 ∈ PEqualNP.HeptadCover.singerLines3 (0 : Fin (13 : ℕ)), x2 x3 < (26 : ℕ) + x1.size ∧ x2 x3 ≠ ↑x3) ∧ ∀ (x3 : Fin (26 : ℕ) → Bool), (x1.eval (List.ofFn x3) = Bool.true ↔ ∃ (x4 : Fin (13 : ℕ)) (x5 : Fin (13 : ℕ)), x4 ∉ PEqualNP.HeptadCover.singerLines3 (0 : Fin (13 : ℕ)) ∧ x5 ≠ (0 : Fin (13 : ℕ)) ∧ x4 ∈ PEqualNP.HeptadCover.singerLines3 x5 ∧ x3 (Fin.castAdd (13 : ℕ) x4) = Bool.true ∧ x3 (Fin.natAdd (13 : ℕ) x5) = Bool.true) ∧ ∀ x4 ∈ PEqualNP.HeptadCover.singerLines3 (0 : Fin (13 : ℕ)), PEqualNP.BlindGate.wireValue x1 (26 : ℕ) x3 (x2 x4) = Bool.true ↔ ∃ (x6 : Fin (13 : ℕ)), x6 ≠ (0 : Fin (13 : ℕ)) ∧ x4 ∈ PEqualNP.HeptadCover.singerLines3 x6 ∧ x3 (Fin.natAdd (13 : ℕ) x6) = Bool.true) := by

  intro mono tests
  classical
  let B := PEqualNP.HeptadCover.singerLines3 0
  let E := fun (q p l : Fin 13) => l ≠ 0 ∧ p ∈ PEqualNP.HeptadCover.singerLines3 l ∧
    (if q ∈ B then p = q else p ∉ B)
  obtain ⟨C, W, hsize, hao, hnodup, hout, hW, htests⟩ := tests
  refine ⟨C, W, hsize, hao, hnodup, hout, hW, ?_⟩
  intro x
  have verify (q : Fin 13) :
      PEqualNP.BlindGate.wireValue C 26 x (if q ∈ B then W q else C.output) = true ↔
      ∃ p l, E q p l ∧ x (Fin.natAdd 13 l) = true ∧
        (q ∉ B → x (Fin.castAdd 13 p) = true) := by
    let o := if q ∈ B then W q else C.output
    obtain ⟨positive, negative⟩ := htests q
    constructor
    · intro h
      by_contra absent
      let P : Finset (Fin 13) := if q ∈ B then Bᶜ else
        Finset.univ.filter (fun p => x (Fin.castAdd 13 p) = true ∧ p ∉ B)
      have valid : ∀ p ∈ P, p ∉ B := by
        intro p hp
        by_cases hq : q ∈ B
        · simpa [P, hq] using hp
        · have hm : x (Fin.castAdd 13 p) = true ∧ p ∉ B := by simpa [P, hq] using hp
          exact hm.2
      have maximal : q ∈ B → P = Bᶜ := fun hq => by simp [P, hq]
      have up : x ≤ @Fin.addCases 13 13 (fun _ => Bool)
          (fun p : Fin 13 => decide (p ∈ P ∨ p ∈ B))
          (fun l : Fin 13 => decide (¬∃ p, E q p l ∧ (p ∈ P ∨ q ∈ B))) := by
        intro i
        induction i using @Fin.addCases 13 13 with
        | left p =>
          simp only [Fin.addCases_left]
          cases hx : x (Fin.castAdd 13 p) with
          | false => simp
          | true =>
            by_cases hb : p ∈ B
            · simp [hb]
            · by_cases hq : q ∈ B <;> simp [P, hq, hx, hb]
        | right l =>
          simp only [Fin.addCases_right]
          cases hx : x (Fin.natAdd 13 l) with
          | false => simp
          | true =>
            have no : ¬∃ p, E q p l ∧ (p ∈ P ∨ q ∈ B) := by
              rintro ⟨p, he, hP | hq⟩
              · exact absent ⟨p, l, he, hx, fun hq => by
                  have hm : x (Fin.castAdd 13 p) = true ∧ p ∉ B := by simpa [P, hq] using hP
                  exact hm.1⟩
              · exact absent ⟨p, l, he, hx, fun hn => False.elim (hn hq)⟩
            simp [no]
      have rise := mono C 26 o hao up
      change PEqualNP.BlindGate.wireValue C 26 x o = true at h
      have impossible : true ≤ false := calc
        true = _ := h.symm
        _ ≤ _ := rise
        _ = false := negative P valid maximal
      exact (by decide : ¬ true ≤ false) impossible
    · rintro ⟨p, l, he, hl, hp⟩
      have low : (fun i => decide (i = Fin.natAdd 13 l ∨
          (q ∉ B ∧ i = Fin.castAdd 13 p))) ≤ x := by
        intro i
        by_cases hi : i = Fin.natAdd 13 l ∨ (q ∉ B ∧ i = Fin.castAdd 13 p)
        · rcases hi with rfl | ⟨hq, rfl⟩
          · rw [hl]; exact Bool.le_true _
          · rw [hp hq]; exact Bool.le_true _
        · change decide _ ≤ x i
          rw [decide_eq_false hi]; exact Bool.false_le _
      have rise := mono C 26 o hao low
      apply Bool.eq_true_of_true_le
      calc
        true = _ := (positive p l he).symm
        _ ≤ _ := rise
  constructor
  · have outside : (2 : Fin 13) ∉ B := by decide
    have h := verify 2
    simp only [outside, ite_false] at h
    change PEqualNP.BlindGate.wireValue C 26 x C.output = true ↔ _
    rw [h]
    constructor
    · rintro ⟨p, l, he, hl, hp⟩
      exact ⟨p, l, by simpa [E, outside] using he.2.2, he.1, he.2.1, hp (by simp), hl⟩
    · rintro ⟨p, l, hB, h0, he, hp, hl⟩
      exact ⟨p, l, ⟨h0, he, by simpa [outside] using hB⟩, hl, fun _ => hp⟩
  · intro q hq
    change q ∈ B at hq
    have h := verify q
    simp only [hq, ite_true] at h
    rw [h]
    constructor
    · rintro ⟨p, l, he, hl, _⟩
      have eq : p = q := by simpa [hq] using he.2.2
      exact ⟨l, he.1, eq ▸ he.2.1, hl⟩
    · rintro ⟨l, hl, he, hx⟩
      exact ⟨q, l, ⟨hl, he, by simp [hq]⟩, hx, fun hn => False.elim (hn True.intro)⟩

namespace PEqualNP.Outside.L_meta_18541.Tests
open PEqualNP.CircuitLowerBounds PEqualNP.TopForm PEqualNP.BlindGate PEqualNP.HeptadCover
def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun acc g => acc ++ [g.op.eval (g.inputs.map fun i => acc.getD i false)]) w

lemma getD_snoc_eq (l : List Bool) (b : Bool) : (l ++ [b]).getD l.length false = b := by
  simp

lemma gateOp_eval_mono (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or)
    (l₁ l₂ : List Bool) (hlen : l₁.length = l₂.length)
    (hle : ∀ i, l₁.getD i false = true → l₂.getD i false = true) :
    op.eval l₁ = true → op.eval l₂ = true := by
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, List.all_eq_true, id_eq]
    intro h b hb
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    have h1 : l₁.getD i false = true := by
      have hi1 : i < l₁.length := by omega
      rw [List.getD_eq_getElem _ _ hi1]
      exact h _ (List.getElem_mem hi1)
    have h2 := hle i h1
    rwa [List.getD_eq_getElem _ _ hi] at h2
  · simp only [GateOp.eval, List.any_eq_true, id_eq]
    rintro ⟨b, hb, rfl⟩
    obtain ⟨i, hi, hbi⟩ := List.getElem_of_mem hb
    have h1 : l₁.getD i false = true := by
      rw [List.getD_eq_getElem _ _ hi]; exact hbi
    have h2 := hle i h1
    have hi2 : i < l₂.length := by omega
    rw [List.getD_eq_getElem _ _ hi2] at h2
    exact ⟨l₂[i], List.getElem_mem hi2, h2⟩

lemma wiresFrom_mono (gs : List Gate)
    (hmono : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) :
    ∀ (w₁ w₂ : List Bool), w₁.length = w₂.length →
      (∀ i, w₁.getD i false = true → w₂.getD i false = true) →
      ∀ i, (wiresFrom gs w₁).getD i false = true → (wiresFrom gs w₂).getD i false = true := by
  induction gs with
  | nil =>
    intro w₁ w₂ _ hle i hi
    exact hle i hi
  | cons g gs ih =>
    intro w₁ w₂ hlen hle i hi
    have hstep1 : wiresFrom (g :: gs) w₁ =
        wiresFrom gs (w₁ ++ [g.op.eval (g.inputs.map fun j => w₁.getD j false)]) := rfl
    have hstep2 : wiresFrom (g :: gs) w₂ =
        wiresFrom gs (w₂ ++ [g.op.eval (g.inputs.map fun j => w₂.getD j false)]) := rfl
    rw [hstep1] at hi
    rw [hstep2]
    apply ih (fun g' hg' => hmono g' (List.mem_cons_of_mem g hg')) _ _ (by simp [hlen]) _ i hi
    intro j hj
    by_cases hlt : j < w₁.length
    · rw [List.getD_append _ _ _ _ hlt] at hj
      rw [List.getD_append _ _ _ _ (by omega)]
      exact hle j hj
    · by_cases heq : j = w₁.length
      · subst heq
        rw [getD_snoc_eq] at hj
        rw [hlen, getD_snoc_eq]
        exact gateOp_eval_mono g.op (hmono g List.mem_cons_self)
          (g.inputs.map fun k => w₁.getD k false) (g.inputs.map fun k => w₂.getD k false)
          (by simp) (by
            intro t ht
            by_cases ht_lt : t < g.inputs.length
            · rw [List.getD_eq_getElem _ _ (by simpa using ht_lt)] at ht
              rw [List.getD_eq_getElem _ _ (by simpa using ht_lt)]
              simp only [List.getElem_map] at ht ⊢
              exact hle _ ht
            · rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_lt ht_lt)] at ht
              exact Bool.noConfusion ht) hj
      · rw [List.getD_eq_default _ _ (by simp; omega)] at hj
        exact Bool.noConfusion hj


theorem valueMono (C : Circuit) (n w : ℕ) (h : IsAO2 n C) :
    Monotone (fun x : Fin n → Bool => wireValue C n x w) := by
  intro x y le
  apply Bool.le_iff_imp.mpr
  apply wiresFrom_mono C.gates h.1 (List.ofFn x) (List.ofFn y) (by simp) _ w
  intro i hi
  by_cases hlt : i<n
  · rw [List.getD_eq_getElem _ _ (by simpa using hlt)] at hi ⊢
    simpa using (Bool.le_iff_imp.mp (le ⟨i,hlt⟩) (by simpa using hi))
  · rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_lt hlt)] at hi
    contradiction

abbrev I := Fin 13
abbrev V := Fin 26
def B := singerLines3 0
def E (q p l : I) := l ≠ 0 ∧ p ∈ singerLines3 l ∧ (if q ∈ B then p=q else p∉B)
instance (q p l:I) : Decidable (E q p l) := by unfold E; infer_instance

def blocked (q : I) (P : Finset I) (l : I) := ∃ p, E q p l ∧ (p∈P ∨ q∈B)
instance (q:I) (P:Finset I) (l:I) : Decidable (blocked q P l) := by unfold blocked;infer_instance

def close (q : I) (P : Finset I) := Bᶜ.filter fun p => ∀ l, E q p l → blocked q P l
def low (q p l : I) (i : V) := decide (i = Fin.natAdd 13 l ∨ (q∉B ∧ i=Fin.castAdd 13 p))
def high (q : I) (P : Finset I) (i : V) :=
  @Fin.addCases 13 13 (fun _ => Bool) (fun p => decide (p∈P ∨ p∈B)) (fun l => decide (¬blocked q P l)) i

theorem extensive {q : I} {P : Finset I} (s : P ⊆ Bᶜ) : P ⊆ close q P := by
  intro p h
  exact Finset.mem_filter.mpr ⟨s h,fun l he => ⟨p,he,Or.inl h⟩⟩

theorem sameBlocked (q : I) {P : Finset I} (s : P ⊆ Bᶜ) (l : I) :
    blocked q (close q P) l ↔ blocked q P l := by
  constructor
  · rintro ⟨p,he,hp|hq⟩
    · exact (Finset.mem_filter.mp hp).2 l he
    · exact ⟨p,he,Or.inr hq⟩
  · rintro ⟨p,he,hp|hq⟩
    · exact ⟨p,he,Or.inl (extensive s hp)⟩
    · exact ⟨p,he,Or.inr hq⟩

theorem idempotent (q : I) {P : Finset I} (s : P ⊆ Bᶜ) :
    close q (close q P) = close q P := by
  apply Finset.Subset.antisymm
  · intro p hp
    obtain ⟨hb,cond⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hb,fun l he => (sameBlocked q s l).mp (cond l he)⟩
  · exact extensive (q:=q) (Finset.filter_subset _ _)

theorem dominates (q : I) {P : Finset I} (s : P ⊆ Bᶜ) : high q P ≤ high q (close q P) := by
  intro i
  induction i using @Fin.addCases 13 13 with
  | left p =>
    simp only [high,Fin.addCases_left]
    apply Bool.le_iff_imp.mpr
    simp only [decide_eq_true_eq]
    exact Or.imp (fun hp => extensive s hp) id
  | right l =>
    simp only [high,Fin.addCases_right,sameBlocked q s l,le_refl]

def Checks (C : Circuit) (W : I → ℕ) :=
  ∀ q : I, let o := if q∈B then W q else C.output
           (∀ p l, E q p l → wireValue C 26 (low q p l) o=true) ∧
           (∀ P : Finset I, P ⊆ Bᶜ → (q∈B → P=Bᶜ) → close q P=P →
             wireValue C 26 (high q P) o=false)

def Certificate (bound : ℕ) :=
  ∃ (C : Circuit) (W : I→ℕ), C.size ≤ bound ∧ IsAO2 26 C ∧
    (∀ g∈C.gates,g.inputs.Nodup) ∧ C.output<26+C.size ∧
    (∀ p∈B, W p<26+C.size ∧ W p≠p.val) ∧ Checks C W

theorem sufficient (cert : Certificate 50) : ∃ (x1 : PEqualNP.CircuitLowerBounds.Circuit) (x2 : Fin (13 : ℕ) → ℕ), x1.size ≤ (50 : ℕ) ∧ PEqualNP.TopForm.IsAO2 (26 : ℕ) x1 ∧ (∀ x3 ∈ x1.gates, x3.inputs.Nodup) ∧ x1.output < (26 : ℕ) + x1.size ∧ (∀ x3 ∈ PEqualNP.HeptadCover.singerLines3 (0 : Fin (13 : ℕ)), x2 x3 < (26 : ℕ) + x1.size ∧ x2 x3 ≠ ↑x3) ∧ ∀ (x3 : Fin (26 : ℕ) → Bool), (x1.eval (List.ofFn x3) = Bool.true ↔ ∃ (x4 : Fin (13 : ℕ)) (x5 : Fin (13 : ℕ)), x4 ∉ PEqualNP.HeptadCover.singerLines3 (0 : Fin (13 : ℕ)) ∧ x5 ≠ (0 : Fin (13 : ℕ)) ∧ x4 ∈ PEqualNP.HeptadCover.singerLines3 x5 ∧ x3 (Fin.castAdd (13 : ℕ) x4) = Bool.true ∧ x3 (Fin.natAdd (13 : ℕ) x5) = Bool.true) ∧ ∀ x4 ∈ PEqualNP.HeptadCover.singerLines3 (0 : Fin (13 : ℕ)), PEqualNP.BlindGate.wireValue x1 (26 : ℕ) x3 (x2 x4) = Bool.true ↔ ∃ (x6 : Fin (13 : ℕ)), x6 ≠ (0 : Fin (13 : ℕ)) ∧ x4 ∈ PEqualNP.HeptadCover.singerLines3 x6 ∧ x3 (Fin.natAdd (13 : ℕ) x6) = Bool.true := by
  apply registeredCriterion valueMono
  obtain ⟨C,W,hs,hm,hn,ho,hw,ht⟩ := cert
  refine ⟨C,W,hs,hm,hn,ho,hw,?_⟩
  intro q
  obtain ⟨pos,neg⟩ := ht q
  refine ⟨pos,?_⟩
  intro P sub whole
  have ps : P ⊆ Bᶜ := fun a ha => Finset.mem_compl.mpr (sub a ha)
  have ss : close q P ⊆ Bᶜ := Finset.filter_subset _ _
  have ext := extensive (q:=q) ps
  have full : q∈B → close q P=Bᶜ := by
    intro hq
    have eq : P=Bᶜ := whole hq
    apply Finset.Subset.antisymm ss
    intro a ha
    exact ext (eq.symm ▸ ha)
  have bad := neg (close q P) ss full (idempotent q ps)
  have le : wireValue C 26 (high q P) (if q∈B then W q else C.output) ≤
      wireValue C 26 (high q (close q P)) (if q∈B then W q else C.output) :=
    valueMono C 26 _ hm (dominates q ps)
  change wireValue C 26 (high q P) (if q∈B then W q else C.output)=false
  apply Bool.eq_false_iff.mpr
  intro ht'
  exact Bool.false_ne_true (bad.symm.trans (Bool.le_iff_imp.mp le ht'))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 15000000 in
theorem closedCount : (Bᶜ.powerset.filter fun P => close 2 P=P).card = 197 := by
  decide +kernel

end PEqualNP.Outside.L_meta_18541.Tests

namespace PEqualNP.Outside.L_meta_18541.Complete

open PEqualNP.CircuitLowerBounds

def fw {α : Type} (f : List α → Gate → α) (gs : List Gate) (init : List α) : List α :=
  gs.foldl (fun w g => w ++ [f w g]) init

lemma fw_nil {α : Type} (f : List α → Gate → α) (init : List α) : fw f [] init = init := rfl

lemma fw_cons {α : Type} (f : List α → Gate → α) (g : Gate) (gs : List Gate) (init : List α) :
    fw f (g :: gs) init = fw f gs (init ++ [f init g]) := rfl

lemma fw_append {α : Type} (f : List α → Gate → α) (gs hs : List Gate) (init : List α) :
    fw f (gs ++ hs) init = fw f hs (fw f gs init) := by
  simp [fw, List.foldl_append]

lemma fw_snoc {α : Type} (f : List α → Gate → α) (gs : List Gate) (g : Gate) (init : List α) :
    fw f (gs ++ [g]) init = fw f gs init ++ [f (fw f gs init) g] := by
  rw [fw_append]; rfl

lemma fw_length {α : Type} (f : List α → Gate → α) (gs : List Gate) (init : List α) :
    (fw f gs init).length = init.length + gs.length := by
  induction gs generalizing init with
  | nil => simp [fw_nil]
  | cons g gs ih => rw [fw_cons, ih]; simp; omega

lemma fw_prefix {α : Type} (f : List α → Gate → α) (gs : List Gate) (init : List α) :
    ∃ r, fw f gs init = init ++ r := by
  induction gs generalizing init with
  | nil => exact ⟨[], by simp [fw_nil]⟩
  | cons g gs ih =>
    obtain ⟨r, hr⟩ := ih (init ++ [f init g])
    exact ⟨[f init g] ++ r, by rw [fw_cons, hr]; simp⟩

lemma getD_append_left' {α : Type} (l r : List α) (i : ℕ) (d : α) (h : i < l.length) :
    (l ++ r).getD i d = l.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

lemma getD_take' {α : Type} (l : List α) (m i : ℕ) (d : α) :
    (l.take m).getD i d = if i < m then l.getD i d else d := by
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, h]

lemma fw_take {α : Type} (f : List α → Gate → α) (gs : List Gate) (init : List α) (j : ℕ)
    (hj : j ≤ gs.length) :
    (fw f gs init).take (init.length + j) = fw f (gs.take j) init := by
  have h := List.take_append_drop j gs
  conv_lhs => rw [← h, fw_append]
  obtain ⟨r, hr⟩ := fw_prefix f (gs.drop j) (fw f (gs.take j) init)
  rw [hr]
  have hl : (fw f (gs.take j) init).length = init.length + j := by
    rw [fw_length]; simp; omega
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

lemma fw_getD_gate {α : Type} (f : List α → Gate → α) (gs : List Gate) (init : List α) (j : ℕ)
    (hj : j < gs.length) (d : α) :
    (fw f gs init).getD (init.length + j) d =
      f ((fw f gs init).take (init.length + j)) gs[j] := by
  rw [fw_take f gs init j hj.le]
  have h : gs = gs.take j ++ [gs[j]] ++ gs.drop (j + 1) := by
    simp
  conv_lhs => rw [h, fw_append, fw_snoc]
  obtain ⟨r, hr⟩ := fw_prefix f (gs.drop (j + 1)) (fw f (gs.take j) init ++ [f (fw f (gs.take j) init) gs[j]])
  rw [hr]
  have hl : (fw f (gs.take j) init).length = init.length + j := by
    rw [fw_length]; simp; omega
  rw [getD_append_left' _ _ _ _ (by simp; omega)]
  simp [List.getD_eq_getElem?_getD, hl]

open PEqualNP.MetaComplexity.NestedCover PEqualNP.ReadTwo

private def evalOne (w : List Bool) (g : Gate) := g.op.eval (g.inputs.map fun i => w.getD i false)

private theorem gate_eq {n : Nat} {C : Circuit} (ao : PEqualNP.TopForm.IsAO2 n C)
    (x : Fin n → Bool) (j : Nat) (hj : j < C.gates.length) :
    wval C x (n+j) = (gateAt C j).op.eval ((gateAt C j).inputs.map (wval C x)) := by
  have h := fw_getD_gate evalOne C.gates (List.ofFn x) j hj false
  simp only [List.length_ofFn] at h
  have hg : gateAt C j = C.gates[j] := by simp [gateAt, List.getD_eq_getElem?_getD, hj]
  change (fw evalOne C.gates (List.ofFn x)).getD (n+j) false = _
  rw [h]
  unfold evalOne
  rw [← hg]
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [getD_take', if_pos (ao.2.1 j hj i hi)]
  rfl

private theorem input {n : ℕ} (C : Circuit) (x : Fin n → Bool) (a : Fin n) : wval C x a.val = x a := by
  obtain ⟨r,hr⟩ := fw_prefix evalOne C.gates (List.ofFn x)
  change (fw evalOne C.gates (List.ofFn x)).getD a.val false = _
  rw [hr,getD_append_left' _ _ _ _ (by simpa using a.isLt)]
  simp [List.getD_eq_getElem?_getD,a.isLt]

open PEqualNP.TopForm PEqualNP.BlindGate PEqualNP.HeptadCover

open PEqualNP.TopForm PEqualNP.BlindGate
namespace Marker
def single {n : ℕ} (a : Fin n) (i : Fin n) := decide (i=a)
def outside {n : ℕ} (T : Finset (Fin n)) (i : Fin n) := decide (i∉T)
def dark {n : ℕ} (C : Circuit) (T : Finset (Fin n)) (w : ℕ) := wireValue C n (outside T) w=false
def span {n : ℕ} (C : Circuit) (T : Finset (Fin n)) (w : ℕ) :=
  T.filter (fun i=>wireValue C n (single i) w=true)
def IsOr (n : ℕ) (C : Circuit) (w : ℕ) := n ≤ w ∧ (gateAt C (w-n)).op=.or
theorem binary {n : ℕ} {C : Circuit} (hm : IsAO2 n C) {w : ℕ} (lo : n≤w) (hi : w<n+C.size) :
    ∃ a b, a<w ∧ b<w ∧
      (((gateAt C (w-n)).op=.or ∧ ∀ x, wireValue C n x w=(wireValue C n x a || wireValue C n x b)) ∨
       ((gateAt C (w-n)).op=.and ∧ ∀ x, wireValue C n x w=(wireValue C n x a && wireValue C n x b))) := by
  let j := w-n
  have hj : j<C.gates.length := by change w<n+C.gates.length at hi;dsimp [j];omega
  have ew : n+j=w := by dsimp [j];omega
  have hg : gateAt C j∈C.gates := by
    have e : gateAt C j=C.gates[j] := by simp [gateAt,List.getD_eq_getElem?_getD,hj]
    rw [e];exact List.getElem_mem hj
  have len := hm.2.2 (gateAt C j) hg
  have pair : ∃ a b,(gateAt C j).inputs=[a,b] := by
    cases h:(gateAt C j).inputs with
    | nil => simp [h] at len
    | cons a t =>
      cases t with
      | nil => simp [h] at len
      | cons b z =>
        have ll : (a::b::z).length=2 := h ▸ len
        have sl : z.length+1+1=2 := ll
        have zz : z=[] := List.length_eq_zero_iff.mp (by omega)
        subst z; exact ⟨_,_,rfl⟩
  obtain ⟨a,b,ab⟩ := pair
  refine ⟨a,b,?_,?_,?_⟩
  · rw [←ew];exact hm.2.1 j hj a (by simp [ab])
  · rw [←ew];exact hm.2.1 j hj b (by simp [ab])
  rcases hm.1 _ hg with ha|ho
  · right;refine ⟨ha,?_⟩
    intro x;have gg:=gate_eq hm x j hj
    rw [ew,ab,ha] at gg
    simpa only [PEqualNP.BlindGate.wireValue,wval,GateOp.eval,List.map_cons,List.map_nil,List.all_cons,List.all_nil,id_eq,Bool.and_true] using gg
  · left;refine ⟨ho,?_⟩
    intro x;have gg:=gate_eq hm x j hj
    rw [ew,ab,ho] at gg
    simpa only [PEqualNP.BlindGate.wireValue,wval,GateOp.eval,List.map_cons,List.map_nil,List.any_cons,List.any_nil,id_eq,Bool.or_false] using gg

theorem raw_one {n : ℕ} (C : Circuit) (T : Finset (Fin n)) {w : ℕ} (lo : w<n) :
    (span C T w).card ≤ 1 := by
  let s : Fin n := ⟨w,lo⟩
  have hs : span C T w⊆{s} := by
    intro i hi
    have a := (Finset.mem_filter.mp hi).2
    change wval C (single i) s.val=true at a
    rw [input] at a
    simpa [single,eq_comm] using a
  simpa using Finset.card_le_card hs

theorem firstOr {n : ℕ} {C : Circuit} (hm : IsAO2 n C) (T : Finset (Fin n)) (k w : ℕ)
    (k2 : 2≤k) (hi : w<n+C.size) (dw : dark C T w) (sw : k≤(span C T w).card)
    (prior : ∀ j, j<w → dark C T j → (span C T j).card<k) :
    IsOr n C w ∧ (span C T w).card ≤ 2*(k-1) := by
  have lo : n≤w := by by_contra! h; have := raw_one C T h;omega
  obtain ⟨a,b,ha,hb,(⟨op,ev⟩ | ⟨op,ev⟩)⟩ := binary hm lo hi
  · have d : dark C T a ∧ dark C T b := by
      change wireValue C n (outside T) w=false at dw
      rw [ev] at dw
      exact Bool.or_eq_false_iff.mp dw
    have ss : span C T w = span C T a ∪ span C T b := by
      ext i
      simp only [span,Finset.mem_filter,Finset.mem_union,ev,Bool.or_eq_true]
      tauto
    have av:=prior a ha d.1
    have bv:=prior b hb d.2
    refine ⟨⟨lo,op⟩,?_⟩
    rw [ss]
    have := Finset.card_union_le (span C T a) (span C T b)
    omega
  · have d : dark C T a ∨ dark C T b := by
      change wireValue C n (outside T) w=false at dw
      rw [ev] at dw
      cases h:wireValue C n (outside T) a <;> cases k':wireValue C n (outside T) b <;> simp_all [dark]
    have s : span C T w⊆span C T a ∧ span C T w⊆span C T b := by
      constructor <;> intro i hi <;> simp only [span,Finset.mem_filter,ev,Bool.and_eq_true] at hi ⊢ <;> tauto
    rcases d with d|d
    · have := Finset.card_le_card s.1;have := prior a ha d;omega
    · have := Finset.card_le_card s.2;have := prior b hb d;omega

def Eligible {n : ℕ} (C : Circuit) (T : Finset (Fin n)) (k w : ℕ) := dark C T w ∧ k≤(span C T w).card
theorem earliest {n : ℕ} {C : Circuit} (hm : IsAO2 n C) (T : Finset (Fin n)) (k t : ℕ)
    (k2 : 2≤k) (bound : t<n+C.size) (ready : Eligible C T k t) :
    ∃ w, w≤t ∧ IsOr n C w ∧ dark C T w ∧ k≤(span C T w).card ∧ (span C T w).card≤2*(k-1) := by
  classical
  have found : ∃ j, Eligible C T k j := ⟨t,ready⟩
  let w := Nat.find found
  have ok : Eligible C T k w := Nat.find_spec found
  have le : w≤t := Nat.find_min' found ready
  have early (i : ℕ) (hi : i<w) (d : dark C T i) : (span C T i).card<k := by
    by_contra! too
    have e : Eligible C T k i := ⟨d,too⟩
    have := Nat.find_min' found e
    change w ≤ i at this
    omega
  have ⟨o,up⟩ := firstOr hm T k w k2 (by omega) ok.1 ok.2 early
  exact ⟨w,le,o,ok.1,ok.2,up⟩
theorem triple {n : ℕ} {C : Circuit} (hm : IsAO2 n C) (T : Finset (Fin n)) (three : T.card=3)
    (t : ℕ) (bound : t<n+C.size) (ready : Eligible C T 3 t) :
    ∃ p m, p<m ∧ m≤t ∧ IsOr n C p ∧ IsOr n C m ∧
      dark C T p ∧ dark C T m ∧ (span C T p).card=2 ∧ span C T m=T := by
  obtain ⟨m,mt,om,dm,sem,_⟩ := earliest hm T 3 t (by decide) bound ready
  have sm : span C T m=T := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
  obtain ⟨p,pm,op,dp,sep,up⟩ := earliest hm T 2 m (by decide) (by omega) ⟨dm,by omega⟩
  have two : (span C T p).card=2 := by omega
  have ne : p≠m := by intro h;rw [h,sm,three] at two;contradiction
  exact ⟨p,m,by omega,mt,op,om,dp,dm,two,sm⟩
end Marker
end PEqualNP.Outside.L_meta_18541.Complete
namespace PEqualNP.Outside.L_meta_18541.Complete.Marker
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm PEqualNP.BlindGate PEqualNP.HeptadCover

theorem single_le {n : ℕ} {u : Fin n} {x : Fin n → Bool} (hx : x u=true) : single u ≤ x := by
  intro i
  apply Bool.le_iff_imp.mpr
  intro h;have e : i=u := by simpa [single] using h
  exact e.symm ▸ hx
theorem sandwich {n : ℕ} {C : Circuit} (hm : IsAO2 n C) {T : Finset (Fin n)} {w : ℕ}
    (d : dark C T w) (x : Fin n → Bool) :
    ((∃ i∈span C T w, x i=true) → wireValue C n x w=true) ∧
    (wireValue C n x w=true → ∃ i∈T,x i=true) := by
  have mono:=PEqualNP.Outside.L_meta_18541.Tests.valueMono C n w hm
  constructor
  · rintro ⟨i,hi,hx⟩
    exact Bool.le_iff_imp.mp (mono (single_le hx)) (Finset.mem_filter.mp hi).2
  · intro yes
    by_contra! h
    have le : x≤outside T := by
      intro i
      apply Bool.le_iff_imp.mpr
      intro xi
      have hn : i∉T := by intro hi;have := h i hi; simp_all
      simpa [outside] using hn
    have := Bool.le_iff_imp.mp (mono le) yes
    change wireValue C n (outside T) w=false at d
    simp_all
theorem distinctDark {n : ℕ} {C : Circuit} (hm : IsAO2 n C) {T U : Finset (Fin n)} {w : ℕ}
    (dis : Disjoint T U) (live : (span C T w).Nonempty) (d : dark C U w) : False := by
  obtain ⟨i,hi⟩ := live
  have ti := (Finset.mem_filter.mp hi).1
  have yes := (Finset.mem_filter.mp hi).2
  obtain ⟨j,hj,hij⟩ := (sandwich hm d (single i)).2 yes
  have eq : j=i := by simpa [single] using hij
  exact Finset.disjoint_left.mp dis ti (eq ▸ hj)

def Exact {n : ℕ} (C : Circuit) (T : Finset (Fin n)) (w : ℕ) :=
  ∀ x, wireValue C n x w=true ↔ ∃ i∈T, x i=true
theorem eligibleExact {n : ℕ} {C : Circuit} {T : Finset (Fin n)} {w : ℕ}
    (three : T.card=3) (q : Exact C T w) : Eligible C T 3 w := by
  constructor
  · change wireValue C n (outside T) w=false
    cases hv:wireValue C n (outside T) w with
    | false => rfl
    | true =>
      obtain ⟨i,hi,hh⟩ := (q _).mp hv
      simp [outside,hi] at hh
  · have h : span C T w=T := by
      ext i
      simp only [span,Finset.mem_filter,and_iff_left_iff_imp]
      intro hi
      exact (q _).mpr ⟨i,hi,by simp [single]⟩
    rw [h,three]

theorem eight {n : ℕ} {C : Circuit} (hm : IsAO2 n C) (T : Fin 4 → Finset (Fin n))
    (three : ∀ i,(T i).card=3) (dis : ∀ i j,i≠j → Disjoint (T i) (T j)) (t : Fin 4→ℕ)
    (bound : ∀ i,t i<n+C.size) (exactm : ∀ i,Exact C (T i) (t i)) :
    ∃ z : Fin 4 × Bool → ℕ, Function.Injective z ∧
      (∀ i b,z (i,b)<n+C.size ∧ IsOr n C (z (i,b)) ∧ dark C (T i) (z (i,b))) ∧
      (∀ i,z (i,false)<z (i,true) ∧ (span C (T i) (z (i,false))).card=2 ∧ span C (T i) (z (i,true))=T i) := by
  classical
  choose p m pm mt op om dp dm sz sm using
    (fun i => triple hm (T i) (three i) (t i) (bound i) (eligibleExact (three i) (exactm i)))
  let z : Fin 4 × Bool → ℕ := fun x => if x.2 then m x.1 else p x.1
  have props (i : Fin 4) (b : Bool) : z (i,b)<n+C.size ∧ IsOr n C (z (i,b)) ∧ dark C (T i) (z (i,b)) := by
    have bt := bound i;have h1:=pm i;have h2:=mt i
    cases b
    · exact ⟨by change p i<n+C.size;omega,op i,dp i⟩
    · exact ⟨by change m i<n+C.size;omega,om i,dm i⟩
  refine ⟨z,?_,props,fun i=>⟨pm i,sz i,sm i⟩⟩
  rintro ⟨i,b⟩ ⟨j,c⟩ eq
  by_cases same : i=j
  · subst j
    cases b <;> cases c <;> simp_all [z]
    all_goals have := pm i;omega
  · have live : (span C (T i) (z (i,b))).Nonempty := by
      apply Finset.card_pos.mp
      cases b
      · change 0<(span C (T i) (p i)).card;rw [sz];decide
      · change 0<(span C (T i) (m i)).card;rw [sm,three];decide
    have d := (props j c).2.2
    rw [←eq] at d
    exact False.elim (distinctDark hm (dis i j same) live d)

def incidenceGroup (p : Fin 13) : Finset (Fin 26) :=
  Finset.univ.filter (fun v => ∃ l : Fin 13,l≠0 ∧ p∈singerLines3 l ∧ v=Fin.natAdd 13 l)
def dirPoint : Fin 4 → Fin 13 := ![0,1,3,9]
theorem geom : (∀ i,dirPoint i∈singerLines3 0) ∧
    (∀ i,(incidenceGroup (dirPoint i)).card=3) ∧
    ∀ i j,i≠j → Disjoint (incidenceGroup (dirPoint i)) (incidenceGroup (dirPoint j)) := by decide +kernel
theorem fromPhysical (C : Circuit) (F : Fin 13→ℕ) (p : Fin 13)
   (law : ∀ x,wireValue C 26 x (F p)=true ↔
      ∃ l : Fin 13,l≠0 ∧ p∈singerLines3 l ∧ x (Fin.natAdd 13 l)=true) :
   Exact C (incidenceGroup p) (F p) := by
   intro x
   rw [law]
   constructor
   · rintro ⟨l,hl,he,hx⟩
     exact ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,l,hl,he,rfl⟩,hx⟩
   · rintro ⟨v,hv,hx⟩
     obtain ⟨l,hl,he,rfl⟩ := (Finset.mem_filter.mp hv).2
     exact ⟨l,hl,he,hx⟩
end PEqualNP.Outside.L_meta_18541.Complete.Marker
namespace PEqualNP.Outside.L_meta_18541.Complete.Marker
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm PEqualNP.BlindGate
abbrev Signal (n : ℕ) := (Fin n→Bool)→Bool
def sig {n : ℕ} (C : Circuit) (w : ℕ) : Signal n := fun x=>wireValue C n x w
inductive Build {n : ℕ} (base : Set (Signal n)) : ℕ → Set (Signal n) → Prop
| start : Build base 0 base
| either {k R} (h : Build base k R) (a b : Signal n) (ha : a∈R) (hb : b∈R) :
    Build base (k+1) (insert (fun x=>a x || b x) R)
| both {k R} (h : Build base k R) (a b : Signal n) (ha : a∈R) (hb : b∈R) :
    Build base (k+1) (insert (fun x=>a x && b x) R)
def grants {n : ℕ} (C : Circuit) (J : Finset ℕ) : Set (Signal n) :=
  {z | (∃ i : Fin n,z=fun x=>x i) ∨ ∃ j∈J,z=sig C (n+j)}
def price (J : Finset ℕ) (j : ℕ) := ((Finset.range j)\J).card
theorem nextIn {J : Finset ℕ} {j : ℕ} (h : j∈J) : price J (j+1)=price J j := by
  have eq : Finset.range (j+1)\J=Finset.range j\J := by
    ext x; simp only [Finset.mem_sdiff,Finset.mem_range]
    by_cases same:x=j
    · subst x;simp [h]
    · have lt : (x<j+1) ↔ x<j := by omega
      simp [lt,same]
  rw [price,eq];rfl
theorem nextOut {J : Finset ℕ} {j : ℕ} (h : j∉J) : price J (j+1)=price J j+1 := by
  have eq : Finset.range (j+1)\J=insert j (Finset.range j\J) := by
    ext x;simp only [Finset.mem_sdiff,Finset.mem_range,Finset.mem_insert]
    by_cases same:x=j
    · subst x;simp [h]
    · have lt : (x<j+1) ↔ x<j := by omega
      simp [lt,same]
  unfold price
  rw [eq,Finset.card_insert_of_notMem (by simp)]
theorem replay {n : ℕ} (C : Circuit) (hm : IsAO2 n C) (J : Finset ℕ) (t : ℕ)
    (ht : t≤C.size) : ∃ R, Build (grants C J) (price J t) R ∧
      grants C J⊆R ∧ ∀ w, w<n+t → @sig n C w ∈ R := by
  induction t with
  | zero =>
    refine ⟨grants C J,?_,fun _ h=>h,?_⟩
    · simpa [price] using (Build.start (base:=@grants n C J))
    · intro w hw
      have hw' : w<n := by omega
      left
      exact ⟨⟨w,hw'⟩,funext (fun x=>input C x ⟨w,hw'⟩)⟩
  | succ t ih =>
    obtain ⟨R,build,base,stock⟩ := ih (by omega)
    by_cases given : t∈J
    · refine ⟨R,?_,base,?_⟩
      · rw [nextIn given];exact build
      · intro w hw
        by_cases small : w<n+t
        · exact stock w small
        · have eq : w=n+t := by omega
          apply base
          exact Or.inr ⟨t,given,congrArg (fun w=>@sig n C w) eq⟩
    · obtain ⟨a,b,ha,hb,(⟨op,ev⟩ | ⟨op,ev⟩)⟩ := binary hm (by omega : n≤n+t) (by omega : n+t<n+C.size)
      · let Q : Signal n := fun x => (sig C a x || sig C b x)
        have eq : sig C (n+t)=Q := funext ev
        refine ⟨insert Q R,by rw [nextOut given];exact Build.either build _ _ (stock a ha) (stock b hb),?_,?_⟩
        · intro z hz; exact Set.mem_insert_of_mem _ (base hz)
        · intro w hw
          by_cases small : w<n+t
          · exact Set.mem_insert_of_mem _ (stock w small)
          · have nw : w=n+t := by omega
            rw [nw,eq];exact Set.mem_insert _ _
      · let Q : Signal n := fun x => (sig C a x && sig C b x)
        have eq : sig C (n+t)=Q := funext ev
        refine ⟨insert Q R,by rw [nextOut given];exact Build.both build _ _ (stock a ha) (stock b hb),?_,?_⟩
        · intro z hz; exact Set.mem_insert_of_mem _ (base hz)
        · intro w hw
          by_cases small : w<n+t
          · exact Set.mem_insert_of_mem _ (stock w small)
          · have nw : w=n+t := by omega
            rw [nw,eq];exact Set.mem_insert _ _
theorem freeEight {n : ℕ} {C : Circuit} (hm : IsAO2 n C) (cap : C.size≤50) (J : Finset ℕ)
    (slots : J.card=8) (valid : ∀ j∈J,j<C.size) (o : ℕ) (ho : o<n+C.size) :
    ∃ k≤42,∃ R,Build (@grants n C J) k R ∧ @sig n C o ∈ R := by
  obtain ⟨R,hr,_,h⟩ := replay C hm J C.size le_rfl
  have su : J⊆Finset.range C.size := fun j hj=>Finset.mem_range.mpr (valid j hj)
  have pay : price J C.size=C.size-8 := by
    rw [price,Finset.card_sdiff_of_subset su,slots,Finset.card_range]
  exact ⟨_,by omega,R,hr,h o ho⟩
end PEqualNP.Outside.L_meta_18541.Complete.Marker
namespace PEqualNP.Outside.L_meta_18541.Complete.Marker
open PEqualNP.CircuitLowerBounds PEqualNP.TopForm PEqualNP.BlindGate PEqualNP.HeptadCover

abbrev Panel (i : Fin 4) := incidenceGroup (dirPoint i)
def projected (z : Fin 4 × Bool → ℕ) : Finset ℕ :=
  Finset.univ.image (fun u=> z u-26)
def Marked42 (C : Circuit) : Prop :=
  ∃ z : Fin 4 × Bool → ℕ, Function.Injective z ∧
    (∀ i b,z (i,b)<26+C.size ∧ IsOr 26 C (z (i,b)) ∧ dark C (Panel i) (z (i,b))) ∧
    (∀ i,z (i,false)<z (i,true) ∧ (span C (Panel i) (z (i,false))).card=2 ∧ Exact C (Panel i) (z (i,true))) ∧
    ∃ k≤42,∃ R,Build (@grants 26 C (projected z)) k R ∧ @sig 26 C C.output ∈ R

theorem marked42 {C : Circuit} {F : Fin 13→ℕ} (hm : IsAO2 26 C) (cap : C.size≤50)
    (out : C.output<26+C.size)
    (ports : ∀ p∈singerLines3 0,F p<26+C.size)
    (law : ∀ p∈singerLines3 0,∀ x,wireValue C 26 x (F p)=true ↔
      ∃ l : Fin 13,l≠0 ∧ p∈singerLines3 l ∧ x (Fin.natAdd 13 l)=true) : Marked42 C := by
  classical
  obtain ⟨z,inj,props,shapes⟩ := eight hm Panel geom.2.1 geom.2.2 (fun i=>F (dirPoint i))
    (fun i=>ports _ (geom.1 i)) (fun i=>fromPhysical C F _ (law _ (geom.1 i)))
  have low (u : Fin 4 × Bool) : 26≤z u := (props u.1 u.2).2.1.1
  have high (u : Fin 4 × Bool) : z u<26+C.size := (props u.1 u.2).1
  have inj2 : Function.Injective (fun u=>z u-26) := by
    intro u v eq
    change z u-26=z v-26 at eq
    apply inj;have := low u;have := low v;omega
  have sz : (projected z).card=8 := by
    rw [projected,Finset.card_image_of_injective _ inj2]
    decide
  have valid : ∀ j∈projected z,j<C.size := by
    intro j hj
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hj
    have := low u; have := high u;omega
  refine ⟨z,inj,props,?_,freeEight hm cap _ sz valid _ out⟩
  intro i
  obtain ⟨pm,sp,sm⟩ := shapes i
  refine ⟨pm,sp,?_⟩
  intro x
  have sw:=sandwich hm (props i true).2.2 x
  rw [sm] at sw
  exact ⟨sw.2,sw.1⟩

theorem postedNecessary (h : ∃ (x1 : PEqualNP.CircuitLowerBounds.Circuit) (x2 : Fin (13 : ℕ) → ℕ), x1.size ≤ (50 : ℕ) ∧ PEqualNP.TopForm.IsAO2 (26 : ℕ) x1 ∧ (∀ x3 ∈ x1.gates, x3.inputs.Nodup) ∧ x1.output < (26 : ℕ) + x1.size ∧ (∀ x3 ∈ PEqualNP.HeptadCover.singerLines3 (0 : Fin (13 : ℕ)), x2 x3 < (26 : ℕ) + x1.size ∧ x2 x3 ≠ ↑x3) ∧ ∀ (x3 : Fin (26 : ℕ) → Bool), (x1.eval (List.ofFn x3) = Bool.true ↔ ∃ (x4 : Fin (13 : ℕ)) (x5 : Fin (13 : ℕ)), x4 ∉ PEqualNP.HeptadCover.singerLines3 (0 : Fin (13 : ℕ)) ∧ x5 ≠ (0 : Fin (13 : ℕ)) ∧ x4 ∈ PEqualNP.HeptadCover.singerLines3 x5 ∧ x3 (Fin.castAdd (13 : ℕ) x4) = Bool.true ∧ x3 (Fin.natAdd (13 : ℕ) x5) = Bool.true) ∧ ∀ x4 ∈ PEqualNP.HeptadCover.singerLines3 (0 : Fin (13 : ℕ)), PEqualNP.BlindGate.wireValue x1 (26 : ℕ) x3 (x2 x4) = Bool.true ↔ ∃ (x6 : Fin (13 : ℕ)), x6 ≠ (0 : Fin (13 : ℕ)) ∧ x4 ∈ PEqualNP.HeptadCover.singerLines3 x6 ∧ x3 (Fin.natAdd (13 : ℕ) x6) = Bool.true) : ∃ C : Circuit, Marked42 C := by
  obtain ⟨C,F,cap,hm,_,out,ports,law⟩ := h
  exact ⟨C,marked42 hm cap out (fun p hp=>(ports p hp).1) (fun p hp x=>(law x).2 p hp)⟩
end PEqualNP.Outside.L_meta_18541.Complete.Marker
namespace PEqualNP.Outside.L_meta_18541.Complete.Marker

def Toward {n : ℕ} (goal f g : Signal n) :=
  ∀ x,(goal x=true → f x=true → g x=true) ∧ (goal x=false → g x=true → f x=true)
theorem towardSelf {n : ℕ} (goal f : Signal n) : Toward goal f f :=
  fun _=>⟨fun _ h=>h,fun _ h=>h⟩
theorem towardOr {n : ℕ} {goal a b c d : Signal n} (ac : Toward goal a c) (bd : Toward goal b d) :
    Toward goal (fun x=>a x || b x) (fun x=>c x || d x) := by
  intro x
  have ha:=ac x;have hb:=bd x
  simp only [Bool.or_eq_true]
  tauto
theorem towardAnd {n : ℕ} {goal a b c d : Signal n} (ac : Toward goal a c) (bd : Toward goal b d) :
    Toward goal (fun x=>a x && b x) (fun x=>c x && d x) := by
  intro x
  have ha:=ac x;have hb:=bd x
  simp only [Bool.and_eq_true]
  tauto
def CoversToward {n : ℕ} (goal : Signal n) (R S : Set (Signal n)) :=
  ∀ f∈R,∃ g∈S,Toward goal f g
theorem coversAdd {n : ℕ} {goal a b : Signal n} {R S : Set (Signal n)}
    (cover : CoversToward goal R S) (ab : Toward goal a b) :
    CoversToward goal (insert a R) (insert b S) := by
  intro f hf
  rcases Set.mem_insert_iff.mp hf with rfl|prior
  · exact ⟨_,Set.mem_insert _ _,ab⟩
  · obtain ⟨g,hg,fg⟩ := cover f prior
    exact ⟨g,Set.mem_insert_of_mem _ hg,fg⟩
theorem changeBase {n : ℕ} {goal : Signal n} {B D R : Set (Signal n)} {k : ℕ}
    (b : Build B k R) (d : CoversToward goal B D) :
    ∃ S,Build D k S ∧ CoversToward goal R S := by
  induction b with
  | start => exact ⟨D,Build.start,d⟩
  | either h a b ha hb ih =>
    obtain ⟨S,hs,c⟩ := ih
    obtain ⟨a',ha',ca⟩ := c a ha
    obtain ⟨b',hb',cb⟩ := c b hb
    exact ⟨_,Build.either hs _ _ ha' hb',coversAdd c (towardOr ca cb)⟩
  | both h a b ha hb ih =>
    obtain ⟨S,hs,c⟩ := ih
    obtain ⟨a',ha',ca⟩ := c a ha
    obtain ⟨b',hb',cb⟩ := c b hb
    exact ⟨_,Build.both hs _ _ ha' hb',coversAdd c (towardAnd ca cb)⟩

def optimum {n : ℕ} (goal lo hi : Signal n) : Signal n :=
  fun x=>lo x || (goal x && hi x)
theorem chooseBest {n : ℕ} {goal lo hi f : Signal n} (bounds : ∀ x,
    (lo x=true → f x=true) ∧ (f x=true → hi x=true)) : Toward goal f (optimum goal lo hi) := by
  intro x;constructor
  · intro yes fx
    simp [optimum,yes,(bounds x).2 fx]
  · intro no hy
    apply (bounds x).1
    simpa [optimum,no] using hy
theorem finalGoal {n : ℕ} {goal g : Signal n} (rel : Toward goal goal g) : g=goal := by
  funext x
  obtain ⟨yes,no⟩:=rel x
  cases h:goal x <;> cases k:g x <;> simp_all
theorem transportGoal {n : ℕ} {goal : Signal n} {B D R : Set (Signal n)} {k : ℕ}
    (b : Build B k R) (g : goal∈R) (d : CoversToward goal B D) :
    ∃ S,Build D k S ∧ goal∈S := by
  obtain ⟨S,hs,c⟩:=changeBase b d
  obtain ⟨f,hf,fg⟩:=c goal g
  exact ⟨S,hs,finalGoal fg ▸ hf⟩
end PEqualNP.Outside.L_meta_18541.Complete.Marker
namespace PEqualNP.Outside.L_meta_18541.Complete.Marker
open PEqualNP.CircuitLowerBounds PEqualNP.TopForm PEqualNP.BlindGate PEqualNP.HeptadCover

def setSignal (T : Finset (Fin 26)) : Signal 26 := fun x=>decide (∃ i∈T,x i=true)
def fixedBank (goal : Signal 26) (S : Fin 4 → Finset (Fin 26)) : Set (Signal 26) :=
  {z | (∃ i : Fin 26,z=fun x=>x i) ∨ ∃ i : Fin 4,z=setSignal (Panel i) ∨
    z=optimum goal (setSignal (S i)) (setSignal (Panel i))}
def Fixed42 (goal : Signal 26) := ∃ S : Fin 4→Finset (Fin 26),
    (∀ i,S i⊆Panel i ∧ (S i).card=2) ∧ ∃ k≤42,∃ R,Build (fixedBank goal S) k R ∧ goal∈R

theorem canonical42 {C : Circuit} (hm : IsAO2 26 C) (h : Marked42 C) :
    Fixed42 (@sig 26 C C.output) := by
  obtain ⟨z,_,props,sh,k,cap,R,build,hit⟩:=h
  let S : Fin 4→Finset (Fin 26) := fun i=>span C (Panel i) (z (i,false))
  refine ⟨S,fun i=>⟨Finset.filter_subset _ _,(sh i).2.1⟩,k,cap,?_⟩
  apply transportGoal build hit
  intro f hf
  rcases hf with ⟨p,rfl⟩ | ⟨j,hj,rfl⟩
  · exact ⟨_,Or.inl ⟨_,rfl⟩,towardSelf _ _⟩
  · obtain ⟨⟨i,b⟩,_,rfl⟩ := Finset.mem_image.mp hj
    have low:= (props i b).2.1.1
    have eq : 26+(z (i,b)-26)=z (i,b) := by omega
    rw [eq]
    cases b
    · refine ⟨_,Or.inr ⟨i,Or.inr rfl⟩,chooseBest ?_⟩
      intro x
      simpa only [setSignal,decide_eq_true_eq,sig,S] using (sandwich hm (props i false).2.2 x)
    · have eq : @sig 26 C (z (i,true))=setSignal (Panel i) := by
        funext x
        have m:= (sh i).2.2 x
        change wireValue C 26 x (z (i,true))=decide _
        cases hv:wireValue C 26 x (z (i,true)) <;> simp_all
      rw [eq]
      exact ⟨_,Or.inr ⟨i,Or.inl rfl⟩,towardSelf _ _⟩

def planeSignal : Signal 26 := fun x=>decide (∃ p l : Fin 13,
  p∉singerLines3 0 ∧ l≠0 ∧ p∈singerLines3 l ∧
  x (Fin.castAdd 13 p)=true ∧ x (Fin.natAdd 13 l)=true)

theorem eval_decide (v : Bool) (P : Prop) [Decidable P] (h : v=true ↔ P) : v=decide P := by
  by_cases hp : P
  · have yes := h.mpr hp
    simp [hp,yes]
  · have nv : v≠true := fun e=>hp (h.mp e)
    cases v <;> simp_all
theorem postedFixed42 (h : ∃ (x1 : PEqualNP.CircuitLowerBounds.Circuit) (x2 : Fin (13 : ℕ) → ℕ), x1.size ≤ (50 : ℕ) ∧ PEqualNP.TopForm.IsAO2 (26 : ℕ) x1 ∧ (∀ x3 ∈ x1.gates, x3.inputs.Nodup) ∧ x1.output < (26 : ℕ) + x1.size ∧ (∀ x3 ∈ PEqualNP.HeptadCover.singerLines3 (0 : Fin (13 : ℕ)), x2 x3 < (26 : ℕ) + x1.size ∧ x2 x3 ≠ ↑x3) ∧ ∀ (x3 : Fin (26 : ℕ) → Bool), (x1.eval (List.ofFn x3) = Bool.true ↔ ∃ (x4 : Fin (13 : ℕ)) (x5 : Fin (13 : ℕ)), x4 ∉ PEqualNP.HeptadCover.singerLines3 (0 : Fin (13 : ℕ)) ∧ x5 ≠ (0 : Fin (13 : ℕ)) ∧ x4 ∈ PEqualNP.HeptadCover.singerLines3 x5 ∧ x3 (Fin.castAdd (13 : ℕ) x4) = Bool.true ∧ x3 (Fin.natAdd (13 : ℕ) x5) = Bool.true) ∧ ∀ x4 ∈ PEqualNP.HeptadCover.singerLines3 (0 : Fin (13 : ℕ)), PEqualNP.BlindGate.wireValue x1 (26 : ℕ) x3 (x2 x4) = Bool.true ↔ ∃ (x6 : Fin (13 : ℕ)), x6 ≠ (0 : Fin (13 : ℕ)) ∧ x4 ∈ PEqualNP.HeptadCover.singerLines3 x6 ∧ x3 (Fin.natAdd (13 : ℕ) x6) = Bool.true) : Fixed42 planeSignal := by
  obtain ⟨C,F,cap,hm,_,out,ports,law⟩:=h
  have full:=marked42 hm cap out (fun p hp=>(ports p hp).1) (fun p hp x=>(law x).2 p hp)
  have bound:=canonical42 hm full
  have goal : (@sig 26 C C.output)=planeSignal := by
    funext x
    have l:=(law x).1
    change C.eval (List.ofFn x)=decide _
    exact eval_decide _ _ l
  exact goal ▸ bound
end PEqualNP.Outside.L_meta_18541.Complete.Marker

namespace PEqualNP.Outside.L_meta_18541.Complete.Marker
theorem postedTestsFixed42 (h : have x1 : Finset (Fin (13 : ℕ)) := PEqualNP.HeptadCover.singerLines3 (0 : Fin (13 : ℕ)); let x2 : Fin (13 : ℕ) → Fin (13 : ℕ) → Fin (13 : ℕ) → Prop := fun (x2 x3 x4 : Fin (13 : ℕ)) => x4 ≠ (0 : Fin (13 : ℕ)) ∧ x3 ∈ PEqualNP.HeptadCover.singerLines3 x4 ∧ if x2 ∈ x1 then x3 = x2 else x3 ∉ x1; ∃ (x3 : PEqualNP.CircuitLowerBounds.Circuit) (x4 : Fin (13 : ℕ) → ℕ),   x3.size ≤ (50 : ℕ) ∧     PEqualNP.TopForm.IsAO2 (26 : ℕ) x3 ∧       (∀ x5 ∈ x3.gates, x5.inputs.Nodup) ∧         x3.output < (26 : ℕ) + x3.size ∧           (∀ x5 ∈ x1, x4 x5 < (26 : ℕ) + x3.size ∧ x4 x5 ≠ ↑x5) ∧             ∀ (x5 : Fin (13 : ℕ)),               have x6 : ℕ := if x5 ∈ x1 then x4 x5 else x3.output;               (∀ (x7 x8 : Fin (13 : ℕ)), x2 x5 x7 x8 → PEqualNP.BlindGate.wireValue x3 (26 : ℕ) (fun (x10 : Fin (26 : ℕ)) => Decidable.decide (x10 = Fin.natAdd (13 : ℕ) x8 ∨ x5 ∉ x1 ∧ x10 = Fin.castAdd (13 : ℕ) x7)) x6 = Bool.true) ∧ ∀ (x7 : Finset (Fin (13 : ℕ))), (∀ x8 ∈ x7, x8 ∉ x1) → (x5 ∈ x1 → x7 = x1ᶜ) → PEqualNP.BlindGate.wireValue x3 (26 : ℕ) (fun (x10 : Fin (26 : ℕ)) => Fin.addCases (fun (x11 : Fin (13 : ℕ)) => Decidable.decide (x11 ∈ x7 ∨ x11 ∈ x1)) (fun (x11 : Fin (13 : ℕ)) => Decidable.decide ¬∃ (x12 : Fin (13 : ℕ)), x2 x5 x12 x11 ∧ (x12 ∈ x7 ∨ x5 ∈ x1)) x10) x6 = Bool.false) : Fixed42 planeSignal :=
  postedFixed42 (registeredCriterion Tests.valueMono h)
end PEqualNP.Outside.L_meta_18541.Complete.Marker
