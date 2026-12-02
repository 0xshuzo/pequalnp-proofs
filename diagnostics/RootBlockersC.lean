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
namespace PEqualNP.Outside.L_meta_18541.Tests.Root
open PEqualNP.CircuitLowerBounds PEqualNP.TopForm PEqualNP.BlindGate PEqualNP.HeptadCover
def board (P L : Finset I) : V → Bool :=
  @Fin.addCases 13 13 (fun _=>Bool) (fun p=>decide (p∈P)) (fun l=>decide (l∈L))
def hit (P L : Finset I) := ∃ p l, p∉B ∧ l≠0 ∧ p∈singerLines3 l ∧ p∈P ∧ l∈L
def wire (C : Circuit) (w : ℕ) (P L : Finset I) := wireValue C 26 (board P L) w=true
def Factors (C : Circuit) (a b : ℕ) :=
  ∀ P L, (wire C a P L ∧ wire C b P L) ↔ hit P L
theorem physical {C : Circuit} {a b : ℕ}
    (h : ∀ x : Fin 26 → Bool, (wireValue C 26 x a=true ∧ wireValue C 26 x b=true) ↔
      ∃ (p l : Fin 13), p∉B ∧ l≠0 ∧ p∈singerLines3 l ∧ x (Fin.castAdd 13 p)=true ∧ x (Fin.natAdd 13 l)=true) :
    Factors C a b := by
  intro P L
  simpa only [wire,hit,board,Fin.addCases_left,Fin.addCases_right,decide_eq_true_eq] using h (board P L)
theorem wire_le {C : Circuit} (hm : IsAO2 26 C) (w : ℕ) {P L R S : Finset I}
    (p : P⊆R) (l : L⊆S) : wire C w P L → wire C w R S := by
  apply Bool.le_iff_imp.mp
  apply valueMono C 26 w hm
  intro i
  refine @Fin.addCases 13 13 (fun j => board P L j ≤ board R S j) (fun j => ?_) (fun j => ?_) i
  · apply Bool.le_iff_imp.mpr
    simpa [board] using (show j∈P → j∈R from fun h=>p h)
  · apply Bool.le_iff_imp.mpr
    simpa only [board,Fin.addCases_right,decide_eq_true_eq] using (show j∈L → j∈S from fun h=>l h)

theorem union_forced {C : Circuit} (hm : IsAO2 26 C) {a b : ℕ} (f : Factors C a b)
    {P L R S : Finset I} (A : wire C a P L) (D : wire C b R S) : hit (P∪R) (L∪S) :=
  (f _ _).mp ⟨wire_le hm a Finset.subset_union_left Finset.subset_union_left A,
    wire_le hm b Finset.subset_union_right Finset.subset_union_right D⟩
theorem cross {C : Circuit} (hm : IsAO2 26 C) {a b : ℕ} (f : Factors C a b)
    {P L R S : Finset I} (A : wire C a P L) (D : wire C b R S)
    (nA : ¬hit P L) (nD : ¬hit R S) : hit P S ∨ hit R L := by
  obtain ⟨p,l,hp,hl,he,hpts,hln⟩ := union_forced hm f A D
  rcases Finset.mem_union.mp hpts with r | r <;> rcases Finset.mem_union.mp hln with s | s
  · exact False.elim (nA ⟨p,l,hp,hl,he,r,s⟩)
  · exact Or.inl ⟨p,l,hp,hl,he,r,s⟩
  · exact Or.inr ⟨p,l,hp,hl,he,r,s⟩
  · exact False.elim (nD ⟨p,l,hp,hl,he,r,s⟩)

def meets (P K : Finset I) := ∀ l∈K, ∃ p∈P, p∉B ∧ p∈singerLines3 l
theorem slice {C : Circuit} (hm : IsAO2 26 C) {a b : ℕ} (f : Factors C a b)
    (K P L : Finset I) (singles : ∀ l∈K, wire C a ∅ {l}) :
    wire C b P L → hit P L ∨ meets P K := by
  intro D
  by_cases h : hit P L
  · exact Or.inl h
  · right
    intro l hl
    have ctr := cross hm f (singles l hl) D (by simp [hit]) h
    obtain ⟨p,j,hp,_,he,hpP,hj⟩ := ctr.resolve_left (by simp [hit])
    obtain rfl := Finset.mem_singleton.mp hj
    exact ⟨p,hpP,hp,he⟩
theorem sliceExact {C : Circuit} (hm : IsAO2 26 C) {a b : ℕ} (f : Factors C a b)
    (K P L : Finset I) (singles : ∀ l∈K, wire C a ∅ {l}) (miss : ¬meets P K) :
    wire C b P L ↔ hit P L :=
  ⟨fun hb=>(slice hm f K P L singles hb).resolve_right miss,fun h=>((f _ _).mpr h).2⟩

theorem maximalResidue {C : Circuit} (hm : IsAO2 26 C) {a b : ℕ} (f : Factors C a b) :
    ∀ P L, wire C b P L → ∀ R S, wire C a R S → hit (P∪R) (L∪S) := by
  intro P L D R S A
  simpa only [Finset.union_comm P R,Finset.union_comm L S] using union_forced hm f A D
end PEqualNP.Outside.L_meta_18541.Tests.Root
namespace PEqualNP.Outside.L_meta_18541.Tests.Root
open PEqualNP.CircuitLowerBounds PEqualNP.TopForm PEqualNP.HeptadCover

def dir (p : I) := Finset.univ.filter (fun l : I => l≠0 ∧ p∈singerLines3 l)
def allLines : Finset I := Finset.univ.erase 0
def blockers (K : Finset I) :=
  Bᶜ.powerset.filter (fun P => ∀ l∈K, ∃ p∈P, p∉B ∧ p∈singerLines3 l)
theorem blockMem {P K : Finset I} : P∈blockers K ↔ P⊆Bᶜ ∧ meets P K := by
  simp only [blockers,Finset.mem_filter,Finset.mem_powerset,meets]
theorem dirs : dir 0 ∪ dir 1 ∪ dir 3 ∪ dir 9=allLines := by decide +kernel
theorem floorFive : ((blockers allLines).filter (fun P=>P.card<5)).card=0 := by decide +kernel
theorem exactly54 : ((blockers allLines).filter (fun P=>P.card=5)).card=54 := by decide +kernel
theorem allResidual {C : Circuit} (hm : IsAO2 26 C) {a b : ℕ} (f : Factors C a b)
    (singles : ∀ l∈allLines, wire C a ∅ {l}) (P L : Finset I) (small : (P\B).card<5) :
    wire C b P L ↔ hit P L := by
  apply sliceExact hm f allLines P L singles
  intro h
  have pm : P\B∈blockers allLines := by
    apply blockMem.mpr
    constructor
    · intro p hp; exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hp).2
    · intro l hl
      obtain ⟨p,hp,hb,he⟩ := h l hl
      exact ⟨p,Finset.mem_sdiff.mpr ⟨hp,hb⟩,hb,he⟩
  have hmem : P\B ∈ (blockers allLines).filter (fun Q => Q.card<5) := Finset.mem_filter.mpr ⟨pm,small⟩
  have hh : ((blockers allLines).filter (fun Q=>Q.card<5)).Nonempty := ⟨P\B,hmem⟩
  have := Finset.card_pos.mpr hh
  have zero := floorFive
  omega
theorem listedThree :
    (((blockers (dir 0)).filter (fun P=>P.card=3)).card,
     ((blockers (dir 0 ∪ dir 1)).filter (fun P=>P.card=3)).card,
     ((blockers (dir 0 ∪ dir 1 ∪ dir 3)).filter (fun P=>P.card=3)).card)=(27,6,3) := by decide +kernel
end PEqualNP.Outside.L_meta_18541.Tests.Root
