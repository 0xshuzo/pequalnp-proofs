import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_18894.Mono

open PEqualNP.CircuitLowerBounds PEqualNP.TopForm PEqualNP.BlindGate

theorem foldl_mono (gs : List Gate) (hAO : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) :
    ∀ (w1 w2 : List Bool),
      w1.length = w2.length →
      (∀ i, w1.getD i false ≤ w2.getD i false) →
      ∀ i, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)]) w1).getD i false ≤
           (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)]) w2).getD i false := by
  induction gs with
  | nil => intro w1 w2 _ hle i; exact hle i
  | cons g gs ih =>
    intro w1 w2 hlen hle
    have hg := hAO g (List.mem_cons_self ..)
    have hgs : ∀ g' ∈ gs, g'.op = GateOp.and ∨ g'.op = GateOp.or :=
      fun g' hg' => hAO g' (List.mem_cons_of_mem g hg')
    have hstep : g.op.eval (g.inputs.map fun k => w1.getD k false) ≤
                 g.op.eval (g.inputs.map fun k => w2.getD k false) := by
      rcases hg with hop | hop <;> rw [hop]
      · simp only [GateOp.eval]
        cases h1 : (g.inputs.map fun k => w1.getD k false).all id
        · exact Bool.false_le _
        · have h2 : (g.inputs.map fun k => w2.getD k false).all id = true := by
            rw [List.all_eq_true] at h1 ⊢
            intro b hb
            rcases List.mem_map.mp hb with ⟨k, hk, rfl⟩
            have h1k := h1 (w1.getD k false) (List.mem_map.mpr ⟨k, hk, rfl⟩)
            have hle_k := hle k
            simp only [id] at h1k ⊢
            rw [h1k] at hle_k
            exact Bool.eq_true_of_true_le hle_k
          rw [h2]
      · simp only [GateOp.eval]
        cases h1 : (g.inputs.map fun k => w1.getD k false).any id
        · exact Bool.false_le _
        · have h2 : (g.inputs.map fun k => w2.getD k false).any id = true := by
            rw [List.any_eq_true] at h1 ⊢
            rcases h1 with ⟨b, hb, hbtrue⟩
            rcases List.mem_map.mp hb with ⟨k, hk, rfl⟩
            refine ⟨w2.getD k false, List.mem_map.mpr ⟨k, hk, rfl⟩, ?_⟩
            have hle_k := hle k
            simp only [id] at hbtrue ⊢
            rw [hbtrue] at hle_k
            exact Bool.eq_true_of_true_le hle_k
          rw [h2]
    apply ih hgs
    · simp [hlen]
    · intro i
      by_cases hi : i < w1.length
      · rw [List.getD_append _ _ _ _ hi, List.getD_append _ _ _ _ (by omega)]
        exact hle i
      · by_cases heq : i = w1.length
        · subst heq
          have h1 : (w1 ++ [g.op.eval (g.inputs.map fun k => w1.getD k false)]).getD w1.length false =
              g.op.eval (g.inputs.map fun k => w1.getD k false) := by simp [List.getD_eq_getElem?_getD]
          have h2 : (w2 ++ [g.op.eval (g.inputs.map fun k => w2.getD k false)]).getD w1.length false =
              g.op.eval (g.inputs.map fun k => w2.getD k false) := by rw [hlen]; simp [List.getD_eq_getElem?_getD]
          rw [h1, h2]
          exact hstep
        · have hge1 : (w1 ++ [g.op.eval (g.inputs.map fun k => w1.getD k false)]).length ≤ i := by simp; omega
          have hge2 : (w2 ++ [g.op.eval (g.inputs.map fun k => w2.getD k false)]).length ≤ i := by simp [← hlen]; omega
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_eq_none hge1, List.getElem?_eq_none hge2]

theorem main_proof :
    ∀ (C : PEqualNP.CircuitLowerBounds.Circuit) (n w : ℕ), PEqualNP.TopForm.IsAO2 n C →
      Monotone (fun x : Fin n → Bool => PEqualNP.BlindGate.wireValue C n x w) := by
  intro C n w hao x y hxy
  apply foldl_mono C.gates hao.1 (List.ofFn x) (List.ofFn y) (by simp)
  intro i
  by_cases hi : i < n
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, ↓reduceDIte, Option.getD_some]
    exact hxy ⟨i, hi⟩
  · have h1 : (List.ofFn x).length ≤ i := by simp; omega
    have h2 : (List.ofFn y).length ≤ i := by simp; omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h1, List.getElem?_eq_none h2]

end PEqualNP.Outside.L_meta_18894.Mono


namespace PEqualNP.Outside.L_meta_18894
open PEqualNP.HeptadCover PEqualNP.CircuitLowerBounds PEqualNP.TopForm PEqualNP.BlindGate
abbrev I := Fin 13
abbrev B := singerLines3 0
abbrev E (q p l : I) : Prop := l ≠ 0 ∧ p ∈ singerLines3 l ∧ (if q ∈ B then p=q else p∉B)
abbrev Tests (C : Circuit) (W : I → ℕ) : Prop :=
  ∀ q, let o := if q ∈ B then W q else C.output;
            (∀ p l, E q p l →
              PEqualNP.BlindGate.wireValue C 26 (fun i => decide (i = Fin.natAdd 13 l ∨
                (q ∉ B ∧ i = Fin.castAdd 13 p))) o = true) ∧
            (∀ P : Finset (Fin 13), (∀ p ∈ P, p ∉ B) → (q ∈ B → P = Bᶜ) →
              PEqualNP.BlindGate.wireValue C 26 (fun i => @Fin.addCases 13 13 (fun _ => Bool)
                (fun p => decide (p ∈ P ∨ p ∈ B))
                (fun l => decide (¬ ∃ p, E q p l ∧ (p ∈ P ∨ q ∈ B))) i) o = false)
abbrev AllInputs (C : Circuit) (W : I → ℕ) : Prop :=
  ∀ (x3 : Fin (26 : ℕ) → Bool), (C.eval (List.ofFn x3) = Bool.true ↔ ∃ (x4 : Fin (13 : ℕ)) (x5 : Fin (13 : ℕ)), x4 ∉ PEqualNP.HeptadCover.singerLines3 (0 : Fin (13 : ℕ)) ∧ x5 ≠ (0 : Fin (13 : ℕ)) ∧ x4 ∈ PEqualNP.HeptadCover.singerLines3 x5 ∧ x3 (Fin.castAdd (13 : ℕ) x4) = Bool.true ∧ x3 (Fin.natAdd (13 : ℕ) x5) = Bool.true) ∧ ∀ x4 ∈ PEqualNP.HeptadCover.singerLines3 (0 : Fin (13 : ℕ)), PEqualNP.BlindGate.wireValue C (26 : ℕ) x3 (W x4) = Bool.true ↔ ∃ (x6 : Fin (13 : ℕ)), x6 ≠ (0 : Fin (13 : ℕ)) ∧ x4 ∈ PEqualNP.HeptadCover.singerLines3 x6 ∧ x3 (Fin.natAdd (13 : ℕ) x6) = Bool.true
theorem fromTests (C : Circuit) (W : I → ℕ) (hao : IsAO2 26 C) (htests : Tests C W) : AllInputs C W := by
  classical
  have mono := Mono.main_proof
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

theorem toTests (C : Circuit) (W : I → ℕ) (h : AllInputs C W) : Tests C W := by
  classical
  intro q
  constructor
  · intro p l edge
    by_cases hq : q ∈ B
    · have heq : p=q := by simpa [E,hq] using edge.2.2
      subst p
      simp only [hq,ite_true]
      apply ((h _).2 q hq).mpr
      exact ⟨l,edge.1,edge.2.1,by simp⟩
    · simp only [hq,ite_false]
      apply ((h _).1).mpr
      exact ⟨p,l,by simpa [E,hq] using edge.2.2,edge.1,edge.2.1,by simp [hq],by simp⟩
  · intro P val maximal
    apply Bool.eq_false_iff.mpr
    intro yes
    by_cases hq : q ∈ B
    · simp only [hq,ite_true] at yes
      obtain ⟨l,hl,hql,on⟩ := ((h _).2 q hq).mp yes
      simp only [Fin.addCases_right,decide_eq_true_eq] at on
      exact on ⟨q,⟨hl,hql,by simp [hq]⟩,Or.inr True.intro⟩
    · simp only [hq,ite_false] at yes
      obtain ⟨p,l,hp,hl,hpl,px,lx⟩ := (h _).1.mp yes
      simp only [Fin.addCases_left,decide_eq_true_eq] at px
      simp only [Fin.addCases_right,decide_eq_true_eq] at lx
      exact lx ⟨p,⟨hl,hpl,by simpa [hq] using hp⟩,Or.inl (px.resolve_right hp)⟩

theorem exactTests (C : Circuit) (W : I → ℕ) (ao : IsAO2 26 C) : Tests C W ↔ AllInputs C W :=
  ⟨fromTests C W ao,toTests C W⟩
end PEqualNP.Outside.L_meta_18894
namespace PEqualNP.Outside.L_meta_18894.Charge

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

theorem countUnion {α : Type*} [DecidableEq α] (support : ℕ → Finset α)
    (paid : Finset ℕ) (m : ℕ)
    (step : ∀ w < m, 1 < (support w).card → ∃ cs : Finset ℕ,
      cs ⊆ Finset.range w ∧ support w ⊆ cs.biUnion support ∧
      cs.card ≤ 1 + (if w ∈ paid then 1 else 0))
    (roots : Finset ℕ) (hr : roots ⊆ Finset.range m) :
    (roots.biUnion support).card ≤ roots.card + ((Finset.range m) ∩ paid).card := by
  classical
  induction m generalizing roots with
  | zero =>
    have : roots = ∅ := by simpa using hr
    simp [this]
  | succ m ih =>
    have old := ih (fun w hw => step w (by omega))
    have hpre : roots.erase m ⊆ Finset.range m := by
      intro w hw
      have ⟨hne, hmem⟩ := Finset.mem_erase.mp hw
      have hlt := Finset.mem_range.mp (hr hmem)
      exact Finset.mem_range.mpr (by omega)
    have hcost : ((Finset.range (m + 1)) ∩ paid).card =
        ((Finset.range m) ∩ paid).card + (if m ∈ paid then 1 else 0) := by
      by_cases h : m ∈ paid
      · have he : Finset.range (m + 1) ∩ paid = insert m (Finset.range m ∩ paid) := by
          ext w
          by_cases hw : w = m <;> simp [Finset.range_add_one, hw, h]
        simp [he, h]
      · have he : Finset.range (m + 1) ∩ paid = Finset.range m ∩ paid := by
          ext w
          by_cases hw : w = m <;> simp [Finset.range_add_one, hw, h]
        simp [he, h]
    rw [hcost]
    by_cases hm : m ∈ roots
    · have hrins := Finset.insert_erase hm
      have hroots : (roots.erase m).card + 1 = roots.card :=
        Finset.card_erase_add_one hm
      by_cases hb : 1 < (support m).card
      · obtain ⟨cs, hcpre, hcov, hcard⟩ := step m (by omega) hb
        have hsub : roots.biUnion support ⊆ ((roots.erase m) ∪ cs).biUnion support := by
          intro a ha
          obtain ⟨w, hw, haw⟩ := Finset.mem_biUnion.mp ha
          by_cases heq : w = m
          · subst w
            obtain ⟨v, hv, hav⟩ := Finset.mem_biUnion.mp (hcov haw)
            exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_union_right _ hv, hav⟩
          · exact Finset.mem_biUnion.mpr
              ⟨w, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨heq, hw⟩), haw⟩
        have hh := old ((roots.erase m) ∪ cs) (Finset.union_subset hpre hcpre)
        have hh' := Finset.card_le_card hsub
        have hu := Finset.card_union_le (roots.erase m) cs
        omega
      · have hh := old (roots.erase m) hpre
        have he : roots.biUnion support = support m ∪ (roots.erase m).biUnion support := by
          conv_lhs => rw [← hrins]
          rw [Finset.biUnion_insert]
        rw [he]
        have hu := Finset.card_union_le (support m) ((roots.erase m).biUnion support)
        omega
    · rw [Finset.erase_eq_of_notMem hm] at hpre
      have hh := old roots hpre
      omega


abbrev V := Fin 26
def supp (C : Circuit) (base : V → Bool) (on : I → V → Bool) (w : ℕ) : Finset I :=
  if wval C base w then ∅ else Finset.univ.filter (fun z => wval C (on z) w)
lemma mem_supp (C : Circuit) (base : V → Bool) (on : I → V → Bool) (w : ℕ) (z : I) :
    z ∈ supp C base on w ↔ wval C base w = false ∧ wval C (on z) w = true := by
  cases eq : wval C base w <;> simp [supp,eq]
noncomputable def paid (C : Circuit) (base : V → Bool) (on : I → V → Bool) : Finset ℕ := by
  classical
  exact (Finset.range (26+C.size)).filter fun w =>
    26≤w ∧ (gateAt C (w-26)).op=.or ∧ 1 < (supp C base on w).card ∧
    ¬ ∃ i : Fin w, supp C base on w ⊆ supp C base on i.val
lemma paid_mem (C : Circuit) (base : V → Bool) (on : I → V → Bool) (w : ℕ) :
    w∈paid C base on ↔ w<26+C.size ∧ 26≤w ∧ (gateAt C (w-26)).op=.or ∧
    1<(supp C base on w).card ∧ ¬∃ i : Fin w,supp C base on w ⊆ supp C base on i.val := by
  classical
  simp only [paid,Finset.mem_filter,Finset.mem_range]
lemma list_two {l : List ℕ} (hl : l.length=2) : l=[l.getD 0 0,l.getD 1 0] := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩ <;> simp at hl ⊢
theorem charge (C : Circuit) (ao : IsAO2 26 C) (base : V → Bool) (on : I → V → Bool)
    (raw : ∀ w<26,(supp C base on w).card≤1) (T : Finset ℕ) (bounds : T⊆Finset.range (26+C.size)) :
    (T.biUnion (supp C base on)).card ≤ T.card+(paid C base on).card := by
  classical
  let S := supp C base on
  let U := paid C base on
  have step (w : ℕ) (hw : w<26+C.size) (large : 1<(S w).card) :
      ∃ cs : Finset ℕ, cs ⊆ Finset.range w ∧ S w ⊆ cs.biUnion S ∧ cs.card ≤ 1+(if w∈U then 1 else 0) := by
    by_cases dominated : ∃ i : Fin w, S w ⊆ S i.val
    · obtain ⟨i,sub⟩ := dominated
      exact ⟨{i.val},by simpa using i.isLt,by simpa using sub,by simp⟩
    have lo : 26≤w := by by_contra! bad; exact (Nat.not_le_of_lt large) (raw w bad)
    let j := w-26
    have jj : j<C.gates.length := by change w-26<C.size; omega
    have eqw : w=26+j := by dsimp [j];omega
    let g := gateAt C j
    have gmem : g ∈ C.gates := by simpa [g,gateAt,List.getD_eq_getElem?_getD,jj] using List.getElem_mem jj
    obtain ⟨a,b,inputs⟩ : ∃ a b, g.inputs=[a,b] := ⟨_,_,list_two (ao.2.2 g gmem)⟩
    have ha : a<w := by rw [eqw];exact ao.2.1 j jj a (by change a∈g.inputs; simp [inputs])
    have hb : b<w := by rw [eqw];exact ao.2.1 j jj b (by change b∈g.inputs; simp [inputs])
    have val (x : V → Bool) : wval C x w = g.op.eval [wval C x a,wval C x b] := by
      rw [eqw,gate_eq ao x j jj];change _ = g.op.eval _;rw [show (gateAt C j).inputs=[a,b] from inputs];rfl
    have cold : wval C base w = false := by
      cases eq : wval C base w
      · rfl
      · simp [S,supp,eq] at large
    rcases ao.1 g gmem with andop | orop
    · have below (x : ℕ) (hx : x=a ∨ x=b) (off : wval C base x=false) : S w ⊆ S x := by
        intro z hz
        have ok := ((mem_supp ..).mp hz).2
        rw [val,andop] at ok
        simp only [GateOp.eval,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] at ok
        apply (mem_supp ..).mpr
        rcases hx with rfl | rfl
        · exact ⟨off,ok.1⟩
        · exact ⟨off,ok.2⟩
      rw [val,andop] at cold
      have choice : ∃ x, x<w ∧ S w ⊆ S x := by
        cases ea : wval C base a with
        | false => exact ⟨a,ha,below a (Or.inl rfl) ea⟩
        | true =>
          have eb : wval C base b=false := by simpa [GateOp.eval,ea] using cold
          exact ⟨b,hb,below b (Or.inr rfl) eb⟩
      obtain ⟨x,hx,sub⟩ := choice
      refine ⟨{x},by simpa using hx,by simpa using sub,by simp⟩
    · have hfee : w∈U := (paid_mem ..).mpr ⟨hw,lo,orop,large,dominated⟩
      refine ⟨{a,b},?_,?_,?_⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with eq|eq
        · exact Finset.mem_range.mpr (eq ▸ ha)
        · exact Finset.mem_range.mpr ((Finset.mem_singleton.mp eq) ▸ hb)
      · rw [val,orop] at cold
        have cb : wval C base a=false ∧ wval C base b=false := by simpa [GateOp.eval] using cold
        intro z hz
        have ok := ((mem_supp ..).mp hz).2
        rw [val,orop] at ok
        have active : wval C (on z) a=true ∨ wval C (on z) b=true := by simpa [GateOp.eval] using ok
        rcases active with left|right
        · exact Finset.mem_biUnion.mpr ⟨a,by simp,(mem_supp ..).mpr ⟨cb.1,left⟩⟩
        · exact Finset.mem_biUnion.mpr ⟨b,by simp,(mem_supp ..).mpr ⟨cb.2,right⟩⟩
      · simpa [hfee] using (Finset.card_le_two (a:=a) (b:=b))
  exact (countUnion S U _ step T bounds).trans (Nat.add_le_add_left (Finset.card_le_card Finset.inter_subset_right) _)
end PEqualNP.Outside.L_meta_18894.Charge
namespace PEqualNP.Outside.L_meta_18894.Faces
open PEqualNP.CircuitLowerBounds PEqualNP.TopForm PEqualNP.HeptadCover PEqualNP.BlindGate
abbrev V := Fin 26
abbrev Flags (q l : I) : Prop := l ≠ 0 ∧ q ∈ singerLines3 l
abbrev neigh (q : I) := Finset.univ.filter (fun l : I => decide (Flags q l))
def face (q : I) (ys : I → Bool) : V → Bool := @Fin.addCases 13 13 (fun _ => Bool)
  (fun p => decide (q ∉ B ∧ p=q)) (fun l => decide (¬Flags q l) || ys l)
def selected (C : Circuit) (W : I → ℕ) (q : I) : ℕ := if q∈B then W q else C.output
theorem readLine (q l : I) (ys : I → Bool) : face q ys (Fin.natAdd 13 l) =
    (decide (¬Flags q l) || ys l) := by simp only [face,Fin.addCases_right]
theorem faceValue (C : Circuit) (W : I → ℕ) (ao : IsAO2 26 C) (h : Tests C W)
    (q : I) (ys : I → Bool) :
    wireValue C 26 (face q ys) (selected C W q)=true ↔ ∃ l : I, Flags q l ∧ ys l=true := by
  obtain ⟨m,a⟩ := fromTests C W ao h (face q ys)
  by_cases hq : q ∈ B
  · rw [selected,if_pos hq,(a q hq)]
    constructor
    · rintro ⟨l,h0,hl,live⟩
      exact ⟨l,⟨h0,hl⟩,by rw [readLine,decide_eq_false (fun e => e ⟨h0,hl⟩)] at live; exact live⟩
    · rintro ⟨l,⟨h0,hl⟩,on⟩
      exact ⟨l,h0,hl,by rw [readLine, on]; simp⟩
  · rw [selected,if_neg hq]
    change C.eval (List.ofFn (face q ys))=true ↔ _
    rw [m]
    constructor
    · rintro ⟨p,l,_,h0,hpl,live,ly⟩
      have eq : p=q := by simpa [face,hq] using live
      subst p
      exact ⟨l,⟨h0,hpl⟩,by rw [readLine,decide_eq_false (fun e => e ⟨h0,hpl⟩)] at ly; exact ly⟩
    · rintro ⟨l,⟨h0,hl⟩,on⟩
      exact ⟨q,l,hq,h0,hl,by simp [face,hq],by rw [readLine, on]; simp⟩
def zero (q : I) := face q (fun _ => false)
def one (q z : I) := face q (fun l => decide (l=z))
def line (l : I) : V → Bool := fun v => decide (v=Fin.natAdd 13 l)
def globalLines (C : Circuit) (w : ℕ) := Finset.univ.filter (fun l => wireValue C 26 (line l) w)
theorem line_le : ∀ (q l : I), ¬Flags q l → line l ≤ zero q := by decide +kernel
theorem frozen (C : Circuit) (ao : IsAO2 26 C) (w : ℕ) (q : I)
    (cold : wireValue C 26 (zero q) w=false) : globalLines C w ⊆ neigh q := by
  intro l hl
  by_contra absent
  have hn : ¬Flags q l := by simpa [neigh] using absent
  have on : wireValue C 26 (line l) w=true := by simpa [globalLines] using hl
  have le := Mono.main_proof C 26 w ao (line_le q l hn)
  change wireValue C 26 (line l) w ≤ wireValue C 26 (zero q) w at le
  rw [cold,on] at le
  exact (by decide : ¬true ≤ false) le
theorem pairOverlap : ∀ p q : I, p≠q → ((neigh p)∩(neigh q)).card≤1 := by decide +kernel
theorem oneFace (C : Circuit) (ao : IsAO2 26 C) (w : ℕ) (sz : 1<(globalLines C w).card)
    (p q : I) (hp : wireValue C 26 (zero p) w=false) (hq : wireValue C 26 (zero q) w=false) : p=q := by
  by_contra hn
  have sub : globalLines C w ⊆ neigh p ∩ neigh q :=
    fun _ h => Finset.mem_inter.mpr ⟨frozen C ao w p hp h,frozen C ao w q hq h⟩
  exact (Nat.not_le_of_lt sz) ((Finset.card_le_card sub).trans (pairOverlap p q hn))
theorem total : (Finset.univ : Finset I).sum (fun q => (neigh q).card-1) = 35 := by decide +kernel
end PEqualNP.Outside.L_meta_18894.Faces


namespace PEqualNP.Outside.L_meta_18894.Charge
open Faces PEqualNP.TopForm PEqualNP.BlindGate PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity.NestedCover

open PEqualNP.ReadTwo
def rawProbe (q : I) (i : V) := Finset.univ.filter (fun z : I => zero q i=false ∧ line z i=true)
theorem probeSmall : ∀ q : I, ∀ i : V, (rawProbe q i).card≤1 := by decide +kernel

theorem bank35 (C : Circuit) (ao : IsAO2 26 C) (v : I→ℕ)
    (valid : ∀q,v q<26+C.size)
    (cold : ∀q,wireValue C 26 (zero q) (v q)=false)
    (ones : ∀q z,wireValue C 26 (line z) (v q)=true ↔ Flags q z) : 35≤C.size := by
  classical
  let H := fun q : I => paid C (zero q) line
  have cost (q : I) : (neigh q).card-1 ≤ (H q).card := by
    have raw (w : ℕ) (hw : w<26) : (supp C (zero q) line w).card≤1 := by
      have eq : supp C (zero q) line w = rawProbe q ⟨w,hw⟩ := by
        ext z
        simp only [mem_supp,rawProbe,Finset.mem_filter,Finset.mem_univ,true_and]
        rw [input C _ ⟨w,hw⟩,input C _ ⟨w,hw⟩]
      rw [eq]
      exact probeSmall q _
    have b := charge C ao (zero q) line raw {v q} (by simpa using valid q)
    have h : supp C (zero q) line (v q) = neigh q := by
      ext z
      simp only [mem_supp,neigh,Finset.mem_filter,Finset.mem_univ,true_and,decide_eq_true_eq]
      exact ⟨fun a=>(ones q z).mp a.2,fun a=>⟨cold q,(ones q z).mpr a⟩⟩
    simp only [Finset.singleton_biUnion,Finset.card_singleton,h] at b
    change (neigh q).card-1 ≤ (paid C (zero q) line).card
    omega
  have paid_info (q : I) (w : ℕ) (hw : w∈H q) :
      wireValue C 26 (zero q) w=false ∧ 1<(globalLines C w).card := by
    have big := ((paid_mem ..).mp hw).2.2.2.1
    cases h : wireValue C 26 (zero q) w with
    | false =>
      refine ⟨rfl,?_⟩
      have eq : supp C (zero q) line w=globalLines C w := by
        ext l
        rw [mem_supp]
        have atZero : wval C (zero q) w=false := h
        simp only [atZero,true_and,globalLines,Finset.mem_filter,Finset.mem_univ] <;> rfl
      rw [←eq]
      exact big
    | true =>
      change wval C (zero q) w=true at h
      simp [supp,h] at big
  have disj : ∀ p∈(Finset.univ : Finset I),∀q∈(Finset.univ : Finset I),p≠q→Disjoint (H p) (H q) := by
    intro p _ q _ ne
    apply Finset.disjoint_left.mpr
    intro w hp hq
    have a:=paid_info p w hp
    exact ne (oneFace C ao w a.2 p q a.1 (paid_info q w hq).1)
  have sub : Finset.univ.biUnion H ⊆ Finset.Ico 26 (26+C.size) := by
    intro w hw
    obtain ⟨q,_,hq⟩ := Finset.mem_biUnion.mp hw
    have v := (paid_mem ..).mp hq
    exact Finset.mem_Ico.mpr ⟨v.2.1,v.1⟩
  calc
    35 = ∑ q : I, ((neigh q).card-1) := Faces.total.symm
    _ ≤ ∑ q : I, (H q).card := Finset.sum_le_sum fun q _=>cost q
    _ = (Finset.univ.biUnion H).card := (Finset.card_biUnion disj).symm
    _ ≤ (Finset.Ico 26 (26+C.size)).card := Finset.card_le_card sub
    _ = _ := by simp

end PEqualNP.Outside.L_meta_18894.Charge

namespace PEqualNP.Outside.L_meta_18894.Charge
open PEqualNP.ReadTwo
open PEqualNP.TopForm PEqualNP.BlindGate PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover
theorem suffixCost {n : ℕ} (D : Circuit) (ao : IsAO2 n D) (hout : D.output<n+D.size)
    (A B : Fin 18→Fin n→Bool)
    (stable : ∀ i : Fin n, (Finset.univ.filter (fun t : Fin 18 => A t i ≠ B t i)).card≤1)
    (flip : ∀t,wireValue D n (A t) D.output ≠ wireValue D n (B t) D.output) : 17≤D.size := by
  classical
  let S := fun w : ℕ => Finset.univ.filter (fun t : Fin 18 => wval D (A t) w ≠ wval D (B t) w)
  let U := Finset.Ico n (n+D.size)
  have step (w : ℕ) (hw : w<n+D.size) (large : 1 < (S w).card) :
      ∃cs : Finset ℕ, cs⊆Finset.range w ∧ S w ⊆ cs.biUnion S ∧ cs.card ≤ 1+(if w∈U then 1 else 0) := by
    by_cases old : w<n
    · have eq : S w=Finset.univ.filter (fun t : Fin 18 => A t ⟨w,old⟩ ≠ B t ⟨w,old⟩) := by
        ext t
        simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]
        rw [input D _ ⟨w,old⟩,input D _ ⟨w,old⟩]
      exact False.elim ((Nat.not_le_of_lt large) (eq ▸ stable ⟨w,old⟩))
    have lo : n≤w := by omega
    let j := w-n
    have eqw : w=n+j := by dsimp [j]; omega
    have jj : j<D.gates.length := by change j<D.size; omega
    let g := gateAt D j
    have gm : g∈D.gates := by simpa [g,gateAt,List.getD_eq_getElem?_getD,jj] using List.getElem_mem jj
    obtain ⟨a,b,ins⟩ : ∃a b,g.inputs=[a,b] := by
      have two:=ao.2.2 g gm
      generalize g.inputs=ls at *
      rcases ls with _ | ⟨a,_ | ⟨b,_|⟨c,l⟩⟩⟩ <;> simp_all
    have prior (i : ℕ) (h : i∈g.inputs) : i<w := by
      rw [eqw]
      apply ao.2.1 j jj i
      simpa [g,gateAt,List.getD_eq_getElem?_getD,jj] using h
    have act (x : Fin n→Bool) : wval D x w = g.op.eval [wval D x a,wval D x b] := by
      rw [eqw,gate_eq ao x j jj]
      change _ = g.op.eval _
      rw [show (gateAt D j).inputs=[a,b] from ins]
      rfl
    have fee : w∈U := Finset.mem_Ico.mpr ⟨lo,hw⟩
    refine ⟨{a,b},?_,?_,?_⟩
    · intro z hz
      rcases Finset.mem_insert.mp hz with eq|hs
      · rw [eq]
        exact Finset.mem_range.mpr (prior a (by simp [ins]))
      · rw [Finset.mem_singleton.mp hs]
        exact Finset.mem_range.mpr (prior b (by simp [ins]))
    · intro t ht
      have neq := (Finset.mem_filter.mp ht).2
      rw [act,act] at neq
      by_cases ha : wval D (A t) a=wval D (B t) a
      · have hn : wval D (A t) b ≠ wval D (B t) b := fun hb => neq (by simp only [ha,hb])
        exact Finset.mem_biUnion.mpr ⟨b,by simp,Finset.mem_filter.mpr ⟨by simp,hn⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨a,by simp,Finset.mem_filter.mpr ⟨by simp,ha⟩⟩
    · simpa [fee] using (Finset.card_le_two (a:=a) (b:=b))
  have k:=countUnion S U (n+D.size) step {D.output} (by simpa using hout)
  have h : S D.output=Finset.univ := by
    ext t
    simp only [S,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
    exact flip t
  have cap := Finset.card_le_card (Finset.inter_subset_right : Finset.range (n+D.size) ∩U ⊆U)
  have vu : U.card=D.size := by simp [U]
  simp only [Finset.singleton_biUnion,Finset.card_singleton,h,Finset.card_univ,Fintype.card_fin] at k
  omega
end PEqualNP.Outside.L_meta_18894.Charge

namespace AffineProbes18894
open PEqualNP.HeptadCover
abbrev L := Fin 13
abbrev P := Fin 9
abbrev Lines := Finset L
abbrev Points := Finset P
def point : P→L := ![2,4,5,6,7,8,10,11,12]
def dir : Fin 4→L := ![0,1,3,9]
def ns (p : L) := Finset.univ.filter (fun l : L=>l≠0 ∧ p∈singerLines3 l)
def pan (d : Fin 4) := ns (dir d)
abbrev Board := Points × Lines
def goal (b : Board) := decide (∃p∈b.1, ((ns (point p)) ∩ b.2).Nonempty)
def pi (t : Fin 18) : P := ⟨t.val%9, Nat.mod_lt _ (by decide)⟩
def pair (t : Fin 18) (on : Bool) : Board :=
  if t.val<9 then (if on then {pi t} else ∅,pan 0)
  else ({pi t},if on then Finset.univ else (ns (point (pi t)))ᶜ)
def first (b : Board) (i : Fin 18) : Bool :=
  if i.val<9 then decide (pi i∈b.1) else decide (((ns (point (pi i))) ∩ b.2).Nonempty)
def force (d : Fin 4) (b : Board) := ((pan d)∩b.2).card
set_option maxHeartbeats 3000000 in
theorem data : ∀t : Fin 18,
    goal (pair t false)=false ∧ goal (pair t true)=true ∧
    (∀j : Fin 18,j≠t → first (pair t false) j=first (pair t true) j) ∧
    (∀d : Fin 4,(force d (pair t false)=0 ∧ force d (pair t true)=0) ∨
        (2≤force d (pair t false) ∧ 2≤force d (pair t true))) := by decide +kernel

def extraDir (j : Fin 8) : Fin 4 := ⟨j.val/2,by omega⟩
def signal (extra : Fin 8→Board→Bool) (b : Board) (i : Fin 26) : Bool :=
  if h : i.val<18 then first b ⟨i.val,h⟩ else extra ⟨i.val-18,by omega⟩ b
def closed (extra : Fin 8→Board→Bool) :=
  ∀j b,(force (extraDir j) b=0 → extra j b=false) ∧
       (2≤force (extraDir j) b → extra j b=true)

theorem stable (extra : Fin 8→Board→Bool) (he : closed extra) (i : Fin 26) :
    (Finset.univ.filter (fun t : Fin 18 => signal extra (pair t false) i ≠ signal extra (pair t true) i)).card≤1 := by
  classical
  by_cases hi : i.val<18
  · let u : Fin 18 := ⟨i.val,hi⟩
    calc
      _ ≤ ({u} : Finset (Fin 18)).card := Finset.card_le_card (by
        intro t ht
        apply Finset.mem_singleton.mpr
        by_contra ne
        apply (Finset.mem_filter.mp ht).2
        simpa [signal,hi,u] using (data t).2.2.1 u (Ne.symm ne))
      _ = _ := by simp
  · have z : (Finset.univ.filter (fun t : Fin 18 => signal extra (pair t false) i ≠ signal extra (pair t true) i))=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      apply (Finset.mem_filter.mp ht).2
      let j : Fin 8 := ⟨i.val-18,by omega⟩
      simp only [signal,hi,dif_neg,↓reduceDIte]
      change extra j _=extra j _
      rcases (data t).2.2.2 (extraDir j) with ⟨a,b⟩|⟨a,b⟩
      · exact ((he j _).1 a).trans ((he j _).1 b).symm
      · exact ((he j _).2 a).trans ((he j _).2 b).symm
    simp [z]
end AffineProbes18894

namespace AffineProbes18894
open PEqualNP.TopForm PEqualNP.BlindGate PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_meta_18894 PEqualNP.Outside.L_meta_18894.Charge
theorem suffix17 (D : Circuit) (ao : IsAO2 26 D) (out : D.output<26+D.size)
    (extra : Fin 8→Board→Bool) (he : closed extra)
    (calcG : ∀b,wireValue D 26 (signal extra b) D.output=goal b) : 17≤D.size := by
  apply suffixCost D ao out (fun t=>signal extra (pair t false)) (fun t=>signal extra (pair t true)) (stable extra he)
  intro t
  rw [calcG,calcG,(data t).1,(data t).2.1]
  decide
theorem twoStage52 (C D : Circuit) (ac : IsAO2 26 C) (ad : IsAO2 26 D)
    (v : I→ℕ) (valid : ∀q,v q<26+C.size)
    (cold : ∀q,wireValue C 26 (Faces.zero q) (v q)=false)
    (ones : ∀q z,wireValue C 26 (Faces.line z) (v q)=true ↔ Faces.Flags q z)
    (out : D.output<26+D.size) (extra : Fin 8→Board→Bool) (he : closed extra)
    (calcG : ∀b,wireValue D 26 (signal extra b) D.output=goal b) :
    52≤C.size+D.size := by
  have a:=bank35 C ac v valid cold ones
  have b:=suffix17 D ad out extra he calcG
  omega
end AffineProbes18894

namespace PEqualNP.Outside.L_meta_18894.Charge
open Faces PEqualNP.TopForm PEqualNP.BlindGate PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity.NestedCover PEqualNP.ReadTwo

theorem grouped (C : Circuit) (ao : IsAO2 26 C) (R : I→Finset ℕ)
    (W : I→Finset I) (valid : ∀q,R q⊆Finset.range (26+C.size))
    (cover : ∀q,W q ⊆ (R q).biUnion (supp C (zero q) line)) :
    (∑q : I,(W q).card) ≤ (∑q : I,(R q).card)+C.size := by
  classical
  let H := fun q : I=>paid C (zero q) line
  have pinfo (q : I) (w : ℕ) (hw : w∈H q) :
      wireValue C 26 (zero q) w=false ∧ 1<(globalLines C w).card := by
    have big:=((paid_mem ..).mp hw).2.2.2.1
    cases h : wireValue C 26 (zero q) w with
    | false =>
      refine ⟨rfl,?_⟩
      have eq : supp C (zero q) line w=globalLines C w := by
        ext l
        rw [mem_supp]
        have atZero : wval C (zero q) w=false := h
        simp only [atZero,true_and,globalLines,Finset.mem_filter,Finset.mem_univ] <;> rfl
      rw [←eq]
      exact big
    | true =>
      change wval C (zero q) w=true at h
      simp [supp,h] at big
  have disj : ∀p∈(Finset.univ : Finset I),∀q∈(Finset.univ : Finset I),p≠q→Disjoint (H p) (H q) := by
    intro p _ q _ ne
    apply Finset.disjoint_left.mpr
    intro w hp hq
    exact ne (oneFace C ao w (pinfo p w hp).2 p q (pinfo p w hp).1 (pinfo q w hq).1)
  have sub : Finset.univ.biUnion H ⊆ Finset.Ico 26 (26+C.size) := by
    intro w hw
    obtain ⟨q,_,hq⟩:=Finset.mem_biUnion.mp hw
    have v:=(paid_mem ..).mp hq
    exact Finset.mem_Ico.mpr ⟨v.2.1,v.1⟩
  have hcost : (∑q : I,(H q).card) ≤ C.size := by
    rw [←Finset.card_biUnion disj]
    simpa using Finset.card_le_card sub
  have per (q : I) : (W q).card ≤ (R q).card + (H q).card := by
    have raw (w : ℕ) (hw : w<26) : (supp C (zero q) line w).card≤1 := by
      have eq : supp C (zero q) line w = rawProbe q ⟨w,hw⟩ := by
        ext z
        simp only [mem_supp,rawProbe,Finset.mem_filter,Finset.mem_univ,true_and]
        rw [input C _ ⟨w,hw⟩,input C _ ⟨w,hw⟩]
      rw [eq]
      exact probeSmall q _
    exact (Finset.card_le_card (cover q)).trans (charge C ao _ _ raw _ (valid q))
  exact (Finset.sum_le_sum (s:=Finset.univ) (fun q _ => per q)).trans
    (by rw [Finset.sum_add_distrib]; omega)

def affFlags := (Finset.univ : Finset (I×I)).filter (fun e=>e.1∉B ∧ Flags e.1 e.2)
def affCols (l : I) := Finset.univ.filter (fun p : I=>p∉B ∧ Flags p l)
theorem affineData : affFlags.card=36 ∧ ∀l,(affCols l).card≤3 := by decide +kernel
def target (R : Finset I) (p : I) := if p∈B then ∅ else (neigh p)\R

theorem erasedPrice (C : Circuit) (ao : IsAO2 26 C) (Z : Finset I) (W : I→Finset ℕ)
    (valid : ∀ q,W q⊆Finset.range (26+C.size))
    (cover : ∀q,target Z q ⊆ (W q).biUnion (supp C (zero q) line)) :
    36 ≤ C.size + (∑q : I, (W q).card) + 3*Z.card := by
  classical
  let A := fun p : I=>({p} : Finset I) ×ˢ target Z p
  let D := fun l : I=>affCols l ×ˢ ({l} : Finset I)
  have sub : affFlags ⊆ Finset.univ.biUnion A ∪ Z.biUnion D := by
    intro e he
    obtain ⟨p,l⟩:=e
    obtain ⟨hp,hl⟩:=(Finset.mem_filter.mp he).2
    by_cases h:l∈Z
    · apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      exact ⟨l,h,Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨by simp,hp,hl⟩,by simp⟩⟩
    · apply Finset.mem_union_left
      apply Finset.mem_biUnion.mpr
      refine ⟨p,Finset.mem_univ _,Finset.mem_product.mpr ⟨by simp,?_⟩⟩
      simp [target,hp,neigh,h,hl]
  have aa : (Finset.univ.biUnion A).card ≤ ∑q : I,(target Z q).card := by
    simpa [A] using (Finset.card_biUnion_le (s:=Finset.univ) (t:=A))
  have dd : (Z.biUnion D).card ≤ 3*Z.card := by
    calc
      _ ≤ ∑ l∈Z,(D l).card := Finset.card_biUnion_le
      _ ≤ ∑ _l∈Z,3 := Finset.sum_le_sum fun l _=>by simpa [D] using affineData.2 l
      _ = _ := by simp [Nat.mul_comm]
  have n:=(Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [affineData.1] at n
  have cc:=grouped C ao W (target Z) valid cover
  omega
end PEqualNP.Outside.L_meta_18894.Charge
