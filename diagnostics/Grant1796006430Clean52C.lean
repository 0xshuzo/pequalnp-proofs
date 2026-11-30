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

namespace PEqualNP.Outside.L_meta_18894.Complete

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

private lemma read_old (D : Circuit) (G : List Gate) (o : ℕ) (x : Fin 26 → Bool) (i : ℕ)
    (hi : i < 26 + D.size) :
    wireValue ⟨D.gates ++ G,o⟩ 26 x i = wireValue D 26 x i := by
  change (fw evalOne (D.gates ++ G) (List.ofFn x)).getD i false = _
  rw [fw_append]
  obtain ⟨t,e⟩ := fw_prefix evalOne G (fw evalOne D.gates (List.ofFn x))
  rw [e,getD_append_left' _ _ _ _ (by simpa [fw_length,Circuit.size] using hi)]
  rfl

private lemma extend (D : Circuit) (G : List Gate) (o : ℕ) (base : IsAO2 26 D)
    (ops : ∀ g ∈ G, g.op = .and ∨ g.op = .or)
    (size : ∀ g ∈ G, g.inputs.length = 2)
    (back : ∀ (j : ℕ) (hj : j < G.length), ∀ i ∈ G[j].inputs, i < 26+D.size+j) :
    IsAO2 26 ⟨D.gates ++ G,o⟩ := by
  refine ⟨?_,?_,?_⟩
  · intro g hg
    exact (List.mem_append.mp hg).elim (base.1 g) (ops g)
  · intro j hj i hi
    have jgood : j < (D.gates ++ G).length := hj
    rw [show gateAt ⟨D.gates ++ G,o⟩ j = (D.gates ++ G)[j] from by
      change (D.gates ++ G).getD j _ = _
      rw [List.getD_eq_getElem?_getD,getElem?_pos (D.gates ++ G) j jgood,Option.getD_some]] at hi
    by_cases before : j < D.gates.length
    · rw [List.getElem_append_left before] at hi
      apply base.2.1 j before i
      simpa [gateAt,List.getD_eq_getElem?_getD,before] using hi
    · rw [List.getElem_append_right (by omega : D.gates.length ≤ j)] at hi
      have h := back (j-D.gates.length) (by simp at hj; omega) i hi
      simp only [Circuit.size] at h
      omega
  · intro g hg
    exact (List.mem_append.mp hg).elim (base.2.2 g) (size g)

private lemma read_gate (D : Circuit) (G : List Gate) (o j a b : ℕ) (op : GateOp)
    (legal : IsAO2 26 ⟨D.gates ++ G,o⟩) (hj : j < G.length) (e : G[j] = ⟨op,[a,b]⟩)
    (x : Fin 26 → Bool) :
    wireValue ⟨D.gates ++ G,o⟩ 26 x (26+D.size+j) =
      op.eval [wireValue ⟨D.gates ++ G,o⟩ 26 x a,wireValue ⟨D.gates ++ G,o⟩ 26 x b] := by
  let C : Circuit := ⟨D.gates ++ G,o⟩
  have hi : D.size+j < C.gates.length := by simp [C,Circuit.size]; omega
  have hg : gateAt C (D.size+j) = ⟨op,[a,b]⟩ := by
    rw [show gateAt C (D.size+j) = C.gates[D.size+j] from by
      simp [gateAt,List.getD_eq_getElem?_getD,hi]]
    change (D.gates ++ G)[D.size+j] = _
    rw [List.getElem_append_right (show D.gates.length ≤ D.size+j from Nat.le_add_right ..)]
    simpa only [Circuit.size,Nat.add_sub_cancel_left] using e
  have h := gate_eq legal x (D.size+j) hi
  rw [hg] at h
  simpa only [PEqualNP.BlindGate.wireValue,wval,Nat.add_assoc,List.map_cons,List.map_nil] using h


abbrev I := Fin 13
abbrev V := Fin 26
def Suffix (D : Circuit) (d : I → ℕ) : List Gate :=
  let k := 26+D.size
  [⟨.and,[0,d 0]⟩,⟨.and,[1,d 1]⟩,⟨.and,[3,d 3]⟩,⟨.and,[9,d 9]⟩,
   ⟨.or,[k,k+1]⟩,⟨.or,[k+2,k+3]⟩,⟨.or,[k+4,k+5]⟩,⟨.or,[D.output,k+6]⟩]
def close (D : Circuit) (d : I → ℕ) : Circuit := ⟨D.gates ++ Suffix D d,26+D.size+7⟩
def Main (x : V → Bool) := ∃ p l : I, p ∉ singerLines3 0 ∧ l ≠ 0 ∧ p ∈ singerLines3 l ∧
    x (Fin.castAdd 13 p)=true ∧ x (Fin.natAdd 13 l)=true
def Port (p : I) (x : V → Bool) := ∃ l : I, l ≠ 0 ∧ p ∈ singerLines3 l ∧ x (Fin.natAdd 13 l)=true
def Full (x : V → Bool) := ∃ p l : I, l ≠ 0 ∧ p ∈ singerLines3 l ∧
    x (Fin.castAdd 13 p)=true ∧ x (Fin.natAdd 13 l)=true
instance (p : I) (x : V → Bool) : Decidable (Port p x) := by unfold Port;infer_instance
instance (x : V → Bool) : Decidable (Full x) := by unfold Full;infer_instance
instance (x : V → Bool) : Decidable (Main x) := by unfold Main;infer_instance
def Outputs (D : Circuit) (d : I → ℕ) := ∀ x : V → Bool,
    (D.eval (List.ofFn x)=true ↔ Main x) ∧ ∀ p ∈ singerLines3 0, (wireValue D 26 x (d p)=true ↔ Port p x)
def Bounds (D : Circuit) (d : I → ℕ) := D.output<26+D.size ∧
    ∀ p ∈ singerLines3 0, d p<26+D.size ∧ d p ≠ p.val
def Cell (d : I → ℕ) (D : Circuit) (p : I) (x : V → Bool) :=
    x (Fin.castAdd 13 p) && wireValue D 26 x (d p)
theorem semantics {D : Circuit} {d : I → ℕ} (o : Outputs D d) (x : V → Bool) :
    Full x ↔ D.eval (List.ofFn x)=true ∨ ∃ p ∈ singerLines3 0, Cell d D p x=true := by
  obtain ⟨main,ports⟩ := o x
  rw [main]
  constructor
  · rintro ⟨p,l,hw,hinc,hp,hl⟩
    by_cases b : p ∈ singerLines3 0
    · exact Or.inr ⟨p,b,Bool.and_eq_true_iff.mpr ⟨hp,(ports p b).mpr ⟨l,hw,hinc,hl⟩⟩⟩
    · exact Or.inl ⟨p,l,b,hw,hinc,hp,hl⟩
  · rintro (⟨p,l,_,hw,hi,hp,hl⟩ | ⟨p,b,h⟩)
    · exact ⟨p,l,hw,hi,hp,hl⟩
    · obtain ⟨hp,ht⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨l,hw,hi,hl⟩ := (ports p b).mp ht
      exact ⟨p,l,hw,hi,hp,hl⟩
theorem completed (D : Circuit) (d : I → ℕ) (ao : IsAO2 26 D) (nod : ∀ g∈D.gates,g.inputs.Nodup)
    (bounds : Bounds D d) (outs : Outputs D d) :
    let C:=close D d
    IsAO2 26 C ∧ (∀ g∈C.gates,g.inputs.Nodup) ∧ C.size = D.size+8 ∧
    (∀ x, C.eval (List.ofFn x)=true ↔ Full x) ∧
    ∀ x : V → Bool, ∀ j : Fin 4, wireValue C 26 x (26+D.size+j.val) =
      Cell d D (([0,1,3,9] : List I).getD j.val 0) x := by
  let C:=close D d
  let G:=Suffix D d
  let k:=26+D.size
  obtain ⟨out,ports⟩ := bounds
  have a0 := ports 0 (by decide)
  have a1 := ports 1 (by decide)
  have a3 := ports 3 (by decide)
  have a9 := ports 9 (by decide)

  have len : G.length = 8 := rfl
  have legal : IsAO2 26 C := by
    apply extend D G _ ao
    · intro g hg
      simp only [G,Suffix,List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
    · intro g hg
      simp only [G,Suffix,List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    · intro j hj
      have hh : j<8 := by simpa only [len] using hj
      interval_cases j <;> simp [G,Suffix,List.mem_cons] <;> omega
  have ev (x : V → Bool) :
      (C.eval (List.ofFn x)=true ↔ Full x) ∧
      ∀ j : Fin 4, wireValue C 26 x (k+j.val) = Cell d D (([0,1,3,9]:List I).getD j.val 0) x := by
    have old (i : ℕ) (hi : i<k) : wireValue C 26 x i = wireValue D 26 x i := read_old D G _ x i hi
    have inp (i : V) : wireValue C 26 x i.val=x i := input C x i
    have g0 : wireValue C 26 x (k+0) = GateOp.and.eval [wireValue C 26 x (0),wireValue C 26 x (d 0)] := read_gate D G _ 0 (0) (d 0) .and legal (by rw [len]; decide) rfl x
    have cast0 : Fin.castAdd 13 (0 : I) = (0 : V) := by decide
    have i0 : wireValue C 26 x 0=x 0 := inp 0
    have e0 : wireValue C 26 x (k+0)=Cell d D 0 x := by simpa only [Cell,cast0,i0,old _ a0.1,GateOp.eval,List.all_cons,List.all_nil,id,Bool.and_true] using g0
    have g1 : wireValue C 26 x (k+1) = GateOp.and.eval [wireValue C 26 x (1),wireValue C 26 x (d 1)] := read_gate D G _ 1 (1) (d 1) .and legal (by rw [len]; decide) rfl x
    have cast1 : Fin.castAdd 13 (1 : I) = (1 : V) := by decide
    have i1 : wireValue C 26 x 1=x 1 := inp 1
    have e1 : wireValue C 26 x (k+1)=Cell d D 1 x := by simpa only [Cell,cast1,i1,old _ a1.1,GateOp.eval,List.all_cons,List.all_nil,id,Bool.and_true] using g1
    have g2 : wireValue C 26 x (k+2) = GateOp.and.eval [wireValue C 26 x (3),wireValue C 26 x (d 3)] := read_gate D G _ 2 (3) (d 3) .and legal (by rw [len]; decide) rfl x
    have cast3 : Fin.castAdd 13 (3 : I) = (3 : V) := by decide
    have i3 : wireValue C 26 x 3=x 3 := inp 3
    have e2 : wireValue C 26 x (k+2)=Cell d D 3 x := by simpa only [Cell,cast3,i3,old _ a3.1,GateOp.eval,List.all_cons,List.all_nil,id,Bool.and_true] using g2
    have g3 : wireValue C 26 x (k+3) = GateOp.and.eval [wireValue C 26 x (9),wireValue C 26 x (d 9)] := read_gate D G _ 3 (9) (d 9) .and legal (by rw [len]; decide) rfl x
    have cast9 : Fin.castAdd 13 (9 : I) = (9 : V) := by decide
    have i9 : wireValue C 26 x 9=x 9 := inp 9
    have e3 : wireValue C 26 x (k+3)=Cell d D 9 x := by simpa only [Cell,cast9,i9,old _ a9.1,GateOp.eval,List.all_cons,List.all_nil,id,Bool.and_true] using g3
    have g4 : wireValue C 26 x (k+4) = GateOp.or.eval [wireValue C 26 x (k+0),wireValue C 26 x (k+1)] := read_gate D G _ 4 (k+0) (k+1) .or legal (by rw [len]; decide) rfl x
    have g5 : wireValue C 26 x (k+5) = GateOp.or.eval [wireValue C 26 x (k+2),wireValue C 26 x (k+3)] := read_gate D G _ 5 (k+2) (k+3) .or legal (by rw [len]; decide) rfl x
    have g6 : wireValue C 26 x (k+6) = GateOp.or.eval [wireValue C 26 x (k+4),wireValue C 26 x (k+5)] := read_gate D G _ 6 (k+4) (k+5) .or legal (by rw [len]; decide) rfl x
    have g7 : wireValue C 26 x (k+7) = GateOp.or.eval [wireValue C 26 x (D.output),wireValue C 26 x (k+6)] := read_gate D G _ 7 (D.output) (k+6) .or legal (by rw [len]; decide) rfl x

    have oo : wireValue C 26 x D.output=D.eval (List.ofFn x) := old _ out
    constructor
    · change wireValue C 26 x (k+7)=true ↔ _
      rw [semantics outs x,g7,g6,g5,g4,e3,e2,e1,e0,oo]
      have hpts : singerLines3 (0 : I) = {0,1,3,9} := by decide
      simp only [GateOp.eval,List.any_cons,List.any_nil,id,Bool.or_false,Bool.or_eq_true,hpts,
        Finset.mem_insert,Finset.mem_singleton]
      constructor
      · rintro (h|((h|h)|(h|h)))
        · exact Or.inl h
        · exact Or.inr ⟨0,by simp,h⟩
        · exact Or.inr ⟨1,by simp,h⟩
        · exact Or.inr ⟨3,by simp,h⟩
        · exact Or.inr ⟨9,by simp,h⟩
      · rintro (h|⟨p,(rfl|rfl|rfl|rfl),h⟩) <;> tauto
    · intro j
      fin_cases j
      · exact e0
      · exact e1
      · exact e2
      · exact e3
  refine ⟨legal,?_,by simp [C,close,Circuit.size,Suffix],fun x => (ev x).1,fun x => (ev x).2⟩
  intro g hg
  rcases List.mem_append.mp hg with h|h
  · exact nod _ h
  · simp only [Suffix,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
open PEqualNP.MetaComplexity PEqualNP.EdgeOwnership
def planeMask : Array ℕ := #[42074112, 17055744, 34127872, 1146880, 2310144, 4620288, 9240576, 18481152, 36962304, 6815744, 13647872, 27295744, 54591488, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def plane : SimpleGraph V := SimpleGraph.fromRel (fun a b => ((planeMask[a.val]?).getD 0).testBit b.val=true)
instance : DecidableRel plane.Adj := by unfold plane SimpleGraph.fromRel;infer_instance
def mat (i : Fin 12) : V × V := ([(1, 14), (2, 15), (3, 16), (4, 17), (5, 18), (6, 19), (7, 20), (8, 21), (9, 22), (10, 23), (11, 24), (12, 25)] : List (V × V)).getD i.val (0,0)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem overlap : ∀ a c : V, a≠c → (Finset.univ.filter (fun b => plane.Adj a b ∧ plane.Adj c b)).card≤1 := by decide +kernel
theorem c4 (a b c d : V) (ac : a≠c) (bd : b≠d) : ¬ (plane.Adj a b ∧ plane.Adj b c ∧ plane.Adj c d ∧ plane.Adj d a) := by
  rintro ⟨ab,bc,cd,da⟩
  exact bd (Finset.card_le_one.mp (overlap a c ac) b
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ab,bc.symm⟩) d
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,da.symm,cd⟩))
set_option maxRecDepth 16000 in
theorem edgeCount : plane.edgeFinset.card=48 := by decide +kernel
theorem cover (T : Finset V) (h : ∀ u v, plane.Adj u v → u∈T ∨ v∈T) : 12≤T.card := by
  let pick (i : Fin 12) : V := if (mat i).1∈T then (mat i).1 else (mat i).2
  have edge : ∀ i, plane.Adj (mat i).1 (mat i).2 := by decide +kernel
  have mem (i) : pick i ∈ T := by
    have p := h _ _ (edge i)
    dsimp [pick]
    split <;> aesop
  have distinct : ∀ i j, i≠j → (mat i).1≠(mat j).1 ∧ (mat i).1≠(mat j).2 ∧ (mat i).2≠(mat j).1 ∧ (mat i).2≠(mat j).2 := by decide +kernel
  have inj : Function.Injective pick := by
    intro i j e
    by_contra hne
    obtain ⟨h0,h1,h2,h3⟩ := distinct i j hne
    dsimp [pick] at e
    split_ifs at e <;> contradiction
  have sub : Finset.univ.image pick ⊆ T := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact mem i
  simpa only [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin] using Finset.card_le_card sub

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem finitePairs : (∀ u : V, ¬ Full (fun i => decide (i=u))) ∧
    ∀ u v : V, Full (pairInput u v) ↔ plane.Adj u v := by decide +kernel
namespace Clean

-- The general pair-clean bound and its helpers adapt the checked proof of L-meta-1602.

open PEqualNP.CircuitLowerBounds

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun acc g => acc ++ [g.op.eval (g.inputs.map fun i => acc.getD i false)]) w

lemma wiresFrom_append (gs₁ gs₂ : List Gate) (w : List Bool) :
    wiresFrom (gs₁ ++ gs₂) w = wiresFrom gs₂ (wiresFrom gs₁ w) := by
  simp [wiresFrom, List.foldl_append]

lemma wiresFrom_ext (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    let v := g.op.eval (g.inputs.map fun i => w.getD i false)
    obtain ⟨t, ht, hl⟩ := ih (w ++ [v])
    refine ⟨v :: t, ?_, by simp [hl]⟩
    have hstep : wiresFrom (g :: gs) w = wiresFrom gs (w ++ [v]) := rfl
    rw [hstep, ht]
    simp

lemma length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_ext gs w
  rw [ht, List.length_append, hl]

lemma getD_wiresFrom_lt (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_ext gs w
  rw [ht, List.getD_append _ _ _ _ h]

lemma getD_wiresFrom_take (gs : List Gate) (w : List Bool) (k i : ℕ) (hk : k ≤ gs.length) :
    (wiresFrom (gs.take k) w).getD i false =
      if i < w.length + k then (wiresFrom gs w).getD i false else false := by
  have hlen : (wiresFrom (gs.take k) w).length = w.length + k := by
    rw [length_wiresFrom, List.length_take, min_eq_left hk]
  split_ifs with hi
  · have hsplit : gs = gs.take k ++ gs.drop k := (List.take_append_drop k gs).symm
    conv_rhs => rw [hsplit, wiresFrom_append]
    exact (getD_wiresFrom_lt (gs.drop k) (wiresFrom (gs.take k) w) i (by omega)).symm
  · rw [List.getD_eq_default]
    omega

lemma getD_snoc_eq (l : List Bool) (b : Bool) : (l ++ [b]).getD l.length false = b := by
  simp

lemma getD_wiresFrom_gate (gs : List Gate) (w : List Bool) (k : ℕ) (hk : k < gs.length) :
    (wiresFrom gs w).getD (w.length + k) false =
      (gs[k]).op.eval ((gs[k]).inputs.map fun i =>
        if i < w.length + k then (wiresFrom gs w).getD i false else false) := by
  have hsplit : gs = gs.take k ++ gs[k] :: gs.drop (k + 1) := by
    have h1 := (List.take_append_drop k gs).symm
    rw [List.drop_eq_getElem_cons hk] at h1
    exact h1
  have hlen : (wiresFrom (gs.take k) w).length = w.length + k := by
    rw [length_wiresFrom, List.length_take, min_eq_left (Nat.le_of_lt hk)]
  have heq : wiresFrom gs w =
      wiresFrom (gs.drop (k + 1))
        (wiresFrom (gs.take k) w ++
          [(gs[k]).op.eval ((gs[k]).inputs.map fun i => (wiresFrom (gs.take k) w).getD i false)]) := by
    conv_lhs => rw [hsplit, wiresFrom_append]
    rfl
  rw [heq, getD_wiresFrom_lt]
  · conv_lhs => rw [← hlen, getD_snoc_eq]
    congr 1
    apply List.map_congr_left
    intro i _
    rw [getD_wiresFrom_take gs w k i (Nat.le_of_lt hk), heq]
  · rw [List.length_append, hlen]; simp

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


def posRead {n : ℕ} (gs : List Gate) (w : ℕ) (x : Fin n → Bool) : Bool :=
  match w with
  | 0 => false
  | i + 1 => (wiresFrom gs (List.ofFn x)).getD i false

def clampWire (lim i : ℕ) : ℕ := if i < lim then i + 1 else 0

def gateAtPos (n : ℕ) (gs : List Gate) (w : ℕ) : Gate :=
  gs.getD (w - (n + 1)) ⟨GateOp.or, []⟩

def firstWire (n : ℕ) (gs : List Gate) (w : ℕ) : ℕ :=
  clampWire (w-1) ((gateAtPos n gs w).inputs.getD 0 (w-1))

def secondWire (n : ℕ) (gs : List Gate) (w : ℕ) : ℕ :=
  clampWire (w-1) ((gateAtPos n gs w).inputs.getD 1 ((gateAtPos n gs w).inputs.getD 0 (w-1)))

def andPos (n : ℕ) (gs : List Gate) (w : ℕ) : Bool :=
  match (gateAtPos n gs w).op with
  | GateOp.and => true
  | _ => false

lemma clamp_lt (w i : ℕ) (hw : 0 < w) : clampWire (w-1) i < w := by
  unfold clampWire
  split <;> omega

lemma pos_clamp {n : ℕ} (gs : List Gate) (lim i : ℕ) (x : Fin n → Bool) :
    posRead gs (clampWire lim i) x =
    (if i < lim then (wiresFrom gs (List.ofFn x)).getD i false else false) := by
  simp only [clampWire]
  split <;> rfl

lemma pos_input {n : ℕ} (gs : List Gate) (i : ℕ) (hi : i < n) (x : Fin n → Bool) :
    posRead gs (i+1) x = x ⟨i,hi⟩ := by
  change (wiresFrom gs (List.ofFn x)).getD i false = x ⟨i,hi⟩
  rw [getD_wiresFrom_lt _ _ _ (by simpa using hi)]
  rw [List.getD_eq_getElem (List.ofFn x) false (by simpa using hi),List.getElem_ofFn]

lemma pos_mono {n : ℕ} (gs : List Gate)
    (ops : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (w : ℕ) (x y : Fin n → Bool) (le : ∀ i, x i = true → y i = true) :
    posRead gs w x = true → posRead gs w y = true := by
  cases w with
  | zero => simp [posRead]
  | succ i =>
    apply wiresFrom_mono gs ops _ _ (by simp)
    intro j h
    by_cases hj : j < n
    · rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_ofFn] at h ⊢
      exact le _ h
    · rw [List.getD_eq_default _ _ (by simp; omega)] at h
      contradiction

def edgeTrue {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → Bool) : Prop :=
  ∃ u v, G.Adj u v ∧ x u = true ∧ x v = true

def singletonBits {n : ℕ} (u : Fin n) : Fin n → Bool := fun z => decide (z = u)
def pairBits {n : ℕ} (u v : Fin n) : Fin n → Bool := fun z => decide (z = u ∨ z = v)

lemma edge_single {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) :
    ¬ edgeTrue G (singletonBits u) := by
  rintro ⟨i,j,h,hi,hj⟩
  simp only [singletonBits, decide_eq_true_eq] at hi hj
  subst i
  subst j
  exact G.loopless.irrefl u h

lemma edge_pair {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) :
    edgeTrue G (pairBits u v) ↔ G.Adj u v := by
  constructor
  · rintro ⟨i,j,h,hi,hj⟩
    simp only [pairBits, decide_eq_true_eq] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact (G.loopless.irrefl _ h).elim
    · exact h
    · exact h.symm
    · exact (G.loopless.irrefl _ h).elim
  · intro h
    exact ⟨u,v,h,by simp [pairBits],by simp [pairBits]⟩

lemma binary_eval (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or)
    (l : List ℕ) (hl : l.length ≤ 2) (nonempty : op = GateOp.and → l ≠ [])
    (v : ℕ → Bool) (lim : ℕ) (vd : v lim = false) :
    op.eval (l.map v) =
      (if (match op with | GateOp.and => true | _ => false) then
        v (l.getD 0 lim) && v (l.getD 1 (l.getD 0 lim))
       else v (l.getD 0 lim) || v (l.getD 1 (l.getD 0 lim))) := by
  cases l with
  | nil =>
    rcases hop with rfl | rfl
    · exact (nonempty rfl rfl).elim
    · simp [GateOp.eval,vd]
  | cons i t =>
    cases t with
    | nil => rcases hop with rfl | rfl <;> simp [GateOp.eval]
    | cons j t =>
      have ht : t = [] := List.length_eq_zero_iff.mp (by simpa using hl)
      subst t
      rcases hop with rfl | rfl <;> simp [GateOp.eval]

def supports {n : ℕ} (gs : List Gate) (w : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun u => posRead gs w (singletonBits u) = true

lemma mem_support {n : ℕ} (gs : List Gate) (w : ℕ) (u : Fin n) :
    u ∈ supports gs w ↔ posRead gs w (singletonBits u) = true := by simp [supports]


def cleanOn {n : ℕ} (G : SimpleGraph (Fin n)) (gs : List Gate) : Prop :=
  ∀ (j : Fin gs.length) (x : Fin n → Bool),
    (x = (fun _ => false) ∨ (∃ u, x = singletonBits u) ∨ (∃ u v, x = pairBits u v)) →
    (gs.get j).op = GateOp.and →
    (wiresFrom gs (List.ofFn x)).getD (n + j.val) false = true → edgeTrue G x

def binaryOps (gs : List Gate) : Prop :=
  ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2

lemma gateAt_index {n : ℕ} (gs : List Gate) (j : ℕ) (hj : j < gs.length) :
    gateAtPos n gs (n+j+1) = gs[j] := by
  unfold gateAtPos
  rw [show n+j+1-(n+1) = j by omega,List.getD_eq_getElem _ _ hj]

lemma pos_gate {n : ℕ} (G : SimpleGraph (Fin n)) (gs : List Gate)
    (ops : binaryOps gs) (clean : cleanOn G gs)
    (w : ℕ) (lo : n+1 ≤ w) (hi : w < n+1+gs.length) (x : Fin n → Bool) :
    posRead gs w x =
      (if andPos n gs w then
        posRead gs (firstWire n gs w) x && posRead gs (secondWire n gs w) x
       else posRead gs (firstWire n gs w) x || posRead gs (secondWire n gs w) x) := by
  let j := w-(n+1)
  have hj : j < gs.length := by dsimp [j]; omega
  have hw : w = n+j+1 := by dsimp [j]; omega
  have hg := ops _ (List.getElem_mem hj)
  have nonempty : gs[j].op = GateOp.and → gs[j].inputs ≠ [] := by
    intro ha hempty
    let z : Fin n → Bool := fun _ => false
    have eqg := getD_wiresFrom_gate gs (List.ofFn z) j hj
    simp only [List.length_ofFn, hempty, List.map_nil, ha, GateOp.eval, List.all_nil] at eqg
    obtain ⟨u,v,_,h,_⟩ := clean ⟨j,hj⟩ z (Or.inl rfl) ha eqg
    contradiction
  rw [hw]
  simp only [firstWire, secondWire, andPos, gateAt_index gs j hj, Nat.add_sub_cancel, pos_clamp]
  change (wiresFrom gs (List.ofFn x)).getD (n+j) false = _
  have h := getD_wiresFrom_gate gs (List.ofFn x) j hj
  simp only [List.length_ofFn] at h
  rw [h]
  exact binary_eval gs[j].op hg.1 gs[j].inputs hg.2 nonempty
    (fun i => if i < n+j then (wiresFrom gs (List.ofFn x)).getD i false else false)
    (n+j) (by simp)

lemma pos_clean {n : ℕ} (G : SimpleGraph (Fin n)) (gs : List Gate)
    (clean : cleanOn G gs) (w : ℕ) (lo : n+1 ≤ w) (hi : w < n+1+gs.length)
    (ha : andPos n gs w = true) (x : Fin n → Bool)
    (hx : x = (fun _ => false) ∨ (∃ u, x = singletonBits u) ∨ (∃ u v, x = pairBits u v)) :
    posRead gs w x = true → edgeTrue G x := by
  let j := w-(n+1)
  have hj : j < gs.length := by dsimp [j]; omega
  have hw : w = n+j+1 := by dsimp [j]; omega
  rw [hw] at ha ⊢
  simp only [andPos, gateAt_index gs j hj] at ha
  have hop : gs[j].op = GateOp.and := by
    cases h : gs[j].op <;> simp_all
  exact clean ⟨j,hj⟩ x hx hop

lemma support_base {n : ℕ} (gs : List Gate) (w : ℕ) (hw : w < n+1) :
    (supports (n:=n) gs w).card ≤ 1 := by
  cases w with
  | zero => simp [supports,posRead]
  | succ i =>
    have hi : i < n := by omega
    have hs : supports gs (i+1) = {⟨i,hi⟩} := by
      ext u
      simp [mem_support,pos_input gs i hi,singletonBits,eq_comm]
    simp [hs]

lemma hit_base {n : ℕ} (gs : List Gate) (w : ℕ) (u v : Fin n) (hw : w < n+1) :
    posRead gs w (pairBits u v) = true → u ∈ supports gs w ∨ v ∈ supports gs w := by
  cases w with
  | zero => simp [posRead]
  | succ i =>
    have hi : i<n := by omega
    simp [mem_support,pos_input gs i hi,pairBits,singletonBits]

lemma support_and {n : ℕ} (G : SimpleGraph (Fin n)) (gs : List Gate)
    (clean : cleanOn G gs) (w : ℕ) (lo : n+1 ≤ w) (hi : w < n+1+gs.length)
    (ha : andPos n gs w = true) : supports (n:=n) gs w = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro u hu
  exact edge_single G u (pos_clean G gs clean w lo hi ha _ (Or.inr (Or.inl ⟨u, rfl⟩)) ((mem_support gs w u).mp hu))

lemma support_or {n : ℕ} (G : SimpleGraph (Fin n)) (gs : List Gate)
    (ops : binaryOps gs) (clean : cleanOn G gs) (w : ℕ) (lo : n+1 ≤ w)
    (hi : w < n+1+gs.length) (ha : andPos n gs w = false) :
    supports (n:=n) gs w = supports gs (firstWire n gs w) ∪ supports gs (secondWire n gs w) := by
  ext u
  simp only [Finset.mem_union,mem_support,pos_gate G gs ops clean w lo hi,ha]
  simp

lemma cross_support {n : ℕ} (G : SimpleGraph (Fin n)) (gs : List Gate)
    (ops : binaryOps gs) (clean : cleanOn G gs) (w : ℕ) (lo : n+1 ≤ w)
    (hi : w < n+1+gs.length) (ha : andPos n gs w = true)
    (u : Fin n) (hu : u ∈ supports gs (firstWire n gs w))
    (v : Fin n) (hv : v ∈ supports gs (secondWire n gs w)) : G.Adj u v := by
  apply (edge_pair G u v).mp
  apply pos_clean G gs clean w lo hi ha _ (Or.inr (Or.inr ⟨u, v, rfl⟩))
  rw [pos_gate G gs ops clean w lo hi,ha]
  simp only [ite_true, Bool.and_eq_true]
  have hm := pos_mono (n:=n) gs (fun g h => (ops g h).1)
  constructor
  · apply hm (firstWire n gs w) (singletonBits u) (pairBits u v) _ ((mem_support _ _ _).mp hu)
    intro i ht
    simp only [singletonBits,decide_eq_true_eq] at ht
    simp [pairBits,ht]
  · apply hm (secondWire n gs w) (singletonBits v) (pairBits u v) _ ((mem_support _ _ _).mp hv)
    intro i ht
    simp only [singletonBits,decide_eq_true_eq] at ht
    simp [pairBits,ht]


lemma root_read {n : ℕ} (gs : List Gate) (out : ℕ) (x : Fin n → Bool) :
    posRead gs (clampWire (n+gs.length) out) x = (Circuit.mk gs out).eval (List.ofFn x) := by
  rw [pos_clamp]
  change (if out < n+gs.length then _ else _) = (wiresFrom gs (List.ofFn x)).getD out false
  split_ifs with h
  · rfl
  · symm
    apply List.getD_eq_default
    simpa only [length_wiresFrom, List.length_ofFn] using Nat.le_of_not_lt h

lemma root_bound (n len out : ℕ) : clampWire (n+len) out < n+1+len := by
  unfold clampWire
  split <;> omega

lemma root_support_empty {n : ℕ} (G : SimpleGraph (Fin n)) (gs : List Gate) (out : ℕ)
    (heval : ∀ x, (Circuit.mk gs out).eval (List.ofFn x) = true ↔ edgeTrue G x) :
    supports (n:=n) gs (clampWire (n+gs.length) out) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro u h
  apply edge_single G u
  apply (heval _).mp
  rw [← root_read]
  exact (mem_support _ _ _).mp h

lemma root_hits {n : ℕ} (G : SimpleGraph (Fin n)) (gs : List Gate) (out : ℕ)
    (heval : ∀ x, (Circuit.mk gs out).eval (List.ofFn x) = true ↔ edgeTrue G x) :
    ∀ u v, G.Adj u v → posRead gs (clampWire (n+gs.length) out) (pairBits u v) = true := by
  intro u v h
  rw [root_read,heval]
  exact (edge_pair G u v).mpr h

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

theorem dag_union_bound {α : Type*} [DecidableEq α] (f : ℕ → Finset α) (R B : Finset ℕ)
    (step : ∀ i, 1 < (f i).card → (∃ a < i, f i ⊆ f a) ∨
      (i ∈ B ∧ ∃ a < i, ∃ b < i, f i ⊆ f a ∪ f b)) :
    (R.biUnion f).card ≤ R.card + B.card := by
  classical
  let m := R.sup id + 1
  have hr : R ⊆ Finset.range m := by
    intro w hw
    have h : w ≤ R.sup id := Finset.le_sup (f := id) hw
    exact Finset.mem_range.mpr (by dsimp [m]; omega)
  have haux : (R.biUnion f).card ≤ R.card + (Finset.range m ∩ B).card := by
    apply countUnion f B m _ R hr
    intro i _ hi
    rcases step i hi with ⟨a, ha, hsub⟩ | ⟨hiB, a, ha, b, hb, hsub⟩
    · refine ⟨{a}, ?_, ?_, ?_⟩
      · simpa using ha
      · simpa using hsub
      · simp
    · refine ⟨{a,b}, ?_, ?_, ?_⟩
      · intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact Finset.mem_range.mpr ha
        · rw [Finset.mem_singleton.mp hw]
          exact Finset.mem_range.mpr hb
      · simpa using hsub
      · simp only [hiB, ite_true]
        exact Finset.card_le_two
  have hl := Finset.card_le_card (Finset.inter_subset_right (s₁ := Finset.range m) (s₂ := B))
  omega

theorem gate_partition_count (n len : ℕ) (A : ℕ → Bool) (S : ℕ → Finset (Fin n)) :
    ((Finset.range (n + 1 + len)).filter (fun w => n + 1 ≤ w ∧ A w = true)).card +
    ((Finset.range (n + 1 + len)).filter (fun w => n + 1 ≤ w ∧ A w = false ∧
      1 < (S w).card)).card +
    ((Finset.range (n + 1 + len)).filter (fun w => n + 1 ≤ w ∧ A w = false ∧
      (S w).card ≤ 1)).card ≤ len := by
  classical
  let gates := Finset.range (n + 1 + len)
  let ands := gates.filter (fun w => n + 1 ≤ w ∧ A w = true)
  let large := gates.filter (fun w => n + 1 ≤ w ∧ A w = false ∧ 1 < (S w).card)
  let small := gates.filter (fun w => n + 1 ≤ w ∧ A w = false ∧ (S w).card ≤ 1)
  change ands.card + large.card + small.card ≤ len
  have hdis : Disjoint ands large := by
    apply Finset.disjoint_left.mpr
    intro w h₁ h₂
    have a := (Finset.mem_filter.mp h₁).2.2
    have b := (Finset.mem_filter.mp h₂).2.2.1
    simp_all
  have hdis' : Disjoint (ands ∪ large) small := by
    apply Finset.disjoint_left.mpr
    intro w h₁ h₂
    have b := (Finset.mem_filter.mp h₂).2.2
    rcases Finset.mem_union.mp h₁ with ha | hl
    · have a := (Finset.mem_filter.mp ha).2.2
      simp_all
    · have a := (Finset.mem_filter.mp hl).2.2.2
      exact (Nat.not_lt_of_ge b.2) a
  have hsub : (ands ∪ large) ∪ small ⊆ Finset.Ico (n+1) (n+1+len) := by
    intro w hw
    rcases Finset.mem_union.mp hw with h | h
    · rcases Finset.mem_union.mp h with h | h <;>
        exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp h).2.1,
          Finset.mem_range.mp (Finset.mem_filter.mp h).1⟩
    · exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp h).2.1,
        Finset.mem_range.mp (Finset.mem_filter.mp h).1⟩
  rw [← Finset.card_union_of_disjoint hdis, ← Finset.card_union_of_disjoint hdis']
  simpa using Finset.card_le_card hsub

def coverCert {n : ℕ} (k N : ℕ) (S : ℕ → Finset (Fin n))
    (a b : ℕ → ℕ) (A : ℕ → Bool)
    (ha : ∀ w, k ≤ w → w < N → a w < w)
    (hb : ∀ w, k ≤ w → w < N → b w < w) (w : ℕ) : Finset (Fin n) :=
  if (S w).card ≤ 1 then
    if _hg : k ≤ w ∧ w < N then
      if A w = true then
        if (S (a w)).card ≤ 1 then coverCert k N S a b A ha hb (a w)
        else coverCert k N S a b A ha hb (b w)
      else
        coverCert k N S a b A ha hb (a w) ∪ coverCert k N S a b A ha hb (b w)
    else S w
  else ∅
termination_by w
decreasing_by all_goals first | exact ha _ _hg.1 _hg.2 | exact hb _ _hg.1 _hg.2

theorem cover_half (n k N r : ℕ) (G : SimpleGraph (Fin n))
    (S : ℕ → Finset (Fin n)) (H : ℕ → Fin n → Fin n → Prop)
    (a b : ℕ → ℕ) (A : ℕ → Bool) (hr : r < N) (hrS : S r = ∅)
    (hrH : ∀ u v, G.Adj u v → H r u v)
    (hinput : ∀ w u v, w < k → H w u v → u ∈ S w ∨ v ∈ S w)
    (ha : ∀ w, k ≤ w → w < N → a w < w)
    (hb : ∀ w, k ≤ w → w < N → b w < w)
    (horS : ∀ w, k ≤ w → w < N → A w = false → S w = S (a w) ∪ S (b w))
    (horH : ∀ w u v, k ≤ w → w < N → A w = false → H w u v →
      H (a w) u v ∨ H (b w) u v)
    (handS : ∀ w, k ≤ w → w < N → A w = true →
      (S (a w)).card ≤ 1 ∨ (S (b w)).card ≤ 1)
    (handH : ∀ w u v, k ≤ w → w < N → A w = true → H w u v →
      H (a w) u v ∧ H (b w) u v)
    (hdag : ∀ (f : ℕ → Finset (Fin n)) (R B : Finset ℕ),
      (∀ i, 1 < (f i).card → (∃ a < i, f i ⊆ f a) ∨
        (i ∈ B ∧ ∃ a < i, ∃ b < i, f i ⊆ f a ∪ f b)) →
      (R.biUnion f).card ≤ R.card + B.card) :
    ∃ T : Finset (Fin n), (∀ u v, G.Adj u v → u ∈ T ∨ v ∈ T) ∧
      T.card ≤ 1 + ((Finset.range N).filter fun w =>
        k ≤ w ∧ A w = false ∧ (S w).card ≤ 1).card := by
  let f := coverCert k N S a b A ha hb
  let B := (Finset.range N).filter fun w => k ≤ w ∧ A w = false ∧ (S w).card ≤ 1
  have feq (w : ℕ) : f w =
      if (S w).card ≤ 1 then
        if k ≤ w ∧ w < N then
          if A w = true then
            if (S (a w)).card ≤ 1 then f (a w) else f (b w)
          else f (a w) ∪ f (b w)
        else S w
      else ∅ := by
    exact coverCert.eq_1 ..
  have hit : ∀ w, w < N → (S w).card ≤ 1 →
      ∀ u v, H w u v → u ∈ f w ∨ v ∈ f w := by
    intro w
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      intro hw ht u v hwuv
      rw [feq, ite_eq_left ht]
      by_cases hkw : k ≤ w
      · rw [ite_eq_left ⟨hkw, hw⟩]
        cases hg : A w with
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          have heq := horS w hkw hw hg
          have hta : (S (a w)).card ≤ 1 := by
            apply (Finset.card_le_card _).trans ht
            rw [heq]
            exact Finset.subset_union_left
          have htb : (S (b w)).card ≤ 1 := by
            apply (Finset.card_le_card _).trans ht
            rw [heq]
            exact Finset.subset_union_right
          have hia := ha w hkw hw
          have hib := hb w hkw hw
          rcases horH w u v hkw hw hg hwuv with h | h
          · have hitA := ih _ hia (hia.trans hw) hta u v h
            simp only [Finset.mem_union]
            tauto
          · have hitB := ih _ hib (hib.trans hw) htb u v h
            simp only [Finset.mem_union]
            tauto
        | true =>
          simp only [ite_true]
          have hz := handH w u v hkw hw hg hwuv
          by_cases htA : (S (a w)).card ≤ 1
          · rw [ite_eq_left htA]
            have hl := ha w hkw hw
            exact ih _ hl (hl.trans hw) htA u v hz.1
          · rw [ite_eq_right htA]
            have hl := hb w hkw hw
            exact ih _ hl (hl.trans hw) ((handS w hkw hw hg).resolve_left htA) u v hz.2
      · rw [ite_eq_right (fun h => hkw h.1)]
        exact hinput w u v (Nat.lt_of_not_ge hkw) hwuv
  refine ⟨f r, fun u v huv => hit r hr (by simp [hrS]) u v (hrH u v huv), ?_⟩
  have hstep (w : ℕ) (hw : 1 < (f w).card) :
      (∃ j < w, f w ⊆ f j) ∨
        (w ∈ B ∧ ∃ i < w, ∃ j < w, f w ⊆ f i ∪ f j) := by
    have ht : (S w).card ≤ 1 := by
      by_contra ht
      rw [feq, ite_eq_right ht] at hw
      simp at hw
    have hg : k ≤ w ∧ w < N := by
      by_contra h
      rw [feq, ite_eq_left ht, ite_eq_right h] at hw
      omega
    have hia := ha w hg.1 hg.2
    have hib := hb w hg.1 hg.2
    cases hop : A w with
    | false =>
      right
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hg.2, hg.1, hop, ht⟩,
        a w, hia, b w, hib, ?_⟩
      rw [feq, ite_eq_left ht, ite_eq_left hg, hop]
      simp
    | true =>
      left
      by_cases htA : (S (a w)).card ≤ 1
      · refine ⟨a w, hia, ?_⟩
        rw [feq, ite_eq_left ht, ite_eq_left hg, ite_eq_left hop, ite_eq_left htA]
      · refine ⟨b w, hib, ?_⟩
        rw [feq, ite_eq_left ht, ite_eq_left hg, ite_eq_left hop, ite_eq_right htA]
  simpa [B] using hdag f {r} B hstep

theorem edge_birth (n k N r : ℕ) (S : ℕ → Finset (Fin n))
    (H : ℕ → Fin n → Fin n → Prop) (a b : ℕ → ℕ) (A : ℕ → Bool)
    (x y : Fin n) (hr : r < N) (hxy : H r x y) (hx : x ∉ S r) (hy : y ∉ S r)
    (hinput : ∀ w u v, w < k → H w u v → u ∈ S w ∨ v ∈ S w)
    (ha : ∀ w, k ≤ w → w < N → a w < w)
    (hb : ∀ w, k ≤ w → w < N → b w < w)
    (horS : ∀ w, k ≤ w → w < N → A w = false → S w = S (a w) ∪ S (b w))
    (horH : ∀ w u v, k ≤ w → w < N → A w = false → H w u v →
      H (a w) u v ∨ H (b w) u v)
    (handH : ∀ w u v, k ≤ w → w < N → A w = true → H w u v →
      H (a w) u v ∧ H (b w) u v)
    (hdisj : ∀ w, k ≤ w → w < N → A w = true → Disjoint (S (a w)) (S (b w))) :
    ∃ w, k ≤ w ∧ w < N ∧ A w = true ∧
      ((x ∈ S (a w) ∧ y ∈ S (b w)) ∨ (y ∈ S (a w) ∧ x ∈ S (b w))) := by
  induction r using Nat.strong_induction_on with
  | ind w ih =>
    by_cases hkw : k ≤ w
    · have hia := ha w hkw hr
      have hib := hb w hkw hr
      cases hop : A w with
      | false =>
        have hSw := horS w hkw hr hop
        rw [hSw, Finset.mem_union] at hx hy
        rcases horH w x y hkw hr hop hxy with h | h
        · exact ih _ hia (hia.trans hr) h (fun h => hx (.inl h)) (fun h => hy (.inl h))
        · exact ih _ hib (hib.trans hr) h (fun h => hx (.inr h)) (fun h => hy (.inr h))
      | true =>
        have htrue := handH w x y hkw hr hop hxy
        by_cases hsa : x ∈ S (a w) ∨ y ∈ S (a w)
        · by_cases hsb : x ∈ S (b w) ∨ y ∈ S (b w)
          · refine ⟨w, hkw, hr, hop, ?_⟩
            have hd := Finset.disjoint_left.mp (hdisj w hkw hr hop)
            rcases hsa with hax | hay <;> rcases hsb with hbx | hby
            · exact False.elim (hd hax hbx)
            · exact Or.inl ⟨hax, hby⟩
            · exact Or.inr ⟨hay, hbx⟩
            · exact False.elim (hd hay hby)
          · exact ih _ hib (hib.trans hr) htrue.2 (fun h => hsb (.inl h)) (fun h => hsb (.inr h))
        · exact ih _ hia (hia.trans hr) htrue.1 (fun h => hsa (.inl h)) (fun h => hsa (.inr h))
    · rcases hinput w x y (Nat.lt_of_not_ge hkw) hxy with h | h
      · exact False.elim (hx h)
      · exact False.elim (hy h)

theorem edge_finset_gate_bound (n k N : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (J : SimpleGraph (Fin n)) [DecidableRel J.Adj]
    (S : ℕ → Finset (Fin n)) (a b : ℕ → ℕ) (A : ℕ → Bool)
    (hc4 : ∀ a b c d : Fin n, a ≠ c → b ≠ d →
      ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a))
    (hsmall : ∀ w < k, (S w).card ≤ 1)
    (hparents : ∀ w, k ≤ w → w < N → a w < w ∧ b w < w)
    (hzero : ∀ w, k ≤ w → w < N → A w = true → S w = ∅)
    (hunion : ∀ w, k ≤ w → w < N → A w = false → S w = S (a w) ∪ S (b w))
    (hjoin : ∀ w, k ≤ w → w < N → A w = true →
      ∀ u ∈ S (a w), ∀ v ∈ S (b w), G.Adj u v)
    (hside : ∀ w, k ≤ w → w < N → A w = true →
      (S (a w)).card ≤ 1 ∨ (S (b w)).card ≤ 1)
    (hcover : ∀ u v, J.Adj u v → ∃ w, k ≤ w ∧ w < N ∧ A w = true ∧
      ((u ∈ S (a w) ∧ v ∈ S (b w)) ∨ (v ∈ S (a w) ∧ u ∈ S (b w)))) :
    J.edgeFinset.card ≤
      ((Finset.range N).filter (fun w => k ≤ w ∧ A w = true)).card +
      ((Finset.range N).filter (fun w => k ≤ w ∧ A w = false ∧ 1 < (S w).card)).card := by
  classical
  cases isEmpty_or_nonempty (Fin n) with
  | inl h =>
    have := h
    have he : J.edgeFinset = ∅ := Finset.eq_empty_of_forall_notMem (fun e => isEmptyElim e)
    simp [he]
  | inr hn =>
    let z := Classical.choice hn
    let AS := (Finset.range N).filter (fun w => k ≤ w ∧ A w = true)
    let OS := (Finset.range N).filter (fun w => k ≤ w ∧ A w = false ∧ 1 < (S w).card)
    let adj (c : Fin n) (w : ℕ) := ∀ x ∈ S w, G.Adj c x
    let F (c : Fin n) (w : ℕ) := if w < N ∧ adj c w then S w else ∅
    have pick : ∀ w, ∃ (c : Fin n) (j : ℕ), w ∈ AS →
        ∀ u ∈ S (a w), ∀ v ∈ S (b w),
          (u = c ∧ v ∈ F c j) ∨ (v = c ∧ u ∈ F c j) := by
      intro w
      by_cases hw : w ∈ AS
      · obtain ⟨hN, hk, hA⟩ : w < N ∧ k ≤ w ∧ A w = true := by simpa [AS] using hw
        obtain ⟨ha,hb⟩ := hparents w hk hN
        have hJ := hjoin w hk hN hA
        rcases hside w hk hN hA with h | h
        · by_cases hne : (S (a w)).Nonempty
          · obtain ⟨c,hc⟩ := hne
            have hf : F c (b w) = S (b w) := ite_eq_left ⟨by omega, hJ c hc⟩
            exact ⟨c, b w, fun _ u hu v hv => Or.inl ⟨Finset.card_le_one.mp h u hu c hc, hf ▸ hv⟩⟩
          · exact ⟨z, 0, fun _ u hu => (hne ⟨u,hu⟩).elim⟩
        · by_cases hne : (S (b w)).Nonempty
          · obtain ⟨c,hc⟩ := hne
            have hf : F c (a w) = S (a w) := ite_eq_left ⟨by omega, fun x hx => (hJ x hx c hc).symm⟩
            exact ⟨c, a w, fun _ u hu v hv => Or.inr ⟨Finset.card_le_one.mp h v hv c hc, hf ▸ hu⟩⟩
          · exact ⟨z, 0, fun _ _ _ v hv => (hne ⟨v,hv⟩).elim⟩
      · exact ⟨z, 0, fun h => (hw h).elim⟩
    choose cOf jOf spec using pick
    let oc (w : ℕ) := if h : ∃ c, adj c w then h.choose else z
    have owner_eq (w : ℕ) (c : Fin n) (hbig : 1 < (S w).card) (h : adj c w) : oc w = c := by
      have hex : ∃ c, adj c w := ⟨c,h⟩
      have h' : adj (oc w) w := by simpa [oc, hex] using hex.choose_spec
      by_contra hne
      obtain ⟨u,hu,v,hv,huv⟩ := Finset.one_lt_card.mp hbig
      exact hc4 (oc w) u c v hne huv ⟨h' u hu, (h u hu).symm, h v hv, (h' v hv).symm⟩
    let R (c : Fin n) := (AS.filter (fun w => cOf w = c)).image jOf
    let B (c : Fin n) := OS.filter (fun w => oc w = c)
    have hlocal (c : Fin n) : ((R c).biUnion (F c)).card ≤ (R c).card + (B c).card := by
      apply dag_union_bound
      intro i hi
      by_cases hgood : i < N ∧ adj c i
      · have hf : F c i = S i := ite_eq_left hgood
        rw [hf] at hi
        have hk : k ≤ i := by by_contra! h; have := hsmall i h; omega
        have hA : A i = false := by
          cases he : A i with
          | false => rfl
          | true => simp [hzero i hk hgood.1 he] at hi
        have ⟨ha,hb⟩ := hparents i hk hgood.1
        have hu := hunion i hk hgood.1 hA
        have hfa : F c (a i) = S (a i) := ite_eq_left ⟨by omega,
          fun x hx => hgood.2 x (hu ▸ Finset.mem_union_left _ hx)⟩
        have hfb : F c (b i) = S (b i) := ite_eq_left ⟨by omega,
          fun x hx => hgood.2 x (hu ▸ Finset.mem_union_right _ hx)⟩
        right
        refine ⟨?_, a i, ha, b i, hb, ?_⟩
        · simp [B, OS, hgood.1, hk, hA, hi, owner_eq i c hi hgood.2]
        · rw [hf,hfa,hfb,hu]
      · simp [F,hgood] at hi
    let E (c : Fin n) := ((R c).biUnion (F c)).image (fun x => s(c,x))
    have subset : J.edgeFinset ⊆ Finset.univ.biUnion E := by
      intro e
      induction e using Sym2.inductionOn with
      | _ u v =>
        intro he
        have huv : J.Adj u v := J.mem_edgeFinset.mp he
        obtain ⟨w,hk,hN,hA,how⟩ := hcover u v huv
        have hw : w ∈ AS := by simp [AS,hN,hk,hA]
        have hj : jOf w ∈ R (cOf w) := Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hw,rfl⟩)
        have member (t : Fin n) (ht : t ∈ F (cOf w) (jOf w)) :
            s(cOf w,t) ∈ Finset.univ.biUnion E :=
          Finset.mem_biUnion.mpr ⟨cOf w, Finset.mem_univ _,
            Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨jOf w,hj,ht⟩)⟩
        rcases how with ⟨hu,hv⟩ | ⟨hv,hu⟩
        · rcases spec w hw u hu v hv with ⟨he,ht⟩ | ⟨he,ht⟩
          · simpa only [he] using member v ht
          · simpa only [he, Sym2.eq_swap] using member u ht
        · rcases spec w hw v hv u hu with ⟨he,ht⟩ | ⟨he,ht⟩
          · simpa only [he, Sym2.eq_swap] using member u ht
          · simpa only [he] using member v ht
    have hrs : (∑ c, (AS.filter (fun w => cOf w = c)).card) = AS.card :=
      (Finset.card_eq_sum_card_fiberwise (f := cOf) (t := Finset.univ) (by simp)).symm
    have hbs : (∑ c, (B c).card) = OS.card :=
      (Finset.card_eq_sum_card_fiberwise (f := oc) (t := Finset.univ) (by simp)).symm
    calc
      J.edgeFinset.card ≤ (Finset.univ.biUnion E).card := Finset.card_le_card subset
      _ ≤ ∑ c, (E c).card := Finset.card_biUnion_le
      _ ≤ ∑ c, ((AS.filter (fun w => cOf w = c)).card + (B c).card) := by
        apply Finset.sum_le_sum
        intro c _
        exact Finset.card_image_le.trans ((hlocal c).trans (Nat.add_le_add_right Finset.card_image_le _))
      _ = _ := by rw [Finset.sum_add_distrib, hrs, hbs]

theorem total_from_model (n k N r L : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (J : SimpleGraph (Fin n)) [DecidableRel J.Adj]
    (S : ℕ → Finset (Fin n)) (H : ℕ → Fin n → Fin n → Prop)
    (a b : ℕ → ℕ) (A : ℕ → Bool)
    (hc4 : ∀ a b c d : Fin n, a ≠ c → b ≠ d →
      ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a))
    (hr : r < N) (hrS : S r = ∅) (hrH : ∀ u v, J.Adj u v → H r u v)
    (hsmall : ∀ w < k, (S w).card ≤ 1)
    (hinput : ∀ w u v, w < k → H w u v → u ∈ S w ∨ v ∈ S w)
    (ha : ∀ w, k ≤ w → w < N → a w < w)
    (hb : ∀ w, k ≤ w → w < N → b w < w)
    (horS : ∀ w, k ≤ w → w < N → A w = false → S w = S (a w) ∪ S (b w))
    (horH : ∀ w u v, k ≤ w → w < N → A w = false → H w u v →
      H (a w) u v ∨ H (b w) u v)
    (handH : ∀ w u v, k ≤ w → w < N → A w = true → H w u v →
      H (a w) u v ∧ H (b w) u v)
    (hzero : ∀ w, k ≤ w → w < N → A w = true → S w = ∅)
    (hjoin : ∀ w, k ≤ w → w < N → A w = true →
      ∀ u ∈ S (a w), ∀ v ∈ S (b w), G.Adj u v)
    (hpartition :
      ((Finset.range N).filter (fun w => k ≤ w ∧ A w = true)).card +
      ((Finset.range N).filter (fun w => k ≤ w ∧ A w = false ∧ 1 < (S w).card)).card +
      ((Finset.range N).filter (fun w => k ≤ w ∧ A w = false ∧ (S w).card ≤ 1)).card ≤ L) :
    ∃ T : Finset (Fin n), (∀ u v, J.Adj u v → u ∈ T ∨ v ∈ T) ∧
      J.edgeFinset.card + T.card ≤ L + 1 := by
  classical
  have hd (w : ℕ) (hk : k ≤ w) (hN : w < N) (hA : A w = true) : Disjoint (S (a w)) (S (b w)) := by
    apply Finset.disjoint_left.mpr
    intro t ht ht'
    exact G.loopless.irrefl t (hjoin w hk hN hA t ht t ht')
  have hside (w : ℕ) (hk : k ≤ w) (hN : w < N) (hA : A w = true) :
      (S (a w)).card ≤ 1 ∨ (S (b w)).card ≤ 1 := by
    by_contra! hf
    obtain ⟨u,hu,v,hv,huv⟩ := Finset.one_lt_card.mp hf.1
    obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hf.2
    have hJ := hjoin w hk hN hA
    exact hc4 u x v y huv hxy ⟨hJ u hu x hx, (hJ v hv x hx).symm, hJ v hv y hy, (hJ u hu y hy).symm⟩
  have births (u v) (huv : J.Adj u v) := edge_birth n k N r S H a b A u v hr
    (hrH u v huv) (by simp [hrS]) (by simp [hrS]) hinput ha hb horS horH handH hd
  have edgeCount := edge_finset_gate_bound n k N G J S a b A hc4 hsmall
    (fun w hk hN => ⟨ha w hk hN, hb w hk hN⟩) hzero horS hjoin hside births
  obtain ⟨T,hT,hcard⟩ := cover_half n k N r J S H a b A hr hrS hrH hinput ha hb
    horS horH hside handH (fun f R B step => dag_union_bound f R B step)
  exact ⟨T,hT,by omega⟩

theorem pairCleanBound : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (J : SimpleGraph (Fin n)) [DecidableRel J.Adj], (∀ a b c d : Fin n, a ≠ c → b ≠ d → ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)) → ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (out : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) → (∀ u : Fin n, (Circuit.mk gates out).eval (List.ofFn (singletonBits u)) = false) → (∀ u v : Fin n, J.Adj u v → (Circuit.mk gates out).eval (List.ofFn (pairBits u v)) = true) → (∀ (i : Fin gates.length) (x : Fin n → Bool), (x = (fun _ => false) ∨ (∃ u : Fin n, x = fun z => decide (z = u)) ∨ (∃ u v : Fin n, x = fun z => decide (z = u ∨ z = v))) → (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.and → (PEqualNP.CircuitLowerBounds.Circuit.wires ⟨gates, 0⟩ (List.ofFn x)).getD (n + (i : ℕ)) false = true → ∃ u v : Fin n, G.Adj u v ∧ x u = true ∧ x v = true) → ∃ T : Finset (Fin n), (∀ u v : Fin n, J.Adj u v → u ∈ T ∨ v ∈ T) ∧ J.edgeFinset.card + T.card ≤ gates.length + 1 := by
  intro n G inst J instJ hc4 gs out ops silent hits clean
  have noS : supports (n:=n) gs (clampWire (n+gs.length) out) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    have hv := (mem_support gs _ u).mp hu
    exact Bool.false_ne_true (by simpa only [root_read, silent] using hv)
  have allH : ∀ u v, J.Adj u v → posRead gs (clampWire (n+gs.length) out) (pairBits u v)=true := by
    intro u v h
    rw [root_read]
    exact hits u v h
  apply total_from_model n (n+1) (n+1+gs.length) (clampWire (n+gs.length) out) gs.length G J
    (supports gs) (fun w u v => posRead gs w (pairBits u v) = true)
    (firstWire n gs) (secondWire n gs) (andPos n gs) hc4 (root_bound n gs.length out)
    noS allH (support_base gs) (hit_base gs)
  · intro w lo _
    exact clamp_lt w _ (by omega)
  · intro w lo _
    exact clamp_lt w _ (by omega)
  · exact support_or G gs ops clean
  · intro w u v lo hi ha h
    simpa only [pos_gate G gs ops clean w lo hi,ha,Bool.false_eq_true,ite_false,Bool.or_eq_true]
      using h
  · intro w u v lo hi ha h
    simpa only [pos_gate G gs ops clean w lo hi,ha,ite_true,Bool.and_eq_true] using h
  · exact support_and G gs clean
  · exact cross_support G gs ops clean
  · exact gate_partition_count n gs.length (andPos n gs) (supports gs)


theorem cleanBound : ∀ (m : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] (J : SimpleGraph (Fin m)) [DecidableRel J.Adj], (∀ p q r s : Fin m, p ≠ r → q ≠ s → ¬ (H.Adj p q ∧ H.Adj q r ∧ H.Adj r s ∧ H.Adj s p)) → ∀ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 D → (∀ u : Fin m, PEqualNP.MetaComplexity.circuitFun m D (singletonBits u)=false) → (∀ u v : Fin m, J.Adj u v → PEqualNP.MetaComplexity.circuitFun m D (pairBits u v)=true) → (∀ k : ℕ, k < D.gates.length → (PEqualNP.MetaComplexity.NestedCover.gateAt D k).op = PEqualNP.CircuitLowerBounds.GateOp.and → ∀ e w : Fin m, ¬ H.Adj e w → PEqualNP.EdgeOwnership.gateVal m D k (PEqualNP.EdgeOwnership.pairInput e w) = false) → ∃ S : Finset (Fin m), (∀ y z : Fin m, J.Adj y z → y ∈ S ∨ z ∈ S) ∧ J.edgeFinset.card + S.card ≤ D.size + 1 := by
  intro m H _ J _ h4 D hM silent hits hclean
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    refine ⟨∅, fun y => y.elim0, ?_⟩
    have he : J.edgeFinset = ∅ :=
      Finset.eq_empty_of_forall_notMem (fun e _ => Sym2.inductionOn e (fun a _ => a.elim0))
    simp [he]
  · have hmono : ∀ g ∈ D.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨
        g.op = PEqualNP.CircuitLowerBounds.GateOp.or := by
      intro g hg
      have := (hM g hg).1
      simpa using this
    refine PEqualNP.Outside.L_meta_18894.Complete.Clean.pairCleanBound m H J h4 D.gates D.output
      (fun g hg => ⟨hmono g hg, (hM g hg).2⟩) silent hits
      (fun i x hx hop hv => ?_)
    · have hop' : (PEqualNP.MetaComplexity.NestedCover.gateAt D i).op =
          PEqualNP.CircuitLowerBounds.GateOp.and := by
        unfold PEqualNP.MetaComplexity.NestedCover.gateAt
        rw [List.getD_eq_getElem _ _ i.2]
        exact hop
      have hval : ∀ e w : Fin m, ¬ H.Adj e w →
          (PEqualNP.CircuitLowerBounds.Circuit.wires ⟨D.gates, 0⟩
            (List.ofFn (PEqualNP.EdgeOwnership.pairInput e w))).getD (m + (i : ℕ)) false = true →
          False := by
        intro e w hew h
        have h2 := hclean i i.2 hop' e w hew
        have h3 : PEqualNP.EdgeOwnership.gateVal m D i (PEqualNP.EdgeOwnership.pairInput e w)
            = true := h
        rw [h2] at h3
        exact Bool.false_ne_true h3
      rcases hx with rfl | ⟨u, rfl⟩ | ⟨u, v, rfl⟩
      · exfalso
        refine hval ⟨0, hm⟩ ⟨0, hm⟩ (H.irrefl) ?_
        refine PEqualNP.Outside.L_meta_18894.Complete.Clean.wiresFrom_mono D.gates hmono _ _ (by simp) ?_ _ hv
        intro j h
        by_cases hj : j < m
        · rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_ofFn] at h
          exact absurd h Bool.false_ne_true
        · rw [List.getD_eq_default _ _ (by simp; omega)] at h
          exact absurd h Bool.false_ne_true
      · exfalso
        refine hval u u (H.irrefl) ?_
        have hxe : (fun z : Fin m => decide (z = u)) = PEqualNP.EdgeOwnership.pairInput u u := by
          funext z
          simp [PEqualNP.EdgeOwnership.pairInput]
        rw [← hxe]
        exact hv
      · by_cases hadj : H.Adj u v
        · exact ⟨u, v, hadj, by simp, by simp⟩
        · exact (hval u v hadj hv).elim

theorem split_from_model (n k N r L : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (J : SimpleGraph (Fin n)) [DecidableRel J.Adj]
    (S : ℕ → Finset (Fin n)) (H : ℕ → Fin n → Fin n → Prop)
    (a b : ℕ → ℕ) (A : ℕ → Bool)
    (hc4 : ∀ a b c d : Fin n, a ≠ c → b ≠ d →
      ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a))
    (hr : r < N) (hrS : S r = ∅) (hrH : ∀ u v, J.Adj u v → H r u v)
    (hsmall : ∀ w < k, (S w).card ≤ 1)
    (hinput : ∀ w u v, w < k → H w u v → u ∈ S w ∨ v ∈ S w)
    (ha : ∀ w, k ≤ w → w < N → a w < w)
    (hb : ∀ w, k ≤ w → w < N → b w < w)
    (horS : ∀ w, k ≤ w → w < N → A w = false → S w = S (a w) ∪ S (b w))
    (horH : ∀ w u v, k ≤ w → w < N → A w = false → H w u v →
      H (a w) u v ∨ H (b w) u v)
    (handH : ∀ w u v, k ≤ w → w < N → A w = true → H w u v →
      H (a w) u v ∧ H (b w) u v)
    (hzero : ∀ w, k ≤ w → w < N → A w = true → S w = ∅)
    (hjoin : ∀ w, k ≤ w → w < N → A w = true →
      ∀ u ∈ S (a w), ∀ v ∈ S (b w), G.Adj u v)
    (J₀ : SimpleGraph (Fin n)) (r₀ N₀ : ℕ) (leN : N₀ ≤ N)
    (hr₀ : r₀ < N₀) (hs₀ : S r₀ = ∅) (hh₀ : ∀ u v, J₀.Adj u v → H r₀ u v)
    (hpartition :
      ((Finset.range N).filter (fun w => k ≤ w ∧ A w = true)).card +
      ((Finset.range N).filter (fun w => k ≤ w ∧ A w = false ∧ 1 < (S w).card)).card +
      ((Finset.range N).filter (fun w => k ≤ w ∧ A w = false ∧ (S w).card ≤ 1)).card ≤ L)
    (extra : Finset ℕ)
    (outside : ∀ i ∈ extra, N₀ ≤ i ∧ i < N ∧ k ≤ i ∧ A i=false ∧ (S i).card ≤ 1) :
    ∃ T : Finset (Fin n), (∀ u v, J₀.Adj u v → u ∈ T ∨ v ∈ T) ∧
      J.edgeFinset.card + T.card + extra.card ≤ L+1 := by
  classical
  have hd (w : ℕ) (hk : k ≤ w) (hN : w < N) (hA : A w = true) : Disjoint (S (a w)) (S (b w)) := by
    apply Finset.disjoint_left.mpr
    intro t ht ht'
    exact G.loopless.irrefl t (hjoin w hk hN hA t ht t ht')
  have hside (w : ℕ) (hk : k ≤ w) (hN : w < N) (hA : A w = true) :
      (S (a w)).card ≤ 1 ∨ (S (b w)).card ≤ 1 := by
    by_contra! hf
    obtain ⟨u,hu,v,hv,huv⟩ := Finset.one_lt_card.mp hf.1
    obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hf.2
    have hJ := hjoin w hk hN hA
    exact hc4 u x v y huv hxy ⟨hJ u hu x hx, (hJ v hv x hx).symm, hJ v hv y hy, (hJ u hu y hy).symm⟩
  have births (u v) (huv : J.Adj u v) := edge_birth n k N r S H a b A u v hr
    (hrH u v huv) (by simp [hrS]) (by simp [hrS]) hinput ha hb horS horH handH hd
  have edgeCount := edge_finset_gate_bound n k N G J S a b A hc4 hsmall
    (fun w hk hN => ⟨ha w hk hN, hb w hk hN⟩) hzero horS hjoin hside births
  obtain ⟨T,hT,hcard⟩ := cover_half n k N₀ r₀ J₀ S H a b A hr₀ hs₀ hh₀ hinput
    (fun i hk hi => ha i hk (hi.trans_le leN)) (fun i hk hi => hb i hk (hi.trans_le leN))
    (fun i hk hi => horS i hk (hi.trans_le leN)) (fun i u v hk hi => horH i u v hk (hi.trans_le leN))
    (fun i hk hi => hside i hk (hi.trans_le leN)) (fun i u v hk hi => handH i u v hk (hi.trans_le leN))
    (fun f R B step => dag_union_bound f R B step)
  let small (size : ℕ) := (Finset.range size).filter fun i => k ≤ i ∧ A i=false ∧ (S i).card ≤ 1
  have dis : Disjoint (small N₀) extra := by
    apply Finset.disjoint_left.mpr
    intro i h h'
    have h₁ := Finset.mem_range.mp (Finset.mem_filter.mp h).1
    exact (Nat.not_lt.mpr (outside i h').1) h₁
  have sub : small N₀ ∪ extra ⊆ small N := by
    intro i hi
    rcases Finset.mem_union.mp hi with h|h
    · obtain ⟨hi,rest⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le leN),rest⟩
    · have z := outside i h
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr z.2.1,z.2.2⟩
  have sh := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis] at sh
  change T.card ≤ 1+(small N₀).card at hcard
  dsimp [small] at sh hcard
  exact ⟨T,hT,by omega⟩

theorem splitPairBound : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (J : SimpleGraph (Fin n)) [DecidableRel J.Adj], (∀ a b c d : Fin n, a ≠ c → b ≠ d → ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)) → ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (out : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) → (∀ u : Fin n, (Circuit.mk gates out).eval (List.ofFn (singletonBits u)) = false) → (∀ u v : Fin n, J.Adj u v → (Circuit.mk gates out).eval (List.ofFn (pairBits u v)) = true) → (∀ (i : Fin gates.length) (x : Fin n → Bool), (x = (fun _ => false) ∨ (∃ u : Fin n, x = fun z => decide (z = u)) ∨ (∃ u v : Fin n, x = fun z => decide (z = u ∨ z = v))) → (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.and → (PEqualNP.CircuitLowerBounds.Circuit.wires ⟨gates, 0⟩ (List.ofFn x)).getD (n + (i : ℕ)) false = true → ∃ u v : Fin n, G.Adj u v ∧ x u = true ∧ x v = true) →
    ∀ (J₀ : SimpleGraph (Fin n)) (r₀ N₀ : ℕ) (extra : Finset ℕ),
    N₀ ≤ n+1+gates.length → r₀<N₀ →
    (∀ u : Fin n, posRead gates r₀ (singletonBits u)=false) →
    (∀ u v, J₀.Adj u v → posRead gates r₀ (pairBits u v)=true) →
    (∀ i ∈ extra, N₀ ≤ i ∧ i < n+1+gates.length ∧ n+1 ≤ i ∧ andPos n gates i=false ∧ (supports (n:=n) gates i).card ≤ 1) →
    ∃ T : Finset (Fin n), (∀ u v, J₀.Adj u v → u ∈ T ∨ v ∈ T) ∧
      J.edgeFinset.card + T.card + extra.card ≤ gates.length + 1 := by
  intro n G inst J instJ hc4 gs out ops silent hits clean J₀ r₀ N₀ extra leN hr₀ silent₀ hits₀ more
  have noS : supports (n:=n) gs (clampWire (n+gs.length) out) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    have hv := (mem_support gs _ u).mp hu
    exact Bool.false_ne_true (by simpa only [root_read, silent] using hv)
  have allH : ∀ u v, J.Adj u v → posRead gs (clampWire (n+gs.length) out) (pairBits u v)=true := by
    intro u v h
    rw [root_read]
    exact hits u v h
  refine split_from_model n (n+1) (n+1+gs.length) (clampWire (n+gs.length) out) gs.length G J
    (supports gs) (fun w u v => posRead gs w (pairBits u v) = true)
    (firstWire n gs) (secondWire n gs) (andPos n gs) hc4 (root_bound n gs.length out)
    noS allH (support_base gs) (hit_base gs) ?_ ?_ ?_ ?_ ?_ ?_ ?_ J₀ r₀ N₀ leN hr₀ ?_ hits₀ ?_ extra more
  · intro w lo _
    exact clamp_lt w _ (by omega)
  · intro w lo _
    exact clamp_lt w _ (by omega)
  · exact support_or G gs ops clean
  · intro w u v lo hi ha h
    simpa only [pos_gate G gs ops clean w lo hi,ha,Bool.false_eq_true,ite_false,Bool.or_eq_true]
      using h
  · intro w u v lo hi ha h
    simpa only [pos_gate G gs ops clean w lo hi,ha,ite_true,Bool.and_eq_true] using h
  · exact support_and G gs clean
  · exact cross_support G gs ops clean
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u h
    exact Bool.false_ne_true ((silent₀ u).symm.trans ((mem_support gs _ u).mp h))
  · exact gate_partition_count n gs.length (andPos n gs) (supports gs)


theorem saneOn (m : ℕ) (hm : 0<m) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] (D : Circuit)
    (hmono : ∀ g∈D.gates, g.op=.and ∨ g.op=.or)
    (hclean : ∀ k : ℕ, k<D.gates.length → (NestedCover.gateAt D k).op=.and →
      ∀ e w : Fin m, ¬ H.Adj e w → gateVal m D k (pairInput e w)=false) : cleanOn H D.gates := by
  intro i x hx hop hv
  have hop' : (PEqualNP.MetaComplexity.NestedCover.gateAt D i).op =
      PEqualNP.CircuitLowerBounds.GateOp.and := by
    unfold PEqualNP.MetaComplexity.NestedCover.gateAt
    rw [List.getD_eq_getElem _ _ i.2]
    exact hop
  have hval : ∀ e w : Fin m, ¬ H.Adj e w →
      (PEqualNP.CircuitLowerBounds.Circuit.wires ⟨D.gates, 0⟩
        (List.ofFn (PEqualNP.EdgeOwnership.pairInput e w))).getD (m + (i : ℕ)) false = true →
      False := by
    intro e w hew h
    have h2 := hclean i i.2 hop' e w hew
    have h3 : PEqualNP.EdgeOwnership.gateVal m D i (PEqualNP.EdgeOwnership.pairInput e w)
        = true := h
    rw [h2] at h3
    exact Bool.false_ne_true h3
  rcases hx with rfl | ⟨u, rfl⟩ | ⟨u, v, rfl⟩
  · exfalso
    refine hval ⟨0, hm⟩ ⟨0, hm⟩ (H.irrefl) ?_
    refine PEqualNP.Outside.L_meta_18894.Complete.Clean.wiresFrom_mono D.gates hmono _ _ (by simp) ?_ _ hv
    intro j h
    by_cases hj : j < m
    · rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_ofFn] at h
      exact absurd h Bool.false_ne_true
    · rw [List.getD_eq_default _ _ (by simp; omega)] at h
      exact absurd h Bool.false_ne_true
  · exfalso
    refine hval u u (H.irrefl) ?_
    have hxe : (fun z : Fin m => decide (z = u)) = PEqualNP.EdgeOwnership.pairInput u u := by
      funext z
      simp [PEqualNP.EdgeOwnership.pairInput]
    rw [← hxe]
    exact hv
  · by_cases hadj : H.Adj u v
    · exact ⟨u, v, hadj, by simp [pairBits], by simp [pairBits]⟩
    · exact (hval u v hadj hv).elim


end Clean
def affineMask : Array ℕ := #[0, 0, 34127872, 0, 2310144, 4620288, 9240576, 18481152, 36962304, 0, 13647872, 27295744, 54591488, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def affine : SimpleGraph V := SimpleGraph.fromRel (fun a b => ((affineMask[a.val]?).getD 0).testBit b.val=true)
instance : DecidableRel affine.Adj := by unfold affine SimpleGraph.fromRel;infer_instance
def affMat (i : Fin 9) : V × V := ([(2, 15), (4, 17), (5, 18), (6, 19), (7, 20), (8, 21), (10, 23), (11, 24), (12, 25)] : List (V × V)).getD i.val (0,0)
theorem acov (T : Finset V) (h : ∀ u v, affine.Adj u v → u∈T ∨ v∈T) : 9 ≤ T.card := by
  let pick (i : Fin 9) : V := if (affMat i).1∈T then (affMat i).1 else (affMat i).2
  have edge : ∀ i, affine.Adj (affMat i).1 (affMat i).2 := by decide +kernel
  have mem (i) : pick i ∈ T := by
    have p := h _ _ (edge i)
    dsimp [pick]
    split <;> aesop
  have distinct : ∀ i j, i≠j → (affMat i).1≠(affMat j).1 ∧ (affMat i).1≠(affMat j).2 ∧ (affMat i).2≠(affMat j).1 ∧ (affMat i).2≠(affMat j).2 := by decide +kernel
  have inj : Function.Injective pick := by
    intro i j e
    by_contra hne
    obtain ⟨h0,h1,h2,h3⟩ := distinct i j hne
    dsimp [pick] at e
    split_ifs at e <;> contradiction
  have sub : Finset.univ.image pick ⊆ T := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact mem i
  simpa only [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin] using Finset.card_le_card sub

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem affineMatch : ∀ u v : V, affine.Adj u v → Main (pairInput u v) := by decide +kernel
def NoDirty (D : Circuit) (H : SimpleGraph V) :=
  ∀ j : ℕ, ∀ (hj : j < D.gates.length), D.gates[j].op=.and → ∀ a b : V, ¬ H.Adj a b →
    gateVal 26 D j (pairInput a b)=false

theorem sharpBound (D : Circuit) (d : I → ℕ) (ao : IsAO2 26 D) (nod : ∀ g∈D.gates,g.inputs.Nodup)
    (bounds : Bounds D d) (outs : Outputs D d) (H : SimpleGraph V) [DecidableRel H.Adj]
    (sub : ∀ a b,plane.Adj a b → H.Adj a b)
    (c4free : ∀ a b c e : V, a≠c → b≠e → ¬(H.Adj a b ∧ H.Adj b c ∧ H.Adj c e ∧ H.Adj e a))
    (clean : NoDirty D H) : 52 ≤ D.size := by
  let C := close D d
  obtain ⟨legal,_,sz,ev,port⟩ := completed D d ao nod bounds outs
  have mono : Monotone2 C := fun g hg => ⟨legal.1 g hg,(legal.2.2 g hg).le⟩
  have silent (a : V) : circuitFun 26 C (Clean.singletonBits a)=false := by
    apply Bool.eq_false_iff.mpr
    intro hh
    exact finitePairs.1 a ((ev _).mp hh)
  have hits (a b : V) (h : plane.Adj a b) : circuitFun 26 C (Clean.pairBits a b)=true := (ev _).mpr ((finitePairs.2 a b).mpr h)
  have sane (j : ℕ) (hj : j<C.gates.length) (hg : (NestedCover.gateAt C j).op=.and)
      (a b : V) (h : ¬H.Adj a b) : gateVal 26 C j (pairInput a b)=false := by
    have lop : C.gates[j].op=.and := by
      change (C.gates.getD j _).op=.and at hg
      rwa [List.getD_eq_getElem _ _ hj] at hg
    by_cases hj0 : j<D.gates.length
    · have heq : C.gates[j] = D.gates[j] := List.getElem_append_left hj0
      have z := clean j hj0 (heq ▸ lop) a b h
      have old := read_old D (Suffix D d) (26+D.size+7) (pairInput a b) (26+j) (by simpa [Circuit.size] using hj0)
      exact old.trans z
    have hj1 : D.size ≤ j := by change D.gates.length ≤ j; omega
    let u := j-D.size
    have hu : u < 8 := by
      have hc : j<D.size+8 := lt_of_lt_of_eq hj sz
      dsimp [u];omega
    have eq : j=D.size+u := by dsimp [u];omega
    have huLen : u < (Suffix D d).length := hu
    have sg : ((Suffix D d)[u]).op=.and := by
      change ((D.gates ++ Suffix D d)[j]).op=.and at lop
      have indexeq : (D.gates ++ Suffix D d)[j] = (Suffix D d)[j-D.gates.length] :=
        List.getElem_append_right (by exact hj1)
      exact (congrArg Gate.op indexeq).symm.trans lop
    have hu4 : u<4 := by
      by_contra no
      interval_cases u <;> simp [Suffix] at sg <;> omega
    let i : Fin 4 := ⟨u,hu4⟩
    let z := ([0,1,3,9] : List I).getD i.val 0
    have hz : z ∈ singerLines3 0 := (show ∀ i : Fin 4, ([0,1,3,9] : List I).getD i.val 0 ∈ singerLines3 0 from by decide) i
    have portValue : gateVal 26 C j (pairInput a b)=Cell d D z (pairInput a b) := by
      rw [eq]
      change wireValue C 26 (pairInput a b) (26+(D.size+u)) = _
      rw [← Nat.add_assoc]; exact port _ i
    apply Bool.eq_false_iff.mpr
    intro hh
    have full : Full (pairInput a b) := (semantics outs _).mpr (Or.inr ⟨z,hz,portValue.symm.trans hh⟩)
    exact h (sub _ _ ((finitePairs.2 a b).mp full))

  let K := 26+D.size
  let extra : Finset ℕ := Finset.Ico (K+5) (K+9)
  have ecard : extra.card=4 := by simp [extra] <;> omega
  have hs (a : V) : D.eval (List.ofFn (Clean.singletonBits a))=false := by
    apply Bool.eq_false_iff.mpr
    intro h
    exact finitePairs.1 a ((semantics outs _).mpr (Or.inl h))
  have old (x : V → Bool) : Clean.posRead C.gates (D.output+1) x = D.eval (List.ofFn x) := by
    change wireValue C 26 x D.output = D.eval (List.ofFn x)
    exact read_old D (Suffix D d) _ x _ bounds.1
  have hSize : C.gates.length=D.size+8 := sz
  have exp (a : V) (j : ℕ) (hj : 4 ≤ j) (hj' : j<8) :
      wireValue C 26 (Clean.singletonBits a) (K+j)=false := by
    let x := Clean.singletonBits a
    have hLast := silent a
    change wireValue C 26 x (K+7)=false at hLast
    have g4 : wireValue C 26 x (K+4) = GateOp.or.eval [wireValue C 26 x (K+0),wireValue C 26 x (K+1)] := read_gate D (Suffix D d) _ 4 (K+0) (K+1) .or legal (by simp [Suffix]) rfl x
    have g5 : wireValue C 26 x (K+5) = GateOp.or.eval [wireValue C 26 x (K+2),wireValue C 26 x (K+3)] := read_gate D (Suffix D d) _ 5 (K+2) (K+3) .or legal (by simp [Suffix]) rfl x
    have g6 : wireValue C 26 x (K+6) = GateOp.or.eval [wireValue C 26 x (K+4),wireValue C 26 x (K+5)] := read_gate D (Suffix D d) _ 6 (K+4) (K+5) .or legal (by simp [Suffix]) rfl x
    have g7 : wireValue C 26 x (K+7) = GateOp.or.eval [wireValue C 26 x (D.output),wireValue C 26 x (K+6)] := read_gate D (Suffix D d) _ 7 (D.output) (K+6) .or legal (by simp [Suffix]) rfl x
    have h6 : wireValue C 26 x (K+6)=false := by
      apply Bool.eq_false_iff.mpr
      intro h
      have val : wireValue C 26 x (K+7)=true := by
        rw [g7,h]
        simp [GateOp.eval]
      exact Bool.false_ne_true (hLast.symm.trans val)
    have h4 : wireValue C 26 x (K+4)=false := by
      apply Bool.eq_false_iff.mpr
      intro h
      have val : wireValue C 26 x (K+6)=true := by
        rw [g6,h]
        simp [GateOp.eval]
      exact Bool.false_ne_true (h6.symm.trans val)
    have h5 : wireValue C 26 x (K+5)=false := by
      apply Bool.eq_false_iff.mpr
      intro h
      have val : wireValue C 26 x (K+6)=true := by
        rw [g6,h]
        simp [GateOp.eval]
      exact Bool.false_ne_true (h6.symm.trans val)
    interval_cases j <;> assumption
  have marked (i : ℕ) (hi : i∈extra) : K+1 ≤ i ∧ i < 26+1+C.gates.length ∧ 26+1 ≤ i ∧
      Clean.andPos 26 C.gates i=false ∧ (Clean.supports (n:=26) C.gates i).card ≤ 1 := by
    obtain ⟨lo,hi'⟩ := Finset.mem_Ico.mp hi
    let j:=i-(K+1)
    have hj : 4 ≤ j := by dsimp [j];omega
    have hi8 : j<8 := by dsimp [j];omega
    have ii : i=(K+j)+1 := by dsimp [j];omega
    have flag : Clean.andPos 26 C.gates i=false := by
      unfold Clean.andPos Clean.gateAtPos
      have ix : i-(26+1)=D.gates.length+j := by change i-(26+1)=D.size+j; dsimp [K] at ii;omega
      rw [ix]
      have gate : (D.gates ++ Suffix D d).getD (D.gates.length+j) (⟨GateOp.or,[]⟩ : Gate) =
          (Suffix D d).getD j (⟨GateOp.or,[]⟩ : Gate) := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left]
      change (match ((D.gates ++ Suffix D d).getD (D.gates.length+j) _).op with | .and => true | _ => false) = false
      rw [gate]
      interval_cases j <;> rfl
    have zero : Clean.supports (n:=26) C.gates i=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro u hu
      have h := (Clean.mem_support C.gates i u).mp hu
      rw [ii] at h
      exact Bool.false_ne_true ((exp u j hj hi8).symm.trans h)
    refine ⟨by omega,?_,?_,flag,by simp [zero]⟩ <;> dsimp [K] at lo hi' <;> omega
  have rm := bounds.1
  have hle : K+1 ≤ 26+1+C.gates.length := by dsimp [K];omega
  have hr : D.output+1<K+1 := by dsimp [K];omega
  obtain ⟨T,hT,hnum⟩ := Clean.splitPairBound 26 H plane c4free C.gates C.output (fun g hg =>
      ⟨legal.1 g hg,(legal.2.2 g hg).le⟩) silent hits (Clean.saneOn 26 (by decide) H C legal.1 sane)
      affine (D.output+1) (K+1) extra hle hr (fun u => (old _).trans (hs u))
      (fun u v h => (old _).trans ((outs _).1.mpr (affineMatch u v h))) marked
  have hcover := acov T hT
  have hedges := edgeCount
  omega

theorem testSharp (D : Circuit) (d : I → ℕ) (ao : IsAO2 26 D) (nod : ∀ g ∈ D.gates,g.inputs.Nodup)
    (bounds : Bounds D d) (tests : Tests D d) (H : SimpleGraph V) [DecidableRel H.Adj]
    (sub : ∀ a b,plane.Adj a b → H.Adj a b)
    (squareFree : ∀ a b c e : V, a≠c → b≠e → ¬(H.Adj a b ∧ H.Adj b c ∧ H.Adj c e ∧ H.Adj e a))
    (clean : NoDirty D H) : 52 ≤ D.size :=
  sharpBound D d ao nod bounds (fromTests D d ao tests) H sub squareFree clean
end PEqualNP.Outside.L_meta_18894.Complete
