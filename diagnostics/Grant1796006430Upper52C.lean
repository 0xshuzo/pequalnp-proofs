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
namespace PEqualNP.Outside.L_meta_18894.Upper
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev Term := List (Fin 26)
abbrev Form := List Term
abbrev Instr := Bool × Nat × Nat
def prod (a b : Form) : Form := a.flatMap (fun u => b.map (u++·))
def value (x : Fin 26 → Bool) (a : Form) := a.any (fun u => u.all x)
theorem prod_value (x : Fin 26 → Bool) (a b : Form) :
    value x (prod a b) = (value x a && value x b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [value,prod,List.any_eq_true,List.mem_flatMap,List.mem_map,List.all_append,Bool.and_eq_true]
  constructor
  · rintro ⟨t,⟨u,hu,v,hv,rfl⟩,h⟩
    have both : u.all x = true ∧ v.all x = true := by simpa only [List.all_append,Bool.and_eq_true] using h
    obtain ⟨h1,h2⟩ := both
    exact ⟨⟨u,hu,h1⟩,v,hv,h2⟩
  · rintro ⟨⟨u,hu,h1⟩,v,hv,h2⟩
    exact ⟨u++v,⟨u,hu,v,hv,rfl⟩,by simp [h1,h2]⟩

def gate (i : Instr) : Gate := ⟨if i.1 then .or else .and,[i.2.1,i.2.2]⟩
def produce (A : List Form) (i : Instr) : List Form :=
  let a := A.getD i.2.1 []
  let b := A.getD i.2.2 []
  A ++ [if i.1 then a++b else prod a b]
def sem (x : Fin 26 → Bool) (A : List Form) := A.map (value x)
theorem get_sem (x : Fin 26 → Bool) (A : List Form) (k : Nat) :
    (sem x A).getD k false = value x (A.getD k []) := by
  simp only [sem,List.getD_eq_getElem?_getD,List.getElem?_map]
  cases A[k]? <;> rfl
theorem eval_fold (x : Fin 26 → Bool) (s : List Instr) (A : List Form) :
    (s.map gate).foldl (fun w (g : Gate) => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)])
       (sem x A) = sem x (s.foldl produce A) := by
  induction s generalizing A with
  | nil => rfl
  | cons i s ih =>
    rcases i with ⟨b,a,c⟩
    rw [List.map_cons,List.foldl_cons,List.foldl_cons,←ih (produce A (b,a,c))]
    congr 1
    cases b <;> simp [produce,gate,sem,List.map_append,GateOp.eval,value,prod_value,List.any_append,get_sem]
    · change ((A[a]?.map (value x)).getD false && (A[c]?.map (value x)).getD false) =
          value x (prod (A[a]?.getD []) (A[c]?.getD []))
      rw [prod_value]
      cases A[a]? <;> cases A[c]? <;> rfl
    · change ((A[a]?.map (value x)).getD false || (A[c]?.map (value x)).getD false) =
          (value x (A[a]?.getD []) || value x (A[c]?.getD []))
      cases A[a]? <;> cases A[c]? <;> rfl
def layout : List Instr := [(true, 14, 15), (true, 26, 19), (true, 27, 25), (false, 2, 28), (true, 14, 16), (true, 30, 17), (true, 31, 21), (false, 4, 32), (true, 15, 17), (true, 34, 18), (true, 35, 22), (false, 5, 36), (true, 16, 18), (true, 38, 19), (true, 39, 23), (false, 6, 40), (true, 17, 19), (true, 42, 20), (true, 43, 24), (false, 7, 44), (true, 18, 20), (true, 46, 21), (true, 47, 25), (false, 8, 48), (true, 14, 20), (true, 50, 22), (true, 51, 23), (false, 10, 52), (true, 15, 21), (true, 54, 23), (true, 55, 24), (false, 11, 56), (true, 16, 22), (true, 58, 24), (true, 59, 25), (false, 12, 60), (true, 29, 33), (true, 62, 37), (true, 63, 41), (true, 64, 45), (true, 65, 49), (true, 66, 53), (true, 67, 57), (true, 68, 61), (true, 17, 23), (true, 70, 25), (true, 14, 18), (true, 72, 24), (true, 15, 16), (true, 74, 20), (true, 19, 21), (true, 76, 22)]
def C : Circuit := ⟨layout.map gate,69⟩
def aux (q : Fin 13) : ℕ := ([71, 73, 0, 75, 0, 0, 0, 0, 0, 77, 0, 0, 0] : List ℕ).getD q.val 0
def raw : List Form := (List.finRange 26).map (fun i => [[i]])
def form (k : Nat) := (layout.foldl produce raw).getD k []
theorem read_form (x : Fin 26 → Bool) (k : Nat) :
    (C.wires (List.ofFn x)).getD k false = value x (form k) := by
  have h : sem x raw = List.ofFn x := by simp [sem,raw,value,List.finRange,List.map_ofFn]
  unfold Circuit.wires C
  rw [←h,eval_fold]
  exact get_sem x _ k


open PEqualNP.HeptadCover PEqualNP.BlindGate PEqualNP.TopForm
abbrev I := Fin 13
def valid (p l : I) := p ∉ singerLines3 0 ∧ l ≠ 0 ∧ p ∈ singerLines3 l
instance (p l : I) : Decidable (valid p l) := by unfold valid; infer_instance
def term (p l : I) : Term := [Fin.castAdd 13 p,Fin.natAdd 13 l]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem flags (t : Term) : t ∈ form 69 ↔ ∃ p l : I, valid p l ∧ t = term p l := by
  have h : (form 69).all (fun t => decide (∃ p l : I, valid p l ∧ t = term p l)) = true := by decide +kernel
  have back : ∀ p l : I, valid p l → term p l ∈ form 69 := by decide +kernel
  constructor
  · intro ht
    exact of_decide_eq_true (List.all_eq_true.mp h t ht)
  · rintro ⟨p,l,h,rfl⟩
    exact back p l h
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem lines (q : I) (hq : q ∈ singerLines3 0) (t : Term) :
    t ∈ form (aux q) ↔ ∃ l : I, l ≠ 0 ∧ q ∈ singerLines3 l ∧ t=[Fin.natAdd 13 l] := by
  have h : ∀ q : I, q ∈ singerLines3 0 → (form (aux q)).all (fun v => decide
      (∃ l : I, l ≠ 0 ∧ q ∈ singerLines3 l ∧ v=[Fin.natAdd 13 l])) = true := by decide +kernel
  have back : ∀ q l : I, q ∈ singerLines3 0 → l ≠ 0 → q ∈ singerLines3 l →
      [Fin.natAdd 13 l] ∈ form (aux q) := by decide +kernel
  constructor
  · intro ht
    exact of_decide_eq_true (List.all_eq_true.mp (h q hq) t ht)
  · rintro ⟨l,h0,hl,rfl⟩
    exact back q l hq h0 hl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem upper52 : ∃ (x1 : PEqualNP.CircuitLowerBounds.Circuit) (x2 : Fin (13 : ℕ) → ℕ), x1.size ≤ (52 : ℕ) ∧ PEqualNP.TopForm.IsAO2 (26 : ℕ) x1 ∧ (∀ x3 ∈ x1.gates, x3.inputs.Nodup) ∧ x1.output < (26 : ℕ) + x1.size ∧ (∀ x3 ∈ PEqualNP.HeptadCover.singerLines3 (0 : Fin (13 : ℕ)), x2 x3 < (26 : ℕ) + x1.size ∧ x2 x3 ≠ ↑x3) ∧ ∀ (x3 : Fin (26 : ℕ) → Bool), (x1.eval (List.ofFn x3) = Bool.true ↔ ∃ (x4 : Fin (13 : ℕ)) (x5 : Fin (13 : ℕ)), x4 ∉ PEqualNP.HeptadCover.singerLines3 (0 : Fin (13 : ℕ)) ∧ x5 ≠ (0 : Fin (13 : ℕ)) ∧ x4 ∈ PEqualNP.HeptadCover.singerLines3 x5 ∧ x3 (Fin.castAdd (13 : ℕ) x4) = Bool.true ∧ x3 (Fin.natAdd (13 : ℕ) x5) = Bool.true) ∧ ∀ x4 ∈ PEqualNP.HeptadCover.singerLines3 (0 : Fin (13 : ℕ)), PEqualNP.BlindGate.wireValue x1 (26 : ℕ) x3 (x2 x4) = Bool.true ↔ ∃ (x6 : Fin (13 : ℕ)), x6 ≠ (0 : Fin (13 : ℕ)) ∧ x4 ∈ PEqualNP.HeptadCover.singerLines3 x6 ∧ x3 (Fin.natAdd (13 : ℕ) x6) = Bool.true := by

  refine ⟨C,aux,by decide,by decide +kernel,by decide +kernel,by decide,by decide +kernel,?_⟩
  intro x
  constructor
  · change (C.wires (List.ofFn x)).getD 69 false = true ↔ _
    rw [read_form]
    change (form 69).any (fun t => t.all x) = true ↔ _
    rw [List.any_eq_true]
    constructor
    · rintro ⟨t,ht,hx⟩
      obtain ⟨p,l,⟨ha,hb,hc⟩,rfl⟩ := (flags t).mp ht
      simp only [term,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] at hx
      exact ⟨p,l,ha,hb,hc,hx.1,hx.2⟩
    · rintro ⟨p,l,ha,hb,hc,hx,hy⟩
      exact ⟨term p l,(flags _).mpr ⟨p,l,⟨ha,hb,hc⟩,rfl⟩,by simp only [term,List.all_cons,List.all_nil,Bool.and_true,hx,hy,Bool.true_and]⟩
  · intro q hq
    change (C.wires (List.ofFn x)).getD (aux q) false = true ↔ _
    rw [read_form]
    change (form (aux q)).any (fun t => t.all x) = true ↔ _
    rw [List.any_eq_true]
    constructor
    · rintro ⟨t,ht,hx⟩
      obtain ⟨l,h0,hl,rfl⟩ := (lines q hq t).mp ht
      exact ⟨l,h0,hl,by simpa using hx⟩
    · rintro ⟨l,h0,hl,hx⟩
      exact ⟨[Fin.natAdd 13 l],(lines q hq _).mpr ⟨l,h0,hl,rfl⟩,by simp only [List.all_cons,List.all_nil,Bool.and_true,hx]⟩
end PEqualNP.Outside.L_meta_18894.Upper

namespace PEqualNP.Outside.L_meta_18894
theorem upper52tests : have x1 : Finset (Fin (13 : ℕ)) := PEqualNP.HeptadCover.singerLines3 (0 : Fin (13 : ℕ)); let x2 : Fin (13 : ℕ) → Fin (13 : ℕ) → Fin (13 : ℕ) → Prop := fun (x2 x3 x4 : Fin (13 : ℕ)) => x4 ≠ (0 : Fin (13 : ℕ)) ∧ x3 ∈ PEqualNP.HeptadCover.singerLines3 x4 ∧ if x2 ∈ x1 then x3 = x2 else x3 ∉ x1; ∃ (x3 : PEqualNP.CircuitLowerBounds.Circuit) (x4 : Fin (13 : ℕ) → ℕ),   x3.size ≤ (52 : ℕ) ∧     PEqualNP.TopForm.IsAO2 (26 : ℕ) x3 ∧       (∀ x5 ∈ x3.gates, x5.inputs.Nodup) ∧         x3.output < (26 : ℕ) + x3.size ∧           (∀ x5 ∈ x1, x4 x5 < (26 : ℕ) + x3.size ∧ x4 x5 ≠ ↑x5) ∧             ∀ (x5 : Fin (13 : ℕ)),               have x6 : ℕ := if x5 ∈ x1 then x4 x5 else x3.output;               (∀ (x7 x8 : Fin (13 : ℕ)), x2 x5 x7 x8 → PEqualNP.BlindGate.wireValue x3 (26 : ℕ) (fun (x10 : Fin (26 : ℕ)) => Decidable.decide (x10 = Fin.natAdd (13 : ℕ) x8 ∨ x5 ∉ x1 ∧ x10 = Fin.castAdd (13 : ℕ) x7)) x6 = Bool.true) ∧ ∀ (x7 : Finset (Fin (13 : ℕ))), (∀ x8 ∈ x7, x8 ∉ x1) → (x5 ∈ x1 → x7 = x1ᶜ) → PEqualNP.BlindGate.wireValue x3 (26 : ℕ) (fun (x10 : Fin (26 : ℕ)) => Fin.addCases (fun (x11 : Fin (13 : ℕ)) => Decidable.decide (x11 ∈ x7 ∨ x11 ∈ x1)) (fun (x11 : Fin (13 : ℕ)) => Decidable.decide ¬∃ (x12 : Fin (13 : ℕ)), x2 x5 x12 x11 ∧ (x12 ∈ x7 ∨ x5 ∈ x1)) x10) x6 = Bool.false := by
  obtain ⟨C,W,sz,ao,no,out,aux,full⟩ := Upper.upper52
  exact ⟨C,W,sz,ao,no,out,aux,toTests C W full⟩
end PEqualNP.Outside.L_meta_18894
