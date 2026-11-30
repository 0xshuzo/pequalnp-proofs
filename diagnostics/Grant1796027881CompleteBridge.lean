import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_18974.Mono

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

end PEqualNP.Outside.L_meta_18974.Mono

namespace PEqualNP.Outside.L_meta_18974.Finite
open PEqualNP.CircuitLowerBounds



set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem key : ∀ a b c d : Fin 13, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    (Finset.univ.filter fun e : Fin 13 =>
      ¬(a = e ∨ a = e + 1 ∨ a = e + 3 ∨ a = e + 9) ∧ ¬(b = e ∨ b = e + 1 ∨ b = e + 3 ∨ b = e + 9) ∧
      ¬(c = e ∨ c = e + 1 ∨ c = e + 3 ∨ c = e + 9) ∧ ¬(d = e ∨ d = e + 1 ∨ d = e + 3 ∨ d = e + 9)).card ≤ 3 := by
  decide +kernel

end PEqualNP.Outside.L_meta_18974.Finite

open PEqualNP.Outside.L_meta_18974.Finite PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_meta_18974.smallSide : ∀ (x1 x2 : Finset (Fin (13 : ℕ))), (∀ x3 ∈ x1, ∀ x5 ∈ x2, ¬(x3 = x5 ∨ x3 = x5 + (1 : Fin (13 : ℕ)) ∨ x3 = x5 + (3 : Fin (13 : ℕ)) ∨ x3 = x5 + (9 : Fin (13 : ℕ)))) → x1.card ≤ (3 : ℕ) ∨ x2.card ≤ (3 : ℕ) := by
  intro X Y h
  by_contra hc
  push_neg at hc
  obtain ⟨hX, hY⟩ := hc
  have h4 : ∃ a ∈ X, ∃ b ∈ X, ∃ c ∈ X, ∃ d ∈ X, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (by omega : 0 < X.card)
    have c1 : (X.erase a).card = X.card - 1 := Finset.card_erase_of_mem ha
    obtain ⟨b, hb⟩ := Finset.card_pos.1 (by omega : 0 < (X.erase a).card)
    have c2 : ((X.erase a).erase b).card = (X.erase a).card - 1 := Finset.card_erase_of_mem hb
    obtain ⟨c, hc⟩ := Finset.card_pos.1 (by omega : 0 < ((X.erase a).erase b).card)
    have c3 : (((X.erase a).erase b).erase c).card = ((X.erase a).erase b).card - 1 :=
      Finset.card_erase_of_mem hc
    obtain ⟨d, hd⟩ := Finset.card_pos.1 (by omega : 0 < (((X.erase a).erase b).erase c).card)
    simp only [Finset.mem_erase] at hb hc hd
    exact ⟨a, ha, b, hb.2, c, hc.2.2, d, hd.2.2.2, fun h => hb.1 h.symm, fun h => hc.2.1 h.symm,
      fun h => hd.2.2.1 h.symm, fun h => hc.1 h.symm, fun h => hd.2.1 h.symm, fun h => hd.1 h.symm⟩
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hac, had, hbc, hbd, hcd⟩ := h4
  have hsub : Y ⊆ Finset.univ.filter fun e : Fin 13 =>
      ¬(a = e ∨ a = e + 1 ∨ a = e + 3 ∨ a = e + 9) ∧ ¬(b = e ∨ b = e + 1 ∨ b = e + 3 ∨ b = e + 9) ∧
      ¬(c = e ∨ c = e + 1 ∨ c = e + 3 ∨ c = e + 9) ∧ ¬(d = e ∨ d = e + 1 ∨ d = e + 3 ∨ d = e + 9) := by
    intro e he
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h a ha e he, h b hb e he, h c hc e he, h d hd e he⟩
  have h1 := Finset.card_le_card hsub
  have h2 := key a b c d hab hac had hbc hbd hcd
  omega
namespace PEqualNP.Outside.L_meta_18974
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev V := Fin 13
abbrev A := Finset V
def seeds : List Nat := [67117057,67239937,67100672,25018369,7962627,24444933,7405575,6815755,23330829,5799955,22282261,21757977,19988517,19415081,6619269,2179233]
def units : List V := [1,3,9]
def I (p l:V) : Prop := ∃ d∈([0,1,3,9]:List V), p=l+d
instance (p l:V) : Decidable (I p l) := by unfold I;infer_instance
def inputs (P L:A) : Fin 26 → Bool := Fin.append (fun i=>decide (i∈P)) (fun j=>decide (j∈L))
def sample (r:Nat) (a b:V) (q:Bool):Fin 26→Bool :=
  let P := fun i : V => r.testBit (a*i+b).val
  let L := fun i : V => r.testBit ((a*i+b).val+13)
  if q=true then Fin.append (fun i => L (-i)) (fun i => P (-i)) else Fin.append P L
def tested (C:Circuit) := ∀ r∈seeds, ∀ a∈units, ∀ (b:V) (q:Bool), circuitFun 26 C (sample r a b q)=r.testBit 26
def actual (v:Fin 26→Bool) := decide (∃ p l:V,I p l ∧ v (Fin.castAdd 13 p)=true ∧ v (Fin.natAdd 13 l)=true)
def complete (C:Circuit) := ∀ v, circuitFun 26 C v = actual v
def avoid (P:A) := Finset.univ.filter (fun l => ∀ p∈P, ¬ I p l)
def avoidR (L:A) := Finset.univ.filter (fun p => ∀ l∈L, ¬ I p l)
def boundary (C:Circuit) :=
 (∀ p l:V, I p l → circuitFun 26 C (inputs {p} {l})=true) ∧
 (∀ P:A, P.card≤3 → circuitFun 26 C (inputs P (avoid P))=false) ∧
 (∀ L:A, L.card≤3 → circuitFun 26 C (inputs (avoidR L) L)=false)
theorem evalMono {C:Circuit} (hm:Monotone2 C) {x y:Fin 26→Bool}
  (xy:∀ k, x k=true → y k=true) (on:circuitFun 26 C x=true) : circuitFun 26 C y=true := by
  have hh : ∀ g∈C.gates, g.op=GateOp.and ∨ g.op=GateOp.or := fun g hg => (hm g hg).1
  have le : circuitFun 26 C x ≤ circuitFun 26 C y := by
    apply Mono.foldl_mono C.gates hh (List.ofFn x) (List.ofFn y) (by simp)
    intro i
    by_cases hi:i<26
    · simp only [List.getD_eq_getElem?_getD,List.getElem?_ofFn,hi,↓reduceDIte,Option.getD_some]
      cases e:x ⟨i,hi⟩
      · exact Bool.false_le _
      · rw [xy _ e]
    · have hx : (List.ofFn x).length ≤ i := by simp;omega
      have hy : (List.ofFn y).length ≤ i := by simp;omega
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none hx,List.getElem?_eq_none hy]
  exact Bool.eq_true_of_true_le (on ▸ le)

theorem extending {P L P' L':A} (lp:P⊆P') (ll:L⊆L') (i:Fin 26)
    (h:inputs P L i=true): inputs P' L' i=true := by
  induction i using @Fin.addCases 13 13 with
  | left j =>
    simp only [inputs,Fin.append_left,decide_eq_true_eq] at h ⊢
    exact lp h
  | right j =>
    simp only [inputs,Fin.append_right,decide_eq_true_eq] at h ⊢
    exact ll h

theorem fromBoundary {C:Circuit} (hm:Monotone2 C) (bc:boundary C) : complete C := by
  intro x
  let P:A := Finset.univ.filter (fun p:V=>x (Fin.castAdd 13 p)=true)
  let L:A := Finset.univ.filter (fun l:V=>x (Fin.natAdd 13 l)=true)
  have hP (p:V) : p∈P ↔ x (Fin.castAdd 13 p)=true := by simp [P]
  have hL (l:V) : l∈L ↔ x (Fin.natAdd 13 l)=true := by simp [L]
  have hx:inputs P L=x := by
    funext i
    induction i using @Fin.addCases 13 13 with
    | left j => simp [inputs,P,Fin.append_left]
    | right j => simp [inputs,L,Fin.append_right]
  apply Bool.eq_iff_iff.mpr
  change circuitFun 26 C x=true ↔ decide (∃p l:V, I p l ∧ x (Fin.castAdd 13 p)=true ∧ x (Fin.natAdd 13 l)=true)=true
  rw [decide_eq_true_eq]
  constructor
  · intro on
    by_contra noFlag
    have free (p:V) (hp:p∈P) (l:V) (hl:l∈L) : ¬I p l :=
      fun edge=>noFlag ⟨p,l,edge,(hP p).mp hp,(hL l).mp hl⟩
    have small := smallSide P L (fun p hp l hl => by
      simpa [I, List.mem_cons,List.not_mem_nil] using free p hp l hl)
    rw [←hx] at on
    rcases small with sl|sr
    · have inc : L⊆avoid P := fun l hl=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun p hp=>free p hp l hl⟩
      have bad := evalMono hm (extending (P':=P) (by exact fun _ h=>h) inc) on
      rw [bc.2.1 P sl] at bad
      contradiction
    · have inc : P⊆avoidR L := fun p hp=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun l hl=>free p hp l hl⟩
      have bad := evalMono hm (extending inc (L':=L) (by exact fun _ h=>h)) on
      rw [bc.2.2 L sr] at bad
      contradiction
  · rintro ⟨p,l,edge,hp,hl⟩
    rw [←hx]
    exact evalMono hm (extending (Finset.singleton_subset_iff.mpr ((hP p).mpr hp))
      (Finset.singleton_subset_iff.mpr ((hL l).mpr hl))) (bc.1 p l edge)
end PEqualNP.Outside.L_meta_18974
