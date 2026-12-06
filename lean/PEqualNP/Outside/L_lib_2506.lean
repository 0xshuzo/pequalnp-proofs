import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2506_aux

open Finset
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover
open scoped Classical

noncomputable section

def pins (C : Circuit) := C.gates.flatMap (fun g => g.inputs) ++ [C.output]
def forks (C : Circuit) (n : ℕ) :=
  (range C.size).filter (fun j => 2≤(pins C).count (n+j))

def tape {β : Type} (n : ℕ) (gs : List Gate) (init : List β) (d : β)
    (step : ℕ→GateOp→List β→β) : List β :=
  gs.foldl (fun w g => w++[step (w.length-n) g.op (g.inputs.map (fun a => w.getD a d))]) init

lemma tape_len {β : Type} (n : ℕ) (gs : List Gate) (init : List β) (d : β)
    (step : ℕ→GateOp→List β→β) : (tape n gs init d step).length=init.length+gs.length := by
  unfold tape
  induction gs generalizing init with
  | nil => simp
  | cons a gs ih => simp only [List.foldl_cons]; rw [ih]; simp; omega

lemma tape_snoc {β : Type} (n : ℕ) (gs : List Gate) (init : List β) (d : β)
    (step : ℕ→GateOp→List β→β) (g : Gate) (h : init.length=n) :
    tape n (gs++[g]) init d step =
       tape n gs init d step ++ [step gs.length g.op (g.inputs.map (fun a => (tape n gs init d step).getD a d))] := by
  unfold tape
  rw [List.foldl_append]
  change _ ++ [_] = _ ++ [_]
  have e : (tape n gs init d step).length-n=gs.length := by rw [tape_len,h]; omega
  exact congrArg (fun q => tape n gs init d step ++ [step q g.op (g.inputs.map (fun a => (tape n gs init d step).getD a d))]) e

lemma tape_input {β : Type} (n : ℕ) (gs : List Gate) (init : List β) (d : β)
    (step : ℕ→GateOp→List β→β) (h : init.length=n) {i : ℕ} (hi : i<n) :
    (tape n gs init d step).getD i d=init.getD i d := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih =>
    rw [tape_snoc _ _ _ _ _ _ h,List.getD_append]
    · exact ih
    · rw [tape_len,h]
      omega

def legal (n : ℕ) (gs : List Gate) :=
  ∀ (j : ℕ) (h : j<gs.length), ∀ a∈gs[j].inputs,a<n+j

lemma tape_gate {β : Type} (n : ℕ) (gs : List Gate) (init : List β) (d : β)
    (step : ℕ→GateOp→List β→β) (h : init.length=n) (back : legal n gs)
    (j : ℕ) (hj : j<gs.length) :
    (tape n gs init d step).getD (n+j) d =
      step j gs[j].op (gs[j].inputs.map (fun a => (tape n gs init d step).getD a d)) := by
  induction gs using List.reverseRecOn with
  | nil => simp at hj
  | append_singleton gs g ih =>
    have hlen : (tape n gs init d step).length=n+gs.length := by rw [tape_len,h]
    have hJ : j≤gs.length := by simp at hj; omega
    by_cases eq : j=gs.length
    · subst j
      have e : (gs++[g])[gs.length]=g := by simp
      have hd : ∀ a∈g.inputs,a<n+gs.length := by simpa only [e] using back gs.length hj
      rw [e,tape_snoc _ _ _ _ _ _ h,List.getD_append_right _ _ _ _ (by rw [hlen])]
      simp only [hlen,Nat.sub_self,List.getD_cons_zero]
      congr 1
      apply List.map_congr_left
      intro a ha
      rw [List.getD_append _ _ _ _ (hlen.symm ▸ hd a ha)]
    · have l : j<gs.length := by omega
      have e : (gs++[g])[j]=gs[j] := List.getElem_append_left l
      have hrec : legal n gs := fun a ha i hi => back a (by simp; omega) i (by rwa [List.getElem_append_left ha])
      have hd : ∀ a∈gs[j].inputs,a<n+j := hrec j l
      rw [e,tape_snoc _ _ _ _ _ _ h,List.getD_append _ _ _ _ (by rw [hlen]; omega),ih hrec l]
      congr 1
      apply List.map_congr_left
      intro a ha
      rw [List.getD_append _ _ _ _ (by have := hd a ha; rw [hlen]; omega)]

lemma gate_at_eq (C : Circuit) (j : ℕ) (h : j<C.size) : gateAt C j=C.gates[j] :=
  List.getD_eq_getElem _ _ h

lemma legal_of_back {n : ℕ} {C : Circuit} (rb : ReadsBack n C) : legal n C.gates :=
  fun j h a ha => rb j h a (by rwa [gate_at_eq C j h])

def run {β : Type} (n : ℕ) (C : Circuit) (x : ℕ→β) (d : β) (f : ℕ→GateOp→List β→β) (a : ℕ) :=
  (tape n C.gates (List.ofFn (fun i : Fin n => x i)) d f).getD a d

lemma run_input {β : Type} {n : ℕ} {C : Circuit} (x : ℕ→β) (d : β)
    (f : ℕ→GateOp→List β→β) (i : ℕ) (hi : i<n) : run n C x d f i=x i := by
  unfold run
  rw [tape_input _ _ _ _ _ (by simp) hi,List.getD_eq_getElem _ _ (by simpa using hi)]
  simp

lemma run_gate {β : Type} {n : ℕ} {C : Circuit} (rb : ReadsBack n C) (x : ℕ→β) (d : β)
    (f : ℕ→GateOp→List β→β) (j : ℕ) (hj : j<C.size) :
    run n C x d f (n+j)=f j (gateAt C j).op ((gateAt C j).inputs.map (run n C x d f)) := by
  unfold run
  rw [tape_gate _ _ _ _ _ (by simp) (legal_of_back rb) j hj,gate_at_eq C j hj]

def weight (C : Circuit) (n x : ℕ) :=
  run n C (fun i => if i=x then 1 else 0) (0:ℕ)
    (fun j _ v => if j∈forks C n then 0 else v.sum)

def flow (C : Circuit) (n x j : ℕ) := ((gateAt C j).inputs.map (weight C n x)).sum

lemma weight_raw (C : Circuit) {n : ℕ} (x a : ℕ) (h : a<n) :
    weight C n x a=if a=x then 1 else 0 := run_input _ _ _ _ h

lemma weight_gate {n : ℕ} {C : Circuit} (rb : ReadsBack n C) (x j : ℕ) (h : j<C.size) :
    weight C n x (n+j)=if j∈forks C n then 0 else flow C n x j := run_gate rb _ _ _ _ h

lemma sum_weighted (L : List ℕ) (W : ℕ→ℕ) {N : ℕ} (hb : ∀ i∈L,i<N) :
    (L.map W).sum = ∑ i∈range N,(L.count i)*W i := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha := hb a (by simp)
    have hl := ih (fun i hi => hb i (List.mem_cons_of_mem _ hi))
    simp only [List.map_cons,List.sum_cons,hl]
    have term (i : ℕ) :
        (a::L).count i*W i = L.count i*W i+(if i=a then W a else 0) := by
      rw [List.count_cons]
      by_cases e : i=a
      · subst i; simp [add_mul]
      · simp [beq_eq_false_iff_ne.mpr (Ne.symm e),e]
    simp_rw [term,sum_add_distrib]
    rw [sum_ite_eq',if_pos (mem_range.mpr ha),add_comm]

lemma operand_sum (C : Circuit) (W : ℕ→ℕ) :
    ((pins C).map W).sum = (∑ j∈range C.size, ((gateAt C j).inputs.map W).sum)+W C.output := by
  unfold pins
  simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,add_zero]
  congr 1
  have L : C.gates=List.ofFn (fun j : Fin C.size => gateAt C j) := by
    conv_lhs => rw [←List.ofFn_getElem (xs:=C.gates)]
    exact congrArg List.ofFn (funext fun j => (gate_at_eq C j _).symm)
  have h : ((C.gates.flatMap (fun g => g.inputs)).map W).sum =
      ((C.gates.map (fun g => (g.inputs.map W).sum))).sum := by
    induction C.gates with
    | nil => rfl
    | cons a as ih => simp [List.flatMap_cons,List.map_append,List.sum_append,ih]
  rw [h,L,List.map_ofFn,List.sum_ofFn]
  exact Fin.sum_univ_eq_sum_range (fun j => ((gateAt C j).inputs.map W).sum) C.size

lemma flow_total {n : ℕ} {C : Circuit} (rb : ReadsBack n C)
    (hout : C.output<n+C.size) (trim : ∀ j : Fin C.size, 0 < (pins C).count (n+j.val))
    (x : ℕ) (hx : x<n) :
    (∑ j∈forks C n,flow C n x j)+weight C n x C.output = (pins C).count x := by
  have hp : ∀ a∈pins C,a<n+C.size := by
    intro a ha
    rw [pins,List.mem_append] at ha
    rcases ha with ha | ha
    · obtain ⟨g,hg,hi⟩ := List.mem_flatMap.mp ha
      obtain ⟨j,hj,hj'⟩ := List.mem_iff_getElem.mp hg
      change j<C.size at hj
      have he : gateAt C j=g := (gate_at_eq C j hj).trans hj'
      exact (rb j hj a (by rwa [he])).trans_le (by omega)
    · have h : a=C.output := by simpa using ha
      exact h ▸ hout
  have H := (operand_sum C (weight C n x)).symm.trans (sum_weighted (pins C) (weight C n x) hp)
  rw [sum_range_add] at H
  have raw : (∑ i∈range n,(pins C).count i*weight C n x i)=(pins C).count x := by
    calc
      _ = ∑ i∈range n,(if i=x then (pins C).count x else 0) := by
        apply sum_congr rfl
        intro i hi
        rw [weight_raw C x i (mem_range.mp hi)]
        by_cases h : i=x <;> simp [h]
      _ = _ := by rw [sum_ite_eq',if_pos (mem_range.mpr hx)]
  have gated : (∑ j∈range C.size,(pins C).count (n+j)*weight C n x (n+j)) =
      ∑ j∈(range C.size).filter (fun j => j∉forks C n), flow C n x j := by
    rw [sum_filter]
    apply sum_congr rfl
    intro j hj
    have l := mem_range.mp hj
    rw [weight_gate rb x j l]
    by_cases hF : j∈forks C n
    · simp [hF]
    · have hc : (pins C).count (n+j)=1 := by
        have h₁ : 0 < (pins C).count (n+j) := trim ⟨j,l⟩
        have h₂ : ¬2≤(pins C).count (n+j) := fun ht => hF (mem_filter.mpr ⟨hj,ht⟩)
        omega
      simp [hF,hc]
  rw [raw,gated] at H
  have hF : (range C.size).filter (fun j => j ∈ forks C n)=forks C n := by
    ext j
    simp only [mem_filter]
    exact ⟨And.right,fun h => ⟨(mem_filter.mp h).1,h⟩⟩
  have e := sum_filter_add_sum_filter_not (range C.size) (fun j => j∈forks C n) (flow C n x)
  rw [hF] at e
  change (∑ j∈range C.size,flow C n x j)+weight C n x C.output =
    (pins C).count x+(∑ j∈(range C.size).filter (fun j => j∉forks C n),flow C n x j) at H
  omega

def vRun (C : Circuit) (n : ℕ) (raw : ℕ→Bool) :=
  run n C raw false (fun _ op v => op.eval v)

def fRun (C : Circuit) (n : ℕ) (raw : ℕ→Bool) (s : Finset ℕ) :=
  run n C raw false (fun j op v => if j∈forks C n then decide (j∈s) else op.eval v)

def gateEval (C : Circuit) (j : ℕ) (x : ℕ→Bool) :=
  (gateAt C j).op.eval ((gateAt C j).inputs.map x)

lemma vRun_raw (C : Circuit) (n : ℕ) (raw : ℕ→Bool) (i : ℕ) (hi : i<n) :
    vRun C n raw i=raw i := run_input _ _ _ _ hi

lemma fRun_raw (C : Circuit) (n : ℕ) (raw : ℕ→Bool) (s : Finset ℕ) (i : ℕ) (hi : i<n) :
    fRun C n raw s i=raw i := run_input _ _ _ _ hi

lemma vRun_gate {n : ℕ} {C : Circuit} (rb : ReadsBack n C) (raw : ℕ→Bool) (j : ℕ) (hj : j<C.size) :
    vRun C n raw (n+j)=gateEval C j (vRun C n raw) := run_gate rb _ _ _ _ hj

lemma fRun_gate {n : ℕ} {C : Circuit} (rb : ReadsBack n C) (raw : ℕ→Bool)
    (s : Finset ℕ) (j : ℕ) (hj : j<C.size) :
    fRun C n raw s (n+j)=if j∈forks C n then decide (j∈s) else gateEval C j (fRun C n raw s) :=
  run_gate rb _ _ _ _ hj

lemma g_congr (C : Circuit) (j : ℕ) (x y : ℕ→Bool) (h : ∀ i∈(gateAt C j).inputs,x i=y i) :
    gateEval C j x=gateEval C j y := by
  unfold gateEval
  rw [List.map_congr_left h]

lemma g_mono (C : Circuit) (j : ℕ) (x y : ℕ→Bool)
    (ho : (gateAt C j).op=.and ∨ (gateAt C j).op=.or)
    (h : ∀ i∈(gateAt C j).inputs,x i≤y i) :
    gateEval C j x≤gateEval C j y := by
  have hm : ∀ i ∈ (gateAt C j).inputs, x i=true → y i=true :=
    fun i hi => Bool.le_iff_imp.mp (h i hi)
  apply Bool.le_iff_imp.mpr
  unfold gateEval
  rcases ho with ho | ho
  · rw [ho]
    simp only [GateOp.eval,List.all_map,Function.comp_def,List.all_eq_true]
    exact fun e i hi => hm i hi (e i hi)
  · rw [ho]
    simp only [GateOp.eval,List.any_map,Function.comp_def,List.any_eq_true]
    exact fun ⟨i,hi,e⟩ => ⟨i,hi,hm i hi e⟩

lemma list_weight_zero (x : ℕ→ℕ) (L : List ℕ) (h : (L.map x).sum=0) :
    ∀ a∈L,x a=0 := by
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,Nat.add_eq_zero] at h
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h.1
    · exact ih h.2 b hb

lemma flow_zero {C : Circuit} {n x j : ℕ} (h : flow C n x j=0) (a : ℕ) (ha : a∈(gateAt C j).inputs) :
    weight C n x a=0 := list_weight_zero _ _ h a ha

def signature (C : Circuit) (n : ℕ) (raw : ℕ→Bool) :=
  (forks C n).filter (fun j => vRun C n raw (n+j)=true)

lemma signature_eval (C : Circuit) (n : ℕ) (raw : ℕ→Bool) (j : ℕ) (hj : j∈forks C n) :
    decide (j∈signature C n raw)=vRun C n raw (n+j) := by
  cases e : vRun C n raw (n+j) <;> simp [signature,hj,e]

lemma freeze_eq {C : Circuit} {n : ℕ} (rb : ReadsBack n C) (raw : ℕ→Bool) :
    ∀ w < n+C.size, fRun C n raw (signature C n raw) w=vRun C n raw w := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw
    by_cases hl : w<n
    · simp only [vRun_raw C n raw w hl,fRun_raw C n raw _ w hl]
    · let j := w-n
      have e : w=n+j := by dsimp [j]; omega
      have hJ : j<C.size := by omega
      rw [e,fRun_gate rb raw _ j hJ]
      by_cases hf : j∈forks C n
      · rw [if_pos hf,signature_eval C n raw j hf]
      · rw [if_neg hf,vRun_gate rb raw j hJ]
        apply g_congr
        intro a ha
        have lt := rb j hJ a ha
        exact ih a (by omega) (by omega)

lemma freeze_agree {C : Circuit} {n : ℕ} (rb : ReadsBack n C) (x y : ℕ→Bool)
    (S : Finset ℕ) (a b : ℕ)
    (hRaw : ∀ i<n, i≠a → i≠b → x i=y i) :
    ∀ w < n+C.size, weight C n a w=0 → weight C n b w=0 → fRun C n x S w=fRun C n y S w := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw hA hB
    by_cases hl : w<n
    · rw [fRun_raw C n x S w hl,fRun_raw C n y S w hl]
      rw [weight_raw C a w hl] at hA
      rw [weight_raw C b w hl] at hB
      exact hRaw w hl (by intro e; simp [e] at hA) (by intro e; simp [e] at hB)
    · let j := w-n
      have e : w=n+j := by dsimp [j]; omega
      have hJ : j<C.size := by omega
      rw [e,fRun_gate rb x S j hJ,fRun_gate rb y S j hJ]
      by_cases hF : j∈forks C n
      · rw [if_pos hF,if_pos hF]
      · rw [if_neg hF,if_neg hF]
        rw [e,weight_gate rb a j hJ,if_neg hF] at hA
        rw [e,weight_gate rb b j hJ,if_neg hF] at hB
        apply g_congr
        intro i hi
        have lt := rb j hJ i hi
        exact ih i (by omega) (by omega) (flow_zero hA i hi) (flow_zero hB i hi)

lemma compare {C : Circuit} {n : ℕ} (rb : ReadsBack n C)
    (op : ∀ g∈C.gates, g.op=.and ∨ g.op=.or)
    (x y : ℕ→Bool) (S : Finset ℕ) (a : ℕ)
    (hRaw : ∀ i<n, i≠a → x i≤y i)
    (hFork : ∀ j∈forks C n, 0 < flow C n a j → j∈S)
    (hShut : ∀ j∈forks C n, gateEval C j (fRun C n y S)≤decide (j∈S)) :
    ∀ w < n+C.size, weight C n a w=0 → vRun C n x w≤fRun C n y S w := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw hA
    by_cases hl : w<n
    · rw [vRun_raw C n x w hl,fRun_raw C n y S w hl]
      rw [weight_raw C a w hl] at hA
      exact hRaw w hl (by intro e; simp [e] at hA)
    · let j := w-n
      have e : w=n+j := by dsimp [j]; omega
      have hJ : j<C.size := by omega
      have ho : (gateAt C j).op=.and ∨ (gateAt C j).op=.or :=
        op _ (by rw [gate_at_eq C j hJ]; exact List.getElem_mem hJ)
      have localMono (ha : flow C n a j=0) : gateEval C j (vRun C n x)≤gateEval C j (fRun C n y S) := by
        apply g_mono _ _ _ _ ho
        intro i hi
        have lt := rb j hJ i hi
        exact ih i (by omega) (by omega) (flow_zero ha i hi)
      rw [e,vRun_gate rb x j hJ,fRun_gate rb y S j hJ]
      by_cases hF : j∈forks C n
      · rw [if_pos hF]
        by_cases ha : flow C n a j=0
        · exact (localMono ha).trans (hShut j hF)
        · have inc := hFork j hF (Nat.pos_of_ne_zero ha)
          rw [decide_eq_true inc]
          exact Bool.le_true _
      · rw [if_neg hF]
        rw [e,weight_gate rb a j hJ,if_neg hF] at hA
        exact localMono hA

lemma gate_shut {C : Circuit} {n : ℕ} (rb : ReadsBack n C) (raw : ℕ→Bool) :
    ∀ j∈forks C n, gateEval C j (fRun C n raw (signature C n raw)) ≤ decide (j∈signature C n raw) := by
  intro j hj
  have l := mem_range.mp (mem_filter.mp hj).1
  apply le_of_eq
  rw [signature_eval C n raw j hj,vRun_gate rb raw j l]
  apply g_congr
  intro a ha
  exact freeze_eq rb raw a ((rb j l a ha).trans_le (by omega))

def rawMask {n : ℕ} (i j : Fin n) (w : ℕ) : Bool := decide (w=i.val ∨ w=n+j.val)

lemma raw_init {n : ℕ} (i j : Fin n) :
    List.ofFn (fun u : Fin (n+n) => rawMask i j u.val) = PEqualNP.Represents.oneEach i j := by
  unfold PEqualNP.Represents.oneEach
  apply List.ext_getElem (by simp)
  intro w hl hr
  simp only [List.length_ofFn] at hl
  rw [List.getElem_ofFn]
  by_cases hw : w<n
  · rw [List.getElem_append_left (by simpa using hw),List.getElem_ofFn]
    have ex : w≠n+j.val := by omega
    simp [rawMask,ex,Fin.ext_iff]
  · rw [List.getElem_append_right (by simpa using (show n≤w by omega)),List.getElem_ofFn]
    have ex : w≠i.val := by have := i.isLt; omega
    have eq : (w=i.val ∨ w=n+j.val) ↔ w-n=j.val := by
      rw [or_iff_right ex]
      omega
    simp [rawMask,Fin.ext_iff,eq]

lemma actual_eq {n : ℕ} (C : Circuit) (i j : Fin n) (w : ℕ) :
    vRun C (n+n) (rawMask i j) w=(C.wires (PEqualNP.Represents.oneEach i j)).getD w false := by
  unfold vRun run tape Circuit.wires
  rw [raw_init]

lemma rawR {n : ℕ} (i k : Fin n) (w : ℕ) (hn : w≠i.val) :
    rawMask i k w≤rawMask k k w := by
  apply Bool.le_iff_imp.mpr
  simp [rawMask,hn] <;> tauto

lemma rawC {n : ℕ} (i k : Fin n) (w : ℕ) (hn : w≠n+i.val) :
    rawMask k i w≤rawMask k k w := by
  apply Bool.le_iff_imp.mpr
  simp [rawMask,hn] <;> tauto

def sig {n : ℕ} (C : Circuit) (i : Fin n) := signature C (n+n) (rawMask i i)

def ex {n : ℕ} (C : Circuit) (i : Fin n) :=
  (sig C i).filter (fun j => gateEval C j (fRun C (n+n) (fun _ => false) (sig C i))=false)

lemma exc_has {n : ℕ} {C : Circuit} (rb : ReadsBack (n+n) C) (i : Fin n) (j : ℕ) (hj : j∈ex C i) :
    0 < flow C (n+n) i.val j + flow C (n+n) (n+i.val) j := by
  by_contra! bad
  obtain ⟨hs,base⟩ := mem_filter.mp hj
  have hs' := mem_filter.mp hs
  have l := mem_range.mp (mem_filter.mp hs'.1).1
  have agree : gateEval C j (fRun C (n+n) (rawMask i i) (sig C i)) =
      gateEval C j (fRun C (n+n) (fun _ => false) (sig C i)) := by
    apply g_congr
    intro a ha
    apply freeze_agree rb (rawMask i i) (fun _=>false) (sig C i) i.val (n+i.val)
    · intro v hv h₁ h₂
      simp [rawMask,h₁,h₂]
    · exact (rb j l a ha).trans_le (by omega)
    · apply flow_zero _ a ha; omega
    · apply flow_zero _ a ha; omega
  have ef : gateEval C j (fRun C (n+n) (rawMask i i) (sig C i))=vRun C (n+n) (rawMask i i) (n+n+j) := by
    rw [vRun_gate rb (rawMask i i) j l]
    apply g_congr
    intro a ha
    exact freeze_eq rb _ a ((rb j l a ha).trans_le (by omega))
  rw [ef,hs'.2,base] at agree
  contradiction


end

namespace TreeCode

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover

inductive Tree where
  | var (i : Nat)
  | bin (b : Bool) (l r : Tree)

def op (b : Bool) : GateOp := if b then .and else .or
def ev (x : Nat → Bool) : Tree → Bool
  | .var i => x i
  | .bin b l r => if b then ev x l && ev x r else ev x l || ev x r
def leaves : Tree → List Nat
  | .var i => [i]
  | .bin _ l r => leaves l ++ leaves r
def cost : Tree → Nat
  | .var _ => 0
  | .bin _ l r => cost l+cost r+1
def restrict (m : Nat) (T : Tree) := ∀ i∈leaves T, i < m

def emit (s : Nat) : Tree → List Gate × Nat
  | .var i => ([],i)
  | .bin b l r =>
    let (g,a) := emit s l
    let (h,c) := emit (s+g.length) r
    (g++h++[⟨op b,[a,c]⟩],s+g.length+h.length)

def step (x : List Bool) (g : Gate) := x ++ [g.op.eval (g.inputs.map fun a => x.getD a false)]
def vals (G : List Gate) (x : List Bool) := G.foldl step x
def pins (D : List Gate × Nat) := D.1.flatMap (fun g => g.inputs) ++ [D.2]

theorem length_vals (g : List Gate) (x : List Bool) : (vals g x).length = x.length+g.length := by
  induction g generalizing x with
  | nil => simp [vals]
  | cons a g ih =>
    change (vals g (step x a)).length = _
    rw [ih]
    simp [step,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem extend_vals (g : List Gate) (x : List Bool) :
    ∃ t, vals g x = x++t := by
  induction g generalizing x with
  | nil => exact ⟨[],by simp [vals]⟩
  | cons a g ih =>
    obtain ⟨t,ht⟩ := ih (step x a)
    exact ⟨_,by simpa [vals,step,List.append_assoc] using ht⟩

theorem vals_append (g h : List Gate) (x : List Bool) :
    vals (g++h) x = vals h (vals g x) := List.foldl_append

theorem vals_old (g : List Gate) (x : List Bool) (i : Nat) (hi : i<x.length) :
    (vals g x).getD i false = x.getD i false := by
  obtain ⟨t,ht⟩ := extend_vals g x
  rw [ht,List.getD_append _ _ _ _ hi]

theorem last_val (g : Gate) (x : List Bool) :
    (vals [g] x).getD x.length false = g.op.eval (g.inputs.map fun a => x.getD a false) := by
  change (x++[_]).getD x.length false = _
  rw [List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self]
  rfl

theorem ev_agree (T : Tree) (x y : Nat → Bool) (h : ∀ i∈leaves T,x i=y i) :
    ev x T = ev y T := by
  induction T with
  | var i => exact h i (by simp [leaves])
  | bin b l r ihl ihr =>
    simp only [ev]
    rw [ihl (fun i hi => h i (List.mem_append_left _ hi)),
      ihr (fun i hi => h i (List.mem_append_right _ hi))]

theorem emit_len (T : Tree) (s : Nat) : (emit s T).1.length = cost T := by
  induction T generalizing s with
  | var i => rfl
  | bin b l r ihl ihr =>
    simp only [emit,Prod.eta,List.length_append,List.length_singleton,cost,ihl,ihr]

theorem emit_root (T : Tree) (s : Nat) : (emit s T).2 < s+(emit s T).1.length ∨
    ∃ i, T = .var i ∧ (emit s T).2 = i := by
  cases T
  · exact Or.inr ⟨_,rfl,rfl⟩
  · left
    simp only [emit,Prod.eta,List.length_append,List.length_singleton]
    omega

theorem emit_bounded (T : Tree) (s : Nat) (h : restrict s T) :
    (emit s T).2 < s+(emit s T).1.length := by
  rcases emit_root T s with he | ⟨i,rfl,he⟩
  · exact he
  · exact h i (by simp [leaves])

theorem eval_emit (T : Tree) (s : Nat) (x : List Bool) (hs : x.length=s) (hT : restrict s T) :
    (vals (emit s T).1 x).getD (emit s T).2 false = ev (fun i => x.getD i false) T := by
  induction T generalizing s x with
  | var i => rfl
  | bin b l r ihl ihr =>
    let L := emit s l
    let R := emit (s+L.1.length) r
    let v := vals L.1 x
    let z := vals R.1 v
    let g : Gate := ⟨op b,[L.2,R.2]⟩
    have hv : v.length = s+L.1.length := by simp [v,length_vals,hs]
    have hz : z.length = s+L.1.length+R.1.length := by simp [z,length_vals,hv]
    have hl : restrict s l := fun i hi => hT i (List.mem_append_left _ hi)
    have hr : restrict s r := fun i hi => hT i (List.mem_append_right _ hi)
    have hL := ihl s x hs hl
    have hR := ihr (s+L.1.length) v hv (fun i hi => (hr i hi).trans_le (by omega))
    change (vals (L.1++R.1++[g]) x).getD (s+L.1.length+R.1.length) false = _
    rw [vals_append,vals_append]
    change (vals [g] z).getD (s+L.1.length+R.1.length) false = _
    rw [← hz,last_val]
    have el : z.getD L.2 false = ev (fun i => x.getD i false) l := by
      change (vals R.1 v).getD L.2 false = _
      rw [vals_old _ _ _ (by rw [hv]; exact emit_bounded l s hl)]
      exact hL
    have er : z.getD R.2 false = ev (fun i => x.getD i false) r := by
      exact hR.trans (ev_agree r _ _ (fun i hi => vals_old _ _ _ (hs.symm ▸ hr i hi)))
    change (op b).eval [z.getD L.2 false,z.getD R.2 false] = _
    rw [el,er]
    cases b <;> simp [op,GateOp.eval,ev]

def legal (s : Nat) (G : List Gate) :=
  ∀ (j : Nat) (hj : j < G.length), ((G[j]'hj).op = .and ∨ (G[j]'hj).op = .or) ∧
    (G[j]'hj).inputs.length = 2 ∧ ∀ i ∈ (G[j]'hj).inputs, i < s+j

theorem legal_app {s : Nat} {G H : List Gate} (hG : legal s G) (hH : legal (s+G.length) H) :
    legal s (G++H) := by
  intro j hj
  by_cases h : j < G.length
  · simpa only [List.getElem_append_left h] using hG j h
  · have hj' : j-G.length < H.length := by simp only [List.length_append] at hj; omega
    have he : s+G.length+(j-G.length) = s+j := by omega
    simpa only [List.getElem_append_right (Nat.le_of_not_gt h),he] using hH _ hj'

theorem emit_legal (T : Tree) (s : Nat) (h : restrict s T) : legal s (emit s T).1 := by
  induction T generalizing s with
  | var i => simp [emit,legal]
  | bin b l r ihl ihr =>
    let L := emit s l
    let R := emit (s+L.1.length) r
    have hl : restrict s l := fun i hi => h i (List.mem_append_left _ hi)
    have hr : restrict (s+L.1.length) r := fun i hi =>
      (h i (List.mem_append_right _ hi)).trans_le (by omega)
    change legal s (L.1++R.1++[⟨op b,[L.2,R.2]⟩])
    apply legal_app (legal_app (ihl s hl) (ihr _ hr))
    intro j hj
    have e : j=0 := by simp at hj; omega
    subst j
    simp only [List.getElem_cons_zero,List.length_append,Nat.add_zero]
    change (op b = .and ∨ op b = .or) ∧ [L.2,R.2].length = 2 ∧
      ∀ i ∈ [L.2,R.2], i < s+(L.1.length+R.1.length)
    refine ⟨by cases b <;> simp [op],rfl,?_⟩
    intro a ha
    rw [List.mem_cons,List.mem_singleton] at ha
    rcases ha with rfl | rfl
    · have he := emit_bounded l s hl
      change L.2 < s+L.1.length at he
      omega
    · have he := emit_bounded r (s+L.1.length) hr
      change R.2 < s+L.1.length+R.1.length at he
      omega

theorem legal_ao {s : Nat} {G : List Gate} {o : Nat} (h : legal s G) :
    PEqualNP.TopForm.IsAO2 s ⟨G,o⟩ := by
  refine ⟨?_,?_,?_⟩
  · intro g hg
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hg
    exact (h j hj).1
  · intro j hj
    change ∀ i ∈ (G.getD j ⟨.or,[]⟩).inputs,i<s+j
    rw [List.getD_eq_getElem _ _ hj]
    exact (h j hj).2.2
  · intro g hg
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hg
    exact (h j hj).2.1

theorem count_bin (s : Nat) (b : Bool) (l r : Tree) (i : Nat) :
    (pins (emit s (.bin b l r))).count i =
      (pins (emit s l)).count i+(pins (emit (s+(emit s l).1.length) r)).count i+
        (if i=s+(emit s l).1.length+(emit (s+(emit s l).1.length) r).1.length then 1 else 0) := by
  simp only [emit,pins,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.count_append,List.count_cons,List.count_nil]
  by_cases h : i=s+(emit s l).1.length+(emit (s+(emit s l).1.length) r).1.length
  · simp [h]
    omega
  · simp [h,Ne.symm h]
    omega

theorem pin_count (T : Tree) (s i : Nat) :
    (pins (emit s T)).count i =
      (leaves T).count i + (if s ≤ i ∧ i < s+(emit s T).1.length then 1 else 0) := by
  induction T generalizing s with
  | var a => simp [emit,pins,leaves]
  | bin b l r ihl ihr =>
    let L := emit s l
    let R := emit (s+L.1.length) r
    rw [count_bin,ihl s,ihr _]
    change (leaves l).count i + (if s ≤ i ∧ i < s+L.1.length then 1 else 0) +
      ((leaves r).count i + (if s+L.1.length ≤ i ∧ i < s+L.1.length+R.1.length then 1 else 0)) +
      (if i=s+L.1.length+R.1.length then 1 else 0) = _
    have hE : (emit s (.bin b l r)).1.length = L.1.length+R.1.length+1 := by
      simp [emit,L,R,Nat.add_assoc]
    rw [hE]
    simp only [leaves,List.count_append]
    split <;> split <;> split <;> split <;> omega

theorem emit_pins_bound (T : Tree) {m s : Nat} (hT : restrict m T) {i : Nat}
    (hi : i ∈ pins (emit s T)) : i < m ∨ (s ≤ i ∧ i < s+(emit s T).1.length) := by
  classical
  have he := pin_count T s i
  by_cases h : i ∈ leaves T
  · exact Or.inl (hT i h)
  · right
    have hg := (List.count_pos_iff.mpr hi)
    rw [he,List.count_eq_zero_of_not_mem h,zero_add] at hg
    split at hg
    · assumption
    · omega

end TreeCode

noncomputable section

private abbrev Form := Bool ⊕ TreeCode.Tree

private def Form.val (x : Nat → Bool) : Form → Bool
  | .inl b => b
  | .inr t => TreeCode.ev x t

private def Form.terms : Form → List Nat
  | .inl _ => []
  | .inr t => TreeCode.leaves t

private def Form.reads (f : Form) (i : Nat) := f.terms.count i

private def combine (o : Bool) : Form → Form → Form
  | .inl a,.inl b => .inl (if o then a && b else a || b)
  | .inl a,.inr r => if a=o then .inr r else .inl a
  | .inr l,.inl b => if b=o then .inr l else .inl b
  | .inr l,.inr r => .inr (.bin o l r)

private theorem combine_val (o : Bool) (f g : Form) (x : Nat → Bool) :
    (combine o f g).val x = if o then f.val x && g.val x else f.val x || g.val x := by
  cases o <;> cases f with
  | inl f => cases f <;> cases g <;> simp [combine,Form.val]
  | inr f => cases g with
    | inl g => cases g <;> simp [combine,Form.val]
    | inr g => simp [combine,Form.val,TreeCode.ev]

private theorem combine_reads (o : Bool) (f g : Form) (i : Nat) :
    (combine o f g).reads i ≤ f.reads i+g.reads i := by
  cases f with
  | inl f =>
    cases g with
    | inl g => simp [combine,Form.reads,Form.terms]
    | inr g => by_cases h : f=o <;> simp [combine,h,Form.reads,Form.terms]
  | inr f =>
    cases g with
    | inl g => by_cases h : g=o <;> simp [combine,h,Form.reads,Form.terms]
    | inr g => simp [combine,Form.reads,Form.terms,TreeCode.leaves]

private theorem combine_safe (o : Bool) (f g : Form) (P : Nat → Prop)
    (h : ∀ i∈f.terms,P i) (hg : ∀ i∈g.terms,P i) :
    ∀ a∈(combine o f g).terms,P a := by
  rcases f with f | f <;> rcases g with g | g
  · simp [combine,Form.terms]
  · by_cases h' : f=o <;> simp_all [combine,Form.terms]
  · by_cases h' : g=o <;> simp_all [combine,Form.terms]
  · intro i hi
    exact (List.mem_append.mp hi).elim (h i) (hg i)

private def rawForm {n : Nat} (B : Finset (Fin n)) (a : Nat) : Form :=
  if h : a<n then if (⟨a,h⟩ : Fin n) ∈ B then .inr (.var a) else .inl false
  else if h : a-n<n then if (⟨a-n,h⟩ : Fin n) ∈ B then .inr (.var (a-n)) else .inl false
    else .inl false

private theorem raw_safe {n : Nat} (B : Finset (Fin n)) (a : Nat) :
    ∀ j∈(rawForm B a).terms, j<n := by
  unfold rawForm
  split <;> rename_i h
  · split <;> simp_all [Form.terms,TreeCode.leaves]
  · split <;> rename_i ha
    · split <;> simp_all [Form.terms,TreeCode.leaves]
    · simp [Form.terms]

private theorem raw_spec {n : Nat} (B : Finset (Fin n)) (x : Nat → Bool) (a : Nat) :
    (rawForm B a).val x = true ↔ ∃ i ∈ B, x i.val = true ∧ (a=i.val ∨ a=n+i.val) := by
  unfold rawForm
  by_cases h : a<n
  · let j : Fin n := ⟨a,h⟩
    rw [dite_eq_left h]
    change Form.val x (if j ∈ B then .inr (.var a) else .inl false) = true ↔ _
    constructor
    · by_cases hj : j∈B <;> simp [hj,Form.val,TreeCode.ev]
      exact fun h => ⟨j,hj,h,Or.inl rfl⟩
    · rintro ⟨i,hi,hx,he | he⟩
      · have eq : j=i := Fin.ext he
        simp [eq,hi,Form.val,TreeCode.ev,he,hx]
      · omega
  · rw [dite_eq_right h]
    by_cases hf : a-n<n
    · let j : Fin n := ⟨a-n,hf⟩
      rw [dite_eq_left hf]
      change Form.val x (if j ∈ B then .inr (.var (a-n)) else .inl false) = true ↔ _
      constructor
      · by_cases hj : j∈B <;> simp [hj,Form.val,TreeCode.ev]
        exact fun hx => ⟨j,hj,hx,Or.inr (by change a=n+(a-n); omega)⟩
      · rintro ⟨i,hi,hx,he | he⟩
        · omega
        · have he' : a-n=i.val := by omega
          have eq : j=i := Fin.ext he'
          simp [eq,hi,Form.val,TreeCode.ev,he',hx]
    · rw [dite_eq_right hf]
      simp only [Form.val,Bool.false_eq_true,false_iff]
      rintro ⟨i,hi,hx,he | he⟩ <;> omega

private theorem raw_cost {n : Nat} (B : Finset (Fin n)) (a : Nat) (i : Fin n) :
    (rawForm B a).reads i.val ≤ (if a=i.val then 1 else 0)+(if a=n+i.val then 1 else 0) := by
  unfold rawForm
  by_cases ha : a<n
  · rw [dite_eq_left ha]
    split
    · by_cases he : a=i.val <;> simp [Form.reads,Form.terms,TreeCode.leaves,he,eq_comm]
    · simp [Form.reads,Form.terms]
  · rw [dite_eq_right ha]
    split
    · split
      · have eq : a-n=i.val ↔ a=n+i.val := by omega
        by_cases he : a=n+i.val <;> simp [Form.reads,Form.terms,TreeCode.leaves,beq_iff_eq,eq,he,eq_comm]
      · simp [Form.reads,Form.terms]
    · simp [Form.reads,Form.terms]

private def make (o : GateOp) (l : List Form) : Form :=
  combine (decide (o = .and)) (l.headD (.inl false)) (l.getD 1 (.inl false))

private def cut {n : Nat} (C : Circuit) (B : Finset (Fin n)) (S : Finset Nat) :=
  run (n+n) C (rawForm B) (.inl false) (fun j op v => if j∈forks C (n+n) then .inl (decide (j∈S)) else make op v)

private def cap {n : Nat} (C : Circuit) (B : Finset (Fin n)) (S : Finset Nat) (j : Nat) :=
  make (gateAt C j).op ((gateAt C j).inputs.map (cut C B S))

private theorem cut_gate {n : Nat} {C : Circuit} (rb : ReadsBack (n+n) C)
    (B : Finset (Fin n)) (S : Finset Nat) {j : Nat} (hj : j<C.size) :
    cut C B S (n+n+j) = if j∈forks C (n+n) then .inl (decide (j∈S)) else cap C B S j :=
  run_gate rb _ _ _ _ hj

private theorem list_two {A : Type} {L : List A} (h : L.length=2) : ∃ a b, L=[a,b] := by
  cases L with
  | nil => cases h
  | cons a L =>
    cases L with
    | nil => cases h
    | cons b t =>
      cases t with
      | nil => exact ⟨a,b,rfl⟩
      | cons c t => simp at h

private theorem make_val (o : GateOp) (lo : o = .and ∨ o = .or) {a b : Form} (x : Nat → Bool) :
    (make o [a,b]).val x = o.eval [a.val x,b.val x] := by
  rcases lo with rfl | rfl <;> simp [make,combine_val,GateOp.eval]

private theorem cap_val {n : Nat} {C : Circuit} (ha : PEqualNP.TopForm.IsAO2 (n+n) C)
    (B : Finset (Fin n)) (S : Finset Nat) (x : Nat → Bool) {j : Nat} (hj : j<C.size) :
    (cap C B S j).val x = gateEval C j (fun a => (cut C B S a).val x) := by
  have H : gateAt C j ∈ C.gates := by rw [gate_at_eq C j hj]; exact List.getElem_mem hj
  obtain ⟨a,b,h⟩ := list_two (ha.2.2 _ H)
  unfold cap gateEval
  rw [h]
  exact make_val _ (ha.1 _ H) x

private theorem cut_val {n : Nat} {C : Circuit} (ha : PEqualNP.TopForm.IsAO2 (n+n) C)
    (B : Finset (Fin n)) (S : Finset Nat) (x : Nat → Bool) :
    ∀ a<n+n+C.size,
      (cut C B S a).val x = fRun C (n+n) (fun a => (rawForm B a).val x) S a := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro ha'
    by_cases h : a<n+n
    · unfold cut
      rw [run_input _ _ _ _ h,fRun_raw _ _ _ _ _ h]
    let j := a-(n+n)
    have e : a=n+n+j := by unfold j; omega
    have hJ : j<C.size := by omega
    rw [e,cut_gate ha.2.1 B S hJ,fRun_gate ha.2.1 _ S j hJ]
    split <;> rename_i hj
    · rfl
    · rw [cap_val ha B S x hJ]
      apply g_congr
      intro v hv
      have le := ha.2.1 j hJ v hv
      exact ih v (by omega) (by omega)

private theorem cap_reads {n : Nat} {C : Circuit} (ha : PEqualNP.TopForm.IsAO2 (n+n) C)
    (B : Finset (Fin n)) (S : Finset Nat) (i : Fin n) {j : Nat} (hj : j<C.size)
    (h : ∀ a∈(gateAt C j).inputs,
      (cut C B S a).reads i.val ≤ weight C (n+n) i.val a+weight C (n+n) (n+i.val) a) :
    (cap C B S j).reads i.val ≤ flow C (n+n) i.val j+flow C (n+n) (n+i.val) j := by
  have H : gateAt C j ∈ C.gates := by rw [gate_at_eq C j hj]; exact List.getElem_mem hj
  obtain ⟨a,b,hE⟩ := list_two (ha.2.2 _ H)
  unfold cap flow
  rw [hE]
  simp only [make,List.map_cons,List.map_nil,List.headD_cons,List.getD_cons_succ,List.getD_cons_zero,List.sum_cons,List.sum_nil,add_zero]
  refine (combine_reads _ _ _ _).trans ?_
  have he := h a (by simp [hE])
  have hw := h b (by simp [hE])
  omega

private theorem cut_reads {n : Nat} {C : Circuit} (ha : PEqualNP.TopForm.IsAO2 (n+n) C)
    (B : Finset (Fin n)) (S : Finset Nat) (i : Fin n) :
    ∀ a<n+n+C.size,
      (cut C B S a).reads i.val ≤ weight C (n+n) i.val a+weight C (n+n) (n+i.val) a := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro ha'
    by_cases h : a<n+n
    · unfold cut
      rw [run_input _ _ _ _ h,weight_raw _ _ _ h,weight_raw _ _ _ h]
      exact raw_cost _ _ _
    let j := a-(n+n)
    have e : a=n+n+j := by unfold j; omega
    have hJ : j<C.size := by omega
    rw [e,cut_gate ha.2.1 B S hJ,weight_gate ha.2.1 _ _ hJ,weight_gate ha.2.1 _ _ hJ]
    by_cases hf : j∈forks C (n+n)
    · simp [hf,Form.reads,Form.terms]
    · simp only [ite_eq_right hf]
      apply cap_reads ha B S i hJ
      intro v hv
      have le := ha.2.1 j hJ v hv
      exact ih v (by omega) (by omega)

private theorem cap_safe {n : Nat} {C : Circuit} (ha : PEqualNP.TopForm.IsAO2 (n+n) C)
    {B : Finset (Fin n)} {S : Finset Nat} {j : Nat} (hJ : j<C.size)
    (P : Nat → Prop) (h : ∀ a∈(gateAt C j).inputs,∀ i∈(cut C B S a).terms,P i) :
    ∀ a∈(cap C B S j).terms,P a := by
  have H : gateAt C j ∈ C.gates := by rw [gate_at_eq C j hJ]; exact List.getElem_mem hJ
  obtain ⟨a,b,he⟩ := list_two (ha.2.2 _ H)
  have hl := h a (by simp [he])
  have hr := h b (by simp [he])
  unfold cap
  rw [he]
  change ∀ i∈(combine _ (cut C B S a) (cut C B S b)).terms,P i
  exact combine_safe _ _ _ P hl hr

private theorem cut_safe {n : Nat} {C : Circuit} (ha : PEqualNP.TopForm.IsAO2 (n+n) C)
    (B : Finset (Fin n)) (S : Finset Nat) (P : Nat → Prop) (h : ∀ a<n+n,∀ i∈(rawForm B a).terms,P i) :
    ∀ a<n+n+C.size, ∀ i∈(cut C B S a).terms,P i := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro ha'
    by_cases hL : a<n+n
    · unfold cut
      rw [run_input _ _ _ _ hL]
      exact h _ hL
    let j := a-(n+n)
    have e : a=n+n+j := by unfold j; omega
    have hJ : j<C.size := by omega
    rw [e,cut_gate ha.2.1 B S hJ]
    split
    · simp [Form.terms]
    · apply cap_safe ha hJ P
      intro v hv
      have le := ha.2.1 j hJ v hv
      exact ih v (by omega) (by omega)

private theorem frozen_mono {C : Circuit} {m : Nat} (hO : PEqualNP.TopForm.IsAO2 m C)
    (a b : Nat → Bool) (S : Finset Nat) (he : ∀ i < m, a i ≤ b i) :
    ∀ i < m+C.size, fRun C m a S i ≤ fRun C m b S i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    by_cases h : i < m
    · rw [fRun_raw _ _ _ _ _ h,fRun_raw _ _ _ _ _ h]
      exact he _ h
    let j := i-m
    have hE : i=m+j := by unfold j; omega
    have hJ : j<C.size := by omega
    rw [hE,fRun_gate hO.2.1 _ _ _ hJ,fRun_gate hO.2.1 _ _ _ hJ]
    by_cases hr : j∈forks C m
    · simp [hr]
    · simp only [ite_eq_right hr]
      apply g_mono _ _ _ _
      · exact hO.1 _ (by rw [gate_at_eq C j hJ]; exact List.getElem_mem hJ)
      · intro a ha
        have hL := hO.2.1 j hJ a ha
        exact ih a (by omega) (by omega)

private theorem frozen_actual_le {C : Circuit} {m : Nat} (hO : PEqualNP.TopForm.IsAO2 m C)
    (a b : Nat → Bool) (S : Finset Nat) (he : ∀ i < m, a i ≤ b i)
    (hF : ∀ j∈forks C m,gateEval C j (fRun C m b S) ≤ decide (j∈S)) :
    ∀ i < m+C.size, vRun C m a i ≤ fRun C m b S i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    by_cases h : i < m
    · rw [vRun_raw _ _ _ _ h,fRun_raw _ _ _ _ _ h]
      exact he _ h
    let j := i-m
    have hE : i=m+j := by unfold j; omega
    have hJ : j<C.size := by omega
    rw [hE,vRun_gate hO.2.1 _ _ hJ,fRun_gate hO.2.1 _ _ _ hJ]
    have hh : gateEval C j (vRun C m a) ≤ gateEval C j (fRun C m b S) := by
      apply g_mono _ _ _ _
      · exact hO.1 _ (by rw [gate_at_eq C j hJ]; exact List.getElem_mem hJ)
      · intro a ha
        have hL := hO.2.1 j hJ a ha
        exact ih a (by omega) (by omega)
    by_cases h : j∈forks C m
    · rw [ite_eq_left h]
      exact hh.trans (hF j h)
    · rw [ite_eq_right h]
      exact hh

private theorem prediction {n : Nat} {C : Circuit} (hO : PEqualNP.TopForm.IsAO2 (n+n) C)
    (i : Fin n) (j : Nat) (hj : j∈forks C (n+n)) :
    j∈sig C i ↔ j∈ex C i ∨ gateEval C j (fRun C (n+n) (fun _ => false) (sig C i)) = true := by
  let p := gateEval C j (fRun C (n+n) (fun _ => false) (sig C i))
  have hJ := mem_range.mp (mem_filter.mp hj).1
  constructor
  · intro hm
    cases he : p
    · exact Or.inl (mem_filter.mpr ⟨hm,he⟩)
    · exact Or.inr he
  · rintro (hm | he)
    · exact (mem_filter.mp hm).1
    · have comp : p ≤ gateEval C j (fRun C (n+n) (rawMask i i) (sig C i)) := by
        apply g_mono _ _ _ _
        · exact hO.1 _ (by rw [gate_at_eq C j hJ]; exact List.getElem_mem hJ)
        · intro a ha
          apply frozen_mono hO _ _ _ (fun _ _ => Bool.false_le _)
          exact (hO.2.1 j hJ a ha).trans_le (by omega)
      have comp' := comp.trans (gate_shut hO.2.1 (rawMask i i) j hj)
      change p ≤ decide (j∈sig C i) at comp'
      change p=true at he
      rw [he] at comp'
      exact of_decide_eq_true (Bool.le_iff_imp.mp comp' rfl)

private theorem exc_signature {n : Nat} {C : Circuit} (hO : PEqualNP.TopForm.IsAO2 (n+n) C)
    (i j : Fin n) : ex C i = ex C j ↔ sig C i = sig C j := by
  constructor
  · intro hE
    have eq : ∀ a<n+n+C.size,
        fRun C (n+n) (fun _ => false) (sig C i) a = fRun C (n+n) (fun _ => false) (sig C j) a := by
      intro a
      induction a using Nat.strong_induction_on with
      | ind a ih =>
        intro hb
        by_cases hr : a<n+n
        · rw [fRun_raw _ _ _ _ _ hr,fRun_raw _ _ _ _ _ hr]
        let k := a-(n+n)
        have ea : a=n+n+k := by unfold k; omega
        have hk : k<C.size := by omega
        have eG : gateEval C k (fRun C (n+n) (fun _ => false) (sig C i)) =
            gateEval C k (fRun C (n+n) (fun _ => false) (sig C j)) := by
          apply g_congr
          intro v hv
          have hL := hO.2.1 k hk v hv
          exact ih v (by omega) (by omega)
        rw [ea,fRun_gate hO.2.1 _ _ _ hk,fRun_gate hO.2.1 _ _ _ hk]
        by_cases hF : k∈forks C (n+n)
        · simp only [ite_eq_left hF]
          have he : k∈sig C i ↔ k∈sig C j := by
            rw [prediction hO i k hF,prediction hO j k hF,hE,eG]
          by_cases hh : k∈sig C i
          · simp [hh,he.mp hh]
          · have hn : k∉sig C j := fun hj => hh (he.mpr hj)
            simp [hh,hn]
        · simpa [hF] using eG
    ext a
    by_cases h : a∈forks C (n+n)
    · have hJ := mem_range.mp (mem_filter.mp h).1
      have e := eq (n+n+a) (by omega)
      rw [fRun_gate hO.2.1 _ _ _ hJ,fRun_gate hO.2.1 _ _ _ hJ,
        ite_eq_left h,ite_eq_left h] at e
      exact decide_eq_decide.mp e
    · simp [sig,signature,h]
  · intro h
    unfold ex
    rw [h]

private theorem fibre_charge {n : Nat} {C : Circuit} (hO : PEqualNP.TopForm.IsAO2 (n+n) C)
    (ho : C.output<n+n+C.size) (hT : ∀ j : Fin C.size,0<(pins C).count (n+n+j.val))
    (i : Fin n) (S : Finset Nat) (hS : S ⊆ forks C (n+n))
    (hs : Disjoint S (ex C i)) :
    (∑ j∈S, (flow C (n+n) i.val j+flow C (n+n) (n+i.val) j)) +
      (weight C (n+n) i.val C.output+weight C (n+n) (n+i.val) C.output) +
      (ex C i).card ≤ (pins C).count i.val+(pins C).count (n+i.val) := by
  classical
  let E := ex C i
  let F := forks C (n+n)
  let f (j : Nat) := flow C (n+n) i.val j + flow C (n+n) (n+i.val) j
  have hEF : E⊆F := fun x hx => (mem_filter.mp (mem_filter.mp hx).1).1
  have hL := flow_total hO.2.1 ho hT i.val (by have := i.isLt; omega)
  have hR := flow_total hO.2.1 ho hT (n+i.val) (by have := i.isLt; omega)
  have hSum : (∑ j∈F,f j) + (weight C (n+n) i.val C.output+weight C (n+n) (n+i.val) C.output) =
      (pins C).count i.val+(pins C).count (n+i.val) := by
    simp only [F,f,Finset.sum_add_distrib]
    omega
  have hB : E.card ≤ ∑ j∈E,f j := by
    calc
      _ = ∑ _∈E,(1:Nat) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun j hj => exc_has hO.2.1 i j hj)
  have hUnion : (∑ j∈S, f j) + (∑ j∈E, f j) ≤ ∑ j∈F, f j := by
    rw [← Finset.sum_union hs]
    exact Finset.sum_le_sum_of_subset (Finset.union_subset hS hEF)
  change (∑ j∈S,f j) + (weight C (n+n) i.val C.output+weight C (n+n) (n+i.val) C.output) +
    E.card ≤ _
  omega

private theorem term_intro {n : Nat} (B : Finset (Fin n)) (a : Nat) :
    ∀ x ∈ (rawForm B a).terms, ∃ i∈B, x=i.val := by
  unfold rawForm
  split
  · rename_i ha
    split
    · rename_i hb
      simp only [Form.terms,TreeCode.leaves,List.mem_singleton]
      exact fun x hx => ⟨⟨a,ha⟩,hb,hx⟩
    · simp [Form.terms]
  · split
    · rename_i ha
      split
      · rename_i hb
        simp only [Form.terms,TreeCode.leaves,List.mem_singleton]
        exact fun x hx => ⟨⟨a-n,ha⟩,hb,hx⟩
      · simp [Form.terms]
    · simp [Form.terms]

private def any_form : List Form → Form
  | [] => .inl false
  | a::t => combine false a (any_form t)

private theorem any_val (L : List Form) (x : Nat → Bool) :
    (any_form L).val x = true ↔ ∃ a∈L,a.val x = true := by
  induction L with
  | nil => simp [any_form,Form.val]
  | cons a t ih =>
    simp only [any_form,combine_val,ite_eq_right Bool.false_ne_true,Bool.or_eq_true,ih,List.mem_cons]
    constructor
    · rintro (h | ⟨f,h,he⟩)
      · exact ⟨a,Or.inl rfl,h⟩
      · exact ⟨f,Or.inr h,he⟩
    · rintro ⟨f,rfl | hf,h⟩
      · exact Or.inl h
      · exact Or.inr ⟨f,hf,h⟩

private theorem any_count (L : List Form) (i : Nat) :
    (any_form L).reads i ≤ (L.map (fun f => f.reads i)).sum := by
  induction L with
  | nil => simp [any_form,Form.reads,Form.terms]
  | cons a l ih =>
    exact (combine_reads false a (any_form l) i).trans (Nat.add_le_add_left ih _)

private theorem terms_union (o : Bool) (f g : Form) (x : Nat) :
    x ∈ (combine o f g).terms → x∈f.terms ∨ x∈g.terms :=
  combine_safe o f g (fun x => x∈f.terms ∨ x∈g.terms) (fun _ h => Or.inl h) (fun _ h => Or.inr h) x

private theorem any_mem (L : List Form) (x : Nat) (hx : x∈(any_form L).terms) :
    ∃ f∈L,x∈f.terms := by
  induction L with
  | nil => exact False.elim (by simpa [any_form,Form.terms] using hx)
  | cons a L ih =>
    rcases terms_union false a (any_form L) x hx with ha | hL
    · exact ⟨a,by simp,ha⟩
    · obtain ⟨f,hf,he⟩ := ih hL
      exact ⟨f,by simp [hf],he⟩

private theorem list_sum {A : Type} (S : Finset A) (f : A→Nat) :
    (S.toList.map f).sum = ∑ x∈S, f x := by
  rw [← Multiset.sum_coe,← Multiset.map_coe,Finset.coe_toList]
  rfl

private theorem input_list_agree {n : Nat} (x : Fin n → Bool) (a : Nat) (h : a<n) :
    (List.ofFn x).getD a false = x ⟨a,h⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa using h),List.getElem_ofFn]

private theorem extract {n : Nat} {C : Circuit} (hAO : PEqualNP.TopForm.IsAO2 (n+n) C)
    (hout : C.output < n+n+C.size) (ht : ∀ j : Fin C.size, 0 < (pins C).count (n+n+j.val))
    (hm : PEqualNP.Represents.Represents (fun (i j : Fin n) => decide (i≠j)) C)
    (B : Finset (Fin n)) (hB : 2≤B.card) (he : ∀ i∈B,∀ j∈B, ex C i=ex C j) :
    ∃ t : TreeCode.Tree, TreeCode.restrict n t ∧
      (∀ (x : Fin n → Bool) (x' : Nat→Bool), (∀ i : Fin n,x' i.val=x i) →
        TreeCode.ev x' t=decide (2≤(B.filter (fun i => x i=true)).card)) ∧
      ∀ i : Fin n, (TreeCode.leaves t).count i.val ≤ (if i∈B then
        (pins C).count i.val+(pins C).count (n+i.val)-(ex C i).card else 0) := by
  classical
  have rb := hAO.2.1
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (by omega : 0<B.card)
  let S := sig C a
  let K := forks C (n+n) \ S
  have same (i : Fin n) (hi : i∈B) : S = sig C i := (exc_signature hAO a i).mp (he a ha i hi)
  have eS : sig C a = S := rfl
  have hK : K⊆forks C (n+n) := Finset.sdiff_subset
  let Q := cut C B S C.output :: K.toList.map (cap C B S)
  let F := any_form Q
  have cap_run (x : Nat → Bool) (j : Nat) (hj : j∈K) :
      (cap C B S j).val x = gateEval C j (fRun C (n+n) (fun a => (rawForm B a).val x) S) := by
    have hJ := mem_range.mp (mem_filter.mp (hK hj)).1
    rw [cap_val hAO B S x hJ]
    apply g_congr
    intro v hv
    exact cut_val hAO B S x v ((rb j hJ v hv).trans_le (by omega))
  have act (i j : Fin n) : vRun C (n+n) (rawMask i j) C.output = decide (i≠j) :=
    (actual_eq C i j C.output).trans (hm i j)
  have target (x : Fin n → Bool) (x' : Nat → Bool) (hx : ∀ i : Fin n,x' i.val=x i) :
      F.val x' = decide (2 ≤ (B.filter (fun i => x i=true)).card) := by
    let U := B.filter (fun i => x i=true)
    let r := fun a => (rawForm B a).val x'
    have hLit (i : Fin n) : i∈U ↔ i∈B ∧ x' i.val=true := by simp [U,hx]
    have hR (w : Nat) : r w=true ↔ ∃ i∈U,w=i.val ∨ w=n+i.val := by
      rw [raw_spec]
      simp only [hLit]
      constructor
      · rintro ⟨i,hB,hx,he⟩; exact ⟨i,⟨hB,hx⟩,he⟩
      · rintro ⟨i,⟨hB,hx⟩,he⟩; exact ⟨i,hB,hx,he⟩
    by_cases hTwo : 2 ≤ U.card
    · rw [decide_eq_true hTwo]
      rw [any_val]
      by_contra hn
      obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0<U.card)
      have hCard : 0<(U.erase i).card := by rw [Finset.card_erase_of_mem hi]; omega
      obtain ⟨j,hj⟩ := Finset.card_pos.mp hCard
      have hij : i≠j := (Finset.mem_erase.mp hj).1.symm
      have hj' := Finset.mem_of_mem_erase hj
      have hRaw (w : Nat) (_ : w<n+n) : rawMask i j w ≤ r w := by
        apply Bool.le_iff_imp.mpr
        simp only [rawMask,decide_eq_true_eq]
        intro h
        exact (hR w).mpr (h.elim (fun e => ⟨i,hi,Or.inl e⟩) (fun e => ⟨j,hj',Or.inr e⟩))
      have hShut (j : Nat) (hj : j∈forks C (n+n)) :
          gateEval C j (fRun C (n+n) r S)≤decide (j∈S) := by
        by_cases hs : j∈S
        · simp [hs]
        · have hJ : j∈K := Finset.mem_sdiff.mpr ⟨hj,hs⟩
          have FJ : cap C B S j ∈ Q := List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j,by simpa using hJ,rfl⟩)
          have hFe : gateEval C j (fRun C (n+n) r S) = false :=
            (cap_run x' j hJ).symm.trans (Bool.eq_false_of_not_eq_true (fun h => hn ⟨_,FJ,h⟩))
          rw [hFe]
          exact Bool.false_le _
      have hI := frozen_actual_le hAO (rawMask i j) r S hRaw hShut _ hout
      rw [act i j,decide_eq_true hij] at hI
      have hOut : (cut C B S C.output).val x' = true :=
        (cut_val hAO B S x' _ hout).trans (Bool.le_iff_imp.mp hI rfl)
      exact hn ⟨_,by simp [Q],hOut⟩
    · rw [decide_eq_false hTwo]
      apply Bool.eq_false_of_not_eq_true
      rw [any_val]
      obtain ⟨i,hi,hU⟩ : ∃ i∈B, ∀ j∈U,j=i := by
        by_cases h : U.Nonempty
        · obtain ⟨i,hi⟩ := h
          refine ⟨i,((hLit i).mp hi).1,fun j hj => ?_⟩
          by_contra hn
          have hs : ({j,i}:Finset (Fin n))⊆U := by simp [Finset.insert_subset_iff,hi,hj]
          have h := Finset.card_le_card hs
          rw [Finset.card_pair hn] at h
          exact hTwo h
        · exact ⟨a,ha,fun j hj => (h ⟨j,hj⟩).elim⟩
      have hRaw (w : Nat) (_ : w<n+n) : r w≤rawMask i i w := by
        apply Bool.le_iff_imp.mpr
        intro h
        obtain ⟨j,hj,he⟩ := (hR w).mp h
        rw [hU j hj] at he
        exact decide_eq_true he
      have comp := frozen_mono hAO r (rawMask i i) S hRaw
      rintro ⟨g,hg,hG⟩
      rcases List.mem_cons.mp hg with rfl | hg
      · have hL := comp C.output hout
        have e : fRun C (n+n) (rawMask i i) S C.output = false := by
          rw [same i hi]
          change fRun C (n+n) (rawMask i i) (signature C (n+n) (rawMask i i)) C.output = false
          rw [freeze_eq rb _ _ hout,act i i]
          simp
        rw [e] at hL
        have h := cut_val hAO B S x' C.output hout
        rw [hG] at h
        rw [← h] at hL
        cases (Bool.le_iff_imp.mp hL rfl)
      · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hg
        have hJ : j∈K := by simpa using hj
        obtain ⟨hFork,hNot⟩ := Finset.mem_sdiff.mp hJ
        have hJ' := mem_range.mp (mem_filter.mp hFork).1
        have hGm : gateEval C j (fRun C (n+n) r S)≤gateEval C j (fRun C (n+n) (rawMask i i) S) := by
          apply g_mono _ _ _ _
          · exact hAO.1 _ (by rw [gate_at_eq C j hJ']; exact List.getElem_mem hJ')
          · intro w hw
            exact comp w ((rb j hJ' w hw).trans_le (by omega))
        rw [cap_run x' j hJ] at hG
        rw [hG,same i hi] at hGm
        have he := hGm.trans (gate_shut rb (rawMask i i) j hFork)
        change true≤decide (j∈sig C i) at he
        have h : j∈sig C i := of_decide_eq_true (Bool.le_iff_imp.mp he rfl)
        exact hNot ((same i hi).symm ▸ h)
  have hSupp (t : Nat) (ht : t∈F.terms) : ∃ i∈B,t=i.val := by
    obtain ⟨f,hf,hm⟩ := any_mem Q t ht
    have hs := cut_safe hAO B S (fun t => ∃ i∈B,t=i.val) (fun a _ => term_intro B a)
    rcases List.mem_cons.mp hf with rfl | hf
    · exact hs C.output hout t hm
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hf
      have hl : j∈K := by simpa using hj
      have hJ := mem_range.mp (mem_filter.mp (hK hl)).1
      exact cap_safe hAO hJ _ (fun a ha => hs a ((rb j hJ a ha).trans_le (by omega))) t hm
  have count (i : Fin n) (hi : i∈B) :
      F.reads i.val ≤ (pins C).count i.val+(pins C).count (n+i.val)-(ex C i).card := by
    have hDis : Disjoint K (ex C i) := Finset.disjoint_left.mpr fun j hj hk =>
      (Finset.mem_sdiff.mp hj).2 ((same i hi).symm ▸ (mem_filter.mp hk).1)
    have hQ := fibre_charge hAO hout ht i K hK hDis
    have hCap (j : Nat) (hj : j∈K) :
        (cap C B S j).reads i.val ≤ flow C (n+n) i.val j+flow C (n+n) (n+i.val) j := by
      have hJ := mem_range.mp (mem_filter.mp (hK hj)).1
      exact cap_reads hAO B S i hJ fun a ha => cut_reads hAO B S i a ((rb j hJ a ha).trans_le (by omega))
    have hF := any_count Q i.val
    simp only [Q,List.map_cons,List.map_map,List.sum_cons,Function.comp_apply,list_sum] at hF
    have hl := cut_reads hAO B S i _ hout
    have hr : ∑ j∈K,(cap C B S j).reads i.val ≤
        ∑ j∈K,(flow C (n+n) i.val j+flow C (n+n) (n+i.val) j) :=
      Finset.sum_le_sum hCap
    change F.reads i.val ≤ (cut C B S C.output).reads i.val + ∑ j∈K,(cap C B S j).reads i.val at hF
    omega
  cases eF : F with
  | inl f =>
    have a := target (fun _ => false) (fun _ => false) (fun _ => rfl)
    have b := target (fun _ => true) (fun _ => true) (fun _ => rfl)
    rw [eF] at a b
    have hb : f=true := by simpa [Form.val,decide_eq_true hB] using b
    have ha : f=false := by simpa [Form.val] using a
    simp [ha] at hb
  | inr t =>
    have safe : TreeCode.restrict n t := by
      intro j hj
      have he : j∈F.terms := by rw [eF]; exact hj
      obtain ⟨i,_,rfl⟩ := hSupp j he
      exact i.isLt
    refine ⟨t,safe,?_,?_⟩
    · intro x y h
      have H := target x y h
      rwa [eF] at H
    · intro i
      by_cases hi : i∈B
      · rw [ite_eq_left hi]
        have he := count i hi
        rwa [eF] at he
      · rw [ite_eq_right hi,List.count_eq_zero_of_not_mem]
        intro h
        have h' : i.val∈F.terms := by rw [eF]; exact h
        obtain ⟨j,hj,he⟩ := hSupp i.val h'
        exact hi ((Fin.ext he.symm) ▸ hj)

end

section Pricing

noncomputable section

private theorem other_name {n : ℕ} (hn : 2≤n) (i : Fin n) : ∃ j : Fin n,j≠i := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  by_cases h : a=i
  · exact ⟨b,fun e=>(by decide : (1:ℕ)≠0) (congrArg Fin.val (e.trans h.symm))⟩
  · exact ⟨a,h⟩

private theorem cut_contra {n : ℕ} {C : Circuit} (rb : ReadsBack (n+n) C)
    (op : ∀ g∈C.gates, g.op=.and ∨ g.op=.or) (hout : C.output<n+n+C.size)
    (funMatch : PEqualNP.Represents.Represents (fun (i j : Fin n) => decide (i≠j)) C)
    (i k : Fin n) (hne : i≠k) (left : Bool) :
    let a := if left then i.val else n+i.val
    weight C (n+n) a C.output=0 →
    (∀ j∈forks C (n+n),0 < flow C (n+n) a j → j∈sig C k) → False := by
  intro a he hF
  let x := if left then rawMask i k else rawMask k i
  let y := rawMask k k
  have hraw (w : ℕ) (_ : w<n+n) (hw : w≠a) : x w≤y w := by
    cases left <;> first | exact rawR i k w hw | exact rawC i k w hw
  have LE := compare rb op x y (sig C k) a hraw hF (gate_shut rb y) C.output hout he
  change vRun C (n+n) x C.output ≤ fRun C (n+n) y (signature C (n+n) y) C.output at LE
  rw [freeze_eq rb y C.output hout] at LE
  have ex : vRun C (n+n) x C.output=true := by
    cases left
    · change vRun C (n+n) (rawMask k i) C.output=true
      exact (actual_eq C k i C.output).trans ((funMatch k i).trans (decide_eq_true (Ne.symm hne)))
    · change vRun C (n+n) (rawMask i k) C.output=true
      exact (actual_eq C i k C.output).trans ((funMatch i k).trans (decide_eq_true hne))
  have ey : vRun C (n+n) y C.output=false :=
    (actual_eq C k k C.output).trans ((funMatch k k).trans (decide_eq_false (not_ne_iff.mpr rfl)))
  rw [ex,ey] at LE
  exact (by decide : ¬(true:Bool)≤false) LE

private theorem sum_zero_at {α : Type} (S : Finset α) (f : α→ℕ) (h : (∑ i∈S,f i)=0) :
    ∀ i∈S,f i=0 := by
  intro i hi
  have e := single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) hi
  omega

private theorem distribute_exact {α : Type} (E S : Finset α) (sub : E⊆S)
    (a : α→ℕ) (x y : ℕ)
    (bud : (∑ j∈S,a j)+x+y=E.card)
    (every : ∀ j∈E, 0 < a j) :
    x=0 ∧ y=0 ∧ ∀ j ∈ S, a j = if j∈E then 1 else 0 := by
  classical
  have lb : E.card ≤ ∑ j∈E,a j := by
    calc
      _ = ∑ _ ∈ E, (1:ℕ) := by simp
      _ ≤ _ := sum_le_sum (fun i hi => every i hi)
  have split := sum_sdiff sub (f:=a)
  have z : ∑ j∈S\E,a j=0 := by omega
  have full : ∑ j∈E,a j=E.card := by omega
  refine ⟨by omega,by omega,fun j hj => ?_⟩
  by_cases h : j∈E
  · rw [if_pos h]
    have bound : ∑ u∈E.erase j,a u ≥ (E.erase j).card := by
      calc
        _ ≥ ∑ _ ∈ E.erase j, (1:ℕ) := sum_le_sum (fun k hk => every k (mem_of_mem_erase hk))
        _ = _ := by simp
    have sf := sum_erase_add E a h
    rw [card_erase_of_mem h] at bound
    have c := card_pos.mpr ⟨j,h⟩
    have ee := every j h
    omega
  · rw [if_neg h]
    exact sum_zero_at _ _ z j (mem_sdiff.mpr ⟨hj,h⟩)

private def reads {n : ℕ} (C : Circuit) (i : Fin n) :=
  (pins C).count i.val+(pins C).count (n+i.val)

private theorem boundary_signature {n : ℕ} {C : Circuit} (hn : 2≤n) (rb : ReadsBack (n+n) C)
    (op : ∀ g∈C.gates,g.op=.and ∨ g.op=.or) (ho : C.output<n+n+C.size)
    (trim : ∀ j : Fin C.size,0<(pins C).count (n+n+j.val))
    (hm : PEqualNP.Represents.Represents (fun (i j : Fin n)=>decide (i≠j)) C)
    (i : Fin n) (he : reads C i=(ex C i).card) :
    ∃ P : Finset ℕ,P⊆sig C i ∧ 1≤P.card ∧ 2*P.card≤reads C i ∧
      ∀ j : Fin n,j≠i→¬P⊆sig C j := by
  let S := forks C (n+n)
  let E := ex C i
  let a := flow C (n+n) i.val
  let b := flow C (n+n) (n+i.val)
  let x := weight C (n+n) i.val C.output
  let y := weight C (n+n) (n+i.val) C.output
  have Esub : E⊆sig C i := filter_subset _ _
  have Ssub : sig C i⊆S := filter_subset _ _
  have sub : E⊆S := Esub.trans Ssub
  have hi := i.isLt
  have f1 : (∑ j∈S,a j)+x=(pins C).count i.val := flow_total rb ho trim _ (by omega)
  have f2 : (∑ j∈S,b j)+y=(pins C).count (n+i.val) := flow_total rb ho trim _ (by omega)
  have bd : (∑ j∈S,(a j+b j))+x+y=E.card := by
    rw [sum_add_distrib]
    change (pins C).count i.val+(pins C).count (n+i.val)=E.card at he
    omega
  obtain ⟨outL,outR,alloc⟩ := distribute_exact E S sub (fun j=>a j+b j) x y bd (exc_has rb i)
  let P := E.filter (fun j=>a j=1)
  let Q := E.filter (fun j=>b j=1)
  have PA (j : ℕ) (hj : j∈S) (hp : 0<a j) : j∈P := by
    have h := alloc j hj
    by_cases ht : j∈E
    · rw [if_pos ht] at h
      exact mem_filter.mpr ⟨ht,by omega⟩
    · rw [if_neg ht] at h
      omega
  have QB (j : ℕ) (hj : j∈S) (hp : 0<b j) : j∈Q := by
    have h := alloc j hj
    by_cases ht : j∈E
    · rw [if_pos ht] at h
      exact mem_filter.mpr ⟨ht,by omega⟩
    · rw [if_neg ht] at h
      omega
  have privacy (k : Fin n) (hk : k≠i) : (¬P⊆sig C k) ∧ (¬Q⊆sig C k) := by
    constructor
    · intro e
      apply cut_contra rb op ho hm i k (Ne.symm hk) true outL
      exact fun j hj hp=>e (PA j hj hp)
    · intro e
      apply cut_contra rb op ho hm i k (Ne.symm hk) false outR
      exact fun j hj hp=>e (QB j hj hp)
  have hD : Disjoint P Q := by
    apply disjoint_left.mpr
    intro j hp hq
    have hE := (mem_filter.mp hp).1
    have h := alloc j (sub hE)
    rw [if_pos hE] at h
    have H1 := (mem_filter.mp hp).2
    have H2 := (mem_filter.mp hq).2
    omega
  have subP : P⊆E := filter_subset _ _
  have subQ : Q⊆E := filter_subset _ _
  have hSum := card_le_card (union_subset subP subQ)
  rw [card_union_of_disjoint hD] at hSum
  obtain ⟨k,hk⟩ := other_name hn i
  have nP : P.Nonempty := by
    by_contra h
    exact (privacy k hk).1 (by rw [not_nonempty_iff_eq_empty.mp h]; exact empty_subset _)
  have nQ : Q.Nonempty := by
    by_contra h
    exact (privacy k hk).2 (by rw [not_nonempty_iff_eq_empty.mp h]; exact empty_subset _)
  have heE : E.card=(ex C i).card := rfl
  rcases le_total P.card Q.card with le | le
  · exact ⟨P,subP.trans Esub,card_pos.mpr nP,by omega,fun j hj=>(privacy j hj).1⟩
  · exact ⟨Q,subQ.trans Esub,card_pos.mpr nQ,by omega,fun j hj=>(privacy j hj).2⟩

private theorem necessary_uses {n : ℕ} {C : Circuit} (hn : 2≤n) (rb : ReadsBack (n+n) C)
    (op : ∀ g∈C.gates,g.op=.and ∨ g.op=.or) (ho : C.output<n+n+C.size)
    (trim : ∀ j : Fin C.size,0<(pins C).count (n+n+j.val))
    (hm : PEqualNP.Represents.Represents (fun (i j : Fin n)=>decide (i≠j)) C) (i : Fin n) :
    2≤reads C i := by
  obtain ⟨j,hj⟩ := other_name hn i
  have one (left : Bool) :
      0 < (pins C).count (if left then i.val else n+i.val) := by
    let a := if left then i.val else n+i.val
    have hA : a<n+n := by have := i.isLt; cases left <;> simp [a] <;> omega
    have hE := flow_total rb ho trim a hA
    by_contra! hh
    change (pins C).count a≤0 at hh
    have hS : (∑ z∈forks C (n+n),flow C (n+n) a z)=0 := by omega
    have ht : weight C (n+n) a C.output=0 := by omega
    apply cut_contra rb op ho hm i j (Ne.symm hj) left ht
    intro z hz hp
    have h := sum_zero_at _ _ hS z hz
    change 0 < flow C (n+n) a z at hp
    omega
  have h₁ := one true
  have h₂ := one false
  simp only [if_true,if_false,Bool.false_eq_true] at h₁ h₂
  unfold reads
  omega

end

end Pricing

section Packing

open TreeCode

private def singletonOn (i a : ℕ) : Bool := decide (a=i)
private def pairOn (i j a : ℕ) : Bool := singletonOn i a || singletonOn j a

private def Choices : Tree→Type
  | .var _ => PUnit
  | .bin _ l r => Bool × (Choices l × Choices r)

private noncomputable instance choiceFinite (T : Tree) : Fintype (Choices T) := by
  induction T with
  | var a => exact PUnit.fintype
  | bin b l r hl hr =>
    letI := hl
    letI := hr
    change Fintype (Bool × (Choices l × Choices r))
    infer_instance

private def branch (b u v : Bool) := if b then u&&v else u||v

private def choiceRule (b u v s : Bool) : Prop := b=false ∨ u=v ∨ s=u
private def chargeAt (b u v : Bool) : ℕ := if b=true ∧ u≠v then 1 else 0

private def charge (i : ℕ) : Tree→ℕ
  | .var _ => 0
  | .bin b l r => chargeAt b (ev (singletonOn i) l) (ev (singletonOn i) r)+charge i l+charge i r

private def survives (i : ℕ) : (T : Tree)→Choices T→Prop
  | .var _, _ => True
  | .bin b l r, c =>
    choiceRule b (ev (singletonOn i) l) (ev (singletonOn i) r) c.1 ∧
      survives i l c.2.1 ∧ survives i r c.2.2

private lemma branch_charge : ∀ b u v : Bool, chargeAt b u v+(branch b u v).toNat≤u.toNat+v.toNat := by
  simp only [chargeAt,branch]
  decide +kernel

private lemma leaf_charge (T : Tree) (i : ℕ) :
    charge i T+(ev (singletonOn i) T).toNat≤(leaves T).count i := by
  induction T with
  | var j =>
    by_cases h : j=i <;> simp [charge,ev,singletonOn,leaves,h,eq_comm]
  | bin b l r iL iR =>
    have H := branch_charge b (ev (singletonOn i) l) (ev (singletonOn i) r)
    change charge i (.bin b l r)+(branch b (ev (singletonOn i) l) (ev (singletonOn i) r)).toNat≤_
    simp only [charge,leaves,List.count_append]
    omega

private lemma branch_mix : ∀ b a₁ a₂ b₁ b₂ p₁ p₂ s : Bool,
    choiceRule b a₁ a₂ s → choiceRule b b₁ b₂ s →
    p₁≤(a₁||b₁) → p₂≤(a₂||b₂) →
    branch b p₁ p₂ ≤ (branch b a₁ a₂ || branch b b₁ b₂) := by
  simp only [branch,choiceRule]
  decide +kernel

private lemma mix_bound (T : Tree) (i j : ℕ) (c : Choices T)
    (h₁ : survives i T c) (h₂ : survives j T c) :
    ev (pairOn i j) T ≤ (ev (singletonOn i) T || ev (singletonOn j) T) := by
  induction T with
  | var a => exact le_rfl
  | bin b l r ihL ihR =>
    change Choices (.bin b l r) at c
    obtain ⟨z,x,y⟩ := c
    obtain ⟨h₀,hL,hR⟩ := h₁
    obtain ⟨h₁,hL',hR'⟩ := h₂
    exact branch_mix b _ _ _ _ _ _ z h₀ h₁ (ihL x hL hL') (ihR y hR hR')

private lemma options_count (T : Tree) : Fintype.card (Choices T)=2^cost T := by
  induction T with
  | var a => rfl
  | bin b l r ihL ihR =>
    change Fintype.card (Bool×(Choices l×Choices r))=_
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,ihL,ihR]
    simp only [cost,pow_succ,pow_add]
    ring

private noncomputable def activeOptions (i : ℕ) (T : Tree) : Finset (Choices T) := by
  classical exact univ.filter (fun c=>survives i T c)

private lemma option_mem (i : ℕ) (T : Tree) (c : Choices T) :
    c∈activeOptions i T ↔ survives i T c := by simp [activeOptions]

private lemma local_mass (b u v : Bool) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    Fintype.card {s : Bool // choiceRule b u v s}*2^chargeAt b u v=2 := by
  classical
  by_cases H : b=true ∧ u≠v
  · have he (s : Bool) : choiceRule b u v s↔s=u := by
      unfold choiceRule
      simp [H.1,H.2]
    rw [chargeAt,if_pos H]
    have M : Fintype.card {s : Bool // choiceRule b u v s}=({u}:Finset Bool).card :=
      Fintype.card_of_subtype _ (by intro s; simpa only [mem_singleton] using (he s).symm)
    rw [M,card_singleton]
    decide
  · have he (s : Bool) : choiceRule b u v s := by
      by_cases eq : b=true
      · exact Or.inr (Or.inl (not_ne_iff.mp (fun e=>H ⟨eq,e⟩)))
      · exact Or.inl (Bool.eq_false_of_not_eq_true eq)
    have M : Fintype.card {s : Bool // choiceRule b u v s}=(univ : Finset Bool).card :=
      Fintype.card_of_subtype _ (by intro s; simp [he])
    rw [chargeAt,if_neg H,M,card_univ,Fintype.card_bool]
    decide

private theorem option_mass (i : ℕ) (T : Tree) :
    (activeOptions i T).card*2^charge i T=2^cost T := by
  classical
  induction T with
  | var a =>
    have E : activeOptions i (.var a)=univ := by ext c; simp [option_mem,survives]
    rw [E,card_univ,options_count,charge,pow_zero,mul_one]
  | bin b l r iL iR =>
    let u := ev (singletonOn i) l
    let v := ev (singletonOn i) r
    let U := {s : Bool // choiceRule b u v s}
    let e : ↥(activeOptions i (.bin b l r)) ≃ U×(↥(activeOptions i l)×↥(activeOptions i r)) :=
      ⟨fun c=>by
        have h := (option_mem i (.bin b l r) c.val).mp c.property
        exact (⟨c.val.1,h.1⟩,⟨c.val.2.1,(option_mem i l _).mpr h.2.1⟩,⟨c.val.2.2,(option_mem i r _).mpr h.2.2⟩),
       fun c=>⟨(c.1.val,c.2.1.val,c.2.2.val),(option_mem i (.bin b l r) _).mpr
          ⟨c.1.property,(option_mem i l _).mp c.2.1.property,(option_mem i r _).mp c.2.2.property⟩⟩,
       by rintro ⟨⟨s,x,y⟩,_⟩; rfl,
       by rintro ⟨⟨s,hs⟩,⟨x,hx⟩,⟨y,hy⟩⟩; rfl⟩
    have c := Fintype.card_congr e
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe] at c
    let q := chargeAt b u v
    have i0 : Fintype.card U*2^q=2 := local_mass b u v
    change (activeOptions i (.bin b l r)).card*2^(q+charge i l+charge i r)=2^(cost l+cost r+1)
    rw [c]
    calc
      _ = (Fintype.card U*2^q)*((activeOptions i l).card*2^charge i l)*
          ((activeOptions i r).card*2^charge i r) := by simp only [pow_add]; ring
      _ = _ := by rw [i0,iL,iR]; simp only [pow_succ,pow_add]; ring

private theorem threshold_pack {n : ℕ} (T : Tree) (B : Finset (Fin n)) (h : ℕ)
    (count : ∀ i∈B,(leaves T).count i.val≤h)
    (spec : ∀ (x : Fin n→Bool) (x' : Nat→Bool), (∀ i : Fin n,x' i.val=x i) →
        ev x' T=decide (2≤(B.filter (fun i=>x i=true)).card)) :
    B.card≤2^h := by
  classical
  let S (i : Fin n) := activeOptions i.val T
  have false_single (i : Fin n) : ev (singletonOn i.val) T=false := by
    rw [spec (fun a=>singletonOn i.val a.val) _ (fun _=>rfl)]
    apply decide_eq_false
    have H : B.filter (fun a=>singletonOn i.val a.val=true) ⊆ {i} := by
      intro a ha
      exact mem_singleton.mpr (Fin.ext (of_decide_eq_true (mem_filter.mp ha).2))
    have M := card_le_card H
    rw [card_singleton] at M
    omega
  have true_pair (i : Fin n) (hi : i∈B) (j : Fin n) (hj : j∈B) (hne : i≠j) :
      ev (pairOn i.val j.val) T=true := by
    rw [spec (fun a=>pairOn i.val j.val a.val) _ (fun _=>rfl)]
    apply decide_eq_true
    have H : {i,j}⊆B.filter (fun a=>pairOn i.val j.val a.val=true) := by
      rw [insert_subset_iff,singleton_subset_iff]
      exact ⟨mem_filter.mpr ⟨hi,by simp [pairOn,singletonOn]⟩,mem_filter.mpr ⟨hj,by simp [pairOn,singletonOn]⟩⟩
    have M := card_le_card H
    rwa [card_pair hne] at M
  have hD : (↑B : Set (Fin n)).PairwiseDisjoint S := by
    intro i hi j hj hne
    apply disjoint_left.mpr
    intro c hc c'
    have H := mix_bound T i.val j.val c ((option_mem _ _ _).mp hc) ((option_mem _ _ _).mp c')
    rw [false_single, false_single, true_pair i hi j hj hne] at H
    exact (by decide : ¬(true:Bool)≤(false||false)) H
  have A : (∑ i∈B,(S i).card)≤2^cost T := by
    rw [←card_biUnion hD,←options_count]
    exact (card_le_card (subset_univ _)).trans_eq (card_univ)
  have C (i : Fin n) (hi : i∈B) : 2^cost T ≤ (S i).card*2^h := by
    have hh : charge i.val T≤h := (Nat.le_add_right _ _).trans ((leaf_charge T i.val).trans (count i hi))
    exact (option_mass i.val T).symm.le.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<2) hh))
  have L : B.card*2^cost T≤2^h*2^cost T := calc
    _ = ∑ _∈B,2^cost T := by simp
    _ ≤ ∑ i∈B,(S i).card*2^h := sum_le_sum C
    _ = (∑ i∈B,(S i).card)*2^h := by rw [sum_mul]
    _ ≤ _ := by rw [mul_comm (2^h)]; exact Nat.mul_le_mul_right _ A
  exact Nat.le_of_mul_le_mul_right L (by positivity)

end Packing

section Counting

private theorem fork_subset {n : ℕ} (C : Circuit) (i : Fin n) :
    ex C i⊆forks C (n+n) := (filter_subset _ _).trans (filter_subset _ _)

private theorem exceptional_count {n : ℕ} {C : Circuit} (hn : 2≤n)
    (hAO : PEqualNP.TopForm.IsAO2 (n+n) C) (ho : C.output<n+n+C.size)
    (trim : ∀ j : Fin C.size,0<(pins C).count (n+n+j.val))
    (hm : PEqualNP.Represents.Represents (fun (i j : Fin n)=>decide (i≠j)) C)
    (t : ℕ) (ht : 2≤t) :
    let f := (forks C (n+n)).card
    (univ.filter (fun i : Fin n=>reads C i≤t)).card≤
      (∑ j∈range t,f.choose j*2^(t-j)) + ∑ a∈Icc 1 (t/2),f.choose a := by
  classical
  intro f
  let F := forks C (n+n)
  let B := univ.filter (fun i : Fin n=>reads C i≤t)
  let L := B.filter (fun i=>(ex C i).card<t)
  let E := B.filter (fun i=>(ex C i).card=t)
  let fibre (P : Finset ℕ) := B.filter (fun i=>ex C i=P)
  have eLe (i : Fin n) : (ex C i).card≤reads C i := by
    have H := fibre_charge hAO ho trim i ∅ (empty_subset _) (disjoint_empty_left _)
    unfold reads
    omega
  have Bsub : B⊆L∪E := by
    intro i hi
    have hb := (mem_filter.mp hi).2
    have h := eLe i
    by_cases hs : (ex C i).card<t
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,hs⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,by omega⟩)
  have fibre_card (P : Finset ℕ) : (fibre P).card≤2^(t-P.card) := by
    by_cases hnB : 2≤(fibre P).card
    · obtain ⟨T,_,spec,leaves⟩ := extract hAO ho trim hm _ hnB
        (fun i hi j hj=>(mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
      apply threshold_pack T _ _ _ spec
      intro i hi
      have he := (mem_filter.mp hi).2
      have hq := (mem_filter.mp (mem_filter.mp hi).1).2
      have H := leaves i
      rw [ite_eq_left hi,he] at H
      exact H.trans (Nat.sub_le_sub_right hq _)
    · have pos : 0 < (2:ℕ)^(t-P.card) := by positivity
      omega
  have lower : L.card≤∑ j∈range t,f.choose j*2^(t-j) := by
    let V (j : ℕ) := (F.powersetCard j).biUnion fibre
    have h : L⊆(range t).biUnion V := by
      intro i hi
      obtain ⟨hb,hl⟩ := mem_filter.mp hi
      exact mem_biUnion.mpr ⟨(ex C i).card,mem_range.mpr hl,
        mem_biUnion.mpr ⟨ex C i,mem_powersetCard.mpr ⟨fork_subset C i,rfl⟩,mem_filter.mpr ⟨hb,rfl⟩⟩⟩
    refine (card_le_card h).trans (card_biUnion_le.trans (sum_le_sum (fun j hj=>?_)))
    calc
      (V j).card ≤ ∑ P∈F.powersetCard j,(fibre P).card := card_biUnion_le
      _ ≤ ∑ _∈F.powersetCard j,2^(t-j) :=
        sum_le_sum (fun P hP=>by simpa only [(mem_powersetCard.mp hP).2] using fibre_card P)
      _ = f.choose j*2^(t-j) := by
        simp only [sum_const,nsmul_eq_mul,card_powersetCard]
        rfl
  have witness (i : Fin n) (hi : i∈E) :
      ∃ P : Finset ℕ,P⊆sig C i ∧ 1≤P.card ∧ 2*P.card≤reads C i ∧
        ∀ j : Fin n,j≠i→¬P⊆sig C j := by
    have hq := (mem_filter.mp (mem_filter.mp hi).1).2
    have he := (mem_filter.mp hi).2
    exact boundary_signature hn hAO.2.1 hAO.1 ho trim hm i (by have := eLe i; omega)
  let pick (i : Fin n) := if h : i∈E then Classical.choose (witness i h) else ∅
  have pick_spec (i : Fin n) (hi : i∈E) :
      pick i⊆sig C i ∧ 1≤(pick i).card ∧ 2*(pick i).card≤reads C i ∧
        ∀ j : Fin n,j≠i→¬pick i⊆sig C j := by
    simpa only [pick,dif_pos hi] using Classical.choose_spec (witness i hi)
  have edge : E.card≤∑ a∈Icc 1 (t/2),f.choose a := by
    have ma : Set.MapsTo pick (↑E : Set (Fin n)) (↑((Icc 1 (t/2)).biUnion (F.powersetCard)) : Set (Finset ℕ)) := by
      intro i hi
      have hi' : i∈E := hi
      obtain ⟨sub,lo,up,_⟩ := pick_spec i hi'
      have hq := (mem_filter.mp (mem_filter.mp hi').1).2
      exact mem_biUnion.mpr ⟨(pick i).card,mem_Icc.mpr ⟨lo,by omega⟩,
        mem_powersetCard.mpr ⟨sub.trans (filter_subset _ _),rfl⟩⟩
    have inj : (↑E : Set (Fin n)).InjOn pick := by
      intro i hi j hj e
      by_contra h
      exact (pick_spec i hi).2.2.2 j (Ne.symm h) (e ▸ (pick_spec j hj).1)
    apply (card_le_card_of_injOn pick ma inj).trans
    simpa only [card_powersetCard] using (card_biUnion_le (s:=Icc 1 (t/2)) (t:=F.powersetCard))
  have H := (card_le_card Bsub).trans (card_union_le L E)
  change B.card≤_
  omega

private theorem all_pins {C : Circuit} {m : ℕ} (rb : ReadsBack m C) (ho : C.output < m+C.size) :
    ∀ (a : ℕ), a ∈ pins C → a < m + C.size := by
  intro a ha
  rw [pins,List.mem_append] at ha
  rcases ha with ha | ha
  · obtain ⟨g,hg,h⟩ := List.mem_flatMap.mp ha
    obtain ⟨j,hj,hg'⟩ := List.mem_iff_getElem.mp hg
    change j<C.size at hj
    have he : gateAt C j=g := (gate_at_eq C j hj).trans hg'
    exact (rb j hj a (by rwa [he])).trans_le (by omega)
  · have h : a=C.output := by simpa using ha
    exact h ▸ ho

private theorem read_budget {n : ℕ} {C : Circuit} (hAO : PEqualNP.TopForm.IsAO2 (n+n) C)
    (ho : C.output<n+n+C.size) (trim : ∀ j : Fin C.size,0<(pins C).count (n+n+j.val)) :
    (∑ i : Fin n,reads C i)+(forks C (n+n)).card≤C.size+1 := by
  have h := (operand_sum C (fun _=>1)).symm.trans
    (sum_weighted (pins C) (fun _=>1) (all_pins hAO.2.1 ho))
  have lengthGate (j : ℕ) (hj : j∈range C.size) : (gateAt C j).inputs.length=2 := by
    have hl := mem_range.mp hj
    rw [gate_at_eq C j hl]
    exact hAO.2.2 _ (List.getElem_mem hl)
  simp only [List.map_const',List.sum_replicate,nsmul_eq_mul,mul_one,Nat.cast_id] at h
  rw [sum_congr rfl lengthGate,sum_const,nsmul_eq_mul,card_range,Nat.cast_id,mul_comm C.size 2,
    sum_range_add,sum_range_add] at h
  have q : (∑ i : Fin n,reads C i) =
      (∑ i∈range n,(pins C).count i)+(∑ i∈range n,(pins C).count (n+i)) := by
    unfold reads
    rw [sum_add_distrib,Fin.sum_univ_eq_sum_range (fun i=>(pins C).count i),
      Fin.sum_univ_eq_sum_range (fun i=>(pins C).count (n+i))]
  have g : C.size+(forks C (n+n)).card≤∑ j∈range C.size,(pins C).count (n+n+j) := by
    calc
      _ = ∑ j∈range C.size, (1+if 2≤(pins C).count (n+n+j) then 1 else 0) := by
        rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_range,mul_one,sum_boole]
        rfl
      _ ≤ _ := sum_le_sum fun j hj=>by
        have H : 0<(pins C).count (n+n+j) := trim ⟨j,mem_range.mp hj⟩
        split <;> omega
  rw [q]
  omega

theorem main_count {n : ℕ} {C : Circuit} (hn : 2≤n) (hAO : PEqualNP.TopForm.IsAO2 (n+n) C)
    (ho : C.output<n+n+C.size) (trim : ∀ j : Fin C.size,0<(pins C).count (n+n+j.val))
    (hm : PEqualNP.Represents.Represents (fun (i j : Fin n)=>decide (i≠j)) C)
    (t : ℕ) (ht : 2≤t) :
    let f := (forks C (n+n)).card
    let U := (∑ j ∈ range t,f.choose j*2^(t-j))+(∑ a∈Icc 1 (t/2),f.choose a)
    (univ.filter (fun i : Fin n=>reads C i≤t)).card≤U ∧
      (t+1)*n+f≤C.size+1+(t-1)*U := by
  intro f U
  let B := univ.filter (fun i : Fin n=>reads C i≤t)
  have hB : B.card≤U := exceptional_count hn hAO ho trim hm t ht
  refine ⟨hB,?_⟩
  have lb (i : Fin n) : t+1≤reads C i+if reads C i≤t then t-1 else 0 := by
    have hh := necessary_uses hn hAO.2.1 hAO.1 ho trim hm i
    split <;> omega
  have H := sum_le_sum (s:=univ) (fun i _=>lb i)
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,sum_add_distrib] at H
  rw [←sum_filter] at H
  simp only [sum_const,nsmul_eq_mul] at H
  change n*(t+1)≤_+B.card*(t-1) at H
  rw [mul_comm n,mul_comm B.card] at H
  have hb := read_budget hAO ho trim
  change _+f≤_ at hb
  have hu := Nat.mul_le_mul_left (t-1) hB
  omega

theorem main_cubic {n : ℕ} {C : Circuit} (hn : 2≤n) (hAO : PEqualNP.TopForm.IsAO2 (n+n) C)
    (ho : C.output<n+n+C.size) (trim : ∀ j : Fin C.size,0<(pins C).count (n+n+j.val))
    (hm : PEqualNP.Represents.Represents (fun (i j : Fin n)=>decide (i≠j)) C)
    (hs : C.size<4*n) :
    let f := (forks C (n+n)).card
    n+f≤48+27*f+15*f.choose 2+6*f.choose 3 := by
  intro f
  have H := (main_count hn hAO ho trim hm 4 (by decide)).2
  change (4+1)*n+f≤C.size+1+(4-1)*((∑ j∈range 4,f.choose j*2^(4-j))+
    (∑ a∈Icc 1 (4/2),f.choose a)) at H
  rw [show Icc (α:=ℕ) 1 (4/2)=({1,2}:Finset ℕ) by decide] at H
  simp only [sum_range_succ,sum_range_zero,sum_insert (by decide : (1:ℕ)∉({2}:Finset ℕ)),
    sum_singleton,Nat.choose_zero_right,Nat.choose_one_right] at H
  norm_num at H
  omega

end Counting

end PEqualNP.Outside.L_lib_2506_aux

theorem PEqualNP.Outside.L_lib_2506 :
    let pins := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
  C.gates.flatMap (fun g => g.inputs) ++ [C.output]
∀ (n : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), 2 ≤ n →
  PEqualNP.TopForm.IsAO2 (n+n) C → C.output < n+n+C.size →
  (∀ j : Fin C.size, 0 < (pins C).count (n+n+j.val)) →
  PEqualNP.Represents.Represents (fun (i j : Fin n) => decide (i ≠ j)) C →
  let forks := (Finset.range C.size).filter (fun j => 2 ≤ (pins C).count (n+n+j))
  let q := fun (i : Fin n) => (pins C).count i.val + (pins C).count (n+i.val)
  let f := forks.card
  (∀ t : ℕ, 2 ≤ t →
    let U := (∑ j ∈ Finset.range t, f.choose j * 2^(t-j)) +
      (∑ a ∈ Finset.Icc 1 (t/2), f.choose a)
    (Finset.univ.filter (fun i : Fin n => q i ≤ t)).card ≤ U ∧
      (t+1)*n + f ≤ C.size + 1 + (t-1)*U) ∧
  (C.size < 4*n → n+f ≤ 48 + 27*f + 15*f.choose 2 + 6*f.choose 3) := by
  intro pins n C hn hAO ho trim hm forks q f
  exact ⟨fun t ht=>L_lib_2506_aux.main_count hn hAO ho trim hm t ht,
    L_lib_2506_aux.main_cubic hn hAO ho trim hm⟩

