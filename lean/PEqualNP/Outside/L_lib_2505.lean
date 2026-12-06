import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2505_aux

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

lemma cut_contra {n : ℕ} {C : Circuit} (rb : ReadsBack (n+n) C)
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
      rw [actual_eq,show (C.wires (PEqualNP.Represents.oneEach k i)).getD C.output false =
        C.eval (PEqualNP.Represents.oneEach k i) from rfl]
      rw [funMatch k i]
      exact decide_eq_true (Ne.symm hne)
    · change vRun C (n+n) (rawMask i k) C.output=true
      rw [actual_eq,show (C.wires (PEqualNP.Represents.oneEach i k)).getD C.output false =
        C.eval (PEqualNP.Represents.oneEach i k) from rfl]
      rw [funMatch i k]
      exact decide_eq_true hne
  have ey : vRun C (n+n) y C.output=false := by
    change vRun C (n+n) (rawMask k k) C.output=false
    rw [actual_eq,show (C.wires (PEqualNP.Represents.oneEach k k)).getD C.output false =
      C.eval (PEqualNP.Represents.oneEach k k) from rfl]
    rw [funMatch k k]
    exact decide_eq_false (not_ne_iff.mpr rfl)
  rw [ex,ey] at LE
  exact (by decide : ¬(true:Bool)≤false) LE

lemma sum_nat_zero {α : Type} (S : Finset α) (f : α→ℕ) (h : (∑ i∈S,f i)=0) :
    ∀ i∈S,f i=0 := by
  intro i hi
  have e := single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) hi
  omega

lemma allocation {α : Type} (E S : Finset α) (sub : E⊆S)
    (a b : α→ℕ) (x y : ℕ)
    (bud : (∑ j∈S,(a j+b j))+x+y=E.card)
    (every : ∀ j∈E, 0 < a j+b j) :
    x=0 ∧ y=0 ∧ ∀ j ∈ S, a j+b j = if j∈E then 1 else 0 := by
  classical
  have lb : E.card ≤ ∑ j∈E,(a j+b j) := by
    calc
      _ = ∑ _ ∈ E, (1:ℕ) := by simp
      _ ≤ _ := sum_le_sum (fun i hi => every i hi)
  have split := sum_sdiff sub (f:=fun j => a j+b j)
  have z : ∑ j∈S\E,(a j+b j)=0 := by omega
  have full : ∑ j∈E,(a j+b j)=E.card := by omega
  refine ⟨by omega,by omega,fun j hj => ?_⟩
  by_cases h : j∈E
  · rw [if_pos h]
    have bound : ∑ u∈E.erase j,(a u+b u) ≥ (E.erase j).card := by
      calc
        _ ≥ ∑ _ ∈ E.erase j, (1:ℕ) := sum_le_sum (fun k hk => every k (mem_of_mem_erase hk))
        _ = _ := by simp
    have sf := sum_erase_add E (fun u => a u+b u) h
    rw [card_erase_of_mem h] at bound
    have c := card_pos.mpr ⟨j,h⟩
    have ee := every j h
    omega
  · rw [if_neg h]
    exact sum_nat_zero _ _ z j (mem_sdiff.mpr ⟨hj,h⟩)

lemma exact_privacy {n : ℕ} {C : Circuit} (hn : 2≤n) (rb : ReadsBack (n+n) C)
    (op : ∀ g∈C.gates,g.op=.and ∨ g.op=.or)
    (ho : C.output<n+n+C.size)
    (trim : ∀ j : Fin C.size, 0 < (pins C).count (n+n+j.val))
    (ifMatch : PEqualNP.Represents.Represents (fun (i j : Fin n) => decide (i≠j)) C)
    (i : Fin n) (he : (pins C).count i.val+(pins C).count (n+i.val)=(ex C i).card) :
    ∃ P Q : Finset ℕ,
      P.Nonempty ∧ Q.Nonempty ∧ Disjoint P Q ∧ P∪Q=ex C i ∧
      P.card=(pins C).count i.val ∧ Q.card=(pins C).count (n+i.val) ∧
      ∀ k : Fin n, k≠i → (¬ P⊆sig C k) ∧ (¬ Q⊆sig C k) := by
  let n2 := n+n
  let S := forks C n2
  let E := ex C i
  let a := flow C n2 i.val
  let b := flow C n2 (n+i.val)
  let x := weight C n2 i.val C.output
  let y := weight C n2 (n+i.val) C.output
  have sub : E⊆S := fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
  have hi := i.isLt
  have f1 : (∑ j∈S,a j)+x=(pins C).count i.val := flow_total rb ho trim _ (by omega)
  have f2 : (∑ j∈S,b j)+y=(pins C).count (n+i.val) := flow_total rb ho trim _ (by omega)
  have bd : (∑ j∈S,(a j+b j))+x+y=E.card := by
    rw [sum_add_distrib]
    change (pins C).count i.val+(pins C).count (n+i.val)=E.card at he
    omega
  obtain ⟨outL,outR,alloc⟩ := allocation E S sub a b x y bd (exc_has rb i)
  let P := E.filter (fun j=>a j=1)
  let Q := E.filter (fun j=>b j=1)
  have one (j : ℕ) (hj : j∈E) : a j+b j=1 := by simpa only [hj,if_true] using alloc j (sub hj)
  have d : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro j h₁ h₂
    have e := one j (mem_filter.mp h₁).1
    have h1 := (mem_filter.mp h₁).2
    have h2 := (mem_filter.mp h₂).2
    omega
  have union : P∪Q=E := by
    ext j
    simp only [P,Q,mem_union,mem_filter]
    constructor
    · exact fun h => h.elim And.left And.left
    · intro h
      have e := one j h
      by_cases ea : a j=1
      · exact Or.inl ⟨h,ea⟩
      · exact Or.inr ⟨h,by omega⟩
  have PA (j : ℕ) (hj : j∈S) : a j = if j∈P then 1 else 0 := by
    by_cases h : j∈E
    · have h1 := one j h
      by_cases h2 : a j=1
      · have e : j∈P := mem_filter.mpr ⟨h,h2⟩
        rw [if_pos e,h2]
      · have e : j∉P := fun hj => h2 (mem_filter.mp hj).2
        rw [if_neg e]
        omega
    · have h1 := alloc j hj
      rw [if_neg h] at h1
      have e : j∉P := fun hp => h (mem_filter.mp hp).1
      rw [if_neg e]
      omega
  have QB (j : ℕ) (hj : j∈S) : b j = if j∈Q then 1 else 0 := by
    by_cases h : j∈E
    · have h1 := one j h
      by_cases h2 : b j=1
      · have e : j∈Q := mem_filter.mpr ⟨h,h2⟩
        rw [if_pos e,h2]
      · have e : j∉Q := fun hj => h2 (mem_filter.mp hj).2
        rw [if_neg e]
        omega
    · have h1 := alloc j hj
      rw [if_neg h] at h1
      have e : j∉Q := fun hp => h (mem_filter.mp hp).1
      rw [if_neg e]
      omega
  have sumcard (T : Finset ℕ) (hs : T⊆S) :
      (∑ j∈S, (if j∈T then 1 else (0:ℕ)))=T.card := by
    rw [←sum_filter]
    have hF : S.filter (fun j=>j∈T)=T := by
      ext j
      simp only [mem_filter]
      exact ⟨And.right,fun h => ⟨hs h,h⟩⟩
    rw [hF]
    simp
  have pc : P.card=(pins C).count i.val := by
    rw [sum_congr rfl PA,sumcard P (fun _ hp => sub (mem_filter.mp hp).1),outL,add_zero] at f1
    exact f1
  have qc : Q.card=(pins C).count (n+i.val) := by
    rw [sum_congr rfl QB,sumcard Q (fun _ hp => sub (mem_filter.mp hp).1),outR,add_zero] at f2
    exact f2
  have privacy (k : Fin n) (hk : k≠i) : (¬ P⊆sig C k) ∧ (¬ Q⊆sig C k) := by
    constructor
    · intro e
      apply cut_contra rb op ho ifMatch i k (Ne.symm hk) true outL
      intro j hj hp
      apply e
      by_contra hn
      have H := PA j hj
      rw [if_neg hn] at H
      change 0 < a j at hp
      omega
    · intro e
      apply cut_contra rb op ho ifMatch i k (Ne.symm hk) false outR
      intro j hj hp
      apply e
      by_contra hn
      have H := QB j hj
      rw [if_neg hn] at H
      change 0 < b j at hp
      omega
  have exk : ∃ k : Fin n,k≠i := by
    let a : Fin n := ⟨0,by omega⟩
    let b : Fin n := ⟨1,by omega⟩
    by_cases h : a=i
    · exact ⟨b,fun he => (by decide : (1:ℕ)≠0) (congrArg (fun z : Fin n => z.val) (he.trans h.symm))⟩
    · exact ⟨a,h⟩
  obtain ⟨k,hk⟩ := exk
  have ln : P.Nonempty := by
    by_contra! h
    exact (privacy k hk).1 (h.symm ▸ empty_subset _)
  have rn : Q.Nonempty := by
    by_contra! h
    exact (privacy k hk).2 (h.symm ▸ empty_subset _)
  exact ⟨P,Q,ln,rn,d,union,pc,qc,privacy⟩

end

end PEqualNP.Outside.L_lib_2505_aux

theorem PEqualNP.Outside.L_lib_2505 :
    let pins := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
  C.gates.flatMap (fun g => g.inputs) ++ [C.output]
∀ (n : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), 2 ≤ n →
  PEqualNP.TopForm.IsAO2 (n+n) C → C.output < n+n+C.size →
  (∀ j : Fin C.size, 0 < (pins C).count (n+n+j.val)) →
  PEqualNP.Represents.Represents (fun (i j : Fin n) => decide (i ≠ j)) C →
  let forks := (Finset.range C.size).filter (fun j => 2 ≤ (pins C).count (n+n+j))
  let q := fun (i : Fin n) => (pins C).count i.val + (pins C).count (n+i.val)
  let sig := fun (i : Fin n) => forks.filter (fun j =>
    (C.wires (PEqualNP.Represents.oneEach i i)).getD (n+n+j) false = true)
  let frozen := fun (S : Finset ℕ) =>
    C.gates.foldl (fun (w : List Bool) g =>
      let j := w.length - (n+n)
      let b := if j ∈ forks then decide (j ∈ S)
               else g.op.eval (g.inputs.map (fun a => w.getD a false))
      w ++ [b]) (List.replicate (n+n) false)
  let exc := fun (i : Fin n) => (sig i).filter (fun j =>
    let g := C.gates.getD j ⟨PEqualNP.CircuitLowerBounds.GateOp.or, []⟩
    g.op.eval (g.inputs.map (fun a => (frozen (sig i)).getD a false)) = false)
  ∀ i : Fin n, q i = (exc i).card →
    ∃ P Q : Finset ℕ,
      P.Nonempty ∧ Q.Nonempty ∧ Disjoint P Q ∧ P ∪ Q = exc i ∧
      P.card = (pins C).count i.val ∧ Q.card = (pins C).count (n+i.val) ∧
      ∀ k : Fin n, k ≠ i → (¬ P ⊆ sig k) ∧ (¬ Q ⊆ sig k) := by
  intro pins n C hn hAO ho ht hm forks q sig frozen exc i hi
  have pin : pins C = L_lib_2505_aux.pins C := rfl
  have ff : forks=L_lib_2505_aux.forks C (n+n) := by
    ext j
    simp [forks,L_lib_2505_aux.forks,pin]
  have sg (k : Fin n) : sig k=L_lib_2505_aux.sig C k := by
    ext j
    simp only [sig,L_lib_2505_aux.sig,L_lib_2505_aux.signature,Finset.mem_filter]
    rw [←ff]
    exact and_congr_right' ((L_lib_2505_aux.actual_eq C k k (n+n+j)).symm ▸ Iff.rfl)
  have fr (S : Finset ℕ) (a : ℕ) : (frozen S).getD a false =
      L_lib_2505_aux.fRun C (n+n) (fun _ => false) S a := by
    unfold frozen L_lib_2505_aux.fRun L_lib_2505_aux.run L_lib_2505_aux.tape
    rw [List.ofFn_const]
    simp_rw [ff]
  have ee (k : Fin n) : exc k=L_lib_2505_aux.ex C k := by
    ext j
    simp only [exc,L_lib_2505_aux.ex,Finset.mem_filter]
    rw [sg,←show PEqualNP.MetaComplexity.NestedCover.gateAt C j =
      C.gates.getD j ⟨PEqualNP.CircuitLowerBounds.GateOp.or,[]⟩ from rfl]
    unfold L_lib_2505_aux.gateEval
    simp_rw [fr]
  have e : (L_lib_2505_aux.pins C).count i.val + (L_lib_2505_aux.pins C).count (n+i.val)=
      (L_lib_2505_aux.ex C i).card := by simpa only [q,pin,ee] using hi
  rw [ee,pin]
  simp_rw [sg]
  exact L_lib_2505_aux.exact_privacy hn hAO.2.1 hAO.1 ho ht hm i e
