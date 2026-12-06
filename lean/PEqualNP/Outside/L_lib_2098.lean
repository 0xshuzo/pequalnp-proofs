import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2098_aux

open Finset PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

private abbrev Word (n : ℕ) := Fin n → Bool

private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map (fun i => w.getD i false))]

private theorem run_len (gs : List Gate) (w : List Bool) :
    (gs.foldl step w).length = w.length+gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons a gs ih => simp [step,ih]; omega

private theorem run_get (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i<w.length) :
    (gs.foldl step w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (gs.foldl step (step w g)).getD i false = _
    rw [ih _ (by simp [step]; omega)]
    exact List.getD_append _ _ _ _ hi

private def wire {n : ℕ} (C : Circuit) (x : Word n) (w : ℕ) : Bool :=
  (C.wires (List.ofFn x)).getD w false

private theorem wire_input {n : ℕ} (C : Circuit) (x : Word n) (i : ℕ) (hi : i<n) :
    wire C x i = x ⟨i,hi⟩ := by
  change (C.gates.foldl step (List.ofFn x)).getD i false = _
  rw [run_get _ _ _ (by simpa using hi)]
  simp [List.getD_eq_getElem?_getD,hi]

private def gAt (n : ℕ) (C : Circuit) (w : ℕ) : Gate :=
  C.gates.getD (w-n) ⟨.or,[]⟩

private abbrev Internal (n : ℕ) (C : Circuit) (w : ℕ) := n ≤ w ∧ w < n+C.size

private theorem gAt_mem {n : ℕ} {C : Circuit} {w : ℕ} (hw : Internal n C w) :
    gAt n C w∈C.gates := by
  have hj : w-n < C.gates.length := by
    have ht : w<n+C.gates.length := hw.2
    omega
  unfold gAt
  rw [List.getD_eq_getElem _ _ hj]
  exact List.getElem_mem _

private theorem wire_gate {n : ℕ} (C : Circuit) (x : Word n) (w : ℕ) (hw : Internal n C w) :
    wire C x w = (gAt n C w).op.eval ((gAt n C w).inputs.map (fun k => if k<w then wire C x k else false)) := by
  let j := w-n
  have hj : j<C.gates.length := by have h := hw.2; change w<n+C.gates.length at h; unfold j; omega
  have he : n+j=w := by unfold j; omega
  let p := (C.gates.take j).foldl step (List.ofFn x)
  let g := C.gates[j]
  have hg : g = gAt n C w := (List.getD_eq_getElem _ _ hj).symm
  have hd : C.gates = C.gates.take j ++ g :: C.gates.drop (j+1) := by
    nth_rw 1 [← List.take_append_drop j C.gates]
    rw [List.drop_eq_getElem_cons hj]
  have hp : p.length=w := by
    rw [run_len,List.length_ofFn,List.length_take,Nat.min_eq_left hj.le,he]
  have H (i : ℕ) (hi : i<w) : wire C x i = p.getD i false := by
    change (C.gates.foldl step (List.ofFn x)).getD i false = _
    rw [hd,List.foldl_append]
    change ((g :: C.gates.drop (j+1)).foldl step p).getD i false = p.getD i false
    exact run_get _ _ _ (hp.symm ▸ hi)
  have H' (i : ℕ) : p.getD i false = if i<w then wire C x i else false := by
    by_cases hi : i<w
    · rw [ite_eq_left hi]
      exact (H _ hi).symm
    · rw [ite_eq_right hi]
      exact List.getD_eq_default _ _ (by rw [hp]; omega)
  change (C.gates.foldl step (List.ofFn x)).getD w false = _
  rw [hd,List.foldl_append,List.foldl_cons]
  change ((C.gates.drop (j+1)).foldl step (step p g)).getD w false = _
  rw [run_get _ _ _ (by simp [step,hp])]
  change (p ++ [g.op.eval (g.inputs.map (fun i => p.getD i false))]).getD w false = _
  rw [List.getD_append_right _ _ _ _ (by rw [hp]),hp,Nat.sub_self]
  simp only [List.getD_cons_zero,H',hg]


private def inputs {n : ℕ} (x : Word n) (u : Fin (n+2)) : Bool :=
  if h : u.val < n then x ⟨u.val,h⟩ else decide (u.val=n+1)

private theorem inputs_list {n : ℕ} (x : Word n) :
    List.ofFn (inputs x) = List.ofFn x ++ [false,true] := by
  rw [List.ofFn_add]
  apply congrArg₂ List.append
  · apply congrArg List.ofFn
    funext i
    simp [inputs,i.isLt]
  · have he : (fun i : Fin 2 => inputs x (i.natAdd n)) = ![false,true] := by
      funext i
      fin_cases i
      · have H : ¬ n+0 < n := by omega
        simp [inputs,H]
      · have H : ¬ n+1 < n := by omega
        simp [inputs,H]
    rw [he]
    rfl

private abbrev get {n : ℕ} (C : Circuit) (x : Word n) (w : ℕ) := wire C (inputs x) w
private def Valid (n : ℕ) (C : Circuit) := FanInTwo C ∧ ReadsBack (n+2) C

private def Joined (n s : ℕ) (F : Word n → Bool × Bool) : Prop :=
  ∃ C : Circuit, Valid n C ∧ C.size ≤ s ∧
    ∃ p q : Fin (n+2+C.size), ∀ x : Word n, (get C x p.val,get C x q.val)=F x

private theorem oldG {N : ℕ} {C : Circuit} {w : ℕ} (h : Internal N C w) :
    gAt N C w = gateAt C (w-N) := rfl

private theorem gIndex {N : ℕ} {C : Circuit} {w : ℕ} (h : Internal N C w) :
    w-N < C.gates.length := by have hp : w<N+C.gates.length := h.2; omega

private theorem oldEarlier {N : ℕ} {C : Circuit} (h : ReadsBack N C) {w v : ℕ}
    (hw : Internal N C w) (hv : v ∈ (gAt N C w).inputs) : v < w := by
  have hh := h _ (gIndex hw) v hv
  have he := hw.1
  omega

private theorem oldEval {N : ℕ} (C : Circuit) (h : ReadsBack N C)
    (x : Word N) (w : ℕ) (hw : Internal N C w) :
    wire C x w = (gAt N C w).op.eval ((gAt N C w).inputs.map (wire C x)) := by
  rw [wire_gate C x w hw]
  apply congrArg (gAt N C w).op.eval
  exact List.map_congr_left (fun v hv => if_pos (oldEarlier h hw hv))

private structure Embeds (N M : ℕ) (C D : Circuit) (R : ℕ → Prop) (f : ℕ → ℕ) : Prop where
  early : ReadsBack N C
  early' : ReadsBack M D
  input : ∀ w < N, R w → f w < M
  gate : ∀ w, Internal N C w → R w →
    Internal M D (f w) ∧ (∀ v ∈ (gAt N C w).inputs, R v) ∧
    (gAt M D (f w)).op = (gAt N C w).op ∧
    (gAt M D (f w)).inputs = (gAt N C w).inputs.map f

private theorem eval_comp {N M : ℕ} {C D : Circuit} {R : ℕ → Prop} {f : ℕ → ℕ}
    (h : Embeds N M C D R f) (x : Word N) (y : Word M)
    (hs : ∀ (w : ℕ) (hw : w<N) (hr : R w), y ⟨f w,h.input w hw hr⟩ = x ⟨w,hw⟩) :
    ∀ w < N+C.size, R w → wire D y (f w) = wire C x w := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw hr
    by_cases ht : w<N
    · rw [wire_input D y _ (h.input w ht hr),wire_input C x _ ht]
      exact hs _ _ hr
    · have hW : Internal N C w := ⟨by omega,hw⟩
      obtain ⟨hf,hrw,ho,hi⟩ := h.gate w hW hr
      rw [oldEval C h.early x w hW,oldEval D h.early' y _ hf,ho,hi,List.map_map]
      apply congrArg (gAt N C w).op.eval
      apply List.map_congr_left
      intro i hi
      have he := oldEarlier h.early hW hi
      exact ih _ he (he.trans hw) (hrw i hi)

private def renGate (f : ℕ → ℕ) (g : Gate) : Gate := ⟨g.op,g.inputs.map f⟩

private theorem fan_part (C : Circuit) (hC : FanInTwo C) (f : ℕ → ℕ) (j : Fin C.size) :
    (renGate f (gateAt C j.val)).op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧
      (renGate f (gateAt C j.val)).inputs.length ≤ 2 := by
  have hmem : gateAt C j.val ∈ C.gates := by
    unfold gateAt
    rw [List.getD_eq_getElem _ _ j.isLt]
    exact List.getElem_mem _
  simpa only [renGate,List.length_map] using hC _ hmem

private theorem variant {N M : ℕ} (C : Circuit) (hC : FanInTwo C ∧ ReadsBack N C)
    (I : Finset (Fin C.size)) (R : ℕ → Prop)
    (hr : ∀ j ∈ I, ∀ i (hi : i ∈ (gateAt C j.val).inputs), R i ∧
      ∀ h : N ≤ i, (⟨i-N,by
        have := hC.2 _ j.isLt _ hi
        have := j.isLt
        omega⟩ : Fin C.size) ∈ I)
    (hR : ∀ w, Internal N C w → R w → ∃ j ∈ I, w=N+(j : Fin C.size).val)
    (g : Fin N → Fin M) :
    ∃ D f, FanInTwo D ∧ ReadsBack M D ∧ D.size = I.card ∧
      (∀ w (hw : w<N), f w = (g ⟨w,hw⟩).val) ∧ Embeds N M C D R f := by
  classical
  let e : Fin I.card ≃o ↥I := Finset.orderIsoOfFin I rfl
  let shift (w : ℕ) : ℕ :=
    if h : w<N then (g ⟨w,h⟩).val
    else if h : ∃ j : ↥I, w=N+j.val.val then M+(e.symm h.choose).val else 0
  have shift_raw (w : ℕ) (h : w<N) : shift w = (g ⟨w,h⟩).val := by
    unfold shift; rw [dite_eq_left h]
  have shift_gate (j : ↥I) : shift (N+j.val.val) = M+(e.symm j).val := by
    have h : ∃ r : ↥I, N+j.val.val=N+r.val.val := ⟨j,rfl⟩
    have he : h.choose=j := Subtype.ext (Fin.ext (Nat.add_left_cancel h.choose_spec).symm)
    unfold shift
    rw [dite_eq_right (by omega),dite_eq_left h,he]
  let D : Circuit := ⟨List.ofFn (fun j : Fin I.card => renGate shift (gateAt C (e j).val.val)),0⟩
  have hd : D.size=I.card := by simp [D,Circuit.size]
  have dAt (j : Fin I.card) : gateAt D j.val = renGate shift (gateAt C (e j).val.val) := by
    change (List.ofFn (fun j : Fin I.card => renGate shift (gateAt C (e j).val.val))).getD j.val ⟨.or,[]⟩ = _
    rw [List.getD_eq_getElem _ _ (by simpa [D] using j.isLt),List.getElem_ofFn]
  have fD : FanInTwo D := by
    intro w hw
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hw
    exact fan_part C hC.1 shift (e j).val
  have rD : ReadsBack M D := by
    intro i hi w hw
    have hi' : i<I.card := by simpa [D] using hi
    let j : Fin I.card := ⟨i,hi'⟩
    have hh : gateAt D i = renGate shift (gateAt C (e j).val.val) := dAt j
    rw [hh] at hw
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    by_cases ht : v<N
    · rw [shift_raw _ ht]
      exact (g ⟨v,ht⟩).isLt.trans_le (Nat.le_add_right _ _)
    · have he := hr (e j).val (e j).property v hv
      have hp : v < N+(e j).val.val := hC.2 _ (e j).val.isLt _ hv
      let u : ↥I := ⟨⟨v-N,by have := (e j).val.isLt; omega⟩,he.2 (by omega)⟩
      have hu : v=N+u.val.val := by dsimp only [u]; omega
      rw [hu,shift_gate]
      apply Nat.add_lt_add_left
      have H : u < e j := by
        change v-N < (e j).val.val
        omega
      have ht' : e.symm u < j := by simpa only [e.symm_apply_apply] using e.symm.strictMono H
      exact ht'
  refine ⟨D,shift,fD,rD,hd,shift_raw,⟨hC.2,rD,fun w hw _ => by rw [shift_raw w hw]; exact (g ⟨w,hw⟩).isLt,?_⟩⟩
  intro w hw hr'
  obtain ⟨j,hj,rfl⟩ := hR w hw hr'
  let i : ↥I := ⟨j,hj⟩
  have hi : shift (N+j.val)=M+(e.symm i).val := shift_gate i
  rw [hi]
  have hD : Internal M D (M+(e.symm i).val) := by
    refine ⟨Nat.le_add_right _ _,?_⟩
    rw [hd]
    exact Nat.add_lt_add_left (e.symm i).isLt _
  have old : gAt N C (N+j.val) = gateAt C j.val := by
    change C.gates.getD (N+j.val-N) ⟨.or,[]⟩ = C.gates.getD j.val ⟨.or,[]⟩
    rw [Nat.add_sub_cancel_left]
  refine ⟨hD,fun v hv => (hr j hj v (old ▸ hv)).1,?_⟩
  have hEq : gAt M D (M+(e.symm i).val) = renGate shift (gAt N C (N+j.val)) := by
    simp only [gAt,add_tsub_cancel_left]
    have H := dAt (e.symm i)
    rw [e.apply_symm_apply] at H
    exact H
  rw [hEq]
  exact ⟨rfl,rfl⟩

private def Forward (N : ℕ) (C : Circuit) (v w : ℕ) : Prop :=
  Internal N C w ∧ v ∈ (gAt N C w).inputs

private inductive Route (r : ℕ → ℕ → Prop) : ℕ → ℕ → Prop
  | nil (u : ℕ) : Route r u u
  | cons {u v w : ℕ} : r u v → Route r v w → Route r u w

private theorem Route.trans {r : ℕ → ℕ → Prop} {u v w : ℕ}
    (p : Route r u v) (q : Route r v w) : Route r u w := by
  induction p with
  | nil => exact q
  | cons h _ ih => exact .cons h (ih q)

private theorem Route.le {r : ℕ → ℕ → Prop} (h : ∀ u v, r u v → u<v)
    {u v : ℕ} (p : Route r u v) : u≤v := by
  induction p with
  | nil => exact le_rfl
  | cons hr _ ih => exact (h _ _ hr).le.trans ih

private abbrev cone (N : ℕ) (C : Circuit) (a w : ℕ) := Route (Forward N C) w a

private theorem cone_down {N : ℕ} {C : Circuit} {a w v : ℕ}
    (h : cone N C a w) (hw : Internal N C w) (hv : v ∈ (gAt N C w).inputs) :
    cone N C a v := Route.cons ⟨hw,hv⟩ h

private theorem cone_eval {N : ℕ} {C : Circuit} (h : ReadsBack N C) (x y : Word N)
    (a : ℕ) (ha : a<N+C.size) (he : ∀ i : Fin N, cone N C a i.val → x i=y i) :
    wire C x a=wire C y a := by
  have H : ∀ w < N+C.size, cone N C a w → wire C x w=wire C y w := by
    intro w
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      intro hw hc
      by_cases ht : w<N
      · rw [wire_input C x _ ht,wire_input C y _ ht]
        exact he ⟨w,ht⟩ hc
      · have hW : Internal N C w := ⟨by omega,hw⟩
        rw [oldEval C h x w hW,oldEval C h y w hW]
        apply congrArg (gAt N C w).op.eval
        apply List.map_congr_left
        intro v hv
        have hf := oldEarlier h hW hv
        exact ih _ hf (hf.trans hw) (cone_down hc hW hv)
  exact H _ ha (.nil _)

private def toggle {n : ℕ} (x : Word n) (i : Fin n) := Function.update x i (!(x i))

private noncomputable def supp {n : ℕ} {A : Type} (F : Word n → A) : Finset (Fin n) := by
  classical
  exact univ.filter (fun i => ∃ x, F x ≠ F (toggle x i))

private def Full {n : ℕ} {A : Type} (F : Word n → A) : Prop :=
  ∀ i : Fin n, ∃ x, F x ≠ F (toggle x i)

private theorem mem_supp {n : ℕ} {A : Type} (F : Word n → A) (i : Fin n) :
    i∈supp F ↔ ∃ x, F x ≠ F (toggle x i) := by simp [supp]

private theorem input_supp {n : ℕ} {op : Word n → Bool} {C : Circuit}
    (h : Valid n C) (a : Fin (n+2+C.size)) (he : ∀ x, get C x a.val=op x) :
    ∀ i ∈ supp op, cone (n+2) C a.val i.val := by
  classical
  intro i hi
  by_contra hn
  obtain ⟨x,hx⟩ := (mem_supp op i).mp hi
  have hEq := cone_eval h.2 (inputs x) (inputs (toggle x i)) a.val a.isLt (by
    intro j hj
    by_cases h : j.val<n
    · have he : (⟨j.val,h⟩ : Fin n)≠i := fun h => hn ((congrArg Fin.val h) ▸ hj)
      simp [inputs,h,toggle,Function.update_of_ne he]
    · simp [inputs,h])
  exact hx ((he x).symm.trans (hEq.trans (he (toggle x i))))

private noncomputable def gateCone (N : ℕ) (C : Circuit) (p q : ℕ) :
    Finset (Fin C.size) := by classical exact univ.filter (fun j => cone N C p (N+j.val) ∨ cone N C q (N+j.val))

private noncomputable def pinsFor (N : ℕ) (C : Circuit) (G : Finset (Fin C.size)) (out : List ℕ) :=
  G.toList.flatMap (fun j => (gateAt C j.val).inputs) ++ out

private theorem pins_len {N : ℕ} {C : Circuit} (h : FanInTwo C)
    (G : Finset (Fin C.size)) (out : List ℕ) :
    (pinsFor N C G out).length ≤ 2*G.card+out.length := by
  have H : ∀ L : List (Fin C.size), (L.flatMap (fun j => (gateAt C j.val).inputs)).length ≤ 2*L.length := by
    intro L
    induction L with
    | nil => simp
    | cons b L ih =>
      have hmem : gateAt C b.val ∈ C.gates := by
        unfold gateAt
        rw [List.getD_eq_getElem _ _ b.isLt]
        exact List.getElem_mem _
      have hh := (h _ hmem).2
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  simp only [pinsFor,List.length_append]
  exact Nat.add_le_add_right (by simpa using H G.toList) _

private theorem pins_cone {N : ℕ} (C : Circuit) (p q w : ℕ) :
    cone N C p w ∨ cone N C q w → w ∈ pinsFor N C (gateCone N C p q) [p,q] := by
  classical
  intro h
  have step (v : ℕ) (he : Forward N C w v) (hV : cone N C p v ∨ cone N C q v) :
      w ∈ pinsFor N C (gateCone N C p q) [p,q] := by
    let j : Fin C.size := ⟨v-N,gIndex he.1⟩
    have hv : N+j.val=v := by have := he.1.1; dsimp only [j]; omega
    have hj : j ∈ gateCone N C p q := by simp only [gateCone,mem_filter,mem_univ,true_and,hv]; exact hV
    exact List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr ⟨j,mem_toList.mpr hj,he.2⟩))
  rcases h with h | h
  · cases h with
    | nil => exact List.mem_append.mpr (Or.inr (by simp))
    | cons he hp => exact step _ he (Or.inl hp)
  · cases h with
    | nil => exact List.mem_append.mpr (Or.inr (by simp))
    | cons he hp => exact step _ he (Or.inr hp)

private theorem pins_budget {n : ℕ} {C : Circuit} (h : Valid n C) (p q : Fin (n+2+C.size))
    (A : Finset (Fin n)) (hA : ∀ i∈A, cone (n+2) C p.val i.val ∨ cone (n+2) C q.val i.val) :
    let G := gateCone (n+2) C p.val q.val
    A.card + G.card ≤ (pinsFor (n+2) C G [p.val,q.val]).toFinset.card ∧
      (pinsFor (n+2) C G [p.val,q.val]).length ≤ 2*G.card+2 := by
  classical
  intro G
  refine ⟨?_,by simpa using pins_len h.1 G [p.val,q.val]⟩
  let a : Fin n ↪ ℕ := Fin.valEmbedding
  let e : Fin C.size ↪ ℕ := ⟨fun j => n+2+j.val,fun _ _ h => Fin.ext (Nat.add_left_cancel h)⟩
  have dis : Disjoint (A.map a) (G.map e) := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨u,_,rfl⟩ := mem_map.mp hi
    obtain ⟨v,_,he⟩ := mem_map.mp hj
    have H : n+2+v.val=u.val := he
    have := u.isLt
    omega
  rw [← card_map (f := a), ← card_map (f := e), ← card_union_of_disjoint dis]
  apply card_le_card
  intro i hi
  apply List.mem_toFinset.mpr
  apply pins_cone
  rcases mem_union.mp hi with hi | hi
  · obtain ⟨u,hu,rfl⟩ := mem_map.mp hi
    exact hA u hu
  · obtain ⟨v,hv,rfl⟩ := mem_map.mp hi
    exact (mem_filter.mp hv).2

private theorem joined_supp_bound {n s : ℕ} {F : Word n → Bool × Bool} (h : Joined n s F) :
    (supp F).card ≤ s+2 := by
  classical
  obtain ⟨C,hC,hsize,p,q,he⟩ := h
  have hs : ∀ i∈supp F, cone (n+2) C p.val i.val ∨ cone (n+2) C q.val i.val := by
    intro i hi
    obtain ⟨x,hx⟩ := (mem_supp F i).mp hi
    have H (w : Word n) : get C w p.val = (F w).1 ∧ get C w q.val=(F w).2 := Prod.mk.inj (he w)
    by_cases h : (F x).1 ≠ (F (toggle x i)).1
    · exact Or.inl (input_supp hC p (fun x => (H x).1) i ((mem_supp _ _).mpr ⟨x,h⟩))
    · have hn : (F x).2 ≠ (F (toggle x i)).2 := fun he => hx (Prod.ext (not_ne_iff.mp h) he)
      exact Or.inr (input_supp hC q (fun x => (H x).2) i ((mem_supp _ _).mpr ⟨x,hn⟩))
  obtain ⟨h1,h2⟩ := pins_budget hC p q (supp F) hs
  have h3 : (pinsFor (n+2) C (gateCone (n+2) C p.val q.val) [p.val,q.val]).toFinset.card ≤
      (pinsFor (n+2) C (gateCone (n+2) C p.val q.val) [p.val,q.val]).length := List.toFinset_card_le _
  have h4 : (gateCone (n+2) C p.val q.val).card ≤ C.size := by
    simpa only [Fintype.card_fin] using card_le_univ (gateCone (n+2) C p.val q.val)
  omega

private theorem toggle_at {n : ℕ} (x : Word n) (i : Fin n) : toggle x i i = !(x i) := by
  simp [toggle]
private theorem toggle_ne {n : ℕ} (x : Word n) {i j : Fin n} (hn : j≠i) : toggle x i j = x j := by
  simp [toggle,Function.update_of_ne hn]
private theorem bool_different : ∀ a b : Bool, a ≠ b → !a = b := by decide +kernel

private theorem only_supp {n : ℕ} {A : Type} (f : Word n → A) (u v : Word n)
    (h : ∀ i∈supp f, u i=v i) : f u=f v := by
  classical
  let D (x y : Word n) := univ.filter (fun i => x i≠y i)
  have go (d : ℕ) : ∀ x y : Word n, (D x y).card=d → (∀ i∈supp f, x i=y i) → f x=f y := by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro x y hd he
      by_cases hn : D x y = ∅
      · have hv : x=y := by
          funext i
          by_contra hh
          have h' : i∈D x y := mem_filter.mpr ⟨mem_univ _,hh⟩
          simp [hn] at h'
        rw [hv]
      obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hn
      have e : x i ≠ y i := (mem_filter.mp hi).2
      have hni : i ∉ supp f := fun H => e (he i H)
      have diff : D (toggle x i) y = (D x y).erase i := by
        ext j
        by_cases h : j=i
        · subst j
          simp [D,toggle_at,bool_different _ _ e,e]
        · simp [D,h,toggle_ne x h]
      have hg : f x=f (toggle x i) := by
        by_contra h'
        exact hni ((mem_supp f i).mpr ⟨x,h'⟩)
      have hc : (D (toggle x i) y).card<d := by
        rw [diff,card_erase_of_mem hi,hd]
        have := card_pos.mpr ⟨i,hi⟩
        omega
      have H (j : Fin n) (hj : j∈supp f) : j≠i := fun h => hni (h ▸ hj)
      exact hg.trans (ih _ hc _ _ rfl (fun j hj => (toggle_ne x (H j hj)).trans (he j hj)))
  exact go _ u v rfl h

private noncomputable def chart {n : ℕ} (S : Finset (Fin n)) : Fin S.card ≃ ↥S := (S.equivFin).symm

private noncomputable def restrict {n : ℕ} (S : Finset (Fin n)) (x : Word n) : Word S.card :=
  fun j => x ((chart S) j).val

private noncomputable def extend {n : ℕ} (S : Finset (Fin n)) (x : Word S.card) : Word n := by
  classical
  exact fun i => if h : i∈S then x ((chart S).symm ⟨i,h⟩) else false

private theorem extend_on {n : ℕ} (S : Finset (Fin n)) (x : Word S.card) (j : Fin S.card) :
    extend S x ((chart S) j).val=x j := by
  unfold extend
  rw [dite_eq_left ((chart S) j).property,(chart S).symm_apply_apply]

private theorem restrict_extend {n : ℕ} (S : Finset (Fin n)) (x : Word S.card) :
    restrict S (extend S x)=x := funext (extend_on S x)

private theorem extend_restrict {n : ℕ} (S : Finset (Fin n)) (x : Word n) (i : Fin n) (hi : i∈S) :
    extend S (restrict S x) i=x i := by
  unfold extend
  rw [dite_eq_left hi]
  exact congrArg (fun j : ↥S => x j.val) ((chart S).apply_symm_apply ⟨i,hi⟩)

private theorem toggle_ext {n : ℕ} (S : Finset (Fin n)) (x : Word S.card) (j : Fin S.card) :
    extend S (toggle x j) = toggle (extend S x) ((chart S) j).val := by
  funext i
  by_cases hi : i=((chart S) j).val
  · subst i
    rw [extend_on,toggle_at,toggle_at,extend_on]
  · rw [toggle_ne _ hi]
    by_cases hS : i∈S
    · have hne : (chart S).symm ⟨i,hS⟩ ≠ j := by
        intro h
        exact hi (congrArg Subtype.val (((chart S).apply_symm_apply ⟨i,hS⟩).symm.trans (congrArg (chart S) h)))
      unfold extend
      simp [hS,toggle_ne x hne]
    · simp [extend,hS]

private theorem scope_restrict {n : ℕ} (S : Finset (Fin n)) (x : Word n) {i : Fin n} (hn : i∉S) :
    restrict S (toggle x i)=restrict S x := by
  funext j
  have hi : ((chart S) j).val ≠ i := fun h => hn (h ▸ ((chart S) j).property)
  exact toggle_ne _ hi

private theorem restrict_toggle {n : ℕ} (S : Finset (Fin n)) (x : Word n) (j : Fin S.card) :
    restrict S (toggle x ((chart S) j).val) = toggle (restrict S x) j := by
  funext k
  by_cases h : k=j
  · subst k
    simp [restrict,toggle_at]
  · have hi : ((chart S) k).val ≠ ((chart S) j).val := fun he => h ((chart S).injective (Subtype.ext he))
    simp [restrict,toggle_ne _ h,toggle_ne _ hi]

private noncomputable def liftInputs {n : ℕ} (S : Finset (Fin n)) (i : Fin (S.card+2)) : Fin (n+2) :=
  if h : i.val < S.card then ⟨((chart S) ⟨i.val,h⟩).val.val,by
    have := ((chart S) ⟨i.val,h⟩).val.isLt; omega⟩
  else if i.val = S.card then ⟨n,by omega⟩ else ⟨n+1,by omega⟩

private noncomputable def lowerInputs {n : ℕ} (S : Finset (Fin n)) (i : Fin (n+2)) : Fin (S.card+2) := by
  classical
  exact if h : i.val < n then
    if hS : (⟨i.val,h⟩ : Fin n) ∈ S then
      ((chart S).symm ⟨⟨i.val,h⟩,hS⟩).castAdd 2
    else ⟨S.card,by omega⟩
  else if i.val = n then ⟨S.card,by omega⟩ else ⟨S.card+1,by omega⟩

private theorem lift_val {n : ℕ} (S : Finset (Fin n)) (x : Word n) (i : Fin (S.card+2)) :
    inputs x (liftInputs S i) = inputs (restrict S x) i := by
  by_cases h : i.val<S.card
  · have H := ((chart S) ⟨i.val,h⟩).val.isLt
    simp [liftInputs,inputs,h,H,restrict]
  · by_cases he : i.val=S.card
    · simp [liftInputs,inputs,h,he]
    · have H : i.val=S.card+1 := by have := i.isLt; omega
      simp [liftInputs,inputs,h,he,H]

private theorem lower_val {n : ℕ} (S : Finset (Fin n)) (x : Word S.card) (i : Fin (n+2)) :
    inputs x (lowerInputs S i) = inputs (extend S x) i := by
  classical
  by_cases h : i.val<n
  · by_cases hi : (⟨i.val,h⟩ : Fin n)∈S
    · have H := ((chart S).symm ⟨⟨i.val,h⟩,hi⟩).isLt
      simp [lowerInputs,inputs,extend,h,hi,H]
    · simp [lowerInputs,inputs,extend,h,hi]
  · by_cases he : i.val=n
    · simp [lowerInputs,inputs,h,he]
    · have H : i.val=n+1 := by have := i.isLt; omega
      simp [lowerInputs,inputs,h,he,H]

private theorem map_all {n m s : ℕ} (g : Fin (n+2) → Fin (m+2)) (tr : Word m → Word n)
    (hg : ∀ x i, inputs x (g i) = inputs (tr x) i)
    {F : Word n → Bool × Bool} (h : Joined n s F) : Joined m s (F ∘ tr) := by
  obtain ⟨C,hC,hCs,p,q,hE⟩ := h
  obtain ⟨D,f,hD,hR,hsize,hr,hh⟩ := variant C hC (univ : Finset (Fin C.size))
    (fun _ => True) (fun _ _ _ _ => ⟨trivial,fun _ => mem_univ _⟩)
    (fun w hw _ => ⟨⟨w-(n+2),gIndex hw⟩,mem_univ _,(Nat.add_sub_of_le hw.1).symm⟩) g
  have hBound (i : Fin (n+2+C.size)) : f i.val < m+2+D.size := by
    by_cases h : i.val < n+2
    · exact (hh.input _ h trivial).trans_le (Nat.le_add_right _ _)
    · exact (hh.gate _ ⟨by omega,i.isLt⟩ trivial).1.2
  have hValue (x : Word m) (i : Fin (n+2+C.size)) : get D x (f i.val)=get C (tr x) i.val := by
    apply eval_comp hh (inputs (tr x)) (inputs x) _ i.val i.isLt trivial
    intro w hw _
    have he : (⟨f w,hh.input w hw trivial⟩ : Fin (m+2))=g ⟨w,hw⟩ := Fin.ext (hr w hw)
    rw [he]
    exact hg x _
  have hlen : D.size ≤ s := by rw [hsize,card_univ,Fintype.card_fin]; exact hCs
  exact ⟨D,⟨hD,hR⟩,hlen,⟨f p.val,hBound p⟩,⟨f q.val,hBound q⟩,
    fun x => (Prod.ext (hValue x p) (hValue x q)).trans (hE (tr x))⟩

private noncomputable def support_bij {n s : ℕ} (S : Finset (Fin n)) :
    {F : Word n → Bool × Bool // Joined n s F ∧ supp F=S} ≃
      {F : Word S.card → Bool × Bool // Joined S.card s F ∧ Full F} := by
  classical
  let expand (f : Word S.card → Bool × Bool) := f ∘ restrict S
  have grows (f : Word S.card → Bool × Bool) (hf : Full f) : supp (expand f) = S := by
    ext i
    rw [mem_supp]
    constructor
    · rintro ⟨x,hx⟩
      by_contra hn
      exact hx (congrArg f (scope_restrict S x hn).symm)
    · intro hi
      let j : Fin S.card := (chart S).symm ⟨i,hi⟩
      have hJ : ((chart S) j).val=i := congrArg Subtype.val ((chart S).apply_symm_apply ⟨i,hi⟩)
      obtain ⟨x,hx⟩ := hf j
      refine ⟨extend S x,?_⟩
      dsimp only [expand,Function.comp_apply]
      rw [restrict_extend, ← hJ, ← toggle_ext,restrict_extend]
      exact hx
  have shrinks (f : Word n → Bool × Bool) (hf : supp f=S) : Full (f ∘ extend S) := by
    intro j
    have H : ((chart S) j).val ∈ supp f := hf.symm ▸ ((chart S) j).property
    obtain ⟨x,hx⟩ := (mem_supp f _).mp H
    have he : f (extend S (restrict S x))=f x := only_supp f _ _
      (fun i hi => extend_restrict S x i (hf ▸ hi))
    have he' : f (extend S (restrict S (toggle x ((chart S) j).val))) =
        f (toggle x ((chart S) j).val) := only_supp f _ _
      (fun i hi => extend_restrict S _ i (hf ▸ hi))
    refine ⟨restrict S x,?_⟩
    dsimp only [Function.comp_apply]
    rw [he, ← restrict_toggle,he']
    exact hx
  refine ⟨fun f => ⟨f.val ∘ extend S,
    map_all (lowerInputs S) (extend S) (lower_val S) f.property.1,shrinks f.val f.property.2⟩,
    fun f => ⟨expand f.val,map_all (liftInputs S) (restrict S) (lift_val S) f.property.1,
      grows f.val f.property.2⟩,?_,?_⟩
  · intro f
    apply Subtype.ext
    funext x
    exact only_supp f.val _ _ (fun i hi => extend_restrict S x i (f.property.2 ▸ hi))
  · intro f
    apply Subtype.ext
    funext x
    exact congrArg f.val (restrict_extend S x)

private abbrev Tables (n s : ℕ) := {F : Word n → Bool × Bool // Joined n s F}
private abbrev FullTables (n s : ℕ) := {F : Word n → Bool × Bool // Joined n s F ∧ Full F}
private noncomputable abbrev Count (n s : ℕ) := Nat.card (FullTables n s)

private theorem width_count (n s : ℕ) : Nat.card (Tables n s) =
    ∑ j ∈ range (s+3), n.choose j * Count j s := by
  classical
  let V := (univ : Finset (Finset (Fin n))).filter (fun S => S.card ≤ s+2)
  let dep (S : ↥V) := {F : Word n → Bool × Bool // Joined n s F ∧ supp F=S.val}
  let f (t : Tables n s) : Σ S : ↥V, dep S :=
    ⟨⟨supp t.val,mem_filter.mpr ⟨mem_univ _,joined_supp_bound t.property⟩⟩,⟨t.val,t.property,rfl⟩⟩
  let g (t : Σ S : ↥V, dep S) : Tables n s := ⟨t.2.val,t.2.property.1⟩
  have hb : Function.Bijective f := by
    constructor
    · intro a b h
      exact Subtype.ext (congrArg (fun t : Σ S : ↥V, dep S => t.2.val) h)
    · rintro ⟨⟨S,hS⟩,⟨t,ht,he⟩⟩
      change supp t=S at he
      subst S
      exact ⟨⟨t,ht⟩,rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective f hb),Nat.card_sigma]
  have h (i : ↥V) : Nat.card (dep i)=Count i.val.card s := Nat.card_congr (support_bij i.val)
  simp_rw [h]
  rw [sum_coe_sort V (fun S => Count S.card s)]
  have hv (S : Finset (Fin n)) (hS : S∈V) : S.card∈range (s+3) :=
    mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hS).2)
  rw [← sum_fiberwise_of_maps_to hv (fun S => Count S.card s)]
  apply sum_congr rfl
  intro k hk
  have he : V.filter (fun S => S.card=k) = (univ : Finset (Fin n)).powersetCard k := by
    ext S
    have h : k ≤ s+2 := by have := mem_range.mp hk; omega
    simp only [V,mem_filter,mem_univ,true_and,mem_powersetCard,subset_univ]
    exact ⟨And.right,fun ht => ⟨ht ▸ h,ht⟩⟩
  have step : (∑ S ∈ V.filter (fun S => S.card=k), Count S.card s) =
      ∑ _ ∈ V.filter (fun S => S.card=k), Count k s :=
    sum_congr rfl (fun S h => congrArg (fun j => Count j s) (mem_filter.mp h).2)
  rw [step,he,sum_const,nsmul_eq_mul,card_powersetCard,card_univ,Fintype.card_fin]
  exact congrArg (fun j : ℕ => j * Count k s) (Nat.cast_id _)

private theorem list_unique {α : Type} [DecidableEq α] (L : List α)
    (h : L.toFinset.card = L.length) : L.Nodup := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.toFinset_cons,List.length_cons] at h
    have hn : a ∉ L := by
      intro hx
      rw [insert_eq_of_mem (List.mem_toFinset.mpr hx)] at h
      have := List.toFinset_card_le L
      omega
    rw [card_insert_of_notMem (fun h => hn (List.mem_toFinset.mp h))] at h
    exact List.nodup_cons.mpr ⟨hn,ih (by omega)⟩

private theorem count_one_read {α : Type} (l : List α) (g : α → List ℕ)
    {a : α} {w : ℕ} (ha : a∈l) (h : w∈g a) : 1 ≤ (l.flatMap g).count w :=
  List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨a,ha,h⟩)

private theorem count_two_read {α : Type} (l : List α) (g : α → List ℕ)
    {a b : α} {w : ℕ} (ha : a∈l) (hb : b∈l) (hab : a≠b) (h₁ : w∈g a) (h₂ : w∈g b) :
    2 ≤ (l.flatMap g).count w := by
  induction l with
  | nil => simp at ha
  | cons c l ih =>
    simp only [List.flatMap_cons,List.count_append,List.mem_cons] at *
    rcases ha with he | ha
    · subst c
      have hh := count_one_read l g (hb.resolve_left hab.symm) h₂
      have h := List.count_pos_iff.mpr h₁
      omega
    · rcases hb with he | hb
      · subst c
        have hh := count_one_read l g ha h₁
        have h := List.count_pos_iff.mpr h₂
        omega
      · have hh := ih ha hb
        omega

private theorem real_out_det {N : ℕ} {C : Circuit} {p q u v a : ℕ}
    (h : ∀ w, (pinsFor N C (gateCone N C p q) [p,q]).count w ≤ 1)
    (hV : cone N C p v ∨ cone N C q v) (hA : cone N C p a ∨ cone N C q a)
    (hv : Forward N C u v) (ha : Forward N C u a) : v=a := by
  classical
  let I := gateCone N C p q
  let j : Fin C.size := ⟨v-N,gIndex hv.1⟩
  let k : Fin C.size := ⟨a-N,gIndex ha.1⟩
  have hEq : N+j.val=v := by dsimp only [j]; have := hv.1.1; omega
  have hEq' : N+k.val=a := by dsimp only [k]; have := ha.1.1; omega
  have hj : j∈I := by simp only [I,gateCone,mem_filter,mem_univ,true_and,hEq]; exact hV
  have hk : k∈I := by simp only [I,gateCone,mem_filter,mem_univ,true_and,hEq']; exact hA
  by_contra hn
  have hne : j≠k := fun H => hn (hEq.symm.trans (H ▸ hEq'))
  have hp := count_two_read I.toList (fun j => (gateAt C j.val).inputs)
    (mem_toList.mpr hj) (mem_toList.mpr hk) hne hv.2 ha.2
  have H := h u
  simp only [pinsFor,List.count_append] at H
  change (I.toList.flatMap (fun j => (gateAt C j.val).inputs)).count u + [p,q].count u ≤ 1 at H
  omega

private theorem no_reader_out {N : ℕ} {C : Circuit} {p q u v : ℕ}
    (h : ∀ w, (pinsFor N C (gateCone N C p q) [p,q]).count w ≤ 1)
    (hV : cone N C p v ∨ cone N C q v) (hv : Forward N C u v) :
    u≠p ∧ u≠q := by
  classical
  let I := gateCone N C p q
  let j : Fin C.size := ⟨v-N,gIndex hv.1⟩
  have hEq : N+j.val=v := by dsimp only [j]; have := hv.1.1; omega
  have hj : j∈I := by simp only [I,gateCone,mem_filter,mem_univ,true_and,hEq]; exact hV
  have hp := count_one_read I.toList (fun j => (gateAt C j.val).inputs) (mem_toList.mpr hj) hv.2
  have H := h u
  simp only [pinsFor,List.count_append] at H
  change (I.toList.flatMap (fun j => (gateAt C j.val).inputs)).count u + [p,q].count u ≤ 1 at H
  have he (hx : u∈[p,q]) : False := by
    have he : 1 ≤ [p,q].count u := List.count_pos_iff.mpr hx
    omega
  exact ⟨fun hx => he (by simp [hx]),fun hx => he (by simp [hx])⟩

private theorem Route.decorate {R : ℕ → ℕ → Prop} {D : ℕ → Prop} {u a : ℕ}
    (p : Route R u a) (h : ∀ v, Route R v a → D v) :
    Route (fun u v => R u v ∧ D v) u a := by
  induction p with
  | nil => exact .nil _
  | cons hr hf ih =>
    exact .cons ⟨hr,h _ hf⟩ (ih h)

private theorem unique_sink {R : ℕ → ℕ → Prop}
    (hdet : ∀ u v w, R u v → R u w → v=w) {u p : ℕ} (hp : Route R u p) :
    ∀ q, Route R u q → (∀ i, ¬R p i) → (∀ i, ¬R q i) → p=q := by
  induction hp with
  | nil =>
    intro q hq h₁ _
    cases hq with
    | nil => rfl
    | cons hq _ => exact (h₁ _ hq).elim
  | cons h₁ _ ih =>
    intro q hq hn hn'
    cases hq with
    | nil => exact (hn' _ h₁).elim
    | cons h₂ hh =>
      have H := hdet _ _ _ h₁ h₂
      cases H
      exact ih _ hh hn hn'

private theorem disjoint_cones {N : ℕ} {C : Circuit} {p q : ℕ}
    (h : ∀ w, (pinsFor N C (gateCone N C p q) [p,q]).count w ≤ 1) :
    ∀ v, cone N C p v → cone N C q v → False := by
  have hpq : p≠q := by
    intro H
    subst q
    have H := h p
    simp [pinsFor,List.count_append] at H
  intro v hp
  intro hq
  let D (i : ℕ) := cone N C p i ∨ cone N C q i
  let R (u v : ℕ) := Forward N C u v ∧ D v
  have hd (u v w : ℕ) (hu : R u v) (hw : R u w) : v=w :=
    real_out_det h hu.2 hw.2 hu.1 hw.1
  have hx : Route R v p := hp.decorate (fun _ H => Or.inl H)
  have hy : Route R v q := hq.decorate (fun _ H => Or.inr H)
  exact hpq (unique_sink hd hx q hy (fun i H => (no_reader_out h H.2 H.1).1 rfl)
    (fun i H => (no_reader_out h H.2 H.1).2 rfl))

private noncomputable def rawCone (n : ℕ) (C : Circuit) (a : ℕ) : Finset (Fin n) :=
  by classical exact univ.filter (fun i => cone (n+2) C a i.val)

private theorem rawCone_mem {n : ℕ} {C : Circuit} {a : ℕ} (i : Fin n) :
    i∈rawCone n C a ↔ cone (n+2) C a i.val := by simp [rawCone]

private theorem single_budget {n : ℕ} {C : Circuit} (h : Valid n C) (p : Fin (n+2+C.size)) :
    (rawCone n C p.val).card ≤ (gateCone (n+2) C p.val p.val).card+1 := by
  classical
  let A := rawCone n C p.val
  let G := gateCone (n+2) C p.val p.val
  let a : Fin n ↪ ℕ := Fin.valEmbedding
  let e : Fin C.size ↪ ℕ := ⟨fun j => n+2+j.val,fun _ _ h => Fin.ext (Nat.add_left_cancel h)⟩
  have dis : Disjoint (A.map a) (G.map e) := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨u,_,rfl⟩ := mem_map.mp hi
    obtain ⟨v,_,he⟩ := mem_map.mp hj
    have H : n+2+v.val=u.val := he
    have := u.isLt
    omega
  let L := pinsFor (n+2) C G [p.val]
  have hsub : (A.map a) ∪ (G.map e) ⊆ L.toFinset := by
    intro i hi
    have hh : i ∈ pinsFor (n+2) C G [p.val,p.val] := by
      apply pins_cone
      rcases mem_union.mp hi with hi | hi
      · obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
        exact Or.inl ((rawCone_mem j).mp hj)
      · obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
        exact (mem_filter.mp hj).2
    simpa [L,pinsFor,List.mem_append,List.mem_cons,or_self,or_comm] using hh
  have hb := card_le_card hsub
  rw [card_union_of_disjoint dis,card_map,card_map] at hb
  have hl := (List.toFinset_card_le L).trans (pins_len h.1 G [p.val])
  simp only [List.length_singleton] at hl
  change A.card ≤ G.card+1
  omega

private theorem cpoint {n : ℕ} {C : Circuit} (hC : Valid n C) (p : Fin (n+2+C.size))
    {x y : Word n} (h : ∀ i∈rawCone n C p.val, x i=y i) : get C x p.val=get C y p.val := by
  apply cone_eval hC.2 (inputs x) (inputs y) p.val p.isLt
  intro i hi
  by_cases H : i.val<n
  · have he := h ⟨i.val,H⟩ ((rawCone_mem ⟨i.val,H⟩).mpr hi)
    simp [inputs,H,he]
  · simp [inputs,H]

private theorem maximal_tree {n s : ℕ} (hn : n=s+2) {F : Word n → Bool × Bool}
    (hf : Full F) (h : Joined n s F) :
    ∃ S : Finset (Fin n), 0<S.card ∧ S.card<n ∧
      (∃ f : Word S.card → Bool, ∃ g : Word (univ\S : Finset (Fin n)).card → Bool,
        Full f ∧ Full g ∧
        Joined S.card (S.card-1) (fun x => (f x,f x)) ∧
        Joined (univ\S : Finset (Fin n)).card ((univ\S : Finset (Fin n)).card-1) (fun x => (g x,g x)) ∧
        ∀ x, F x=(f (restrict S x),g (restrict (univ\S) x))) := by
  classical
  obtain ⟨C,hC,hCs,p,q,hE⟩ := h
  let G := gateCone (n+2) C p.val q.val
  let L := pinsFor (n+2) C G [p.val,q.val]
  have hH (x : Word n) : get C x p.val=(F x).1 ∧ get C x q.val=(F x).2 := Prod.mk.inj (hE x)
  have splitInputs (i : Fin n) : cone (n+2) C p.val i.val ∨ cone (n+2) C q.val i.val := by
    obtain ⟨x,hx⟩ := hf i
    by_cases h : (F x).1=(F (toggle x i)).1
    · have he : (F x).2 ≠ (F (toggle x i)).2 := fun h' => hx (Prod.ext h h')
      exact Or.inr (input_supp hC q (fun y => (hH y).2) i ((mem_supp _ i).mpr ⟨x,he⟩))
    · exact Or.inl (input_supp hC p (fun y => (hH y).1) i ((mem_supp _ i).mpr ⟨x,h⟩))
  obtain ⟨h1,h2⟩ := pins_budget hC p q univ (fun i _ => splitInputs i)
  simp only [card_univ,Fintype.card_fin] at h1
  have h3 := List.toFinset_card_le L
  have h4 : G.card ≤ s := (by simpa only [Fintype.card_fin] using card_le_univ G : G.card ≤ C.size).trans hCs
  change n+G.card ≤ L.toFinset.card at h1
  change L.length≤2*G.card+2 at h2
  have u : L.Nodup := list_unique L (by omega)
  have hNo a := disjoint_cones (p := p.val) (q := q.val) (List.nodup_iff_count.mp u) a
  let A := rawCone n C p.val
  let B := rawCone n C q.val
  let I := gateCone (n+2) C p.val p.val
  let J := gateCone (n+2) C q.val q.val
  have hA : B = univ \ A := by
    ext i
    simp only [mem_sdiff,mem_univ,true_and]
    change i∈rawCone _ _ _ ↔ i∉rawCone _ _ _
    rw [rawCone_mem,rawCone_mem]
    exact ⟨fun hq hp => hNo _ hp hq,fun hn => (splitInputs i).resolve_left hn⟩
  have hIB : Disjoint I J := by
    apply disjoint_left.mpr
    intro v hv hv'
    exact hNo _ ((mem_filter.mp hv).2.elim id id) ((mem_filter.mp hv').2.elim id id)
  have hGI : G=I∪J := by ext x; simp [G,I,J,gateCone]
  have hi : A.card ≤ I.card+1 := single_budget hC p
  have hj : B.card ≤ J.card+1 := single_budget hC q
  have hSum : A.card+B.card=n := by
    rw [hA,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    have HA := card_le_univ A
    simp only [Fintype.card_fin] at HA
    omega
  have hiJ : I.card+J.card ≤ s := by rwa [hGI,card_union_of_disjoint hIB] at h4
  have H₁ : I.card=A.card-1 := by omega
  have H₂ : J.card=B.card-1 := by omega
  let f (x : Word A.card) := get C (extend A x) p.val
  let g (x : Word B.card) := get C (extend B x) q.val
  have eqL (x : Word n) : get C x p.val=f (restrict A x) :=
    cpoint hC p (fun i hi => (extend_restrict A x i hi).symm)
  have eqR (x : Word n) : get C x q.val=g (restrict B x) :=
    cpoint hC q (fun i hi => (extend_restrict B x i hi).symm)
  have eF (x : Word n) : F x=(f (restrict A x),g (restrict B x)) :=
    (hE x).symm.trans (Prod.ext (eqL x) (eqR x))
  have fullL : Full f := by
    intro j
    let i := ((chart A) j).val
    have hiA : i∈A := ((chart A) j).property
    have hiB : i∉B := by rw [hA]; exact fun H => (mem_sdiff.mp H).2 hiA
    obtain ⟨x,hx⟩ := hf i
    refine ⟨restrict A x,fun h => hx ?_⟩
    rw [eF x,eF (toggle x i),scope_restrict B x hiB,restrict_toggle A x j]
    exact Prod.ext h rfl
  have fullR : Full g := by
    intro j
    let i := ((chart B) j).val
    have hiB : i∈B := ((chart B) j).property
    have hiA : i∉A := by rw [hA] at hiB; exact (mem_sdiff.mp hiB).2
    obtain ⟨x,hx⟩ := hf i
    refine ⟨restrict B x,fun h => hx ?_⟩
    rw [eF x,eF (toggle x i),scope_restrict A x hiA,restrict_toggle B x j]
    exact Prod.ext rfl h
  have extract (a : Fin (n+2+C.size)) :
      Joined (rawCone n C a.val).card (gateCone (n+2) C a.val a.val).card
        (fun x => (get C (extend (rawCone n C a.val) x) a.val,get C (extend (rawCone n C a.val) x) a.val)) := by
    let R := rawCone n C a.val
    let K := gateCone (n+2) C a.val a.val
    have hr : ∀ j∈K, cone (n+2) C a.val (n+2+j.val) :=
      fun j hj => (mem_filter.mp hj).2.elim id id
    have back : ∀ j∈K, ∀ i (hi : i∈(gateAt C j.val).inputs),
      cone (n+2) C a.val i ∧ ∀ h : n+2 ≤ i,
        (⟨i-(n+2),by have := hC.2 _ j.isLt _ hi; have := j.isLt; omega⟩ : Fin C.size)∈K := by
      intro j hj i hi
      have H : cone (n+2) C a.val i := Route.cons (v := n+2+j.val)
        ⟨⟨by omega,by have := j.isLt; omega⟩,by simpa only [gAt,gateAt,Nat.add_sub_cancel_left] using hi⟩ (hr _ hj)
      refine ⟨H,fun h => mem_filter.mpr ⟨mem_univ _,?_⟩⟩
      have he : n+2+(i-(n+2))=i := by omega
      change cone (n+2) C a.val (n+2+(i-(n+2))) ∨ cone (n+2) C a.val (n+2+(i-(n+2)))
      rw [he]
      exact Or.inl H
    have hit (w : ℕ) (hw : Internal (n+2) C w) (H : cone (n+2) C a.val w) :
        ∃ j∈K, w=n+2+(j : Fin C.size).val := by
      let j : Fin C.size := ⟨w-(n+2),gIndex hw⟩
      have he : w=n+2+j.val := by dsimp only [j]; have := hw.1; omega
      exact ⟨j,mem_filter.mpr ⟨mem_univ _,Or.inl (he ▸ H)⟩,he⟩
    obtain ⟨D,k,hD,hR,hd,hk,hV⟩ := variant C hC K (cone (n+2) C a.val) back hit (lowerInputs R)
    have ha : cone (n+2) C a.val a.val := .nil _
    have hb : k a.val < R.card+2+D.size := by
      by_cases H : a.val<n+2
      · exact (hV.input _ H ha).trans_le (Nat.le_add_right _ _)
      · exact (hV.gate _ ⟨by omega,a.isLt⟩ ha).1.2
    have eval (x : Word R.card) : get D x (k a.val)=get C (extend R x) a.val := by
      refine eval_comp hV _ _ ?_ _ a.isLt ha
      intro w hw h
      have H : (⟨k w,hV.input w hw h⟩ : Fin (R.card+2))=lowerInputs R ⟨w,hw⟩ := Fin.ext (hk w hw)
      rw [H]
      exact lower_val R x _
    exact ⟨D,⟨hD,hR⟩,hd.le,⟨k a.val,hb⟩,⟨k a.val,hb⟩,fun x => Prod.ext (eval x) (eval x)⟩
  have l := extract p
  have r := extract q
  change Joined A.card I.card (fun x => (f x,f x)) at l
  change Joined B.card J.card (fun x => (g x,g x)) at r
  rw [H₁] at l
  rw [H₂] at r
  have HH : ∃ g : Word B.card → Bool, Full g ∧ Joined B.card (B.card-1) (fun x => (g x,g x)) ∧
      ∀ x, F x=(f (restrict A x),g (restrict B x)) := ⟨g,fullR,r,eF⟩
  rw [hA] at HH
  obtain ⟨g,hg,hg',he⟩ := HH
  exact ⟨A,by omega,by omega,f,g,fullL,hg,l,hg',he⟩

private def shiftAfter (N d i : ℕ) := if i<N then i else i+d

private def appendCirc (N : ℕ) (C D : Circuit) : Circuit :=
  ⟨C.gates ++ D.gates.map (renGate (shiftAfter N C.size)),0⟩

private theorem append_size (N : ℕ) (C D : Circuit) :
    (appendCirc N C D).size=C.size+D.size := by simp [appendCirc,Circuit.size]

private theorem gate_append_first (N : ℕ) (C D : Circuit) (i : ℕ) (hi : i<C.size) :
    gateAt (appendCirc N C D) i = gateAt C i := by
  unfold gateAt appendCirc
  exact List.getD_append _ _ _ _ hi

private theorem gate_append_second (N : ℕ) (C D : Circuit) (i : ℕ) (hi : i<D.size) :
    gateAt (appendCirc N C D) (C.size+i) = renGate (shiftAfter N C.size) (gateAt D i) := by
  unfold gateAt appendCirc
  rw [List.getD_append_right _ _ _ _ (by have : C.size = C.gates.length := rfl; omega)]
  rw [show C.size+i-C.gates.length=i by change C.size+i-C.size=i; omega]
  have hl : i < (D.gates.map (renGate (shiftAfter N C.size))).length := by simpa [Circuit.size] using hi
  rw [List.getD_eq_getElem _ _ hl,List.getElem_map,List.getD_eq_getElem _ _ hi]
  rfl

private theorem append_valid {N : ℕ} (C D : Circuit) (hC : FanInTwo C ∧ ReadsBack N C)
    (hD : FanInTwo D ∧ ReadsBack N D) :
    FanInTwo (appendCirc N C D) ∧ ReadsBack N (appendCirc N C D) := by
  constructor
  · intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact hC.1 _ hg
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hg
      simpa [renGate] using hD.1 _ hu
  · intro i hi k hk
    by_cases ht : i<C.size
    · rw [gate_append_first N C D i ht] at hk
      exact hC.2 _ ht _ hk
    · have he : i-C.size<D.size := by
        change i<(appendCirc N C D).size at hi
        rw [append_size] at hi
        omega
      have hf : i=C.size+(i-C.size) := by omega
      rw [hf,gate_append_second N C D _ he] at hk
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hk
      have hu' := hD.2 _ he _ hu
      by_cases ht' : u<N
      · simp [shiftAfter,ht']
        omega
      · simp [shiftAfter,ht']
        omega

private theorem app_embed {N : ℕ} (C D : Circuit) (hC : FanInTwo C ∧ ReadsBack N C)
    (hD : FanInTwo D ∧ ReadsBack N D) :
    Embeds N N C (appendCirc N C D) (fun _ => True) id ∧
    Embeds N N D (appendCirc N C D) (fun _ => True) (shiftAfter N C.size) := by
  have h := (append_valid C D hC hD).2
  constructor
  · refine ⟨hC.2,h,fun _ hw _ => hw,?_⟩
    intro w hw _
    have ha : Internal N (appendCirc N C D) w := ⟨hw.1,by rw [append_size]; have := hw.2; omega⟩
    have he : gAt N (appendCirc N C D) w = gAt N C w :=
      gate_append_first N C D (w-N) (gIndex hw)
    refine ⟨ha,fun _ _ => trivial,?_⟩
    simp only [id_eq,he,List.map_id,and_self]
  · refine ⟨hD.2,h,fun i hi _ => by simpa [shiftAfter,hi] using hi,?_⟩
    intro w hw _
    have he : shiftAfter N C.size w = w+C.size := by simp [shiftAfter,(not_lt_of_ge hw.1)]
    rw [he]
    have H : Internal N (appendCirc N C D) (w+C.size) := by
      refine ⟨(hw.1).trans (Nat.le_add_right _ _),?_⟩
      rw [append_size]
      have := hw.2
      omega
    have H' : gAt N (appendCirc N C D) (w+C.size) = renGate (shiftAfter N C.size) (gAt N D w) := by
      rw [oldG H,oldG hw,show w+C.size-N = C.size+(w-N) by have := hw.1; omega,
        gate_append_second N C D _ (gIndex hw)]
    rw [H']
    exact ⟨H,fun _ _ => trivial,by rfl,by rfl⟩

private theorem join_two {n a b : ℕ} {f g : Word n → Bool}
    (hf : Joined n a (fun x => (f x,f x))) (hg : Joined n b (fun x => (g x,g x))) :
    Joined n (a+b) (fun x => (f x,g x)) := by
  obtain ⟨C,hC,hCs,p,q,hE⟩ := hf
  obtain ⟨D,hD,hDs,u,v,hF⟩ := hg
  let T := appendCirc (n+2) C D
  let g' := shiftAfter (n+2) C.size
  obtain ⟨hl,hr⟩ := app_embed C D hC hD
  have hp : p.val < n+2+T.size := by rw [append_size]; have := p.isLt; omega
  have hu : g' u.val < n+2+T.size := by
    by_cases h : u.val<n+2
    · exact ((hr.input _ h trivial).trans_le (Nat.le_add_right _ _))
    · exact (hr.gate _ ⟨by omega,u.isLt⟩ trivial).1.2
  refine ⟨T,append_valid C D hC hD,by rw [append_size]; exact Nat.add_le_add hCs hDs,
    ⟨p.val,hp⟩,⟨g' u.val,hu⟩,fun x => ?_⟩
  have h₁ : get T x p.val=get C x p.val :=
    eval_comp hl (inputs x) (inputs x) (fun _ _ _ => rfl) _ p.isLt trivial
  have h₂ : get T x (g' u.val)=get D x u.val := by
    apply eval_comp hr (inputs x) (inputs x) ?_ _ u.isLt trivial
    intro k hk _
    have he : (⟨g' k,hr.input k hk trivial⟩ : Fin (n+2))=⟨k,hk⟩ := Fin.ext (if_pos hk)
    rw [he]
  exact Prod.ext (h₁.trans (congrArg Prod.fst (hE x))) (h₂.trans (congrArg Prod.fst (hF x)))

private theorem support_restriction {n : ℕ} {A : Type} (S : Finset (Fin n)) {f : Word S.card→A}
    (hf : Full f) : supp (f ∘ restrict S)=S := by
  ext i
  rw [mem_supp]
  constructor
  · rintro ⟨x,hx⟩
    by_contra hn
    exact hx (congrArg f (scope_restrict S x hn).symm)
  · intro hi
    let j : Fin S.card := (chart S).symm ⟨i,hi⟩
    have hJ : ((chart S) j).val=i := congrArg Subtype.val ((chart S).apply_symm_apply ⟨i,hi⟩)
    obtain ⟨x,hx⟩ := hf j
    refine ⟨extend S x,?_⟩
    simp only [Function.comp_apply]
    rw [restrict_extend, ← hJ, ← toggle_ext,restrict_extend]
    exact hx

private theorem full_pair {n : ℕ} (f g : Word n → Bool)
    (h : supp f ∪ supp g = univ) :
    Full (fun x => (f x,g x)) := by
  intro i
  have hi : i ∈ supp f ∪ supp g := h.symm ▸ mem_univ _
  rcases mem_union.mp hi with hf | hg
  · obtain ⟨x,hx⟩ := (mem_supp f i).mp hf
    exact ⟨x,fun h => hx (congrArg Prod.fst h)⟩
  · obtain ⟨x,hx⟩ := (mem_supp g i).mp hg
    exact ⟨x,fun h => hx (congrArg Prod.snd h)⟩

private abbrev TreeTruth (n : ℕ) :=
  {f : Word n → Bool // Full f ∧ Joined n (n-1) (fun x => (f x,f x))}
private noncomputable abbrev trees (n : ℕ) := Nat.card (TreeTruth n)

private noncomputable def proper (n : ℕ) : Finset (Finset (Fin n)) := by
  classical exact univ.filter (fun S => 0<S.card ∧ S.card<n)

private theorem proper_mem {n : ℕ} (S : Finset (Fin n)) :
    S∈proper n ↔ 0<S.card ∧ S.card<n := by simp [proper]

private theorem two_tree_count (s : ℕ) : Count (s+2) s =
    (∑ j ∈ range (s+1), (s+2).choose (j+1)*trees (j+1)*trees (s+1-j)) := by
  classical
  let n := s+2
  let P := proper n
  let D (S : ↥P) := TreeTruth S.val.card × TreeTruth ((univ\S.val : Finset (Fin n)).card)
  let V := Σ S : ↥P, D S
  let Combine (S : Finset (Fin n)) (f : Word S.card → Bool)
      (g : Word ((univ\S : Finset (Fin n)).card) → Bool) (x : Word n) :=
    (f (restrict S x),g (restrict (univ\S) x))
  have realize (S : ↥P) (f : TreeTruth S.val.card) (g : TreeTruth ((univ\S.val : Finset (Fin n)).card)) :
      Joined n s (Combine S.val f.val g.val) ∧ Full (Combine S.val f.val g.val) := by
    let A := S.val
    let B : Finset (Fin n) := univ\A
    have hC : A.card+B.card=n := by
      have hh := card_le_univ A
      rw [Fintype.card_fin] at hh
      simp [B,card_sdiff_of_subset (subset_univ _),Nat.add_sub_of_le hh]
    have hAB : (A.card-1)+(B.card-1)=s := by
      have hS := (proper_mem S.val).mp S.property
      change 0<A.card ∧ A.card<n at hS
      dsimp only [n] at *
      omega
    have hj := join_two (map_all (liftInputs A) (restrict A) (lift_val A) f.property.2)
      (map_all (liftInputs B) (restrict B) (lift_val B) g.property.2)
    rw [hAB] at hj
    refine ⟨hj,?_⟩
    apply full_pair (f.val ∘ restrict A) (g.val ∘ restrict B)
    rw [support_restriction A f.property.1,support_restriction B g.property.1]
    ext i
    by_cases h : i ∈ A <;> simp [B,h]
  let jo (p : V) : FullTables n s := ⟨Combine p.1.val p.2.1.val p.2.2.val,realize p.1 p.2.1 p.2.2⟩
  have hjo : Function.Bijective jo := by
    constructor
    · rintro ⟨S,f,g⟩ ⟨T,u,v⟩ h
      have H := congrArg Subtype.val h
      have H₁ : (f.val ∘ restrict S.val)=(u.val ∘ restrict T.val) :=
        congrArg (fun F : Word n → Bool × Bool => fun x => (F x).1) H
      have hST : S=T := by
        have he := congrArg supp H₁
        rw [support_restriction S.val f.property.1,support_restriction T.val u.property.1] at he
        exact Subtype.ext he
      subst T
      apply congrArg (Sigma.mk S)
      apply Prod.ext <;> apply Subtype.ext <;> funext x
      · have h := congrFun H (extend S.val x)
        have H₁ := congrArg Prod.fst h
        change f.val (restrict S.val (extend S.val x)) = u.val (restrict S.val (extend S.val x)) at H₁
        rwa [restrict_extend] at H₁
      · let B : Finset (Fin n) := univ\S.val
        have h := congrFun H (extend B x)
        have HH := congrArg Prod.snd h
        change g.val (restrict B (extend B x))=v.val (restrict B (extend B x)) at HH
        rwa [restrict_extend] at HH
    · intro F
      obtain ⟨S,hs,hs',f,g,hf,hg,hf',hg',hE⟩ := maximal_tree rfl F.property.2 F.property.1
      exact ⟨⟨⟨S,(proper_mem S).mpr ⟨hs,hs'⟩⟩,⟨f,hf,hf'⟩,⟨g,hg,hg'⟩⟩,Subtype.ext (funext fun x => (hE x).symm)⟩
  have hEq : Count n s = ∑ S : ↥P, trees S.val.card * trees ((univ\S.val : Finset (Fin n)).card) := by
    change Nat.card (FullTables n s) = _
    rw [← Nat.card_congr (Equiv.ofBijective jo hjo),Nat.card_sigma]
    exact sum_congr rfl (fun S _ => Nat.card_prod _ _)
  change Count n s = _
  rw [hEq,sum_coe_sort P (fun S => trees S.card * trees ((univ\S : Finset (Fin n)).card))]
  let idx (S : Finset (Fin n)) := S.card-1
  have H (S : Finset (Fin n)) (hS : S∈P) : idx S∈range (s+1) := by
    obtain ⟨hp,hq⟩ := (proper_mem S).mp hS
    apply mem_range.mpr
    unfold idx
    change S.card < s+2 at hq
    omega
  rw [← sum_fiberwise_of_maps_to H]
  apply sum_congr rfl
  intro j hj
  have hJ : j ≤ s := Nat.lt_succ_iff.mp (mem_range.mp hj)
  let K := P.filter (fun S => idx S=j)
  have hK : K=(univ : Finset (Fin n)).powersetCard (j+1) := by
    ext S
    rw [mem_filter,proper_mem,mem_powersetCard]
    simp only [subset_univ,true_and,idx]
    change ((0<S.card ∧ S.card < s+2) ∧ S.card-1=j) ↔ S.card=j+1
    omega
  have Kprop (S : Finset (Fin n)) (hS : S∈K) : S.card=j+1 ∧ ((univ\S : Finset (Fin n)).card)=s+1-j := by
    rw [hK] at hS
    have e := (mem_powersetCard.mp hS).2
    refine ⟨e,?_⟩
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,e]
    change s+2-(j+1)=_
    omega
  change (∑ S ∈ K, trees S.card * trees ((univ\S : Finset (Fin n)).card)) = _
  have he : (∑ S ∈ K, trees S.card * trees ((univ\S : Finset (Fin n)).card)) =
      ∑ _S ∈ K, trees (j+1)*trees (s+1-j) :=
    sum_congr rfl (fun S hS => by rw [(Kprop S hS).1,(Kprop S hS).2])
  rw [he,sum_const,nsmul_eq_mul,hK,card_powersetCard,card_univ,Fintype.card_fin]
  ac_rfl

private theorem count_any {U : Type} [Fintype U] (p : U→Prop) [DecidablePred p] :
    (univ.filter p).card = Nat.card {x // p x} := by
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_of_subtype _ (fun _ => by simp)).symm

private theorem pair_count (n : ℕ) (p : (Word n → Bool × Bool) → Prop)
    (d : ∀ p : Prop, Decidable p) :
    (letI : ∀ p : Prop, Decidable p := d
     (univ.filter p).card) = Nat.card {x // p x} :=
  letI : ∀ p : Prop, Decidable p := d
  count_any p

private theorem bool_count (n : ℕ) (p : (Word n → Bool) → Prop)
    (d : ∀ p : Prop, Decidable p) :
    (letI : ∀ p : Prop, Decidable p := d
     (univ.filter p).card) = Nat.card {x // p x} :=
  letI : ∀ p : Prop, Decidable p := d
  count_any p

private theorem full_any {n : ℕ} {A : Type} (F : Word n → A) (d : DecidableEq (Fin n)) :
    (letI : DecidableEq (Fin n) := d
     ∀ i : Fin n, ∃ x : Word n, F x ≠ F (Function.update x i (!(x i)))) ↔ Full F := by
  dsimp only [Full]
  have e (x : Word n) (i : Fin n) :
      @Function.update (Fin n) (fun _ => Bool) d x i (!(x i)) = toggle x i := by
    unfold toggle
    exact congrArg (fun d' => @Function.update (Fin n) (fun _ => Bool) d' x i (!(x i)))
      (Subsingleton.elim _ _)
  exact forall_congr' fun i => exists_congr fun x => by rw [e]

end PEqualNP.Outside.L_lib_2098_aux

set_option maxHeartbeats 800000 in
theorem PEqualNP.Outside.L_lib_2098 :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ s : Nat,
  let joined := fun (n b : Nat) (F : (Fin n → Bool) → Bool × Bool) =>
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+2) C ∧ C.size ≤ b ∧
      ∃ p q : Fin (n+2+C.size), ∀ x : Fin n → Bool,
        let w := C.wires (List.ofFn x ++ [false,true])
        (w.getD p.val false, w.getD q.val false) = F x
  let full := fun (n : Nat) (F : (Fin n → Bool) → Bool × Bool) =>
    ∀ i : Fin n, ∃ x : Fin n → Bool, F x ≠ F (Function.update x i (!(x i)))
  let count := fun (n : Nat) (need : Bool) =>
    ((Finset.univ : Finset ((Fin n → Bool) → Bool × Bool)).filter
      (fun F => joined n s F ∧ (need = true → full n F))).card
  let trees := fun n : Nat =>
    ((Finset.univ : Finset ((Fin n → Bool) → Bool)).filter (fun f =>
      let F := fun x => (f x, f x)
      full n F ∧ joined n (n-1) F)).card
  (∀ t : Nat, count t false =
    (Finset.range (s+3)).sum (fun j => Nat.choose t j * count j true)) ∧
  count (s+2) true = (Finset.range (s+1)).sum (fun j =>
    Nat.choose (s+2) (j+1) * trees (j+1) * trees (s+1-j)) := by
  intro s joined full count trees
  have same (n b : ℕ) (F : (Fin n → Bool) → Bool × Bool) :
      joined n b F ↔ L_lib_2098_aux.Joined n b F := by
    constructor
    · rintro ⟨C,hA,hB,hl,p,q,he⟩
      refine ⟨C,⟨hA,hB⟩,hl,p,q,fun x => ?_⟩
      simp only [L_lib_2098_aux.wire,L_lib_2098_aux.inputs_list]
      exact he x
    · rintro ⟨C,⟨hA,hB⟩,hl,p,q,he⟩
      exact ⟨C,hA,hB,hl,p,q,fun x => by simpa only [L_lib_2098_aux.wire,L_lib_2098_aux.inputs_list] using he x⟩
  have sameF (n : ℕ) (F : (Fin n → Bool) → Bool × Bool) :
      full n F ↔ L_lib_2098_aux.Full F :=
    L_lib_2098_aux.full_any F (fun i j => Classical.propDecidable (i=j))
  have old (n : ℕ) : count n false = Nat.card (L_lib_2098_aux.Tables n s) := by
    dsimp only [count]
    refine (L_lib_2098_aux.pair_count n _ Classical.propDecidable).trans ?_
    apply Nat.card_congr (Equiv.subtypeEquivRight ?_)
    intro F
    change (joined n s F ∧ (false = true → full n F)) ↔ L_lib_2098_aux.Joined n s F
    simp [same]
  have keep (n : ℕ) : count n true = L_lib_2098_aux.Count n s := by
    dsimp only [count]
    refine (L_lib_2098_aux.pair_count n _ Classical.propDecidable).trans ?_
    apply Nat.card_congr (Equiv.subtypeEquivRight ?_)
    intro F
    change (joined n s F ∧ (true = true → full n F)) ↔
      (L_lib_2098_aux.Joined n s F ∧ L_lib_2098_aux.Full F)
    simp [same,sameF]
  have both (n : ℕ) : trees n = L_lib_2098_aux.trees n := by
    dsimp only [trees]
    refine (L_lib_2098_aux.bool_count n _ Classical.propDecidable).trans ?_
    apply Nat.card_congr (Equiv.subtypeEquivRight ?_)
    intro f
    change (full n (fun x => (f x,f x)) ∧ joined n (n-1) (fun x => (f x,f x))) ↔
      (L_lib_2098_aux.Full f ∧ L_lib_2098_aux.Joined n (n-1) (fun x => (f x,f x)))
    rw [sameF,same]
    simp [L_lib_2098_aux.Full,Prod.mk.injEq]
  constructor
  · intro t
    simp only [old,keep]
    exact L_lib_2098_aux.width_count t s
  · simp only [keep,both]
    exact L_lib_2098_aux.two_tree_count s
