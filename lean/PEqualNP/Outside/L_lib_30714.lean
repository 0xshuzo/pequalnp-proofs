import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30714_aux

open Finset PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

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

private def isNot : GateOp → Bool
  | .not => true
  | _ => false

private def neg (n : ℕ) (C : Circuit) (w : ℕ) : Bool :=
  if Internal n C w then isNot (gAt n C w).op else false

private def args (n : ℕ) (C : Circuit) (w : ℕ) : List ℕ :=
  if Internal n C w then
    if isNot (gAt n C w).op then (gAt n C w).inputs.take 1 else (gAt n C w).inputs
  else []

private def Read (n : ℕ) (C : Circuit) (a b : ℕ) := a<b ∧ a∈args n C b

private theorem read_gate {n : ℕ} {C : Circuit} {a b : ℕ} (h : Read n C a b) : Internal n C b := by
  by_contra hn
  have he := h.2
  simp [args,hn] at he

private theorem xor_assocb : ∀ a b c : Bool, Bool.xor (Bool.xor a b) c = Bool.xor a (Bool.xor b c) := by
  decide +kernel
private theorem xor_commb : ∀ a b : Bool, Bool.xor a b = Bool.xor b a := by decide +kernel
private theorem xor_can : ∀ a b c : Bool, Bool.xor a b = Bool.xor a c → b=c := by decide +kernel
private theorem xor_id_0 : ∀ b : Bool, Bool.xor false b=b := by decide +kernel
private theorem xor_id_1 : ∀ b : Bool, Bool.xor b false=b := by decide +kernel
private theorem xor_not : ∀ a b : Bool, Bool.xor a b=true → a≠b := by decide +kernel
private theorem diffAnd : ∀ a b c d : Bool, (a && b) ≠ (c && d) →
    (a≠c ∧ (a && b)=a) ∨ (b≠d ∧ (a && b)=b) := by decide +kernel
private theorem diffOr : ∀ a b c d : Bool, (a || b) ≠ (c || d) →
    (a≠c ∧ (a || b)=a) ∨ (b≠d ∧ (a || b)=b) := by decide +kernel
private theorem getDiff {n : ℕ} {C : Circuit} {x y : Word n} {w a : ℕ}
    (h : (if a<w then wire C x a else false) ≠ (if a<w then wire C y a else false)) :
    a<w ∧ wire C x a ≠ wire C y a := by
  by_cases he : a<w <;> simp_all

private theorem wire_change {n : ℕ} {C : Circuit} (hC : FanInTwo C)
    {x y : Word n} {w : ℕ} (hw : Internal n C w) (h : wire C x w ≠ wire C y w) :
    ∃ a, Read n C a w ∧ wire C x a ≠ wire C y a ∧
      wire C x w = Bool.xor (wire C x a) (neg n C w) := by
  let g := gAt n C w
  have hG := hC g (gAt_mem hw)
  have hx := wire_gate C x w hw
  have hy := wire_gate C y w hw
  let X (a : ℕ) := if a<w then wire C x a else false
  let Y (a : ℕ) := if a<w then wire C y a else false
  have h₁ : wire C x w = g.op.eval (g.inputs.map X) := hx
  have h₂ : wire C y w = g.op.eval (g.inputs.map Y) := hy
  have nflag : neg n C w = isNot g.op := by simp [neg,hw,g]
  have site (a : ℕ) (ha : a∈(if isNot g.op then g.inputs.take 1 else g.inputs))
      (hd : X a ≠ Y a) (hs : wire C x w = Bool.xor (X a) (isNot g.op)) :
      ∃ a, Read n C a w ∧ wire C x a ≠ wire C y a ∧
        wire C x w = Bool.xor (wire C x a) (neg n C w) := by
    obtain ⟨ht,hdiff⟩ := getDiff hd
    refine ⟨a,⟨ht,?_⟩,hdiff,?_⟩
    · simpa only [args,ite_eq_left hw,g] using ha
    · simpa only [X,ite_eq_left ht,nflag] using hs
  have hop : g.op = .and ∨ g.op = .or ∨ g.op = .not := by simpa using hG.1
  have hlen : g.inputs.length≤2 := hG.2
  cases he : g.inputs with
  | nil =>
    rw [he,List.map_nil] at h₁ h₂
    exact (h (h₁.trans h₂.symm)).elim
  | cons a l =>
    cases hl : l with
    | nil =>
      rw [he,hl] at h₁ h₂
      rcases hop with eo | eo | eo
      · simp [eo,GateOp.eval] at h₁ h₂
        exact site a (by simp [eo,he,hl,isNot]) (fun hd => h (h₁.trans (hd.trans h₂.symm)))
          (by simpa [eo,isNot,xor_id_1] using h₁)
      · simp [eo,GateOp.eval] at h₁ h₂
        exact site a (by simp [eo,he,hl,isNot]) (fun hd => h (h₁.trans (hd.trans h₂.symm)))
          (by simpa [eo,isNot,xor_id_1] using h₁)
      · simp [eo,GateOp.eval] at h₁ h₂
        exact site a (by simp [eo,he,hl,isNot])
          (fun hd => h (h₁.trans ((congrArg Bool.not hd).trans h₂.symm)))
          (by simpa [eo,isNot] using h₁)
    | cons b t =>
      have hNil : t=[] := by
        rw [he,hl] at hlen
        simp only [List.length_cons] at hlen
        exact List.length_eq_zero_iff.mp (by omega)
      subst t
      rw [he,hl] at h₁ h₂
      rcases hop with eo | eo | eo
      · simp [eo,GateOp.eval] at h₁ h₂
        have hh : (X a&&X b) ≠ (Y a&&Y b) := fun hn => h (h₁.trans (hn.trans h₂.symm))
        rcases diffAnd _ _ _ _ hh with ⟨hd,hv⟩ | ⟨hd,hv⟩
        · exact site a (by simp [eo,he,hl,isNot]) hd (by simpa [eo,isNot] using h₁.trans hv)
        · exact site b (by simp [eo,he,hl,isNot]) hd (by simpa [eo,isNot] using h₁.trans hv)
      · simp [eo,GateOp.eval] at h₁ h₂
        have hh : (X a||X b) ≠ (Y a||Y b) := fun hn => h (h₁.trans (hn.trans h₂.symm))
        rcases diffOr _ _ _ _ hh with ⟨hd,hv⟩ | ⟨hd,hv⟩
        · exact site a (by simp [eo,he,hl,isNot]) hd (by simpa [eo,isNot] using h₁.trans hv)
        · exact site b (by simp [eo,he,hl,isNot]) hd (by simpa [eo,isNot] using h₁.trans hv)
      · simp [eo,GateOp.eval] at h₁ h₂
        exact site a (by simp [eo,he,hl,isNot])
          (fun hd => h (h₁.trans ((congrArg Bool.not hd).trans h₂.symm)))
          (by simpa [eo,isNot] using h₁)

private theorem wire_bound {n : ℕ} {C : Circuit} {x y : Word n} {w : ℕ}
    (h : wire C x w ≠ wire C y w) : w<n+C.size := by
  by_contra! hn
  have hd (x : Word n) : wire C x w=false := List.getD_eq_default _ _ (by
    change (C.gates.foldl step (List.ofFn x)).length ≤ w
    rw [run_len,List.length_ofFn]
    exact hn)
  exact h ((hd x).trans (hd y).symm)

private inductive Trace (R : ℕ → ℕ → Prop) (N : ℕ → Bool) : ℕ → ℕ → Bool → Prop
  | refl (a : ℕ) : Trace R N a a false
  | cons {a b c : ℕ} {s : Bool} : R a b → Trace R N b c s → Trace R N a c (Bool.xor (N b) s)

private theorem Trace.snoc {R : ℕ→ℕ→Prop} {N : ℕ→Bool} {a b c : ℕ} {s : Bool}
    (h : Trace R N a b s) (e : R b c) : Trace R N a c (Bool.xor s (N c)) := by
  induction h with
  | refl =>
    rw [xor_id_0,←xor_id_1 (N c)]
    exact .cons e (.refl _)
  | cons e' _ ih =>
    rw [xor_assocb]
    exact .cons e' (ih e)

private theorem trace_le {R : ℕ→ℕ→Prop} {N : ℕ→Bool} (hn : ∀ a b, R a b → a<b)
    {a b : ℕ} {s : Bool} (h : Trace R N a b s) : a≤b := by
  induction h with
  | refl => exact le_rfl
  | cons e _ ih => exact (hn _ _ e).le.trans ih

private theorem trace_forget {R : ℕ→ℕ→Prop} {N : ℕ→Bool} {a b : ℕ} {s : Bool}
    (h : Trace R N a b s) : Relation.ReflTransGen R a b := by
  induction h with
  | refl => exact .refl
  | cons e _ ih => exact ih.head e

private theorem Trace.map {R S : ℕ→ℕ→Prop} {N : ℕ→Bool} {a b : ℕ} {s : Bool}
    (h : Trace R N a b s) (he : ∀ a b, R a b → S a b) : Trace S N a b s := by
  induction h with
  | refl => exact .refl _
  | cons e _ ih => exact .cons (he _ _ e) ih

private def Flow {n : ℕ} (C : Circuit) (x y : Word n) (a b : ℕ) :=
  Read n C a b ∧ wire C x b≠wire C y b

private theorem trace_witness {n : ℕ} {C : Circuit} (hC : FanInTwo C) (x y : Word n) :
    ∀ w, wire C x w ≠ wire C y w →
      ∃ (i : Fin n) (s : Bool), x i ≠ y i ∧ Trace (Flow C x y) (neg n C) i.val w s ∧
        wire C x w=Bool.xor (x i) s := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hd
    by_cases hw : w<n
    · refine ⟨⟨w,hw⟩,false,?_,.refl _,?_⟩
      · simpa only [wire_input C x w hw,wire_input C y w hw] using hd
      · rw [wire_input C x w hw,xor_id_1]
    · obtain ⟨a,he,ha,hn⟩ := wire_change hC ⟨Nat.le_of_not_gt hw,wire_bound hd⟩ hd
      obtain ⟨i,s,hi,hs,hh⟩ := ih a he.1 ha
      exact ⟨i,Bool.xor s (neg n C w),hi,hs.snoc ⟨he,hd⟩,by rw [hn,hh,xor_assocb]⟩

private abbrev Path (R : ℕ→ℕ→Prop) := Relation.ReflTransGen R

private theorem path_le {R : ℕ→ℕ→Prop} (h : ∀ i j, R i j → i<j) {i j : ℕ} (p : Path R i j) :
    i≤j := by
  induction p with
  | refl => exact le_rfl
  | tail _ he ih => exact ih.trans (h _ _ he).le

private theorem flag_on_trace_aux {R : ℕ→ℕ→Prop} {N : ℕ→Bool} {a b : ℕ} {s : Bool}
    (hR : ∀ u v, R u v → u<v) (h : Trace R N a b s) (hS : s=true) :
    ∃ j, a<j ∧ Path R j b ∧ N j=true := by
  induction h with
  | refl => contradiction
  | @cons a x b s e tail ih =>
    cases he : N x
    · rw [he,xor_id_0] at hS
      obtain ⟨j,hj,hp,hn⟩ := ih hS
      exact ⟨j,(hR _ _ e).trans hj,hp,hn⟩
    · exact ⟨x,hR _ _ e,trace_forget tail,he⟩

private theorem flag_on_trace {R : ℕ→ℕ→Prop} {N : ℕ→Bool} {a b : ℕ}
    (hR : ∀ u v, R u v → u<v) (h : Trace R N a b true) :
    ∃ j, a<j ∧ Path R j b ∧ N j=true :=
  flag_on_trace_aux hR h rfl

private def ForkAt (R : ℕ→ℕ→Prop) (out a : ℕ) :=
  ∃ b c : ℕ, b≠c ∧ R a b ∧ R a c ∧ Path R b out ∧ Path R c out

private theorem traces_conflict {R : ℕ→ℕ→Prop} {N : ℕ→Bool}
    (hR : ∀ u v, R u v → u<v) {a b : ℕ} {s t : Bool}
    (h₁ : Trace R N a b s) (h₂ : Trace R N a b t) (hne : s≠t) :
    ∃ z w : ℕ, Path R a z ∧ ForkAt R b z ∧ z<w ∧ Path R w b ∧ N w=true := by
  induction h₁ generalizing t with
  | refl u =>
    cases h₂ with
    | refl => exact (hne rfl).elim
    | cons e he => exact ((hR _ _ e).not_ge (trace_le hR he)).elim
  | @cons a x b s e hx ih =>
    cases h₂ with
    | refl => exact ((hR _ _ e).not_ge (trace_le hR hx)).elim
    | @cons _ y _ t f hy =>
      by_cases hxy : x=y
      · subst y
        have hst : s≠t := fun eq => hne (by rw [eq])
        obtain ⟨z,w,hp,hf,hlt,hw,hn⟩ := ih hy hst
        exact ⟨z,w,hp.head e,hf,hlt,hw,hn⟩
      · have some : (Bool.xor (N x) s)=true ∨ (Bool.xor (N y) t)=true := by
          cases e₀ : Bool.xor (N x) s <;> cases e₁ : Bool.xor (N y) t <;> simp_all
        have ex : ∃ w, a<w ∧ Path R w b ∧ N w=true := by
          rcases some with h | h
          · exact flag_on_trace hR (h ▸ (Trace.cons e hx))
          · exact flag_on_trace hR (h ▸ (Trace.cons f hy))
        obtain ⟨w,hlt,hw,hn⟩ := ex
        exact ⟨a,w,.refl,⟨x,y,hxy,e,f,trace_forget hx,trace_forget hy⟩,hlt,hw,hn⟩

private theorem route {n : ℕ} {C : Circuit} {x y : Word n} {a z out : ℕ} {s : Bool}
    (unique : ∀ i j k, i≠z → Read n C i j → Read n C i k →
      Path (Read n C) j out → Path (Read n C) k out → j=k)
    (hz : Path (Read n C) z out) (ha : Path (Read n C) a z) (hb : Trace (Flow C x y) (neg n C) a out s)
    (hc : wire C x a≠wire C y a) : wire C x z≠wire C y z := by
  induction ha using Relation.ReflTransGen.head_induction_on generalizing s with
  | refl => exact hc
  | @head a b he hpath ih =>
    have hR : ∀ i j, Read n C i j→i<j := fun _ _ he => he.1
    cases hb with
    | refl => exact (he.1.not_ge ((path_le hR hpath).trans (path_le hR hz))).elim
    | @cons _ c _ s hf hnext =>
      have hne : a≠z := fun h => he.1.not_ge (h.symm ▸ path_le hR hpath)
      have hp := trace_forget (hnext.map (fun _ _ h => h.1))
      have hbc := unique a b c hne he hf.1 (hpath.trans hz) hp
      subst c
      exact ih hnext hf.2

private theorem count_budget {n : ℕ} {C : Circuit} (hC : FanInTwo C)
    (hout : C.output<n+C.size) (ess : Finset (Fin n))
    (hess : ∀ i∈ess, Path (Read n C) i.val C.output) (hsmall : C.size < ess.card+2)
    {fork w : ℕ} (hf : ForkAt (Read n C) C.output fork)
    (hw : Path (Read n C) w C.output) (hnw : neg n C w=true) :
    (∀ i, ForkAt (Read n C) C.output i → i=fork) ∧
    (∀ i, Path (Read n C) i C.output → neg n C i=true → i=w) := by
  classical
  let o := C.output
  let reach := Path (Read n C)
  let V := (range (o+1)).filter (fun i => reach i o)
  have rlt (a b : ℕ) (h : Read n C a b) : a<b := h.1
  have mV (i : ℕ) : i∈V ↔ reach i o := by
    simp only [V,mem_filter,mem_range]
    exact ⟨fun h => h.2,fun h => ⟨Nat.lt_succ_of_le (path_le rlt h),h⟩⟩
  have hvo : o∈V := (mV o).mpr .refl
  let G := V.filter (fun i => n ≤ i)
  let I := V.filter (fun i => i<n)
  have splitV : V.card = G.card+I.card := by
    symm
    simpa only [G,I,not_le] using card_filter_add_card_filter_not (s:=V) (fun i=>n ≤ i)
  have hG : G.card≤C.size := by
    let f : ↥G → Fin C.size := fun i => ⟨i.val-n,by
      have h := path_le rlt ((mV i.val).mp (mem_filter.mp i.property).1)
      change i.val≤C.output at h
      have hn : n ≤ i.val := (mem_filter.mp i.property).2
      omega⟩
    have hinj : Function.Injective f := by
      intro i j h
      apply Subtype.ext
      have h' : i.val-n=j.val-n := congrArg Fin.val h
      have hi := (mem_filter.mp i.property).2
      have hj := (mem_filter.mp j.property).2
      omega
    simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective f hinj
  have hI : ess.card≤I.card := by
    rw [← card_map (f:=Fin.valEmbedding)]
    apply card_le_card
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
    exact mem_filter.mpr ⟨(mV i.val).mpr (hess i hi),i.isLt⟩
  let parents (i : ℕ) := V.filter (fun j => Read n C i j)
  let children (j : ℕ) := V.filter (fun i => Read n C i j)
  let N := V.filter (fun i => neg n C i=true)
  let B := V.filter (fun i => 2 ≤ (parents i).card)
  have balance : (∑ i∈V, (parents i).card) = ∑ i∈V, (children i).card := by
    simp only [parents,children,card_filter]
    exact sum_comm
  have input_budget : (∑ j∈V, (children j).card) + N.card ≤ 2*G.card := by
    have argCap (j : ℕ) (hj : j∈V) :
        (children j).card+(if neg n C j=true then 1 else 0) ≤ (if n ≤ j then 2 else 0) := by
      have hc : (children j).card ≤ (args n C j).length := by
        apply (card_le_card (t:=(args n C j).toFinset) ?_).trans (List.toFinset_card_le _)
        intro i hi
        exact List.mem_toFinset.mpr (mem_filter.mp hi).2.2
      by_cases hj' : n ≤ j
      · have hd : Internal n C j := ⟨hj', (path_le rlt ((mV j).mp hj)).trans_lt hout⟩
        have hlen := (hC _ (gAt_mem hd)).2
        by_cases ht : isNot (gAt n C j).op=true
        · have hb : (args n C j).length≤1 := by
            rw [args,ite_eq_left hd,ite_eq_left ht,List.length_take]
            exact min_le_left _ _
          simpa only [ite_eq_left hj', neg,ite_eq_left hd,ite_eq_left ht] using
            (Nat.add_le_add_right (hc.trans hb) 1)
        · have hh : (args n C j).length = (gAt n C j).inputs.length := by
            rw [args,ite_eq_left hd,ite_eq_right ht]
          simpa only [ite_eq_left hj',neg,ite_eq_left hd,ite_eq_right ht,add_zero] using
            (hc.trans (hh.symm ▸ hlen))
      · have hn : ¬Internal n C j := fun hh => hj' hh.1
        have hc' : (children j).card=0 := Nat.eq_zero_of_le_zero (by simpa only [args,ite_eq_right hn,List.length_nil] using hc)
        simp [hc',neg,hn,hj']
    have hc : (∑ j∈V, if n ≤ j then (2:ℕ) else 0)=2*G.card := by
      rw [← sum_filter]
      simp [G,Nat.mul_comm]
    rw [← hc,show N.card = ∑ i∈V, if neg n C i=true then 1 else 0 from card_filter _ _,
      ← sum_add_distrib]
    exact sum_le_sum argCap
  have noOut : (parents o).card=0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨hj,hread⟩ := mem_filter.mp hj
    exact hread.1.not_ge (path_le rlt ((mV j).mp hj))
  have hasOut (i : ℕ) (hi : i∈V) (hio : i≠o) : 0 < (parents i).card := by
    obtain ⟨j,hr,hj⟩ := (((mV i).mp hi).cases_head).resolve_left hio
    exact card_pos.mpr ⟨j,mem_filter.mpr ⟨(mV j).mpr hj,hr⟩⟩
  have out_budget : V.card-1+B.card ≤ ∑ j∈V, (parents j).card := by
    have bound (j) (hj : j∈V) :
        (if j=o then 0 else 1)+(if 2≤(parents j).card then 1 else 0) ≤ (parents j).card := by
      by_cases h : j=o
      · subst j; simp [noOut]
      · have hh := hasOut j hj h
        by_cases h' : 2≤(parents j).card
        · rw [ite_eq_right h,ite_eq_left h']
          exact h'
        · rw [ite_eq_right h,ite_eq_right h',add_zero]
          exact hh
    have h := sum_le_sum (s:=V) bound
    rw [sum_add_distrib] at h
    have he : (∑ j∈V, if j=o then (0:ℕ) else 1) = V.card-1 := by
      have hite : (∑ j∈V, if j=o then (0:ℕ) else 1) =
          ∑ j∈V, if j≠o then (1:ℕ) else 0 := by
        exact sum_congr rfl (fun j _ => by by_cases h : j=o <;> simp [h])
      rw [hite,← card_filter]
      have eq : (V.filter (fun j => j≠o)) = V.erase o := by ext j; simp [and_comm]
      rw [eq,card_erase_of_mem hvo]
    rw [he,← card_filter] at h
    exact h
  have memFork {i : ℕ} (h : ForkAt (Read n C) o i) : i∈B := by
    obtain ⟨j,k,hne,he,hf,hj,hk⟩ := h
    have hi : i∈V := (mV i).mpr (hj.head he)
    have hj' : j∈parents i := mem_filter.mpr ⟨(mV j).mpr hj,he⟩
    have hk' : k∈parents i := mem_filter.mpr ⟨(mV k).mpr hk,hf⟩
    have hh : ({j,k} : Finset ℕ) ⊆ parents i := by simp [insert_subset_iff,hj',hk']
    have hcard := card_le_card hh
    rw [card_pair hne] at hcard
    exact mem_filter.mpr ⟨hi,hcard⟩
  have hfB : fork∈B := memFork hf
  have hwN : w∈N := mem_filter.mpr ⟨(mV w).mpr hw,hnw⟩
  have hBp := card_pos.mpr ⟨fork,hfB⟩
  have hNp := card_pos.mpr ⟨w,hwN⟩
  have hVp := card_pos.mpr ⟨o,hvo⟩
  have hEq : (∑ j∈V, (parents j).card) + N.card ≤ 2*G.card := by rw [balance]; exact input_budget
  have htotal := (Nat.add_le_add_right out_budget N.card).trans hEq
  have hb1 : B.card=1 := by omega
  have hn1 : N.card=1 := by omega
  obtain ⟨b,hb⟩ := card_eq_one.mp hb1
  obtain ⟨a,ha⟩ := card_eq_one.mp hn1
  constructor
  · intro i hi
    have h : i∈B := memFork hi
    rw [hb,mem_singleton] at h hfB
    exact h.trans hfB.symm
  · intro i hi hni
    have h : i∈N := mem_filter.mpr ⟨(mV i).mpr hi,hni⟩
    rw [ha,mem_singleton] at h hwN
    exact h.trans hwN.symm

private def patchword {n : ℕ} (x : Word n) (a b c : Fin n) (u v w : Bool) : Word n :=
  Function.update (Function.update (Function.update x a u) b v) c w

private theorem section_read {n : ℕ} (x : Word n) {a b c : Fin n}
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) (u v w : Bool) (j : Fin n) :
    patchword x a b c u v w j = if j=a then u else if j=b then v else if j=c then w else x j := by
  by_cases hj : j=a
  · subst j; simp [patchword,Function.update_of_ne,hab,hac]
  by_cases hk : j=b
  · subst j; simp [patchword,Function.update_of_ne,hab.symm,hbc]
  by_cases hl : j=c
  · subst j; simp [patchword,Function.update_of_ne,hac.symm,hbc.symm]
  · simp [patchword,Function.update_of_ne,hj,hk,hl]

private theorem trace_bit {n : ℕ} {C : Circuit} (hC : FanInTwo C) {x y : Word n} {i : Fin n}
    (only : ∀ j, x j≠y j → j=i) (hi : x i=false) (hw : wire C x C.output≠wire C y C.output) :
    Trace (Read n C) (neg n C) i.val C.output (wire C x C.output) := by
  obtain ⟨j,s,hj,hs,he⟩ := trace_witness hC x y _ hw
  have hj' := only j hj
  subst j
  rw [hi,xor_id_0] at he
  rw [he]
  exact hs.map fun _ _ h => h.1

private theorem finish {n : ℕ} (C : Circuit) (hC : FanInTwo C)
    (ess : Finset (Fin n))
    (he : ∀ i∈ess, ∃ x : Word n, wire C (Function.update x i false) C.output ≠
      wire C (Function.update x i true) C.output) (size : C.size < ess.card+2)
    (a b c : Fin n) (x : Word n) (t : Bool) (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (h100 : wire C (patchword x a b c true false false) C.output=t)
    (h011 : wire C (patchword x a b c false true true) C.output=t)
    (h010 : wire C (patchword x a b c false true false) C.output= !t)
    (h001 : wire C (patchword x a b c false false true) C.output= !t)
    (h110 : wire C (patchword x a b c true true false) C.output= !t)
    (hY : ∃ y : Word n, wire C (Function.update y c false) C.output=t ∧
      wire C (Function.update y c true) C.output= !t) : False := by
  classical
  let S := patchword x a b c
  let F (x : Word n) := wire C x C.output
  let R := Read n C
  let N := neg n C
  let o := C.output
  have step (u v w : Bool) (j : Fin n) :
      S u v w j = if j=a then u else if j=b then v else if j=c then w else x j :=
    section_read x hab hac hbc u v w j
  have bfalse (u v) : S u false v b=false := by rw [step]; simp [hab.symm]
  have cfalse (u v) : S u v false c=false := by rw [step]; simp [hac.symm,hbc.symm]
  have onlyB (u v w w' : Bool) (j : Fin n) (h : S u w v j≠S u w' v j) : j=b := by
    rw [step,step] at h
    by_contra hn
    simp [hn] at h
  have onlyC (u v w w' : Bool) (j : Fin n) (h : S u v w j≠S u v w' j) : j=c := by
    rw [step,step] at h
    by_contra hn
    simp [hn] at h
  have onlyA (u v w w' : Bool) (j : Fin n) (h : S w u v j≠S w' u v j) : j=a := by
    rw [step,step] at h
    by_contra hn
    simp [hn] at h
  have UpB (u v : Bool) : ∀ j, S u false v j=true→S u true v j=true := by
    intro j
    rw [step,step]
    split_ifs <;> simp
  have UpC (u v : Bool) : ∀ j, S u v false j=true→S u v true j=true := by
    intro j
    rw [step,step]
    split_ifs <;> simp
  have C1 : F (S true false false)≠F (S true true false) := by
    change wire C (patchword x a b c true false false) C.output ≠
      wire C (patchword x a b c true true false) C.output
    rw [h100,h110]
    exact (Bool.not_ne_self _).symm
  have C2 : F (S false false true)≠F (S false true true) := by
    change wire C (patchword x a b c false false true) C.output ≠
      wire C (patchword x a b c false true true) C.output
    rw [h001,h011]
    exact Bool.not_ne_self _
  have C3 : F (S false true false)≠F (S false true true) := by
    change wire C (patchword x a b c false true false) C.output ≠
      wire C (patchword x a b c false true true) C.output
    rw [h010,h011]
    exact Bool.not_ne_self _
  have hb₁ := trace_bit hC (onlyB true false false true) (bfalse true false) C1
  have hb₂ := trace_bit hC (onlyB false true false true) (bfalse false true) C2
  rw [h100] at hb₁
  rw [h001] at hb₂
  have hl (i j : ℕ) (h : R i j) : i<j := h.1
  obtain ⟨z,w,hbz,hf,hzw,hw,hnw⟩ :=
    traces_conflict hl hb₁ hb₂ (Bool.not_ne_self t).symm
  have reaches (i : Fin n) (hi : i∈ess) : Path R i.val o := by
    obtain ⟨y,hy⟩ := he i hi
    have only (j : Fin n) (hj : Function.update y i false j≠Function.update y i true j) : j=i := by
      by_contra hn
      exact hj (by simp [Function.update_of_ne hn])
    exact trace_forget (trace_bit hC only (by simp) hy)
  obtain ⟨uniq,oneNeg⟩ := count_budget hC (wire_bound C1) ess reaches size hf hw hnw
  have hZ : Path R z o := by
    obtain ⟨i,j,_,hi,_,hp,_⟩ := hf
    exact hp.head hi
  have hU (i j k : ℕ) (hi : i≠z) (hij : R i j) (hik : R i k)
      (hj : Path R j o) (hk : Path R k o) : j=k := by
    by_contra h
    exact hi (uniq _ ⟨j,k,h,hij,hik,hj,hk⟩)
  have hc₁ := trace_bit hC (onlyC false true false true) (cfalse false true) C3
  rw [h010] at hc₁
  obtain ⟨y,hy₀,hy₁⟩ := hY
  have hCy : F (Function.update y c false) ≠ F (Function.update y c true) := by
    change wire C (Function.update y c false) C.output ≠ wire C (Function.update y c true) C.output
    rw [hy₀,hy₁]
    exact (Bool.not_ne_self _).symm
  have oy (j : Fin n) (hj : Function.update y c false j≠Function.update y c true j) : j=c := by
    by_contra hn
    exact hj (by simp [Function.update_of_ne hn])
  have hc₂ := trace_bit hC oy (by simp) hCy
  rw [hy₀] at hc₂
  obtain ⟨z',w',hcz,hf',_,_,_⟩ := traces_conflict hl hc₁ hc₂ (Bool.not_ne_self t)
  have hcz' : Path R c.val z := uniq _ hf' ▸ hcz
  let J (x : Word n) := wire C x z
  have factor (x y : Word n) (h : ∀ i, x i≠y i→Path R i.val z)
      (hEq : J x=J y) : F x=F y := by
    by_contra hn
    obtain ⟨i,s,hi,ht,_⟩ := trace_witness hC x y o hn
    have hc' : wire C x i.val≠wire C y i.val := by
      rw [wire_input C x i.val i.isLt,wire_input C y i.val i.isLt]
      exact hi
    exact route hU hZ (h i hi) ht hc' hEq
  have mono (x y : Word n) (h : ∀ i, x i=true→y i=true) (hx : J x=true) : J y=true := by
    by_contra hn
    have hne : wire C x z≠wire C y z := fun heq => hn (heq.symm.trans hx)
    obtain ⟨i,s,hi,ht,hs⟩ := trace_witness hC x y z hne
    have hz' : x i=false := by
      cases heq : x i
      · rfl
      · exact (hi (heq.trans (h i heq).symm)).elim
    change wire C x z=true at hx
    rw [hx,hz',xor_id_0] at hs
    rw [← hs] at ht
    obtain ⟨p,_,hp,hn⟩ := flag_on_trace hl (ht.map (fun _ _ h => h.1))
    have heq := oneNeg p (hp.trans hZ) hn
    exact hzw.not_ge (heq ▸ path_le hl hp)
  have restrictB (u v w w' : Bool) (h : J (S u w v)=J (S u w' v)) :
      F (S u w v)=F (S u w' v) := factor _ _ (fun i hi => (onlyB u v w w' i hi).symm ▸ hbz) h
  have restrictC (u v w w' : Bool) (h : J (S u v w)=J (S u v w')) :
      F (S u v w)=F (S u v w') := factor _ _ (fun i hi => (onlyC u v w w' i hi).symm ▸ hcz') h
  have falls {x y : Word n} (hu : ∀ i, x i=true→y i=true) (h : J x≠J y) : J x=false := by
    cases hx : J x
    · rfl
    · exact (h (hx.trans (mono x y hu hx).symm)).elim
  have J100 : J (S true false false)=false := falls (UpB true false)
    (fun h => C1 (restrictB true false false true h))
  have J001 : J (S false false true)=false := falls (UpB false true)
    (fun h => C2 (restrictB false true false true h))
  have J010 : J (S false true false)=false := falls (UpC false true)
    (fun h => C3 (restrictC false true false true h))
  by_cases ha : Path R a.val z
  · have hDiff (i : Fin n) (h : S true false false i≠S false false true i) : Path R i.val z := by
      by_cases hk : i=a
      · subst i; exact ha
      by_cases hq : i=c
      · subst i; exact hcz'
      rw [step,step] at h
      exact (h (by simp [hk,hq])).elim
    have heq := factor _ _ hDiff (J100.trans J001.symm)
    change wire C (patchword x a b c true false false) C.output =
      wire C (patchword x a b c false false true) C.output at heq
    rw [h100,h001] at heq
    exact Bool.not_ne_self t heq.symm
  · have invariant (u v w w' : Bool) : J (S w u v)=J (S w' u v) := by
      by_contra hn
      obtain ⟨j,s,hj,hs,_⟩ := trace_witness hC (S w u v) (S w' u v) z hn
      have h := onlyA u v w w' j hj
      subst j
      exact ha (trace_forget (hs.map (fun _ _ h => h.1)))
    have J110 : J (S true true false)=false :=
      (invariant true false true false).trans J010
    exact C1 (restrictB true false false true (J100.trans J110.symm))

end PEqualNP.Outside.L_lib_30714_aux

theorem PEqualNP.Outside.L_lib_30714 :
    ¬ (∃ (n : Nat) (C : PEqualNP.CircuitLowerBounds.Circuit),
  PEqualNP.MetaComplexity.FanInTwo C ∧
  let W := Fin n → Bool
  let f := fun (x : W) => C.eval (List.ofFn x)
  let essential := (Finset.univ : Finset (Fin n)).filter (fun j =>
    ∃ x : W, f (Function.update x j false) ≠ f (Function.update x j true))
  ∃ (a b c : Fin n) (x : W) (t : Bool), a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    let atBits := fun (u v w : Bool) =>
      f (Function.update (Function.update (Function.update x a u) b v) c w)
    atBits true false false = t ∧ atBits false true true = t ∧
    atBits false true false = !t ∧ atBits false false true = !t ∧
    atBits true true false = !t ∧
    (∃ y : W, f (Function.update y c false) = t ∧ f (Function.update y c true) = !t) ∧
    C.size < essential.card + 2) := by
  open Finset PEqualNP.Outside.L_lib_30714_aux in
  rintro ⟨n,C,hC,a,b,c,x,t,hab,hac,hbc,h₁,h₂,h₃,h₄,h₅,hy,hsize⟩
  refine finish C hC _ ?_ hsize a b c x t hab hac hbc h₁ h₂ h₃ h₄ h₅ hy
  intro i hi
  exact (mem_filter.mp hi).2
