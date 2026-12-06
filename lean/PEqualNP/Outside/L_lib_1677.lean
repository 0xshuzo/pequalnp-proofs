import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1677_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

private abbrev Table (k : ℕ) := Fin k→Bool

private def raw (k t : ℕ) (a : Fin k) : List Bool :=
  List.ofFn (fun j : Fin t => a.val.testBit j.val) ++ [false,true]

private def evalGate (s : List Bool) (g : Gate) :=
  s++[g.op.eval (g.inputs.map (fun i => s.getD i false))]

private def vals (G : List Gate) (s : List Bool) := G.foldl evalGate s

private theorem raw_len {k t : ℕ} (a : Fin k) : (raw k t a).length=t+2 := by simp [raw]

private theorem val_len (s : List Bool) (G : List Gate) : (vals G s).length=s.length+G.length := by
  induction G generalizing s with
  | nil => simp [vals]
  | cons g G ih => simp only [vals,List.foldl_cons]; rw [show List.foldl evalGate (evalGate s g) G=vals G (evalGate s g) by rfl,ih]
                   simp [evalGate,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem vals_app (s : List Bool) (G H : List Gate) :
    vals (G++H) s=vals H (vals G s) := by simp [vals,List.foldl_append]

private theorem prefix_vals (s : List Bool) (G H : List Gate) : vals G s <+: vals (G++H) s := by
  rw [vals_app]
  have all (H : List Gate) (w : List Bool) : w <+: vals H w := by
    induction H generalizing w with
    | nil => exact List.prefix_rfl
    | cons g H ih =>
      have he : w <+: evalGate w g := ⟨[_],rfl⟩
      exact he.trans (ih (evalGate w g))
  exact all H (vals G s)

private def good (n : ℕ) (G : List Gate) :=
  FanInTwo (⟨G,0⟩ : Circuit) ∧ ReadsBack n (⟨G,0⟩ : Circuit)

private def extend (n : ℕ) (G H : List Gate) (s : ℕ) :=
  ∃ E : List Gate,H=G++E ∧ good (n+G.length) E ∧ E.length ≤ s

private theorem good_append {n : ℕ} {G H : List Gate} (hG : good n G) (hH : good (n+G.length) H) :
    good n (G++H) := by
  obtain ⟨hb,hr⟩ := hG
  obtain ⟨hb',hr'⟩ := hH
  constructor
  · intro g hg
    exact (List.mem_append.mp hg).elim (hb g) (hb' g)
  · intro j hj i hi
    change j < (G++H).length at hj
    change i∈((G++H).getD j ⟨.or,[]⟩).inputs at hi
    by_cases h : j < G.length
    · rw [List.getD_append _ _ _ _ h] at hi
      exact hr j h i hi
    · rw [List.getD_append_right _ _ _ _ (by omega)] at hi
      simp only [List.length_append] at hj
      have hJ := hr' (j-G.length) (by change j-G.length < H.length; omega) i hi
      omega

private theorem extend_zero (n : ℕ) (G : List Gate) : extend n G G 0 :=
  ⟨[],by simp,by simp [good,FanInTwo,ReadsBack],le_rfl⟩

private theorem extend_trans {n a b : ℕ} {G H J : List Gate}
    (h : extend n G H a) (h' : extend n H J b) : extend n G J (a+b) := by
  obtain ⟨E,rfl,he,ha⟩ := h
  obtain ⟨F,rfl,hf,hb⟩ := h'
  have hG : good (n+G.length+E.length) F := by simpa [Nat.add_assoc] using hf
  exact ⟨E++F,by rw [List.append_assoc],good_append he hG,by simpa using Nat.add_le_add ha hb⟩

private theorem extend_cost {n a b : ℕ} {G H : List Gate} (h : extend n G H a) (hb : a≤b) :
    extend n G H b := by obtain ⟨E,hE,hD,hL⟩ := h; exact ⟨E,hE,hD,hL.trans hb⟩

private def Has {k : ℕ} (t : ℕ) (G : List Gate) (f : Table k) :=
  ∃ i < t+2+G.length, ∀ a, (vals G (raw k t a)).getD i false=f a

private theorem moved {k t s : ℕ} {G H : List Gate} {f : Table k}
    (h : extend (t+2) G H s) (hf : Has t G f) : Has t H f := by
  obtain ⟨E,rfl,he,hL⟩ := h
  obtain ⟨i,hi,hs⟩ := hf
  refine ⟨i,by simp only [List.length_append]; omega,fun a => ?_⟩
  obtain ⟨B,hB⟩ := prefix_vals (raw k t a) G E
  rw [←hB,List.getD_append _ _ _ _ (by rw [val_len,raw_len]; exact hi),hs]

private theorem has_input (k t : ℕ) (j : Fin t) :
    Has t [] (fun a : Fin k => a.val.testBit j.val) := by
  refine ⟨j.val,by simp; have := j.isLt; omega,fun a => ?_⟩
  simp only [vals,List.foldl_nil,raw]
  rw [List.getD_append _ _ _ _ (by simpa using j.isLt)]
  simp [List.getD_eq_getElem?_getD,j.isLt]

private theorem has_const (k t : ℕ) (b : Bool) : Has t [] (fun _ : Fin k => b) := by
  refine ⟨t+b.toNat,by cases b <;> simp <;> omega,fun a => ?_⟩
  unfold vals raw
  rw [List.foldl_nil,List.getD_append_right _ _ _ _ (by simp)]
  have he : t+b.toNat-(List.ofFn (fun j : Fin t => a.val.testBit j.val)).length=b.toNat := by simp
  rw [he]
  cases b <;> rfl

private theorem has_existing {k t : ℕ} (G : List Gate) {f : Table k} (hf : Has t [] f) : Has t G f := by
  obtain ⟨i,hi,hs⟩ := hf
  change i < t+2 at hi
  refine ⟨i,by omega,fun a => ?_⟩
  have hP := prefix_vals (raw k t a) [] G
  change raw k t a <+: vals G (raw k t a) at hP
  obtain ⟨B,hB⟩ := hP
  rw [←hB,List.getD_append _ _ _ _ (by rw [raw_len]; exact hi)]
  exact hs a

private theorem select_taps {k t : ℕ} {G : List Gate} (fs : List (Table k)) (h : ∀ f∈fs,Has t G f) :
    ∃ is : List ℕ,is.length=fs.length ∧ (∀ i∈is,i < t+2+G.length) ∧
      ∀ a,is.map (fun i => (vals G (raw k t a)).getD i false)=fs.map (fun f => f a) := by
  induction fs with
  | nil => exact ⟨[],rfl,by simp,fun _ => rfl⟩
  | cons f fs ih =>
    obtain ⟨j,hj,hJ⟩ := h f (List.mem_cons_self ..)
    obtain ⟨l,hl,ha,hS⟩ := ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
    refine ⟨j::l,by simp [hl],?_,fun a => by simp only [List.map_cons,hJ,hS]⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact hj
    · exact ha _ hi

private theorem one_gate {k t : ℕ} (G : List Gate) (o : GateOp)
    (ho : o=.and ∨ o=.or ∨ o=.not) (fs : List (Table k)) (hf : fs.length≤2)
    (hF : ∀ f∈fs,Has t G f) :
    ∃ H,extend (t+2) G H 1 ∧ Has t H (fun a => o.eval (fs.map (fun f => f a))) := by
  obtain ⟨is,hi,hs,hV⟩ := select_taps fs hF
  let g : Gate := ⟨o,is⟩
  have hG : good (t+2+G.length) [g] := by
    constructor
    · intro h hh
      have he := List.mem_singleton.mp hh
      subst h
      exact ⟨by rcases ho with rfl|rfl|rfl <;> simp [g],by simpa [g,hi] using hf⟩
    · intro j hj i hI
      have he : j=0 := by change j<1 at hj; omega
      subst j
      exact hs i hI
  refine ⟨G++[g],⟨[g],rfl,hG,le_rfl⟩,⟨t+2+G.length,by simp,fun a => ?_⟩⟩
  rw [vals_app]
  change (evalGate (vals G (raw k t a)) g).getD _ false=_
  unfold evalGate
  rw [List.getD_append_right _ _ _ _ (by rw [val_len,raw_len])]
  have he : t+2+G.length-(vals G (raw k t a)).length=0 := by rw [val_len,raw_len,Nat.sub_self]
  rw [he]
  exact congrArg o.eval (hV a)

private def sameOutput {k : ℕ} (f g : Table k) : Prop := ∀ a,f a=g a

private theorem same_tap {k t : ℕ} {G : List Gate} {f g : Table k} (hf : Has t G f) (h : sameOutput f g) :
    Has t G g := funext h ▸ hf

private theorem and_tap {k t : ℕ} {G : List Gate} {f g : Table k} (hf : Has t G f) (hg : Has t G g) :
    ∃ H,extend (t+2) G H 1 ∧ Has t H (fun a => f a && g a) := by
  simpa [GateOp.eval] using one_gate G .and (Or.inl rfl) [f,g] (by simp)
    (by intro f h; simp at h; rcases h with rfl|rfl <;> assumption)

private theorem or_tap {k t : ℕ} {G : List Gate} {f g : Table k} (hf : Has t G f) (hg : Has t G g) :
    ∃ H,extend (t+2) G H 1 ∧ Has t H (fun a => f a || g a) := by
  simpa [GateOp.eval] using one_gate G .or (Or.inr (Or.inl rfl)) [f,g] (by simp)
    (by intro f h; simp at h; rcases h with rfl|rfl <;> assumption)

private theorem not_tap {k t : ℕ} {G : List Gate} {f : Table k} (hf : Has t G f) :
    ∃ H,extend (t+2) G H 1 ∧ Has t H (fun a => !(f a)) := by
  simpa [GateOp.eval] using one_gate G .not (Or.inr (Or.inr rfl)) [f] (by simp) (by simpa)

private theorem batch {α : Type} {k t : ℕ} (xs : Finset α) (F : α→Table k) (a : α→ℕ)
    (G : List Gate) (h : ∀ i∈xs,∀ H u, extend (t+2) G H u →
      ∃ J,extend (t+2) H J (a i) ∧ Has t J (F i)) :
    ∃ H,extend (t+2) G H (∑ i∈xs,a i) ∧ ∀ i∈xs, Has t H (F i) := by
  classical
  induction xs using Finset.induction_on with
  | empty => exact ⟨G,by simpa using extend_zero (t+2) G,by simp⟩
  | insert i xs hi ih =>
    obtain ⟨H,hH,hT⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    obtain ⟨J,hJ,hF⟩ := h i (Finset.mem_insert_self _ _) H _ hH
    refine ⟨J,by simpa only [Finset.sum_insert hi,Nat.add_comm] using extend_trans hH hJ,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hF
    · exact moved hJ (hT _ hj)

private noncomputable def sumOr {α : Type} {k : ℕ} (xs : Finset α) (F : α→Table k) : Table k :=
  fun x => decide (∃ i∈xs,F i x=true)

private theorem add_or {α : Type} {k t : ℕ} (xs : Finset α) (F : α→Table k) (G : List Gate)
    (h : ∀ i∈xs,Has t G (F i)) (h0 : Has t G (fun (_ : Fin k) => false)) :
    ∃ H,extend (t+2) G H xs.card ∧ Has t H (sumOr xs F) := by
  classical
  induction xs using Finset.induction_on with
  | empty =>
    exact ⟨G,by simpa using extend_zero (t+2) G,same_tap h0 (by intro; simp [sumOr])⟩
  | insert i xs hi ih =>
    obtain ⟨H,hH,hO⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    obtain ⟨J,hJ,hF⟩ := or_tap (moved hH (h i (Finset.mem_insert_self _ _))) hO
    refine ⟨J,by simpa only [Finset.card_insert_of_notMem hi] using extend_trans hH hJ,same_tap hF (fun x => ?_)⟩
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true,sumOr,decide_eq_true_eq,Finset.mem_insert]
    aesop

private theorem add_patterns {α : Type} {k t : ℕ} (xs : Finset α) (F : α→Table k) (G : List Gate)
    (h : ∀ i∈xs,Has t G (F i)) (h0 : Has t G (fun (_ : Fin k) => false)) :
    ∃ H,extend (t+2) G H (2^xs.card-1) ∧ ∀ S⊆xs,Has t H (sumOr S F) := by
  classical
  induction xs using Finset.induction_on with
  | empty =>
    refine ⟨G,by simpa using extend_zero (t+2) G,fun S h => ?_⟩
    have he : S=∅ := Finset.subset_empty.mp h
    subst S
    exact same_tap h0 (by intro; simp [sumOr])
  | insert i xs hi ih =>
    obtain ⟨H,hH,hS⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    let U := xs.powerset
    let P (S : Finset α) := sumOr (insert i S) F
    have hu (S : Finset α) (hU : S∈U) (J : List Gate) (s : ℕ) (hJ : extend (t+2) H J s) :
        ∃ L,extend (t+2) J L 1 ∧ Has t L (P S) := by
      obtain ⟨L,hL,hF⟩ := or_tap (moved (extend_trans hH hJ) (h i (Finset.mem_insert_self _ _)))
        (moved hJ (hS _ (Finset.mem_powerset.mp hU)))
      refine ⟨L,hL,same_tap hF (fun x => ?_)⟩
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true,P,sumOr,decide_eq_true_eq,Finset.mem_insert]
      aesop
    obtain ⟨J,hJ,hU⟩ := batch U P (fun _ => 1) H hu
    refine ⟨J,?_ ,fun S h' => ?_⟩
    · have he : (∑ _a∈U,(1:ℕ))=2^xs.card := by simp [U]
      rw [he] at hJ
      refine extend_cost (extend_trans hH hJ) ?_
      rw [Finset.card_insert_of_notMem hi,pow_succ]
      have hh : 0 < 2^xs.card := by positivity
      omega
    · by_cases hm : i∈S
      · have hE : S.erase i ∈ U := Finset.mem_powerset.mpr (fun a ha =>
          (Finset.mem_insert.mp (h' (Finset.mem_erase.mp ha).2)).resolve_left (Finset.mem_erase.mp ha).1)
        have he := hU (S.erase i) hE
        simpa only [P,Finset.insert_erase hm] using he
      · exact moved hJ (hS _ (fun a ha => (Finset.mem_insert.mp (h' ha)).resolve_left (fun e => hm (e ▸ ha))))

private noncomputable def minterm {k : ℕ} (bs : ℕ→Table k) {a : ℕ} (f : Fin a→Bool) : Table k :=
  fun x => decide (∀ i : Fin a,bs i.val x=f i)

private theorem selector_family {k t : ℕ} (bs : ℕ→Table k) (a : ℕ) (G : List Gate)
    (hB : ∀ j < a,Has t G (bs j) ∧ Has t G (fun p => !(bs j p)))
    (hT : Has t G (fun (_ : Fin k) => true)) :
    ∃ H,extend (t+2) G H (2*(2^a-1)) ∧ ∀ f : Fin a→Bool,Has t H (minterm bs f) := by
  classical
  induction a with
  | zero =>
    refine ⟨G,by simpa using extend_zero (t+2) G,fun f => ?_⟩
    exact same_tap hT (fun x => by simp [minterm])
  | succ a ih =>
    obtain ⟨H,hH,hF⟩ := ih (fun j hj => hB j (hj.trans (Nat.lt_succ_self _)))
    let S : Finset (Fin (a+1)→Bool) := Finset.univ
    let F := fun f : Fin (a+1)→Bool => minterm bs f
    have grow (f : Fin (a+1)→Bool) (_ : f∈S) (J : List Gate) (c : ℕ) (hJ : extend (t+2) H J c) :
        ∃ L,extend (t+2) J L 1 ∧ Has t L (F f) := by
      let b := f (Fin.last a)
      let fs : Fin a→Bool := fun j => f j.castSucc
      have hf : Has t J (minterm bs fs) := moved hJ (hF fs)
      have hb : Has t J (fun p => if b then bs a p else !(bs a p)) := by
        have h := hB a (Nat.lt_succ_self a)
        cases he : b
        · simpa [he] using moved (extend_trans hH hJ) h.2
        · simpa [he] using moved (extend_trans hH hJ) h.1
      obtain ⟨L,hL,hP⟩ := and_tap hf hb
      refine ⟨L,hL,same_tap hP (fun x => ?_)⟩
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true,F,minterm,decide_eq_true_eq]
      have hb' : (if b then bs a x else !(bs a x))=true ↔ bs a x=b := by cases b <;> cases bs a x <;> decide
      rw [hb']
      refine ⟨fun ⟨hl,hr⟩ j => Fin.lastCases hr (fun i => hl i) j,fun h => ⟨fun i => h i.castSucc,h (Fin.last a)⟩⟩
    obtain ⟨J,hJ,hS⟩ := batch S F (fun _ => 1) H grow
    have hs : (∑ _j∈S,(1:ℕ))=2^(a+1) := by simp [S]
    rw [hs] at hJ
    refine ⟨J,extend_cost (extend_trans hH hJ) ?_,fun f => hS f (Finset.mem_univ _)⟩
    have hn : 0 < 2^a := by positivity
    rw [pow_succ] at *
    omega

private theorem bits_inj {a u v : ℕ} (hu : u < 2^a) (hv : v < 2^a)
    (h : ∀ j : Fin a,u.testBit j.val=v.testBit j.val) : u=v := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j<a
  · exact h ⟨j,hj⟩
  · have hP : 2^a≤2^j := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_eq_false_of_lt (hu.trans_le hP),Nat.testBit_eq_false_of_lt (hv.trans_le hP)]

private theorem residue_bit {u j x : ℕ} (hj : j<u) :
    (x%2^u).testBit j=x.testBit j := by
  rw [Nat.testBit_mod_two_pow]
  simp [hj]

private theorem quotient_bit (u j x : ℕ) :
    (x/2^u).testBit j=x.testBit (u+j) := by
  rw [←Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight]

private theorem interval_block {B w : ℕ} (V : Finset (Fin B)) (g : ℕ)
    (h : ∀ x∈V,x.val/w=g) (hw : 0 < w) : V.card≤w := by
  let J (x : Fin B) := x.val % w
  have hm (x : Fin B) : J x<w := Nat.mod_lt _ hw
  have hi : Set.InjOn J (V:Set (Fin B)) := by
    intro a ha b hb he
    have h₁ := Nat.mod_add_div a.val w
    have h₂ := Nat.mod_add_div b.val w
    change a.val % w = b.val % w at he
    rw [h a ha,he] at h₁
    rw [h b hb] at h₂
    exact Fin.ext (h₁.symm.trans h₂)
  have hS : V.image J⊆Finset.range w := by
    intro j hj
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (hm a)
  have hC := Finset.card_le_card hS
  rwa [Finset.card_image_of_injOn hi,Finset.card_range] at hC

private theorem group_or {k t α β : ℕ}
    (Q : Fin k→Fin α) (R : Fin k→Fin β) (H : Finset (Fin α)) (D : Finset (Fin β))
    (f : Fin α→Fin β→Bool) (G : List Gate)
    (hQ : ∀ a∈H,Has t G (fun p => decide (Q p=a)))
    (hR : ∀ b∈D,Has t G (fun p => decide (R p=b)))
    (h0 : Has t G (fun (_ : Fin k) => false)) :
    ∃ J,extend (t+2) G J (H.card+3*2^D.card) ∧
      Has t J (fun p => decide (Q p∈H ∧ R p∈D ∧ f (Q p) (R p)=true)) := by
  classical
  let P := D.powerset
  let part (a : Fin α) := D.filter (fun b => f a b)
  let pre (a : Fin α) : Table k := fun p => decide (Q p=a)
  let suf (b : Fin β) : Table k := fun p => decide (R p=b)
  let classOf (S : Finset (Fin β)) := H.filter (fun a => part a=S)
  let HF (S : Finset (Fin β)) := sumOr (classOf S) pre
  let LF (S : Finset (Fin β)) := sumOr S suf
  obtain ⟨A,hA,hLow⟩ := add_patterns D suf G hR h0
  have hHi (S : Finset (Fin β)) (_ : S∈P) (J : List Gate) (z : ℕ)
      (hJ : extend (t+2) A J z) :
      ∃ L,extend (t+2) J L (classOf S).card ∧ Has t L (HF S) := by
    exact add_or (classOf S) pre J
      (fun a ha => moved (extend_trans hA hJ) (hQ a (Finset.mem_filter.mp ha).1))
      (moved (extend_trans hA hJ) h0)
  obtain ⟨B,hB,hBT⟩ := batch P HF (fun S => (classOf S).card) A hHi
  have he : (∑ S∈P,(classOf S).card)=H.card :=
    (Finset.card_eq_sum_card_fiberwise (f:=part) (s:=H) (t:=P)
      (fun a _ => Finset.mem_powerset.mpr (Finset.filter_subset _ D))).symm
  rw [he] at hB
  let RF (S : Finset (Fin β)) : Table k := fun p => HF S p && LF S p
  have hPair (S : Finset (Fin β)) (hS : S∈P) (J : List Gate) (z : ℕ)
      (hJ : extend (t+2) B J z) :
      ∃ L,extend (t+2) J L 1 ∧ Has t L (RF S) :=
    and_tap (moved hJ (hBT _ hS)) (moved (extend_trans hB hJ) (hLow _ (Finset.mem_powerset.mp hS)))
  obtain ⟨C,hC,hOut⟩ := batch P RF (fun _ => 1) B hPair
  have hP : (∑ _S∈P,(1:ℕ))=2^D.card := by simp [P]
  rw [hP] at hC
  obtain ⟨J,hJ,hF⟩ := add_or P RF C hOut (moved (extend_trans (extend_trans hA hB) hC) h0)
  have hPcard : P.card=2^D.card := Finset.card_powerset _
  rw [hPcard] at hJ
  refine ⟨J,extend_cost (extend_trans (extend_trans (extend_trans hA hB) hC) hJ) (by omega),
    same_tap hF (fun x => ?_)⟩
  apply Bool.eq_iff_iff.mpr
  simp only [sumOr,decide_eq_true_eq,RF,Bool.and_eq_true,HF,LF,pre,suf,classOf,
    Finset.mem_filter,exists_eq_left,exists_eq_right]
  constructor
  · rintro ⟨S,_,⟨a,⟨hx,he⟩,ha⟩,b,hy,hb⟩
    subst a b
    have hY : R x∈part (Q x) := he.symm ▸ hy
    have hn := Finset.mem_filter.mp hY
    exact ⟨hx,hn.1,hn.2⟩
  · rintro ⟨hx,hy,hz⟩
    refine ⟨part (Q x),Finset.mem_powerset.mpr (Finset.filter_subset _ _),⟨Q x,⟨hx,rfl⟩,rfl⟩,
      R x,Finset.mem_filter.mpr ⟨hy,hz⟩,rfl⟩

private theorem groups_cover {β w : ℕ} (hw : 0 < w) (i : Fin β) : i.val/w < (β+w-1)/w := by
  have he : (i.val/w+1)*w≤β+w-1 := by
    have hh := Nat.div_mul_le_self i.val w
    rw [Nat.add_mul,one_mul]
    omega
  exact (Nat.le_div_iff_mul_le hw).mpr he

private theorem lupanov {k t α β w : ℕ}
    (hw : 0 < w) (Q : Fin k→Fin α) (R : Fin k→Fin β) (H : Finset (Fin α))
    (f : Fin α→Fin β→Bool) (G : List Gate)
    (hQ : ∀ a∈H,Has t G (fun p => decide (Q p=a)))
    (hR : ∀ b,Has t G (fun p => decide (R p=b)))
    (h0 : Has t G (fun (_ : Fin k) => false)) :
    ∃ J,extend (t+2) G J (((β+w-1)/w)*(H.card+3*2^w+1)) ∧
      Has t J (fun p => decide (Q p∈H ∧ f (Q p) (R p)=true)) := by
  classical
  let g := (β+w-1)/w
  let U : Finset (Fin g) := Finset.univ
  let D (i : Fin g) := (Finset.univ : Finset (Fin β)).filter (fun b => b.val/w=i.val)
  let A (i : Fin g) : Table k := fun p => decide (Q p∈H ∧ R p∈D i ∧ f (Q p) (R p)=true)
  have hh (i : Fin g) (_ : i∈U) (B : List Gate) (s : ℕ) (hB : extend (t+2) G B s) :
      ∃ J,extend (t+2) B J (H.card+3*2^w) ∧ Has t J (A i) := by
    obtain ⟨J,hJ,hA⟩ := group_or Q R H (D i) f B (fun a ha => moved hB (hQ a ha))
      (fun b _ => moved hB (hR b)) (moved hB h0)
    have hC : (D i).card≤w := interval_block (D i) i.val (fun b hb => (Finset.mem_filter.mp hb).2) hw
    have hp := Nat.pow_le_pow_right (show 0 < (2 : ℕ) by omega) hC
    exact ⟨J,extend_cost hJ (by omega),hA⟩
  obtain ⟨J,hJ,hC⟩ := batch U A (fun _ => H.card+3*2^w) G hh
  obtain ⟨B,hB,hF⟩ := add_or U A J hC (moved hJ h0)
  refine ⟨B,extend_cost (extend_trans hJ hB) ?_,same_tap hF (fun p => ?_)⟩
  · simp only [U,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
    change g*(H.card+3*2^w)+g≤g*(H.card+3*2^w+1)
    rw [Nat.mul_add g _ 1,Nat.mul_one]
  · apply Bool.eq_iff_iff.mpr
    simp only [sumOr,A,decide_eq_true_eq,Finset.mem_univ,true_and]
    refine ⟨fun ⟨_,_,h,_,he⟩ => ⟨h,he⟩,fun ⟨h,he⟩ => ?_⟩
    let i : Fin g := ⟨(R p).val/w,groups_cover hw (R p)⟩
    exact ⟨i,Finset.mem_univ _,h,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,he⟩

private def ceilQ (n q : ℕ) := (n+q-1)/q

private theorem ceiling_iff {n q i : ℕ} (h : 0 < q) :
    i < ceilQ n q ↔ i*q < n := by
  unfold ceilQ
  rw [←Nat.succ_le_iff,Nat.le_div_iff_mul_le h,Nat.succ_mul]
  omega

private noncomputable def lo {k : ℕ} (u : ℕ) (p : Fin k) : Fin (2^u) :=
  ⟨p.val % 2^u,Nat.mod_lt _ (by positivity)⟩

private noncomputable def hi {k t : ℕ} (hk : k ≤ 2^t) (u : ℕ) (hu : u≤t) (p : Fin k) : Fin (2^(t-u)) :=
  ⟨p.val/2^u,(Nat.div_lt_iff_lt_mul (by positivity)).mpr (by
    have hr : 2^(t-u)*2^u=2^t := by rw [←pow_add,Nat.sub_add_cancel hu]
    rw [hr]
    exact p.isLt.trans_le hk)⟩

private theorem hi_lo {k t u : ℕ} (hk : k ≤ 2^t) (hu : u≤t) (p : Fin k) :
    (hi hk u hu p).val*2^u+(lo u p).val=p.val := by
  have h := Nat.mod_add_div p.val (2^u)
  simpa [hi,lo,mul_comm,add_comm] using h

private theorem clip_lookup {k t : ℕ} (hk : k ≤ 2^t) (u w p : ℕ) (hu : u≤t) (hw : 0 < w)
    (G : List Gate) (f : Table k) :
    ∃ J,extend (t+2) G J
       (t+2*2^u+2*2^(t-u)+ceilQ (2^u) w*(ceilQ p (2^u)+3*2^w+1)) ∧
       Has t J (fun a => if a.val<p then f a else false) := by
  classical
  have hF : Has t G (fun (_ : Fin k) => false) := has_existing G (has_const k t false)
  have hT : Has t G (fun (_ : Fin k) => true) := has_existing G (has_const k t true)
  let bits (j : ℕ) : Table k := fun a => a.val.testBit j
  have hbase (j : ℕ) (hj : j < t) : Has t G (bits j) := has_existing G (has_input k t ⟨j,hj⟩)
  have hFlip (j : ℕ) (hj : j∈Finset.range t) (H : List Gate) (r : ℕ) (hh : extend (t+2) G H r) :
      ∃ J,extend (t+2) H J 1 ∧ Has t J (fun a => !(bits j a)) := not_tap (moved hh (hbase j (Finset.mem_range.mp hj)))
  obtain ⟨B,hB,hNeg⟩ := batch (Finset.range t) (fun j a => !(bits j a)) (fun _ => 1) G hFlip
  have hS : (∑ _j∈Finset.range t,(1:ℕ))=t := by simp
  rw [hS] at hB
  have hBoth (j : ℕ) (hj : j < t) : Has t B (bits j) ∧ Has t B (fun a => !(bits j a)) :=
    ⟨moved hB (hbase j hj),hNeg j (Finset.mem_range.mpr hj)⟩
  obtain ⟨L,hL,hLo⟩ := selector_family bits u B (fun j hj => hBoth j (hj.trans_le hu)) (moved hB hT)
  let higher (j : ℕ) := bits (u+j)
  obtain ⟨M,hM,hHi⟩ := selector_family higher (t-u) L
    (fun j hj => ⟨moved hL ((hBoth (u+j) (by omega)).1),moved hL ((hBoth (u+j) (by omega)).2)⟩)
    (moved (extend_trans hB hL) hT)
  let R := lo (k:=k) u
  let Q := hi hk u hu
  have hLR (b : Fin (2^u)) : Has t M (fun a => decide (R a=b)) := by
    apply same_tap (moved hM (hLo (fun j => b.val.testBit j.val)))
    intro a
    apply Bool.eq_iff_iff.mpr
    simp only [minterm,decide_eq_true_eq]
    constructor
    · intro h
      apply Fin.ext
      apply bits_inj (R a).isLt b.isLt
      exact fun j => (residue_bit j.isLt).trans (h j)
    · intro h j
      have h' := congrArg (fun a : Fin (2^u) => a.val.testBit j.val) h
      exact (residue_bit j.isLt).symm.trans h'
  have hHQ (b : Fin (2^(t-u))) : Has t M (fun a => decide (Q a=b)) := by
    apply same_tap (hHi (fun j => b.val.testBit j.val))
    intro a
    apply Bool.eq_iff_iff.mpr
    simp only [minterm,decide_eq_true_eq]
    constructor
    · intro h
      apply Fin.ext
      apply bits_inj (Q a).isLt b.isLt
      exact fun j => (quotient_bit u j.val a.val).trans (h j)
    · intro h j
      have h' := congrArg (fun a : Fin (2^(t-u)) => a.val.testBit j.val) h
      exact (quotient_bit u j.val a.val).symm.trans h'
  let H := (Finset.univ : Finset (Fin (2^(t-u)))).filter (fun i => i.val < ceilQ p (2^u))
  let F (a : Fin (2^(t-u))) (b : Fin (2^u)) :=
    if e : a.val*2^u+b.val<k ∧ a.val*2^u+b.val<p then f ⟨_,e.1⟩ else false
  obtain ⟨J,hJ,hOut⟩ := lupanov hw Q R H F M (fun a _ => hHQ a) hLR
    (moved (extend_trans (extend_trans hB hL) hM) hF)
  have hH : H.card≤ceilQ p (2^u) := by
    have hT : H.image Fin.val⊆Finset.range (ceilQ p (2^u)) :=
      fun z hz => by obtain ⟨a,h,rfl⟩ := Finset.mem_image.mp hz; exact Finset.mem_range.mpr ((Finset.mem_filter.mp h).2)
    have h := Finset.card_le_card hT
    rwa [Finset.card_image_of_injective _ Fin.val_injective,Finset.card_range] at h
  have hUsed : extend (t+2) G J (t+2*(2^u-1)+2*(2^(t-u)-1)+ceilQ (2^u) w*(H.card+3*2^w+1)) :=
    extend_trans (extend_trans (extend_trans hB hL) hM) hJ
  refine ⟨J,extend_cost hUsed ?_,
    same_tap hOut (fun a => ?_)⟩
  · have he := Nat.mul_le_mul_left (ceilQ (2^u) w)
      (show H.card+3*2^w+1 ≤ ceilQ p (2^u)+3*2^w+1 by omega)
    omega
  · have hi' : (Q a).val*2^u+(R a).val=a.val := hi_lo hk hu a
    by_cases h : a.val < p
    · have hh : Q a∈H := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (ceiling_iff (by positivity)).mpr (by omega)⟩
      have hh' : F (Q a) (R a)=f a := by
        unfold F
        rw [dif_pos ⟨hi' ▸ a.isLt,hi' ▸ h⟩]
        exact congrArg f (Fin.ext hi')
      simp [h,hh,hh']
    · have hs : F (Q a) (R a)=false := by unfold F; rw [dif_neg (fun hh => h (hi' ▸ hh.2))]
      simp [h,hs]

private abbrev Wire (n : ℕ) (ι : Type) := Fin n ⊕ ι
private abbrev GateData (n : ℕ) (ι : Type) := Fin 3×Fin 3×(Fin 2→Wire n ι)
private abbrev Net (n : ℕ) (ι : Type) := (ι→GateData n ι) × (Fin 2→Wire n ι)

private def gateOp (a : Fin 3) : GateOp := if a=0 then .and else if a=1 then .or else .not
private def arityWords {n : ℕ} {ι : Type} (l : Fin 3) (w : Fin 2→Wire n ι) :=
  if l=0 then [] else if l=1 then [w 0] else [w 0,w 1]

private def netOutput {n : ℕ} {ι : Type} (p : GateData n ι) (v : Wire n ι→Bool) :=
  (gateOp p.1).eval ((arityWords p.2.1 p.2.2).map v)

private def child {n : ℕ} {ι : Type} (C : Net n ι) (u v : Wire n ι) : Prop :=
  ∃ i : ι,∃ j : Fin 2,u=Sum.inr i ∧ v=(C.1 i).2.2 j

private def hitRoot {n : ℕ} {ι : Type} (C : Net n ι) (v : Wire n ι) :=
  ∃ j : Fin 2, Relation.ReflTransGen (child C) (C.2 j) v

private def acyclic {n : ℕ} {ι : Type} (C : Net n ι) (h : ι→ℕ) :=
  ∀ i j : ι, child C (.inr i) (.inr j) → h j < h i

private def netValues {k t : ℕ} {ι : Type} (C : Net (t+2) ι) (V : Wire (t+2) ι→Table k) :=
  (∀ i a,V (.inl i) a=(raw k t a).getD i.val false) ∧
  ∀ i a,V (.inr i) a=netOutput (C.1 i) (fun j => V j a)

private theorem same_net_values {k t : ℕ} {ι : Type} {C : Net (t+2) ι} {V W : Wire (t+2) ι→Table k}
    {h : ι→ℕ} (hh : acyclic C h) (hV : netValues C V) (hW : netValues C W) : V=W := by
  funext w a
  cases w with
  | inl w => exact (hV.1 w a).trans (hW.1 w a).symm
  | inr w =>
    have he (m : ℕ) : ∀ i : ι,h i=m → V (.inr i) a=W (.inr i) a := by
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro i hm
        rw [hV.2 i a,hW.2 i a]
        have hf (j : Fin 2) : V ((C.1 i).2.2 j) a=W ((C.1 i).2.2 j) a := by
          cases hd : (C.1 i).2.2 j with
          | inl v => exact (hV.1 v a).trans (hW.1 v a).symm
          | inr v => exact ih (h v) (hm ▸ hh i v ⟨i,j,rfl,hd.symm⟩) v rfl
        unfold netOutput arityWords
        split <;> (try split) <;> simp only [List.map_nil,List.map_cons,hf]
    exact he (h w) w rfl

private abbrev renWire {n : ℕ} {ι κ : Type} (e : ι≃κ) : Wire n ι≃Wire n κ :=
  Equiv.sumCongr (Equiv.refl _) e

private def rename {n : ℕ} {ι κ : Type} (e : ι≃κ) (C : Net n ι) : Net n κ :=
  (fun i => ((C.1 (e.symm i)).1,(C.1 (e.symm i)).2.1,fun j => renWire e ((C.1 (e.symm i)).2.2 j)),
    fun j => renWire e (C.2 j))

private theorem rename_child {n : ℕ} {ι κ : Type} (e : ι≃κ) (C : Net n ι) {u v : Wire n ι} :
    child (rename e C) (renWire e u) (renWire e v) ↔ child C u v := by
  constructor
  · rintro ⟨i,j,hi,hj⟩
    have hi' : u=.inr (e.symm i) := (renWire e).injective (by simpa using hi)
    exact ⟨e.symm i,j,hi',(renWire e).injective hj⟩
  · rintro ⟨i,j,rfl,rfl⟩
    refine ⟨e i,j,rfl,?_⟩
    simp [rename]

private theorem rename_acyclic {n : ℕ} {ι κ : Type} (e : ι≃κ) {C : Net n ι} {h : ι→ℕ}
    (hC : acyclic C h) : acyclic (rename e C) (h∘e.symm) := by
  intro i j h
  apply hC
  apply (rename_child e C).mp
  simpa using h

private theorem rename_values {k t : ℕ} {ι κ : Type} (e : ι≃κ) {C : Net (t+2) ι} {V : Wire (t+2) ι→Table k}
    (h : netValues C V) : netValues (rename e C) (V∘renWire e.symm) := by
  refine ⟨h.1,fun i a => ?_⟩
  have hI := h.2 (e.symm i) a
  change V (.inr (e.symm i)) a=_
  rw [hI]
  unfold netOutput rename arityWords
  dsimp only
  split <;> (try split) <;> simp

private theorem rename_inj {n : ℕ} {ι : Type} (C : Net n ι) (hC : ∀ i : ι,hitRoot C (.inr i)) :
    Function.Injective (fun e : Equiv.Perm ι => rename e C) := by
  intro e f h
  have atRoot (j : Fin 2) : renWire e (C.2 j)=renWire f (C.2 j) :=
    congrArg (fun K : Net n ι => K.2 j) h
  have eqChild (w v : Wire n ι) (he : renWire e w=renWire f w) (hc : child C w v) :
      renWire e v=renWire f v := by
    obtain ⟨i,j,rfl,rfl⟩ := hc
    have hi : e i=f i := Sum.inr.inj he
    have hh := congrArg (fun K : Net n ι => (K.1 (e i)).2.2 j) h
    have hL : ((rename e C).1 (e i)).2.2 j=renWire e ((C.1 i).2.2 j) := by simp [rename]
    have hR : ((rename f C).1 (e i)).2.2 j=renWire f ((C.1 i).2.2 j) := by rw [hi]; simp [rename]
    exact hL.symm.trans (hh.trans hR)
  have path (j : Fin 2) (v : Wire n ι) (hs : Relation.ReflTransGen (child C) (C.2 j) v) :
      renWire e v=renWire f v := by
    induction hs with
    | refl => exact atRoot j
    | tail _ h ih => exact eqChild _ _ ih h
  apply Equiv.ext
  intro i
  obtain ⟨j,hj⟩ := hC i
  exact Sum.inr.inj (path j _ hj)

private def relPair {k t : ℕ} {ι : Type} (C : Net (t+2) ι) (p : Table k×Table k) :=
  ∃ R : ι→ℕ, ∃ V : Wire (t+2) ι→Table k, acyclic C R ∧ netValues C V ∧ V (C.2 0)=p.1 ∧ V (C.2 1)=p.2

private theorem rel_unique {k t : ℕ} {ι : Type} {C : Net (t+2) ι} {p q : Table k×Table k}
    (hp : relPair C p) (hq : relPair C q) : p=q := by
  obtain ⟨R,V,hR,hV,h1,h2⟩ := hp
  obtain ⟨_,W,_,hW,h3,h4⟩ := hq
  have he := same_net_values hR hV hW
  exact Prod.ext (h1.symm.trans (he ▸ h3)) (h2.symm.trans (he ▸ h4))

private theorem rel_rename {k t : ℕ} {ι κ : Type} {C : Net (t+2) ι} {p : Table k×Table k}
    (e : ι≃κ) (h : relPair C p) : relPair (rename e C) p := by
  obtain ⟨R,V,hR,hV,h₁,h₂⟩ := h
  refine ⟨R∘e.symm,V∘renWire e.symm,rename_acyclic e hR,rename_values e hV,?_,?_⟩
  · simpa [rename,Function.comp_apply] using h₁
  · simpa [rename,Function.comp_apply] using h₂

private noncomputable def netPairs (k t m : ℕ) : Finset (Table k×Table k) := by
  classical
  exact Finset.univ.filter (fun p => ∃ C : Net (t+2) (Fin m), (∀ i : Fin m,hitRoot C (Sum.inr i)) ∧ relPair C p)

private theorem net_mem {k t m : ℕ} {p : Table k×Table k} :
    p∈netPairs k t m ↔ ∃ C : Net (t+2) (Fin m), (∀ i : Fin m,hitRoot C (Sum.inr i)) ∧ relPair C p := by
  simp [netPairs]

private theorem net_count (k t m : ℕ) :
    (netPairs k t m).card*m.factorial≤(9*(t+2+m)^2)^m*(t+2+m)^2 := by
  classical
  let M := netPairs k t m
  have h (p : M) := net_mem.mp p.property
  choose K hK hR using h
  let code : M × Equiv.Perm (Fin m) → Net (t+2) (Fin m) := fun z => rename z.2 (K z.1)
  have hh (z : M × Equiv.Perm (Fin m)) : relPair (code z) z.1.val := rel_rename z.2 (hR z.1)
  have hInj : Function.Injective code := by
    intro p q h
    have hpq : p.1=q.1 := Subtype.ext (rel_unique (hh p) (h.symm ▸ hh q))
    have hpq' : p.2=q.2 := rename_inj (K p.1) (hK p.1) (by simpa only [code,hpq] using h)
    exact Prod.ext hpq hpq'
  have he := Fintype.card_le_of_injective code hInj
  simpa [M,Fintype.card_perm,Fintype.card_fun,pow_two,←Nat.mul_assoc] using he

private noncomputable def reachSet {n : ℕ} {ι : Type} [Fintype ι] (C : Net n ι) : Finset ι := by
  classical
  exact Finset.univ.filter (fun i => hitRoot C (.inr i))

private theorem rm {n : ℕ} {ι : Type} [Fintype ι] {C : Net n ι} {i : ι} :
    i∈reachSet C ↔ hitRoot C (.inr i) := by simp [reachSet]

private def forget {n : ℕ} {ι : Type} [Fintype ι] (C : Net n ι) : Wire n (↥(reachSet C))→Wire n ι
  | .inl j => .inl j
  | .inr i => .inr i.val

private def keep {n : ℕ} {ι : Type} [Fintype ι] (C : Net n ι) (p : Wire n ι) (hp : hitRoot C p) :
    Wire n (↥(reachSet C)) :=
  match p, hp with
  | .inl b, _ => .inl b
  | .inr i, h => .inr ⟨i,rm.mpr h⟩

private theorem forget_keep {n : ℕ} {ι : Type} [Fintype ι] (C : Net n ι) (w : Wire n ι) (hw : hitRoot C w) :
    forget C (keep C w hw)=w := by cases w <;> rfl

private theorem keep_mate {n : ℕ} {ι : Type} [Fintype ι] (C : Net n ι)
    (i : ↥(reachSet C)) (j : Fin 2) : hitRoot C ((C.1 i.val).2.2 j) := by
  obtain ⟨r,hr⟩ := rm.mp i.property
  exact ⟨r,hr.tail ⟨i.val,j,rfl,rfl⟩⟩

private def trim {n : ℕ} {ι : Type} [Fintype ι] (C : Net n ι) : Net n (↥(reachSet C)) :=
  (fun i => ((C.1 i.val).1,(C.1 i.val).2.1,fun j => keep C ((C.1 i.val).2.2 j) (keep_mate C i j)),
    fun j => keep C (C.2 j) ⟨j,Relation.ReflTransGen.refl⟩)

private theorem trim_child {n : ℕ} {ι : Type} [Fintype ι] (C : Net n ι) {u v : Wire n (↥(reachSet C))}
    (h : child (trim C) u v) : child C (forget C u) (forget C v) := by
  obtain ⟨i,j,rfl,rfl⟩ := h
  exact ⟨i.val,j,rfl,forget_keep C _ _⟩

private theorem trim_reach {n : ℕ} {ι : Type} [Fintype ι] (C : Net n ι) (u : ↥(reachSet C)) :
    hitRoot (trim C) (.inr u) := by
  have lift (j : Fin 2) (p : Wire n ι) (hp : Relation.ReflTransGen (child C) (C.2 j) p) :
      Relation.ReflTransGen (child (trim C)) ((trim C).2 j) (keep C p ⟨j,hp⟩) := by
    induction hp with
    | refl => exact .refl
    | tail hA he ih =>
      obtain ⟨j',l,rfl,rfl⟩ := he
      let b : ↥(reachSet C) := ⟨j',rm.mpr ⟨j,hA⟩⟩
      exact ih.tail ⟨b,l,rfl,rfl⟩
  obtain ⟨j,hj⟩ := rm.mp u.property
  exact ⟨j,lift j (.inr u.val) hj⟩

private theorem trim_rel {k t : ℕ} {ι : Type} [Fintype ι] {C : Net (t+2) ι} {p : Table k×Table k}
    (h : relPair C p) : relPair (trim C) p := by
  obtain ⟨R,V,hR,hV,h₁,h₂⟩ := h
  refine ⟨fun i => R i.val,V∘forget C,fun i j h => hR i.val j.val (trim_child C h),⟨hV.1,?_⟩,?_,?_⟩
  · intro i a
    have h := hV.2 i.val a
    change V (.inr i.val) a=_
    rw [h]
    unfold netOutput arityWords trim
    dsimp only
    split <;> (try split) <;> simp only [List.map_nil,List.map_cons,Function.comp_apply,forget_keep]
  · exact (congrArg V (forget_keep C (C.2 0) ⟨0,.refl⟩)).trans h₁
  · exact (congrArg V (forget_keep C (C.2 1) ⟨1,.refl⟩)).trans h₂

private theorem rename_root {n : ℕ} {ι κ : Type} (e : ι≃κ) (C : Net n ι) {u : Wire n ι}
    (h : hitRoot C u) : hitRoot (rename e C) (renWire e u) := by
  obtain ⟨j,hj⟩ := h
  refine ⟨j,?_⟩
  induction hj with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail ((rename_child e C).mpr h)

private def index {n : ℕ} {m : ℕ} : Wire n (Fin m)→ℕ
  | .inl i => i.val
  | .inr j => n+j.val

private def addr (t m a : ℕ) : Wire (t+2) (Fin m) :=
  if h : a<t+2 then .inl ⟨a,h⟩ else if h' : a<t+2+m then .inr ⟨a-(t+2),by omega⟩ else .inl ⟨0,by omega⟩

private theorem addr_index {t m a : ℕ} (h : a < t+2+m) : index (addr t m a)=a := by
  unfold addr
  split
  · rfl
  · change t+2+(a-(t+2))=a
    omega

private def encodeOp (o : GateOp) : Fin 3 :=
  match o with
  | .and => 0
  | .or => 1
  | _ => 2

private theorem op_correct (o : GateOp) (h : o∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    gateOp (encodeOp o)=o := by
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  rcases h with rfl|rfl|rfl <;> rfl

private noncomputable def normalize {t : ℕ} (G : List Gate) (hG : good (t+2) G) (u v : ℕ) :
    Net (t+2) (Fin G.length) :=
  (fun j => let g := G.getD j.val ⟨.or,[]⟩
    (encodeOp g.op,⟨g.inputs.length,by
      have h : g ∈ G := by simp [g,List.getD_eq_getElem?_getD,j.isLt]
      exact Nat.lt_succ_of_le (hG.1 g h).2⟩,
     fun i => addr t G.length (g.inputs.getD i.val 0)),
    ![addr t G.length u,addr t G.length v])

private theorem input_back {t : ℕ} {G : List Gate} (hG : good (t+2) G) (i : Fin G.length) (j : Fin 2) :
    ((G.getD i.val ⟨.or,[]⟩).inputs.getD j.val 0)<t+2+i.val := by
  let g := G.getD i.val ⟨.or,[]⟩
  by_cases h : j.val<g.inputs.length
  · exact hG.2 _ i.isLt _ (by
      change g.inputs.getD j.val 0∈g.inputs
      simpa [List.getD_eq_getElem?_getD,h] using (List.getElem_mem (l:=g.inputs) h))
  · have hh : g.inputs.getD j.val 0=0 := by simp [List.getD_eq_getElem?_getD,h]
    change g.inputs.getD j.val 0 < t+2+i.val
    rw [hh]
    omega

private theorem normalize_acyclic {t : ℕ} {G : List Gate} (hg : good (t+2) G) (u v : ℕ) :
    acyclic (normalize G hg u v) Fin.val := by
  intro a b h
  obtain ⟨i,j,h₁,h₂⟩ := h
  have hA := Sum.inr.inj h₁
  subst i
  have hB : Sum.inr b=addr t G.length ((G.getD a.val ⟨.or,[]⟩).inputs.getD j.val 0) := h₂
  have hk := input_back hg a j
  have he := addr_index (m:=G.length) (t:=t) (a:=((G.getD a.val ⟨.or,[]⟩).inputs.getD j.val 0)) (by
    have := a.isLt
    omega)
  have hC := congrArg index hB
  rw [he] at hC
  change t+2+b.val=_ at hC
  omega

private theorem gate_on_tape (G : List Gate) (s : List Bool) (h : good s.length G) (j : Fin G.length) :
    (vals G s).getD (s.length+j.val) false =
      (G.getD j.val ⟨.or,[]⟩).op.eval
        ((G.getD j.val ⟨.or,[]⟩).inputs.map (fun i => (vals G s).getD i false)) := by
  let A := G.take j.val
  let B := G.drop (j.val+1)
  let g := G.getD j.val ⟨.or,[]⟩
  have hLen : A.length=j.val := by simp [A,Nat.min_eq_left j.isLt.le]
  have hG : G=(A++[g])++B := by
    unfold A B g
    rw [List.append_assoc,List.singleton_append]
    have hd := List.take_append_drop j.val G
    rw [List.drop_eq_getElem_cons j.isLt] at hd
    simpa [List.getD_eq_getElem?_getD,j.isLt] using hd.symm
  have hP : vals (A++[g]) s <+: vals G s := hG.symm ▸ prefix_vals s (A++[g]) B
  obtain ⟨S,hS⟩ := hP
  have hm : s.length+j.val < (vals (A++[g]) s).length := by simp [val_len,hLen]
  have hU : (vals G s).getD (s.length+j.val) false =
      g.op.eval (g.inputs.map (fun i => (vals A s).getD i false)) := by
    rw [←hS,List.getD_append _ _ _ _ hm,vals_app]
    change (evalGate (vals A s) g).getD _ false=_
    rw [evalGate,List.getD_append_right _ _ _ _ (by rw [val_len,hLen]),val_len,hLen,Nat.sub_self]
    rfl
  refine hU.trans (congrArg g.op.eval ?_)
  apply List.map_congr_left
  intro i hi
  have hh : i < s.length+A.length := by rw [hLen]; exact h.2 j.val j.isLt i hi
  obtain ⟨L,hL⟩ : vals A s <+: vals G s := by
    have he := prefix_vals s A ([g]++B)
    rw [←List.append_assoc,←hG] at he
    exact he
  rw [←hL,List.getD_append _ _ _ _ (by rw [val_len]; exact hh)]

private theorem arity_inputs {t m : ℕ} (L : List ℕ) (hL : L.length ≤ 2)
    (h : ∀ i ∈ L, i < t+2+m) (V : ℕ → Bool) :
    (arityWords ⟨L.length,Nat.lt_succ_of_le hL⟩ (fun i => addr t m (L.getD i.val 0))).map
      (fun w => V (index w)) = L.map V := by
  cases L with
  | nil => rfl
  | cons i L =>
    have hi := h i (by simp)
    cases L with
    | nil =>
      change [V (index (addr t m i))] = [V i]
      rw [addr_index hi]
    | cons j L =>
      have hj := h j (by simp)
      cases L with
      | nil =>
        change [V (index (addr t m i)),V (index (addr t m j))] = [V i,V j]
        rw [addr_index hi,addr_index hj]
      | cons k L => simp at hL

private theorem normalize_values {k t : ℕ} (G : List Gate) (hg : good (t+2) G) (u v : ℕ) :
    netValues (normalize G hg u v) (fun w (a : Fin k) => (vals G (raw k t a)).getD (index w) false) := by
  refine ⟨fun i a => ?_,fun j a => ?_⟩
  · have hP := prefix_vals (raw k t a) [] G
    change raw k t a <+: vals G (raw k t a) at hP
    obtain ⟨L,hL⟩ := hP
    change (vals G (raw k t a)).getD i.val false = _
    rw [←hL,List.getD_append _ _ _ _ (by rw [raw_len]; exact i.isLt)]
  · have hG : good (raw k t a).length G := by rw [raw_len]; exact hg
    have hh := gate_on_tape G (raw k t a) hG j
    rw [raw_len] at hh
    change (vals G (raw k t a)).getD (t+2+j.val) false = _
    rw [hh]
    let g := G.getD j.val ⟨.or,[]⟩
    have hm : g∈G := by simp [g,List.getD_eq_getElem?_getD,j.isLt]
    obtain ⟨ho,hLen⟩ := hg.1 g hm
    change g.op.eval _=netOutput (encodeOp g.op,⟨g.inputs.length,by omega⟩,
      fun i => addr t G.length (g.inputs.getD i.val 0)) _
    unfold netOutput
    dsimp only
    rw [op_correct _ ho]
    have hA (i : ℕ) (hi : i ∈ g.inputs) : i < t+2+G.length :=
      (hg.2 j.val j.isLt i hi).trans (Nat.add_lt_add_left j.isLt _)
    exact (congrArg g.op.eval (arity_inputs g.inputs hLen hA _)).symm

private theorem network_from_program {k t s : ℕ} (G : List Gate) (hg : good (t+2) G) (hG : G.length ≤ s)
    {f g : Table k} (ha : Has t G f) (hb : Has t G g) :
    ∃ m ≤ s, (f,g)∈netPairs k t m := by
  classical
  obtain ⟨u,hu,uh⟩ := ha
  obtain ⟨v,hv,vh⟩ := hb
  let C := normalize G hg u v
  let V (w : Wire (t+2) (Fin G.length)) (a : Fin k) := (vals G (raw k t a)).getD (index w) false
  have h : relPair C (f,g) := by
    refine ⟨Fin.val,V,normalize_acyclic hg u v,normalize_values G hg u v,funext (fun a => ?_),
      funext (fun a => ?_)⟩
    · change V (addr t G.length u) a=f a
      simpa only [V,addr_index hu] using uh a
    · change V (addr t G.length v) a=g a
      simpa only [V,addr_index hv] using vh a
  let m := (reachSet C).card
  have hm : m ≤ s := (card_finset_fin_le _).trans hG
  let e : ↥(reachSet C)≃Fin m := Fintype.equivFinOfCardEq (Fintype.card_coe _)
  refine ⟨m,hm,net_mem.mpr ⟨rename e (trim C),fun i => ?_,rel_rename e (trim_rel h)⟩⟩
  obtain ⟨j,rfl⟩ := e.surjective i
  exact rename_root e (trim C) (trim_reach C j)

open Filter Set

private theorem exp_eventual (c : ℕ) : ∃ K : ℕ,∀ r ≥ K,c*r≤2^r := by
  have hc : 0 < (c+1:ℕ) := by omega
  have hp : 0 < (1:ℝ)/(c+1:ℕ) := div_pos zero_lt_one (by exact_mod_cast hc)
  have h := tendsto_pow_const_div_const_pow_of_one_lt 1 (show (1:ℝ)<2 by norm_num)
  have hE := h.eventually (gt_mem_nhds hp)
  obtain ⟨K,hK⟩ := eventually_atTop.mp hE
  refine ⟨K,fun r hr => ?_⟩
  have h' : (r:ℝ)/(2:ℝ)^r < 1/((c+1:ℕ):ℝ) := by simpa only [pow_one] using hK _ hr
  have hR : (0:ℝ)<(2:ℝ)^r := by positivity
  have hP : 0<((c+1:ℕ):ℝ) := by exact_mod_cast hc
  have hI : (r:ℝ) < ((2:ℝ)^r)/((c+1:ℕ):ℝ) := by
    have tt := (div_lt_iff₀ hR).mp h'
    simpa [div_eq_mul_inv,mul_comm] using tt
  have hh : ((c+1:ℕ):ℝ)*(r:ℝ)<(2:ℝ)^r := by
    simpa only [mul_comm] using (lt_div_iff₀ hP).mp hI
  have he : (c+1)*r<2^r := by exact_mod_cast hh
  exact (Nat.mul_le_mul_right r (Nat.le_succ c)).trans he.le

private theorem large_params (d : ℕ) (hd : 1≤d) :
    ∃ K : ℕ,∀ k t : ℕ,K≤k → 2^(t-1)<k → k≤2^t →
      let u := t/(1024*d)
      1024*d≤t ∧ (100000*d*t)≤2^u := by
  let M := 1024*d
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨r,hr⟩ := exp_eventual (200000*d*M)
  let K := 2^(M*(r+1))+1
  refine ⟨K,fun k t hK _ hk => ?_⟩
  have ht : M*(r+1)<t := by
    by_contra! hn
    have hB := Nat.pow_le_pow_right (by omega : 0 < (2:ℕ)) hn
    dsimp [K] at hK
    omega
  have hR : r+1≤t/M := (Nat.le_div_iff_mul_le hM).mpr (by simpa [mul_comm] using ht.le)
  have hS : 1≤t/M := by omega
  have hCut := Nat.lt_mul_div_succ t hM
  have hp : t≤(t/M)*(2*M) := by
    have he : t/M+1≤2*(t/M) := by omega
    calc
      t ≤ M*(t/M+1) := hCut.le
      _ ≤ M*(2*(t/M)) := Nat.mul_le_mul_left M he
      _ = _ := by ring
  simp only [M] at hp hS hR ht ⊢
  refine ⟨by nlinarith,?_⟩
  have ha := Nat.mul_le_mul_left (100000*d) hp
  have hb := hr (t/(1024*d)) (by omega)
  have he : (100000*d)*(t/(1024*d)*(2*(1024*d)))=(200000*d*(1024*d))*(t/(1024*d)) := by ring
  rw [he] at ha
  exact ha.trans hb

private def lookupLen (t u w r : ℕ) :=
  t+2*2^u+2*2^(t-u)+ceilQ (2^u) w*(ceilQ r (2^u)+3*2^w+1)

private theorem ceiling_real (a q : ℕ) (hq : 0<q) : (ceilQ a q:ℝ)≤(a:ℝ)/q+1 := by
  have h : ceilQ a q*q≤a+q := by
    exact (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
  have hh : (ceilQ a q:ℝ)*(q:ℝ)≤(a:ℝ)+(q:ℝ) := by exact_mod_cast h
  have hP : (0:ℝ)<q := by exact_mod_cast hq
  calc
    _ ≤ ((a:ℝ)+(q:ℝ))/q := (le_div_iff₀ hP).mpr hh
    _ = _ := by rw [add_div,div_self hP.ne']

private theorem params_basic {d t : ℕ} (hd : 1≤d) (ht : 1024*d≤t) :
    let u := t/(1024*d)
    let w := t-4*u
    (1≤u ∧ u≤t-1 ∧ 2*u≤t ∧ 0<w ∧ 2*w≥t ∧ (100*d)*(4*u)≤w) := by
  dsimp only
  let u := t/(1024*d)
  have hh : u*(1024*d)≤t := Nat.div_mul_le_self _ _
  have hu : 1≤u := Nat.div_pos ht (by positivity)
  have hn : 1024*u≤t := (by nlinarith [Nat.zero_le (u*(d-1))] : 1024*u≤u*(1024*d)).trans hh
  have hv : (100*d)*(4*u)+4*u≤t := by nlinarith [Nat.zero_le (u*(d-1))]
  change 1 ≤ u ∧ u≤t-1 ∧ 2*u≤t ∧ 0 < t-4*u ∧ 2*(t-4*u)≥t ∧ (100*d)*(4*u) ≤ t-4*u
  exact ⟨hu,by omega,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 600000 in
private theorem lookup_bound (d k t r : ℕ) (hd : 1≤d) (ht : 1024*d≤t)
    (hk : 2^(t-1)<k) (hr : r≤k) (hB : 100000*d*t≤2^(t/(1024*d))) :
    let u := t/(1024*d)
    let w := t-4*u
    (t:ℝ)*(lookupLen t u w r:ℝ)≤(1+1/(100*(d:ℝ)))*(r:ℝ)+(k:ℝ)/(100*(d:ℝ)) := by
  dsimp only
  let u := t/(1024*d)
  let w := t-4*u
  let B := 2^u
  let A := 2^(t-u)
  let P := 2^w
  let g := ceilQ B w
  let h := ceilQ r B
  obtain ⟨hu,hu',hut,hw,h2w,hm⟩ := params_basic hd ht
  have hU : 4*u≤t := by
    have hP := Nat.div_mul_le_self t (1024*d)
    change u*(1024*d)≤t at hP
    nlinarith
  have hum : u≤t := by omega
  have hwD : w+4*u=t := by dsimp [w]; omega
  have hTA : t≤A := by
    have hB' : t≤B := by
      change 100000*d*t≤B at hB
      have h := Nat.mul_le_mul_right t (show 1≤100000*d by nlinarith)
      simpa using h.trans hB
    exact hB'.trans (Nat.pow_le_pow_right (by omega) (by omega : u≤t-u))
  have hAB : A*B=2^t := by change 2^(t-u)*2^u=2^t; rw [←pow_add,Nat.sub_add_cancel hum]
  have hBP : B*P≤A := by
    change 2^u*2^w≤2^(t-u)
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hBA : B≤A := Nat.pow_le_pow_right (by omega) (by omega : u≤t-u)
  have hK : 2^t≤2*k := by
    have hT : 0<t := by nlinarith
    rw [show t=t-1+1 by omega,pow_succ]
    omega
  have hBR : 0 < (B:ℝ) := by dsimp [B]; positivity
  have hWR : 0 < (w:ℝ) := by exact_mod_cast hw
  have hDR : 0 < (100:ℝ)*(d:ℝ) := by positivity
  have hTR : 0≤(t:ℝ) := by positivity
  have hDP : 1≤(d:ℝ) := by exact_mod_cast hd
  have hhB : (h:ℝ)≤(r:ℝ)/B+1 := ceiling_real r B (by dsimp [B]; positivity)
  have hgB : (g:ℝ)≤(B:ℝ)/w+1 := ceiling_real B w hw
  have hR : (r:ℝ)≤k := by exact_mod_cast hr
  have hRatio : (t:ℝ)/w≤1+1/(100*(d:ℝ)) := by
    apply (div_le_iff₀ hWR).mpr
    have hEq : (t:ℝ)=(w:ℝ)+4*(u:ℝ) := by exact_mod_cast hwD.symm
    have hh : (100*(d:ℝ))*(4*(u:ℝ))≤(w:ℝ) := by exact_mod_cast hm
    rw [hEq,add_mul,one_mul]
    apply add_le_add le_rfl
    have tt := (le_div_iff₀ hDR).mpr (by simpa [mul_comm] using hh)
    simpa [div_eq_mul_inv,mul_comm] using tt
  have hRatio₂ : (t:ℝ)/w≤2 := (div_le_iff₀ hWR).mpr (by exact_mod_cast h2w)
  have divide (x y : ℝ) (hy : y≠0) : x/y*y=x := div_mul_cancel₀ _ hy
  have hMain : (t:ℝ)*(g:ℝ)*(h:ℝ) ≤
      (1+1/(100*(d:ℝ)))*(r:ℝ)+2*(B:ℝ)+(t:ℝ)*(k:ℝ)/B+(t:ℝ) := by
    calc
      _ ≤ (t:ℝ)*((B:ℝ)/w+1)*((r:ℝ)/B+1) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hgB hTR) hhB (by positivity) (by positivity)
      _ = (t:ℝ)/w*(r:ℝ)+(t:ℝ)/w*(B:ℝ)+(t:ℝ)*(r:ℝ)/B+(t:ℝ) := by
        field_simp
        <;> ring
      _ ≤ _ := add_le_add (add_le_add
        (add_le_add (mul_le_mul_of_nonneg_right hRatio (show 0 ≤ (r:ℝ) by positivity))
          (mul_le_mul_of_nonneg_right hRatio₂ hBR.le))
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hR hTR) hBR.le)) le_rfl
  have hExtra : (g:ℝ)*(3*(P:ℝ)+1)≤8*(A:ℝ) := by
    have hp : (1:ℝ)≤(P:ℝ) := by exact_mod_cast Nat.succ_le_of_lt (show 0 < P by dsimp [P]; positivity)
    have hb : (1:ℝ)≤(B:ℝ) := by exact_mod_cast Nat.succ_le_of_lt (show 0 < B by dsimp [B]; positivity)
    have hW : (1:ℝ)≤w := by exact_mod_cast (show 1≤w by omega)
    have hg : (g:ℝ)≤2*(B:ℝ) := by
      have ht : (B:ℝ)/w≤B := (div_le_iff₀ hWR).mpr (by nlinarith)
      linarith
    calc
      _ ≤ (2*(B:ℝ))*(4*(P:ℝ)) := mul_le_mul hg (by linarith) (by positivity) (by positivity)
      _ = 8*((B:ℝ)*(P:ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hBP) (by norm_num)
  have hAA : (A:ℝ)≤2*(k:ℝ)/(B:ℝ) := by
    apply (le_div_iff₀ hBR).mpr
    exact_mod_cast (hAB.le.trans hK)
  have hAB' : (B:ℝ)≤A := by exact_mod_cast hBA
  have hTA' : (t:ℝ)≤A := by exact_mod_cast hTA
  have hA1 : (1:ℝ)≤A := by exact_mod_cast Nat.succ_le_of_lt (show 0 < A by dsimp [A]; positivity)
  have hT1 : (1:ℝ)≤t := by exact_mod_cast (show 1≤t by nlinarith)
  have hM' : (t:ℝ)*((t:ℝ)+2*B+2*A+(g:ℝ)*((h:ℝ)+3*P+1)) ≤
      (1+1/(100*(d:ℝ)))*(r:ℝ)+(t:ℝ)*(k:ℝ)/B+16*(t:ℝ)*A := by
    nlinarith only [hMain,mul_le_mul_of_nonneg_left hExtra hTR,mul_le_mul_of_nonneg_left hTA' hTR,
      mul_le_mul_of_nonneg_left hAB' hTR,mul_le_mul_of_nonneg_right hT1 (show 0≤(B:ℝ) by positivity),
      mul_le_mul_of_nonneg_left hA1 hTR]
  have hH : (33:ℝ)*(t:ℝ)*(k:ℝ)/(B:ℝ)≤(k:ℝ)/(100*(d:ℝ)) := by
    have hh : (3300:ℝ)*(d:ℝ)*(t:ℝ)≤B := by
      have hr : (100000:ℝ)*(d:ℝ)*(t:ℝ)≤B := by exact_mod_cast hB
      nlinarith only [hr,show (0:ℝ) ≤ (d:ℝ)*(t:ℝ) by positivity]
    apply (div_le_div_iff₀ hBR hDR).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hh (show (0:ℝ)≤k by positivity)]
  have hL : (lookupLen t u w r:ℝ)=(t:ℝ)+2*B+2*A+(g:ℝ)*((h:ℝ)+3*P+1) := by
    simp only [lookupLen,A,B,P,g,h,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
  change (t:ℝ)*(lookupLen t u w r:ℝ)≤_
  rw [hL]
  apply hM'.trans
  have hh := mul_le_mul_of_nonneg_left hAA (show (0:ℝ)≤16*(t:ℝ) by positivity)
  calc
    _ ≤ (1+1/(100*(d:ℝ)))*(r:ℝ)+(t:ℝ)*(k:ℝ)/B+16*(t:ℝ)*(2*(k:ℝ)/B) := add_le_add le_rfl hh
    _ = (1+1/(100*(d:ℝ)))*(r:ℝ)+33*(t:ℝ)*(k:ℝ)/B := by simp only [div_eq_mul_inv]; ring
    _ ≤ _ := add_le_add le_rfl hH

private def gateBudget (k t : ℕ) := 3*k/(2*t)
private def logBound (d k : ℕ) := 3*k/2+8*(k/(64*d))

private theorem kt_large {d k t : ℕ} (hd : 1≤d) (ht : 1024*d≤t) (hk : 2^(t-1)<k)
    (hB : 100000*d*t≤2^(t/(1024*d))) : 100000*d*t≤k := by
  have hu := (params_basic hd ht).2.1
  exact hB.trans ((Nat.pow_le_pow_right (by omega) hu).trans hk.le)

private theorem factorial_large (a b : ℕ) (h : a≤b) : a^(b-a)≤b.factorial := by
  induction b with
  | zero =>
    have h' : a=0 := by omega
    subst a
    simp
  | succ b ih =>
    by_cases he : a=b+1
    · subst a
      simpa using (Nat.succ_le_of_lt (Nat.factorial_pos (b+1)))
    · have hm : a≤b := by omega
      have h' : b+1-a=(b-a)+1 := by omega
      rw [h',pow_succ,Nat.factorial_succ,mul_comm (b+1)]
      exact Nat.mul_le_mul (ih hm) h

set_option maxHeartbeats 600000 in
private theorem count_net_bounded (d k t m : ℕ) (hd : 1≤d) (ht : 1024*d≤t)
    (hk : 2^(t-1)<k) (hk' : k≤2^t) (hB : 100000*d*t≤2^(t/(1024*d))) (hm : m≤gateBudget k t) :
    (netPairs k t m).card≤2^(logBound d k-(t+1)) := by
  let u := t/(1024*d)
  let A := 2^(t-u)
  let B := 2^u
  let s := gateBudget k t
  let e := k/(64*d)
  let Q := logBound d k
  have hP : 0 < t := by nlinarith
  have hD : 0 < 64*d := by positivity
  have hL := kt_large hd ht hk hB
  have htE : t≤e := (Nat.le_div_iff_mul_le hD).mpr (by nlinarith)
  have hQ : Q = 3*k/2+8*e := rfl
  have hTE : t+1≤Q := by
    rw [hQ]
    omega
  have hs : s*(2*t)≤3*k := Nat.div_mul_le_self _ _
  have hT : 2*t≤k := (Nat.mul_le_mul_right t (by omega : 2 ≤ 100000*d)).trans hL
  have hTS : t*s≤3*k/2 :=
    (Nat.le_div_iff_mul_le (by decide : 0 < (2:ℕ))).mpr (by simpa [mul_assoc,mul_left_comm,mul_comm] using hs)
  have hS : k≤t*s := by
    have hh := Nat.lt_mul_div_succ (3*k) (show 0 < 2*t by positivity)
    change 3*k < (2*t)*(s+1) at hh
    rw [Nat.mul_add,mul_one] at hh
    have hE : (2*t)*s=2*(t*s) := by ring
    rw [hE] at hh
    omega
  have hm' : m ≤ s := hm
  have hSM : (2*t)*m≤3*k := by simpa [mul_comm] using (Nat.mul_le_mul_right (2*t) hm').trans hs
  have hBase : t*m≤3*k/2 :=
    (Nat.le_div_iff_mul_le (by decide : 0 < (2:ℕ))).mpr (by simpa [mul_assoc,mul_left_comm,mul_comm] using hSM)
  have hB0 : t*m≤2*k := by omega
  have hW : t+2+m≤2^t := by
    have hm2 : 2*m≤k := by
      have hS := (Nat.mul_le_mul_right m (by omega : 6≤2*t)).trans hSM
      rw [show 6*m=3*(2*m) by ring] at hS
      omega
    have hx : t+2≤k/2 := (Nat.le_div_iff_mul_le (by decide : 0 < (2:ℕ))).mpr (by
      have h' := (Nat.mul_le_mul_right t (by omega : 6 ≤ 100000*d)).trans hL
      omega)
    omega
  have hR : (netPairs k t m).card*m.factorial≤2^((2*t+4)*m+2*t) := by
    apply (net_count k t m).trans
    have hb : (t+2+m)^2≤2^(2*t) := by
      rw [Nat.mul_comm 2 t,pow_mul]
      exact Nat.pow_le_pow_left hW 2
    have h1 : 9*(t+2+m)^2≤2^(2*t+4) := by
      calc
        _ ≤ (2^4)*2^(2*t) := Nat.mul_le_mul (by decide) hb
        _ = _ := by rw [←pow_add,Nat.add_comm 4]
    rw [pow_add,pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left h1 m) hb
  have hA : A*B≤2*k := by
    have hu := (params_basic hd ht).2.1
    have he : A*B=2^t := by
      change 2^(t-u)*2^u=2^t
      rw [←pow_add,Nat.sub_add_cancel (by omega)]
    rw [he,show t=t-1+1 by omega,pow_succ]
    omega
  have hUM : u*m≤e := by
    apply (Nat.le_div_iff_mul_le hD).mpr
    have hu : u*(1024*d)≤t := Nat.div_mul_le_self _ _
    have h := (Nat.mul_le_mul_right m hu).trans hB0
    have he : u*(1024*d)*m=16*(u*m*(64*d)) := by ring
    rw [he] at h
    omega
  have hMM : 4*m≤e := by
    apply (Nat.le_div_iff_mul_le hD).mpr
    have hi := (Nat.mul_le_mul_right m ht).trans hB0
    have he : (1024*d)*m=4*(4*m*(64*d)) := by ring
    rw [he] at hi
    omega
  have hAE : t*A≤e := by
    apply (Nat.le_div_iff_mul_le hD).mpr
    have hh : 128*d*t≤B := by
      change 100000*d*t≤B at hB
      nlinarith
    have hr := (Nat.mul_le_mul_left A hh).trans hA
    have he : A*(128*d*t)=2*(t*A*(64*d)) := by ring
    rw [he] at hr
    omega
  let E := Q-(t+1)
  have hE (q : ℕ) (hq : 2^q ≤ m.factorial) (hRE : (2*t+4)*m+2*t≤E+q) :
      (netPairs k t m).card≤2^E := by
    have h := (Nat.mul_le_mul_left (netPairs k t m).card hq).trans hR
    have hu := Nat.pow_le_pow_right (show 0 < (2:ℕ) by norm_num) hRE
    have hF := h.trans hu
    rw [pow_add] at hF
    exact Nat.le_of_mul_le_mul_right hF (by positivity)
  have hExp : (2*t+4)*m+2*t=2*(t*m)+4*m+2*t := by ring
  by_cases hM : 2*m ≤ s
  · have hK : 2*t*m≤3*k/2 := by
      have he := (Nat.mul_le_mul_left t hM).trans hTS
      simpa [Nat.mul_assoc,Nat.mul_comm t] using he
    have h0 : 2^(0:ℕ) ≤ m.factorial := by
      rw [pow_zero]
      have hh := Nat.factorial_pos m
      omega
    apply hE 0 h0
    change (2*t+4)*m+2*t≤Q-(t+1)+0
    rw [hExp,hQ]
    rw [show 2*t*m=2*(t*m) by ring] at hK
    omega
  · have hAa : A ≤ m := by
      have hp : 4*t≤B := (Nat.mul_le_mul_right t (by omega : 4 ≤ 100000*d)).trans hB
      have hh := (Nat.mul_le_mul_left A hp).trans hA
      have ht' : 2*t*A≤k := by nlinarith only [hh]
      have hL := Nat.mul_le_mul_left t (show s≤2*m by omega)
      have he : (2*t)*A≤(2*t)*m := by
        rw [show (2*t)*m=t*(2*m) by ring]
        exact ht'.trans (hS.trans hL)
      exact Nat.le_of_mul_le_mul_left he (by positivity)
    let z := (t-u)*(m-A)
    have hz : 2^z ≤ m.factorial := by
      change 2^((t-u)*(m-A)) ≤ m.factorial
      rw [pow_mul]
      exact factorial_large A m hAa
    apply hE z hz
    have hZ : z+(t-u)*A=(t-u)*m := by
      change (t-u)*(m-A)+(t-u)*A=(t-u)*m
      rw [←Nat.mul_add,Nat.sub_add_cancel hAa]
    have hp : (t-u)*A≤e := (Nat.mul_le_mul_right A (Nat.sub_le _ _)).trans hAE
    have hU : u≤t := (params_basic hd ht).2.1.trans (Nat.sub_le _ _)
    have hSum : (t-u)*m+u*m=t*m := by rw [←Nat.add_mul,Nat.sub_add_cancel hU]
    change (2*t+4)*m+2*t≤Q-(t+1)+z
    rw [hExp,hQ]
    omega

private def shared {k : ℕ} (t s : ℕ) (f g : Table k) :=
  ∃ G : List Gate,good (t+2) G ∧ G.length ≤ s ∧ Has t G f ∧ Has t G g

private noncomputable def jointSet (k t s : ℕ) : Finset (Table k×Table k) := by
  classical
  exact Finset.univ.filter (fun p => shared t s p.1 p.2)

private theorem joint_mem {k t s : ℕ} {p : Table k×Table k} :
    p∈jointSet k t s ↔ shared t s p.1 p.2 := by simp [jointSet]

private theorem joint_count (d k t : ℕ) (hd : 1≤d) (ht : 1024*d≤t)
    (hk : 2^(t-1)<k) (hk' : k≤2^t) (hB : 100000*d*t≤2^(t/(1024*d))) :
    (jointSet k t (gateBudget k t)).card≤2^(logBound d k) := by
  classical
  let s := gateBudget k t
  let Q := logBound d k
  have hM : jointSet k t s⊆(Finset.range (s+1)).biUnion (netPairs k t) := by
    intro p hp
    obtain ⟨G,hG,hL,ha,hb⟩ := joint_mem.mp hp
    obtain ⟨m,hm,hp'⟩ := network_from_program G hG hL ha hb
    exact Finset.mem_biUnion.mpr ⟨m,Finset.mem_range.mpr (by omega),hp'⟩
  have hp : t+1≤Q := by
    have hT := kt_large hd ht hk hB
    have h': 2*t≤k := (Nat.mul_le_mul_right t (by omega : 2 ≤ 100000*d)).trans hT
    change t+1≤3*k/2+8*(k/(64*d))
    omega
  have hs : s+1≤2^(t+1) := by
    have hS : s*(2*t)≤3*k := Nat.div_mul_le_self _ _
    have h := ((Nat.mul_le_mul_left s (by omega : 3≤2*t)).trans hS)
    rw [Nat.mul_comm s 3] at h
    rw [pow_succ]
    have he : 0 < 2^t := by positivity
    omega
  calc
    _ ≤ ((Finset.range (s+1)).biUnion (netPairs k t)).card := Finset.card_le_card hM
    _ ≤ ∑ m∈Finset.range (s+1),(netPairs k t m).card := Finset.card_biUnion_le
    _ ≤ ∑ _m∈Finset.range (s+1),2^(Q-(t+1)) :=
      Finset.sum_le_sum (fun m hm => count_net_bounded d k t m hd ht hk hk' hB (by have := Finset.mem_range.mp hm; omega))
    _ = (s+1)*2^(Q-(t+1)) := by simp
    _ ≤ 2^(t+1)*2^(Q-(t+1)) := Nat.mul_le_mul_right _ hs
    _ = _ := by rw [←pow_add,show t+1+(Q-(t+1))=Q by omega]

private def supportSize (d k : ℕ) := k/2-k/(8*d)

private theorem support_data {d k t : ℕ} (hd : 1≤d) (ht : 1024*d≤t) (hK : 100000*d*t≤k) :
    let p := supportSize d k
    p≤k ∧ k+2≤2*p+k/d ∧ (p:ℝ)+(k:ℝ)/(16*(d:ℝ))≤(k:ℝ)/2 := by
  dsimp only
  let q := k/(8*d)
  let p := supportSize d k
  have hD : 0 < 8*d := by positivity
  have hT : 1≤ t := by nlinarith
  have hK0 : 8*d≤k := by
    have hh := Nat.mul_le_mul_left (100000*d) hT
    rw [Nat.mul_one] at hh
    exact (by nlinarith : 8*d≤100000*d).trans (hh.trans hK)
  have hq : 1≤q := Nat.div_pos hK0 hD
  have hSub : q≤k/2 := by
    apply (Nat.le_div_iff_mul_le (by norm_num : 0<(2:ℕ))).mpr
    exact (Nat.mul_le_mul_left q (by nlinarith : 2≤8*d)).trans (Nat.div_mul_le_self _ _)
  have hPQ : p+q=k/2 := Nat.sub_add_cancel hSub
  have hqd : 8*q≤k/d := by
    apply (Nat.le_div_iff_mul_le (by omega : 0<d)).mpr
    calc
      _ = q*(8*d) := by ring
      _ ≤ k := Nat.div_mul_le_self _ _
  have hq16 : k≤q*(16*d) := by
    have ha := Nat.lt_mul_div_succ k hD
    have hb := Nat.mul_le_mul_left (8*d) (show q+1≤2*q by omega)
    calc
      k ≤ (8*d)*(2*q) := ha.le.trans hb
      _ = q*(16*d) := by ring
  have hqR : (k:ℝ)/(16*(d:ℝ))≤(q:ℝ) :=
    (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hq16)
  have hF : ((k/2:ℕ):ℝ)≤(k:ℝ)/2 :=
    (le_div_iff₀ (by norm_num)).mpr (by exact_mod_cast Nat.div_mul_le_self k 2)
  have hPQ' : (p:ℝ)+(q:ℝ)=((k/2:ℕ):ℝ) := by exact_mod_cast hPQ
  exact ⟨by omega,by omega,by linarith⟩

private theorem lookup_pair_budget (d k t : ℕ) (hd : 1≤d) (ht : 1024*d≤t) (hk : 2^(t-1)<k)
    (hB : 100000*d*t≤2^(t/(1024*d))) :
    let u := t/(1024*d)
    let w := t-4*u
    lookupLen t u w k+lookupLen t u w (supportSize d k)+4≤gateBudget k t := by
  dsimp only
  let p := supportSize d k
  let u := t/(1024*d)
  let w := t-4*u
  let a := lookupLen t u w k
  let b := lookupLen t u w p
  have hK := kt_large hd ht hk hB
  obtain ⟨hp,_,hG⟩ := support_data hd ht hK
  have ha := lookup_bound d k t k hd ht hk le_rfl hB
  have hb := lookup_bound d k t p hd ht hk hp hB
  let ε := (1:ℝ)/(100*(d:ℝ))
  have hε : 0 < ε := by dsimp [ε]; positivity
  change (t:ℝ)*(a:ℝ)≤(1+ε)*(k:ℝ)+(k:ℝ)/(100*(d:ℝ)) at ha
  change (t:ℝ)*(b:ℝ)≤(1+ε)*(p:ℝ)+(k:ℝ)/(100*(d:ℝ)) at hb
  have eqε : (k:ℝ)/(100*(d:ℝ))=(k:ℝ)*ε := by simp [ε,div_eq_mul_inv]
  rw [eqε] at ha hb
  have hT : (4:ℝ)*(t:ℝ)≤(k:ℝ)*ε := by
    have h : (400*d)*t≤k := (by nlinarith : 400*d*t≤100000*d*t).trans hK
    have hP : (0:ℝ)<100*(d:ℝ) := by positivity
    have h' : (4:ℝ)*(t:ℝ)*(100*(d:ℝ))≤k := by
      have : (400:ℝ)*(d:ℝ)*(t:ℝ)≤k := by exact_mod_cast h
      nlinarith
    have h'' := (le_div_iff₀ hP).mpr h'
    simpa [ε,div_eq_mul_inv] using h''
  have hP : (p:ℝ)≤(k:ℝ)/2 := by
    nlinarith only [hG,show 0≤(k:ℝ)/(16*(d:ℝ)) by positivity]
  have hQ : (p:ℝ)+(25/4:ℝ)*(k:ℝ)*ε≤(k:ℝ)/2 := by
    have hEq : (25/4:ℝ)*(k:ℝ)*ε=(k:ℝ)/(16*(d:ℝ)) := by
      dsimp [ε]
      field_simp
      <;> ring
    rw [hEq]
    exact hG
  have hX : (ε:ℝ)*(p:ℝ)≤ε*((k:ℝ)/2) := mul_le_mul_of_nonneg_left hP hε.le
  have hD : (t:ℝ)*((a:ℝ)+(b:ℝ)+4)≤(3:ℝ)*(k:ℝ)/2 := by
    nlinarith only [ha,hb,hT,hQ,hX,mul_nonneg hε.le (show 0≤(k:ℝ) by positivity)]
  have hr : (a+b+4)*(2*t)≤3*k := by
    have h : ((a:ℝ)+(b:ℝ)+4)*(2*(t:ℝ))≤3*(k:ℝ) := by nlinarith
    exact_mod_cast h
  exact (Nat.le_div_iff_mul_le (by omega : 0<2*t)).mpr hr

private def flipTable {k : ℕ} (f h : Table k) : Table k := fun i => Bool.xor (f i) (h i)

private theorem flip_invol {k : ℕ} (f h : Table k) : flipTable f (flipTable f h)=h := by
  funext i
  unfold flipTable
  cases f i <;> cases h i <;> decide

private theorem xor_tap {k t : ℕ} {G : List Gate} {f h : Table k}
    (hf : Has t G f) (hh : Has t G h) :
    ∃ J,extend (t+2) G J 4 ∧ Has t J (flipTable f h) := by
  obtain ⟨A,hA,hO⟩ := or_tap hf hh
  obtain ⟨B,hB,hD⟩ := and_tap (moved hA hf) (moved hA hh)
  obtain ⟨C,hC,hN⟩ := not_tap hD
  obtain ⟨J,hJ,hF⟩ := and_tap (moved (extend_trans hB hC) hO) hN
  exact ⟨J,extend_trans (extend_trans (extend_trans hA hB) hC) hJ,
    same_tap hF (fun a => by unfold flipTable; cases f a <;> cases h a <;> decide)⟩

private def short {k : ℕ} (p : ℕ) (h : Table k) := ∀ a : Fin k,p≤a.val → h a=false

private theorem lookup_shared (d k t : ℕ) (hd : 1≤d) (ht : 1024*d≤t)
    (hk : 2^(t-1)<k) (hk' : k≤2^t) (hB : 100000*d*t≤2^(t/(1024*d))) :
    (∀ h : Table k,short (supportSize d k) h → ∀ f,shared t (gateBudget k t) f (flipTable f h)) ∧
    ∀ f : Table k,short (supportSize d k) f → ∀ g,shared t (gateBudget k t) f g := by
  let u := t/(1024*d)
  let w := t-4*u
  let p := supportSize d k
  have hU : u≤t := (params_basic hd ht).2.1.trans (Nat.sub_le _ _)
  have hW : 0<w := (params_basic hd ht).2.2.2.1
  have both (f h : Table k) (hh : short p h) :
      ∃ G,extend (t+2) [] G (lookupLen t u w k+lookupLen t u w p) ∧ Has t G f ∧ Has t G h := by
    obtain ⟨A,hA,hF⟩ := clip_lookup hk' u w k hU hW [] f
    obtain ⟨B,hB,hH⟩ := clip_lookup hk' u w p hU hW A h
    have hf : Has t A f := same_tap hF (fun a => by rw [if_pos a.isLt])
    have ht : Has t B h := same_tap hH (fun a => by
      by_cases hi : a.val<p
      · rw [if_pos hi]
      · rw [if_neg hi,hh a (le_of_not_gt hi)])
    exact ⟨B,extend_trans hA hB,moved hB hf,ht⟩
  have hLen : lookupLen t u w k+lookupLen t u w p+4 ≤ gateBudget k t := lookup_pair_budget d k t hd ht hk hB
  have out (G : List Gate) (s : ℕ) (hG : extend (t+2) [] G s) : good (t+2) G ∧ G.length ≤ s := by
    obtain ⟨E,he,hg,hl⟩ := hG
    simp only [List.nil_append] at he
    subst G
    exact ⟨hg,hl⟩
  constructor
  · intro h hh f
    obtain ⟨G,hG,hF,hD⟩ := both f h hh
    obtain ⟨J,hJ,hO⟩ := xor_tap hF hD
    have ⟨hP,hS⟩ := out J _ (extend_trans hG hJ)
    exact ⟨J,hP,hS.trans hLen,moved hJ hF,hO⟩
  · intro f hf g
    obtain ⟨G,hG,hF,hD⟩ := both g f hf
    have ⟨hP,hS⟩ := out G _ hG
    exact ⟨G,hP,hS.trans (by omega),hD,hF⟩

private noncomputable def safe (k t s : ℕ) : Finset (Table k) := by
  classical
  exact Finset.univ.filter (fun h => ∀ x,shared t s x (flipTable x h))

private noncomputable def outside (k t s : ℕ) : Finset (Table k×Table k) := by
  classical
  exact Finset.univ.filter (fun z => shared t s z.1 z.2 ∧ flipTable z.1 z.2∉safe k t s)

private theorem safe_mem {k t s : ℕ} {h : Table k} : h∈safe k t s ↔ ∀ x,shared t s x (flipTable x h) := by
  simp [safe]

private theorem outside_mem {k t s : ℕ} {z : Table k×Table k} :
    z∈outside k t s ↔ shared t s z.1 z.2 ∧ flipTable z.1 z.2∉safe k t s := by simp [outside]

private theorem safe_count {k t s : ℕ} :
    2^k*(safe k t s).card≤(jointSet k t s).card := by
  classical
  let F (x : Table k×↥(safe k t s)) : ↥(jointSet k t s) :=
    ⟨(x.1,flipTable x.1 x.2.val),joint_mem.mpr ((safe_mem.mp x.2.property) x.1)⟩
  have hI : Function.Injective F := by
    rintro ⟨x,h⟩ ⟨y,g⟩ he
    have hh : (x,flipTable x h.val)=(y,flipTable y g.val) := congrArg Subtype.val he
    obtain ⟨rfl,h'⟩ := Prod.mk.inj hh
    exact Prod.ext rfl (Subtype.ext ((flip_invol x h.val).symm.trans
      ((congrArg (flipTable x) h').trans (flip_invol x g.val))))
  simpa using Fintype.card_le_of_injective F hI

private noncomputable def extendTable {p k : ℕ} (h : Table p) : Table k :=
  fun a => if ha : a.val<p then h ⟨a.val,ha⟩ else false

private theorem short_extend {p k : ℕ} (h : Table p) : short p (extendTable (k:=k) h) :=
  fun a ha => dif_neg (not_lt_of_ge ha)

private theorem extend_table_inj {p k : ℕ} (hp : p≤k) : Function.Injective (@extendTable p k) := by
  intro f g h
  funext a
  have he := congrFun h (Fin.castLE hp a)
  simpa [extendTable,a.isLt] using he

private theorem many_safe {p k t s : ℕ} (hp : p≤k)
    (h : ∀ g : Table k,short p g → ∀ f,shared t s f (flipTable f g)) :
    2^p≤(safe k t s).card := by
  let F (a : Table p) : ↥(safe k t s) := ⟨extendTable a,safe_mem.mpr (h _ (short_extend a))⟩
  have hf : Function.Injective F := fun a b h => extend_table_inj hp (congrArg Subtype.val h)
  simpa using Fintype.card_le_of_injective F hf

private theorem more_outside {p k t s : ℕ} (hp : p≤k)
    (h : ∀ f : Table k,short p f → ∀ g,shared t s f g) :
    2^p*((safe k t s)ᶜ).card≤(outside k t s).card := by
  classical
  let F (x : Table p×↥((safe k t s)ᶜ)) : ↥(outside k t s) :=
    ⟨(extendTable x.1,flipTable (extendTable x.1) x.2.val),outside_mem.mpr ⟨
      h _ (short_extend x.1) _,by rw [flip_invol]; exact Finset.mem_compl.mp x.2.property⟩⟩
  have hI : Function.Injective F := by
    rintro ⟨x,h⟩ ⟨y,g⟩ he
    have hh : (extendTable x,flipTable (extendTable x) h.val)=(extendTable y,flipTable (extendTable y) g.val) :=
      congrArg Subtype.val he
    have hxy : x=y := extend_table_inj hp (congrArg Prod.fst hh)
    subst y
    exact Prod.ext rfl (Subtype.ext ((flip_invol (extendTable x) h.val).symm.trans
      ((congrArg (flipTable (extendTable x)) (congrArg Prod.snd hh)).trans (flip_invol (extendTable x) g.val))))
  rw [Finset.card_compl]
  simpa using Fintype.card_le_of_injective F hI

private theorem square_lower {m n x : ℕ} (h : 2^m≤x) (h' : n≤2*m) : 2^n≤x^2 := by
  apply (Nat.pow_le_pow_right (by omega) h').trans
  rw [Nat.mul_comm 2,pow_mul]
  exact Nat.pow_le_pow_left h 2

private theorem report_bounds (d k t : ℕ) (hd : 1≤d) (ht : 1024*d≤t) (hk : 2^(t-1)<k)
    (hk' : k≤2^t) (hB : 100000*d*t≤2^(t/(1024*d))) :
    let s := gateBudget k t
    2^k ≤ (safe k t s).card^2*2^(k/d) ∧ (safe k t s).card^2 ≤ 2^(k+k/d) ∧
      2^(3*k) ≤ (outside k t s).card^2*2^(k/d) := by
  dsimp only
  let p := supportSize d k
  let s := gateBudget k t
  let Q := logBound d k
  let S := safe k t s
  let R := outside k t s
  have hK := kt_large hd ht hk hB
  have hK' : 4≤k := by nlinarith
  have hJ : (jointSet k t s).card ≤ 2^Q := joint_count d k t hd ht hk hk' hB
  have hSafe : 2^k*S.card≤2^Q := safe_count.trans hJ
  have hD : 0 < d := by omega
  have hE : 64*(k/(64*d))≤k/d := by
    apply (Nat.le_div_iff_mul_le hD).mpr
    conv_lhs => rw [Nat.mul_comm 64,Nat.mul_assoc]
    exact Nat.div_mul_le_self _ _
  have hE' : 64*(k/(64*d))≤k := by
    have hI := Nat.div_le_self k d
    exact hE.trans hI
  have hQ : 2*Q≤3*k+k/d := by dsimp [Q,logBound]; omega
  have hQ' : Q≤2*k-1 := by dsimp [Q,logBound]; omega
  have hS : S.card≤2^(k-1) := by
    have h := hSafe.trans (Nat.pow_le_pow_right (by omega) hQ')
    have he : 2*k-1=k+(k-1) := by omega
    rw [he,pow_add] at h
    exact Nat.le_of_mul_le_mul_left h (by positivity)
  have ho : 2^(k-1)≤(Sᶜ).card := by
    classical
    rw [Finset.card_compl]
    simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    have hPow : 2^k=2*2^(k-1) := by
      conv_lhs => rw [show k=k-1+1 by omega,pow_succ,mul_comm]
    omega
  obtain ⟨hp,hp',_⟩ := support_data hd ht hK
  obtain ⟨hs,hr⟩ := lookup_shared d k t hd ht hk hk' hB
  have hLow : 2^p≤S.card := many_safe hp hs
  have hOut : 2^p*((Sᶜ).card)≤R.card := more_outside hp hr
  have hRO : 2^(p+(k-1))≤R.card := by rw [pow_add]; exact (Nat.mul_le_mul_left _ ho).trans hOut
  have hA : 2^(2*p+k/d)≤S.card^2*2^(k/d) := by
    rw [pow_add]
    exact Nat.mul_le_mul_right _ (square_lower hLow le_rfl)
  have hR : 2^(2*(p+(k-1))+k/d)≤R.card^2*2^(k/d) := by
    rw [pow_add]
    exact Nat.mul_le_mul_right _ (square_lower hRO le_rfl)
  refine ⟨(Nat.pow_le_pow_right (by omega) (show k≤2*p+k/d by omega)).trans hA,?_,
    (Nat.pow_le_pow_right (by omega) (show 3*k≤2*(p+(k-1))+k/d by omega)).trans hR⟩
  have hb : (2^k*S.card)^2≤(2^Q)^2 := Nat.pow_le_pow_left hSafe 2
  rw [mul_pow,←pow_mul,←pow_mul] at hb
  have hc : 2^(Q*2)≤2^(k*2+(k+k/d)) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hh := hb.trans hc
  rw [pow_add] at hh
  exact Nat.le_of_mul_le_mul_left hh (by positivity)

private def circuitJoined {k : ℕ} (t s : ℕ) (f g : Table k) :=
  ∃ C : Circuit, (FanInTwo C ∧ ReadsBack (t+2) C) ∧ C.size ≤ s ∧
    ∃ i j : Fin (t+2+C.size),
      (fun a => (C.wires (raw k t a)).getD i.val false) = f ∧
      (fun a => (C.wires (raw k t a)).getD j.val false) = g

private theorem circuit_join_eq {k : ℕ} (t s : ℕ) :
    @circuitJoined k t s = shared t s := by
  funext f g
  apply propext
  constructor
  · rintro ⟨⟨G,o⟩,hG,hs,i,j,hf,hg⟩
    exact ⟨G,hG,hs,⟨i.val,i.isLt,congrFun hf⟩,⟨j.val,j.isLt,congrFun hg⟩⟩
  · rintro ⟨G,hG,hs,⟨i,hi,hf⟩,⟨j,hj,hg⟩⟩
    exact ⟨⟨G,0⟩,hG,hs,⟨i,hi⟩,⟨j,hj⟩,funext hf,funext hg⟩

private noncomputable def publicSafe (k t s : ℕ) : Finset (Table k) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter (fun h => ∀ x, circuitJoined t s x (flipTable x h))

private noncomputable def publicOutside (k t s : ℕ) : Finset (Table k×Table k) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter (fun z => circuitJoined t s z.1 z.2 ∧ flipTable z.1 z.2 ∉ publicSafe k t s)

private theorem public_safe_eq (k t s : ℕ) : publicSafe k t s = safe k t s := by
  ext a
  simp only [publicSafe,safe,Finset.mem_filter,Finset.mem_univ,true_and,circuit_join_eq]

private theorem public_outside_eq (k t s : ℕ) : publicOutside k t s = outside k t s := by
  ext a
  simp only [publicOutside,outside,Finset.mem_filter,Finset.mem_univ,true_and,circuit_join_eq,public_safe_eq]

private theorem report_public (d k t : ℕ) (hd : 1 ≤ d) (ht : 1024*d ≤ t) (hk : 2^(t-1) < k)
    (hk' : k ≤ 2^t) (hB : 100000*d*t ≤ 2^(t/(1024*d))) :
    let s := gateBudget k t
    2^k ≤ (publicSafe k t s).card^2*2^(k/d) ∧ (publicSafe k t s).card^2 ≤ 2^(k+k/d) ∧
      2^(3*k) ≤ (publicOutside k t s).card^2*2^(k/d) := by
  simpa only [public_safe_eq,public_outside_eq] using report_bounds d k t hd ht hk hk' hB

end PEqualNP.Outside.L_lib_1677_aux

theorem PEqualNP.Outside.L_lib_1677 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ d : Nat, 1 ≤ d → ∃ K : Nat, ∀ k t : Nat, K ≤ k → 2^(t-1) < k → k ≤ 2^t →
  let s := 3*k/(2*t)
  let raw := fun a : Fin k => List.ofFn (fun j : Fin t => a.val.testBit j.val) ++ [false,true]
  let legal := fun C : PEqualNP.CircuitLowerBounds.Circuit =>
    PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (t+2) C
  let atWire := fun (C : PEqualNP.CircuitLowerBounds.Circuit) (i : Fin (t+2+C.size))
      (a : Fin k) => (C.wires (raw a)).getD i.val false
  let joined := fun (f g : Fin k → Bool) =>
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, legal C ∧ C.size ≤ s ∧
      ∃ i j, atWire C i = f ∧ atWire C j = g
  let names : Finset (Fin k → Bool) := Finset.univ
  let pairs : Finset ((Fin k → Bool) × (Fin k → Bool)) := Finset.univ
  let shift := fun (x h : Fin k → Bool) (i : Fin k) => Bool.xor (x i) (h i)
  let safe := names.filter (fun h => ∀ x, joined x (shift x h))
  let outside := pairs.filter (fun z => joined z.1 z.2 ∧ shift z.1 z.2 ∉ safe)
  2^k ≤ safe.card^2 * 2^(k/d) ∧ safe.card^2 ≤ 2^(k+k/d) ∧
    2^(3*k) ≤ outside.card^2 * 2^(k/d) := by
  intro d hd
  obtain ⟨K,hK⟩ := PEqualNP.Outside.L_lib_1677_aux.large_params d hd
  refine ⟨K,?_⟩
  intro k t h hk hk'
  obtain ⟨ht,hB⟩ := hK k t h hk hk'
  exact PEqualNP.Outside.L_lib_1677_aux.report_public d k t hd ht hk hk' hB
