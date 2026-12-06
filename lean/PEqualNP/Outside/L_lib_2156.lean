import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2156_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

private def inc (x y : List Bool) : Prop := ∀ i, x.getD i false = true → y.getD i false = true

private lemma get_right {x y : List Bool} {i : ℕ} (h : x.length ≤ i) :
    (x++y).getD i false = y.getD (i-x.length) false := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right h]

private lemma inc_append {x y a b : List Bool} (h : x.length = y.length) :
    inc (x++a) (y++b) ↔ inc x y ∧ inc a b := by
  constructor
  · intro H
    constructor
    · intro i hi
      by_cases e : i < x.length
      · have e' : i < y.length := h ▸ e
        simpa only [List.getD_append _ _ _ _ e,List.getD_append _ _ _ _ e'] using H i
          (by simpa only [List.getD_append _ _ _ _ e] using hi)
      · rw [List.getD_eq_default _ _ (by omega)] at hi
        contradiction
    · intro i hi
      have e : x.length ≤ x.length+i := by omega
      have e' : y.length ≤ x.length+i := by omega
      have hA : (x++a).getD (x.length+i) false = a.getD i false := by
        rw [get_right e,Nat.add_sub_cancel_left]
      have hB : (y++b).getD (x.length+i) false = b.getD i false := by
        rw [get_right e',← h,Nat.add_sub_cancel_left]
      exact hB ▸ H _ (hA.trans hi)
  · rintro ⟨h₁,h₂⟩ i hi
    by_cases e : i < x.length
    · rw [List.getD_append _ _ _ _ e] at hi
      rw [List.getD_append _ _ _ _ (h ▸ e)]
      exact h₁ i hi
    · have ex : x.length ≤ i := by omega
      have ey : y.length ≤ i := by omega
      rw [get_right ex] at hi
      rw [get_right ey, ← h]
      exact h₂ _ hi

private lemma inc_single (a b : Bool) : inc [a] [b] ↔ (a = true → b = true) := by
  constructor
  · intro h
    exact h 0
  · intro h i
    cases i with
    | zero => exact h
    | succ i => simp

private lemma inc_ofFn {n : ℕ} (x y : Fin n → Bool) :
    inc (List.ofFn x) (List.ofFn y) ↔ ∀ i, x i = true → y i = true := by
  constructor
  · intro h i hi
    have hb : i.val < (List.ofFn x).length := by simp
    have hc : i.val < (List.ofFn y).length := by simp
    simpa [List.getD_eq_getElem _ _ hc] using h i.val
      (by simpa [List.getD_eq_getElem _ _ hb] using hi)
  · intro h i hi
    by_cases hb : i < n
    · have hX : i < (List.ofFn x).length := by simpa using hb
      have hY : i < (List.ofFn y).length := by simpa using hb
      rw [List.getD_eq_getElem _ _ hX,List.getElem_ofFn] at hi
      rw [List.getD_eq_getElem _ _ hY,List.getElem_ofFn]
      exact h ⟨i,hb⟩ hi
    · rw [List.getD_eq_default _ _ (by simp; omega)] at hi
      contradiction

private abbrev wires (g : List Gate) (x : List Bool) : List Bool := Circuit.wires ⟨g,0⟩ x

private lemma wappend (p q : List Gate) (x : List Bool) :
    wires (p++q) x = wires q (wires p x) := by simp [Circuit.wires,List.foldl_append]

private lemma vlength (g : List Gate) (x : List Bool) : (wires g x).length = x.length+g.length := by
  induction g generalizing x with
  | nil => simp [Circuit.wires]
  | cons a g ih =>
    change (wires g (x++[_])).length = _
    rw [ih]
    simp
    omega

private lemma egate (g : Gate) {x y : List Bool}
    (h : g.op = .and ∨ g.op = .or) (hxy : inc x y) :
    g.op.eval (g.inputs.map (x.getD · false)) = true →
    g.op.eval (g.inputs.map (y.getD · false)) = true := by
  rcases h with h | h <;> rw [h] <;> simp [GateOp.eval,List.all_eq_true,List.any_eq_true]
  · exact fun h i hi => hxy i (h i hi)
  · intro i hi h
    exact ⟨i,hi,hxy i h⟩

private lemma wires_inc (g : List Gate) (h : ∀ a ∈ g, a.op = .and ∨ a.op = .or)
    {x y : List Bool} (hl : x.length=y.length) (hxy : inc x y) :
    inc (wires g x) (wires g y) := by
  induction g generalizing x y with
  | nil => exact hxy
  | cons a g ih =>
    apply ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    · simp [hl]
    · exact (inc_append hl).2 ⟨hxy,(inc_single _ _).2 (egate a (h a (by simp)) hxy)⟩

private lemma old_wire (g : List Gate) (x : List Bool) (i : ℕ) (h : i < x.length) :
    (wires g x).getD i false = x.getD i false := by
  induction g generalizing x with
  | nil => rfl
  | cons a g ih =>
    change (wires g (x++[_])).getD i false = _
    rw [ih _ (by simp; omega),List.getD_append _ _ _ _ h]

private def good (N : ℕ) (g : List Gate) :=
  Monotone2 ⟨g,0⟩ ∧ ReadsBack N ⟨g,0⟩

private lemma good_push {N : ℕ} {p : List Gate} (h : good N p) (g : Gate)
    (ho : g.op = .and ∨ g.op = .or) (hl : g.inputs.length ≤ 2)
    (hb : ∀ i ∈ g.inputs, i < N+p.length) : good N (p++[g]) := by
  refine ⟨?_,?_⟩
  · intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact h.1 z hz
    · have he : z=g := List.mem_singleton.mp hz
      subst z
      rcases ho with ho | ho <;> simp [ho,hl]
  · intro j hj i hi
    change i ∈ ((p++[g]).getD j ⟨.or,[]⟩).inputs at hi
    by_cases h' : j < p.length
    · rw [List.getD_append _ _ _ _ h'] at hi
      exact h.2 j h' i hi
    · have e : j = p.length := by simp only [List.length_append,List.length_singleton] at hj; omega
      subst j
      exact hb i (by simpa using hi)

private def Has {X : Type} (N : ℕ) (w : X → List Bool) (g : List Gate) (i : ℕ) (f : X → Bool) :=
  i < N+g.length ∧ ∀ x, (wires g (w x)).getD i false = f x

private lemma keep {X : Type} {N} {w : X → List Bool} (hw : ∀ x, (w x).length=N)
    {g i f} (h : Has N w g i f) (p : List Gate) : Has N w (g++p) i f := by
  have hi := h.1
  refine ⟨by simp only [List.length_append]; omega,?_⟩
  intro x
  have hh : i < (wires g (w x)).length := by rw [vlength,hw]; exact hi
  change (wires (g++p) (w x)).getD i false = f x
  rw [wappend,old_wire p _ _ hh]
  exact h.2 x

private lemma push {X : Type} {N} {w : X → List Bool} (hw : ∀ x, (w x).length=N)
    {p : List Gate} (h : good N p) (op : GateOp) (ho : op = .and ∨ op = .or)
    (ls : List ℕ) (hs : ls.length ≤ 2) (hb : ∀ i ∈ ls, i < N+p.length) :
    good N (p++[⟨op,ls⟩]) ∧ Has N w (p++[⟨op,ls⟩]) (N+p.length)
      (fun x => op.eval (ls.map (fun i => (wires p (w x)).getD i false))) := by
  refine ⟨good_push h _ ho hs hb,by simp,?_⟩
  intro x
  have he : (wires p (w x)).length = N+p.length := by simp [vlength,hw]
  change (wires (p++[⟨op,ls⟩]) (w x)).getD (N+p.length) false = _
  rw [wappend]
  change ((wires p (w x))++[_]).getD (N+p.length) false = _
  rw [← he,get_right (by omega)]
  simp

private lemma term {X : Type} {N} {w : X → List Bool} (hw : ∀ x, (w x).length=N)
    (p : List Gate) (hp : good N p) (t : ℕ) (ht : Has N w p t (fun _ => true))
    (ls : List ℕ) (hb : ∀ i ∈ ls, i < N) :
    ∃ q u, good N (p++q) ∧ q.length ≤ ls.length ∧
      Has N w (p++q) u (fun x => ls.all (fun i => (w x).getD i false)) := by
  induction ls with
  | nil => exact ⟨[],t,by simpa using hp,by simp,by simpa using ht⟩
  | cons i ls ih =>
    have hN := hb i (by simp)
    obtain ⟨q,u,hq,hl,hu⟩ := ih (fun j hj => hb j (List.mem_cons_of_mem _ hj))
    let g : Gate := ⟨.and,[i,u]⟩
    have hb' : ∀ j ∈ [i,u], j < N+(p++q).length := by
      have hU := hu.1
      intro j hj
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl | rfl <;> omega
    obtain ⟨hv,hh⟩ := push hw hq .and (Or.inl rfl) [i,u] (by simp) hb'
    refine ⟨q++[g],N+(p++q).length,by simpa only [List.append_assoc] using hv,
      by simp [hl],?_⟩
    refine ⟨by simp only [List.length_append,List.length_singleton]; omega,?_⟩
    intro x
    rw [← List.append_assoc,hh.2 x]
    simp only [List.map_cons,List.map_nil,List.all_cons,List.all_nil,GateOp.eval,id_eq,Bool.and_true]
    rw [old_wire (p++q) _ _ (by rw [hw]; exact hN),hu.2 x]

private noncomputable def yes (p : Prop) : Bool := @decide p (Classical.propDecidable p)

private lemma minterms {X : Type} {N : ℕ} (w : X → List Bool) (hw : ∀ x, (w x).length=N)
    (S : Finset X) (F : X → Bool) :
    ∃ g u v, good N g ∧ g.length ≤ (N+1)*S.card+2 ∧
      Has N w g N (fun _ => true) ∧
      Has N w g u (fun y => yes (∃ x ∈ S, F x = true ∧ inc (w x) (w y))) ∧
      Has N w g v (fun y => yes (∃ x ∈ S, F x = false ∧ inc (w x) (w y))) := by
  classical
  let gon : Gate := ⟨.and,[]⟩
  let goff : Gate := ⟨.or,[]⟩
  have g0 : good N [] := by simp [good,Monotone2,ReadsBack]
  obtain ⟨g1,h1⟩ := push hw g0 .and (Or.inl rfl) [] (by simp) (by simp)
  obtain ⟨g2,h2⟩ := push hw g1 .or (Or.inr rfl) [] (by simp) (by simp)
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨[gon,goff],N+1,N+1,g2,by simp,?_,?_,?_⟩
    · simpa [gon,goff,GateOp.eval] using keep hw h1 [goff]
    all_goals
      simpa [gon,goff,GateOp.eval,yes] using h2
  | insert x S hx ih =>
    obtain ⟨p,u,v,hp,hpl,ht,hu,hv⟩ := ih
    let ls := (List.range N).filter (fun i => (w x).getD i false)
    have hls : ∀ y, ls.all (fun i => (w y).getD i false) = yes (inc (w x) (w y)) := by
      intro y
      apply Bool.eq_iff_iff.mpr
      simp only [ls,yes,List.all_eq_true,List.mem_filter,List.mem_range,decide_eq_true_eq]
      constructor
      · intro h i hi
        by_cases e : i < N
        · exact h i ⟨e,hi⟩
        · rw [List.getD_eq_default _ _ (by rw [hw]; omega)] at hi
          contradiction
      · intro h i ⟨_,hi⟩
        exact h i hi
    obtain ⟨q,z,hq,hql,hz⟩ := term hw p hp N ht ls (fun i hi =>
      List.mem_range.mp (List.mem_filter.mp hi).1)
    have hqN : q.length ≤ N := hql.trans (by
      exact (List.length_filter_le _ _).trans_eq (List.length_range))
    let e := if F x then u else v
    have hE : e < N+(p++q).length := by
      unfold e
      split
      · exact (keep hw hu q).1
      · exact (keep hw hv q).1
    obtain ⟨hr,hh⟩ := push hw hq .or (Or.inr rfl) [z,e] (by simp)
      (by intro i hi; simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
          rcases hi with rfl | rfl
          · exact hz.1
          · exact hE)
    let r := (p++q)++[⟨.or,[z,e]⟩]
    let j := N+(p++q).length
    have hl : r.length ≤ (N+1)*(insert x S).card+2 := by
      simp only [r,List.length_append,List.length_singleton,Finset.card_insert_of_notMem hx,Nat.mul_succ]
      omega
    have hu' := keep hw hu (q++[⟨.or,[z,e]⟩])
    have hv' := keep hw hv (q++[⟨.or,[z,e]⟩])
    have ht' : Has N w r N (fun _ => true) := by
      simpa only [r,List.append_assoc] using keep hw ht (q++[⟨.or,[z,e]⟩])
    have hj : j < N+r.length := hh.1
    have hnew (y : X) :
        (wires r (w y)).getD j false =
          (yes (inc (w x) (w y)) || (wires (p++q) (w y)).getD e false) := by
      change (wires ((p++q)++[⟨.or,[z,e]⟩]) (w y)).getD (N+(p++q).length) false = _
      rw [hh.2 y]
      simp only [GateOp.eval,List.map_cons,List.map_nil,List.any_cons,id_eq,List.any_nil,Bool.or_false]
      have hz' : (wires (p++q) (w y)).getD z false = yes (inc (w x) (w y)) :=
        (hz.2 y).trans (hls y)
      rw [hz']
    have hprev (b : Bool) (y : X) (h : F x ≠ b) :
        yes (∃ a ∈ S, F a = b ∧ inc (w a) (w y)) =
          yes (∃ a ∈ insert x S, F a = b ∧ inc (w a) (w y)) := by
      apply Bool.eq_iff_iff.mpr
      simp [yes,Finset.mem_insert,h,exists_eq_or_imp]
    have hins (b : Bool) (y : X) (h : F x = b) :
        (yes (inc (w x) (w y)) || yes (∃ a ∈ S, F a = b ∧ inc (w a) (w y))) =
          yes (∃ a ∈ insert x S, F a = b ∧ inc (w a) (w y)) := by
      apply Bool.eq_iff_iff.mpr
      simp [yes,Finset.mem_insert,h,exists_eq_or_imp]
    cases hF : F x with
    | false =>
      refine ⟨r,u,j,hr,hl,ht',?_,?_⟩
      · refine ⟨by simpa only [r,List.append_assoc] using hu'.1,?_⟩
        intro y
        exact ((by simpa only [r,List.append_assoc] using hu'.2 y) :
          (wires r (w y)).getD u false = yes (∃ a ∈ S, F a = true ∧ inc (w a) (w y))).trans
            (hprev true y (by simp [hF]))
      · refine ⟨hj,?_⟩
        intro y
        rw [hnew,show e=v by simp [e,hF],(keep hw hv q).2 y]
        exact hins false y hF
    | true =>
      refine ⟨r,j,v,hr,hl,ht',?_,?_⟩
      · refine ⟨hj,?_⟩
        intro y
        rw [hnew,show e=u by simp [e,hF],(keep hw hu q).2 y]
        exact hins true y hF
      · refine ⟨by simpa only [r,List.append_assoc] using hv'.1,?_⟩
        intro y
        exact ((by simpa only [r,List.append_assoc] using hv'.2 y) :
          (wires r (w y)).getD v false = yes (∃ a ∈ S, F a = false ∧ inc (w a) (w y))).trans
            (hprev false y (by simp [hF]))

private abbrev Cell (n m : ℕ) := Fin n × Fin m

private noncomputable def bits {n m p q : ℕ}
    (R : Fin n → Finset (Fin p)) (T : Fin m → Finset (Fin q))
    (L : Cell n m → Bool) (x : Cell n m) : List Bool :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (List.ofFn (fun j : Fin p => decide (j ∈ R x.1))) ++
  (List.ofFn (fun j : Fin q => decide (j ∈ T x.2))) ++ [L x]

private def before {n m p q : ℕ} (R : Fin n → Finset (Fin p)) (T : Fin m → Finset (Fin q))
    (x y : Cell n m) : Prop := R x.1 ⊆ R y.1 ∧ T x.2 ⊆ T y.2

private def clean {n m p q : ℕ} (R : Fin n → Finset (Fin p)) (T : Fin m → Finset (Fin q))
    (F : Cell n m → Bool) (S : Finset (Cell n m)) :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, before R T x y → before R T y z → F x = F z → F x = F y

private def fit {n m p q : ℕ}
    (R : Fin n → Finset (Fin p)) (T : Fin m → Finset (Fin q))
    (F : Cell n m → Bool) (S : Finset (Cell n m)) (s : ℕ) :=
  ∃ (L : Cell n m → Bool) (C : Circuit), Monotone2 C ∧ ReadsBack (p+q+1) C ∧
    C.size ≤ s ∧ ∃ u < p+q+1+C.size, ∃ v < p+q+1+C.size, ∀ z ∈ S,
      (C.wires (bits R T L z)).getD u false = F z ∧
      (C.wires (bits R T L z)).getD v false = !(F z)

private lemma bits_length {n m p q : ℕ}
    (R : Fin n → Finset (Fin p)) (T : Fin m → Finset (Fin q))
    (L : Cell n m → Bool) (x : Cell n m) :
    (bits R T L x).length = p+q+1 := by simp [bits,Nat.add_assoc]

private lemma bits_inc {n m p q : ℕ}
    (R : Fin n → Finset (Fin p)) (T : Fin m → Finset (Fin q))
    (L : Cell n m → Bool) (x y : Cell n m) :
    inc (bits R T L x) (bits R T L y) ↔ before R T x y ∧ (L x = true → L y = true) := by
  unfold bits
  rw [inc_append (by simp),inc_append (by simp),inc_ofFn,inc_ofFn,inc_single]
  simp only [decide_eq_true_eq]
  rfl

private lemma necessary {n m p q : ℕ}
    {R : Fin n → Finset (Fin p)} {T : Fin m → Finset (Fin q)}
    {F : Cell n m → Bool} {S : Finset (Cell n m)} {s : ℕ}
    (h : fit R T F S s) : clean R T F S := by
  obtain ⟨L,C,hM,_,_,u,_,v,_,hV⟩ := h
  have op (g) (hg : g ∈ C.gates) : g.op = .and ∨ g.op = .or := by
    simpa using (hM g hg).1
  have forbid (x : Cell n m) (hx : x ∈ S) (y : Cell n m) (hy : y ∈ S)
      (hxy : before R T x y) (hne : F x ≠ F y) :
      L x = true ∧ L y = false := by
    have h' : ¬(L x = true → L y = true) := by
      intro hh
      have hi := wires_inc C.gates op
        ((bits_length R T L x).trans (bits_length R T L y).symm)
        ((bits_inc R T L x y).2 ⟨hxy,hh⟩)
      have ha := hi u
      have hb := hi v
      change ((C.wires (bits R T L x)).getD u false = true →
        (C.wires (bits R T L y)).getD u false = true) at ha
      change ((C.wires (bits R T L x)).getD v false = true →
        (C.wires (bits R T L y)).getD v false = true) at hb
      rw [(hV x hx).1,(hV y hy).1] at ha
      rw [(hV x hx).2,(hV y hy).2] at hb
      cases ha' : F x <;> cases hb' : F y <;> simp_all
    cases ea : L x <;> cases eb : L y <;> simp_all
  intro x hx y hy z hz e₁ e₂ eq
  by_contra hne
  have hn : F y ≠ F z := fun e => hne (eq.trans e.symm)
  have h' := (forbid x hx y hy e₁ hne).2
  simp [(forbid y hy z hz e₂ hn).1] at h'

private lemma sufficient {n m p q : ℕ}
    {R : Fin n → Finset (Fin p)} {T : Fin m → Finset (Fin q)}
    {F : Cell n m → Bool} {S : Finset (Cell n m)}
    (h : clean R T F S) : fit R T F S ((p+q+2)*S.card+2) := by
  classical
  let L (x : Cell n m) := decide (∃ y ∈ S, before R T x y ∧ F x ≠ F y)
  have agree (x : Cell n m) (hx : x ∈ S) (y : Cell n m) (hy : y ∈ S)
      (he : inc (bits R T L x) (bits R T L y)) : F x = F y := by
    obtain ⟨hxy,hl⟩ := (bits_inc R T L x y).1 he
    by_contra hne
    have hL : L x = true := decide_eq_true ⟨y,hy,hxy,hne⟩
    obtain ⟨z,hz,hyz,hh⟩ := of_decide_eq_true (hl hL)
    have e : F x = F z := by
      cases f₁ : F x <;> cases f₂ : F y <;> cases f₃ : F z <;> simp_all
    exact hne (h x hx y hy z hz hxy hyz e)
  obtain ⟨g,u,v,hg,hs,_,hu,hv⟩ :=
    minterms (bits R T L) (bits_length R T L) S F
  refine ⟨L,⟨g,0⟩,hg.1,hg.2,hs,u,hu.1,v,hv.1,?_⟩
  intro y hy
  have e (b : Bool) :
      yes (∃ x ∈ S, F x = b ∧ inc (bits R T L x) (bits R T L y)) = decide (F y = b) := by
    unfold yes
    apply decide_eq_decide.mpr
    constructor
    · rintro ⟨x,hx,he,hi⟩
      exact (agree x hx y hy hi).symm.trans he
    · intro hf
      exact ⟨y,hy,hf,fun _ h => h⟩
  constructor
  · exact (hu.2 y).trans ((e true).trans (by cases F y <;> rfl))
  · exact (hv.2 y).trans ((e false).trans (by cases F y <;> rfl))

private def width (n : ℕ) := n.choose (n/2)

private def two (n : ℕ) := width n + n.choose (n/2+1)

private def layer (n k : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powersetCard k

private lemma layer_mem {n k : ℕ} {u : Finset (Fin n)} :
    u ∈ layer n k ↔ u.card = k := by simp [layer]

private lemma layer_card (n k : ℕ) : (layer n k).card = n.choose k := by simp [layer]

private lemma mono_choose (n a b : ℕ) (h : a ≤ b) (hb : b ≤ n/2) :
    n.choose a ≤ n.choose b := by
  induction h with
  | refl => rfl
  | @step b h ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

private lemma offcenter (n k : ℕ) (hn : 0 < n) (hk : k ≤ n) (he : k ≠ n/2) :
    n.choose k ≤ n.choose (n/2+1) := by
  rw [← Nat.choose_symm (show n/2+1 ≤ n by omega)]
  by_cases hl : k ≤ n/2
  · exact mono_choose n k _ (by omega) (by omega)
  · rw [← Nat.choose_symm hk]
    exact mono_choose n _ _ (by omega) (by omega)

private def short {n : ℕ} (S : Finset (Finset (Fin n))) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ⊆ b → b ⊆ c → a=b ∨ b=c

private lemma short_card {n : ℕ} (S : Finset (Finset (Fin n))) (hS : short S) :
    S.card ≤ two n := by
  classical
  by_cases hn : n = 0
  · subst n
    simpa [two,width] using Finset.card_le_univ S
  · let A := n.choose (n/2)
    let B := n.choose (n/2+1)
    let a : ℚ := A
    let b : ℚ := B
    have ha : 0 < a := by
      change (0 : ℚ) < (n.choose (n/2) : ℚ)
      exact_mod_cast Nat.choose_pos (show n/2 ≤ n by omega)
    have hb : 0 < b := by
      change (0 : ℚ) < (n.choose (n/2+1) : ℚ)
      exact_mod_cast Nat.choose_pos (show n/2+1 ≤ n by omega)
    have hab : b ≤ a := by
      change (n.choose (n/2+1) : ℚ) ≤ (n.choose (n/2) : ℚ)
      exact_mod_cast Nat.choose_le_middle (n/2+1) n
    let wt (x : Finset (Fin n)) : ℚ := ((n.choose x.card : ℕ) : ℚ)⁻¹
    let lo := S.filter (fun x => ¬∃ y ∈ S, y ⊆ x ∧ y ≠ x)
    let hi := S \ lo
    have hlo : IsAntichain (· ⊆ ·) (lo : Set (Finset (Fin n))) := by
      intro u hu v hv hne hsub
      exact (Finset.mem_filter.mp hv).2 ⟨u,(Finset.mem_filter.mp hu).1,hsub,hne⟩
    have hhi : IsAntichain (· ⊆ ·) (hi : Set (Finset (Fin n))) := by
      intro u hu v hv hne hsub
      obtain ⟨hus,hul⟩ := Finset.mem_sdiff.mp hu
      have hvs := (Finset.mem_sdiff.mp hv).1
      have h : ∃ w ∈ S, w ⊆ u ∧ w ≠ u := by
        by_contra h
        exact hul (Finset.mem_filter.mpr ⟨hus,h⟩)
      obtain ⟨w,hws,hw,hnu⟩ := h
      exact (hS w hws u hus v hvs hw hsub).elim hnu hne
    have hlm : ∑ x ∈ lo, wt x ≤ 1 := by
      simpa [wt] using Finset.lubell_yamamoto_meshalkin_inequality_sum_inv_choose (𝕜 := ℚ) hlo
    have hhm : ∑ x ∈ hi, wt x ≤ 1 := by
      simpa [wt] using Finset.lubell_yamamoto_meshalkin_inequality_sum_inv_choose (𝕜 := ℚ) hhi
    have hwt : ∑ x ∈ S, wt x ≤ 2 := by
      have hsub : lo ⊆ S := Finset.filter_subset _ _
      have he := Finset.sum_sdiff (f := wt) hsub
      change (∑ x ∈ hi, wt x) + (∑ x ∈ lo, wt x) = ∑ x ∈ S, wt x at he
      linarith
    let M := S.filter (fun x => x.card = n/2)
    have hM : M.card ≤ A := by
      change M.card ≤ n.choose (n/2)
      rw [← layer_card n (n/2)]
      exact Finset.card_le_card fun x hx => layer_mem.mpr (Finset.mem_filter.mp hx).2
    have hnon : 0 ≤ 1 - b/a :=
      sub_nonneg.mpr ((div_le_iff₀ ha).2 (by simpa using hab))
    have hsum : (S.card : ℚ) ≤ b*2 + a*(1-b/a) := by
      calc
        (S.card : ℚ) = ∑ _x ∈ S, (1:ℚ) := by simp
        _ ≤ ∑ x ∈ S, (b*wt x + if x.card = n/2 then 1-b/a else 0) := by
          apply Finset.sum_le_sum
          intro x hx
          by_cases he : x.card = n/2
          · simp [he,wt,a,A,div_eq_mul_inv]
          · have hxle := offcenter n x.card (by omega) (by simpa using x.card_le_univ) he
            have hpos : (0 : ℚ) < n.choose x.card := by
              exact_mod_cast Nat.choose_pos (show x.card ≤ n by simpa using x.card_le_univ)
            simp only [he,ite_false,add_zero,wt,← div_eq_mul_inv]
            exact (le_div_iff₀ hpos).2 (by simpa [b,B] using (show (n.choose x.card : ℚ) ≤ B by exact_mod_cast hxle))
        _ = b*(∑ x ∈ S, wt x) + (M.card : ℚ)*(1-b/a) := by
          rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_filter]
          simp [M] <;> ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hwt hb.le)
          (mul_le_mul_of_nonneg_right (by
            change (M.card : ℚ) ≤ (A : ℚ)
            exact_mod_cast hM) hnon)
    have he : b*2+a*(1-b/a) = a+b := by field_simp; ring
    rw [he] at hsum
    change (S.card : ℚ) ≤ (A : ℚ)+(B : ℚ) at hsum
    exact_mod_cast hsum

private def shortProd {n m p q : ℕ}
    (R : Fin n → Finset (Fin p)) (T : Fin m → Finset (Fin q)) :=
  ∀ x y z, before R T x y → before R T y z → x=y ∨ y=z

private lemma universal_ival {n m p q : ℕ}
    (R : Fin n → Finset (Fin p)) (T : Fin m → Finset (Fin q)) :
    (∀ F, fit R T F Finset.univ ((p+q+2)*n*m+2)) ↔ shortProd R T := by
  classical
  constructor
  · intro hf x y z hxy hyz
    by_contra! hn
    let F (w : Cell n m) := decide (w=y)
    have h := necessary (hf F) x (Finset.mem_univ _) y (Finset.mem_univ _) z (Finset.mem_univ _)
      hxy hyz
    simp [F,hn.1,Ne.symm hn.2] at h
  · intro h F
    have h' : clean R T F Finset.univ := by
      intro x _ y _ z _ hxy hyz hx
      rcases h x y z hxy hyz with e | e
      · exact congrArg F e
      · exact hx.trans (congrArg F e).symm
    simpa [Nat.mul_assoc] using sufficient h'

private lemma family_short {n p : ℕ} (R : Fin n → Finset (Fin p))
    (h : ∀ a b c, R a ⊆ R b → R b ⊆ R c → a=b ∨ b=c) :
    short (Finset.univ.image R) := by
  intro u hu v hv w hw huv hvw
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hw
  exact (h a b c huv hvw).imp (congrArg R) (congrArg R)

private lemma family_anti {n p : ℕ} (R : Fin n → Finset (Fin p))
    (h : ∀ a b, R a ⊆ R b → a=b) :
    IsAntichain (· ⊆ ·) (Finset.univ.image R : Set (Finset (Fin p))) := by
  intro u hu v hv hne hsub
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hv
  exact hne (congrArg R (h a b hsub))

private lemma short_limits {n m p q : ℕ} (hn : 0 < n) (hm : 0 < m)
    (R : Fin n → Finset (Fin p)) (T : Fin m → Finset (Fin q)) (h : shortProd R T) :
    (n ≤ width p ∧ m ≤ two q) ∨ (n ≤ two p ∧ m ≤ width q) := by
  classical
  let i₀ : Fin n := ⟨0,hn⟩
  let j₀ : Fin m := ⟨0,hm⟩
  have hR (a b c) (hab : R a ⊆ R b) (hbc : R b ⊆ R c) : a=b ∨ b=c :=
    (h (a,j₀) (b,j₀) (c,j₀) ⟨hab,le_rfl⟩ ⟨hbc,le_rfl⟩).imp
      (congrArg Prod.fst) (congrArg Prod.fst)
  have hT (a b c) (hab : T a ⊆ T b) (hbc : T b ⊆ T c) : a=b ∨ b=c :=
    (h (i₀,a) (i₀,b) (i₀,c) ⟨le_rfl,hab⟩ ⟨le_rfl,hbc⟩).imp
      (congrArg Prod.snd) (congrArg Prod.snd)
  have injR : Function.Injective R := fun a b he =>
    (hR a b a (by rw [he]) (by rw [he])).elim id Eq.symm
  have injT : Function.Injective T := fun a b he =>
    (hT a b a (by rw [he]) (by rw [he])).elim id Eq.symm
  have rcard : (Finset.univ.image R).card = n := by simp [Finset.card_image_of_injective _ injR]
  have tcard : (Finset.univ.image T).card = m := by simp [Finset.card_image_of_injective _ injT]
  by_cases hR' : ∀ a b, R a ⊆ R b → a=b
  · left
    have ha := (family_anti R hR').sperner
    have hs := short_card _ (family_short T hT)
    simpa [rcard,tcard,width] using And.intro ha hs
  · right
    push Not at hR'
    obtain ⟨a,b,hs,hne⟩ := hR'
    have hT' (c d) (hcd : T c ⊆ T d) : c=d := by
      rcases h (a,c) (b,c) (b,d) ⟨hs,le_rfl⟩ ⟨le_rfl,hcd⟩ with e | e
      · exact (hne (congrArg Prod.fst e)).elim
      · exact congrArg Prod.snd e
    have ha := (family_anti T hT').sperner
    have hs' := short_card _ (family_short R hR)
    simpa [rcard,tcard,width] using And.intro hs' ha

private lemma emb_finset {n p : ℕ} (S : Finset (Finset (Fin p))) (h : n ≤ S.card) :
    ∃ R : Fin n → Finset (Fin p), Function.Injective R ∧ ∀ x, R x ∈ S := by
  let e := (Fin.castLEEmb h).trans S.equivFin.symm.toEmbedding
  exact ⟨fun i => (e i).val,fun i j eq => e.injective (Subtype.ext eq),fun i => (e i).property⟩

private lemma has_anti {n p : ℕ} (h : n ≤ width p) :
    ∃ R : Fin n → Finset (Fin p), ∀ a b, R a ⊆ R b → a=b := by
  obtain ⟨R,hi,hmem⟩ := emb_finset (layer p (p/2)) (by simpa [layer_card,width] using h)
  refine ⟨R,fun a b hs => hi (Finset.eq_of_subset_of_card_le hs ?_)⟩
  rw [layer_mem.mp (hmem a),layer_mem.mp (hmem b)]

private lemma has_short {n p : ℕ} (h : n ≤ two p) :
    ∃ R : Fin n → Finset (Fin p), ∀ a b c, R a ⊆ R b → R b ⊆ R c → a=b ∨ b=c := by
  let S := layer p (p/2) ∪ layer p (p/2+1)
  have hd : Disjoint (layer p (p/2)) (layer p (p/2+1)) := by
    apply Finset.disjoint_left.mpr
    intro u h₁ h₂
    have he := (layer_mem.mp h₁).symm.trans (layer_mem.mp h₂)
    omega
  have hcard : S.card = two p := by
    unfold S two width
    rw [Finset.card_union_of_disjoint hd,layer_card,layer_card]
  obtain ⟨R,hi,hmem⟩ := emb_finset S (hcard ▸ h)
  have hval (i : Fin n) : (R i).card = p/2 ∨ (R i).card = p/2+1 := by
    simpa [S,layer_mem] using hmem i
  refine ⟨R,?_⟩
  intro a b c hab hbc
  by_cases h₁ : (R b).card ≤ (R a).card
  · exact Or.inl (hi (Finset.eq_of_subset_of_card_le hab h₁))
  · right
    apply hi (Finset.eq_of_subset_of_card_le hbc _)
    rcases hval a with ha | ha <;> rcases hval b with hb | hb <;> rcases hval c with hc | hc <;> omega

private lemma choose_codes {n m p q : ℕ}
    (h : (n ≤ width p ∧ m ≤ two q) ∨ (n ≤ two p ∧ m ≤ width q)) :
    ∃ (R : Fin n → Finset (Fin p)) (T : Fin m → Finset (Fin q)), shortProd R T := by
  rcases h with ⟨hR,hT⟩ | ⟨hR,hT⟩
  · obtain ⟨R,hr⟩ := has_anti hR
    obtain ⟨T,ht⟩ := has_short hT
    refine ⟨R,T,?_⟩
    intro x y z hxy hyz
    rcases ht _ _ _ hxy.2 hyz.2 with ht' | ht'
    · exact Or.inl (Prod.ext (hr _ _ hxy.1) ht')
    · exact Or.inr (Prod.ext (hr _ _ hyz.1) ht')
  · obtain ⟨R,hr⟩ := has_short hR
    obtain ⟨T,ht⟩ := has_anti hT
    refine ⟨R,T,?_⟩
    intro x y z hxy hyz
    rcases hr _ _ _ hxy.1 hyz.1 with hr' | hr'
    · exact Or.inl (Prod.ext hr' (ht _ _ hxy.2))
    · exact Or.inr (Prod.ext hr' (ht _ _ hyz.2))

private lemma main (n m p q : ℕ) (hn : 0 < n) (hm : 0 < m) :
    (∀ (R : Fin n → Finset (Fin p)) (T : Fin m → Finset (Fin q)) (F : Cell n m → Bool) S,
      ((∃ s, fit R T F S s) ↔ clean R T F S) ∧
        (clean R T F S → fit R T F S ((p+q+2)*S.card+2))) ∧
    ((∃ (R : Fin n → Finset (Fin p)) (T : Fin m → Finset (Fin q)),
        ∀ F, fit R T F Finset.univ ((p+q+2)*n*m+2)) ↔
      (n ≤ width p ∧ m ≤ two q) ∨ (n ≤ two p ∧ m ≤ width q)) := by
  constructor
  · intro R T F S
    exact ⟨⟨fun ⟨s,h⟩ => necessary h,fun h => ⟨_,sufficient h⟩⟩,sufficient⟩
  · constructor
    · rintro ⟨R,T,h⟩
      exact short_limits hn hm R T ((universal_ival R T).1 h)
    · intro h
      obtain ⟨R,T,h'⟩ := choose_codes h
      exact ⟨R,T,(universal_ival R T).2 h'⟩

end PEqualNP.Outside.L_lib_2156_aux

theorem PEqualNP.Outside.L_lib_2156 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n m p q : Nat, 0 < n → 0 < m →
  let Cell := Fin n × Fin m
  let fit := fun (R : Fin n → Finset (Fin p)) (T : Fin m → Finset (Fin q))
      (F : Cell → Bool) (S : Finset Cell) (s : Nat) =>
    ∃ (L : Cell → Bool) (C : PEqualNP.CircuitLowerBounds.Circuit),
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (p+q+1) C ∧
      C.size ≤ s ∧ ∃ u < p+q+1+C.size, ∃ v < p+q+1+C.size, ∀ z ∈ S,
        let w := C.wires ((List.ofFn fun j : Fin p => decide (j ∈ R z.1)) ++
          (List.ofFn fun j : Fin q => decide (j ∈ T z.2)) ++ [L z])
        w.getD u false = F z ∧ w.getD v false = !(F z)
  let width := fun b : Nat => b.choose (b/2)
  let two := fun b : Nat => width b + b.choose (b/2+1)
  (∀ R T F S,
    let le := fun x y : Cell => R x.1 ⊆ R y.1 ∧ T x.2 ⊆ T y.2
    let clean := ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      le x y → le y z → F x = F z → F x = F y
    ((∃ s, fit R T F S s) ↔ clean) ∧
    (clean → fit R T F S ((p+q+2)*S.card+2))) ∧
  ((∃ R T, ∀ F, fit R T F Finset.univ ((p+q+2)*n*m+2)) ↔
    (n ≤ width p ∧ m ≤ two q) ∨ (n ≤ two p ∧ m ≤ width q)) := by
  dsimp
  exact PEqualNP.Outside.L_lib_2156_aux.main
