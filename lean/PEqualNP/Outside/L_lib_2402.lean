import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2402

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

private def inc (x y : List Bool) := ∀ a, x.getD a false = true → y.getD a false = true

private theorem appendInc {x y u v : List Bool} (hl : x.length = y.length) :
    inc (x ++ u) (y ++ v) ↔ inc x y ∧ inc u v := by
  constructor
  · intro h
    constructor
    · intro a ha
      by_cases hx : a < x.length
      · simpa only [List.getD_append _ _ _ _ hx, List.getD_append _ _ _ _ (hl ▸ hx)] using
          h a (by simpa only [List.getD_append _ _ _ _ hx] using ha)
      · rw [List.getD_eq_default _ _ (by omega : x.length ≤ a)] at ha
        contradiction
    · intro a ha
      simpa [List.getD_eq_getElem?_getD, List.getElem?_append_right, hl] using
        h (y.length + a) (by simpa [List.getD_eq_getElem?_getD, List.getElem?_append_right, hl] using ha)
  · rintro ⟨h,k⟩ a
    by_cases hx : a < x.length
    · simpa only [List.getD_append _ _ _ _ hx, List.getD_append _ _ _ _ (hl ▸ hx)] using h a
    · simpa [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : x.length ≤ a),
        List.getElem?_append_right (by omega : y.length ≤ a), hl] using k (a-y.length)

private theorem fnInc {p : ℕ} {f g : Fin p → Bool} :
    inc (List.ofFn f) (List.ofFn g) ↔ ∀ a, f a = true → g a = true := by
  constructor
  · intro h a
    simpa [List.getD_eq_getElem?_getD, a.isLt] using h a.val
  · intro h a
    by_cases ha : a < p
    · simpa [List.getD_eq_getElem?_getD, ha] using h ⟨a,ha⟩
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using Nat.le_of_not_lt ha :
          (List.ofFn f).length ≤ a)]

private def run (gs : List Gate) (w : List Bool) := (Circuit.mk gs 0).wires w

private theorem runMono (gs : List Gate) (ok : Monotone2 ⟨gs,0⟩) (x y : List Bool)
    (hl : x.length = y.length) (h : inc x y) : inc (run gs x) (run gs y) := by
  induction gs generalizing x y with
  | nil => exact h
  | cons g gs ih =>
    apply ih (fun a ha => ok a (List.mem_cons_of_mem _ ha)) _ _ (by simp [hl])
    apply (appendInc hl).2
    refine ⟨h, ?_⟩
    have hop := (ok g (by simp)).1
    change g.op = .and ∨ g.op = .or at hop
    intro a
    cases a with
    | succ a => simp
    | zero =>
      rcases hop with ho | ho
      · simpa [ho, GateOp.eval] using
          (fun (hx : ∀ i ∈ g.inputs, x.getD i false = true) i hi => h i (hx i hi))
      · simpa [ho, GateOp.eval] using
          (fun (hx : ∃ i ∈ g.inputs, x.getD i false = true) =>
            hx.elim fun i ⟨hi,hh⟩ => ⟨i,hi,h i hh⟩ :
              (∃ i ∈ g.inputs, x.getD i false = true) → ∃ i ∈ g.inputs, y.getD i false = true)

private theorem runLen (gs : List Gate) (x : List Bool) :
    (run gs x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp [run,Circuit.wires]
  | cons g gs ih =>
    change (run gs (x ++ [_])).length = _
    rw [ih]
    simp; omega

private abbrev Good (d : ℕ) (gs : List Gate) := Monotone2 ⟨gs,0⟩ ∧ ReadsBack d ⟨gs,0⟩

private theorem snocGood {d gs} (hg : Good d gs) (g : Gate)
    (op : g.op ∈ ({GateOp.and,GateOp.or} : Set GateOp)) (fan : g.inputs.length ≤ 2)
    (rb : ∀ i ∈ g.inputs, i < d + gs.length) : Good d (gs ++ [g]) := by
  constructor
  · intro a ha
    change a ∈ gs ++ [g] at ha
    rcases List.mem_append.mp ha with h | h
    · exact hg.1 a h
    · obtain rfl : a = g := by simpa using h
      exact ⟨op,fan⟩
  · intro j hj
    change j < (gs ++ [g]).length at hj
    by_cases h : j < gs.length
    · simpa [gateAt,List.getD_eq_getElem?_getD,List.getElem?_append_left h] using hg.2 j h
    · have eq : j = gs.length := by simp at hj; omega
      subst j
      simpa [gateAt] using rb

private inductive Expr (d : ℕ) where
  | var (i : Fin d)
  | const (v : Bool)
  | combine (conj : Bool) (a b : Expr d)

private def val {d} (x : List Bool) : Expr d → Bool
  | .var i => x.getD i false
  | .const v => v
  | .combine c a b => if c then val x a && val x b else val x a || val x b

private def Ext (d : ℕ) (gs ks : List Gate) :=
  d + gs.length ≤ d + ks.length ∧ ∀ x : List Bool, x.length = d →
    ∀ a < d + gs.length, (run ks x).getD a false = (run gs x).getD a false

private theorem transExt {d gs ks ls} (h : Ext d gs ks) (k : Ext d ks ls) : Ext d gs ls :=
  ⟨h.1.trans k.1, fun x hx a ha => (k.2 x hx a (ha.trans_le h.1)).trans (h.2 x hx a ha)⟩

private theorem addGate {d gs} (hg : Good d gs) (c : Bool) (ins : List ℕ)
    (hf : ins.length ≤ 2) (hr : ∀ a ∈ ins, a < d + gs.length) :
    ∃ ks, Good d ks ∧ Ext d gs ks ∧ ∃ t < d + ks.length,
      ∀ x : List Bool, x.length = d → (run ks x).getD t false =
        (if c then GateOp.and else GateOp.or).eval (ins.map fun a => (run gs x).getD a false) := by
  let g : Gate := ⟨if c then .and else .or, ins⟩
  have eq (x : List Bool) : run (gs ++ [g]) x = run gs x ++
      [g.op.eval (ins.map fun a => (run gs x).getD a false)] := by
    simp [run,Circuit.wires,List.foldl_append,g]
  refine ⟨_,snocGood hg g (by cases c <;> simp [g]) hf hr, ⟨by simp,?_⟩,
    d + gs.length, by simp, ?_⟩
  · intro x hx a ha
    rw [eq,List.getD_append _ _ _ _ (by simpa [runLen,hx] using ha)]
  · intro x hx
    rw [eq, ← show (run gs x).length = d + gs.length by rw [runLen,hx]]
    simp [g]

private theorem emit {d} (f : Expr d) (gs) (hg : Good d gs) :
    ∃ ks, Good d ks ∧ Ext d gs ks ∧ ∃ t < d + ks.length,
      ∀ x : List Bool, x.length = d → (run ks x).getD t false = val x f := by
  induction f generalizing gs with
  | var i =>
    refine ⟨gs,hg,⟨le_rfl,by intros; rfl⟩,i.val,by have := i.isLt; omega,?_⟩
    intro x hx
    have keep (ks : List Gate) (w : List Bool) (h : i.val < w.length) :
        (run ks w).getD i.val false = w.getD i.val false := by
      induction ks generalizing w with
      | nil => rfl
      | cons g ks ih =>
        change (run ks (w ++ [_])).getD _ _ = _
        rw [ih _ (by simp; omega), List.getD_append _ _ _ _ h]
    exact keep gs x (hx.symm ▸ i.isLt)
  | const v =>
    obtain ⟨ks,hk,he,t,ht,hw⟩ := addGate hg v [] (by decide) (by simp)
    exact ⟨ks,hk,he,t,ht,fun x hx => by rw [hw x hx]; cases v <;> rfl⟩
  | combine c a b ia ib =>
    obtain ⟨ks,hk,ek,u,hu,wu⟩ := ia gs hg
    obtain ⟨ls,hl,el,v,hv,wv⟩ := ib ks hk
    obtain ⟨rs,hr,er,t,ht,wt⟩ := addGate hl c [u,v] (by simp) (by
      simpa using And.intro (hu.trans_le el.1) hv)
    refine ⟨rs,hr,transExt (transExt ek el) er,t,ht,fun x hx => ?_⟩
    simp only [wt x hx,List.map_cons,List.map_nil,el.2 x hx u hu,wu x hx,wv x hx]
    cases c <;> simp [val,GateOp.eval]

private theorem bank {d : ℕ} {α : Type} [DecidableEq α] (F : α → Expr d) (s : Finset α) :
    ∃ gs, Good d gs ∧ ∃ tap : α → ℕ, ∀ h ∈ s, tap h < d + gs.length ∧
      ∀ x : List Bool, x.length = d → (run gs x).getD (tap h) false = val x (F h) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨[],⟨?_,?_⟩,fun _ => 0,by simp⟩
    · intro g hg; cases hg
    · intro j hj; cases hj
  | insert a s ha ih =>
    obtain ⟨gs,hg,t,ht⟩ := ih
    obtain ⟨ks,hk,ek,u,hu,wu⟩ := emit (F a) gs hg
    refine ⟨ks,hk,Function.update t a u,?_⟩
    intro h hh
    rcases Finset.mem_insert.mp hh with rfl | hs
    · simpa using And.intro hu wu
    · have hn : h ≠ a := fun e => ha (e ▸ hs)
      rw [Function.update_of_ne hn]
      obtain ⟨hb,hw⟩ := ht h hs
      exact ⟨hb.trans_le ek.1,fun x hx => (ek.2 x hx _ hb).trans (hw x hx)⟩

private def foldE {d} (c : Bool) (l : List (Expr d)) :=
  l.foldr (Expr.combine c) (.const c)

private theorem fold_and {d} (x) (l : List (Expr d)) :
    val x (foldE true l) = true ↔ ∀ f ∈ l, val x f = true := by
  induction l with
  | nil => simp [foldE,val]
  | cons a l ih => simpa [foldE,val] using and_congr_right (fun _ : val x a = true => ih)

private theorem fold_or {d} (x) (l : List (Expr d)) :
    val x (foldE false l) = true ↔ ∃ f ∈ l, val x f = true := by
  induction l with
  | nil => simp [foldE,val]
  | cons a l ih => simpa [foldE,val] using or_congr (Iff.rfl (a := val x a = true)) ih

private theorem interp {d} {α : Type} [Fintype α] (X : α → List Bool)
    (len : ∀ a, (X a).length = d) (P : α → Prop)
    (mono : ∀ a b, inc (X a) (X b) → P a → P b) :
    ∃ f : Expr d, ∀ a, val (X a) f = true ↔ P a := by
  classical
  let term (a : α) : Expr d := foldE true (((Finset.univ.filter
      (fun i : Fin d => (X a).getD i false = true)).toList).map Expr.var)
  have spec (a b : α) : val (X b) (term a) = true ↔ inc (X a) (X b) := by
    simp only [term,fold_and,List.mem_map,Finset.mem_toList,Finset.mem_filter,
      Finset.mem_univ,true_and,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂]
    constructor
    · intro h i hi
      by_cases hlt : i < d
      · exact h ⟨i,hlt⟩ hi
      · rw [List.getD_eq_default _ _ (by rw [len]; omega : (X a).length ≤ i)] at hi
        contradiction
    · exact fun h i hi => h i hi
  refine ⟨foldE false (((Finset.univ.filter P).toList).map term),fun b => ?_⟩
  rw [fold_or]
  constructor
  · rintro ⟨f,hf,h⟩
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hf
    exact mono a b ((spec a b).1 h) (by simpa using ha)
  · intro hb
    exact ⟨term b,List.mem_map.mpr ⟨b,by simpa using hb,rfl⟩,(spec b b).2 (fun _ => id)⟩

private def lit {p} (i : Fin p) (S : Finset (Fin p)) :=
  List.ofFn fun j : Fin p => decide (i = j ∧ j ∈ S)

private def bits {p} (S : Finset (Fin p)) := List.ofFn fun j : Fin p => decide (j ∈ S)

private theorem litInc {p} (i k : Fin p) (S T : Finset (Fin p)) :
    inc (lit i S) (lit k T) ↔ (i ∈ S → k = i ∧ i ∈ T) := by
  rw [lit,lit,fnInc]
  simp

private theorem bitsInc {p} (S T : Finset (Fin p)) : inc (bits S) (bits T) ↔ S ⊆ T := by
  rw [bits,bits,fnInc]
  simp only [decide_eq_true_eq]
  exact ⟨fun h _ => h _,fun h i => @h i⟩

private def front {n m} (R : Finset (Fin n)) (i : Fin n) (j : Fin m) :=
  lit i R ++ lit j Finset.univ

private def back {n m b} (U : Finset (Fin m)) (i : Fin n) (j : Fin m) (z : Finset (Fin b)) :=
  (lit i Finset.univ ++ lit j (Finset.univ \ U)) ++ bits z

private theorem frontInc {n m R T} (i s : Fin n) (j k : Fin m) :
    inc (front R i j) (front T s k) ↔ (i ∈ R → s = i ∧ i ∈ T) ∧ k = j := by
  simp [front,appendInc (show (lit i R).length = (lit s T).length by simp [lit]),litInc]

private theorem backInc {n m b U} (i s : Fin n) (j k : Fin m) (z t : Finset (Fin b)) :
    inc (back U i j z) (back U s k t) ↔ (s = i ∧ (j ∉ U → k = j)) ∧ z ⊆ t := by
  simp only [back,appendInc (by simp [lit] : (lit i Finset.univ ++ lit j (Finset.univ \ U)).length =
      (lit s Finset.univ ++ lit k (Finset.univ \ U)).length),
    appendInc (by simp [lit] : (lit i Finset.univ).length = (lit s Finset.univ).length),
    litInc,bitsInc,Finset.mem_univ,true_and,and_true,Finset.mem_sdiff,true_implies]
  tauto

private def highs {b} (H : Circuit) (tap : Fin b → ℕ) (x : List Bool) :=
  Finset.univ.filter fun h => (H.wires x).getD (tap h) false = false

private theorem necessary {n m b e} (A : Fin n → Fin m → Bool) (R U)
    (H M : Circuit) (tap : Fin b → ℕ) (hH : Monotone2 H) (hM : Monotone2 M)
    (correct : ∀ i j z, z ⊆ highs H tap (front R i j) →
      ((highs H tap (front R i j)) \ z).card ≤ e → M.eval (back U i j z) = A i j) :
    ∃ B : Fin m → Finset (Fin b),
      (∀ j ∈ U, (∃ i, A i j = true ∧ ∃ k, A i k = false) → e < (B j).card) ∧
      ∀ j ∈ U, ∀ k ∈ U, (∃ i, i ∉ R ∧ A i j = true ∧ A i k = false) →
        e < (B j \ B k).card := by
  classical
  let base (j : Fin m) := List.replicate n false ++ lit j Finset.univ
  let B j := highs H tap (base j)
  let C (i : Fin n) (j : Fin m) := highs H tap (front R i j)
  have leC (i : Fin n) (j : Fin m) : C i j ⊆ B j := by
    have h : inc (base j) (front R i j) := by
      apply (appendInc (by simp [lit])).2
      exact ⟨fun a => by simp [List.getD_eq_getElem?_getD,List.getElem?_replicate]; split <;> simp,
        fun _ => id⟩
    have hh := runMono H.gates hH _ _ (by simp [base,front,lit]) h
    intro t ht
    simp only [C,B,highs,Finset.mem_filter,Finset.mem_univ,true_and] at ht ⊢
    cases he : (H.wires (base j)).getD (tap t) false with
    | false => rfl
    | true => exact False.elim (Bool.noConfusion ((hh (tap t) he).symm.trans ht))
  have eqC (i : Fin n) (j : Fin m) (hi : i ∉ R) : C i j = B j := by
    have eq : lit i R = List.replicate n false := by
      apply List.ext_getElem <;> simp [lit]; grind
    simp only [C,B,front,base,eq]
  have separate (i j k) (hj : j ∈ U) (pos : A i j = true) (neg : A i k = false)
      (z) (hz : z ⊆ C i j) (ht : z ⊆ C i k) : e < (C i j \ z).card := by
    by_contra! small
    have left := (correct i j z hz small).trans pos
    have right := (correct i k (C i k) (by rfl) (by simp [C])).trans neg
    have h := runMono M.gates hM (back U i j z) (back U i k (C i k)) (by simp [back,lit,bits])
      ((backInc i i j k z (C i k)).2 ⟨⟨rfl,by simp [hj]⟩,ht⟩)
    exact Bool.noConfusion ((h M.output left).symm.trans right)
  refine ⟨B,?_,?_⟩
  · rintro j hj ⟨i,pos,k,neg⟩
    have h := separate i j k hj pos neg ∅ (by simp) (by simp)
    exact (by simpa using h : e < (C i j).card).trans_le (Finset.card_le_card (leC i j))
  · rintro j hj k hk ⟨i,hi,pos,neg⟩
    have h := separate i j k hj pos neg (C i j ∩ C i k) Finset.inter_subset_left Finset.inter_subset_right
    have eq : C i j \ (C i j ∩ C i k) = C i j \ C i k := by ext; simp
    rw [eq,eqC i j hi,eqC i k hi] at h
    exact h

private theorem sufficient {n m b e} (A : Fin n → Fin m → Bool) (R U)
    (B : Fin m → Finset (Fin b))
    (size : ∀ j ∈ U, (∃ i, A i j = true ∧ ∃ k, A i k = false) → e < (B j).card)
    (dist : ∀ j ∈ U, ∀ k ∈ U, (∃ i, i ∉ R ∧ A i j = true ∧ A i k = false) →
      e < (B j \ B k).card) :
    ∃ (H M : Circuit) (tap : Fin b → ℕ), Monotone2 H ∧ Monotone2 M ∧
      ReadsBack (n+m) H ∧ ReadsBack (n+m+b) M ∧ (∀ h, tap h < n+m+H.size) ∧
      M.output < n+m+b+M.size ∧ ∀ i j z, z ⊆ highs H tap (front R i j) →
        (highs H tap (front R i j) \ z).card ≤ e → M.eval (back U i j z) = A i j := by
  classical
  let C i j := if j ∈ U ∧ (i ∉ R ∨ A i j = true) then B j else ∅
  let X (a : Fin n × Fin m) := front R a.1 a.2
  have fl (a) : (X a).length = n+m := by simp [X,front,lit]
  have expr (h : Fin b) := interp X fl (fun a => h ∉ C a.1 a.2) (by
    rintro ⟨i,j⟩ ⟨s,k⟩ hle
    obtain ⟨hr,rfl⟩ := (frontInc i s j k).1 hle
    dsimp only
    by_cases hi : i ∈ R
    · obtain rfl := (hr hi).1
      exact id
    · simp [C,hi]
      grind)
  choose F hF using expr
  obtain ⟨gs,hg,tap,ht⟩ := bank F Finset.univ
  let H : Circuit := ⟨gs,0⟩
  have eqHigh (i j) : highs H tap (front R i j) = C i j := by
    ext h
    simp only [highs,Finset.mem_filter,Finset.mem_univ,true_and]
    have hw := (ht h (Finset.mem_univ _)).2 (X (i,j)) (fl _)
    change (run gs (X (i,j))).getD (tap h) false = false ↔ _
    rw [hw]
    have hh := hF h (i,j)
    dsimp only at hh
    cases hv : val (X (i,j)) (F h) <;> simp_all
  let Sample := {a : Fin n × Fin m × Finset (Fin b) //
    a.2.2 ⊆ C a.1 a.2.1 ∧ (C a.1 a.2.1 \ a.2.2).card ≤ e}
  let Y (a : Sample) := back U a.val.1 a.val.2.1 a.val.2.2
  have yl (a) : (Y a).length = n+m+b := by simp [Y,back,lit,bits,Nat.add_assoc]
  obtain ⟨f,hf⟩ := interp Y yl (fun a => A a.val.1 a.val.2.1 = true) (by
    rintro ⟨⟨i,j,z⟩,hz,hl⟩ ⟨⟨s,k,t⟩,ht,hl'⟩ hle pos
    obtain ⟨⟨he,vis⟩,sub⟩ := (backInc i s j k z t).1 hle
    subst s
    change A i j = true at pos
    change A i k = true
    by_contra bad
    have neg : A i k = false := Bool.eq_false_iff.mpr bad
    have hj : j ∈ U := by
      by_contra h
      exact bad ((vis h).symm ▸ pos)
    have cj : C i j = B j := by simp [C,hj,pos]
    change (C i j \ z).card ≤ e at hl
    rw [cj] at hl
    have zsub : z ⊆ C i k := sub.trans ht
    by_cases hk : k ∈ U ∧ i ∉ R
    · have ck : C i k = B k := by simp [C,hk.1,hk.2]
      rw [ck] at zsub
      have hd := dist j hj k hk.1 ⟨i,hk.2,pos,neg⟩
      have diff : B j \ B k ⊆ B j \ z := by
        intro h hh
        obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp hh
        exact Finset.mem_sdiff.mpr ⟨hm,fun hz => hn (zsub hz)⟩
      exact (not_lt_of_ge ((Finset.card_le_card diff).trans hl)) hd
    · have ck : C i k = ∅ := by simp [C,neg,hk]
      rw [ck,Finset.subset_empty] at zsub
      have hs := size j hj ⟨i,pos,k,neg⟩
      simp [zsub,not_le_of_gt hs] at hl)
  obtain ⟨ks,hk,_,o,ho,hw⟩ := emit f [] (by
    constructor
    · intro g hg; cases hg
    · intro j hj; cases hj)
  refine ⟨H,⟨ks,o⟩,tap,hg.1,hk.1,hg.2,hk.2,fun h => (ht h (Finset.mem_univ _)).1,ho,?_⟩
  intro i j z hz hl
  rw [eqHigh] at hz hl
  let a : Sample := ⟨(i,j,z),hz,hl⟩
  change (run ks (Y a)).getD o false = A i j
  rw [hw _ (yl a)]
  exact Bool.eq_iff_iff.mpr (hf a)

end PEqualNP.Outside.L_lib_2402

open PEqualNP.Outside.L_lib_2402

theorem PEqualNP.Outside.L_lib_2402 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n m e : ℕ) (A : Fin n → Fin m → Bool) (R : Finset (Fin n)) (U : Finset (Fin m)),
  let lit := fun (p : ℕ) (i : Fin p) (S : Finset (Fin p)) =>
    List.ofFn fun j : Fin p => decide (i = j ∧ j ∈ S)
  let fits := fun (b : ℕ) =>
    ∃ (H M : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin b → ℕ),
      PEqualNP.MetaComplexity.Monotone2 H ∧ PEqualNP.MetaComplexity.Monotone2 M ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m) H ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m+b) M ∧
      (∀ h, tap h < n+m+H.size) ∧ M.output < n+m+b+M.size ∧
      ∀ i j, let w := H.wires (lit n i R ++ lit m j Finset.univ)
             let high := Finset.univ.filter (fun h : Fin b => w.getD (tap h) false = false)
             ∀ z : Finset (Fin b), z ⊆ high → (high \ z).card ≤ e →
               M.eval ((lit n i Finset.univ ++ lit m j (Finset.univ \ U)) ++
                 List.ofFn (fun h : Fin b => decide (h ∈ z))) = A i j
  ∀ b, fits b ↔ ∃ B : Fin m → Finset (Fin b),
    (∀ j ∈ U, (∃ i, A i j = true ∧ ∃ k, A i k = false) → e < (B j).card) ∧
    ∀ j ∈ U, ∀ k ∈ U, (∃ i, i ∉ R ∧ A i j = true ∧ A i k = false) →
      e < (B j \ B k).card) := by
  classical
  intro n m e A R U
  dsimp only
  intro b
  constructor
  · rintro ⟨H,M,tap,hH,hM,_,_,_,_,hc⟩
    convert! necessary (e := e) A R U H M tap hH hM (by
      unfold highs front back lit bits
      convert! hc using 0; congr!) using 0; congr!
  · rintro ⟨B,hs,hd⟩
    have h := sufficient A R U B hs (by convert! hd using 0; congr!)
    unfold highs front back lit bits at h
    convert! h using 0; congr!
