import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2313.CircuitPart
open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
open Classical
open PEqualNP.NotBracket

def W (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = W C.gates x := rfl

theorem W_concat (gs : List Gate) (g : Gate) (x : List Bool) :
    W (gs ++ [g]) x = W gs x ++ [g.op.eval (g.inputs.map fun i => (W gs x).getD i false)] := by
  simp [W, List.foldl_append]

theorem W_length (gs : List Gate) (x : List Bool) : (W gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [W]
  | append_singleton gs g ih => rw [W_concat]; simp [ih]; omega

theorem W_prefix (A B : List Gate) (x : List Bool) : ∃ T, W (A ++ B) x = W A x ++ T := by
  induction B using List.reverseRecOn with
  | nil => exact ⟨[], by simp⟩
  | append_singleton B g ih =>
    obtain ⟨T, hT⟩ := ih
    refine ⟨T ++ [g.op.eval (g.inputs.map fun i => (W (A ++ B) x).getD i false)], ?_⟩
    rw [← List.append_assoc, W_concat, hT, List.append_assoc]

theorem W_getD_prefix (A B : List Gate) (x : List Bool) (i : Nat) (hi : i < x.length + A.length) :
    (W (A ++ B) x).getD i false = (W A x).getD i false := by
  obtain ⟨T, hT⟩ := W_prefix A B x
  have h : i < (W A x).length := by rw [W_length]; exact hi
  rw [hT, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem W_input (A : List Gate) (x : List Bool) (i : Nat) (hi : i < x.length) :
    (W A x).getD i false = x.getD i false := by
  have := W_getD_prefix [] A x i (by simpa using hi)
  simpa [W] using this

theorem W_last (A : List Gate) (g : Gate) (x : List Bool) :
    (W (A ++ [g]) x).getD (x.length + A.length) false =
      g.op.eval (g.inputs.map fun i => (W A x).getD i false) := by
  rw [W_concat, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [W_length]), W_length]
  simp

theorem W_beyond (A : List Gate) (x : List Bool) (i : Nat) (hi : x.length + A.length ≤ i) :
    (W A x).getD i false = false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [W_length]; exact hi)]
  rfl

def good (n : Nat) (A : List Gate) :=
  FanInTwo ⟨A,0⟩ ∧ NestedCover.ReadsBack n ⟨A,0⟩

def cost (A : List Gate) := notCount ⟨A,0⟩

def extendsG (n : Nat) (A B : List Gate) :=
  (∃ T, B = A ++ T) ∧ good n B ∧ cost B = cost A

theorem ext_refl {n A} (h : good n A) : extendsG n A A :=
  ⟨⟨[], by simp⟩,h,rfl⟩

theorem ext_trans {n A B C} (h : extendsG n A B) (j : extendsG n B C) :
    extendsG n A C := by
  obtain ⟨⟨T,rfl⟩,_,h⟩ := h
  obtain ⟨⟨U,rfl⟩,g,j⟩ := j
  exact ⟨⟨T ++ U, List.append_assoc ..⟩,g,j.trans h⟩

theorem good_add {n A} (h : good n A) (g : Gate)
    (ho : g.op = .and ∨ g.op = .or ∨ g.op = .not)
    (hs : g.inputs.length ≤ 2) (hr : ∀ i ∈ g.inputs, i < n+A.length) :
    good n (A ++ [g]) := by
  constructor
  · intro a ha
    change a ∈ A ++ [g] at ha
    rcases List.mem_append.mp ha with ha | ha
    · exact h.1 _ ha
    · obtain rfl : a = g := by simpa using ha
      exact ⟨ho,hs⟩
  · intro j hj
    change j < (A ++ [g]).length at hj
    simp only [List.length_append,List.length_singleton] at hj
    by_cases hj' : j < A.length
    · simpa [NestedCover.gateAt,List.getD_eq_getElem?_getD,List.getElem?_append_left hj']
        using h.2 j hj'
    · obtain rfl : j = A.length := by omega
      simpa [NestedCover.gateAt,List.getD_eq_getElem?_getD] using hr

variable {α : Type} {n : Nat} {X : α → List Bool}

def tap (n : Nat) (X : α → List Bool) (A : List Gate) (f : α → Bool) :=
  ∃ i < n + A.length, ∀ a, (W A (X a)).getD i false = f a

theorem tap_keep (len : ∀ a, (X a).length = n) {A B f}
    (h : ∃ T, B = A ++ T) (p : tap n X A f) : tap n X B f := by
  obtain ⟨T,rfl⟩ := h
  obtain ⟨i,hi,hh⟩ := p
  exact ⟨i, by simp; omega, fun a => (W_getD_prefix _ _ _ _ (by rw [len]; exact hi)).trans (hh a)⟩

theorem tap_gate (len : ∀ a, (X a).length = n) (A : List Gate) (g : Gate) :
    tap n X (A ++ [g]) (fun a => g.op.eval (g.inputs.map fun i => (W A (X a)).getD i false)) := by
  refine ⟨n + A.length, by simp, fun a => ?_⟩
  simpa [len] using W_last A g (X a)

def construct (n : Nat) (X : α → List Bool) (A : List Gate) (f : α → Bool) :=
  ∀ P, extendsG n A P → ∃ Q, extendsG n P Q ∧ tap n X Q f

theorem useTap (len : ∀ a, (X a).length = n) {A f} (p : tap n X A f) :
    construct n X A f := fun P h => ⟨P, ext_refl h.2.1, tap_keep len h.1 p⟩

theorem mono_add {n A} (h : good n A) (g : Gate)
    (ho : g.op = .and ∨ g.op = .or) (hs : g.inputs.length ≤ 2)
    (hr : ∀ i ∈ g.inputs, i < n + A.length) : extendsG n A (A ++ [g]) := by
  refine ⟨⟨[g],rfl⟩,good_add h _ (ho.imp_right Or.inl) hs hr,?_⟩
  rcases ho with ho | ho <;> simp [cost,notCount,ho]

theorem buildConst (len : ∀ a, (X a).length = n) (A : List Gate) (v : Bool) :
    construct n X A (fun _ => v) := by
  intro P h
  cases v
  · exact ⟨_, mono_add h.2.1 ⟨.or,[]⟩ (Or.inr rfl) (by decide) (by simp),
      tap_gate len P ⟨.or,[]⟩⟩
  · exact ⟨_, mono_add h.2.1 ⟨.and,[]⟩ (Or.inl rfl) (by decide) (by simp),
      tap_gate len P ⟨.and,[]⟩⟩

theorem buildBin (len : ∀ a, (X a).length = n) {A f g}
    (p : construct n X A f) (q : construct n X A g) (v : Bool) :
    construct n X A (fun a => if v then f a && g a else f a || g a) := by
  intro P h
  obtain ⟨Q,hQ,tQ⟩ := p P h
  obtain ⟨R,hR,tR⟩ := q Q (ext_trans h hQ)
  obtain ⟨i,hi,ei⟩ := tap_keep len hR.1 tQ
  obtain ⟨j,hj,ej⟩ := tR
  cases v
  · let G : Gate := ⟨.or,[i,j]⟩
    refine ⟨_,ext_trans (ext_trans hQ hR) (mono_add hR.2.1 G (Or.inr rfl) (by simp [G])
      (by simp [G,hi,hj])),?_⟩
    simpa [G,GateOp.eval,ei,ej,-List.getD_eq_getElem?_getD] using tap_gate len R G
  · let G : Gate := ⟨.and,[i,j]⟩
    refine ⟨_,ext_trans (ext_trans hQ hR) (mono_add hR.2.1 G (Or.inl rfl) (by simp [G])
      (by simp [G,hi,hj])),?_⟩
    simpa [G,GateOp.eval,ei,ej,-List.getD_eq_getElem?_getD] using tap_gate len R G

theorem buildAny (len : ∀ a, (X a).length = n) {A} {ι : Type} (S : Finset ι)
    (f : ι → α → Bool) (hp : ∀ i ∈ S, construct n X A (f i)) :
    construct n X A (fun a => decide (∃ i ∈ S, f i a = true)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using buildConst len A false
  | @insert i S hi ih =>
    have h := buildBin len (hp i (by simp)) (ih (fun j hj => hp j (by simp [hj]))) false
    simpa using h

theorem buildAll (len : ∀ a, (X a).length = n) {A} {ι : Type} (S : Finset ι)
    (f : ι → α → Bool) (hp : ∀ i ∈ S, construct n X A (f i)) :
    construct n X A (fun a => decide (∀ i ∈ S, f i a = true)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using buildConst len A true
  | @insert i S hi ih =>
    have h := buildBin len (hp i (by simp)) (ih (fun j hj => hp j (by simp [hj]))) true
    simpa using h

def dom (X : α → List Bool) (A : List Gate) (a b : α) :=
  ∀ i, (W A (X a)).getD i false = true → (W A (X b)).getD i false = true

theorem synth [Fintype α] (len : ∀ a, (X a).length = n) (A : List Gate) (f : α → Bool)
    (mono : ∀ a b, dom X A a b → f a = true → f b = true) : construct n X A f := by
  classical
  let bit := fun (i : Fin (n+A.length)) (a : α) => (W A (X a)).getD i.val false
  let mask := fun a : α => Finset.univ.filter (fun i => bit i a = true)
  let term := fun (a b : α) => decide (∀ i ∈ mask a, bit i b = true)
  have ht (a : α) : construct n X A (term a) := by
    convert buildAll len (mask a) bit (fun i _ => useTap len ⟨i,i.isLt,fun _ => rfl⟩) using 2
    apply Bool.eq_iff_iff.mpr
    simp [term]
  have h := buildAny len (Finset.univ.filter (fun a => f a = true)) term (fun a _ => ht a)
  convert h using 2
  rename_i b
  symm
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,Finset.mem_filter,Finset.mem_univ,true_and,term,mask]
  constructor
  · rintro ⟨a,ha,hab⟩
    apply mono a b _ ha
    intro i hi
    by_cases hl : i < n+A.length
    · exact hab ⟨i,hl⟩ hi
    · rw [W_beyond _ _ _ (by rw [len]; omega)] at hi
      contradiction
  · intro hb
    exact ⟨b,hb,fun _ h => h⟩

theorem dom_prev (len : ∀ a, (X a).length = n) {A B : List Gate} {a b : α}
    (h : ∃ T, B = A ++ T) (p : dom X B a b) : dom X A a b := by
  obtain ⟨T,rfl⟩ := h
  intro i hi
  by_cases hl : i < n+A.length
  · rw [← W_getD_prefix A T _ _ (by rw [len]; exact hl)] at hi ⊢
    exact p i hi
  · rw [W_beyond _ _ _ (by rw [len]; omega)] at hi
    contradiction

theorem compileRank [Fintype α] (len : ∀ a, (X a).length = n) (b : Nat) (A : List Gate)
    (goodA : good n A) (rank : α → Nat) (f : α → Bool)
    (bound : ∀ a, rank a < 2^b)
    (ordered : ∀ a c, dom X A a c → rank a ≤ rank c)
    (equal : ∀ a c, dom X A a c → rank a = rank c → f a = f c) :
    ∃ Q, good n Q ∧ cost Q ≤ cost A + b ∧ tap n X Q f ∧ tap n X Q (fun a => !(f a)) := by
  classical
  induction b generalizing A rank with
  | zero =>
    have eqf (a c : α) (p : dom X A a c) : f a = f c := by
      apply equal a c p
      have := bound a
      have := bound c
      simp_all
    obtain ⟨P,hP,tP⟩ := synth len A f (fun a c hp => (eqf a c hp) ▸ id) A (ext_refl goodA)
    obtain ⟨Q,hQ,tQ⟩ := synth len A (fun a => !(f a)) (fun a c hp => (eqf a c hp) ▸ id) P hP
    exact ⟨Q,hQ.2.1,by rw [hQ.2.2,hP.2.2]; omega,tap_keep len hQ.1 tP,tQ⟩
  | succ b ih =>
    let K := 2^b
    let high := fun a => decide (K ≤ rank a)
    obtain ⟨P,hP,i,hi,ei⟩ := synth len A high (by
      intro a c hp
      simpa [high] using fun (v : K ≤ rank a) => v.trans (ordered a c hp)) A (ext_refl goodA)
    let G : Gate := ⟨.not,[i]⟩
    let Q := P ++ [G]
    have gQ : good n Q := good_add hP.2.1 G (Or.inr (Or.inr rfl)) (by simp [G]) (by simp [G,hi])
    have cQ : cost Q = cost A + 1 := by
      rw [← hP.2.2]
      simp [Q,G,cost,notCount]
    have low : tap n X Q (fun a => !(high a)) := by
      simpa [Q,G,GateOp.eval,-List.getD_eq_getElem?_getD,ei] using tap_gate len P G
    obtain ⟨j,_,ej⟩ := low
    have prev (a c : α) (d : dom X Q a c) : dom X A a c :=
      dom_prev len hP.1 (dom_prev len ⟨[G],rfl⟩ d)
    have same (a c : α) (d : dom X Q a c) : K ≤ rank a ↔ K ≤ rank c := by
      refine ⟨fun h => h.trans (ordered a c (prev a c d)),?_⟩
      intro hc
      by_contra ha
      have := d j
      rw [ej,ej] at this
      simp [high,ha,hc] at this
    let r := fun a => if K ≤ rank a then rank a - K else rank a
    have rb (a : α) : r a < 2^b := by
      have := bound a
      rw [pow_succ] at this
      dsimp [r,K]
      split <;> omega
    obtain ⟨R,gR,cR,tR,uR⟩ := ih Q gQ r rb (by
      intro a c d
      have := ordered a c (prev a c d)
      simp only [r, same a c d]
      split <;> omega) (by
      intro a c d he
      apply equal a c (prev a c d)
      have h := same a c d
      simp only [r,h] at he
      split at he <;> omega)
    exact ⟨R,gR,by omega,tR,uR⟩

theorem new_dom (len : ∀ a, (X a).length = n) {A : List Gate} {g : Gate} {a c : α}
    (p : dom X A a c)
    (q : g.op.eval (g.inputs.map fun i => (W A (X a)).getD i false) = true →
      g.op.eval (g.inputs.map fun i => (W A (X c)).getD i false) = true) :
    dom X (A ++ [g]) a c := by
  intro i
  rcases lt_trichotomy i (n+A.length) with hi | rfl | hi
  · rw [W_getD_prefix _ _ _ _ (by rw [len]; exact hi),W_getD_prefix _ _ _ _ (by rw [len]; exact hi)]
    exact p i
  · have ea := W_last A g (X a)
    have ec := W_last A g (X c)
    rw [len] at ea ec
    rwa [ea,ec]
  · rw [W_beyond _ _ _ (by simp [len]; omega)]
    simp

theorem extractRank (len : ∀ a, (X a).length = n) (A : List Gate)
    (legal : FanInTwo ⟨A,0⟩) :
    ∃ r : α → Nat, (∀ a, r a < 2^(cost A)) ∧
      (∀ a c, dom X [] a c → r a ≤ r c) ∧
      ∀ a c, dom X [] a c → r a = r c → dom X A a c := by
  classical
  induction A using List.reverseRecOn with
  | nil => exact ⟨fun _ => 0,fun _ => by change 0 < 1; decide, fun _ _ _ => le_rfl,fun _ _ d _ => d⟩
  | append_singleton A g ih =>
    obtain ⟨r,br,ord,eqr⟩ := ih (fun a ha => legal a (List.mem_append_left _ ha))
    obtain ⟨ho,_⟩ := legal g (by simp)
    change g.op = .and ∨ g.op = .or ∨ g.op = .not at ho
    rcases ho with ho | ho | ho
    · refine ⟨r,by simpa [cost,notCount,ho] using br,ord,?_⟩
      intro a c d e
      apply new_dom len (eqr a c d e)
      simpa [ho,GateOp.eval,-List.getD_eq_getElem?_getD] using
        fun (p : ∀ i ∈ g.inputs, (W A (X a)).getD i false = true) i hi => eqr a c d e i (p i hi)
    · refine ⟨r,by simpa [cost,notCount,ho] using br,ord,?_⟩
      intro a c d e
      apply new_dom len (eqr a c d e)
      simp [ho,GateOp.eval,-List.getD_eq_getElem?_getD]
      exact fun i hi ht => ⟨i,hi,eqr a c d e i ht⟩
    · let z := fun a => (g.inputs.map fun i => (W A (X a)).getD i false).headD false
      have hz (a c : α) (p : dom X A a c) : z a = true → z c = true := by
        dsimp [z]
        cases g.inputs with
        | nil => simp
        | cons i _ => exact p i
      let v := fun a => (z a).toNat
      have hv (a : α) : v a ≤ 1 := by dsimp [v]; cases z a <;> decide
      have hc : cost (A++[g]) = cost A + 1 := by simp [cost,notCount,ho]
      refine ⟨fun a => 2*r a + v a,?_,?_,?_⟩
      · intro a
        dsimp only
        rw [hc,pow_succ]
        have := hv a
        have := br a
        omega
      · intro a c d
        dsimp only
        have h := ord a c d
        have h₁ := hv a
        by_cases e : r a = r c
        · have := hz a c (eqr a c d e)
          dsimp [v]
          cases ha : z a <;> cases hh : z c <;> simp_all
        · omega
      · intro a c d e
        dsimp only at e
        have h₁ := hv a
        have h₂ := hv c
        have er : r a = r c := by omega
        have ev : v a = v c := by omega
        apply new_dom len (eqr a c d er)
        rw [ho]
        change (!z a) = true → (!z c) = true
        dsimp [v] at ev
        cases ha : z a <;> cases hh : z c <;> simp_all

noncomputable def word {k : Nat} (x : Finset (Fin k)) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  List.ofFn (fun i : Fin k => decide (i ∈ x))
noncomputable def negword {k : Nat} (x : Finset (Fin k)) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  List.ofFn (fun i : Fin k => decide (i ∉ x))
noncomputable def dataW {k l : Nat} (x y : Finset (Fin k)) (r : Finset (Fin l)) :=
  word x ++ negword x ++ word y ++ word r

def precedes (x y : List Bool) := ∀ i, x.getD i false = true → y.getD i false = true

theorem prec_append {a b c d : List Bool} (hl : a.length = b.length) :
    precedes (a++c) (b++d) ↔ precedes a b ∧ precedes c d := by
  have left (a c : List Bool) (i : Nat) (h : i < a.length) :
      (a++c).getD i false = a.getD i false := by
    simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left h]
  have right (a c : List Bool) (j : Nat) :
      (a++c).getD (a.length+j) false = c.getD j false := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getD_eq_getElem?_getD]
  constructor
  · intro h
    constructor
    · intro i hi
      have he : i < a.length := by
        by_contra! no
        simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none no] at hi
      exact (left b d i (hl ▸ he)) ▸ h i ((left a c i he).symm ▸ hi)
    · intro j hj
      have h' := h (a.length+j)
      rw [right,hl,right] at h'
      exact h' hj
  · rintro ⟨h₁,h₂⟩ i
    by_cases hi : i < a.length
    · rw [left _ _ _ hi,left _ _ _ (hl ▸ hi)]
      exact h₁ i
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hi)
      rw [right,hl,right]
      exact h₂ j

theorem prec_fn {k : Nat} (f g : Fin k → Bool) :
    precedes (List.ofFn f) (List.ofFn g) ↔ ∀ i, f i = true → g i = true := by
  constructor
  · intro h i
    simpa [List.getD_eq_getElem?_getD] using h i.val
  · intro h i
    by_cases hi : i < k
    · simpa [List.getD_eq_getElem?_getD,hi] using h ⟨i,hi⟩
    · simp [List.getD_eq_getElem?_getD,hi]

theorem data_order {k l : Nat} (x y x' y' : Finset (Fin k)) (r r' : Finset (Fin l)) :
    precedes (dataW x y r) (dataW x' y' r') ↔ x = x' ∧ y ⊆ y' ∧ r ⊆ r' := by
  unfold dataW
  rw [prec_append (by simp [word,negword]),prec_append (by simp [word,negword]),
    prec_append (by simp [word])]
  simp only [word,negword,prec_fn,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩
    exact ⟨Finset.Subset.antisymm (fun i hi => h₁ i hi) (fun i hi => by
      by_contra hh
      exact h₂ i hh hi),fun i hi => h₃ i hi,fun i hi => h₄ i hi⟩
  · rintro ⟨rfl,h₁,h₂⟩
    exact ⟨⟨⟨fun _ => id,fun _ => id⟩,fun _ h => h₁ h⟩,fun _ h => h₂ h⟩

def ach (n b : Nat) (X : α → List Bool) (f : α → Bool) :=
  ∃ A, good n A ∧ cost A ≤ b ∧ tap n X A f ∧ tap n X A (fun a => !(f a))

theorem ach_pull {β : Type} {b f} (h : ach n b X f) (p : β → α) :
    ach n b (fun t => X (p t)) (fun t => f (p t)) := by
  obtain ⟨A,hA,cA,⟨i,hi,ei⟩,⟨j,hj,ej⟩⟩ := h
  exact ⟨A,hA,cA,⟨i,hi,fun t => ei (p t)⟩,⟨j,hj,fun t => ej (p t)⟩⟩

theorem chainSize {s n b : Nat} {X : Fin s → List Bool} {f : Fin s → Bool}
    (len : ∀ i, (X i).length = n) (h : ach n b X f)
    (p : ∀ i j, i < j → precedes (X i) (X j))
    (alt : ∀ i j : Fin s, j.val = i.val+1 → f i ≠ f j) : s ≤ 2^b := by
  obtain ⟨A,gA,cA,⟨u,_,eu⟩,⟨v,_,ev⟩⟩ := h
  obtain ⟨r,br,ord,eqr⟩ := extractRank len A gA.1
  have step (i j : Fin s) (e : j.val = i.val+1) : r i < r j := by
    have d : dom X [] i j := p i j (by omega)
    apply lt_of_le_of_ne (ord i j d)
    intro er
    have hu := eqr i j d er u
    have hv := eqr i j d er v
    rw [eu,eu] at hu
    rw [ev,ev] at hv
    have := alt i j e
    cases e₁ : f i <;> cases e₂ : f j <;> simp_all
  have inj : Function.Injective (fun i : Fin s => (⟨r i,br i⟩ : Fin (2^cost A))) := by
    cases s with
    | zero => exact fun i => Fin.elim0 i
    | succ s =>
      apply StrictMono.injective
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      exact step _ _ rfl
  have hc := Fintype.card_le_of_injective _ inj
  simpa using hc.trans (show Fintype.card (Fin (2^cost A)) ≤ 2^b by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) cA)

abbrev V (k : Nat) := Finset (Fin k)
noncomputable def parity {k : Nat} (x y : V k) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  decide ((x ∩ y).card % 2 = 1)
theorem parity_eq {k : Nat} (x y : V k) : parity x y = decide ((x ∩ y).card % 2 = 1) := by
  unfold parity
  congr!

def below {k l : Nat} (h : V k → V l) (a c : V k) := a ⊆ c ∧ h a ⊆ h c

theorem below_trans {h : V k → V l} {a c d} (p : below h a c) (q : below h c d) :
    below h a d := ⟨p.1.trans q.1,p.2.trans q.2⟩

def walk {k l : Nat} (h : V k → V l) (x : V k) (s : Nat) (a : V k) :=
  ∃ z : Fin (s+1) → V k, below h (z (Fin.last s)) a ∧
    (∀ i j, i < j → z i ⊂ z j ∧ h (z i) ⊆ h (z j)) ∧
    ∀ i : Fin s, parity x (z i.castSucc) ≠ parity x (z i.succ)

theorem walk_mono {h : V k → V l} {x s a c} (p : walk h x s a) (q : below h a c) :
    walk h x s c := by
  obtain ⟨z,hl,hz,ha⟩ := p
  exact ⟨z,below_trans hl q,hz,ha⟩

theorem walk_raise {h : V k → V l} {x s a c} (p : walk h x s a) (q : below h a c)
    (ne : parity x a ≠ parity x c) : walk h x (s+1) c := by
  obtain ⟨z,hl,hz,ha⟩ := p
  have extend (d : V k) (hd : below h (z (Fin.last s)) d) (hc : below h d c)
      (flip : parity x (z (Fin.last s)) ≠ parity x d) : walk h x (s+1) c := by
    have strict : z (Fin.last s) ⊂ d := lt_of_le_of_ne hd.1 (fun e => flip (congrArg _ e))
    refine ⟨Fin.lastCases d z,by simpa using hc,?_,?_⟩
    · intro i j
      induction j using Fin.lastCases with
      | last =>
        induction i using Fin.lastCases with
        | last => simp
        | cast i =>
          simp only [Fin.lastCases_castSucc,Fin.lastCases_last]
          intro _
          by_cases e : i = Fin.last s
          · simpa [e] using And.intro strict hd.2
          · have t := hz i _ (lt_of_le_of_ne i.le_last e)
            exact ⟨lt_trans t.1 strict,t.2.trans hd.2⟩
      | cast j =>
        induction i using Fin.lastCases with
        | last => intro hij; exact False.elim (not_lt_of_ge (Fin.le_last _) hij)
        | cast i => simpa using hz i j
    · intro i
      induction i using Fin.lastCases with
      | last => simpa using flip
      | cast i =>
        change parity x (Fin.lastCases d z i.castSucc.castSucc) ≠
          parity x (Fin.lastCases d z i.succ.castSucc)
        simpa only [Fin.lastCases_castSucc] using ha i
  by_cases e : parity x (z (Fin.last s)) = parity x a
  · exact extend c (below_trans hl q) ⟨le_rfl,le_rfl⟩ (e ▸ ne)
  · exact extend a hl q e

theorem parity_flip {k : Nat} (x a c : V k) (h : a ⊆ c) :
    parity x a ≠ parity x c ↔ (x ∩ (c \ a)).card % 2 = 1 := by
  have sub : x ∩ a ⊆ x ∩ c := Finset.inter_subset_inter_left h
  have eq : x ∩ (c \ a) = (x ∩ c) \ (x ∩ a) := by ext; simp; tauto
  rw [eq,Finset.card_sdiff_of_subset sub,parity_eq,parity_eq]
  have := Finset.card_le_card sub
  simp only [ne_eq,decide_eq_decide]
  omega

noncomputable def family {k l : Nat} (B : Nat) (h : V k → V l) :=
  (Finset.univ : Finset (Finset (V k))).filter (fun D =>
    ∃ z : Fin (B+1) → V k, (∀ i j, i < j → z i ⊂ z j ∧ h (z i) ⊆ h (z j)) ∧
      D = Finset.univ.image (fun i : Fin B => z i.succ \ z i.castSucc))

def blocked {k l : Nat} (B : Nat) (h : V k → V l) (x : V k) :=
  ∃ D ∈ family B h, ∀ d ∈ D, (x ∩ d).card % 2 = 1

theorem blocked_iff {h : V k → V l} {B x} :
    blocked B h x ↔ ∃ a, walk h x B a := by
  classical
  constructor
  · rintro ⟨D,hm,hp⟩
    obtain ⟨z,hz,rfl⟩ := (Finset.mem_filter.mp hm).2
    refine ⟨_,z,⟨le_rfl,le_rfl⟩,hz,fun i => (parity_flip x _ _ ((hz _ _ i.castSucc_lt_succ).1.1)).2 ?_⟩
    exact hp _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  · rintro ⟨a,z,hl,hz,hp⟩
    refine ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,hz,rfl⟩,?_⟩
    intro d hd
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hd
    exact (parity_flip x _ _ ((hz _ _ i.castSucc_lt_succ).1.1)).1 (hp i)

theorem walk_bound {h : V k → V l} {x B} (no : ¬ blocked B h x) {s a}
    (p : walk h x s a) : s < B := by
  by_contra! he
  obtain ⟨z,_,hz,ha⟩ := p
  let emb := fun i : Fin (B+1) => (⟨i.val,by omega⟩ : Fin (s+1))
  apply no
  apply blocked_iff.mpr
  refine ⟨_,z ∘ emb,⟨le_rfl,le_rfl⟩,fun i j hij => hz _ _ hij,?_⟩
  intro i
  exact ha ⟨i.val,by omega⟩

theorem ranks {h : V k → V l} {x B} (no : ¬ blocked B h x) :
    ∃ r : V k → Nat, (∀ a, r a < B) ∧
      (∀ a c, below h a c → r a ≤ r c) ∧
      ∀ a c, below h a c → r a = r c → parity x a = parity x c := by
  classical
  let H := fun a => (Finset.range B).filter (fun s => walk h x s a)
  have mem {s a} (p : walk h x s a) : s ∈ H a :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (walk_bound no p),p⟩
  have ne (a : V k) : (H a).Nonempty := by
    refine ⟨0,mem ⟨fun _ => a,⟨le_rfl,le_rfl⟩,?_,Fin.elim0⟩⟩
    intro i j hij
    omega
  let r := fun a => (H a).max' (ne a)
  have hm (a : V k) : r a ∈ H a := Finset.max'_mem _ _
  have w (a : V k) : walk h x (r a) a := (Finset.mem_filter.mp (hm a)).2
  refine ⟨r,fun a => Finset.mem_range.mp (Finset.mem_filter.mp (hm a)).1,?_,?_⟩
  · exact fun a c q => Finset.le_max' _ _ (mem (walk_mono (w a) q))
  · intro a c q eq
    by_contra diff
    have hh : r a + 1 ≤ r c := Finset.le_max' _ _ (mem (walk_raise (w a) q diff))
    omega

def Fits {k l : Nat} (b : Nat) (h : V k → V l) (S : Finset (V k)) :=
  ∃ (C : Circuit) (u v : Nat), FanInTwo C ∧ NestedCover.ReadsBack (3*k+l) C ∧
    notCount C ≤ b ∧ u < 3*k+l+C.size ∧ v < 3*k+l+C.size ∧
    ∀ x ∈ S, ∀ y, (C.wires (dataW x y (h y))).getD u false = parity x y ∧
      (C.wires (dataW x y (h y))).getD v false = !(parity x y)

theorem fit_iff {h : V k → V l} {S : Finset (V k)} {b} :
    Fits b h S ↔ ∀ x ∈ S, ¬ blocked (2^b) h x := by
  classical
  constructor
  · rintro ⟨C,u,v,fan,back,cb,hu,hv,works⟩ x hx bl
    obtain ⟨_,z,_,hz,ha⟩ := blocked_iff.mp bl
    let X := fun i => dataW x (z i) (h (z i))
    have ok : ach (3*k+l) b X (fun i => parity x (z i)) :=
      ⟨C.gates,⟨fan,back⟩,cb,⟨u,hu,fun i => (works x hx _).1⟩,⟨v,hv,fun i => (works x hx _).2⟩⟩
    have bd := chainSize (fun i => by simp [X,dataW,word,negword]; omega) ok
      (fun i j hij => (data_order ..).mpr ⟨rfl,(hz i j hij).1.1,(hz i j hij).2⟩) (by
        intro i j eq
        let t : Fin (2^b) := ⟨i.val,by omega⟩
        have ei : t.castSucc = i := Fin.ext rfl
        have ej : t.succ = j := Fin.ext eq.symm
        simpa only [← ei,← ej] using ha t)
    omega
  · intro no
    choose r br ord eqr using fun x : S => ranks (no x x.property)
    let X := fun a : S × V k => dataW a.1.val a.2 (h a.2)
    let f := fun a : S × V k => parity a.1.val a.2
    have dd (a c : S × V k) (d : dom X [] a c) : a.1 = c.1 ∧ below h a.2 c.2 := by
      have p := (data_order ..).mp d
      exact ⟨Subtype.ext p.1,p.2⟩
    obtain ⟨Q,gQ,cQ,⟨i,hi,ei⟩,⟨j,hj,ej⟩⟩ := compileRank (X := X) (n := 3*k+l)
      (fun _ => by simp [X,dataW,word,negword]; omega) b [] (by constructor <;> simp [FanInTwo,NestedCover.ReadsBack])
      (fun a => r a.1 a.2) f (fun a => br _ _) (by
        rintro ⟨x,y⟩ ⟨x',y'⟩ hd
        obtain ⟨e,p⟩ := dd _ _ hd
        cases e
        exact ord _ _ _ p) (by
        rintro ⟨x,y⟩ ⟨x',y'⟩ hd he
        obtain ⟨e,p⟩ := dd _ _ hd
        cases e
        exact eqr _ _ _ p he)
    exact ⟨⟨Q,0⟩,i,j,gQ.1,gQ.2,by simpa [cost,notCount] using cQ,hi,hj,
      fun x hx y => ⟨ei (⟨x,hx⟩,y),ej (⟨x,hx⟩,y)⟩⟩

theorem family_good {h : V k → V l} {B} (D : Finset (V k)) (hd : D ∈ family B h) :
    D.card = B ∧ (∀ d ∈ D, d.Nonempty) ∧ (∀ d ∈ D, ∀ e ∈ D, d ≠ e → Disjoint d e) := by
  classical
  obtain ⟨z,hz,rfl⟩ := (Finset.mem_filter.mp hd).2
  let d := fun i : Fin B => z i.succ \ z i.castSucc
  have ne (i : Fin B) : (d i).Nonempty := by
    obtain ⟨a,ha,hn⟩ := Finset.exists_of_ssubset (hz _ _ i.castSucc_lt_succ).1
    exact ⟨a,Finset.mem_sdiff.mpr ⟨ha,hn⟩⟩
  have dj (i j : Fin B) (lt : i < j) : Disjoint (d i) (d j) := by
    have le : i.succ ≤ j.castSucc := Nat.succ_le_of_lt lt
    have inc : z i.succ ⊆ z j.castSucc := by
      rcases le.lt_or_eq with p | p
      · exact (hz _ _ p).1.1
      · rw [p]
    exact Finset.disjoint_left.mpr fun a ai aj =>
      (Finset.mem_sdiff.mp aj).2 (inc (Finset.mem_sdiff.mp ai).1)
  have dis (i j : Fin B) (n : i ≠ j) : Disjoint (d i) (d j) := by
    rcases lt_or_gt_of_ne n with t|t
    · exact dj _ _ t
    · exact (dj _ _ t).symm
  have inj : Function.Injective d := by
    intro i j e
    by_contra hn
    obtain ⟨a,ha⟩ := ne i
    exact Finset.disjoint_left.mp (dis _ _ hn) ha (e ▸ ha)
  change (Finset.univ.image d).card = B ∧ _
  refine ⟨by rw [Finset.card_image_of_injective _ inj]; simp,?_,?_⟩
  · intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact ne i
  · intro a ha c hc hn
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hc
    exact dis i j (fun e => hn (congrArg d e))

end PEqualNP.Outside.L_lib_2313.CircuitPart

namespace PEqualNP.Outside.L_lib_2313.Count

open Classical

private abbrev V (k : Nat) := Finset (Fin k)

private def oddOn {k} (x d : V k) : Prop := (x ∩ d).card % 2 = 1

private noncomputable def sol {k} (D : Finset (V k)) :=
  (Finset.univ : Finset (V k)).filter (fun x => ∀ d ∈ D, oddOn x d)

private theorem mem_sol {k} {D : Finset (V k)} {x} :
    x ∈ sol D ↔ ∀ d ∈ D, oddOn x d := by simp [sol]

private def flip {k} (i : Fin k) (x : V k) := if i ∈ x then x.erase i else insert i x

private theorem flip_twice {k} (i : Fin k) (x : V k) : flip i (flip i x) = x := by
  by_cases h : i ∈ x <;> simp [flip, h]

private theorem flip_hit {k} {i : Fin k} {d : V k} (hi : i ∈ d) (x : V k) :
    oddOn (flip i x) d ↔ ¬oddOn x d := by
  by_cases h : i ∈ x
  · have H : x.erase i ∩ d = (x ∩ d).erase i := by ext; simp
    have hm : i ∈ x ∩ d := Finset.mem_inter.mpr ⟨h, hi⟩
    simp [flip, h, oddOn, H, Finset.card_erase_of_mem hm]
    have := Finset.card_pos.mpr ⟨i, hm⟩
    omega
  · have H : insert i x ∩ d = insert i (x ∩ d) := by
      ext a; by_cases ha : a = i <;> simp [ha, hi]
    have hm : i ∉ x ∩ d := by simp [h]
    simp [flip, h, oddOn, H, Finset.card_insert_of_notMem hm]
    omega

private theorem flip_miss {k} {i : Fin k} {d : V k} (hi : i ∉ d) (x : V k) :
    oddOn (flip i x) d ↔ oddOn x d := by
  have H : flip i x ∩ d = x ∩ d := by
    ext a; by_cases ha : a = i <;> by_cases h : i ∈ x <;> simp [flip, h, ha, hi]
  simp [oddOn, H]

private theorem half {k} (S : Finset (V k)) (d : V k) (f : V k → V k)
    (inv : ∀ x, f (f x) = x) (stay : ∀ x ∈ S, f x ∈ S)
    (swap : ∀ x, oddOn (f x) d ↔ ¬oddOn x d) :
    2 * (S.filter (fun x => oddOn x d)).card = S.card := by
  have h : (S.filter (fun x => oddOn x d)).card =
      (S.filter (fun x => ¬oddOn x d)).card := by
    apply Finset.card_bij' (fun x _ => f x) (fun x _ => f x)
    · intro x hx
      obtain ⟨hx, ho⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨stay x hx, fun h => (swap x).mp h ho⟩
    · intro x hx
      obtain ⟨hx, ho⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨stay x hx, (swap x).mpr ho⟩
    · exact fun x _ => inv x
    · exact fun x _ => inv x
  have := Finset.card_filter_add_card_filter_not (s := S) (fun x => oddOn x d)
  omega

private def Good {k} (D : Finset (V k)) :=
  (∀ d ∈ D, d.Nonempty) ∧ (∀ d ∈ D, ∀ e ∈ D, d ≠ e → Disjoint d e)

private theorem blocks_le {k} {D : Finset (V k)} (g : Good D) : D.card ≤ k := by
  by_cases hn : D.Nonempty
  · let f (d : V k) := if h : d ∈ D then (g.1 d h).choose else (g.1 hn.choose hn.choose_spec).choose
    have mem (d) (hd : d ∈ D) : f d ∈ d := by simpa [f, hd] using (g.1 d hd).choose_spec
    have H := Finset.card_le_card_of_injOn (s := D) (t := Finset.univ) f
      (fun _ _ => Finset.mem_univ _) (by
        intro a ha b hb he
        by_contra ne
        exact Finset.disjoint_left.mp (g.2 a ha b hb ne) (mem a ha) (he ▸ mem b hb))
    simpa using H
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

private theorem sol_count {k} (D : Finset (V k)) (g : Good D) :
    (sol D).card = 2^(k-D.card) := by
  induction D using Finset.induction_on with
  | empty => simp [sol, Fintype.card_finset, V]
  | @insert d D hd ih =>
    have sub : D ⊆ insert d D := Finset.subset_insert _ _
    have g' : Good D := ⟨fun e he => g.1 e (sub he),
      fun e he f hf => g.2 e (sub he) f (sub hf)⟩
    obtain ⟨i, hi⟩ := g.1 d (Finset.mem_insert_self ..)
    have stay (x) (hx : x ∈ sol D) : flip i x ∈ sol D := by
      apply mem_sol.mpr
      intro e he
      have hne : d ≠ e := fun h => hd (h ▸ he)
      have hdis := g.2 d (Finset.mem_insert_self ..) e (sub he) hne
      exact (flip_miss (Finset.disjoint_left.mp hdis hi) x).mpr (mem_sol.mp hx e he)
    have H := half (sol D) d (flip i) (flip_twice i) stay (flip_hit hi)
    have eq : sol (insert d D) = (sol D).filter (fun x => oddOn x d) := by
      ext x; simp [mem_sol, and_comm]
    rw [← eq, ih g'] at H
    have bound := blocks_le g
    rw [Finset.card_insert_of_notMem hd] at bound ⊢
    have exp : k-D.card = (k-(D.card+1))+1 := by omega
    rw [exp, pow_succ] at H
    omega

private theorem flip_comm {k} (i j : Fin k) (x : V k) :
    flip i (flip j x) = flip j (flip i x) := by
  by_cases he : i = j
  · subst j; rfl
  ext a
  by_cases hi : i ∈ x <;> by_cases hj : j ∈ x <;> by_cases ai : a = i <;>
    by_cases aj : a = j <;> simp_all [flip, Ne.symm he]

private theorem inter_half {k} {D E : Finset (V k)} {d : V k} (hd : d ∈ E)
    (f : V k → V k) (inv : ∀ x, f (f x) = x) (stay : ∀ x ∈ sol D, f x ∈ sol D)
    (swap : ∀ x, oddOn (f x) d ↔ ¬oddOn x d) :
    2 * (sol D ∩ sol E).card ≤ (sol D).card := by
  rw [← half (sol D) d f inv stay swap]
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hD, hE⟩ := Finset.mem_inter.mp hx
  exact Finset.mem_filter.mpr ⟨hD, mem_sol.mp hE d hd⟩

private theorem outside_half {k} {D E : Finset (V k)} {d : V k} (hd : d ∈ E)
    {i : Fin k} (hi : i ∈ d) (out : ∀ e ∈ D, i ∉ e) :
    2 * (sol D ∩ sol E).card ≤ (sol D).card := by
  apply inter_half hd (flip i) (flip_twice i) _ (flip_hit hi)
  exact fun x hx => mem_sol.mpr fun e he => (flip_miss (out e he) x).mpr (mem_sol.mp hx e he)

private theorem cut_half {k} {D E : Finset (V k)} (g : Good D) {e d : V k}
    (he : e ∈ D) (hd : d ∈ E) {i j : Fin k}
    (hie : i ∈ e) (hje : j ∈ e) (hid : i ∈ d) (hjd : j ∉ d) :
    2 * (sol D ∩ sol E).card ≤ (sol D).card := by
  apply inter_half hd (fun x => flip i (flip j x))
  · intro x
    rw [flip_comm j i (flip j x), flip_twice, flip_twice]
  · intro x hx
    apply mem_sol.mpr
    intro t ht
    have H := mem_sol.mp hx t ht
    by_cases eq : t = e
    · subst t; simpa [flip_hit hie, flip_hit hje] using H
    · have dis := Finset.disjoint_left.mp (g.2 e he t ht (Ne.symm eq))
      simpa [flip_miss (dis hie), flip_miss (dis hje)] using H
  · intro x; rw [flip_hit hid, flip_miss hjd]

private theorem pair_bound {k} {D E : Finset (V k)} (g : Good D) (g' : Good E)
    (hc : D.card = E.card) (ne : D ≠ E) :
    3 * (sol D).card ≤ 2 * (sol D ∪ sol E).card := by
  have eq : (sol D).card = (sol E).card := by rw [sol_count D g, sol_count E g', hc]
  have nonsub : ¬ D ⊆ E := fun h => ne (Finset.eq_of_subset_of_card_le h hc.ge)
  obtain ⟨d, hd, hn⟩ := Finset.not_subset.mp nonsub
  obtain ⟨i, hi⟩ := g.1 d hd
  have H : 2 * (sol E ∩ sol D).card ≤ (sol E).card := by
    by_cases hit : ∃ e ∈ E, i ∈ e
    · obtain ⟨e, he, hie⟩ := hit
      by_cases sub : e ⊆ d
      · have h : ¬ d ⊆ e := fun h => hn (Finset.Subset.antisymm h sub ▸ he)
        obtain ⟨j, hj, hje⟩ := Finset.not_subset.mp h
        rw [Finset.inter_comm, ← eq]
        exact cut_half g hd he hi hj hie hje
      · obtain ⟨j, hj, hjd⟩ := Finset.not_subset.mp sub
        exact cut_half g' he hd hie hj hi hjd
    · exact outside_half hd hi (fun e he hie => hit ⟨e, he, hie⟩)
  rw [Finset.inter_comm] at H
  have := Finset.card_union_add_card_inter (sol D) (sol E)
  omega

theorem countProfiles {k B : Nat} (P : Finset (Finset (Finset (Fin k))))
    (good : ∀ D ∈ P, D.card = B ∧ (∀ d ∈ D, d.Nonempty) ∧
      (∀ d ∈ D, ∀ e ∈ D, d ≠ e → Disjoint d e)) :
    let bad := (Finset.univ : Finset (Finset (Fin k))).filter
      (fun x => ∃ D ∈ P, ∀ d ∈ D, (x ∩ d).card % 2 = 1)
    (P.Nonempty → B ≤ k ∧ 2^(k-B) ≤ bad.card ∧ (bad.card = 2^(k-B) ↔ P.card = 1)) ∧
      (2 ≤ P.card → 3*2^(k-B) ≤ 2*bad.card) := by
  intro bad
  have sub (D) (hd : D ∈ P) : sol D ⊆ bad := fun x hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, D, hd, mem_sol.mp hx⟩
  have count (D) (hd : D ∈ P) : (sol D).card = 2^(k-B) := by
    rw [sol_count D (good D hd).2, (good D hd).1]
  have many (h : 2 ≤ P.card) : 3*2^(k-B) ≤ 2*bad.card := by
    obtain ⟨D, hd, E, he, ne⟩ := Finset.one_lt_card.mp h
    have H := pair_bound (good D hd).2 (good E he).2
      ((good D hd).1.trans (good E he).1.symm) ne
    rw [count D hd] at H
    exact H.trans (Nat.mul_le_mul_left _ (Finset.card_le_card (Finset.union_subset (sub D hd) (sub E he))))
  refine ⟨?_, many⟩
  rintro ⟨D, hd⟩
  have pos := Finset.card_pos.mpr (show P.Nonempty from ⟨D, hd⟩)
  refine ⟨(good D hd).1 ▸ blocks_le (good D hd).2, count D hd ▸ Finset.card_le_card (sub D hd), ?_⟩
  constructor
  · intro he
    by_contra ne
    have H := many (by omega)
    have hp : 0 < 2^(k-B) := Nat.two_pow_pos _
    omega
  · intro he
    obtain ⟨E, hE⟩ := Finset.card_eq_one.mp he
    have hs : bad = sol E := by ext x; rw [mem_sol]; simp [bad, hE, oddOn]
    rw [hs, count E (by simp [hE])]

end PEqualNP.Outside.L_lib_2313.Count

open PEqualNP.Outside.L_lib_2313

theorem PEqualNP.Outside.L_lib_2313 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k l b : Nat,
  let V := Finset (Fin k)
  let odd := fun x y : V => (x ∩ y).card % 2 = 1
  let fit := fun (h : V → Finset (Fin l)) (S : Finset V) =>
    ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (u v : Nat),
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (3*k+l) C ∧
      PEqualNP.NotBracket.notCount C ≤ b ∧ u < 3*k+l+C.size ∧ v < 3*k+l+C.size ∧
      ∀ x ∈ S, ∀ y : V,
        let w := C.wires ((List.ofFn fun i : Fin k => decide (i ∈ x)) ++
          (List.ofFn fun i : Fin k => decide (i ∉ x)) ++
          (List.ofFn fun i : Fin k => decide (i ∈ y)) ++
          (List.ofFn fun j : Fin l => decide (j ∈ h y)))
        w.getD u false = decide (odd x y) ∧ w.getD v false = !(decide (odd x y))
  let B := 2^b
  let A := 2^(k-B)
  ∀ h : V → Finset (Fin l),
    let profiles := (Finset.univ : Finset (Finset V)).filter (fun D =>
      ∃ z : Fin (B+1) → V, (∀ i j, i < j → z i ⊂ z j ∧ h (z i) ⊆ h (z j)) ∧
        D = Finset.univ.image (fun i : Fin B => z i.succ \ z i.castSucc))
    let bad := (Finset.univ : Finset V).filter (fun x => ¬ fit h {x})
    (∀ S : Finset V, fit h S ↔ Disjoint S bad) ∧
      bad = Finset.univ.filter (fun x => ∃ D ∈ profiles, ∀ d ∈ D, odd x d) ∧
      (profiles.Nonempty → B ≤ k ∧ A ≤ bad.card ∧ (bad.card = A ↔ profiles.card = 1)) ∧
      (2 ≤ profiles.card → 3*A ≤ 2*bad.card)) := by
  intro k l b V odd fit B A h profiles bad
  classical
  have hf (S : Finset V) : fit h S ↔
      ∀ x ∈ S, ¬ CircuitPart.blocked B h x := by
    apply Iff.trans _ CircuitPart.fit_iff
    dsimp only [fit,CircuitPart.Fits,CircuitPart.dataW,CircuitPart.word,CircuitPart.negword,
      CircuitPart.parity,odd,V]
    congr!
  have hp : profiles = CircuitPart.family B h := by
    dsimp only [profiles,CircuitPart.family,V]
    congr!
  have hb (x : V) : x ∈ bad ↔ CircuitPart.blocked B h x := by
    dsimp only [bad]
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,hf,Finset.mem_singleton,
      forall_eq,not_not]
  refine ⟨fun S => (hf S).trans (by simp only [Finset.disjoint_left,hb]),?_,?_⟩
  · ext x
    rw [hb]
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    rw [hp]
    unfold CircuitPart.blocked
    dsimp only [odd]
    congr!
  · have good := CircuitPart.family_good (h := h) (B := B)
    rw [← hp] at good
    have eq : bad = (Finset.univ : Finset V).filter
        (fun x => ∃ D ∈ profiles, ∀ d ∈ D, (x ∩ d).card % 2 = 1) := by
      ext x
      rw [hb,hp]
      simp [CircuitPart.blocked]
      congr!
    rw [eq]
    exact Count.countProfiles profiles good
