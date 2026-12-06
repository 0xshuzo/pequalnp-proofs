import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2161

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity NestedCover

structure Net (n : Nat) where
  c : Circuit
  mono : Monotone2 c
  back : ReadsBack n c

variable {X : Type} {n : Nat} (bank : X → Fin n → Bool)

def Has (C : Net n) (p : X → Prop) :=
  ∃ w < n+C.c.size, ∀ x, ((C.c.wires (List.ofFn (bank x))).getD w false = true ↔ p x)

def Ext (C D : Net n) (t : Nat) :=
  D.c.size ≤ C.c.size+t ∧ ∀ p, Has bank C p → Has bank D p

variable {bank}

theorem Ext.keep {C D : Net n} {t} (h : Ext bank C D t) {p} :
    Has bank C p → Has bank D p := h.2 p

theorem Has.eqv {C : Net n} {p q : X → Prop} (h : Has bank C p)
    (e : ∀ x, p x ↔ q x) : Has bank C q := by
  obtain ⟨w, hw, h⟩ := h
  exact ⟨w, hw, fun x => (h x).trans (e x)⟩

theorem wlen (C : Circuit) (l : List Bool) : (C.wires l).length = l.length+C.size := by
  cases C with | mk gs o =>
    unfold Circuit.wires Circuit.size
    induction gs generalizing l with
    | nil => simp
    | cons g gs ih =>
      simp only [List.foldl_cons, List.length_cons]
      rw [ih]
      simp
      omega

theorem push (C : Net n) (g : Gate)
    (hm : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hi : ∀ w ∈ g.inputs, w < n+C.c.size) :
    ∃ D, Ext bank C D 1 ∧ Has bank D (fun x =>
      g.op.eval (g.inputs.map fun w => (C.c.wires (List.ofFn (bank x))).getD w false) = true) := by
  let c : Circuit := ⟨C.c.gates ++ [g], 0⟩
  have hs : c.size = C.c.size+1 := by simp [c, Circuit.size]
  let hd : Net n := {
    c := c
    mono := by
      intro a ha
      simp only [c, List.mem_append, List.mem_singleton] at ha
      rcases ha with ha | rfl
      · exact C.mono a ha
      · exact hm
    back := by
      intro j hj w hw
      change j < (C.c.gates ++ [g]).length at hj
      simp only [List.length_append, List.length_singleton] at hj
      change w ∈ ((C.c.gates ++ [g]).getD j _).inputs at hw
      by_cases h : j < C.c.gates.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h] at hw
        exact C.back j h w hw
      · have e : j = C.c.gates.length := by omega
        subst j
        apply hi w
        simpa [List.getElem?_append_right (Nat.le_refl _)] using hw }
  have wires (l : List Bool) : c.wires l = C.c.wires l ++
      [g.op.eval (g.inputs.map fun w => (C.c.wires l).getD w false)] := by
    simp [c, Circuit.wires]
  refine ⟨hd, ⟨hs.le, ?_⟩, n+C.c.size, by change _ < n+c.size; omega, ?_⟩
  · rintro p ⟨w, hw, hp⟩
    refine ⟨w, by change w < n+c.size; omega, fun x => ?_⟩
    change ((c.wires _).getD _ _ = true ↔ _)
    rw [wires, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa [wlen] using hw)]
    exact hp x
  · intro x
    change ((c.wires _).getD _ _ = true ↔ _)
    rw [wires, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [wlen])]
    simp [wlen]

theorem gate {C : Net n} {p q : X → Prop} (op : Bool) (hp : Has bank C p)
    (hq : Has bank C q) : ∃ D, Ext bank C D 1 ∧
      Has bank D (fun x => if op then p x ∧ q x else p x ∨ q x) := by
  obtain ⟨u, hu, pu⟩ := hp
  obtain ⟨v, hv, pv⟩ := hq
  let g : Gate := ⟨if op then .and else .or, [u,v]⟩
  obtain ⟨D, e, h⟩ := push (bank := bank) C g (by cases op <;> simp [g])
    (by simp [g, hu, hv])
  simp only [List.getD_eq_getElem?_getD] at pu pv
  exact ⟨D, e, h.eqv fun x => by cases op <;> simp [g, GateOp.eval, pu, pv]⟩

theorem collect {C : Net n} (m cost : Nat) (P : Fin m → Net n → Prop)
    (liftP : ∀ i D E t, Ext bank D E t → P i D → P i E)
    (step : ∀ i D, (∀ p, Has bank C p → Has bank D p) →
      ∃ E, Ext bank D E cost ∧ P i E) :
    ∃ D, Ext bank C D (m*cost) ∧ ∀ i, P i D := by
  induction m with
  | zero => exact ⟨C, ⟨by simp, fun _ h => h⟩, fun i => i.elim0⟩
  | succ m ih =>
    obtain ⟨D, hd, pd⟩ := ih (fun i => P i.castSucc) (fun i => liftP i.castSucc)
      (fun i => step i.castSucc)
    obtain ⟨E, he, pe⟩ := step (Fin.last m) D hd.2
    refine ⟨E, ⟨?_, fun p h => he.keep (hd.keep h)⟩,
      Fin.lastCases pe (fun i => liftP _ _ _ _ he (pd i))⟩
    have := hd.1
    have := he.1
    rw [Nat.succ_mul]
    omega

theorem batch {C : Net n} (m cost : Nat) (P : Fin m → X → Prop)
    (step : ∀ i D, (∀ p, Has bank C p → Has bank D p) →
      ∃ E, Ext bank D E cost ∧ Has bank E (P i)) :
    ∃ D, Ext bank C D (m*cost) ∧ ∀ i, Has bank D (P i) :=
  collect m cost (fun i D => Has bank D (P i)) (fun _ _ _ _ e => e.keep) step

theorem Ext.comp {C D E : Net n} {s t u} (h : Ext bank C D s) (g : Ext bank D E t)
    (le : s+t ≤ u) : Ext bank C E u :=
  ⟨by have := h.1; have := g.1; omega, fun _ a => g.keep (h.keep a)⟩

def Pol (o : Bool) (p : Prop) := if o then p else ¬p

theorem scan {C : Net n} (o : Bool) (r : Nat) (cnt : Nat → X → Nat)
    (elt : Nat → X → Prop) [∀ t x, Decidable (elt t x)] (m : Nat)
    (z : ∀ x, cnt 0 x = 0)
    (next : ∀ t < m, ∀ x, cnt (t+1) x = cnt t x + (if elt t x then 1 else 0))
    (input : ∀ t < m, Has bank C (fun x => Pol o (elt t x)))
    (ht : Has bank C (fun _ => True)) (hf : Has bank C (fun _ => False)) :
    ∃ D, Ext bank C D (m*(r*2)) ∧ ∀ t ≤ m, ∀ j ≤ r,
      Has bank D (fun x => Pol o (j ≤ cnt t x)) := by
  induction m with
  | zero =>
    refine ⟨C, ⟨by simp, fun _ h => h⟩, ?_⟩
    intro t h j _
    have : t = 0 := by omega
    subst t
    cases o <;> cases j
    · exact hf.eqv fun x => by simp [Pol, z]
    · exact ht.eqv fun x => by simp [Pol, z]
    · exact ht.eqv fun x => by simp [Pol, z]
    · exact hf.eqv fun x => by simp [Pol, z]
  | succ m ih =>
    obtain ⟨D, ed, prev⟩ := ih (fun t h => next t (by omega)) (fun t h => input t (by omega))
    obtain ⟨E, ee, row⟩ := batch (C := D) r 2
      (fun i x => Pol o (i.val+1 ≤ cnt (m+1) x)) (by
        intro i F keep
        obtain ⟨G, eg, a⟩ := gate o (keep _ (prev m le_rfl i.val (by omega)))
          (keep _ (ed.keep (input m (by omega))))
        obtain ⟨H, eh, b⟩ := gate (!o) (eg.keep (keep _ (prev m le_rfl (i.val+1) i.isLt))) a
        refine ⟨H, eg.comp eh (by decide), b.eqv fun x => ?_⟩
        rw [next m (by omega)]
        cases o <;> by_cases h : elt m x <;> simp [Pol, h] <;> omega)
    refine ⟨E, ed.comp ee (by rw [Nat.succ_mul]), ?_⟩
    intro t ht' j hj
    by_cases h : t ≤ m
    · exact ee.keep (prev t h j hj)
    have : t = m+1 := by omega
    subst t
    cases j with
    | zero =>
      cases o
      · exact (ee.keep (ed.keep hf)).eqv fun x => by simp [Pol]
      · exact (ee.keep (ed.keep ht)).eqv fun x => by simp [Pol]
    | succ j => exact row ⟨j, hj⟩

theorem anyWire {C : Net n} (m : Nat) (p : Nat → X → Prop)
    (h : ∀ i < m, Has bank C (p i)) (hf : Has bank C (fun _ => False)) :
    ∃ D, Ext bank C D m ∧ Has bank D (fun x => ∃ i < m, p i x) := by
  induction m with
  | zero => exact ⟨C, ⟨by simp, fun _ a => a⟩, hf.eqv fun x => by simp⟩
  | succ m ih =>
    obtain ⟨D, ed, a⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨E, ee, b⟩ := gate false a (ed.keep (h m (by omega)))
    refine ⟨E, ed.comp ee le_rfl, b.eqv fun x => ?_⟩
    simp only [Bool.false_eq_true, ite_false]
    constructor
    · rintro (⟨i, hi, hp⟩ | hp)
      · exact ⟨i, by omega, hp⟩
      · exact ⟨m, by omega, hp⟩
    · rintro ⟨i, hi, hp⟩
      by_cases he : i = m
      · exact Or.inr (he ▸ hp)
      · exact Or.inl ⟨i, by omega, hp⟩

theorem decode (k : Nat) (a : X → Nat) (C : Net n)
    (hf : Has bank C (fun _ => False))
    (h : ∀ i < 2^k, Has bank C (fun x => a x = i)) :
    ∃ D, Ext bank C D (3*2^k) ∧ ∀ v < k, ∀ s : Bool,
      Has bank D (fun x => a x < 2^k ∧ (a x).testBit v = s) := by
  induction k generalizing C a with
  | zero => exact ⟨C, ⟨by omega, fun _ hp => hp⟩, fun v hv => by omega⟩
  | succ k ih =>
    have low (s : Nat) (hs : s < 2) (D : Net n) (keep : ∀ p, Has bank C p → Has bank D p) :
        ∃ E, Ext bank D E (2^k) ∧ Has bank E (fun x => a x < 2^(k+1) ∧ a x % 2 = s) := by
      obtain ⟨E, ee, p⟩ := anyWire (2^k) (fun i x => a x = 2*i+s)
        (fun i hi => keep _ (h _ (by rw [pow_succ]; omega))) (keep _ hf)
      refine ⟨E, ee, p.eqv fun x => ?_⟩
      rw [pow_succ]
      constructor
      · rintro ⟨i, hi, he⟩
        omega
      · intro hx
        exact ⟨a x / 2, by omega, by omega⟩
    obtain ⟨D, ed, l⟩ := low 0 (by decide) C (fun _ p => p)
    obtain ⟨E, ee, u⟩ := low 1 (by decide) D ed.2
    obtain ⟨F, ef, half⟩ := batch (C := E) (2^k) 1 (fun i x => a x / 2 = i.val) (by
      intro i G keep
      have hi := i.isLt
      have get (d : Nat) (hd : d < 2) := keep _ (ee.keep (ed.keep
        (h (2*i.val+d) (by rw [pow_succ]; omega))))
      obtain ⟨H, eh, p⟩ := gate false (get 0 (by decide)) (get 1 (by decide))
      exact ⟨H, eh, p.eqv fun x => by simp only [Bool.false_eq_true, ite_false]; omega⟩)
    obtain ⟨G, eg, bits⟩ := ih (fun x => a x / 2) F (ef.keep (ee.keep (ed.keep hf)))
      (fun i hi => half ⟨i, hi⟩)
    refine ⟨G, ((ed.comp ee le_rfl).comp ef le_rfl).comp eg (by rw [pow_succ]; omega), ?_⟩
    intro v hv s
    cases v with
    | zero =>
      cases s
      · exact (eg.keep (ef.keep (ee.keep l))).eqv fun x => by simp [Nat.testBit_zero]
      · exact (eg.keep (ef.keep u)).eqv fun x => by simp [Nat.testBit_zero]
    | succ v =>
      exact (bits v (by omega) s).eqv fun x => by
        rw [Nat.testBit_succ, pow_succ]
        exact and_congr_left fun _ => by omega

def pre (S : Finset (Fin n)) (t : Nat) := (S.filter fun i => i.val < t).card

def atPos (S : Finset (Fin n)) (t : Nat) := ∃ i ∈ S, i.val = t

theorem at_iff (S : Finset (Fin n)) (i : Fin n) : atPos S i.val ↔ i ∈ S := by
  constructor
  · rintro ⟨a, ha, e⟩
    exact Fin.ext e ▸ ha
  · exact fun h => ⟨i, h, rfl⟩

theorem pre_step (S : Finset (Fin n)) (i : Fin n) :
    pre S (i.val+1) = pre S i.val + (if i ∈ S then 1 else 0) := by
  unfold pre
  by_cases hi : i ∈ S
  · have e : (S.filter fun a => a.val < i.val+1) = insert i (S.filter fun a => a.val < i.val) := by
      apply Finset.ext
      intro a
      simp only [Finset.mem_filter, Finset.mem_insert]
      by_cases he : a = i
      · subst a; simp [hi]
      · have : a.val ≠ i.val := fun h => he (Fin.ext h)
        simp only [he, false_or]
        exact and_congr_right fun _ => by omega
    rw [e]
    simp [hi, Finset.card_insert_of_notMem]
  · have e : (S.filter fun a => a.val < i.val+1) = S.filter fun a => a.val < i.val := by
      ext a
      simp only [Finset.mem_filter]
      by_cases ha : a ∈ S
      · have : a.val ≠ i.val := fun h => hi (Fin.ext h ▸ ha)
        simp only [ha, true_and]
        omega
      · simp [ha]
    rw [e]
    simp [hi]

theorem pre_mono (S : Finset (Fin n)) {u v : Nat} (h : u ≤ v) : pre S u ≤ pre S v :=
  Finset.card_le_card (fun _ hi => Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hi).1, lt_of_lt_of_le (Finset.mem_filter.mp hi).2 h⟩)

def rank (S : Finset (Fin n)) (j : Nat) (i : Fin n) := i ∈ S ∧ pre S i.val = j

theorem rank_unique {S : Finset (Fin n)} {j : Nat} {u v : Fin n} (hu : rank S j u)
    (hv : rank S j v) : u = v := by
  have no {a b : Fin n} (ha : rank S j a) (hb : rank S j b) (h : a.val < b.val) : False := by
    have := pre_mono S h
    rw [pre_step, ite_eq_left ha.1, ha.2, hb.2] at this
    omega
  exact Fin.ext (le_antisymm (le_of_not_gt (no hv hu)) (le_of_not_gt (no hu hv)))

noncomputable def addr (S : Finset (Fin n)) (j : Nat) : Nat := by
  classical
  exact if h : ∃ i, rank S j i then h.choose.val else n

theorem addr_eq (S : Finset (Fin n)) (j : Nat) (i : Fin n) : addr S j = i.val ↔ rank S j i := by
  classical
  unfold addr
  split
  next h => exact ⟨fun e => Fin.ext e ▸ h.choose_spec, fun hi => congrArg Fin.val (rank_unique h.choose_spec hi)⟩
  next h => exact ⟨fun e => by have := i.isLt; omega, fun hi => (h ⟨i,hi⟩).elim⟩

theorem startNet (bank : X → Fin n → Bool) : ∃ C : Net n, C.c.size ≤ 2 ∧
    Has bank C (fun _ => True) ∧ Has bank C (fun _ => False) ∧
    ∀ i, Has bank C (fun x => bank x i = true) := by
  let Z : Net n := ⟨⟨[],0⟩, by intro g hg; simp at hg, by intro j hj; simp at hj⟩
  obtain ⟨D, ed, ht⟩ := push (bank := bank) Z ⟨.and, []⟩ (by simp) (by simp)
  obtain ⟨E, ee, hf⟩ := push (bank := bank) D ⟨.or, []⟩ (by simp) (by simp)
  have sz : Z.c.size = 0 := rfl
  refine ⟨E, by have := ed.1; have := ee.1; omega, ee.keep (ht.eqv fun _ => by simp [GateOp.eval]),
    hf.eqv (fun _ => by simp [GateOp.eval]), ?_⟩
  intro i
  apply ee.keep
  apply ed.keep
  refine ⟨i.val, by rw [sz]; omega, fun x => ?_⟩
  change ((List.ofFn (bank x)).getD i.val false = true ↔ _)
  simp [i.isLt]

end PEqualNP.Outside.L_lib_2161

open PEqualNP.Outside.L_lib_2161

theorem PEqualNP.Outside.L_lib_2161 : (∀ (k r : Nat) (occupied : Bool), 0 < r → r ≤ 2^k →
  let b := 2^k
  let bank := fun (S : Finset (Fin b)) =>
    List.ofFn (fun i : Fin b => decide (i ∈ S) == occupied)
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack b C ∧
    C.size ≤ 8*b*r+2 ∧
    ∃ (hit : Fin r → Fin b → Nat) (lit : Fin r → Fin k → Bool → Nat),
      (∀ j i, hit j i < b+C.size) ∧ (∀ j v s, lit j v s < b+C.size) ∧
      ∀ S : Finset (Fin b), S.card = r → ∀ (j : Fin r) (i : Fin b),
        let earlier := (S.filter (fun a => a < i)).card
        ((C.wires (bank S)).getD (hit j i) false = decide (i ∈ S ∧ earlier = j.val)) ∧
        (i ∈ S → earlier = j.val → ∀ (v : Fin k) (sign : Bool),
          (C.wires (bank S)).getD (lit j v sign) false = (i.val.testBit v.val == sign))) := by
  classical
  intro k r o _ _
  dsimp only
  let b := 2^k
  let X := {S : Finset (Fin b) // S.card = r}
  let bank (x : X) (i : Fin b) := decide (i ∈ x.val) == o
  let p (t : Nat) (x : X) := pre x.val t
  let q (t : Nat) (x : X) := r - p (b-t) x
  let elt (t : Nat) (x : X) := atPos x.val t
  obtain ⟨C, sz, ht, hf, inp⟩ := startNet bank
  have input (t : Nat) (h : t < b) : Has bank C (fun x => Pol o (elt t x)) := by
    let i : Fin b := ⟨t,h⟩
    apply (inp i).eqv
    intro x
    change (decide (i ∈ x.val) == o) = true ↔ Pol o (atPos x.val i.val)
    rw [at_iff]
    cases o <;> simp [Pol]
  have next (t : Nat) (h : t < b) (x : X) :
      p (t+1) x = p t x + (if elt t x then 1 else 0) := by
    let i : Fin b := ⟨t,h⟩
    change pre x.val (i.val+1) = pre x.val i.val + (if atPos x.val i.val then 1 else 0)
    rw [at_iff, pre_step]
    split_ifs <;> rfl
  obtain ⟨D, ed, pref⟩ := scan o r p elt b (fun x => by simp [p,pre]) next input ht hf
  have cap (t : Nat) (x : X) : p t x ≤ r := x.property ▸ Finset.card_filter_le _ _
  obtain ⟨E, ee, suff⟩ := scan o r q (fun t => elt (b-1-t)) b (C := D) (by
    intro x
    simp [q,p,pre,x.property]) (by
    intro t h x
    have a := next (b-1-t) (by omega) x
    have c := cap (b-1-t+1) x
    change r - p (b-(t+1)) x = r - p (b-t) x + _
    rw [show b-(t+1) = b-1-t by omega, show b-t = b-1-t+1 by omega]
    split_ifs at * <;> omega) (fun t h => ed.keep (input _ (by omega)))
    (ed.keep ht) (ed.keep hf)
  let P (j : Fin r) (F : Net b) :=
    (∀ i : Fin b, Has bank F (fun x => rank x.val j.val i)) ∧
    ∀ (v : Fin k) (s : Bool), Has bank F (fun x =>
      addr x.val j.val < b ∧ (addr x.val j.val).testBit v.val = s)
  obtain ⟨F, ef, all⟩ := collect (C := E) r (b+3*b) P
    (fun _ _ _ _ e a => ⟨fun i => e.keep (a.1 i), fun v s => e.keep (a.2 v s)⟩) (by
    intro j G keep
    obtain ⟨H, eh, hits⟩ := batch (C := G) (bank := bank) b 1 (fun i x => rank x.val j.val i) (by
      intro i M liftM
      have hi := i.isLt
      have hj := j.isLt
      have getP (t a : Nat) (ht' : t ≤ b) (ha : a ≤ r) :=
        liftM _ (keep _ (ee.keep (pref t ht' a ha)))
      have getQ (t a : Nat) (ht' : t ≤ b) (ha : a ≤ r) :=
        liftM _ (keep _ (suff t ht' a ha))
      cases ho : o
      · obtain ⟨N, en, g⟩ := gate true (getP i.val (j.val+1) (by omega) (by omega))
          (getQ (b-1-i.val) (r-j.val) (by omega) (by omega))
        refine ⟨N, en, g.eqv fun x => ?_⟩
        have h := pre_step x.val i
        change pre x.val (i.val+1) = _ at h
        simp only [ho, Pol, q, p, rank, Bool.false_eq_true, ↓reduceIte]
        rw [show b-(b-1-i.val) = i.val+1 by omega]
        by_cases he : i ∈ x.val <;> simp [he] at h ⊢ <;> omega
      · obtain ⟨N, en, g⟩ := gate true (getP (i.val+1) (j.val+1) (by omega) (by omega))
          (getQ (b-i.val) (r-j.val) (by omega) (by omega))
        refine ⟨N, en, g.eqv fun x => ?_⟩
        have h := pre_step x.val i
        simp only [ho, Pol, q, p, rank, ↓reduceIte]
        rw [show b-(b-i.val) = i.val by omega]
        by_cases he : i ∈ x.val <;> simp [he] at h ⊢ <;> omega)
    obtain ⟨N, en, bits⟩ := decode k (fun x : X => addr x.val j.val) H
      (eh.keep (keep _ (ee.keep (ed.keep hf)))) (fun i hi =>
        (hits ⟨i,hi⟩).eqv fun x => (addr_eq x.val j.val ⟨i,hi⟩).symm)
    exact ⟨N, eh.comp en (by simp [b]), fun i => en.keep (hits i),
      fun v s => bits v.val v.isLt s⟩)
  have hitW := fun (j : Fin r) (i : Fin b) => (all j).1 i
  have litW := fun (j : Fin r) (v : Fin k) (s : Bool) => (all j).2 v s
  refine ⟨F.c, F.mono, F.back, ?_, fun j i => (hitW j i).choose,
    fun j v s => (litW j v s).choose, fun j i => (hitW j i).choose_spec.1,
    fun j v s => (litW j v s).choose_spec.1, ?_⟩
  · change F.c.size ≤ 8*b*r+2
    have h := ef.1
    have g := ee.1
    have f := ed.1
    nlinarith
  · intro S hS j i
    let x : X := ⟨S,hS⟩
    constructor
    · apply Bool.eq_iff_iff.mpr
      simpa only [decide_eq_true_eq] using! (hitW j i).choose_spec.2 x
    · intro hm he v s
      have ha := (addr_eq S j.val i).mpr ⟨hm,he⟩
      apply Bool.eq_iff_iff.mpr
      have hh := (litW j v s).choose_spec.2 x
      change _ ↔ addr S j.val < b ∧ (addr S j.val).testBit v.val = s at hh
      rw [ha] at hh
      have hi : i.val < b := i.isLt
      simpa [x,bank,hi] using hh
