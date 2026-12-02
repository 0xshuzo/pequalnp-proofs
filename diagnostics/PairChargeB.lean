import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_121.PairCharge
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V] [Fintype V]
abbrev Clause (V : Type) := LinClause V


def parity (x : V → Bool) (f : Finset V) : Bool := decide (Odd (f.filter (fun v => x v = true)).card)
def virtual (ref : V → V → Bool) (i : V) (C : Clause V) : Prop :=
  ∃ q ∈ C, (if q.1 = {i} then !(parity (ref i) q.1) else parity (ref i) q.1) = q.2
theorem virtual_res {ref : V → V → Bool} {C D R : Clause V} (step : IsLinResolvent C D R)
    {i : V} (hc : virtual ref i C) (hd : virtual ref i D) : virtual ref i R := by
  obtain ⟨f,_,_,rfl⟩ := step
  obtain ⟨q,hq,sq⟩ := hc
  obtain ⟨t,ht,st⟩ := hd
  by_cases a : q=(f,false)
  · by_cases b : t=(f,true)
    · subst q; subst t
      have no : false=true := sq.symm.trans st
      contradiction
    · exact ⟨t,Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨b,ht⟩),st⟩
  · exact ⟨q,Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨a,hq⟩),sq⟩

theorem real_res {C D R : Clause V} {x : V → Bool} (step : IsLinResolvent C D R)
    (hc : LinClauseSat x C) (hd : LinClauseSat x D) : LinClauseSat x R := by
  obtain ⟨f,_,_,rfl⟩ := step
  obtain ⟨q,hq,sq⟩ := hc
  obtain ⟨t,ht,st⟩ := hd
  by_cases a : q=(f,false)
  · by_cases b : t=(f,true)
    · subst q; subst t
      have no : false=true := sq.mp (st.mpr rfl)
      contradiction
    · exact ⟨t,Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨b,ht⟩),st⟩
  · exact ⟨q,Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨a,hq⟩),sq⟩

theorem sound {F : Set (Clause V)} {x : V → Bool} {t : List (Clause V)}
    (ax : ∀ c ∈ F,LinClauseSat x c) (d : IsLinDerivation F t) :
    ∀ c ∈ t, LinClauseSat x c := by
  induction d with
  | nil => simp
  | ax old hc ih =>
    intro c h; rcases List.mem_cons.mp h with rfl|e
    · exact ax _ hc
    · exact ih _ e
  | weak old parent w ih =>
    intro c h; rcases List.mem_cons.mp h with rfl|e
    · exact w x (ih _ parent)
    · exact ih _ e
  | res old a b step ih =>
    intro c h; rcases List.mem_cons.mp h with rfl|e
    · exact real_res step (ih _ a) (ih _ b)
    · exact ih _ e


noncomputable def bad (ref : V → V → Bool) (c : Clause V) : Finset V := by
  classical
  exact Finset.univ.filter fun i => ¬virtual ref i c

theorem single (x : V → Bool) (i : V) : parity x {i}=x i := by
  cases h : x i with
  | false =>
    have e : ({i} : Finset V).filter (fun v => x v = true) = ∅ := by
      ext j
      by_cases q : j=i
      · subst j; simp [h]
      · simp [q]
    simp [parity,e]
  | true =>
    have e : ({i} : Finset V).filter (fun v => x v = true) = {i} := by
      ext j
      by_cases q : j=i
      · subst j; simp [h]
      · simp [q]
    simp [parity,e]

theorem excludes {ref : V → V → Bool} {c : Clause V} {i j : V} (ne : i≠j)
    (diag : ref i i=false) (other : ref j i=false) (z : LinClauseSat (ref i) c)
    (hi : ¬virtual ref i c) (hj : ¬virtual ref j c) : False := by
  obtain ⟨q,hq,sq⟩ := z
  have yes : parity (ref i) q.1 = q.2 := by
    rcases q with ⟨f,b⟩
    cases b <;> simpa [parity,LinEqSat] using sq
  by_cases same : q.1={i}
  · have cross : q.1 ≠ {j} := by
      intro contra
      exact ne (Finset.singleton_inj.mp (same.symm.trans contra))
    apply hj
    refine ⟨q,hq,?_⟩
    rw [if_neg cross,same,single,other]
    simpa only [same,single,diag] using yes
  · exact hi ⟨q,hq,by simpa [same] using yes⟩

theorem small {ref : V → V → Bool} {c : Clause V}
    (diag : ∀ i,ref i i=false) (cross : ∀ i j,i≠j → ref j i=false ∨ ref i j=false)
    (z : ∀ i, LinClauseSat (ref i) c) : (bad ref c).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro i hi j hj
  by_contra ne
  have a : ¬virtual ref i c := (Finset.mem_filter.mp hi).2
  have b : ¬virtual ref j c := (Finset.mem_filter.mp hj).2
  rcases cross i j ne with off|off
  · exact excludes ne (diag i) off (z i) a b
  · exact excludes (Ne.symm ne) (diag j) off (z j) b a

noncomputable def failed (ref : V → V → Bool) : List (Clause V) → Finset V
  | [] => ∅
  | c::t => bad ref c ∪ failed ref t
theorem failed_iff (ref : V → V → Bool) (i : V) (t : List (Clause V)) :
    i∈failed ref t ↔ ∃ c ∈ t, ¬virtual ref i c := by
  classical
  induction t with
  | nil => simp [failed]
  | cons c t ih => simp [failed,bad,ih]

def forcedWeak (F : Set (Clause V)) (c : Clause V) (t : List (Clause V)) : Prop :=
  c∉F ∧ ¬∃ a ∈ t,∃ b ∈ t, IsLinResolvent a b c

noncomputable def fee (F : Set (Clause V)) (c : Clause V) (t : List (Clause V)) : Nat := by
  classical
  exact if forcedWeak F c t then 1 else 0

noncomputable def forcedCount (F : Set (Clause V)) : List (Clause V) → Nat
  | [] => 0
  | c::t => fee F c t + forcedCount F t


theorem charge {ref : V → V → Bool} (diag : ∀ i,ref i i=false)
    (cross : ∀ i j,i≠j → ref j i=false ∨ ref i j=false)
    {F : Set (Clause V)} (ok : ∀ c∈F,∀ i,virtual ref i c)
    {t : List (Clause V)} (zero : ∀ c∈t,∀ i,LinClauseSat (ref i) c) :
    (failed ref t).card ≤ forcedCount F t := by
  classical
  induction t with
  | nil => simp [failed,forcedCount]
  | cons c t ih =>
    have prev := ih (fun a ha => zero a (List.mem_cons_of_mem _ ha))
    rw [failed,forcedCount]
    by_cases sub : bad ref c ⊆ failed ref t
    · rw [Finset.union_eq_right.mpr sub]
      omega
    · obtain ⟨i,hi,early⟩ := Finset.not_subset.mp sub
      have no : ¬virtual ref i c := (Finset.mem_filter.mp hi).2
      have earlier (a : Clause V) (ha : a∈t) : virtual ref i a := by
        by_contra v
        exact early ((failed_iff ref i t).2 ⟨a,ha,v⟩)
      have force : forcedWeak F c t := by
        refine ⟨fun h => no (ok _ h i),?_⟩
        rintro ⟨a,ha,b,hb,h⟩
        exact no (virtual_res h (earlier _ ha) (earlier _ hb))
      simp only [fee,if_pos force]
      have one := small diag cross (zero c (List.mem_cons_self ..))
      have total := Finset.card_union_le (bad ref c) (failed ref t)
      omega

abbrev Cell := Fin 4 × Fin 3
def total (h : Fin 3) : Finset Cell := {(0,h),(1,h),(2,h),(3,h)}
def guard (u : Cell) : Clause Cell := {({u},false),(total u.2,true)}

def row (p : Fin 4) : Clause Cell := Finset.univ.image fun h : Fin 3 => (({(p,h)} : Finset Cell),true)
def raws (k : Fin 3) : List (Clause Cell) :=
  ((List.finRange 4).filter (fun i => i.val < k.val)).map row ++
    (List.finRange 3).flatMap (fun h => (List.finRange 4).flatMap (fun i =>
       ((List.finRange 4).filter (fun j => i<j)).map (fun j => {({(i,h)},false),({(j,h)},false)})))
def inputs (k : Fin 3) : Set (Clause Cell) := {c | c∈raws k}

def anchor (k : Fin 3) (u v : Cell) : Bool :=
  let first := if u.1.val<k.val then u.1.val else 0
  decide (v.1.val<k.val ∧ v.2.val=(u.2.val+(if v.1.val=first then 1 else 2))%3)
def fv (k : Fin 3) (u : Cell) (c : Clause Cell) : Bool :=
  decide (∃ q ∈ c, (if q.1 = {u} then !(parity (anchor k u) q.1) else parity (anchor k u) q.1) = q.2)
theorem fv_ok (k : Fin 3) (u : Cell) (c : Clause Cell) : fv k u c = true ↔ virtual (anchor k) u c := by
  simp [fv,virtual]

/-- At most two positive pigeon rows, all eighteen collisions, arbitrary twelve-bit affine supports.
Every distinct vacancy guard requires a distinct unavoidable semantic weakening. -/
theorem guards_force (k : Fin 3) {t : List (Clause Cell)} (proof : IsLinDerivation (inputs k) t)
    (S : Finset Cell) (contains : ∀ i∈S,guard i∈t) : S.card ≤ forcedCount (inputs k) t := by
  have diag : ∀ d : Fin 3, ∀ i : Cell, anchor d i i = false := by decide +kernel
  have cross : ∀ d : Fin 3, ∀ i j : Cell, i≠j → anchor d j i=false ∨ anchor d i j=false := by decide +kernel
  have real0 : ∀ d : Fin 3, ∀ u : Cell, (raws d).all (fun c => decide (∃ q ∈ c, parity (anchor d u) q.1 = q.2)) = true := by decide +kernel
  have v0 : ∀ d : Fin 3, ∀ u : Cell, (raws d).all (fun c => fv d u c) = true := by decide +kernel
  have miss : ∀ d : Fin 3, ∀ u : Cell, fv d u (guard u)=false := by decide +kernel
  have real (u : Cell) (c : Clause Cell) (hc : c∈inputs k) : LinClauseSat (anchor k u) c := by
    have a := (List.all_eq_true.mp (real0 k u)) c hc
    obtain ⟨q,hq,h⟩ := of_decide_eq_true a
    refine ⟨q,hq,?_⟩
    rcases q with ⟨f,b⟩
    cases b <;> simpa [parity,LinEqSat] using h
  have passes (c : Clause Cell) (hc : c∈inputs k) (u : Cell) : virtual (anchor k) u c := by
    exact (fv_ok ..).mp (List.all_eq_true.mp (v0 k u) c hc)
  have inc : S ⊆ failed (anchor k) t := by
    intro u hu
    refine (failed_iff ..).2 ⟨guard u,contains _ hu,?_⟩
    intro h
    have a := (fv_ok ..).mpr h
    rw [miss k u] at a
    contradiction
  exact (Finset.card_le_card inc).trans (charge (diag k) (cross k) passes (fun c hc u => sound (real u) proof c hc))

end PEqualNP.Outside.L_pcx_121.PairCharge
