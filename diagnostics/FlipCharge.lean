import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_121.FlipCharge
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V] [Fintype V]
abbrev Clause (V : Type) := LinClause V


def parity (x : V → Bool) (f : Finset V) : Bool := decide (Odd (f.filter (fun v => x v = true)).card)
def virtual (x : V → Bool) (atom : V → Finset V) (i : V) (C : Clause V) : Prop :=
  ∃ q ∈ C, (if q.1 = atom i then !(parity x q.1) else parity x q.1) = q.2
theorem virtual_res {x : V → Bool} {atom : V → Finset V} {C D R : Clause V} (step : IsLinResolvent C D R)
    {i : V} (hc : virtual x atom i C) (hd : virtual x atom i D) : virtual x atom i R := by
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


noncomputable def bad (x : V → Bool) (atom : V → Finset V) (S : Finset V) (c : Clause V) : Finset V := by
  classical
  exact S.filter fun i => ¬virtual x atom i c

theorem small {x : V → Bool} {atom : V → Finset V} (inj : Function.Injective atom)
    (S : Finset V) {c : Clause V} (z : LinClauseSat x c) : (bad x atom S c).card ≤ 1 := by
  classical
  obtain ⟨q,hq,sq⟩ := z
  have yes : parity x q.1 = q.2 := by
    rcases q with ⟨f,b⟩
    cases b <;> simpa [parity,LinEqSat] using sq
  have must (i : V) (hi : i ∈ bad x atom S c) : q.1=atom i := by
    have no : ¬virtual x atom i c := (Finset.mem_filter.mp hi).2
    by_contra h
    exact no ⟨q,hq,by simpa [h] using yes⟩
  apply Finset.card_le_one.mpr
  intro i hi j hj
  exact inj ((must i hi).symm.trans (must j hj))

noncomputable def failed (x : V → Bool) (atom : V → Finset V) (S : Finset V) : List (Clause V) → Finset V
  | [] => ∅
  | c::t => bad x atom S c ∪ failed x atom S t

theorem failed_iff (x : V → Bool) (atom : V → Finset V) (S : Finset V) (i : V) (t : List (Clause V)) :
    i∈failed x atom S t ↔ i∈S ∧ ∃ c ∈ t, ¬virtual x atom i c := by
  classical
  induction t with
  | nil => simp [failed]
  | cons c t ih => simp only [failed,Finset.mem_union, bad,Finset.mem_filter,ih,List.mem_cons]; aesop

def forcedWeak (F : Set (Clause V)) (c : Clause V) (t : List (Clause V)) : Prop :=
  c∉F ∧ ¬∃ a ∈ t,∃ b ∈ t, IsLinResolvent a b c

noncomputable def fee (F : Set (Clause V)) (c : Clause V) (t : List (Clause V)) : Nat := by
  classical
  exact if forcedWeak F c t then 1 else 0

noncomputable def forcedCount (F : Set (Clause V)) : List (Clause V) → Nat
  | [] => 0
  | c::t => fee F c t + forcedCount F t


theorem charge {x : V → Bool} {atom : V → Finset V} (S : Finset V) (inj : Function.Injective atom)
    {F : Set (Clause V)} (ok : ∀ c∈F,∀ i∈S,virtual x atom i c)
    {t : List (Clause V)} (zero : ∀ c∈t,LinClauseSat x c) :
    (failed x atom S t).card ≤ forcedCount F t := by
  classical
  induction t with
  | nil => simp [failed,forcedCount]
  | cons c t ih =>
    have prev := ih (fun a ha => zero a (List.mem_cons_of_mem _ ha))
    rw [failed,forcedCount]
    by_cases sub : bad x atom S c ⊆ failed x atom S t
    · rw [Finset.union_eq_right.mpr sub]
      omega
    · obtain ⟨i,hi,early⟩ := Finset.not_subset.mp sub
      have no : ¬virtual x atom i c := (Finset.mem_filter.mp hi).2
      have earlier (a : Clause V) (ha : a∈t) : virtual x atom i a := by
        by_contra v
        exact early ((failed_iff x atom S i t).2 ⟨(Finset.mem_filter.mp hi).1,a,ha,v⟩)
      have force : forcedWeak F c t := by
        refine ⟨fun h => no (ok _ h i (Finset.mem_filter.mp hi).1),?_⟩
        rintro ⟨a,ha,b,hb,h⟩
        exact no (virtual_res h (earlier _ ha) (earlier _ hb))
      simp only [fee,if_pos force]
      have one := small inj S (zero c (List.mem_cons_self ..))
      have total := Finset.card_union_le (bad x atom S c) (failed x atom S t)
      omega

abbrev Cell := Fin 4 × Fin 3
def total (h : Fin 3) : Finset Cell := {(0,h),(1,h),(2,h),(3,h)}
def guard (u : Cell) : Clause Cell := {({u},false),(total u.2,true)}

def row (p : Fin 4) : Clause Cell := Finset.univ.image fun h : Fin 3 => (({(p,h)} : Finset Cell),true)
def raws (k : Fin 4) : List (Clause Cell) :=
  ((List.finRange 4).filter (fun i => i.val < k.val)).map row ++
    (List.finRange 3).flatMap (fun h => (List.finRange 4).flatMap (fun i =>
       ((List.finRange 4).filter (fun j => i<j)).map (fun j => {({(i,h)},false),({(j,h)},false)})))
def inputs (k : Fin 4) : Set (Clause Cell) := {c | c∈raws k}
def matching (k : Fin 4) (u : Cell) : Bool := decide (u.2.val < k.val ∧ u.1.val = u.2.val)
def atom (k : Fin 4) (u : Cell) : Finset Cell := if matching k u then total u.2 else {u}
def selected (k : Fin 4) : Finset Cell :=
  Finset.univ.filter fun u => k.val ≤ u.2.val ∨ u.1.val = u.2.val
def fv (k : Fin 4) (u : Cell) (c : Clause Cell) : Bool :=
  decide (∃ q ∈ c, (if q.1 = atom k u then !(parity (matching k) q.1) else parity (matching k) q.1) = q.2)
theorem fv_ok (k : Fin 4) (u : Cell) (c : Clause Cell) : fv k u c = true ↔ virtual (matching k) (atom k) u c := by
  simp [fv,virtual]
theorem all_guards (k : Fin 4) {t : List (Clause Cell)} (proof : IsLinDerivation (inputs k) t)
    (contains : ∀ i,guard i∈t) : 12-3*k.val ≤ forcedCount (inputs k) t := by
  have count : ∀ d : Fin 4, (selected d).card = 12-3*d.val := by decide +kernel
  have inject : ∀ d : Fin 4, ∀ i j : Cell, atom d i = atom d j → i=j := by decide +kernel
  have real0 : ∀ d : Fin 4, (raws d).all (fun c => decide (∃ q ∈ c, parity (matching d) q.1 = q.2)) = true := by decide +kernel
  have v0 : ∀ d : Fin 4, (raws d).all (fun c => decide (∀ u : Cell, u ∈ selected d → fv d u c = true)) = true := by decide +kernel
  have miss : ∀ d : Fin 4, ∀ u : Cell, u∈selected d → fv d u (guard u)=false := by decide +kernel
  have real (c : Clause Cell) (hc : c∈inputs k) : LinClauseSat (matching k) c := by
    have a := (List.all_eq_true.mp (real0 k)) c hc
    obtain ⟨q,hq,h⟩ := of_decide_eq_true a
    refine ⟨q,hq,?_⟩
    rcases q with ⟨f,b⟩
    cases b <;> simpa [parity,LinEqSat] using h
  have passes (c : Clause Cell) (hc : c∈inputs k) (u : Cell) (hu : u∈selected k) : virtual (matching k) (atom k) u c := by
    exact (fv_ok ..).mp ((of_decide_eq_true (List.all_eq_true.mp (v0 k) c hc) : ∀ i : Cell, i∈selected k → fv k i c = true) u hu)
  have inc : selected k ⊆ failed (matching k) (atom k) (selected k) t := by
    intro u hu
    refine (failed_iff ..).2 ⟨hu,guard u,contains _,?_⟩
    intro h
    have a := (fv_ok ..).mpr h
    rw [miss k u hu] at a
    contradiction
  rw [←count k]
  exact (Finset.card_le_card inc).trans (charge (selected k) (fun _ _ h => inject k _ _ h) passes (sound real proof))

end PEqualNP.Outside.L_pcx_121.FlipCharge
