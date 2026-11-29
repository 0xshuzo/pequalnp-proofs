import PEqualNP.Outside.L_meta_33636

namespace PEqualNP.Outside.L_meta_33636.Conditioned
open Math

abbrev Sample (k : Nat) (c : Bool) := (Fin (nr k c) → Bool) × (Fin (nc k c) → Bool)
abbrev Soft (k : Nat) (c : Bool) := Sample k c × Bool

def live {k c} (P : Finset (TM.Edge k)) (z : Sample k c) : Bool :=
  decide (Disjoint P (support k c z))

def retained {k c} (P : Finset (TM.Edge k)) (rows : List (Soft k c)) :=
  rows.filter fun t => live P t.1

def fixedScore {k c} (P : Finset (TM.Edge k)) (rows : List (Soft k c)) :=
  (rows.filter fun t => !live P t.1 && decide (t.2 = !c)).length

theorem translate_bit {k c} (hk : 2≤k) (hc : c=true → 7≤k)
    (P : Finset (TM.Edge k)) {f g : Fn k c} (hf : eligible k c f) (hg : eligible k c g)
    (eq : probe k c f=P∪probe k c g) (z : Sample k c) :
    f z.1 z.2 = if live P z then g z.1 z.2 else !c := by
  obtain ⟨Q,_,_,hQ,hl⟩ := classify_obs hk hc hf
  obtain ⟨U,_,_,hU,hr⟩ := classify_obs hk hc hg
  rw [hQ,hU] at eq
  rw [eq] at hl
  by_cases hd : Disjoint P (support k c z)
  · simp only [live,hd,decide_true,if_true]
    have hiff : f z.1 z.2 = !c ↔ g z.1 z.2 = !c := by
      rw [hl z,hr z,Finset.disjoint_union_left]
      simp [hd]
    have bits (x y t : Bool) (h : x=t ↔ y=t) : x=y := by
      cases x <;> cases y <;> cases t <;> simp_all
    exact bits _ _ _ hiff
  · simp only [live,hd,decide_false,Bool.false_eq_true,if_false]
    exact (hl z).mpr (Or.inr (fun h => hd (Finset.disjoint_union_left.mp h).1))

theorem physical_score {k c} (hk : 2≤k) (hc : c=true → 7≤k)
    (P : Finset (TM.Edge k)) {f g : Fn k c} (hf : eligible k c f) (hg : eligible k c g)
    (eq : probe k c f=P∪probe k c g) (rows : List (Soft k c)) :
    score k c rows f = fixedScore P rows + score k c (retained P rows) g := by
  have count {α : Type} (p : α → Bool) (z : α) (xs : List α) :
      ((z::xs).filter p).length = (if p z then 1 else 0)+(xs.filter p).length := by
    cases hh : p z <;> simp [List.filter_cons,hh,Nat.add_comm]
  have sc (u : Fn k c) (t : Soft k c) (ts : List (Soft k c)) :
      score k c (t::ts) u = (if u t.1.1 t.1.2=t.2 then 1 else 0)+score k c ts u := by
    simpa only [score,decide_eq_true_eq] using count (fun a : Soft k c => decide (u a.1.1 a.1.2=a.2)) t ts
  have fixed (t : Soft k c) (ts : List (Soft k c)) :
      fixedScore P (t::ts) = (if (!live P t.1 && decide (t.2 = !c)) then 1 else 0)+fixedScore P ts :=
    count _ _ _
  induction rows with
  | nil => rfl
  | cons t ts ih =>
    rw [sc,fixed,ih]
    have he := translate_bit hk hc P hf hg eq t.1
    cases hs : live P t.1 with
    | false =>
      have keep : retained P (t::ts) = retained P ts := by simp [retained,List.filter_cons,hs]
      rw [keep]
      simp [hs] at he
      rw [he]
      by_cases h : t.2 = !c
      · simp [hs,h,Nat.add_assoc]
      · simp [hs,h,Ne.symm h]
    | true =>
      have keep : retained P (t::ts) = t :: retained P ts := by simp [retained,List.filter_cons,hs]
      rw [keep,sc]
      simp [hs] at he
      rw [he]
      by_cases h : g t.1.1 t.1.2=t.2 <;> simp [hs,h] <;> omega

end PEqualNP.Outside.L_meta_33636.Conditioned
