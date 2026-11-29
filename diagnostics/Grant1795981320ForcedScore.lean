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
  subst Q
  by_cases hd : Disjoint P (support k c z)
  · simp only [live,hd,decide_true,if_true]
    have hiff : f z.1 z.2 = !c ↔ g z.1 z.2 = !c := by
      rw [hl z,hr z,Finset.disjoint_union_left]
      simp [hd]
    cases ha : f z.1 z.2 <;> cases hb : g z.1 z.2 <;> try rfl <;>
      cases c <;> simp_all
  · simp only [live,hd,decide_false,if_false]
    exact (hl z).mpr (Or.inr (fun h => hd (Finset.disjoint_union_left.mp h).1))

theorem physical_score {k c} (hk : 2≤k) (hc : c=true → 7≤k)
    (P : Finset (TM.Edge k)) {f g : Fn k c} (hf : eligible k c f) (hg : eligible k c g)
    (eq : probe k c f=P∪probe k c g) (rows : List (Soft k c)) :
    score k c rows f = fixedScore P rows + score k c (retained P rows) g := by
  induction rows with
  | nil => rfl
  | cons t ts ih =>
    have he := translate_bit hk hc P hf hg eq t.1
    have base : (ts.filter (fun t => decide (f t.1.1 t.1.2 = t.2))).length =
      (ts.filter (fun t => !live P t.1 && decide (t.2 = !c))).length +
        ((ts.filter (fun t => live P t.1)).filter (fun t => decide (g t.1.1 t.1.2 = t.2))).length := ih
    cases hs : live P t.1 <;> simp [hs] at he
    · by_cases h : t.2 = !c
      · simp [score,fixedScore,retained,List.filter_cons,hs,he,h,base,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
      · have hn : (!c)≠t.2 := Ne.symm h
        simp [score,fixedScore,retained,List.filter_cons,hs,he,h,hn,base]
    · by_cases h : g t.1.1 t.1.2 = t.2 <;>
        simp [score,fixedScore,retained,List.filter_cons,hs,he,h,base,Nat.add_assoc]

end PEqualNP.Outside.L_meta_33636.Conditioned
