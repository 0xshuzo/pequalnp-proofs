import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_4123
open PEqualNP.MetaComplexity
noncomputable section

theorem full_positive_partition {n : Nat} (H : SimpleGraph (Fin n)) (z : Fin n)
    (f : (Fin n → Bool) → Bool)
    (spec : ∀ x, f x=true ↔ ∃ a b,H.Adj a b ∧ x a=true ∧ x b=true)
    (T : Finset (Fin n)) (cover : ∀ a b,H.Adj a b → a∈T ∨ b∈T) :
    ∃ (k : Nat) (A B : Fin k → (Fin n → Bool) → Bool) (p : Fin k → Nat),
      k = H.edgeSet.ncard+T.card ∧ IsLiteralPartition n f k A B p (fun _ => true) := by
  classical
  let I := ↥T ⊕ ↥H.edgeSet
  have orient : ∀ e : H.edgeSet, ∃ (c : T) (d : Fin n), e.val = s(c.val,d) := by
    rintro ⟨e,he⟩
    induction e using Sym2.inductionOn with
    | _ a b =>
      have ab : H.Adj a b := he
      rcases cover a b ab with ha|hb
      · exact ⟨⟨a,ha⟩,b,rfl⟩
      · exact ⟨⟨b,hb⟩,a,Sym2.eq_swap⟩
  choose head tip orientEq using orient
  have adjacent (e : H.edgeSet) : H.Adj (head e).val (tip e) := by
    have t := e.property
    rwa [orientEq e] at t
  let E (x : Fin n → Bool) := {e : H.edgeSet // x (head e).val = true ∧ x (tip e) = true}
  have has (x) (yes : f x = true) : Nonempty (E x) := by
    obtain ⟨a,b,ab,ha,hb⟩ := (spec x).mp yes
    let e : H.edgeSet := ⟨s(a,b),ab⟩
    have eq : s(a,b) = s((head e).val,tip e) := orientEq e
    refine ⟨⟨e,?_⟩⟩
    rcases Sym2.eq_iff.mp eq with ⟨a',b'⟩|⟨a',b'⟩
    · exact ⟨a' ▸ ha,b' ▸ hb⟩
    · exact ⟨b' ▸ hb,a' ▸ ha⟩
  let selected (x : Fin n → Bool) (h : f x = true) : E x := Classical.choice (has x h)
  let X (i : I) (x : Fin n → Bool) : Prop := ∃ h : f x=true,
    Sum.elim (fun v => head (selected x h).val = v) (fun e => (selected x h).val=e) i
  let Y (i : I) (y : Fin n → Bool) : Prop := f y=false ∧
    Sum.elim (fun v : ↥T => y v.val=false) (fun e => y (head e).val=true) i
  let L : I → Fin n := Sum.elim Subtype.val tip
  have split (x y) (hx : f x=true) (hy : f y=false) : ∃! i : I, X i x ∧ Y i y := by
    let e := (selected x hx).val
    cases h : y (head e).val with
    | false =>
      refine ⟨Sum.inl (head e),⟨⟨hx,rfl⟩,hy,h⟩,?_⟩
      rintro (v|d) h1
      · exact congrArg Sum.inl h1.1.choose_spec.symm
      · have de : e = d := h1.1.choose_spec
        subst d
        have bad : y (head e).val=true := h1.2.2
        simp [h] at bad
    | true =>
      refine ⟨Sum.inr e,⟨⟨hx,rfl⟩,hy,h⟩,?_⟩
      rintro (v|d) h1
      · have ve : head e = v := h1.1.choose_spec
        subst v
        have bad : y (head e).val=false := h1.2.2
        simp [h] at bad
      · exact congrArg Sum.inr h1.1.choose_spec.symm
  have charges (i : I) (x y) (xx : X i x) (yy : Y i y) : x (L i)=true ∧ y (L i)≠true := by
    obtain ⟨hx,xx⟩ := xx
    let e := (selected x hx).val
    have good := (selected x hx).property
    cases i with
    | inl v =>
      have eq : head e=v := xx
      subst v
      exact ⟨good.1,by have t : y (head e).val=false := yy.2; simp [L,t]⟩
    | inr d =>
      have eq : e=d := xx
      subst d
      refine ⟨good.2,?_⟩
      intro h
      have yes := (spec y).mpr ⟨(head e).val,tip e,adjacent e,yy.2,h⟩
      exact Bool.noConfusion (yes.symm.trans yy.1)
  let equiv := Fintype.equivFin I
  refine ⟨Fintype.card I,(fun j x => decide (X (equiv.symm j) x)),(fun j y => decide (Y (equiv.symm j) y)),
    (fun j => (L (equiv.symm j)).val),?_,?_,?_,?_,?_⟩
  · change Fintype.card (↥T ⊕ ↥H.edgeSet) = _
    rw [Fintype.card_sum,Fintype.card_coe,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,Nat.add_comm]
  · intro j x h
    exact (of_decide_eq_true h).choose
  · intro j y h
    exact (of_decide_eq_true h).1
  · intro j x y hj hy
    exact ⟨_,rfl,charges _ _ _ (of_decide_eq_true hj) (of_decide_eq_true hy)⟩
  · intro x y hx hy
    obtain ⟨i,good,unique⟩ := split x y hx hy
    refine ⟨equiv i, by simpa using good,?_⟩
    intro j hj
    have eq := unique (equiv.symm j) ⟨of_decide_eq_true hj.1,of_decide_eq_true hj.2⟩
    exact (equiv.apply_symm_apply j).symm.trans (congrArg equiv eq)

theorem exceptional_free {n s : Nat} (H : SimpleGraph (Fin n)) (z : Fin n)
    (f : (Fin n → Bool) → Bool)
    (spec : ∀ x, f x=true ↔ ∃ a b,H.Adj a b ∧ x a=true ∧ x b=true)
    (T : Finset (Fin n)) (cover : ∀ a b,H.Adj a b → a∈T ∨ b∈T)
    (le : H.edgeSet.ncard+T.card≤s+1) :
∃ (D : Finset (Fin n)) (h : (Fin n → Bool) → Bool) (k : ℕ)
    (A B : Fin k → (Fin n → Bool) → Bool) (p : Fin k → ℕ) (b : Fin k → Bool)
    (F : Fin k → Finset (Fin n)),
    IsLiteralPartition n h k A B p b ∧
    (∀ x, h x = f x ∨ h x = true ∧ ∃ u ∈ D, ∃ w ∈ D, u ≠ w ∧ x u = true ∧ x w = true) ∧
    (∀ j, b j = false → ∃ v ∈ D, p j = v.val) ∧
    (∀ u ∈ D, ∀ v ∈ D, u ≠ v → ∀ w : H.Walk u v, 3 < w.length) ∧
    (∀ j, b j = true → ∀ v ∈ D, v ∉ F j → ∀ a c, H.Adj a c →
      let x := fun i : Fin n => i == a || i == c
      A j (Function.update x v true) = A j x) ∧
    (∑ j : {j : Fin k // b j = true}, (1 + (F j.val).card)) ≤ s + 1 := by
  classical
  obtain ⟨k,A,B,p,hk,hp⟩ := full_positive_partition H z f spec T cover
  refine ⟨∅,f,k,A,B,p,(fun _ => true),(fun _ => ∅),hp,(fun x => Or.inl rfl),?_,?_,?_,?_⟩
  · simp
  · simp
  · simp
  · simpa [hk] using le

end
end PEqualNP.Outside.L_meta_4123
