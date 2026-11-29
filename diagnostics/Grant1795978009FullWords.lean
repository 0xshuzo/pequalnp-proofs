import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_18820

theorem saturated_codes (L R : Fin 16 → Set (Fin 16))
    (diag : ∀ i, ∃ w, w ∈ L i ∧ w ∈ R i)
    (off : ∀ i j, i ≠ j → ∀ w, w ∈ L i → w ∈ R j → False) :
    ∃ p : Fin 16 ≃ Fin 16, ∀ i, L i = {p i} ∧ R i = {p i} := by
  classical
  choose f hL hR using diag
  have inj : Function.Injective f := by
    intro i j e
    by_contra h
    exact off i j h (f i) (hL i) (e.symm ▸ hR j)
  let p : Fin 16 ≃ Fin 16 := Equiv.ofBijective f
    ⟨inj, Finite.surjective_of_injective inj⟩
  refine ⟨p, fun i => ⟨?_, ?_⟩⟩
  · ext w
    constructor
    · intro hw
      obtain ⟨j,rfl⟩ := p.surjective w
      by_cases e : i = j
      · subst j
        rfl
      · exact False.elim (off i j e (p j) hw (hR j))
    · intro hw
      change w = p i at hw
      exact hw.symm ▸ hL i
  · ext w
    constructor
    · intro hw
      obtain ⟨j,rfl⟩ := p.surjective w
      by_cases e : i = j
      · subst j
        rfl
      · exact False.elim (off j i (Ne.symm e) (p j) (hL j) hw)
    · intro hw
      change w = p i at hw
      exact hw.symm ▸ hR i

private theorem arithmetic : ∀ a b q : Fin 8, a.val+b.val+q.val ≤ 7 →
    a.val*b.val+2*q.val ≤ 14 := by decide +kernel

theorem reverse_bank_floor (a b q : Nat)
    (parents : Fin 16 → ((Fin a × Fin b) ⊕ (Fin q × Fin 2)))
    (distinct : Function.Injective parents) : 8 ≤ a + b + q := by
  have h := Fintype.card_le_of_injective parents distinct
  simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_prod] at h
  by_contra! lt
  have h' := arithmetic ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨q, by omega⟩
    (by change a + b + q ≤ 7; omega)
  change a*b+2*q ≤ 14 at h'
  omega

theorem four_cut_price (f s a b q : Nat)
    (parents : Fin 16 → ((Fin a × Fin b) ⊕ (Fin q × Fin 2)))
    (distinct : Function.Injective parents)
    (transpose : 16 + a + b + q + (32 - 8) ≤ f)
    (ending : f + 4 + 3 ≤ s) : 55 ≤ s := by
  have := reverse_bank_floor a b q parents distinct
  omega


abbrev Word := Fin 16
def fit (m v w : Word) : Prop := w.val &&& m.val = v.val
def tip (m w : Word) : Fin 2 := if w.val &&& m.val = w.val then 0 else 1

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private theorem two_unique : ∀ m n x y : Word, m.val ||| n.val = 15 →
    x.val &&& m.val = y.val &&& m.val → x.val &&& n.val = y.val &&& n.val → x = y := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private theorem three_unique : ∀ m x y : Word, m.val ∈ [7,11,13,14] →
    x.val &&& m.val = y.val &&& m.val → tip m x = tip m y → x = y := by
  decide +kernel

theorem full_reverse_outputs (a b q : Nat)
    (A : Fin a → Word × Word) (B : Fin b → Word × Word) (Q : Fin q → Word × Word)
    (three : ∀ k, (Q k).1.val ∈ [7,11,13,14])
    (build : ∀ w : Word, (∃ i j, (A i).1.val ||| (B j).1.val = 15 ∧
        fit (A i).1 (A i).2 w ∧ fit (B j).1 (B j).2 w) ∨
      (∃ k, fit (Q k).1 (Q k).2 w)) : 8 ≤ a+b+q := by
  classical
  let K := (Fin a × Fin b) ⊕ (Fin q × Fin 2)
  let ok (w : Word) : K → Prop :=
    fun e => match e with
    | .inl (i,j) => (A i).1.val ||| (B j).1.val = 15 ∧
        fit (A i).1 (A i).2 w ∧ fit (B j).1 (B j).2 w
    | .inr (k,t) => fit (Q k).1 (Q k).2 w ∧ tip (Q k).1 w = t
  have ex (w : Word) : ∃ e, ok w e := by
    rcases build w with ⟨i,j,h⟩ | ⟨k,h⟩
    · exact ⟨.inl (i,j), h⟩
    · exact ⟨.inr (k,tip (Q k).1 w),h,rfl⟩
  choose parent valid using ex
  apply reverse_bank_floor a b q parent
  intro x y h
  have hx := valid x
  have hy := valid y
  rw [← h] at hy
  generalize parent x = e at hx hy
  rcases e with ⟨i,j⟩ | ⟨k,t⟩
  · rcases hx with ⟨hm,ha,hb⟩
    rcases hy with ⟨_,hc,hd⟩
    exact two_unique (A i).1 (B j).1 x y hm
      (Eq.trans ha (Eq.symm hc)) (Eq.trans hb (Eq.symm hd))
  · rcases hx with ⟨ha,ht⟩
    rcases hy with ⟨hb,hu⟩
    exact three_unique (Q k).1 x y (three k) (Eq.trans ha (Eq.symm hb)) (ht.trans hu.symm)

end PEqualNP.Outside.L_meta_18820
