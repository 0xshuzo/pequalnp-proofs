import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_33669.Batch

def pack {n : Nat} (base : Nat) (f : Fin n → Nat) : Nat :=
  ∑ i : Fin n, base ^ i.val * f i

def digit (base : Nat) : Nat → Nat → Nat
  | 0, v => v % base
  | i+1, v => digit base i (v/base)

theorem peel {n : Nat} (base : Nat) (f : Fin (n+1) → Nat) :
    pack base f = f 0 + base*pack base (fun i : Fin n => f i.succ) := by
  unfold pack
  rw [Fin.sum_univ_succ,Finset.mul_sum]
  simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ,pow_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem readDigit (base : Nat) {n : Nat} (f : Fin n → Nat) (small : ∀ i, f i < base) :
    ∀ i : Fin n, digit base i.val (pack base f) = f i := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change (pack base f) % base = f 0
      rw [peel,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (small 0)]
    · change digit base j.val ((pack base f)/base) = f j.succ
      rw [peel,Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt (small 0)),
        Nat.div_eq_of_lt (small 0),zero_add]
      exact ih _ (fun z => small z.succ) j

theorem oneQuery {X : Type} {n base : Nat} (hb : 0 < base)
    (legal : Fin n → X → Prop) (score : Fin n → X → Nat)
    (small : ∀ i x, legal i x → score i x < base) (v : Nat)
    (attained : ∃ f : Fin n → X, (∀ i, legal i (f i)) ∧ pack base (fun i => score i (f i)) = v)
    (greatest : ∀ g : Fin n → X, (∀ i, legal i (g i)) → pack base (fun i => score i (g i)) ≤ v) :
    ∀ i, (∃ x, legal i x ∧ score i x = digit base i.val v) ∧
      ∀ x, legal i x → score i x ≤ digit base i.val v := by
  classical
  obtain ⟨f,hf,rfl⟩ := attained
  intro i
  rw [readDigit base _ (fun j => small j _ (hf j)) i]
  refine ⟨⟨f i,hf i,rfl⟩,?_⟩
  intro x hx
  let g := Function.update f i x
  have hg : ∀ j, legal j (g j) := by
    intro j
    by_cases he : j=i
    · subst j; simpa [g] using hx
    · simpa [g,he] using hf j
  have h := greatest g hg
  unfold pack at h
  rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ←Finset.sum_erase_add Finset.univ (fun j => base^j.val*score j (f j)) (Finset.mem_univ i)] at h
  have rest :
      ∑ j ∈ Finset.univ.erase i, base^j.val*score j (g j) =
      ∑ j ∈ Finset.univ.erase i, base^j.val*score j (f j) := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [g, (Finset.mem_erase.mp hj).1]
  rw [rest] at h
  have mult : base^i.val*score i x ≤ base^i.val*score i (f i) := by
    simpa [g] using (Nat.le_of_add_le_add_left h)
  exact Nat.le_of_mul_le_mul_left mult (pow_pos hb _)

theorem priority {X : Type} (legal : X → Prop) (size val : X → Nat)
    (base target v : Nat) (small : ∀ x, legal x → val x < base)
    (maximum : ∀ x, legal x → size x ≤ target)
    (attained : ∃ x, legal x ∧ val x+base*size x=v)
    (best : ∀ x, legal x → val x+base*size x≤v) :
    (v/base=target ↔ ∃ x, legal x ∧ size x=target) ∧
      (v/base=target → ∃ x, legal x ∧ size x=target ∧ val x=v%base ∧
        ∀ y, legal y → size y=target → val y≤val x) := by
  obtain ⟨a,ha,rfl⟩ := attained
  have pos : 0<base := Nat.zero_lt_of_lt (small _ ha)
  rw [Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt (small _ ha),zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (small _ ha)]
  refine ⟨⟨fun ht => ⟨a,ha,ht⟩,?_⟩,?_⟩
  · rintro ⟨x,hx,eq⟩
    have ord := best x hx
    have div : (val x+base*size x)/base ≤ (val a+base*size a)/base :=
      Nat.div_le_div_right ord
    rw [Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt (small _ hx),zero_add,
      Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt (small _ ha),zero_add,eq] at div
    exact Nat.le_antisymm (maximum _ ha) div
  · intro ht
    refine ⟨a,ha,ht,rfl,?_⟩
    intro y hy eq
    have ord := best y hy
    rw [eq,ht] at ord
    omega

end PEqualNP.Outside.L_meta_33669.Batch
