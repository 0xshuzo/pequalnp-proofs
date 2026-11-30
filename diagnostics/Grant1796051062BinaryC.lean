import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_33605.Double

variable {I : Type} [DecidableEq I]

def turn (b : I → Bool) : I ⊕ I → I ⊕ I
  | .inl i => if b i then .inr i else .inl i
  | .inr i => if b i then .inl i else .inr i

theorem turn_turn (b : I → Bool) (x : I ⊕ I) : turn b (turn b x) = x := by
  cases x with
  | inl i => cases hb : b i <;> simp [turn,hb]
  | inr i => cases hb : b i <;> simp [turn,hb]

def flip (b : I → Bool) : Equiv.Perm (I ⊕ I) :=
  ⟨turn b, turn b, turn_turn b, turn_turn b⟩

def pack (p : Equiv.Perm I) (b : I → Bool) : Equiv.Perm (I ⊕ I) :=
  (flip b).trans (Equiv.sumCongr p (Equiv.refl I))

theorem pack_left (p : Equiv.Perm I) (b : I → Bool) (i : I) :
    pack p b (.inl i) = if b i then .inr i else .inl (p i) := by
  cases h : b i <;> simp [pack,flip,turn,h]

theorem pack_right (p : Equiv.Perm I) (b : I → Bool) (i : I) :
    pack p b (.inr i) = if b i then .inl (p i) else .inr i := by
  cases h : b i <;> simp [pack,flip,turn,h]

def bottom (q : Equiv.Perm (I ⊕ I)) : Prop :=
  ∀ j x, q x = .inr j → x = .inl j ∨ x = .inr j

def sideBit (q : Equiv.Perm (I ⊕ I)) (i : I) : Bool :=
  decide (q (.inl i) = .inr i)

theorem pin_right (q : Equiv.Perm (I ⊕ I)) (h : bottom q) (i : I) :
    q (turn (sideBit q) (.inr i)) = .inr i := by
  by_cases e : q (.inl i) = .inr i
  · simpa [turn,sideBit,e] using e
  · obtain ⟨x,hx⟩ := q.surjective (.inr i)
    rcases h i x hx with hi | hi
    · exact (e (hi ▸ hx)).elim
    · simpa [turn,sideBit,e] using (hi ▸ hx : q (.inr i) = .inr i)

def leftVal (q : Equiv.Perm (I ⊕ I)) (i : I) : I := Sum.elim id id (q (.inl i))

theorem left_eq (q : Equiv.Perm (I ⊕ I)) (h : ∀ i, q (.inr i) = .inr i) (i : I) :
    q (.inl i) = .inl (leftVal q i) := by
  cases he : q (.inl i) with
  | inl j => simp [leftVal,he]
  | inr j =>
    have impossible : (Sum.inl i : I ⊕ I) = Sum.inr j := q.injective (he.trans (h j).symm)
    cases impossible

theorem symm_fix (q : Equiv.Perm (I ⊕ I)) (h : ∀ i, q (.inr i) = .inr i) (i : I) :
    q.symm (.inr i) = .inr i := by
  apply q.injective
  simp [h]

def leftPerm (q : Equiv.Perm (I ⊕ I)) (h : ∀ i, q (.inr i) = .inr i) : Equiv.Perm I where
  toFun := leftVal q
  invFun := leftVal q.symm
  left_inv i := by
    apply @Sum.inl.inj I I
    rw [← left_eq q.symm (symm_fix q h), ← left_eq q h]
    exact q.symm_apply_apply _
  right_inv i := by
    apply @Sum.inl.inj I I
    rw [← left_eq q h, ← left_eq q.symm (symm_fix q h)]
    exact q.apply_symm_apply _

theorem recover_pack (q : Equiv.Perm (I ⊕ I)) (hq : bottom q) :
    ∃ p : Equiv.Perm I, pack p (sideBit q) = q := by
  let b := sideBit q
  let r := (flip b).trans q
  have h : ∀ j, r (.inr j) = .inr j := pin_right q hq
  let p := leftPerm r h
  have eqr : r = Equiv.sumCongr p (Equiv.refl I) := by
    ext x
    cases x with
    | inl i => exact left_eq r h i
    | inr j => exact h j
  refine ⟨p,?_⟩
  ext x
  change Equiv.sumCongr p (Equiv.refl I) (turn b x) = q x
  rw [←eqr]
  change q (turn b (turn b x)) = q x
  rw [turn_turn]

theorem side_pack (p : Equiv.Perm I) (b : I → Bool) : sideBit (pack p b) = b := by
  funext i
  cases h : b i <;> simp [sideBit,pack_left,h]

theorem pack_injective {p q : Equiv.Perm I} {b c : I → Bool} (eq : pack p b = pack q c) :
    p = q ∧ b = c := by
  have h : b = c := by simpa only [side_pack] using congrArg sideBit eq
  subst c
  refine ⟨?_,rfl⟩
  ext i
  by_cases e : b i = true
  · have same := congrArg (fun (t : Equiv.Perm (I ⊕ I)) => t (.inr i)) eq
    simpa [pack_right,e] using same
  · have same := congrArg (fun (t : Equiv.Perm (I ⊕ I)) => t (.inl i)) eq
    simpa [pack_left,e] using same


def binaryBoard (A : Matrix I I Nat) : Matrix (I ⊕ I) (I ⊕ I) Nat
  | .inl r,.inl c => if 0 < A r c then 1 else 0
  | .inl r,.inr c => if 1 < A r c then 1 else 0
  | .inr r,.inl c => if r = c then 1 else 0
  | .inr r,.inr c => if r = c then 1 else 0

theorem zero_one (A : Matrix I I Nat) (r c : I ⊕ I) : binaryBoard A r c ≤ 1 := by
  cases r <;> cases c <;> simp only [binaryBoard] <;> split <;> decide

def valid {J : Type} (A : Matrix J J Nat) (p : Equiv.Perm J) := ∀ i, 0 < A (p i) i

def funded (A : Matrix I I Nat) (p : Equiv.Perm I) (b : I → Bool) :=
  ∀ i, (if b i then 1 else 0) < A (p i) i

private theorem posFlag (P : Prop) [Decidable P] : (0 < (if P then 1 else 0 : Nat)) ↔ P := by
  by_cases h : P <;> simp [h]

theorem valid_pack (A : Matrix I I Nat) (p : Equiv.Perm I) (b : I → Bool) :
    valid (binaryBoard A) (pack p b) ↔ funded A p b := by
  constructor
  · intro hv i
    cases hb : b i with
    | false => simpa [pack_left,hb,binaryBoard,posFlag] using hv (.inl i)
    | true => simpa [pack_right,hb,binaryBoard,posFlag] using hv (.inr i)
  · intro hf x
    cases x with
    | inl i =>
      cases hb : b i <;> simp [pack_left,hb,binaryBoard,posFlag] <;> simpa [hb] using hf i
    | inr i =>
      cases hb : b i <;> simp [pack_right,hb,binaryBoard,posFlag] <;> simpa [hb] using hf i

theorem valid_bottom (A : Matrix I I Nat) (p : Equiv.Perm (I ⊕ I)) (hp : valid (binaryBoard A) p) :
    bottom p := by
  intro j x e
  have h := hp x
  rw [e] at h
  cases x with
  | inl i =>
    have hji : j = i := by simpa [binaryBoard,posFlag] using h
    exact Or.inl (congrArg Sum.inl hji.symm)
  | inr i =>
    have hji : j = i := by simpa [binaryBoard,posFlag] using h
    exact Or.inr (congrArg Sum.inr hji.symm)

abbrev Copies {J : Type} (A : Matrix J J Nat) := Σ p : Equiv.Perm J, ∀ i, Fin (A (p i) i)

def paidBits {A : Matrix I I Nat} {p : Equiv.Perm I} (c : ∀ i, Fin (A (p i) i)) (i : I) : Bool :=
  decide (1 = (c i).val)

theorem paidBits_funded {A : Matrix I I Nat} {p : Equiv.Perm I} (c : ∀ i, Fin (A (p i) i)) :
    funded A p (paidBits c) := by
  intro i
  have hv := (c i).isLt
  by_cases he : 1 = (c i).val <;> simp [paidBits,he] <;> omega

def encodeCopies (A : Matrix I I Nat) (z : Copies A) :
    {q : Equiv.Perm (I ⊕ I) // valid (binaryBoard A) q} :=
  ⟨pack z.1 (paidBits z.2), (valid_pack ..).mpr (paidBits_funded z.2)⟩

theorem copies_bijective (A : Matrix I I Nat) (small : ∀ i j, A i j ≤ 2) :
    Function.Bijective (encodeCopies A) := by
  constructor
  · rintro ⟨p,s⟩ ⟨q,t⟩ h
    obtain ⟨hp,hb⟩ := pack_injective (congrArg Subtype.val h)
    change p = q at hp
    subst q
    have st : s = t := by
      funext i
      apply Fin.ext
      have hs := (s i).isLt
      have ht := (t i).isLt
      have hc := small (p i) i
      have he : decide (1 = (s i).val) = decide (1 = (t i).val) := congrFun hb i
      by_cases h : 1 = (s i).val <;> simp [h] at he <;> omega
    subst t
    rfl
  · rintro ⟨q,hq⟩
    obtain ⟨p,hp⟩ := recover_pack q (valid_bottom A q hq)
    let b := sideBit q
    have hf : funded A p b := (valid_pack ..).mp (hp.symm ▸ hq)
    let c (i : I) : Fin (A (p i) i) := ⟨if b i then 1 else 0,hf i⟩
    have hc : paidBits c = b := by
      funext i
      cases hb : b i <;> simp [paidBits,c,hb]
    refine ⟨⟨p,c⟩,Subtype.ext ?_⟩
    change pack p (paidBits c) = q
    rw [hc]
    exact hp

theorem permanent_copies [Fintype I] (A : Matrix I I Nat) :
    A.permanent = Nat.card (Copies A) := by
  classical
  rw [Nat.card_eq_fintype_card]
  simp only [Copies,Matrix.permanent,Fintype.card_sigma,Fintype.card_pi,Fintype.card_fin]

theorem unweighted_permanent [Fintype I] (A : Matrix I I Nat) (bound : ∀ i j, A i j ≤ 1) :
    A.permanent = Nat.card {q : Equiv.Perm I // valid A q} := by
  classical
  rw [permanent_copies]
  let f (z : Copies A) : {q : Equiv.Perm I // valid A q} :=
    ⟨z.1,fun i => Nat.zero_lt_of_lt (z.2 i).isLt⟩
  apply Nat.card_congr (Equiv.ofBijective f ?_)
  constructor
  · rintro ⟨p,s⟩ ⟨q,t⟩ he
    have pq : p = q := congrArg Subtype.val he
    subst q
    have e : s = t := by
      funext i
      apply Fin.ext
      have hi := (s i).isLt
      have hj := (t i).isLt
      have hk := bound (p i) i
      omega
    subst t
    rfl
  · rintro ⟨p,hp⟩
    exact ⟨⟨p,fun i => ⟨0,hp i⟩⟩,rfl⟩

theorem double_permanent [Fintype I] (A : Matrix I I Nat) (small : ∀ i j, A i j ≤ 2) :
    (binaryBoard A).permanent = A.permanent := by
  rw [unweighted_permanent (binaryBoard A) (zero_one A), permanent_copies A]
  exact Nat.card_congr (Equiv.ofBijective _ (copies_bijective A small)).symm

end PEqualNP.Outside.L_meta_33605.Double
